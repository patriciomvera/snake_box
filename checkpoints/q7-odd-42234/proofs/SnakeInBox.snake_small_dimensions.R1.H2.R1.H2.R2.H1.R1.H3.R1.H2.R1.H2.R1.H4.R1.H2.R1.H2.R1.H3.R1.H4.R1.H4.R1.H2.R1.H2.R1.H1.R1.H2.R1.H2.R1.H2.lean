import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2459143 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 1071986469458493610) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 3318163) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557187765) (lf 131955623329876) (lf 106115557187765) (lf 106115557187765)) (lf 990910679573102740)) (node (node (lf 1302663) (lf 1085498367919390896) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 12885426181) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 104576584825608357357961242)) (node (node (lf 100615985504407) (lf 8121098305) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030849705) (lf 11275477032) (lf 132503030849705) (lf 132503030849705)) (lf 57729259970569) (lf 105784551419033653416149022)) (node (node (lf 12684861595) (lf 3260715) (lf 12684861595) (lf 12684861595)) (node (lf 31339772715033) (lf 105565196386356) (lf 31339772715033) (lf 31339772715033)) (lf 5302214727) (lf 13208364209916567371814))) (node (node (node (lf 303109) (lf 130307900350669) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 3309933) (lf 1368103) (lf 1368103)) (node (lf 7084401006900703232156) (lf 136354072559706) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 53332287348821)) (node (node (lf 1204243) (lf 136354878636214) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 1916933) (lf 1417261) (lf 1417261)) (lf 55530505183301) (lf 68725987057755)) (node (node (lf 88520954929301) (lf 3547567) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959840803) (lf 14630920282) (lf 3959840803) (lf 3959840803)) (lf 128107668971721) (lf 123710025212121)) (node (node (lf 10805829787) (lf 3506487) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297269) (lf 117659958689846) (lf 136901614297269) (lf 136901614297269)) (lf 16040845519) (lf 57731273498665))) (node (node (node (lf 40134926082057) (lf 9298240007367613317292) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338427555) (lf 3473785) (lf 127005338427555) (lf 127005338427555)) (node (lf 106115691405487) (lf 138553901154406) (lf 106115691405487) (lf 106115691405487)) (lf 66526963769417)) (node (node (lf 46732801155093) (lf 8389501021) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 12080701492) (lf 15906218149) (lf 15906218149)) (lf 8412634141899923931268) (lf 139103322218715)) (node (node (lf 32437673631771) (lf 3293455) (lf 32437673631771) (lf 32437673631771)) (node (lf 103366442524836) (lf 98966247473176) (lf 103366442524836) (lf 103366442524836)) (lf 129207314784459) (lf 6913040483)) (node (node (lf 123705863954589) (lf 3342663) (lf 123705863954589) (lf 123705863954589)) (node (lf 136901614182553) (lf 126456320278586) (lf 136901614182553) (lf 136901614182553)) (lf 8855446076609906966672) (lf 132506789404901))) (node (node (node (lf 1417361) (lf 1076488969238724782) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678565896) (lf 3506559) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691421873) (lf 123709622493337)) (node (node (lf 7822230220957683957892) (lf 1024113) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 15033491552) (lf 12819243183) (lf 12819243183)) (lf 127007083520195) (lf 9298167940976811344028)) (node (node (lf 837756402579759250) (lf 3277083) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579116744491030) (lf 100066832859176) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315497029) (lf 13134568226422339960868)) (node (node (lf 2886000675) (lf 3473749) (lf 2886000675) (lf 2886000675)) (node (lf 855787295844155546) (lf 116561655005256) (lf 855787295844155546) (lf 855787295844155546)) (lf 46734814781461) (lf 136905372803273)))) (node (node (node (node (lf 1335429) (lf 68727060930661) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 3391845) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399665325) (lf 123159664394326) (lf 103916399665325) (lf 103916399665325)) (lf 52232641470535)) (node (node (lf 1695903) (lf 1007699) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 14227767301) (lf 129204361732267) (lf 129204361732267)) (lf 5033746499) (lf 122610379350219)) (node (node (lf 6715326495144419672198) (lf 3187075) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607917) (lf 12215001142) (lf 132504104607917) (lf 132504104607917)) (lf 99135754527523827993837576) (lf 123710025162959)) (node (node (lf 14832378013) (lf 3244337) (lf 14832378013) (lf 14832378013)) (node (lf 35737953542169) (lf 119858847760436) (lf 35737953542169) (lf 35737953542169)) (lf 7449731143) (lf 16040927463))) (node (node (node (lf 1351813) (lf 139104396091621) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 3482023) (lf 56628003282983) (lf 56628003282983)) (node (lf 1564735) (lf 15705309280) (lf 1564735) (lf 1564735)) (lf 53332287348809)) (node (node (lf 3422740499) (lf 16712016057) (lf 3422740499) (lf 3422740499)) (node (lf 7315267629) (lf 16643981317) (lf 7315267629) (lf 7315267629)) (lf 97926681079912863791333380) (lf 68725718605901)) (node (node (lf 101715631349909) (lf 3227913) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339638579237) (lf 15302008932) (lf 31339638579237) (lf 31339638579237)) (lf 7969930299079227113608) (lf 123710025179297)) (node (node (lf 10671579287) (lf 3359035) (lf 10671579287) (lf 10671579287)) (node (lf 101717107875993) (lf 126456051843126) (lf 101717107875993) (lf 101717107875993)) (lf 62128917192777) (lf 66527500755017))) (node (node (node (lf 110512261243017) (lf 7449927727) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322021408760414342) (lf 3219847) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105015911309487) (lf 136355548954736) (lf 105015911309487) (lf 105015911309487)) (lf 123709622509781)) (node (node (lf 99516071190675) (lf 14020088513050138345532) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 12483354682) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 121510733455517)) (node (node (lf 50031738707987) (lf 3227925) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 109961363914776) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314768067) (lf 6913024035)) (node (node (lf 106113677893785) (lf 3490121) (lf 106113677893785) (lf 106113677893785)) (node (lf 9150449853405433495704) (lf 138550948364346) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 5704933395) (lf 136905372803303))) (node (node (node (lf 1679517) (lf 132507192107217) (lf 1679517) (lf 1679517)) (node (lf 128104447402121) (lf 1089553) (lf 128104447402121) (lf 128104447402121)) (lf 106115691323553) (lf 136904298930377)) (node (node (lf 47830433718291) (lf 991329) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452267) (lf 15436144742) (lf 16040452267) (lf 16040452267)) (lf 118211393151171) (lf 1826911)) (node (node (lf 2214830107) (lf 3178789) (lf 2214830107) (lf 2214830107)) (node (lf 12819292327) (lf 116559507521576) (lf 12819292327) (lf 12819292327)) (lf 14832738507) (lf 130307497435301)) (node (node (lf 11476967587) (lf 3408215) (lf 11476967587) (lf 11476967587)) (node (lf 35738222026805) (lf 125357748158536) (lf 35738222026805) (lf 35738222026805)) (lf 12544200349672429731908) (lf 9150666052579048063176)))) (node (node (node (node (lf 1597575) (lf 68726792429613) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 3539301) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100906021021) (lf 131955757547606) (lf 139100906021021) (lf 139100906021021)) (lf 12617969311018801217558)) (node (node (lf 139273) (lf 679987) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 14630469637) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 122060556427466)) (node (node (lf 7896026205551422750854) (lf 3260675) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855301943827497287824) (lf 12886089792) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128106595147973) (lf 1008928926708973774)) (node (node (lf 8117414157133615939732) (lf 3424565) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279119897) (lf 15704948788) (lf 66524279119897) (lf 66524279119897)) (lf 14027448519) (lf 128108608413863))) (node (node (node (lf 188423) (lf 139104396091565) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 3473779) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638576148527) (lf 126459138850916) (lf 34638576148527) (lf 34638576148527)) (lf 48934106505241)) (node (node (lf 10403111059) (lf 1024123) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 1187847) (lf 11879686315) (lf 11879686315)) (lf 117111747289283) (lf 53332555767837)) (node (node (lf 101715631349897) (lf 3244301) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339638464533) (lf 1917073) (lf 31339638464533) (lf 31339638464533)) (lf 8560262142083443753096) (lf 123709890896033)) (node (node (lf 14966579351) (lf 3522875) (lf 14966579351) (lf 14966579351)) (node (lf 106115288703129) (lf 138550679928886) (lf 106115288703129) (lf 106115288703129)) (lf 132505178595529) (lf 62129454227529))) (node (node (node (lf 237585) (lf 132507192090799) (lf 237585) (lf 237585)) (node (lf 31338833174565) (lf 3441021) (lf 31338833174565) (lf 31338833174565)) (lf 864796144299262110) (lf 123709622509769)) (node (node (lf 117110136283283) (lf 16980345020) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 13422878792) (lf 3154468903) (lf 3154468903)) (lf 56630151028807) (lf 139103322218709)) (node (node (lf 120407194837147) (lf 3227927) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772698647) (lf 123155503644696) (lf 31339772698647) (lf 31339772698647)) (lf 1053962173263995074) (lf 59930162520101)) (node (node (lf 7084274890716363292816) (lf 3342667) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 94905178115550791936065562) (lf 119859653066816) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6107586627) (lf 136904835915945))) (node (node (node (lf 385041) (lf 132507191877809) (lf 385041) (lf 385041)) (node (lf 101716705222793) (lf 11274616837) (lf 101716705222793) (lf 101716705222793)) (lf 106115288670369) (lf 9150593986187843240136)) (node (node (lf 47832446984211) (lf 794689) (lf 47832446984211) (lf 47832446984211)) (node (lf 8781505959783715651750) (lf 16107233392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486430125394151096454) (lf 53332690001951)) (node (node (lf 2214830101) (lf 3375401) (lf 2214830101) (lf 2214830101)) (node (lf 1515577) (lf 125355600674856) (lf 1515577) (lf 1515577)) (lf 15906513101) (lf 129757741613220)) (node (node (lf 29139809902627) (lf 3539287) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570860085) (lf 136352864600136) (lf 68723570860085) (lf 68723570860085)) (lf 12544200349672429617172) (lf 9150666052579047833768)))) (node (node (node (node (lf 873787397950718084) (lf 139104396091627) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 3457383) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139101174472877) (lf 125358956118106) (lf 139101174472877) (lf 139101174472877)) (lf 14564384919)) (node (node (lf 1187977) (lf 2039991) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 15301640197) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530236715075) (lf 120960977551514)) (node (node (lf 84628054252200188107210772) (lf 3416479) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3557187603) (lf 14228267092) (lf 3557187603) (lf 3557187603)) (lf 128107132035269) (lf 1004422578034032798)) (node (node (lf 2080595991) (lf 3359031) (lf 2080595991) (lf 2080595991)) (node (lf 94300641436780481776779288) (lf 102266795671606) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 14966972619) (lf 1908841))) (node (node (node (lf 1237127) (lf 9298240007368016167084) (lf 1237127) (lf 1237127)) (node (lf 100617059377319) (lf 3375481) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228341791) (lf 138553766936676) (lf 4228341791) (lf 4228341791)) (lf 53332287332377)) (node (node (lf 46730922074131) (lf 1007675) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686309) (lf 10201653272) (lf 11879686309) (lf 11879686309)) (lf 125907840344261) (lf 105181121531399715726917660)) (node (node (lf 7969822186296669536392) (lf 3162383) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363464594523139899412) (lf 16644186232) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 120410416455883) (lf 1013431976714764448)) (node (node (lf 53330676293657) (lf 3547567) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614280857) (lf 117660227125306) (lf 136901614280857) (lf 136901614280857)) (lf 132506252353741) (lf 57731139051561))) (node (node (node (lf 368669) (lf 131407411994799) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582308) (lf 3383707) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356260913) (lf 119311441666201)) (node (node (lf 117110136348821) (lf 909375) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 14362402902) (lf 7449468967) (lf 7449468967)) (lf 98530627489893313900199942) (lf 139103053717709)) (node (node (lf 102815008776339) (lf 3490073) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579666835947558) (lf 131951596797976) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436448837) (lf 13134568226422340206660)) (node (node (lf 8265006124671490523280) (lf 3342673) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 103916399583387) (lf 15705047104) (lf 103916399583387) (lf 103916399583387)) (lf 48933972369477) (lf 132506789388457))) (node (node (node (lf 9961593105864873607174) (lf 132506789224625) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 12214255621) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 869299194305052832) (lf 1794139)) (node (node (lf 84023517546408279781031942) (lf 8389533793) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 91882494649641645491191824) (lf 16912539772) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1646665) (lf 6376087631)) (node (node (lf 6241361941) (lf 3522857) (lf 6241361941) (lf 6241361941)) (node (lf 66524279136309) (lf 136350717116456) (lf 66524279136309) (lf 66524279136309)) (lf 8707854109071898132676) (lf 61029808365639)) (node (node (lf 55528357437477) (lf 3490139) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723839311925) (lf 123159530176596) (lf 68723839311925) (lf 68723839311925)) (lf 120960776315076) (lf 130307900137643))))) (node (node (node (node (node (lf 548899) (lf 129758144315562) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 3440993) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557187757) (lf 136353669906516) (lf 106115557187757) (lf 106115557187757)) (lf 1761367)) (node (node (lf 1433735) (lf 1085498367650955440) (lf 1433735) (lf 1433735)) (node (lf 1342097980676988962) (lf 12885991488) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 5033730115) (lf 104576584825608357357895706)) (node (node (lf 118208171548823) (lf 8120967233) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607919) (lf 12080021521) (lf 132504104607919) (lf 132504104607919)) (lf 99135754527527676485877828) (lf 123710025195735)) (node (node (lf 14832345243) (lf 3309867) (lf 14832345243) (lf 14832345243)) (node (lf 66524279136297) (lf 109963242962996) (lf 66524279136297) (lf 66524279136297)) (lf 6375989323) (lf 13208337187768711561254))) (node (node (node (lf 565253) (lf 130307900350637) (lf 565253) (lf 565253)) (node (lf 30239321546787) (lf 3342701) (lf 30239321546787) (lf 30239321546787)) (node (lf 9298023808194401632412) (lf 138553095848026) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 48934106603593)) (node (node (lf 1543675923) (lf 2039929) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 1917061) (lf 3020251173) (lf 3020251173)) (lf 55531042054213) (lf 51133398294605)) (node (node (lf 101715094462613) (lf 3383707) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840787) (lf 15033171985) (lf 3959840787) (lf 3959840787)) (lf 119311039013001) (lf 123710025212113)) (node (node (lf 10805829783) (lf 3522871) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719529) (lf 119858981978166) (lf 106115288719529) (lf 106115288719529)) (lf 8781650092566125297862) (lf 66528037642343))) (node (node (node (lf 79790579942186610048679940) (lf 1957999) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875298467) (lf 3506553) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115691405471) (lf 16108044400) (lf 106115691405471) (lf 106115691405471)) (lf 53332287234073)) (node (node (lf 46732801187861) (lf 8389500989) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 12214255623) (lf 15906349229) (lf 15906349229)) (lf 8412670170696942895236) (lf 123709890977949)) (node (node (lf 32437539397651) (lf 3326223) (lf 32437539397651) (lf 32437539397651)) (node (lf 103366442524820) (lf 100065759117336) (lf 103366442524820) (lf 103366442524820)) (lf 120410416439491) (lf 6778806339)) (node (node (lf 106113677910169) (lf 3375433) (lf 106113677910169) (lf 106113677910169)) (node (lf 7084382990303170461848) (lf 15704997946) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 5839167571) (lf 136904835916005))) (node (node (node (lf 1679505) (lf 1974385) (lf 1679505) (lf 1679505)) (node (lf 97318121824421) (lf 1105925) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421857) (lf 136903762026697)) (node (node (lf 7822230220957885309060) (lf 1024097) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040468655) (lf 15301640199) (lf 16040468655) (lf 16040468655)) (lf 118211393167559) (lf 9298167940976811278492)) (node (node (lf 981871590655615122) (lf 3178785) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819308727) (lf 102265856147496) (lf 12819308727) (lf 12819308727)) (lf 7315628109) (lf 130307766132933)) (node (node (lf 3422871587) (lf 3490133) (lf 3422871587) (lf 3422871587)) (node (lf 103366643761306) (lf 117661166649416) (lf 103366643761306) (lf 103366643761306)) (lf 51133264076821) (lf 136905372803241)))) (node (node (node (node (lf 1597573) (lf 62129722662989) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 3424613) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916399665309) (lf 125358687682646) (lf 103916399665309) (lf 103916399665309)) (lf 52232641372183)) (node (node (lf 1695919) (lf 1007667) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 14228168788) (lf 102815948431523) (lf 102815948431523)) (lf 6644392003) (lf 122610379350171)) (node (node (lf 7895918115861830975622) (lf 3195139) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607913) (lf 12482723857) (lf 132504104607913) (lf 132504104607913)) (lf 99135754527527676485877768) (lf 123710025162911)) (node (node (lf 12684861589) (lf 3309873) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023605) (lf 123157382692916) (lf 66524816023605) (lf 66524816023605)) (lf 7449862223) (lf 131407277777063))) (node (node (node (lf 1613957) (lf 132507057823949) (lf 1613957) (lf 1613957)) (node (lf 56628540153895) (lf 3359091) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738356244535) (lf 131956428636256) (lf 35738356244535) (lf 35738356244535)) (lf 66526963769431)) (node (node (lf 5570256915) (lf 16711884985) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 16644087928) (lf 4094009381) (lf 4094009381)) (lf 112713432342723) (lf 68725718605853)) (node (node (lf 119307817394325) (lf 3326217) (lf 119307817394325) (lf 119307817394325)) (node (lf 31339638579221) (lf 15435874321) (lf 31339638579221) (lf 31339638579221)) (lf 8560226109437932765320) (lf 123710025113761)) (node (node (lf 12819095707) (lf 3391803) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297257) (lf 15704965174) (lf 136901614297257) (lf 136901614297257)) (lf 101553901350691461298487312) (lf 66527500754985))) (node (node (node (lf 6198790635083801870468) (lf 13503521126143398363182) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707362447494) (lf 3375485) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 105015911309471) (lf 138554572243056) (lf 105015911309471) (lf 105015911309471)) (lf 119311441764553)) (node (node (lf 117108257235091) (lf 139104127525053) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 12885426183) (lf 3288719399) (lf 3288719399)) (lf 47833655337027) (lf 139103053766861)) (node (node (lf 10404224882845128286226) (lf 3277077) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 116558433779736) (lf 1499191) (lf 1499191)) (lf 981897982156300482) (lf 1876069)) (node (node (lf 123705863938201) (lf 3539273) (lf 123705863938201) (lf 123705863938201)) (node (lf 1531963) (lf 109964048269376) (lf 1531963) (lf 1531963)) (lf 6107619411) (lf 132506789404873))) (node (node (node (lf 1679533) (lf 132507192107185) (lf 1679533) (lf 1679533)) (node (lf 101716705222821) (lf 1187973) (lf 101716705222821) (lf 101716705222821)) (lf 106115557171377) (lf 123709622395033)) (node (node (lf 30238650343447) (lf 991297) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226791) (lf 1916935) (lf 12819226791) (lf 12819226791)) (lf 127007486173379) (lf 53332690034775)) (node (node (lf 1946378261) (lf 3227941) (lf 1946378261) (lf 1946378261)) (node (lf 12819292311) (lf 117659019165736) (lf 12819292311) (lf 12819292311)) (lf 15906480331) (lf 129757943210180)) (node (node (lf 11476983971) (lf 3424599) (lf 11476983971) (lf 11476983971)) (node (lf 68723839311931) (lf 126457259802696) (lf 68723839311931) (lf 68723839311931)) (lf 12544200349672429731860) (lf 9150666052579048063144)))) (node (node (node (node (lf 1335443) (lf 13429734148748914294828) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 3359079) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557138605) (lf 136353804124246) (lf 106115557138605) (lf 106115557138605)) (lf 12617996333166656798742)) (node (node (lf 270353) (lf 1666398938913718322) (lf 270353) (lf 270353)) (node (lf 129204361715875) (lf 14630821978) (lf 129204361715875) (lf 129204361715875)) (lf 111063963566275) (lf 999920078253801626)) (node (node (lf 1253401) (lf 3293443) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 13422362641) (lf 3691421747) (lf 3691421747)) (lf 128107132035271) (lf 1008928926708973726)) (node (node (lf 1302559) (lf 3473717) (lf 1302559) (lf 1302559)) (node (lf 66524816023593) (lf 131953475846196) (lf 66524816023593) (lf 66524816023593)) (lf 14966989007) (lf 131407143297191))) (node (node (node (lf 319495) (lf 139104127590605) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 3506547) (lf 96218610196643) (lf 96218610196643)) (node (lf 34638576148511) (lf 15705342052) (lf 34638576148511) (lf 34638576148511)) (lf 66526426882073)) (node (node (lf 84672462880915) (lf 8389615707) (lf 84672462880915) (lf 84672462880915)) (node (lf 11611234469) (lf 1105937) (lf 11611234469) (lf 11611234469)) (lf 125907840311491) (lf 68725718556749)) (node (node (lf 6789122479188201341064) (lf 3260685) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608782372) (lf 16107044881) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1663051) (lf 123709622460577)) (node (node (lf 14966841503) (lf 3178813) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184565) (lf 105565599039546) (lf 136902151184565) (lf 136902151184565)) (lf 132506252353743) (lf 62129454227497))) (node (node (node (lf 368657) (lf 132507192058063) (lf 368657) (lf 368657)) (node (lf 31338833174537) (lf 3473789) (lf 31338833174537) (lf 31338833174537)) (lf 864796144030826654) (lf 136904298930391)) (node (node (lf 99516339658901) (lf 139104060407996) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 14227767303) (lf 4228243499) (lf 4228243499)) (lf 56630687899719) (lf 123709890928797)) (node (node (lf 102814874558611) (lf 3277079) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307680279) (lf 125354526933016) (lf 34638307680279) (lf 34638307680279)) (lf 1679437) (lf 55531981545509)) (node (node (lf 8264866511433774596240) (lf 3359055) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 94905178124557991190806554) (lf 123158187999296) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 6107586579) (lf 128108608430249))) (node (node (node (lf 647185) (lf 132507057856721) (lf 647185) (lf 647185)) (node (lf 128104984289417) (lf 11275378728) (lf 128104984289417) (lf 128104984289417)) (lf 7121298999747529801888) (lf 8265118743802991411352)) (node (node (lf 47832447049751) (lf 8389599345) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 16643981319) (lf 1450033) (lf 1450033)) (lf 8486466154191170060422) (lf 52232909938767)) (node (node (lf 4093911069) (lf 3408169) (lf 4093911069) (lf 4093911069)) (node (lf 35737953558581) (lf 126455112319016) (lf 35737953558581) (lf 35737953558581)) (lf 14832738501) (lf 1062977070777794724)) (node (node (lf 55528088969251) (lf 3359067) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723570860077) (lf 138551887888456) (lf 68723570860077) (lf 68723570860077)) (lf 121510599237829) (lf 9150666052578913616040)))) (node (node (node (node (lf 1089541) (lf 132507057873101) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 3506535) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139101174472861) (lf 126458467762266) (lf 139101174472861) (lf 139101174472861)) (lf 122609976533143)) (node (node (lf 1319057) (lf 1892567) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 15301910628) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530505150531) (lf 122060489179290)) (node (node (lf 84628054252196339615170568) (lf 3449251) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3959873587) (lf 14362001425) (lf 3959873587) (lf 3959873587)) (lf 114912455598217) (lf 1843297)) (node (node (lf 6375596059) (lf 3408183) (lf 6375596059) (lf 6375596059)) (node (lf 106115288719541) (lf 105565330604086) (lf 106115288719541) (lf 106115288719541)) (lf 16040714443) (lf 62129454243941))) (node (node (node (lf 1368199) (lf 8855504637150434525356) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 3408249) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228309039) (lf 15705358438) (lf 4228309039) (lf 4228309039)) (lf 66526426865737)) (node (node (lf 46732801122323) (lf 8255135803) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 11274616839) (lf 12685025453) (lf 12685025453)) (lf 125908377215173) (lf 105181121531399715324264476)) (node (node (lf 7969822190145161576584) (lf 3211535) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464596172608667668) (lf 16912449553) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206509478091) (lf 1013431976714698912)) (node (node (lf 87045020344130017658339344) (lf 3195205) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288604825) (lf 119859250413626) (lf 106115288604825) (lf 106115288604825)) (lf 132506252353737) (lf 66528037642281))) (node (node (node (lf 630829) (lf 1080995317913796814) (lf 630829) (lf 630829)) (node (lf 89464347790445215167578120) (lf 3408255) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356260897) (lf 136903762043033)) (node (node (lf 6641530511650192507012) (lf 778303) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 14630469639) (lf 7449600047) (lf 7449600047)) (lf 98531217785703672605851654) (lf 139103053717661)) (node (node (lf 120407194820755) (lf 3522841) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579666835947542) (lf 136349643374616) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6241787981) (lf 13134568226422340206628)) (node (node (lf 2617548835) (lf 3375445) (lf 2617548835) (lf 2617548835)) (node (lf 105015911211163) (lf 131954281152576) (lf 105015911211163) (lf 105015911211163)) (lf 48933972369429) (lf 136904835899593))) (node (node (node (lf 1302673) (lf 1085498367919587536) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 12214902838) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 869299194036617376) (lf 51133398278171)) (node (node (lf 87421443301523) (lf 8389533761) (lf 87421443301523) (lf 87421443301523)) (node (lf 106114751783085) (lf 10200743953) (lf 106114751783085) (lf 106114751783085)) (lf 48933166964805) (lf 6376087583)) (node (node (lf 6241624093) (lf 3162411) (lf 6241624093) (lf 6241624093)) (node (lf 35737953558569) (lf 138549740404776) (lf 35737953558569) (lf 35737953558569)) (lf 1695823) (lf 61029808365607)) (node (node (lf 55528894308389) (lf 3277149) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570810925) (lf 125358553464916) (lf 68723570810925) (lf 68723570810925)) (lf 120960776315028) (lf 131407411765419))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 130857655943338) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 3514795) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557187741) (lf 138552693194836) (lf 106115557187741) (lf 106115557187741)) (lf 52232775720983)) (node (node (lf 1695879) (lf 1085497268139327664) (lf 1695879) (lf 1695879)) (node (lf 96218878664867) (lf 13422362629) (lf 96218878664867) (lf 96218878664867)) (lf 5570601027) (lf 104576584816600607743361050)) (node (node (lf 118209782161559) (lf 7584096321) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751766697) (lf 12080783412) (lf 106114751766697) (lf 106114751766697)) (lf 99135164195684672269221896) (lf 123710025195727)) (node (node (lf 10805813397) (lf 3178801) (lf 10805813397) (lf 10805813397)) (node (lf 66524279136281) (lf 116560312827956) (lf 66524279136281) (lf 66524279136281)) (lf 7449731147) (lf 13208364209916567142438))) (node (node (node (lf 1122437) (lf 139104127639757) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 3211631) (lf 56627600613411) (lf 56627600613411)) (node (lf 9298010295745849426076) (lf 125359358771296) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66526426882133)) (node (node (lf 1812111379) (lf 1693419987324829752) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 16107044869) (lf 7315234859) (lf 7315234859)) (lf 55531042086981) (lf 68725718605909)) (node (node (lf 119307280507029) (lf 3178761) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482805) (lf 15033573472) (lf 1482805) (lf 1482805)) (lf 128107132035209) (lf 123710025212065)) (node (node (lf 12819112095) (lf 3178809) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719513) (lf 123157516910646) (lf 106115288719513) (lf 106115288719513)) (lf 1712209) (lf 62129454243913))) (node (node (node (lf 79791760533807327459983364) (lf 7584211047) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6715398561535624495238) (lf 3539321) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115691372719) (lf 16644915320) (lf 106115691372719) (lf 106115691372719)) (lf 66526963769369)) (node (node (lf 83417800140907063963435012) (lf 8389369917) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8707709976289488486564) (lf 12214919222) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670172895966150788) (lf 121510733455565)) (node (node (lf 50031738724379) (lf 3178773) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167217803412) (lf 102264782405656) (lf 101167217803412) (lf 101167217803412)) (lf 129206509461699) (lf 6778806307)) (node (node (lf 123705863954585) (lf 3408201) (lf 123705863954585) (lf 123705863954585)) (node (lf 9150449853405433594024) (lf 131953878499386) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 6107603027) (lf 128108608659657))) (node (node (node (lf 1679493) (lf 7584211025) (lf 1679493) (lf 1679493)) (node (lf 128104447402149) (lf 1089543) (lf 128104447402149) (lf 128104447402149)) (lf 106115691389105) (lf 119311307448473)) (node (node (lf 1237015) (lf 1024065) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 15301927012) (lf 11745452199) (lf 11745452199)) (lf 127007486189767) (lf 9298154428528259072156)) (node (node (lf 981886983952629915) (lf 3211553) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416639127) (lf 105564391079976) (lf 12416639127) (lf 12416639127)) (lf 14027432139) (lf 130307766132901)) (node (node (lf 6644129827) (lf 3539285) (lf 6644129827) (lf 6644129827)) (node (lf 104466155389082) (lf 119860189937736) (lf 104466155389082) (lf 104466155389082)) (lf 48933972254741) (lf 132506789159081)))) (node (node (node (node (lf 1204359) (lf 62129722662957) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 3457381) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100906021045) (lf 126458199326806) (lf 139100906021045) (lf 139100906021045)) (lf 12617996333166656897094)) (node (node (lf 927837191354318982) (lf 811091) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 14362001413) (lf 129204227498147) (lf 129204227498147)) (lf 13356277955) (lf 121510733373595)) (node (node (lf 7896026202252887867526) (lf 3219847) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7084346957107568115856) (lf 12483436602) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 99135754527527676485861384) (lf 122610245099727)) (node (node (lf 14832345237) (lf 3375413) (lf 14832345237) (lf 14832345237)) (node (lf 31339638497305) (lf 125356405981236) (lf 31339638497305) (lf 31339638497305)) (lf 100949364644900102929465414) (lf 15638257863))) (node (node (node (lf 1105927) (lf 132507057823917) (lf 1105927) (lf 1105927)) (node (lf 56628540137507) (lf 3391859) (lf 56628540137507) (lf 56628540137507)) (node (lf 4362592315) (lf 136354475212896) (lf 4362592315) (lf 4362592315)) (lf 53332287348761)) (node (node (lf 10134659219) (lf 136904835801273) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 16912449541) (lf 7315234853) (lf 7315234853)) (lf 117111478853827) (lf 53332555767885)) (node (node (lf 101715094446217) (lf 3178765) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538661834773) (lf 15436226662) (lf 33538661834773) (lf 33538661834773)) (lf 8560262138234951729288) (lf 123709890961617)) (node (node (lf 14966579355) (lf 3440955) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297241) (lf 131953610063926) (lf 136901614297241) (lf 136901614297241)) (lf 114912858317001) (lf 57731273269289))) (node (node (node (lf 7379382255801213173892) (lf 132507192090855) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 3391869) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 864796144299327662) (lf 138555109113976) (lf 864796144299327662) (lf 864796144299327662)) (lf 136903762043093)) (node (node (lf 99516339626131) (lf 16980476124) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 12886007872) (lf 4228259887) (lf 4228259887)) (lf 56629748359235) (lf 139103053766813)) (node (node (lf 10404368998033204142098) (lf 3162391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772796951) (lf 117657945423896) (lf 31339772796951) (lf 31339772796951)) (lf 1053955576194228418) (lf 57731139264549)) (node (node (lf 123708011454621) (lf 3162443) (lf 123708011454621) (lf 123708011454621)) (node (lf 94905178124558541550665770) (lf 116561118134336) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5839151171) (lf 132506789404841))) (node (node (node (lf 918828892453732484) (lf 132507192074449) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121808009) (lf 10200743941) (lf 97318121808009) (lf 97318121808009)) (lf 106115557171361) (lf 136904298930329)) (node (node (lf 47830836387863) (lf 925793) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452263) (lf 1917063) (lf 16040452263) (lf 16040452263)) (lf 127008023044291) (lf 6510338139)) (node (node (lf 4093878299) (lf 3309861) (lf 4093878299) (lf 4093878299)) (node (lf 12282290327) (lf 119858042454056) (lf 12282290327) (lf 12282290327)) (lf 14027432133) (lf 129757943210148)) (node (node (lf 93469629776035) (lf 3473751) (lf 93469629776035) (lf 93469629776035)) (node (lf 33539064504365) (lf 15705112648) (lf 33539064504365) (lf 33539064504365)) (lf 12544182333624451366932) (lf 8855486620552901755048)))) (node (node (node (node (lf 1597587) (lf 13429788193594314162220) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 3408231) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557138589) (lf 138552827412566) (lf 106115557138589) (lf 106115557138589)) (lf 12617996332616565440534)) (node (node (lf 401425) (lf 2040039) (lf 401425) (lf 401425)) (node (lf 129205167055019) (lf 15033171973) (lf 129205167055019) (lf 129205167055019)) (lf 1613893) (lf 122060556427418)) (node (node (lf 13745439023113) (lf 3326211) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959857203) (lf 13422960712) (lf 3959857203) (lf 3959857203)) (lf 128106595147913) (lf 1008928926708908190)) (node (node (lf 2214846491) (lf 3506485) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023577) (lf 136351522422836) (lf 66524816023577) (lf 66524816023577)) (lf 16040730831) (lf 15503777959))) (node (node (node (lf 581639) (lf 139104127590573) (lf 581639) (lf 581639)) (node (lf 100616656707747) (lf 3539315) (lf 100616656707747) (lf 100616656707747)) (node (lf 4228341815) (lf 131956697071716) (lf 4228341815) (lf 4228341815)) (lf 53332287332425)) (node (node (lf 1220629) (lf 8389615675) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 1187975) (lf 12684992683) (lf 12684992683)) (lf 125908377182403) (lf 68725718556701)) (node (node (lf 7969714099905612644488) (lf 3293453) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608782356) (lf 16107315312) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1486230763086635074) (lf 1013431976714764496)) (node (node (lf 8191210140627843104918) (lf 3277117) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101716973658265) (lf 109963645616186) (lf 101716973658265) (lf 101716973658265)) (lf 123709085556937) (lf 66527500738633))) (node (node (node (lf 630801) (lf 132507192058031) (lf 630801) (lf 630801)) (node (lf 57727112224777) (lf 3539325) (lf 57727112224777) (lf 57727112224777)) (lf 860289795624386718) (lf 123709622509721)) (node (node (lf 117108525703317) (lf 139104060407996) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 14228185172) (lf 7449468971) (lf 7449468971)) (lf 56630687883331) (lf 139103322218701)) (node (node (lf 120407060603027) (lf 3375385) (lf 120407060603027) (lf 120407060603027)) (node (lf 30239992635415) (lf 126454038577176) (lf 30239992635415) (lf 30239992635415)) (lf 5167996997) (lf 57731139018789)) (node (node (lf 8265006124671624773776) (lf 3178833) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 105016045559979) (lf 125357211287616) (lf 105016045559979) (lf 105016045559979)) (lf 1744981) (lf 136905372803301))) (node (node (node (lf 385055) (lf 132507057856689) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 12080021509) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 869299194305118384) (lf 9150562459341049888920)) (node (node (lf 84022336846697872777953286) (lf 8389599329) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 26941189365801) (lf 16644104312) (lf 26941189365801) (lf 26941189365801)) (lf 8486466157489772093574) (lf 6376087639)) (node (node (lf 6241394717) (lf 3457321) (lf 6241394717) (lf 6241394717)) (node (lf 31339772813353) (lf 15704850472) (lf 31339772813353) (lf 31339772813353)) (lf 15906480325) (lf 1892455)) (node (node (lf 55528894275619) (lf 3391835) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738221977645) (lf 117661971955796) (lf 35738221977645) (lf 35738221977645)) (lf 119311307415701) (lf 131407546245323)))) (node (node (node (node (lf 73733) (lf 132507057873069) (lf 73733) (lf 73733)) (node (lf 8412526040113556504708) (lf 3539303) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100905971885) (lf 15705260122) (lf 139100905971885) (lf 139100905971885)) (lf 999917878962077846)) (node (node (lf 1450129) (lf 1892535) (lf 1450129) (lf 1450129)) (node (lf 1053944579064430763) (lf 15435874309) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042021443) (lf 1810525)) (node (node (lf 84628054252200188107210760) (lf 3482023) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3691405347) (lf 14362484822) (lf 3691405347) (lf 3691405347)) (lf 128107668906181) (lf 53332555735073)) (node (node (lf 4228112407) (lf 3424567) (lf 4228112407) (lf 4228112407)) (node (lf 101717107974313) (lf 109963377180726) (lf 101717107974313) (lf 101717107974313)) (lf 14966972615) (lf 66527500755045))) (node (node (node (lf 1630343) (lf 9298240007368015970476) (lf 1630343) (lf 1630343)) (node (lf 127005875314855) (lf 3424633) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228309023) (lf 131956831289446) (lf 4228309023) (lf 4228309023)) (lf 48933972287513)) (node (node (lf 29139004497941) (lf 2072701) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 11275395112) (lf 15906250925) (lf 15906250925)) (lf 125908377247941) (lf 123709890978005)) (node (node (lf 7969822190145161560200) (lf 3244303) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916265447573) (lf 16912621692) (lf 103916265447573) (lf 103916265447573)) (lf 120410282221763) (lf 1013431976446263456)) (node (node (lf 87046201075363972919820304) (lf 3342661) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 136902151184553) (lf 123157785346106) (lf 136902151184553) (lf 136902151184553)) (lf 8265082710607389065360) (lf 62129453998121))) (node (node (node (lf 9887797121271134814212) (lf 1080995317913796782) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826474012186542088) (lf 3441023) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356162593) (lf 123709622493385)) (node (node (lf 7822122132367603810436) (lf 1720442135247568958) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 14630838362) (lf 11879702699) (lf 11879702699)) (lf 113812943986883) (lf 9298167940976811344076)) (node (node (lf 120409073901723) (lf 3162395) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437233557518980268054) (lf 138548666662936) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7315529805) (lf 13134550210374361710628)) (node (node (lf 2885984291) (lf 3391829) (lf 2885984291) (lf 2885984291)) (node (lf 104466222637226) (lf 136352327729216) (lf 104466222637226) (lf 104466222637226)) (lf 51132995625029) (lf 136904835899561))) (node (node (node (lf 1433745) (lf 1085498367919587504) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 12482723845) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 869298094524989600) (lf 52232909905947)) (node (node (lf 100615582834835) (lf 8389402689) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 10201735192) (lf 132503030849709) (lf 132503030849709)) (lf 40136939708425) (lf 6376054863)) (node (node (lf 10805813403) (lf 3195179) (lf 10805813403) (lf 10805813403)) (node (lf 35737953558553) (lf 100067638165556) (lf 35737953558553) (lf 35737953558553)) (lf 5436465227) (lf 61029808136231)) (node (node (lf 55528894341157) (lf 3342685) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570810909) (lf 126458065109076) (lf 68723570810909) (lf 68723570810909)) (lf 118761551593620) (lf 130857723322570))))) (node (node (node (node (node (lf 1204357) (lf 1941613) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 3375461) (lf 125905424130211) (lf 125905424130211)) (node (lf 139101174472891) (lf 119861129461846) (lf 139101174472891) (lf 139101174472891)) (lf 48934106488855)) (node (node (lf 1433759) (lf 1007715) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 13422862408) (lf 102816082665643) (lf 102816082665643)) (lf 6644342851) (lf 104576584825607806998102042)) (node (node (lf 100615985488019) (lf 3162371) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030833321) (lf 12214255633) (lf 132503030833321) (lf 132503030833321)) (lf 99135754491495030974873608) (lf 123710025195679)) (node (node (lf 12684894365) (lf 3211569) (lf 12684894365) (lf 12684894365)) (node (lf 35737953542185) (lf 117659824472116) (lf 35737953542185) (lf 35737953542185)) (lf 6375989319) (lf 13208364209366475784230))) (node (node (node (lf 1220741) (lf 139104127639725) (lf 1220741) (lf 1220741)) (node (lf 30239724216359) (lf 3285391) (lf 30239724216359) (lf 30239724216359)) (node (lf 9298023808193998979228) (lf 126458870415456) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 48934106603545)) (node (node (lf 1812127763) (lf 16712016089) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 16107217008) (lf 4094042157) (lf 4094042157)) (lf 97926090784102505085681668) (lf 51133398294557)) (node (node (lf 101715094462601) (lf 3211529) (lf 101715094462601) (lf 101715094462601)) (node (lf 33538930286643) (lf 15301640209) (lf 33538930286643) (lf 33538930286643)) (lf 8560262142083443769540) (lf 123710025179345)) (node (node (lf 14966595743) (lf 3211577) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184567) (lf 125356540198966) (lf 136902151184567) (lf 136902151184567)) (lf 53331750412361) (lf 62129454243881))) (node (node (node (lf 79791760605864921497911300) (lf 7449927759) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486285992611741450374) (lf 3187075) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691372703) (lf 16913350780) (lf 106115691372703) (lf 106115691372703)) (lf 66526426767385)) (node (node (lf 83418980732527781374738436) (lf 68726792364093) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 12482723847) (lf 1433647) (lf 1433647)) (lf 8412670172896167501956) (lf 139103053766869)) (node (node (lf 50031738740763) (lf 3195157) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366241058964) (lf 105563317338136) (lf 103366241058964) (lf 103366241058964)) (lf 129207314800843) (lf 6913024067)) (node (node (lf 123708011454623) (lf 3457353) (lf 123708011454623) (lf 123708011454623)) (node (lf 9150418326558640242840) (lf 136351925076026) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 5704933443) (lf 128108608659625))) (node (node (node (lf 1417373) (lf 132507192107241) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 1187845) (lf 128105521160359) (lf 128105521160359)) (lf 106115691389089) (lf 136903762026649)) (node (node (lf 30238247673875) (lf 991345) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226795) (lf 15435874311) (lf 12819226795) (lf 12819226795)) (lf 127008023060679) (lf 9298167940976408625308)) (node (node (lf 1286173) (lf 3244321) (lf 1286173) (lf 1286173)) (node (lf 105015642742935) (lf 109962437656616) (lf 105015642742935) (lf 105015642742935)) (lf 13758980293) (lf 128108474179749)) (node (node (lf 11208532131) (lf 3359063) (lf 11208532131) (lf 11208532131)) (node (lf 1548349) (lf 123158724870216) (lf 1548349) (lf 1548349)) (lf 51132995510293) (lf 136904835670185)))) (node (node (node (node (lf 1335431) (lf 68726792429645) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 3506533) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021037) (lf 15705227350) (lf 139100906021037) (lf 139100906021037)) (lf 12617996333166656897046)) (node (node (lf 1187857) (lf 811059) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 14362386518) (lf 129205167038635) (lf 129205167038635)) (lf 13624713411) (lf 122610245001371)) (node (node (lf 7896026205551489900678) (lf 3227907) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855234388183685070992) (lf 12885426193) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119310502125765) (lf 122610245099679)) (node (node (lf 14832607389) (lf 3391797) (lf 14832607389) (lf 14832607389)) (node (lf 66524279119913) (lf 126455917625396) (lf 66524279119913) (lf 66524279119913)) (lf 14027448523) (lf 15638257831))) (node (node (node (lf 73735) (lf 139104396091597) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 3424627) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362592311) (lf 138553498501216) (lf 4362592311) (lf 4362592311)) (lf 66526426882121)) (node (node (lf 10403094675) (lf 136904768684216) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 16912523388) (lf 7315365933) (lf 7315365933)) (lf 125907571876035) (lf 68725987057749)) (node (node (lf 119309428007061) (lf 3195149) (lf 119309428007061) (lf 119309428007061)) (node (lf 29140480991253) (lf 1916945) (lf 29140480991253) (lf 29140480991253)) (lf 8560262142083443769480) (lf 123709890961569)) (node (node (lf 12819095703) (lf 3506491) (lf 12819095703) (lf 12819095703)) (node (lf 106115288703145) (lf 136351656640566) (lf 106115288703145) (lf 106115288703145)) (lf 123709085573321) (lf 66528037642341))) (node (node (node (lf 7379454313395251101828) (lf 132507192090831) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1384489) (lf 3416479) (lf 1384489) (lf 1384489)) (lf 864796144299327646) (lf 119311441764505)) (node (node (lf 117108525670547) (lf 16980476092) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 13422362631) (lf 7449485359) (lf 7449485359)) (lf 47834058006599) (lf 123709890928845)) (node (node (lf 102815008792731) (lf 3211543) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638441930775) (lf 119856968712216) (lf 34638441930775) (lf 34638441930775)) (lf 1053962173398221003) (lf 59930162520133)) (node (node (lf 123708011454617) (lf 3244363) (lf 123708011454617) (lf 123708011454617)) (node (lf 94905178124558541550665754) (lf 117660629778496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 5839151123) (lf 136904835915977))) (node (node (node (lf 253969) (lf 132507192074417) (lf 253969) (lf 253969)) (node (lf 128104984289445) (lf 10201636888) (lf 128104984289445) (lf 128104984289445)) (lf 106115557105825) (lf 136903761928345)) (node (node (lf 47832447000599) (lf 925761) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040583343) (lf 16107044871) (lf 16040583343) (lf 16040583343)) (lf 7896134315035445444742) (lf 6510338135)) (node (node (lf 6241361947) (lf 3227943) (lf 6241361947) (lf 6241361947)) (node (lf 855785096552431766) (lf 123156577386536) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832771277) (lf 127558718357668)) (node (node (lf 1351717) (lf 3490135) (lf 1351717) (lf 1351717)) (node (lf 33539064504349) (lf 131954818023496) (lf 33539064504349) (lf 33539064504349)) (lf 12544200348022960848916) (lf 9150634525732254580904)))) (node (node (node (node (lf 1597603) (lf 132507057873125) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 3424615) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472885) (lf 123159932829786) (lf 139101174472885) (lf 139101174472885)) (lf 14967054551)) (node (node (lf 663569) (lf 2040023) (lf 663569) (lf 663569)) (node (lf 129205167022243) (lf 15033475168) (lf 129205167022243) (lf 129205167022243)) (lf 46734143692867) (lf 999920078253801626)) (node (node (lf 84628054144109948558278664) (lf 3350935) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3557187619) (lf 14227767313) (lf 3557187619) (lf 3557187619)) (lf 119311039013061) (lf 1008928926440472734)) (node (node (lf 2214846487) (lf 3522869) (lf 2214846487) (lf 2214846487)) (node (lf 66524279021593) (lf 138550545711156) (lf 66524279021593) (lf 66524279021593)) (lf 13893198023) (lf 1071984270166769830))) (node (node (node (lf 1122439) (lf 9298240007368016167116) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 3252619) (lf 127004935774371) (lf 127004935774371)) (node (lf 4228341807) (lf 136354743648356) (lf 4228341807) (lf 4228341807)) (lf 66526963769429)) (node (node (lf 29138736029715) (lf 1007707) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 10200743943) (lf 15906218155) (lf 15906218155)) (lf 117111747322053) (lf 105180088500219139439820828)) (node (node (lf 7969822190145161576596) (lf 3326221) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363446580124630417428) (lf 16643981329) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 113813212455107) (lf 8302034753247350751392)) (node (node (lf 1318945) (lf 3350935) (lf 1318945) (lf 1318945)) (node (lf 136901614280873) (lf 116560715481146) (lf 136901614280873) (lf 136901614280873)) (lf 132505178579145) (lf 66527500738601))) (node (node (node (lf 630789) (lf 131407411994831) (lf 630789) (lf 630789)) (node (lf 89462576903014139050622984) (lf 3359103) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1581121) (lf 136903762043081)) (node (node (lf 117110136316053) (lf 909407) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 14362001415) (lf 4228243495) (lf 4228243495)) (lf 56630687948871) (lf 139103322218653)) (node (node (lf 120409073885339) (lf 3408153) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 15704719384) (lf 34638307581975) (lf 34638307581975)) (lf 7315497035) (lf 59930162274341)) (node (node (lf 8265006124671624741008) (lf 3244369) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105016045559963) (lf 126456722931776) (lf 105016045559963) (lf 105016045559963)) (lf 51133264076883) (lf 132506789388489))) (node (node (node (lf 647199) (lf 132507057660081) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 12080685108) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 869299194305118368) (lf 9150593986187843141784)) (node (node (lf 84023517438318590189256710) (lf 8389599297) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737416605737) (lf 16912449543) (lf 35737416605737) (lf 35737416605737)) (lf 8486466157489704943750) (lf 52232909938719)) (node (node (lf 4093878293) (lf 3506473) (lf 4093878293) (lf 4093878293)) (node (lf 31339772813337) (lf 131952670539816) (lf 31339772813337) (lf 31339772813337)) (lf 15906611405) (lf 61029942616103)) (node (node (lf 29140078370853) (lf 3440987) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221977629) (lf 119860995244116) (lf 35738221977629) (lf 35738221977629)) (lf 121510330671253) (lf 131407546245291)))) (node (node (node (node (lf 172037) (lf 139104127639781) (lf 172037) (lf 172037)) (node (lf 8412526040113757855876) (lf 3178861) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100905971869) (lf 131956025983066) (lf 139100905971869) (lf 139100905971869)) (lf 1777753)) (node (node (lf 1712273) (lf 1761463) (lf 1712273) (lf 1712273)) (node (lf 1053944579064422562) (lf 15436128358) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 46734412161093) (lf 53332555817045)) (node (node (lf 84628054252200188107194376) (lf 3514795) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3691405331) (lf 14630469649) (lf 3691405331) (lf 3691405331)) (lf 128106595131529) (lf 106389051217826615441096736)) (node (node (lf 6375858207) (lf 3473719) (lf 6375858207) (lf 6375858207)) (node (lf 101717107974297) (lf 116560447045686) (lf 101717107974297) (lf 101717107974297)) (lf 16040714439) (lf 57731273498697))) (node (node (node (lf 1122313) (lf 9298226494919463764140) (lf 1122313) (lf 1122313)) (node (lf 100617059360931) (lf 3449251) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115691405495) (lf 136354877866086) (lf 106115691405495) (lf 106115691405495)) (lf 66526426865689)) (node (node (lf 46731190542357) (lf 8389615725) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 12080021511) (lf 12684992677) (lf 12684992677)) (lf 7822338331541218279556) (lf 123709890977997)) (node (node (lf 1269787) (lf 3260687) (lf 1269787) (lf 1269787)) (node (lf 103915996881045) (lf 92369177608216) (lf 103915996881045) (lf 103915996881045)) (lf 129206375243971) (lf 1013430876934635680)) (node (node (lf 106113677910173) (lf 3211591) (lf 106113677910173) (lf 106113677910173)) (node (lf 136902151184537) (lf 125356808634426) (lf 136902151184537) (lf 136902151184537)) (lf 8855378520966094717072) (lf 66527500509225))) (node (node (node (lf 1286289) (lf 1080995317645164718) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582280) (lf 3473791) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691421881) (lf 136904298930389)) (node (node (lf 7822230218758660702340) (lf 1024121) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702695) (lf 15033171975) (lf 11879702695) (lf 11879702695)) (lf 118210990497987) (lf 8265136760400524181660)) (node (node (lf 120409073868947) (lf 3244315) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579666835849238) (lf 98967321215016) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6241755205) (lf 13134568224772871192612)) (node (node (lf 6644080675) (lf 3424597) (lf 6644080675) (lf 6644080675)) (node (lf 104466222637210) (lf 138551351017536) (lf 104466222637210) (lf 104466222637210)) (lf 51132995624981) (lf 128108474212521))) (node (node (node (lf 1695889) (lf 8892402629997261095088) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 12483338298) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1597507) (lf 104576584825608357357961290)) (node (node (lf 118207768879251) (lf 8121098337) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751783081) (lf 11274616849) (lf 106114751783081) (lf 106114751783081)) (lf 48933166948361) (lf 6376054815)) (node (node (lf 10537361557) (lf 3244331) (lf 10537361557) (lf 10537361557)) (node (lf 66524816023607) (lf 102266661453876) (lf 66524816023607) (lf 66524816023607)) (lf 5436465223) (lf 13208364209916567371846)) (node (node (lf 88253503491431971867082756) (lf 3277151) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 95509714830349899919622172) (lf 15705210964) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 120960574849172) (lf 130857723322538))))))
set_option maxRecDepth 524288 in
private def p2459143 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x226c54e89430f3a1ea43d188eb11d229c454c8a85154a2a0454a830b1a11367610987d9102e1db2650ca8d1942339a6cdc5f7068d328666d8d71155229d44758a81070a2a34533801f003a006c44d8a9d12863284538811f075e06dc6cd8aad082e233c468847d068615dc182818d00d9366e6b888df155136661d78d1a9b2f0ebc68a4ca18046007c4ab891913ba239c46f88e9154a2ab454a84171b2e2a2465085f09b2f299c00d86490da217ec46a80d91ae53656417806c9a3310041a049438456346248bc079122e250a6b8cd711afd364e1f883ce9b23284c52c89c2996f29f453380230042006c65b88cf11a2060c403857700da1d7c41a8a989a8b299c0118021003e006c2f8869d0d5e2ab446888cd07ce105c20d8419100e29d4036833b106617b44c98a99111a2474506875e9a7f27144b98023004200743cc8d4504ba143453885a91a7d363e24684f099d70c4c19b4cdb99b633aa6c6c40d11a5362e6b18cec9aaf057c1f24ceb951a33ac6ab8a809b13101c4684d87905601b24bcc41711a1248649089789b0b263419b4d83940e1d726c0cd01198535fe44b8a8c99db008c0108cec9afb12ec3b54d7b905e22126bcc82b110935de41488ce9aeb10fc1ef4d73905e3542633cc67132135c60778d6f913229e26b6cc6713bd35ae3a0877e9ad3134c6b3c7410f05359669c8a8899b703bc53c863319b5358e50489729ac30bac0464d5f93660ffa69dc021003a1e643f38d3a9abb293c4c74d45804600743cc8d450a1a356e2d48aa49ab31ea44524d578c3e299c00d8897155218fc322864715122a5454288df11ce2ab455286d10b761cfc2fc88d1039a12dc6854d558b761f9418588829aa72714504ca4f14113546418806c9a9f31dc4b84d4d9486352e502895899d733ac5464d498d9e12dc2fc4a3d923628f24aeca4712b9351e4778aa49a8b1f243f18a9d1a8708ac5384ceb91d633aa6a0c8f1152934fe3f18aa49a7b10341ef4d3b84ba29c269cc023003e34ca65bca67003632da69bc5b3110134d625e806c9a67170c2f64d31932609744bac91d12e934be449898d14b228aa696c70d0a8e1a6a695c40707bd34a625885f89a4f20d40364d2592422792691c6d9119929365278a4c9a43008400f8313066e0d6468fcc771319347648c8a149a370c2c23d4d198f56008400e8cdf99be097268bc40d119d3456185847c9a27152434d4d118d7a1a524cbc921132d343e1de830b04f9343641488849a1710640364d0994ce298c00d86510b76220c39e873f110a1c24385882b105a023403682ef031e11e2683c5ed1a0b247c4f14d038eba34062f68cff941a28a44f04cfd866e33ee4f18cf9940a265267bca4f13b933d664f899299e7296452b4cf199622292677c4d10efd33b63a0875c996f23441f188cf0dae15dc65b496f946e25ba675c897155126a649189a899d3248c51c88a499cf227c53c4ce5862a338e010801f066d337e66f89749393247c4e44ce1938e337e48e8a411149337640f88ce99b72264554458b89ae18342c5877e99b323744f58cd7947e2972379c5cb0de6135c3064cd587363342669c69d0cfd32be657898e99a3105c23e4ccf882e233a4c0ca271301333618a83f10665332e189837504560cdc3c1898d199329645094cc78bf617f41a1818f198b15cc0364cc389461d72660c7410eb532ce2b48cb2997f1dbc3b68575105a01b265ec76f0eda15d425f4cbb852e201265cc56b196f0adc036493b927630a265aca5912e132ce2b588cc99632824657ca4f147532b607980f118d932ae5a880c1171532a64cf8ca794522862646c0b50bd5320e0f78770927722c4617893b19061fe41478b25152e3234208806d0ad22332646c93b19061fe44588c8c994b0f7c0d986949947057c34a4ca18d3a234264fc91d14193276077835a99370dc464cc22b06b1325e5a8866f17cd325630785eb192332444f34c8392760a541478b2515c22a5c64188b1116e30bc60b815d02ae0234639806d0ffa1b2c2d08690991b233c6174c8392760a3c6418b25152e1a644588c2f191a1b340364c939232263c19a4c919246276a647c7710ed61f7410b4c79800a07f463c4c8d8d961a62645c6cb00d932062088c72927732045928a97116230bc64583e3116230bc208893a9917200c639841107c532065928a9719020604458893b185e31cc4014c878ffe2014161856b00d932065928a971902057c0a98c17116630bc642cc73119d320654b8ae1164a0f740d58c810ffe20142b58c850032321c0ab854700da02341608c8985d607b2643cc1702c622cc0c188d1185d32162a48c83916e305a640c1ab164a2b8454b82ef011a166c40188b1116e30bc60b815718e524ee5928a97116222dc6178c17081e1504036492f9276243602e890d125d31fe483800498fb15244014c7b800a31e602e8907148e24b263bca59133131d6509877e98e7209c412806c98e310041ef4c6f89462f9a636c22d045e31ae00280791216292449d4c69927601e2633c91b14a131965158a591471318e24787fc98c303442fe4c5f840a0d1262ec0d70bf9316e1c58b9a98b32ff43d18c0098af315c604864117c5315e315862f17cd31566298b9b07162df2629c37906fe2e02627cc4f18a22fd43158bf898a318dc3128c08989f300c60986211859) (ReplayFast.packedGroup 6 0x54056813d06e20f045808e331342247c4f7860f0c2a188c2648b150a5e1f6c26285289c670d741158e31912a2cb26f3c09b013201ec55a8e311bce2ce444c810f077204f26f3c0e5163a170c04f809b013201ec55a86250c1e279c49189db147217a424a8de7021e04f41b883b51c69379e24a8b1d0c4a38cc00a80fd15fa38dc6f38b1509462ca41a2821316020e5c7164de7813e026403f8ab50a6214a43cc84f71bce229271bc09f01320dc41ce8e35914a2c043cc87bf0a622c52719c09b013201ec55a810b02220e7c09e4e3181ca2c7403d8ab5016a02b408888991672189464ac5c3192938be6a18a389c5b1efc4524e2b816a03041a18b049c5303bc3074e2793b603bc49189e70c1d31fe63f83349c4b128c2f44e238b8617a2710c8430efd31fe6a1898c9237170c04f809914ae2974491891b13b627ac63f4e1f874e2c2270ec5c30bd5386e658875a9c331e74632c89318ca229270bc6c111a1385638c873a9c27153434d4e119a021d7a6b6cd6d1191383e04e809b00fa01ec23d8e0d91321152705c31b06b538263db8b009c0f134c3c14e05885210d423c84071619380e1cd847c9c0312843ac4dff8b9a24226fec5c70b9231ea6fdc11d1bf3266452c89549bef02d41a24df58c2213f408d490b9492242a497c92f00f137ce077835c9be30c4c1ad4def817a0cd2699c0c11a6524b6496805c9bdb1ba439d4deb8b8637a606085ea9bcf1f4c1cb8b009bcb1ed46f1c4a30eb1378621483dc9bbf34043ac4c7f8c1a17b426484950a5524264848c7e9bbb134c3064ddb948634142f54dd981820cd26ebc4a30eb233fc2f449cd948e27326eac48f0ace1312691cdd31a1620bc6914dd391a2233c36d8d729ba31d0461f884d188935e62dc8d789b9f0e8c11e827c9a17106c6854dcd8ae215b43b54dc99b921b5441988cc9b93349c6e44dcb839a1b5c39c4dc9919a233c36b8d0a9b8f32cc2a54dc58aee01b436b883e9b8715cc25f4dc1984a194c6054dbf9b7a2f9c3298be29b7b195c3348c089b7715cc2624db98136027c58e8b250ca61cf26dbc897151e2c7460388ed11c630446d88c149b5f36ac41988351b5d36d64768b349b671e64014802b150e1ee43b78a9a9b6336ac418882f1b5f322c0368dad883623426d5c8cd119e10646454da9871a369e020811e9b4b368c5f587b916e5368e3cf87a116cd36560d181af08f1322e3668c8a9b17166c2c788829aff0eec0e7813a9adf19ac39e4d65882e0d0a6adc7090e6934560e78d149aa30c2c3e688849a8306242bb8d509a7f0c2c23a4cdb910a331e171887a94e308cc13d49c79452271a48eccf714751de615f806c869f250c5368a6700362aa41a78cdb113229e445c88b1116e29f45568a9115421de453a83731502101c46888cf0d9a31ca3bcca6700360ee420688d1119e0d0c0c68c72869f2aa41a78cda8c0b33dc2f8434f86e235943cc8899112e225453c8a8d153a0d441a7834d0c0a29d41ba8a710fba1f9c69f8a988c0b225454e8897151a250c5368d5b0f3203945338a630046007c00d8cc71512170c3bc8a950c0a17b46a089e1150224740e78a0d027632dc6768d6f009d18163118605150a1f8465b8aa5140e21146b8c92314ae23723bcc5c30046007c31086ef0bda276c49189e71456295c30688930ef223726adc7990046007430f86670cde19b432d8a89150a2a545468d5b1a7135961b8894314da225c44a88af151a2a7430f86670cde19b46b28a89150a2a544ed85c309a61bbc49189e70c1934fe542874109a633b46738782996f1e643ed87cf196d336e66d8aa89a43248c509878299b7336c53a894314da008400f8897151a348444c889514f22a741898337131e264c4ca8919123a247c4b98a0d13c63594457879919da2a643ed87dd150a34fc5384d5b93ba278448c891d138a28346ad850c9a430eb41df83c114f22a045388895153a08ac2178d209acb187c3338d649adf1f7454c4d5b99ca356a6a2ca59140d34fe010801d04561eb412e4d3b947e27aa66dcd7f128629b41dc8021003a34ec5408cdb1ade1e6469f8899112a331c53c8a9d151234e44ee89e1123224744b98a0d19da2a643ee8a710456097269fc94314da0ee46b786670cde19b45448a85152a34fc6a24d6f915e2254333866f0cda2a745448a85152a134c2e18d450dde351e648860c9a8729644f34d3b9afe34ec6a04d3f93ba246469f8d6e9a83250c53683b91a8223c454a866d198e2a2469c89e1123a28346728d469a8322bc3368d409a7735fc4a18a6d19b7187c1dc88af113222546638a79153a2a243118a850fce350c66d4cc794ce006c06b8cc706860afc1a24ce79992281a66dc7990fb61f3c66d8d3a99cb1e643e487d5196f32dc54e4cdb953a362c54c49439ae22aa44a1839119ce29d265bcced1531250e4a18d711552336c010801f1b4629d447388e911be2a9454a8aad1b2a2a2469c89e113c6247448f8a0d132a0cdc19d8ce5111e0f9c65b4da39ae22aa4673c8e711d2237c5528a9519ce2ab26d0c2131b3f1f643b64d95955a2a5436888cd10322a82673ca670036339c36a86d700da3426418841d119d339e533801b11a2233420f841d1b293286269877e92872a346508ce71ae22aa41c88cdb0042007c00e8313066e263c48c89571476047c45281b70f32)) (q (ReplayFast.packedGroup 6 0x27c04d805f00c6018467cc73d0dc501860308e351671018667c8b3100fa0184535807f00c6207c3ff87fd0a96005c24782991a2e323a67cc07d00fe33e471a8b39112a217a71ac39509ce027c04d805f00c638d4720c73d0dbd38d667c86d11c822c926dcc54b100533e61ca84e7013e026c5308b390e7a39ba530c829013e027448cc7d511090e5659084e700be018c34e8a610e36246458e8db90c92194432a8b3916321b9458a8afd0b8a0e5473a8e351651278e4f18cf9066938d62e28e4f072a027c04e8829110a233c3cc8ddb160a105c71a4e758c3e1ed425185e91ce727745278e3f9476229271cc81f16612c36077837d1c5210bc71e835a9233246459c806300be298432f86e50cda2bf458c8b210b96187c03e807b0d3a22dc37a8e39160a334458888991612114c077837d1c5210bc4f489ef149e28144fa89a10d020d6c09f831b1a7a2c32668c09d01360ecc6684cd598ee276a48ccb210dea2462656c7d7110927ae1f388ce86af0d5c3c2493d86b632b41ac491f927a01e248dc4d30c2124665308b210b9622dc71f861f0d3a239c47588df166a2c4459e86d11632247c3358afd12361e6448c88a49237027c04e809b110a3964465884308f210a446e8a5d123628fc06089eb160a38a466a8b08923f2c6445186030c3e1a7458a8675123e28ec51c8a4f14b227744f385e90c1a125425184d316522cb44148e578f821daa71fca610c3e027c04e809b0d3a0dc469286d116320e5457e866b162a239c4758b35162211f44658417110a2c141c78b010fb21f3471f4395872a0e141c88b11161233545824a619642017c03186df14c21b8a724c8431c9129865928e6f1672198c3268b15163a172c37588b71b6a395c30f809f013a2cb4269860d13de28145308e731c9339244404e73813e027404d807d00fe210c43088dd103223c42148885162222b423d4e579cae39c64268b309cdf23a45924e6d90862202674cce91331384e00a815f1c2539862e58e28996b224c12e8cb51455139e73084e700fe01ec38b86bd0e3139867308b3d11be3912735c843100e2202734c85f0ff9399e06b813c9ccb24841304e6391c62c92730c4e700fe01ec36386d10e29397e09f86809c4313247104e5d816a39721e2c3c501ae0f2272ec4950bf935160fd8cc0992b35144cc44e7992a139c59288e91c89396e0fd875c9cb3027c04e88829caf027c04e87c9110539563e1885e9ca7201c3ac4e4b81820cda723c22b0f01139e64a84e71c8b225c59c4d1d8456224c3c08d1d1459343652e899d947e267252bca5d124728fc50b474d83f60ccc67a8cc28e4323bc58844e7992a1c0c59088b7163217143908e450dd21a747258b0511d62c447238b090626139c51c892313e628ac52b867f112614cc3a68b2d166239146868e519032393e4738b349a1b1ff4473884d16691d363a08b291662207c46787fd080e210c586843511b9139e34e8b191c8a32543818b210b8a22dc7258b050dd21c844758b111c8e2c241bc83130e9a2bf448f863b162a34344738b3509ce1f2c3f287d7165a2c04594874103f6224c5158923131a281c19b85e50eb9139e04f809d013201fc03e852f110a220c2738e0990322182686c09f01321e6429784e70c362cb46bf87ab1601247e04f809d013622943cc88e7166a2214465882908fa2ca41dd8e088e9b027c04e863f0182376c2f5879913b6278c491891f14562654449833711ce1d3459a8d0d1651391e34e809f013a026c7238e4f15fa18fc0608ddb0bd61e644ed892314ae239c59a88851106232c421847908522372727c09b0132393608283a50275376e31f80c11bb62292723c09b01320dc41c88e469c97391447588e716222cd420b88cf1c9320645984e4795fa041409d4cd5813a026c66a4e45992a018c02f86e70e061b9264ac07f00f61c5c38c87210d82325459e8e4391be2ce2720c8ff166938fe5948de7165938f64f78a05134138ee4f48a4f145938ae06083a11609379e2e184d30946183464885e8923318942e1809d013628e451d89231232279c4ee8e291c3a2c240608b05073611f420b8d2591be2cf264acb190132325404d8d2502762bf458e86270b861ba434e809d013601fc03e807b11322c2438b87191c521b044f38b3d1246276c70e80c11c562c144728b1108f6100422a4d25992a2c7458c86e90d3a027c04d809900fe2ad402f8a6b06e2379c5828e3b15fa04d41d683c1077e02d40708b0916022c4400a83131c7a225459684f7045614bc2178b1506b2188c4d18d251c3938f658c8b1d013e026403f8ab500c629ac71e8b29098a07ec19b8995123e278c70e8623162a1f3c27b85289c7b170c3ed87c3162a2cb431184d31a8f351c70e4e3b9bce2c142e186271c73030470e89db1c6f248c4f38e2911322c22719c1fb0675379e1b885c311320ee41db83b316122bf45808b1101de189c30789ef123e268444a8b2d045610bc1af4c9581ca2c6458e85c30dd21a7404f809b0132379c5828e33167218943078c9513ce02d4060892315fa276c51c813d0bd20dc424a88a50f3214c458a87bf16020eec71ac8eb162138ce58c869d0dd2379c03d8ab51c6622640874e33960a026c04c805f14d638cc07e83ad01c204f2719c0e516322c742e1809f0136026403d8ab500c629ac58481110626) (ReplayFast.packedGroup 6 0xff419a4eed83d20f7249ac05d140224d276dc6f50b961832765c6a117ed25664ac8eb9173e2b5458c8a8b077a225c5fa8ebd180a3b2c7768c01061611d423d83e708022e144718bf9039e2d2c02680ef06ee3b6a778c73311093bbe43e857111053bb65458b19077a3af47574ed5834e11ea765ca8b16320ef475e8c050fc63b1e4708c009d830c4c077837706ba38f43094ebd880e233c468847508ee0af42bb818900d928666028bf9080e3af4467495992b20ef46018b1915162864600830b0fca237c4748c0517f23b0475ec4071ae63ac60e684789d431d045fd4a1992b20ef44738c029217242c00249999d9611e24c7c29507b9256675c8b9f16322a2c75089590fbe3b0c5c2831314322d2c1bb8ebd06160c146008ec7180618cc4528a3b149e263c4cc83e7080a0ccc03681ef09721dba4ccceb9173e3a8450c8b4b01de25647618b8506ee0c4c3ef8ebd060a0c2c6008ec7180618cc4528a3914b226641ae822105fe2c64545847707be0f740db817d1d6201b413d84b9040e1dac410829a9d8f22bc3348ebf91da2fe275eceb9173e25647618b8514322d2c1bb8ea101de1f7c58c8a8b08ea11ec1f38405080606dc03684b91db63ac460188af0cd21dac3b78eb703a6208410383e5010e0a6a758c633114a353476a4a199d722e7c4ac8ec3170a0c4c3ef8ea10c062c6454580491dd2300c7588379114a28ec527898f14320bfc1828ead00da12e43b5876f104207bc103829b06660f9c1ee4ead880a072423b4eab87ce3a6605a8334943311d4763827e92b33ae45cf8ea116322a2c50c8b4b01de3a646018633070a229451d8a391486293c52c8a05131e26644ac8ead06160c146008eab11e63ace60284071d1623424ddca4913753ab675c8b9f08ea11ec1f38401036e2e1476a831306663af41ae4e9994323ae456a8b19151622543f388af0cd22fe4514830b1d5928a623a847b080210142018eb703a60f940438ee31d7e09da50cca8b1dd2300c50c830b18023a640248a291d653ac60248a8b189e28a47584eeb880e233a50ccee9180601245fd8eb9173e3a84301847508f60f9c20081cf170a0c4c627837914322292774c7e71dcf19bc4574ebd83de3af2755cc031d3323fc5fc4a298cd6073c09e8eab08ed286651d8a41149e28a44c78a19066607bc13f82750fa61f941108bfd1d323002772c0af02fe0382771c1e904393b8602481329dbf07ac1ee4edd809219bc09d4edb862609fc13e81ef04420ccc68f835c9db303bc5a54ed783de088413b4ed5807e01245a580ef070a0472769c0490a613aae0568eaa9da30acc1ee4ecf91d22fe2766c22d0e921e02765ceb707bd3b2614b83dc9d8f0f9c0f783329d8b12bc3b54ec384263462750cebb1d413b062dd88849d7f07ac1264ebd844209d275dc89717e93ae61d188991d433a846014e9f8b76073474f4eb7834205f40e94eb5838e05740da4eb38092073c335813a9d63300c5fa861f189e18cc5a580491afd3a96752877e9d5f23846024ead91da3002755c401080a0382754c54509253a9e2e58bf69d4b22343084ea38b76220a750c8e711be3004602830b080e11d274fc83911093a7625c876a9d370f941ee8181190d361e40387fe907320b46c34837906e01ac41c4e998e823a5e42287809d2b0c6c21a83ce9d2701a4033883a9d231b1c468844f8d2a1a441618181196601b2226c44f010e1132747c0ef0c621842746c6db0db201b2745c6d50dae01b2744c06900d61082743c6211c453a161a283410316037265eccbd1d0700ac3b74e818ae216f26ebc7411bad39fe1bd831b08560d62516ca2d112539f640c8b749cf7081c3b64d539aa614226b0c03b1ac139e62518bec9cef009c01585fc9c4b18d42e28e249ceb0c541898b989ce307ec7248d449cb71d0461d4e5983021a626b1cd6304b924e652389389c9333d41994e45891e1532673c77f19ce1d6271dc027031635ca66bc8931c76183249fc027005617fa07ac07901ea24fc513895294c30c541994a138bd2283667f875c93bb33e4306406399520d6202fc05f00c21b045928db500c2017c3638b1914c22ca472286c1164a188444a8b2d0d3a335c37787e11bce2c5202fc061167a017c35e8e6280bf2cf4722889509ce027c04d805f00c61a7458c86e70e7a187c336866915fa2c544ee88e11669277659685c309a62774594809f013a1f5444288171661277604f809d0e82128c3cf85e913b627744f08a59149e28a450989c5141a1dfc2848e351086010459a8b010fc6220a63aca5918e9279e52c89e70c21277e51f89de941728fc5054e45963a39247224e4f8e821e8472d4e499a4a01843608e6e934726e44d14e419ce2396271ac7411012378a70fc8430ffd382625185f0872b0eec239406189ce027c04d805f00c60e540308e409a2f18343bf8cf9994e27b2030c061167233e43688e6e80c333e43688b2500c223c45884cd7813e027403e807f1cb23824442406199f21b4459288ed166a22547028b210dda22dc50b88dd19ae018250bc09d013610a468b8e1f08f5018650b8cf900c22ca404f809d165a1d0471a88850f321f843bf8b1509a6225c58e4e35813a026c03e807f1196206423e886111523962702c09f013a392268bc09d0136381267cc39509ce027c04d805f00c633e2030c39509ce))) (q (q (ReplayFast.packedGroup 6 0x1c42799c08501021c5a798c4b70a5139c625685289a5739c46954f2f83620442027c099009d3cb64048c329e572e9c5748b7c9e532d3c0778ba29ce339c4604863316a13c9e2fe818d0bf13c9618782bd1dc70ac43ff4e718c5619145a64de7891e12c45784ae580262b92695cc2d182618b45ad4af997162e1c3158b9495eb01a40b04af18ffa2b344204aed8ee22b260f48ac895d307ec6664ae581a22b861a28343057e086256ec5490a821a2426085f895b30c541c38ad583f60cca568c54909252b363fe82b710092b261598216958b318c25e854b0ff92b060fc8cc0957b1e847384ab58c46379a00ccaa700312ace5478ab4955f2a2c5594a639506298a52cca7b14b1293e5578a4e94932a5c5244a479556291a51fcaa3147d28de5438a36946b29dc51a4a3394de28ca518ca9f146128be54d8a2e945b29cc5164a2b94fe28aa513ca93144d2ae621f8d2a940b29ac5024a0194d2280201bc025006d00b6532802c936f006c4db408d80523b8a027c025009d012e012804a809b0094026404581220112021c0910085011e0488046808b00bc0224043805e010a023c02f008d0046008808c801f003c046400d801a023200ccaf100312ad656c801895672b5400c4a63959a006252ccac50031293e57c801894932b8400c4a4795ea006251fcaed003128de5688018946b2b0400c4a3395720062518cae9003128be5728018945b2af400c4a2b95920062513cadd0031281655a801894032acc00c408381060062040c081003100f601e8018807700ec00c4037806e0062016c02d003126de5318018810b021400c40398072006202ec9b700b900164db8004925726dc4954079940201e2489ca011225245651389149223289c488490f946e243a4b5ca3712d5254651b8950929328dc4a44929946e24a24beca4912f9251e524894692f7291c4bd494d948e25324a0ca3f128127d65278a2c93e7293c4fa49ab949e26aa49bca59126d163652c858c937329644f949b1937226c24adc9b912b527e650289f893df28144f74893946a224a4e9ca33112525065178892926f28ac44949339462224a2c6c9d30b1901e64a0807880bb24dc02e49319262017248ac93300b9001648a80049227244c002491192220012487c90f00091d363dc874c99cf1d046734dd78f3e375a636c03318d9350604d8d409c6b1e9471a4ddb8722376a483c021120d3ba61e08ee89dbb0f0476e4d458f42351207bc03101ed0be604a82f88377024c0dd41bd812606f2063c01f018d07fe01081fe8403008410040f9806203e2118c0330461136601a84d889b700d426d44a9804612a2253c023094d011600e80448087007402145ab812e16aa023c01d008d031600f80c49dc70acc7714f2187663462761c3af1d853a0604f8e809b1f00f46c74dc38056370a6ddc02b1b7513de01e84f689df00f427744f3807a13ca27ac03d09e913c601e84f0898700ac261404f806e013a2dec09f0b79170604f85c08b7f027c2df40db804e036a06fc02701bd037601380dc81c3009c070430f813a0c3a186c09d06190c4604e831083a3026c0e841d78136075a025c0370095076604d81d8809b00dc02641d38136074a084c0390211042e01c810a821f00e4087410d80720432125c03b0495091601d8244822300e408844bf805612fa071c02701c5087e014821e83ab026c0ea424980760922126c03b0499091e01d8246898b00ac26244c180561302263c02b098d0876014821c843300a410c421b8052086a10bc029042d3ade04d8eb69dcb009c7724e458ace39126eac02b1ba93c66102820f0535241e3a087470e9200141008907148e25a24accb191516256421f84411e420c2c78c8c05080e23444678f171ae60ef436b8ecf18053c661858ad516322a2c46f88e318062fe41de88950fc63c644574f2196322a2c60088e111da30145fc84071dd63c844684f23809204ea790ce8b104e2ffa78fc5470d213c762a388029e3716b42944f198cda19a4026827d04fe079c1264f17880e350423e4f15880e385a789c1cf0e7d3c4639d8735039e19d2787c819119d3af60e4847c9d6716842c988829d3f21f42ca888498b3151c42b87fc945301242974a198a8e168a4ccc377193925664cc830b060a30044ac8a19112a300a50ccb19151623fc4798eb317f125664cc830b12b22ff462c8f0f18063af45f0499996322a2c4cc88951806239c46f88e9143230024ccc9590f322c645458bfd1e1e2f845148ebd1806316478983bb133216ec74f888508f2101441c499996322fe478889989e272c64545847508f6101c74f8c0511ea2fe275ec9590f322c6454583bd1d7a22bc60286691d73238c5fc4a2997fa3c3c5f089590f323ae456a8b1915162fec3ce8c03077a3ba4457866914513c4647a840718093c3e4ac879916322a2c3d287a90f3e30046018bfb06160ef423a8405080601b441c8dcd11093c36024813c932328fc4c84f0b8dea2fda784c17d08ed3c1e3778ec09e0b0a1c1784f0390421ff42b3876a9dff06b41ef495996322a2c4ac8c0311ce237c4748c01180a2fe418584071dfe11e2780c5cb17e93bfe0e68c8517fd3bf62dc873a9a83233c6a088d09df7206c40e806c9df30a3c1ee4939927201e277bc53b0ff93bd615b829a9d4b134c75242db85b60b641ac4ef3817a) (ReplayFast.packedGroup 6 0x220286bcc151c9a2d7286ac6251fc1434e0ef8200a1a3030408d434f803e00741a78ce3204e29b2867c11d219b256c4f841e183c2096281ed03d1fc141b649a906ca197073c7dc50c9829205140634fb9874a3ee2863c5ed218b34144e950c3839e1ce26ecc3891bb143061618420a17f144424684c0a17b1af42fd417582ea06f285dc3e714c142e636b88d0a16f1ce439f85930b7d42d61df8b56a16733ec2f650b192ca06f2857d08f103e017c4664e838cd2139c3ed8e831b921b5c6d6509d9eea1b5c84e50ad993e24ca855c1fb04b9349e4198d26a1533fec0fd8b26a14f423c60e8aa31b5d42960c2873ea147127c281508fa11e372e40f802900561dc2273c4e71b954286013802b15161b4430044e78136027c273873ea13f1b442fd4e4d839e1954726509d9eea321420c8e8a9b97026c04f873c9527372c0038a930d82425434a81c702c1426e01a80310c2142664928044a12f098412e82cb05f1425636087030e71424e343867f029205143518c7aa0370c541f7901aa12312944058fcaa11f337420d8dc8a11b071c23c42838d4617a2053c983014e0a0a845c38f070e2f72844cad91831421e06085eca10b1dfc446860c859f0b3c16c825ea10708ac7ae50818e9208943c0507f891e41f62b384c0925324a4498507ba0d6140a83cc5c50bd141be265906e859b0b3412f50778ace1a6283ac76d0ee21f6c25f5073871a3762838c899175941be2e6860ca0db2884409506b9a86270a834c89511322ea2833c5c30c1941961c68def1f462432831c741128141862c885c0a0bf198c8125053a0a61a4282ec8170ed5416e3b890599592200a82bc281079941560208508a0a706b434c505182fe02bc06d45a9806a00bc2d48acea09f207c469504d83e20cda825c81f0ee137be18a83ef1bdd4126653878485070a0c1e95047887210dc634504590222b027c6c31b1f19410e582800d0022003c51a4ecb8d5e3b2a820c189027940fe2c2848b18d540f60cc80a7029940ee3a087a10eb90b4e1698282a07326444d646b78d6e24544fd5037801e28b281ac00f148d40ce0ee82a3050540c605a83388147028c2e7860ea05f0c2423d502d86122212815c4bb0ee540a60828138a04f26546a5811aa04b12ec2fc502394c23e8c810c1f118f5407e2e780a70c1d407625a85f8a037030c19c50198b9202ec2f55017994e24ca80ac7410e99404e408880f18f540463d68784a01f2e4c4228b8ea01b1a741f388d0a01723444678835191540262518508a00f1d143a1890aa00b1bbc7f040f9814e03e238ec9951a9634144c989c7193e030431c804109463fe46d4871d0a19400e0f58298a00324a4112804504b93fae7f58c731b553ffe4f18e1c9ffb24dc503875a9ff7024404a82609ff3128c3dc85e9111a330a7fbc2cf05b209627fac48713e93fce2f484950ee13fc644b8c0e9fdf128c3b04fed908a2f5a7f5c6cd1b593fa644b8a8e9fcf225c6054fe59536207c5514fe3851a1ffa7f0c5c30c1d3f7e2e189409fbb0c541f78fdb81860cd27ecc1a708f13f5e008800d00753f56020825e9fa7205c7e64fd190461dc27e7c0410a193f363e0876c9f9707ec3b04e9181de2d72227c8d1089e233272cc6c711a22334161893f1d22396440f883300da06040c586990bfe3f262cc8e449cb31b1c46888cd058624fc7488e59031601b46598699015e3cda72cc2c30d8e24fc2fd85ff0cc615d4260806d091e39627e3c4a317053f163a3874918d53f0e1c78fa3862a3e8a7e0c3370bc322342f0875c9f7f347c56c4fbd99ea0cda67ec0c119fa37a27ddc5c70b9224227dcc105026d37a631c8de89f6f174c4874fb5902a01745114fb396562b9c4974fb183f639765048d5d0eba397419b4faf8ba227d27d6c229044a31aa7d5c64f0bf13ea63b7876b0582085a7d3c82910f53e966e685bc9f470fb47d0c1f70665371e40f8dc71d1a23327cfc5d30ba2051c6354dc7906a233c15f82b50ee21ffc40184b50b36371a7cec49503de1dba7cdc81f119a233c3b585731f33063c36f4f979f2e2fe43118be69f2f18843148be09f2b134c68b4f938faa1db27c8c3bf115d3e3e1ba8c989f1b10d41ad4f8b9c522eb27c4c439086e24ba7c3caab16723e046224f85829231ea7c1c563125916a62d4850a9f033dd436d86d918e6342c4674f7f984a302c3758c1896432c84008800d001e289a7bec4a9000a26f27bdc9a306b13de618a89f49eef243c4af4f75919a234420d8c72938332cc24985750ae6233226dc0350b02136c00289c09ee71ab47b8c4a50bd13dbe29a8f6d921e273a7b5c74113e93da62f589df13ed3d9e2e5860e9ecb3d941c9838b16bd3d965b2838f17013d8e7b18383071e2df27b1cb5f06f22d8256cc3e915b13d8645c88b717753d7e7af8c170dea30227afc6ed0dde301a7aec31b06b13d6e14488009eb3164c2ce852e9eaf0a5c74d4f5581b210541a14f5381de184a7a8cf5116c20e5c5a14f51870a0e0c59f4f4f8bee123c34c4f4d872e01041304f4b907201b425e87709e930ba417681ec9e8f0a5c77d87fe9e8b3bec3fe4f43811616644028acd05313d0645a8bc29e7f16742cc84929e7b06c40874f3b8b3a13da79cc42d086a2e6a79bc1ad02c13cb67968c429d0700a47414f35810e1c5a389c029004e0d12388c7130112)) (q (ReplayFast.packedGroup 6 0x3fa4539914b0dde170c77491bca15f001c004800b223e293c53d8a93152e29ac5138e59151646bc8d38a3514fe22e418d91b3215e03045378fe90cde1bbc2e191bd950e00ac0058009000e00a444a88a70ede28c454d84d322b71d0466b514f8dde00ac0058009000e00a446888cf0d3a453c44a876f22b628c28a7c6ef229e3f928d9c009000e002c88f8a4f14f62a4c54b914b146647048d4ca7f086a0c6c37791b2a297009c0128007077e225c09e813903860442857ca97235e0024003800b234e28d418d90af14de3fa433785c3150e452c4cd8cf71aba17ac8068334a2972a5c1df8009000e002c21a831b004a00a41ad835901ca08848d4914b08de09d451691bb845646f28a5c5c30dde46bc468869d1c3a276c6a18ddd237942be00480070016469c51a84350636452c19a83e711a21a748dd8de9215e276a8ddc00b0012001c2e191c0a2970024003800b086a0c6c4c690af98ee4712549c009000e002c8d38a3514fe22e421a831b2376468c54990af0ca619b48a58a8f1466289c07780c11c2e0d6c1f38c92a15f0024003800b234e28d48dd90f1146642bc4fa899b238b0d6c8e1c0ef2383225c55950af8012001c0058a3f215e2a6c3a091bd912a2a7a8a5ca7f086a0c6c0058009000e187c329866d151e28cc37a914aa1e30efc8784a93a346002c00480070b8617145598a270ca61c0c54951a3801600240038aaf0cbe428288fca7f14f646dc88f8a7711be468c555511f80160024003911f22ab237c523511fa3760fc421a831b0016002400391550ca6197c3368a8f151628cc07780c1223d45568dd84350636002c0048007237a45b40058009000e0ef41df8a3323760c6c8aa800b0012001c51691bb064a0c6c0158897151e03bc7d4835b1536266c8dfcd5d15d145561f8802b004e002c004800722a946f61f8802b004e002c0048007115e46f48aad155231d46f60058009000e45b2878c027004a43c28ddc027004a0dc41bb837914de2aac8dcc66d21e146de4718a96a36b268c1ae51b38c5a452a881c5c5220546c62338738a35f18847f451ad81e6183a8d5ca73061609e28d4c027004a0efc09951038182440a8d1c0270052468a8d3c0270052105c1a351a58c3e18ec32090a1152d468e1d98344a34310041ee519f85c60c3a8cec00b0012001c34e86c1144e466e2e285eaa333009c01281cf0cd604d28cbc6251c3946562ac855b1c45464e0bd81771c39464611c844506dd463e2fe8aaea31b0a543ff518b8d8e17fa8c4c42f06b1186e30d873c8e9f33dc4fa874f0bd1461e4748a96a30b20a454d5183804a00a48bd51818b7614c28bfc1b3035a0f828bec8eb148d45ee185827ea2f3205c3b8517791be293a736c74104563d744cd899f141225d44e38ca70eb2097c2868781100e0bcc2d28e6ca2eb1d0c3a289088e3b07ec38e8336a1d307ec87450b38946330c19b888d216545ce467917190322a8a8b7c9e30be139267248fcaa053009c0129028a2db238400c516b8e861d1463d50cda19a046a8b4c4d300821e6406086270b86264c4c68995138e350c6828d4b0a1637742f58da922cf1694374869d036e1cea813d027066d45563ea9155153531fe2e18627018231fc71451658c4e2c328b0d1611535458e09e813903460752830c52d20c214c28a7c00b0012001c55a8a9f0f92453a8b0c74b1fca41d28afc4a322bb07ec509515b956a2a6a8acc22b1459455e3c180ed1f5945560058009000e1f243f187e1146228b480a8a86a2a7129424e8c7aa2a318842e18e29192237a28a7c8ed003145362cc8698a29729ac0058009000e03bc1ad89a113de38a47f085cb155e396451351498c9217ea8a3c823104201b28a2c22b0e8e0d74078890ea2870ee48a0c0d7068544fe0348067107d44f63088cf999f21e0a6c8c4d30f5a01043c18d910a15117611580ef09a61eb40208e8f13da27c44ba895b1346097c08e845d06bd44ee3f08530a0d7134c31880411d1e41ac285513989aa135c635441d883a107c0364cc5919e233420e841f19891de646788cd0eda063c3bc445b93b6279463b895b06b6116c08c5133881e1044899513786b644d64d18892a2673a340368575119944c672c86c711a2233420784110aea01b2897c5c50d3e37a2843c5c30c4e421a896c5c30c4e03044f185eca25716ec2975129891a13da893c5bb0e7d449650a8780a247060c1f151218c4e37aa88fc35b1927324c4cd511d87be0f9415a8426a2370f7c15a83e49d2f1e6c3a08d450456281c6648e96a2330f7c1f182e71de9445e109876ca22b282c4c8875b2227223c1995111a17a1af4828869515ba1a62887c1a703a144361d0839f1a55442e25185c5215b42b43ac5109964a003c0068a4898f307d463c51078e8a0c5c4fa419f806a24340cf510598ee24dc1ad83590e8e039c0758c6ca2070fc43529101866a33ec2f550ff8762346287ec1a90211067e2c3819f18d10b5e1ad82d706b943ee2e684cb0c2143e605b8319066934d62fd85fd031e34d287bc0490a5943d63b287670af143ce0078011007143c60e7813ca1df062c21250ed831e10926adc5b31ab543ae3238631182543a619b8cf52075439e25e8e56a1cb1bd46054d85926e3612871c5b90e7d43860e783a50279437e1848478a1bb171434050db8eb615843ae50d98612) (ReplayFast.packedGroup 6 0x1c0cf8a6f0c0619b454783c1145a0c4c1b98a7323760d62539c6c1119a29cc4cd8d5d066607ec7f24f8383ee40821fbc3f71fb5133e37e84cf0c19389e0ef800b0012001c22d8a469c1328e46a18a41138e134c6ee85030dd2169439a4deb833e29bc3308e76951f009c0128007027204f4535c1a30221116e4758a82833f001c004800b03be2a0c8be81df1506001c004800b033e293c22d88fd152d067e0058009000e47040ef8a8308b62a5c53d831300160024003862d033e2abc5358a270b961bac586419f94f603bc31681df150606e4189837314d2006c06085c30232255c4aa8cf71aba31dc6a18deb066a0d6c16b8fe10c221ab435883f5033d116e53d831303be2a0c1b9800b0012001c44b8a8f01de389c8d180c10c4e116c63f89e3066a37d4374869d132a28dc6a586691c11116e44b8a8f1c4e468c31380c114f603bc18981df15060dcc539845b233937d62e18627018237d2713ca7b112e2a3c077831303be2a0c1b9800b0012001c52783f91c4e187c32f866915162a1c06085c31beb44b419a898d132a350c6a58df49c4f077c54180070012002c52783f914f6225c547831306e600ac0138e270d3a463c4f1c0c10c4e278c6f54e2783be2a0c1fc8a7b112e2a3c077831306e600ac0138601151603043138c7f066a1ba44ca8d4b1c1304640db873894e7002c004800707ce0fe44688a4e936b18f470441df94f6002c00480070052077c7c18aab1e4228d45398a4f080e234434e89b52346385c8c38a271466470454fc5c50c4e37ac37a8e26936b077c0038009001629cc52784071f062aac46880291e4228d453d802b004e26d48a58a330bfa2a5c34e800b0012001c5459013238126d654b89b51fd11c76060871c936b187c20388d10d3a0024003800b00523c8451a89b514de199c3378a8b229e2a1a4dac6ef0626002c004800706ee03bc8098aaf14d6289c45b85cb0c1e27a44f889a306b627cc4da4a738012001c0058f83155629cc55791b70056009c32f85fc94e73e0c5558a730c3e42bc54786210c4e2a7a857c00b000e00248788a37230228cc31c8a97234a42bc8b651a58016002400391858fc245b2878c61f0c6a18f454fca9721e229ba539c009000e002c01481df1f062aac7908a3514f60c4c5398a9b153e28cc1bb80c1230a2a1c8d287dd0f8628b451880410456470c6fcc11b1bf20d728d2d1850baa002c0148cbca24b08ac89251998456462e2698ec0a30b00ac01487db0edd404e3779150953f3e0c8098aaa94e70024003800b0052077c7c18aab1e4228d453d831314e628444cb8a9f145a0dd40fd8337018229bc809d187236d2a7e0058009000e0ef48c24a738012001c005802903be3e0c5558f21146a29ec54f8a6f077e4604543901314e646168c2916ca30f19b4878501389460c4c5348a6500360dd40fd87b9198642cc7e587450e86030c05d9012a3030efc0058009000e19bc8b691738fc222ba54fca7b0012001c005802903be3e0c5558f21146a0c4c1bb80c122e62a7c8c38a2d216628dc3e7802b004a238c4708a97154e19a48c050b383f61ee485951878016002400383bd0fa2460c8b6517391c22a9c8b98a73077a46163f19182a2e71d040608377062607ec11587a1066e264c4c68ca718ee1e0446c8358a2b302940a54f8391be3e0a88fc43d01d60d6a857c02b004a16ec3288530a07f1f643b94f8383be002c0048007149e101c4739173154d36ce4e9889313ea34144cb8a3b0bda0cdc3aa88a494d700ac013918a936b1a04214813f07bd0b6e1ff89151369077e53d8a7f223e077c16d461b8ac61d8216dc2db14de002c0048007148e293c8d38a3506f23e0c4748a97039e009c012903f134629148578ab30caa04f409a83bb145a29ac0158025001600240038db3114a469451b85bb0c3614a26d9c02b004a1e648c08db2a15f00ac0148625114a239c3cc8aa70ede2a6c3db8a730776460a81fc1cf0012001c00591a7146a0de445c8435063629a45328027004a006c1ad835901ca04cc8cc813507762a1c30f8655145a2a3c6d98223044e170c07980f1114a28ec51c89f519e6350c4738aa7207e237430685892143132c635503f94d2299400580090036001c37a86fd144e31a43609007230a23327c1d1870c9b001c0058009155e198485042db801600240038a47149e0b6c55788e9152e1b4449f42db800e00240058a4f148e0e148d38a35086a0c6c01580290c7e030432683591f060b6c54d88291f9a1dcc51887d922b13e0e0058009000e2a4e5238a6b91ce0062326c99b19ee357419a83e711d22a5c8ce88d085b70094014822105b60cdc6ae8a3b114a1e643db91aa85b708845348a65004a002c004801b000e00a40ed81fd03f629cc18582790f321f943e688a5150e28c451d84a30e82282467b8d5d0bda17c43ac8fdd1f763e0a0efc0070012002c88f8a4f14fe29ec8d38a3515262a5c53590af06ee46a455981df155e193473b41df86ee1bb445c8435063629a4532801b0d3e17146f48cfd13b633cc63b89b9126e23741ad867f03be0b6c07580e7207d42be53d80070012002c88f8a4f15262a5c53586ed14fe22e418d8a6f1fd2452c2e5861f0cde46f2535ca7b000e0024005911f149e2a4c54b91a7146a29fc45c831b14d6289c72c8a8b235e42bc1bb837514de)))) (q (q (q (ReplayFast.packedGroup 6 0x453434a4a3395fa003c008800d146544ce189915aa2630c4c1b98358a1e7062c06d509d80be39da841d00b06b20d6c11580ef16a940a65c98b81120a2e2a805cc0d21062ee27f5c51d1b8533162518dde800f001c6624fe9800e44c27ebc00722651076003841c9f03001c8794d27800e349a7bac007228d32160038c849eaf001c7c04779800e1de269ac0071a69113e003844e9e97001c8054f47800e3faa6d5c0071b553d160038fd69e67001c7a54f17800e3dd26e3c0071b8d3bee0038f469d37001c7ab4083800e020a746c0071e653a2e0038f448103001c0404039800e00e2042c007010900ee003803a807b001c01e4d41800e3502742c0071e2d39de0038e8c9073001c41c4e09800e3a2a6e9c0071d3537260038efa9b8b001c7424db1800e374a6d7c0071b8935ce0038d729a47001c6914d0b800e36ba678c0071b9132fe0038d0a9973001c6d84c8b800e322a647c0071971321e0038cbe9903001c647406d800e01b263cc007190d31ce0038c729583001c6404aab87ce0ce2553c18f03060f82551c57509812a6e3328134952f159c2a54a8b853e0b12543c2b3053129a60c2847894cb06240e941f9882e07e2502c18302c507e64678a3f14ca291c40c801903f2001c40c8019140a209c74588ff149129960038a0518e6107c40f882711a228d60c6893f86860d1c1db82188e27001c84e464d894a127463c458783a21cea22dc84d0f2d07e64798901149e25e4531419f8c22161c307402599822b04012406584523fdc3c0402b8c1e067c08c402983f200960f98c7a803707d418b833680170e8c1b7400981de0462003c0070012002c03280251fd2291c47388eb154e298c00d83a322f9006e0048007001646ec7f48a4711d6298c8d38a35004a23a454b88e7154e16ec3898a9b005228c43ce87412306180c22d8a2d071e22945208a39194e350c00d802b09923cec3bf873511ae1b44360860d15161714513401b8012001c00591bb1fd2291c4758a63234e28d43898a9b005228c43ce845b071e229451d8a091a8a07ec81d85611aba33dc4748a97004a460c534801b0cba19ac5458a330182127419b833b22ce464c157892c805300a444a8aaa805300944738aa70f9600a44268aa2805346ec4748a97004a239c55385bb22e221ea012c0070016002401291bb005219347f49029152d00a6004800700163fa452388a32376001c0058009004a2abc8c186031cee24fc3688676804b2a1c8dd91830c06116c3898a9b00ca002c00480070baa170c2518fe9148e1ed444e8a3111d623a45318a97234e28d40148025146619d41c88ddb114a1a7470440298012001c00591bb1fd2291c03288eb14c6469c51a91830b86116c3898a9b06e20e941d18a33237a28b2013c91d0bd900960048007001646ec8d38a35152e3fa452388e7154e1c4c54d87b508b6009c01281cf026603940148a2d071e33c4532402980ca0094014830b04ea0d9c23d4a658e262a6c0058009000e3fa452387b52306128c2e191bb117a116c532801b03f60e3c7e59179198646944528887111e1d1405d80c3147628e4488874f1a8627ec2b191610d7146f606091a4a377001c004800b149e019446f91baa36f19a48b95183800e002c0049183156540a64748a4694df1f8c457445b80ca002c00480070c3e46f45378fe9148e46dc5599029074a116a8dbc00b0012001c7f48a470c4a46dc55751bd80ca46dc545863f2377226455551b78c3e39da8d9c859231946be0208fcf0afe14228d5c1a9021546a6434873aa34b1ee42518d012165468e0fe833aa31f172c375860c85ef0bdc0fc825880571c4c0158025231d46763d084d3094641528c7c5290a5a16ec3f5514b8082452a8c3c3e9062a2af28c1c89f00c946061fe80bd067545f63f29182a2c3172c8b050b383f642cc4478cc2a2f312643a1875ca2cf299400d8319062e24228b0c6f50c1d06e60dc8118a29f2494021514b899a1422878c5cb0dd6183a857c5c30c2140864798018a0271a446e5c5a10ff91c4e0058009000e3fa45238dcb149e23cc3898aa69fd322640324fe5874a073c23947138e262a8a7d0c1c70e6d3dee0f181db0665372e6e58aa29bdb0d6c71e861095070c7c2e489f48aff15fc2d54a7b892e31ea53bc4a31bca22342f64713805600a48bc41df8082266c4cf89a119ee271c6a589ef1c463f3c08e91671fc1067e0db8dec80cb019453b81df150629ec0058009000e1c4c18d8a2b033e009c0148deb881a0d1a389c71314f6077c2178a828e27077c541800b0012001c0cf81df150637ac00580070012077c541871314ff23bc00c47139f422aac8d1806514ee009c0148713068e103453f800b000e00241a283b7145a29ec44a8f7b14622a6c115874106b2266c45c8a3f13ea20642e288cd0d82289a7edc6271c513e860ef845a8e27019453b83710e253dee01580290faa1dba713c5c50d4a17aa032c1df150601946f5c8f1152d0fd61fa8fa0951f224c1158f7a80cb077c5418007001600240328ab3112e45f2539c2ef08a501960058009000e077c5418065033f2394527406583be2a0c53d842f00160024003819f14de389c301866d151e0f045168deb1516170c189837300ca00a45398a27116e2254518822b06b2266c4fa874122c129ce71381df150629ec217800b0012) (ReplayFast.packedGroup 6 0x37244405241900e375a91fc8f9172548f611b827aa47710d491cc9f5246f296c46e5235857e0f72919c05f0a9215040ab815f00da3224041523180be19a447288e117022e4c3f085bb22e60efc1de804b200948be25186230b861d046ee922913d148b64708b92a457128c31185c30e82134c3cf922913d228546ee88d70efd48a65048cf70eb223042f4522780be1f842dd866922e61cd41df83bd009644ec297848d1b754896251922389a61e7c673446788ce1cf2910c5c30c46375a90fc7e10cd2149a90ecb7f06362df2404cbc5177e2d8c5e088091731486e5df81fb16c53cae7958b60a4330dcc1c38b60a42f019c373521581620582909c79f0f362fba71acb93170a2e3c71a8b829f03017c0068f809d973b2c5fc86a5182d48462b786e6a41f163c2b285c0a41b375434d8691030615cc373520b892a393a0dcc0c1071206e2904c18b084d24f62e1862119ae224c26b84d5134624f2015c3130b8603bc060862706ee32744cd89a119ee352c4f785eb0d3a00aa649cc931939481e02f800f00220034527520589ee480e296852f0ada13128f1c04904fd424e024827c9d2f0bb4598c05f166131fe45d90929013202474b471d871a1c7222ec63108b91f461be87d090bb0c4c63f485b80be05fc03646e190b6022c42e46dd8dba01a437050938b8a424a859c7b921651c763dc871c80530084014464d8042193222ec37b08b944e601a91389f5b00cc7d6519d8a6e478a8c3c6272339440e18a91029b2318c46c84c7f86ee31fa7d9ca9d1f65439e1c3918687eb0e1c1fa50919056439a3d9c7b32121136e24484da9e8716847a14f4d8f7e3d32822c7a120893a5645c8e94a3230e8c8c851f18c92427a07cc19901f1400e1729002963b165c58e4a8783d22a1a87ec0b121f947ae24a8526a35714b42c885309e8b017c007800d002228c2737c05f001e00340088a629cc702c48d54e3196f208f461f4d6180be3582598c00f1e892ca600b82169233256c4f2409f83de12543b9409d94763574530407b886a3d72031c013041a371202fcb3100be018c594809f013a246403d4b3d95920f72598cb3100c62ca440f8b3c9a6301046988e4a967b398c59e4e0f81820ddc19a4e0b81ae36d61da83449a9f46d450e4cd18faa22ba59cc37503f63f2c67a8a60966b07a410c4b25852e1ffa588c01301c12c262158e0a96030ed433280d71e19285e00981e71b892666189835c80c7018c02fcb3900be39ba04dc35d1a9e097203fc313133101f6260801501b5018e718806300f7017c6da8b2480c701fc03e807b23e22c447318b3d19a2410c50b8b35013a026c031847d080e383a031c371074e0ef45848b0123d60c4c3d080631c81398e02f8e62966b017c5928b3511c62cf28f8c05f11e22c92802d13b225214ba721cd5d067539063a087809c0b087c0f64de78c42401259ac8451c0a2cd26f1c8a70bf12cb613f827d03ce087258ec49109e12c6640c88cc962b1bbc3168c9d15fb38f47a94ab187f20c4c19a4a6785b231a2273c5cb0dea3772030c4b51bcd017e02f8b1900c22cf4273865f1c85017e0308b3d00be237c273866d1671023e359849f0bd1017e0308b3d1c86139c58e85c315fa189c0308b3d013e027404d807d00fe017c334873b162a1ba44708b35011e221444188071c822cb44308ddd102e27a45948a090e821e7c6f1408f8f322c7457e86271562023c53386690faa1f8c3e48b1516522c04596919d1ca3134c8ab89c29c730df406083f90626324c3e84e3781da1bfc3074d25841a0d1a58ecb1d1a4a47c459c4e2b83de0972692c0611a492c1606e83468fa310bc64e47218a921a42030c0611672480c7288b30813338bc452406189ce197c58c8653163a19b457e8669162a480c403809f0136018439d86e90c3e027404c807b00fe1c6470b83e71c722ca42518b3110322cd43d88b051c561d643b087410e4207bc5968b010fa209fa715c5c31c6e281a390c3e700fa01ec03f888f0e42410c1c6912c8e4333443904b058b860dc47158759111e44b45828cd107422c445868b089c57170c5038a0f1a86341471485ed1c562c22901c8cd00c31b04030520182be0f8a8ffc12f01c547f6112890ea3f7170c7ca51f982be1a628fbc6e91a8637728fac375157947ce50489e8a3e3194c27351ef863647b64fa899b193947ae04e8099044208ac58083bd0fc609f2826c317209947a609e813b015a04428f3c0d70bf5479629791290a61478e41084b30ffa167c24951e187360d0a8efc30b10f9477620683dca0fb318c83e51db802a03728ecc297100547461a28341031647428ebc34123ab1024205806ca3a70d141a0876d0ede062c2ba91d1858601b2644c7f5058232246e951cf87be0f940c782b500d9455e6648d43210a18343098847111a17342e79156a10b33246a19084a39b0edc1dc804aa39718c47ca51c98aee063c0364fb78ba23eda8e3c17d02c147168e086d71c1235cc8e1c40f119d470646888cd082235ca8ddc5c50c7631928d3cc73083e23428c9ca0b1322460e889875ca2fb16ec32e87349c03203c70041bfa2fa11dc0df806ca2fb0c2423a4a599612003c006801114b142760c7909d056a31e28b8c30b1109459e46f88eb17bd29de31d8a76a2b7008c010876094db29b457d8934a29b034406c8162a28f)) (q (ReplayFast.packedGroup 6 0x7b29b0c5190a3a4d7e39a8eff9dfe312c62688ff185d4d7638381a50e6d4d6e28b856d097d44160ab818b07c53f16882893708763f129accc6d06b14d5e0ab88970d2a1c0c387800d221223a481a535580da150474553538ffe206c6e49265a3aa49929a8c1af03520f929a7c2eb08a502c60d480b102214d3662086a518354d2e26985c30a0627244e9534980d201ac21250b983f60e1c12e44338fae35f2218c431086631a2678d0b919e135661c88d58a68f15b42b9873ea68b0bfc9a1c44508f54d0618587cd04f94cfe8a38e450d314cf63638f4b119a207c693818103164cee8a386991c8a17fa99cc88110f60b7415887d9061941f67458dc920f94cde46f933591ca2f72999ce230bd217146035331895614ac2b28492a65f01b496f92e0a47b081491e532d8ae64b7a6b7c5bb1add4cae32e9322a6530c8c49b5327841e0d22992c0d725513e160a28f84a6471f149385321919a234420d8d26a63f0e941b7531d85fe09d2276c4ed00794c6e0088a3ea63318fc31d8b48a62f16fc39f5315997e2352989c20719794c4620d8cf0a61f14cc33f530d8b4206cc177800ea617220c43d82bd06194c264b58930a60f15249445305802200340078ab2a5eb4bd45e753038aee01b22bfc5090afe1432980c04b0a5d4bfe03684bd0bf135366a6811aa5fb0ae418745918b2213ba97dc661252217ea97cc20d06894bde027813aa5eb240c60452f3842a47443b852f189c61872934c70724d14bbe428830110fd4bb61dd81cf026d06e68a880ef1c96217435786b10d5a06e40fe82daa5d71e741bc88a4a5d3170c66b52e78aee4b8e9718479031201b4972c2b707b94b8e2bb82bd00da060c1ef5195877a11d423b8305031201b2851d19521454b8606983428d0b1a9434252df882a104c03652dd8d2a1a440ab854100d90eae1d683ab00954b6e36888d0a21f1cfc8878734a59736c496588cf119a4b6636c841ca5af0ad414e52d5820206d2969c4170682233c4bc82c10aee20ea968c6d31b914b3e1028340a59b234446692cb905e1072964cad90e8234ba963c04b0a510a4e149800ea58b26b41e64243848608d43f852c387c606ac0b152c1880a100c03652bf91a64af6208840f00d94aee46888cd0822349a1e2c341078a0d1a95cc4d30dea2f9295bc84f10a2003295ad2b516e21eac61852b58f3a1edc5b94c8998721edc5bd405f80be32220dfc05f037d427602f909ca393017c8e451cd80be47328e7c05f239d474602f91d0a3af017c8eb51c580be47128e0c05f2381474e02f91d28e27017c389400780be001a7f4c05f1fd13f5e02f8fd6883b017c20e4d2780be349a853c05f214d3dd602f8f74990b017c6424f5780be3d5a847c05f211d1de602f87789a6b017c69a444f80be113a7a5c05f1e95396602f8e589e8f017c7a34dab80be36aa799c05f1e653c5e02f8f169b8f017c6e34efb80be3bea74dc05f1d353a2e02f8e8a801f017c007400d80be0032008c05f00213a1602f8e849cef017c73b483980be20e2704c05f1c11374e02f8dd29b93017c6e44e3b80be38ea6d8c05f1b6136be02f8dae9ae7017c6b94d2380be348a685c05f1a1533c602f8cf0997f017c65f4cb980be32e2645c05f1915323e02f8c8e990f017c643404b80be012a026c05f009901b602f806c98f3017c63c4c7380be31ca560c05f158128161f183dd03562812959c79d03fa33041578332a5631f2c42984e50f2d4abe3a0879d0eb14ab602f86c90d8a01b2955c5cb0dd63772954c64f0bf94a9e0c39140923718bc48d52a5857e0872951c05f083a233c1608346a06b017c0089034a543017c73b883ca22f017c10991170ede15d48e8529f999231dc936888f06b94a765d2822b184d4a6e39c873d0ade16fa8eac05f23a94a6616182c106914a5e06983b1068540de02f8011206d4a560c192149dff3bfc47988f518553bfe61688f91891358e05681089abf06cc77f44599ac640ea153c37504561e843a081fb0eba281c5088cc918ee24844cb8e410f060d641ae806504b20ccc19b8589033a0a9c22c81771272357a83dd07b0c214a4e2fd85ff0cba1302948c05f0d9e1b4c036528f91da30ba946c6291bb94a2e45888b718454a1e4588c4aa50b017c8d3927f250e207c40c88cb18e6209c0c1818d0dae4a141f1893b052e24fc94588ff116e307a945c8b718414a2640187fd05d20a62943c8cf081a4a168d3927f1ec14a0e02f800f001a0044515528185ce0a6293fc05f0d961b3420e8c84a34f017c8d388cca4fb06341a1527b97b223ac6225167a2ce313293ccbb311d62f1a93bc05f11d2237c5c58713172d49d602f88291d3a1de2939c7e7115d49c602f84bb204a1dac3b78f270aee0b04036526f80be29bc5c988e1172e23b45c58713172149b611587ad0f0529be1de8a6ea4d7005c2a2829aa4d3017c2a0806d0d86054434a521583524852933c8df172d49960ab83e2a4c71e745c752618fca424a92fc38516f94976115822d03fd496e0e7873ca2b325ec496419b8d0a19fc0cd9158a4b31f944425257861211f292ac05f10fa21ec18485b91c1232fc46a5253835e02ca928c8070b4a21ea802d005249f017c138804aa49b0f04786524b886a0c6c1b0524981f602028e3c1a90162471a923c8512459491643e82b10619490e02f872b039a) (ReplayFast.packedGroup 6 0x4dec47193d317f1316e6ea831127a21a42629cc53175e0dcc5ee4c5398a6316a9ebd3c1119a4f5a9efcdab08a14f764748c2aa7af375418893d727762bd434893db8e0a4afc9ecc7e1251d4f5e6ea869895eb00440068af509894f5626992e8a7a7238c5f38c27184a48bc60453d1a57e4f3e00893cd801a28fa9e5c4630e7d4f0646693c0a79322e45e153c1a7824d721b4c0af06d14f1e6258bdf120a30ba6c9cd931362224a7a0cf41188d4a3e9b6928f18954f1646f93c391c231229e0c2ef05c24ee444053bf97da18ec5ff53bb8986131c00a8af4a77314642b684c6a74315b4440429d8a221234261424384864ec4007829d27424e949dc53a18ece4e829dcc29d04864ec4007933f07ae234c22082e105de005c9dc93bb27554ef662588ef17bd4eee3f088810ada13029dcc29d267e0f5c46982432762003c2209166853b090c9d8800f05ce358414e876703d9466661e8b7717de2eb45ac919918214ede62293b591be4ece4738c4aa76306cc9d7c1ab0d294eb644087e89c0b0b841778880853b4e94043829d002e004c99f816106d201a49cc84c0853b090c00b829d1c0a1d9c9d0800f02ba06cc3498e450a820a5c25f87ff0f8a1f5c42f53a185d64d9614881ec9c0b0a741218017098a3754261806b23b24d940d9800f1ac20a4422093a10fce1f849d58d8d1c094eae623935f91c24d7a9d4cf2d188d4e860d9800f08824e848b353a3862645929d0c8d307ae1a629b4cd8d22cd4d968ec93650d260574007844122ce1f849aed379188d0a7612193a10a3214749d187670fb61f5c14e8e45274a003c9ae9368a74f22c445c8bc8a74b0bbc17387fe853b0a749d381b327494e9e3498151274b003c6b082e703d94e8e00b84c51baa01a414e53a1802e12fc0348567053b0a74188c1b303561a4a14ec01302c21a62121c31104860a7428e80890026451c1b485faa73f4e4406c820900d90da60bf8160853b0224188808b08a2090c9cf8767097a4c5414e85990e0a16843fe936b27050a7678f80890116115444e8013228e058444c889f00ce0a741b4539f81120c4400b8013098201a40b09146a73b238c612539b91c62e2a9ccc51d0bf54d8618a8d928487005c9b08767048614e42c7859920ea12fc28e87d70e6a4da29cbc13902760614070536f9802170c608529da53a2dba121d3610ece0c4404480170026090c83a806902c21a5c38285a10ffa23349b5c7d526e1090e18893610112022c22a84510ece4dac9b787050b421ff412184b9262a3bfa9c8d2df270f0e6c1a0537d9772170c5db4243802e12fc121937ca6df022400b80130d2e0584034818102fa12fc28e85190e6e4dba9bec1ed00d60a729b5c0890622022c2289361002e004c3eb8cb9097e01a40b086970e0a4e0a9b0c3110116022422a8899062202246ea8013002e1314034816126c24dac34b53619baa022c04484510d2e1c1465c9382a57f1c149be431181160c448a383db257e1d9c3ec87c126c14afe95f914707ae234c1888017092a1e649c387e10fc61f24260806b0ace15b48ec86910e0a4e440f7821f228622649c98bf318722dec5d88b5d188208ac1c0804108b14e4634887c90b421c148ec87e3228e0f5c46983cb272210fc7909395a6f64e4e4718c28a7231f8c045878ea71f396c9c6c75d172207ec5ba5387a28e0f5c46993870b321c148ec937ca71722c4623538191be4e029c4c3b122814e1e188914707ae055c34885390b36163c03688d326ff43648b3d33722cd4afe1888017257e1f843ea84c2a57f0c4400b937f0fae12fc2b391d9257e1c14466937da6fa311a95fc31126fe005c3eb84bf0ace47643e087d90ece022c95f869707b607b4125843f266e311a9bfc311002e13146ea84c300d615b43e587e526fd4e166268c2f12062f7a9bfc6910e1a16849bf5383a6fa31349c0c8e9185d4dfe045878f087e22829bec8df11c630b23c7c30d11010da60f6836911410c46045878f228e0f6c44a83110f171d9c3ee93748623451c1eb88d30622166438291d926e1147e1db92ce86231e3c3c58895228e0f5c469815707b60f2c00b8013092a1a4429c8547098201b444b851d0a3e1f9c2fd8311041222649bc937b98722bdc59d8c4116f62ec45cb82a786260a9a9b9cc150dde30ba3c8cc110dde30aa188c08b01120b14188846508d210fc79091e901b51e2e3c780170f221f6c25f878b0ace1c148ec9372a6f323846215377987a134c5f753759132092c0f647918f1e005c2628dd5098615b48ec85110f9e1e443829373a6da23346234e5b9cb630ca9b8cc4726db23844718c2aa6c307b41b4824aa6bf23945ed478f81124d7c3b39361228e12ec25e83db07ae055c0f6806d0f1e090c9a782c5060a1fc29b0d36b26be4afc9b0878a8f23476437085a28f174db43b38017097e1e442b391d90d2e1b841ed878b03d94db63b3808b002e227c3488695113614e41ed84bf03da1f7c125535f802e451c9b685390d1e163c260851d26bd4dbe4698efea6db451c1eb88d30d221c1477f536b8e0a4da64668efea6bf4afc9af48fb86820d1c1da80dc91f323ec47c8bd2a6cf4d9c9b48b4b0c5a2fe29b4c6210c4e2d429b3cc0917ea18e45a652bfa6ca14e495f53658d2e0f5c469536386260d623c8c767002e12fc2b3856d0d2e168c1ed84f30f22))) (q (q (ReplayFast.packedGroup 6 0x511e38287231c0a0042a1fce0d27b23fac0d9870d0e0600449e8943f287211147029445a882510e62488ed1859510647588e717b550fe7f58703270550f6361806ca7b3090c70693d90d7a1b1c9b5943b848650949ecc2431c1a1d9c2b9869d0f32370c83a87df0fae4ecc3609439113e4f62a1ccd0b08994f7e60285c318293fae12193df1fd550de3118e22a86b0d1c1a0839f01b9509e0c6818f068d3fae1218feb284e50ce36394318d7a4a3aa0bc089282d50b61ce8344a84f090c7f586c71c1a1af43ea9382a78f2ee40778b449fd738343b382430ae61a743cc8dc31fd641d428887df0fae4ecc36086cd278e4f62a0dc63f0c4a2d329eccd0b189e125400390a527b230b4624890517b94f6697a8f651e3942966008bf9120a2f3278ece731c4539561cf83449c1b090c7068e5503661a24a0d8f1d18c641de2d080109e3b38341218e550d12506c0d99077255a1b1c35e857309824a3c0d98f1d0fc2501a83bcdbb002e3d0c0084e558486395483b86bd0d8e42949474f1d851a3c7400750a58d8e1af43f0938287d70fc41f58b809c1b090c85286bd27b206cca13942d1c1950be96f8342a85b225ca1353d98486429436386bd284e4f641218e558ae641fc72a84c0a85350a4a15cc2f11e22f7aa14c8e511c62f4aa13c243214a509636394218d7a4e0a9e3d3c7113e187472281af282f022c22a53c78c3a485434d48f991f24f1a9e6c011001e4f329efc015091e316a9edcc2f0c5630529d7c0890356391434d50a5848637546dd801515ea42949d7869a9c1b1c5c0458e0ca75f06cc9ef81b30d82022c38b889f1b5611329abc5c3142542961218573098e36ec9dc8495214a06cc9ab93db00214d5e3cc941f0fc21f3c6238e5b27523d049af936d11c211143818bc5186a4dbc5d6831b2159429612190779baa36ec72ac01518b71a6c57ac18303560582121c24318b62bd483b8767274a4ebc72a84b5276212ec25e9421282e0214a0387d50f8616fc42f87ff051e01b49ab88a70e2e42942fd5421a74a328c96e8695010a0a3c1eb87ff058a21bc3c4885ea75f413c207841107aa01b42b388029cab316c83b93a504864ebc0d98e550fb6501a72ad3af0366316c83b93a5048650043fe85a11caa501a9d7cc5b20ee1d9c39086910a82500483a9408a30b47541a3507795ea4614469840f08220f5c83b806ca30b4ebc9d88af5284a5084a0b8c5b0486509c2568a4f230a501aa13d07f0d320f6c4015425a7622bd462d82430e42328c34a8691010602141eb907f11a6481c47080190fc250929d7caf518b6090c6ea831123f21a449d787fd0b420044a13880307aa234aa13c4c3010a501ca11c7e10f9e217a9d7c2ef18c6020a57ac8cd15ea4ebc25a82432762316c9d29423274a1a543488f1f02c2151c03381812502234c3ff8a4f11be291c72ac7d51ca94ebe62d8af5274a090c9d781b31e860044006941d0fb61f5c00c9427119a481aa13c1b3001a23cc81a53af98b62bd49d282430e4250743ed87d7275e3c7c46694269e3f3c7c0065427949e40868108a46a83b5004a0e84be95eb233457a542591be40d257ac24318b62bd49d893992842090c9d8942388aa2264a0353998d221a5483f8369273150869d28c5aa83f0b84177888127654f0e9e18c4c95eb3754188941b15ea3d0c3484af59baa2bd434c541d80d64a22a0dc2ef0ff9506665193cf0d21505e006859923f1316e4668c5aa82b197c9b55413987650464228c42a81f4364036514397da2dd461d8c0f22862d5a62dcc5b27ca50363ea935ca8171abc5ff54098fae4ecaa03d3830e0a00440069155a2aa481a8bbd177148d50163e093b2a80718bc3128be0a803159c24784bea7674f149d98c4ca0172e848058b6aa7f74b7c1a353bda18a388a9dbcbc7172a0c541e753ad8faa4eae9af93bca287134c82a4d91a6fa2ecc5dc8b99176a2f045b1845d1689316e1218c5b27624edc99f815f07ae055c46993cf0d223644220914327f64dc638b8e8d0b42164c258806d21b24dc28a1c70d2635364662d93b704864cfc0af93cf0d220f5c469815707b64ec49f9845314e6022c1708083095a12c403682c5275a459c44a93ab1cb61f8c440821b0b4a450c9f78c1517622fcc6208b7b16ba08ac6c853ad8e06226c9e8889727594fee382931aa7e722648b353cf9c8a123c04253b7919a316c9d893cf251e4edc32f93faa7d7486c5bf53cf98b64ec49f993cf08aa0bbc17093eb11024fb428c856d09823d3e2fd83691e9d4ffe46f8c46a7fb343446e53fba67e0da42fd53cfa7e64fc49d88243088a4f3c62d93f322fa41fc34853f989a6339a9f9d3b127e611549ebc08b05de0b849eb53f786f22eaa9fad393188d4fce44c9382a7e3311c9f7c8e517b14fb63938880a7d7022c7228690a7cf123427753e5988e4f8646f8c44a7af4f4444048f991f22f6c47e8c2aa7a314642b685bc98b7233462d53cf8e0a4f3a9e0c5c31a2d316e9e093d71baa0c441218c5b27a24f849f3845327ca0f2c24a84c5098601ac3e787e704323c84947937b0e0a23849f4c00d00314f9e44c8c5aa7cb0044382928ea7c718d460453e19baa1a429e9d16d149d4f4612193d72782316c1e58dd506224ee424a87990fc21f8c3e484c3098e004403586910e1a1c142d082190dd22204186843f1e42) (ReplayFast.packedGroup 6 0x370ca4f940ca2d345a41f89072a9ab30c45b98bd715b22e3aa68cbd708562ea2a54c7d511f14f8e7cb8be327c62fd2a1cd4a918293cce1a38341077203721cec39d1e66534436386c12871534e67b8e22a9a33ccc1ce938327661af43eb8dc29cff08ac73f4f33919a3ccaa67c7030d21533661494cb91e22f62a64c87908f551cea3990eb0c662f8aa63c66123cd3cce79993e48a231464288851d0e061cdc30e81cd242a1a52a55c39116ad51fe5e48bbd0d5e2eda0d4c1b1035150762178bb2835306a43494f33873a507425e93b30ece090ca6393832026459c8aa87ff290a3ccc34a947f21b20ad4184872b08f151fe14c947f06064fb42fd515590a24adc8aa4f33a9563ccc14492bea98f0e74a0e84bd27663f8c9c15339a6721ffa7f1c7070d2a3f8c0d0886d0e7550761ce93b30fae500425f941d0ffa200c2b6884f05264e0c383869703421ceaa62c30508f1530e06a92faa027151c80954c1851252fe17d82c49b97151c6e54fed9fda2f6aa49d49306d1527ea0084bf283a1ff4401949d00d2004ca4f808910bd52f62a387050d2152ee3838fa0a97330347148b54a947528c60754b797f230245c58d3316a1506ea0d8c131806189c5ad541ba8362fd43198b4a85a70f4416983cea90722d4a414f0983023c22a5acca724d952ce269926ca9632ee45d08bcf0856402aa57cb9d1bba2ea2a56cbfd17ea2fe49468be094d3062c53454ab80ce05540418298a95330243578bf4a94f11d423c83bb1d6d07fe98481fea94b0c6c5d754a39c522d5a056c0ad00710e769eb839ca9430ebc1a2549f82c20a4c2d08696873b0e749d9549d8ffa0ba4401549b86f20e445a15499840609d28b6c00d240e003c8b654978512525c0415247a48e2e5aa4bc23303d9525660a8c05172e34cc5ae5493810e217c7f1549185121ffaa47c15b010152361078340a91723845d6548991c22f6aa2ec5c321590e761ce945d275e2c62a36cbb3085e2e62a2ed46d22ce5174829907f0a3a4e0ca43c1c7224d51ee3839382a8bb459c1ce947b28ba1f9418580690ace130ca29869928fa3cdc2fd92b727da4e0aa41c3f107a151ee1ce947b10a24adc4279155801e4552a3dc39d28f61474a4184b727321ffc2fd947d0a8e5214a3f8289280d521614987fea90737543fe5481851a200a7f1c15102b63f8c036547f80da0a640678082a8fb1a44a168698a8f741fc3f7884d0ff93f8e7f18080a8f330546208ddd17e5487673a921ca8ef10d45cf542d835a0da21ced3d727c9099644e87ef073a50b4132836ea8eb295c46e5473969a18bc5a45471801e501a9b8c85526e151be6168b5b0c72300a572cbc9086a2ec2535c13d15ca29ac09c546d88a24e0a7a8cbc9189a2ec460a8b5d063610d47a88ce9193951ae28e85190e69514e83f84c10ae61a42a19c1fb172d4f5e46693af8d8e36ea9b8c30311014afe006816088a31af46dd43db88562f52121c4950f3210a4121857308a24afca19848f091a41dc9d793710ece12bc25a87d50f861f7444c86e1009e514c03393d70022114c77584031e421b9c382869b0b460f6c2d2872d0e620b14232889723d241ac4708c0517e62dec5d88c15172e2d741ba862300fe03bc0ef506b987a2fbc5bb8c11175a4dbc8358b58a7af1104a24840f27554dc6121946b0d7a1b1c9478451257e50cc121946b11324ab42fb86bd20ee4ebc00b87e327ae114c20193710436517e1d98342a6e3090ca3592ad08a24afca19889920ee4ebc247848d0d7a4f5c22988970d8e1b2400b801526e2517aa35c451286641dc9d7848d091e4afc1218573098e4ee43f087cf28a6019c37091c30dce4eac220801128d31c142d15453991601b4361928ea867090c2b992bf288e50cc3b39452a867090c2b992bf288e50cc26254478faa1f8426052bf88a2090c95f943b288e4ecaa24c2e705c20b12a23d2bf0ece1144a249077275e123424782430ae64e0c361806d288e517e34d83db07ae0b1443c945ea0ef123c40193a518c60f6c34d81b320ed4afe1218451283e4afaa33cdab289d4afe95f93b2a8cb2e9c1bc8b8ca57f090ca1292bea8c70a3c40152bfa57e1144121941fa386322a95fc2430ae6131c3e584512892123c24693b90a3a4afc906941f0d3551866228f5111be301460a941b1e39517e1628e0510de168c008541fa2ce10fc92d938511414afea2493b903664afc9d28c63109e004295fc1b3257e507c008544984865094a24545d8fb21f9426053af83664eba9c2d0fd0c3923f647e9384a8b730545cb8bb100fe2d7247ed45b17ba23f4616545b91ea23dc5e95449848651246dd5459851628faa2bd3a5051e1ffc40194558a8e217aa28c1af1f0150ee6458e0d881e3d2a228c2430ae638343b38451274a5144a1d87d528a750cc83a518b977a2e645b18b7f176a2f045dc8b4504561bbc314918aa8a3005c62d8f4303660042a24cdc30fae50e436093b2a87f1a243fe85a110bd50e66e187d727b34e0c9b5cd0b289d3fae0d2873c98b700542a48c5a88a338341218feb27b250fc3ea943908a21b049ae445183661c5c04584511a164daaa1cc7d503661c343818011289250e4222944fa89a30ac4778bd2a89b23b4a25c8f117b551263ea928ea87f38349ec8feb0366090ca1f94490d821c5c0458d0b08a151269d981b32706)) (q (ReplayFast.packedGroup 6 0x1ac2b6821f22ee53940459374a2ef0f2c148800f11321c149ca4a638486036c9b28ed10352298c8bb936923f9298e3ea87e1288e41fc261856d23f2293c47288e314c6292432f8f13222150c6614940791da310a9ebcb9117fe4f3e5d58c0f10ba2d5a9b8c567288e4f4a8bbc24301b64d948bb91fda3f24f4a8bbd1770486036c0d485670d1e375483f92c10a3a17ec0c5911ca2ef090c06d8ed103521f6c8fe94010ace1a3c1f292c1051e229c88e818b1a693b4612180db1da245dc46691fd22ce159c96051779d9223549b88ca322ed4dc6764936923f2414c9eb53698d1e0f7a9b2d1d90d1e09928fec69907b2200a768c8cd27c93a3611982f09ca331dc4cc4d8d8b2616844404b058d221a542b3815700d92a4e8fe89308fe70dd402080ef01351e3e14581ec8c2f238461e433da8662dea14ed4af1741099614b83e48353036c121829d035215cc2fb92ad048347547689184835306a445381a9112a0a742fd80d1067a036c0d482411b1a090c1329453112e3a340d4849501b60a746c68241067a479c12185fb04ca514c374907f23b24a3c3f18799181e2fb46148b570c860f265978aeb17da30ec5508b5716ea39448a1426581a20364132433d853a06a432f90bd01a2036412194c701b609046c6826520fe1304a29905300d615b4382833d27a61f8c10c8f21221d0cf6007829107ba10048874265896e1f849b442418ece12f445491d68353036c6c6829d048214742fa833d20fe1304a2991f900d615b40d48265079228fc82986170cee1e2438b808b0ce21e3c1028db48f1f1e3c3f9467188024e221e4d05318b2185c38b42658fde099410294e284cb1fbca5088fc83530a74120851d01b617d419e9453098215b4035907f20a647e46c68243298e19240d482650ce24ecc3e68a9304322b841a3840107912a4e382800f26e2459a338c29d01b6090428e85f5067a41fc8fc945320a636343f793d7040a52848b3433d8ece12f48c2424181b636349c1829d0bf6034406c91e701b636341218b05067a19c43e5907f0982514c829856d27ae1c14120800f0606443a338c24301b60a746c6833d0bf62c14068867120fe1fcca2990530e0a2a4c102823726c90cf62fd8b0501a2479c9e7867120fe1fbc026945320a61c1419e93d78106501a19ec205001e0a44119830107ba0cf413a46718bf6034406c84b70ce14f3e58280d101b21fa425b9369a3aa01b41ee828b27a52c1606880d9097a19c68ea806d27ae0f7214ec0db04860a742b98dbb1b8647541ef815f28610a7606d8243279e0a7428e84c30c2e47e425f80690ece2c146c69369295219c230bc6170d214da614e851d09861d9c06d8243279e47e49b488ad0cda37129b4c24301b64f3c8fc829d0a3a130c25f80690ece2c149b454d9868e04bc1a0429d81b6090c9e791f91b1a536426284c327720a7403494df0fc21f3ca7093d329ce100447c54e787ba07a479954e1a3f23634a6e93d323b21b84a34916d05220f7420093aaa9bf5364a6f94e08483003c12082910f120bc2a6fc0db09861f2ca6f54e181b63634a709382a9cb003c9b28f4905be2202a71ca47149e23d452454e1a9b2131403580db1b1a130c12194e10fca538c10c81e907ba10048b354e381b6090c9e78d8d23f2536426294e109864ee4a71806922ce449c20081cf28d60f7406e8705069211c444082e910c1538e8ec9176a9c3036ca6fcd8d276553760ae87070d25536606d876729b21f547908d8d275553663b380db1b1a53647e693b2a6cb4d9400754d981b6090c9e78d8d29b21d9c3eb84bf00d247e48b38b05880243fc58254d981b6363412193cf23f250c43f88ec322cd52ee8ec808528b31ff4a4e885ea8631d9c25c91d5230a0f741ef885b27af0a3ca2c53cf8ace37548ea876707ba0f7c8c2815f10b60a3c14593ce81b74eb49eb80daa81b2b1c5858bbf16c62f041538b98873b1f2494741a98352042a06dc39d281a4eb4a1880daa93f10d45d24f3581163cd2a18c7e120fe511c2b988a7248d2c5618d8b14a82b283c4e49142a48f51f42fd40db81b64a3a404c8a9282a0afc1a140db873a50349d684510cbe42f406d87cf0a21036e1ce940d0cbe42f49d6845101b61f8428840db873a503432f90bd275a114406d8511a0fe51f206dc39d281a197c85e93ad08a2090c3cc85190fce12dca1893ab0a222264a5d946b0e7e1ba438281cd039e45b403680db05f6004c12493a726ba487414482f11086491c4048c4118722dec5d88ae50e8207ec1ba88dd1cba296a404c8e1101230d461e8b7718222eb45ac874103f60dd421a8c9d1cba266aa18d40d096e0e7432f90bd0486036403693ab07664b7c23a82b9068150361ce93ad09861f3c3f08dd51b7639a49ae53ada75a4cf49d6839d0fb6370c46653ad873a1f54a0694312759524e4228784a82b22a41a253ada81a12f41ce87db0fba1f0c3ea949f275a524ca0a94d70bf5524ea49865f251d524e44c921d202616fc2fd80b529261a54374928f0e7e1c0c0e7919911c231045f98b7b182a2e5c5d894d916b946665f78c1117262d643189198a9b72d7c7238b7ca9b308ac020837501de18c46fc54d7a8fa4cfc722808906d1527ea0684bd073a1d9c9d683b325be0d0258ac381162939a6a4e90131cd14eb69d6839ca81b0e743ed87c30faa) (ReplayFast.packedGroup 6 0x6a42b9823f0246375406d920d098e14749dc90bf113e187434d90fd24b6459a091c1a902461b0411f829f0ae653cca7a4123835215cc06d823f02464eb424784af053e53cc00a82430d36060c0b0806d0dce02240d093ab253622b423b82bb08f52a2e453929a8fe30ad4467429f82464eb400a81a9053e1b3424780db0d36058404380890d82322c25780170ece15cc9b48cb9197e1fc4a2c830515153a3620e94d88e5f1b0c39790df00d90a7e9d98123275a123c06d869b002a06a40c18161034208fc2b9806d091a005c3b382430f320a7c6318c7d10de0ad423c9166853f1a6c0c181610342021c044857300da125414f88611d1a459c184847b058a0dc496f8c4511420e94a0d88a5147633dc46f94949d1b15cc0c186e700da485430e872d26fd383615884748247048c3b3823f01b606a42b98e0d0fba1f6c83a9401002a123444c869b0306057403694631fca53b40c1801501c21b8402787990dce225c05893ab1d1a00442d185a50e5a1cc409a917720d53f968ea8f329c1b048c0d48e0d0d824f62706c123276504be398847882471f5411f80db035215cc3eb9401097e0054246869b030601b40918e0d1fc9048e3b391d5230a50d48eb80dd025e048c30e88a09fcb08fc0d485730fae500406d869b03061b9c03694630fb21a7412184950f32459c18492c129fe11d444f8fe506e2506c622950391be301478e8c14aa032da41158b9ea9ff0c24960847908ea073c1e354478b6651a29e8c20f068908fe0d486bd29ea08fc06d81a90ae61f54a2380150fc241fc35e86c7255a1b24121869b29fe54040b08089010e4f4443090d928515406a148309258211e423a83bf1d6d53fe11f87d50fc241fc06d869b035215cca2386bd0d8e4ab41218c6318fa5274427886f056a00440d08479285153f63a08ca0a9f700f401c861ca9f34b041478ec91e6b086c124c30925820b1206dc1a90ae6036c79a82490f9f1f0c3e784c6a9ef310c614890517b109260d4857301b63cd4a79824329ea53dc26384c50fce0922a7bc0db035215cc79a94f329ea090c3b387dd049241d2a7ad467251d092600b86890d821b0c382872529c24eac03694590dc20922a79c7d50fc2131a79ac0db03521b1c35e839d112e06a435e86c7255a1a241219429251e3cd41848d8d27a21c5c86c81a710c211e4a78c2b5100553be96083e084930bec44c847904920ad4178543b976a2d9c5f58b9d1cfe2f2a06dd43b0352036ca76c6c128cd4f7647393dca9d723fc5ed543b8352036ca12c6c11b9732e49b443c98792303a06dc0db27c908fea1281a881b7036c00b81a90d12090c63e8dcb293a538400881a7047e4a2415a82b1281311e49b4423f851e322c9c140db8352090c06d823f28764eba11fc573047e1314a0484be847f1a2c88d92ac835306a424788cd047e1a42a74d3e317922fcc6208c15185e2ec460284d30dde0c6c97454e78cbe1ce2a72c0dd15c1538e1d98340a9c31c143838010a9bf2fcc6028b7b187230bc38e8b5c9e9f3d3c00b821b0fda12ac746540ba81630a211fc1a9091e08fc10f935ca97f30046088bad10ba2d62a54c40107664eeaa19cb911f962dd29ddc3dd05ba11d28a1c371202730cc5f68b75181e2e445ff8b570b8652848de4f4f8ece12cc746d2c11d1a01b211fc8cd047e06a4247821f27e93cde18184789e0b3c2479b423f919a06a4247870720261f843ea823f1e0a4eec34c4f058cbe3d3a11fc1a9091e1c1c3828011293a1c0c12190130f921f8c3f087d50dd2005c24a87990d32055c782823f098e01ac10c9143282b311c9c6c8e517aa2f345e78bd7245e2f2a8a1c72b27161ba418181cf1e4222044218e5b282a2244a19938d17fe283c4e4914329422f8c31e8b4ca943188c3138b48a8672fa46058c3123962d4aa0ace5b282a50cc9c68a07141e24dc6828bff0b86175c2ed8be3136a2d32a19cbe917f618f45a954159cb65064a0a938ca8332fa45fd8c0b27aa30c211fc23f07961254258889927420744a6393ef26f53c16247869902ae1c1c38280110faa3c149dc88a70e7d4fde4728bd5179a2f3c5eb93c1a4562f2a9d0d2c107b93c163e487e3002e197c25888990e7e01b4124887910da3c129cac8df114a2f245cb8c39067a02729bacc030b86304a320cbe10c822fe26f9cb9f1be62d2a1edc3db177d099e13382f0a02723348095371a88231244778bdca6d34da45ee88f118594da647588e917a54d962698623278147f65c281fb16d1298e51c8d4314c62fb2809c1a9091e087c9f24fc987f21d32768c4031d1b0a1ca5f4e45975e10bc5ee4b058c762f9a531cbff1876303c9df878b8b8637722b3d3f717210a2e0fd8b78847f0b7414382e9274201b210fd0532026527400841a981b63b4446681a919461a445828567288e4a3c10f946b2832391483f88950516022c3c5421f81b6159ca23824327564dc42018ec88353036c76888cd14c63f2434c815720a647e437483cb0352090c24a8799271628fc44a821f27564a3c37087050e06003c14883dd258247f49d48e5b1d1a1fb428e84b7268e11bc178823f26f648c44708c3526de2eb418990ac9d1b0bfc74651fd8fba1f6c25e8899009e229c45480e1016204e48cc917791c2311a10fc0db1da212540d488cd14c63f248fc8a3f112a414c3ea87e3288e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x546e1ef83dd02ae546aa92c81b02465462701c79925be547c421886f109e214472392071762071c70155238452212472055218ac61d62a8fc5bb1236547640e90d8923701b40e6891aaa370a3c036551990361504a8bc6bf0af1545601a80330f053e562a085789ca719747ca40db8f32125472980da966b0acc59a5513894a203c3ac5511839e35baa87c40711a954360d0950b82fa0742a84c5bb0ca21cd2a83c9bd094d53b635e917ca84316ec328870321b2485c39a53e58bce0cea9bfc4df00794c6698c8b4b0c8e2f82979c06b25e54b562dc806ca0df03442ff407980f2342c9b4906f26e145563838694a0df20a4a105031920e27d2752c7030ca21872641c549280a1c8434d81831ee92bb63328c5c8ecb03f401c47018eca20848e8439d8e8e1dfa03cc07927650d5e31784d306ae3a921b2cb8506f22e7a03cd3e5102e1f5c3ec839d298a1e6403c877103de085410692890a821524036870116f22fc45e38a4702aa03340598aed06ca0d0c20a916695db039461f8baf11420c6c11580ff16b601041c0809a8e03531403c93e5102e1dc410a839d041a4a242a0806d0a921c048b388df07364b7c52780cd06851c0645092890a921504053806c87a703649bf40a7a706237c90b8703149e055434a4079873a4e9c9f288170fae1f6402794c50f3201e461f8c4d16f22fc45ca8bc707e24e0c18a91670e02029c44f8c13190641bc4c88d3b12460f4c1c68b5b039e40c44218aed0ffd40c61b884d31d4a1e140728251206204ca837cb95178e0c548bb89ad14ba4edc1e6813f05021ffc421886d10a2237481a86e9088e071c0da8d110e7a040433a40a7972a2f1c6268b79102e45dc21488db11b2227c6098c83014e0dc41c68b5b039e11ec23b83030612109481a81810e0e4b52641c61f0c463e5460140a789a642144c680a693ff245c4ec94ec8e032f1c9c1871b172a0c5462683f116f230fc5798aa9274e45dc33c8baf045610d41ba8f5d1336267c4ce8d5d1356329c52e8ccd066a4edc1e681f1014a0a0463e87ff108645543c288dd0326134c26884cd0e0224444ff43d39322029e6418ccc80f30e749d393e5102e1f5c3ec87992706459c93b88df155a2bdc59d8c4117922dec5f98315071e53fc4528a3b148228e46ae89ab194e31dc6a18fa32a06227c60a84d300f2210c46c88d7108e1ffca3c861320de0a0444685cf07a61e0c0cc8fac80f3134c6a1908521023284752878511b61bfc37e8747045201e40538facaa0b06f408f550397622b9464c54ff8c8e18bc31d8b5d182a301438186bd053d53d61f88315079953ce1c7839716810b3611482cca9db142428585590b5553163b180da873b0e749d9547ba58235d2972c40325c90e761ce881727c951c690b9382a8cf2fcc5f086af17cd51861898b8329662d7aa1ec00f05354f662e1845c9b972fcc2698c14873b372c1ce93d928431b044665409889611240074dcb873a47146e542f187ca0bc40ae800ea80b152424987fd0b3e51629d6d1d9052e07b42a387ff05da217a1cec39d27654dfe95685fea6af1a5434881570a7a01b276fc15f1946446c1ef869b255a485c0c785690dcd246e90b85208f1f100c76f878e8a431cec2908738873b0e7448d93e4a63f0ec4997491ba2ee4634a3d9470873b4f948c691770fb2048c1ce903502ba4c7c3b88215041a1a5434d9269255a15042a491cf0dce291c0d7891aa63f45dc8c690350ee205745648803263e150496e8ac9263e01b40c783e2a63f0afc1f15035801a40d21ced3e502460e743b88215041a4e0c46f9217194648d63908a4e92370634059439da7ca46348bb87d70fb24e0c8b388df24ee31045bd8bf3240e0e3c0ae8443038e34440da8c0501ca18ec716839d1472040c6a18c150b86246a8c6c8512319263e9d2898ea42f1afca1e52158caa496a8c2d235042d45de2a3884f0ff943f682883e4a17f10fc98f506b88823cda7cac6bd0bf13d3e3118f949a9b17e42ff80d70ced261649c898505f12c162a180108f9f01ac90b46418c8218dc582451d87be0f8c173829a873b237c6028c4116f62fcc5ae838f008235640608d4c853f19548614243857e109a0d4c3b315c1048e06d8123035215cc3e786bd0d8e0e7211fc01102ba1a6a091c0db035215cc09186c10d8e08fc26387cb28cd08fe0d481230d82036c3e093d88247048ca1081a88247048c0d4857301b6131c3e593b28247501406dc29f01b608fc0d4857329e653b206dc23f024637540d48573098a036c14f869b0d821b346458015048614740b081a11e9e1fac9b48cbf29893d3e11f81231baa06a42b984c501b60a7c34d80150d9a14740b081a1010e02243608c8b04863d3c6318c7d10de0ad4a044f4fa772218486c93688a3b06a4a0f829f853e08fc0d485730246131c26280150a3a4ee46ea80db241a1a6c361906a853f08fc0d485730246131c14f87e729e613149dc8dd5217e036c121920d0d361b0c0ae806d28c61b842d18011275652a47a7429f835215cc11f8123098a036c90686c31baa1a6c00a84c70a3a4ee414f906b82c2068439e429fa7660a7c0d48573047e048c6ea80db241a1b0c0369463098e14749dc869d048612543cc87e522ce4b0492d8309283611d41b8906b07365182835ce5b2a06300c5bc8c3718262e540fd9356853f) (ReplayFast.packedGroup 6 0x170c181885117e2490c3f2847d08f24d445bc8371085211145e38baf151f0c6c547472fa70654940538c03189a22c48b38079186e30fc3a0872f0fde2fc4263830b2a96128c0268b5b0c7a3d445e38e21297a1a5409f91ef172a030481c81cd038e372403692bf051221443ff5039862a0fc423e847906e210a419a903926c147be18595252ac6365caa28d61039a53e40364e2186163d445e3954b16b61e6434e86c3242e3724aa991ef172a0fc406083150be2276c4f28cc9132e388419a8a4706e2553423e51efa42e0c2c3618dc92aa6558c6cb94f918b6553401d4f519ea21c8496e881d2abd3d4636192171b9254ecaaf472faa4a547c433886f109e214450c90351826071c2e1847d08f235bc1b884292a5e111c5ad8bc723de2eba053c0a70e5e3c7e3638db1163223346b98e3b03024cea397c0a711be01e49c19167188230e439787ef1e3e49dc62387070e0a481c3818c150dd22fcca7f830b0f32549442892df24862e5c7a88add16b93d462698d591ea228e423d934518ee10a403f8bb095bb0c2c42892430d7a198439f8add10e61ff293bcf1f22ce237c9c180a700f23f8c62350c38cc2430a7f1d5251a224b0496f8181084a3724aaa4f1fa2ce237c9c180a700f230e43978bf329fe1fbc1858c410f32552c5ae8f1f0dd21c0c3828707182a481c2698f5108fa11d41779243188d3d461b883a3114a2ec451c8d431ea53c7e46f9167270601e40538c390e5e1fbc62388df0616552c61c872f0d7a1c8468894531e3e3f8c79ad0510bfd3c7e1858ca31e6a4b72397cc410e821af459d8af7155a1e643f294ed0b7619745bd86e90e061cfc60a81cf16ba0e5c31988a5147628e4504915701b6132470140a7814e32e43974e038e52073c963472f9c06029e46f8c4722ce029c9c1870511be1c1c9038303180a1c0c60a85c30c4a01e461c8c410e821ba439788eb2a4a54a4428924326a22f2478f87ef17e6134c66b831524ee4b7c6cb4f1f86064d4446f87990fca449c5bd866b16ba3d441cb844508f20f9c96f9394814f029c65c8f1ea21320c420c88d49e3f029c701c72f053f2c6493d40a791be311c14f88df00f2459c9c1872f2a4a1c84701806d0fde0734aad873910e621b40538e4383021a52053d16706164e0caa586750ffa029c9349558853f237c14f93a722ce4e0c3978c4700d62f2403c8c39188230143cc881d1c061fbc5f9955129fe2e5c18a8e43056a3c7c0e3956f0e753c7e390881d2ab2293c95b87fe9c87207418487412a963cd45ae8d5907221a5451d815b1f823c7c0f794c09c071484a8f81c7109e2144903429f91be3014620916727061cbc6518e030fca0c2c5f994ff22124ef42dc8f110e76533c0e393570ad614e45278881240e0a441778e9707ba0a7c1f3840108da01345ae8b9704ea03046ac839103de390c51d53bd80da48d60ab8694a213459c46f8e0306161cbc6518403188e3cd60338dc92aa648d2701c8df00f231048b393830e5e1e643f78b7b0b76148439a81cf039a071c30f8b5d072e22945208ca7188e549448d806b16f630e43a08dc9051e55647018f348e5f50943974f5b80224422397c72f0d12237c9c186c30e0a1c1c90b920727fe37244288f5aa6a34b0422084788e5f509403c872f0fde4d4446f938322ce310461c8bf3180a4e9c3a084a3188e2fcca7f830b242e1b0c5e48c410d3a3724ab68b97062a18145ae954b056a55c460a85c3277955c632a925b2adf21b43ff556d8d86372418592170d7e558496f8d9718b6554caa68a4e8e5f50943974fc1941235747e089f48e5f4d4446f938322ce301462386bf0b761f9434e88df0f32547c4278851240e071c6b7873d16ba187c3288f51182a111c2e1872f1bb64b7c93b46059ab203043028a3aa9f30ebc1078274a6a3237c474935129f21b0461454f991be23a4623935180f24d443f794f90d96322c3608819257a0c1c147953b2aa6480452454f9a706459ca9286c3242e0c2c9608dc9051e554ca9d9201149d4d463f293510d96322c3608819257a342414793692a7653e49008a4907c606acaac5351a706459c2dd95250d86485ca95828f109e2144903815d0886071c9a881b4aa9f249caa7556b977a0c545c548158eba158440a5569812e024458d84d30a15546e960951aaacf3804446808eaacb0cbc2f65563aa4a558618583af25be11d2a92c5b92a4937f62f885e9018637f2a9bc81d2a6d3f8e35e95190bfe0da406c8dc91fc5557e14792012aa6291aaaec4092919556e90b873b02fa1a52aacd1772aaf555c0075307802e4c1aaabc851290938862a484931c423a2aaaac06b0d7a34443908fe306d24a4aaa9c203051a0b12aa8c20f060e019c03583af25be5514aa594c106923c7c06e554f80861432aa6c1c70e624adc440554b877655260e7847caa8f15245665545838e365aaa1d21725b955060c3873aaa7f15048ec553d831a01b2929cedf24a60032a9dc54922ee463411f553982ae1a6a932d26500d954662dc9518aa6f1024183828f041e0b12a10c41d11a128662dd87030ca2508450c873d10a2071c81a5535a3b23b242a092c0aa67211c26b877eaa63091c1b7552f8882110c81a4a19909e16c42718a18aa5b4754a8d5037801a40daa95cdc9281d54a69d388b117be481c960952790a20c0c220924308f1)) (q (ReplayFast.packedGroup 6 0x5324add95c1ab8237ce3a084d324562da45cf950116960c6c9368381195237ca7a8ce8f01de0e047a889f0870f2dac5e78b87070e0c543a655c791ca2f32ae2c9ef13a5570e1d992df1b0157065b58bf517422d34251863d1cd91fce5b48b9f2a022e148fe87f3169553263f087e3009e0efc0e7866d02761cf48f481af299156fe5b58bf5169a2e1c18a83f1071a1d32adec937140e330aaddcb4916ce2f845f18b9d01de170c18d822b226a492aadcc6230c622d2aadbc1cf0cda04ec8f481af08ed36062518343068202d40f78d80ab6b079c01d55b180f21f84ad888e317ce2fe49158897181156ce3778f52ab332dbc6048bf9174a134c2e19598ab6301e43ea939caabf311caaf93929cdb010421a83811cd956be3778ab4ab3f33dcacf8e22ab5b3d04607538f89464e3aad5c0150211557e03c87e30faa1f8444b94e7181e56ac61d54e78d7a344432f94e72abe17eaad5c8991e8151dea3b8bb6ab3f567c2f64f419cb63d045ff8bed1786170c2698b752b322eaaab6cbc917e62dec5ef956d176156a640f88ccab4f0ae415f8478ab4b18947399196920324044818c2aa9d753ac5e955a390661b2c46655a1982a23d4604559f82f21ae2acec5b925bd566e1ba8b94ab330c6cacbd01724d94a5634892950d353db680c8f6cab2b17ac053c0c3014d564e4d683ce9fbf3f7c6095591842a1dc2ac7cc3d2b1b2f6c5d68e7f16ed150e04480150a86058434d558b830201b2ac4c42b1939561e3a08bd6ab0b2e945cf8b7d1bd22d0aa90c55f2a41560e5c68741171d56065ed83e9172555fe2cf859b09260212abed2170d2955ee90b8690a4d3485c9348690aaf308447e8442398f20ad42115577834a06bc09d542f875e50baabad36f2aa22eb29ccc30508e53e569cc8f94aae72f246028c151762170c18d8936aae315dc348556f980a30548908b96aaa7554c61f556d89a6558e73f8ca924d94afe0d0817d257d557e0d08368aab72ff4a808df2a9eb22d4a7a55598ffe2a1c3b851f586360fc48fa55559b9245daaa9ce7f175d554618d89f4aa9b30143128c14aa832cacab48b12aa7f003c0088a2eaa3f547c5f4552f8bfe2b841a28209255954ae3c18355126d502ea058c46aa531b04227551f98622fec3c58c0aa9ff2f045dc8bb526fa3772a76c1cd0e754cb61dd847a9f2b1a541b485fe843f152410f43d380ce0f4a3f4c0ff0071029e05d864c80f3029c03c87e9186a239c61b47e9814e01e43f587e9265a3e5462488ef17ba23b461690958e2631127cac8e728824f7461e90950e822d6462186c112f22e4c1c88f951eae209441394c11802246c5e280c10c7e1c0c45c831526de36caa3ec6c711a22334206841d0aea15aca3e85fe9f2b1b040918f952629533e3a085eb13b6278449b8c9f063226f63a089bca98331cc3668ac111a126f6660864d0eb124ae49589bc8c8b191431f8bf8a41f483c2e085950ff9529e1479200a68b0b940f5824c9ef322e47bc50958776012436081cf0cd635fc29090950e0a1c1c8f493451f01509606a90bca7db0bac23a53bd875e105ca468c8aa72b14e429e84f69f2b16d47ca527fa4fe469a99dc20f00d94cb605393b2a6532384615531da64a2bf4996938893fb08cc98e46b980ba27f435c52b786f237c28e3c185030e0d0a752c6510a421cd42898ea5238e1a5293dc6bf0b6a1cd2757ceaf18013f8e60888e118293f662038441294e0f7a696ce3b11992bf633291e695bb3eec9948908853f206ca9f40a7814e32e49b486c1053d291e36088cd122721ccaa08d728e5f06cc7ec426785ce0f7a053c079014e30dc61f87992706459c626872f12261ba43818c13148e1fbc5f8922f09a6300c62286bd17e21c1c382903506061c0c60986e92a4a214492192df172a2b745ad90eb1a5a37240c086990ff22bf4133847a95fb10a42228afc9a5b1af409193ed0bf1291e61f8c450fca2de42dd87070e0a40d418183e72a4a214492192c125be54ac4408bc7172a1b0c4038315224e2af4335838d16b5244e0538c4522ce029c9c1872f2a4a244c0e681c71b9201b4aac82b518fa291c95b8c7892274e0c397952512261cec34a886d030201b450cc2b518f1244e0538c3f00f230dc9c191670e5e28645f88c4d1fc6300c9158c132a4a4b045e392df172a0c543f7830b07ce22c43a08af315521e6434e86c3242e372415082b5057e55c40268b5b018226d44ed89e113ca26a449b8c9f132e17242e38cc3066a07d41b88377122611ec13a8baf1306111c6b082d3027e34b250ccc4d116230fc3a08a19188947be29c927b0af12866a768c032a4a4b0496f951f178e2e54433884f10a20c5450c90351826071c2e185211ade24dc34e8b5b13b64482397d167270601e40538c3f0e5e4cec38187050e0e304c81a8303272a1fbc5f8954b09a601345ad90eb188a1c1c38290350606552c5ad870318261ba48f79243172a11f423c83a308522bf65d78afd00fd4e563838705206a1af42dd865d0e7e3114921c30310a2490a99dd3830e5e029c8b3807929da1fbc62294ed0616552c02686bd297a1c848f7869528a63cd2397c0a70e5e311293dc8670b4549de67f8d44a07328747a8c9a306bd388614383dc8e5f029c6018c4d1162459c9c18079186e30fc3a087992a4a1cbc37487030e0a1c1c6099035245e) (ReplayFast.packedGroup 6 0x3102211c375071a2d0a071d3f900f2038ca628a93241e01e407187dd0fb6013c5498423180a2fcc5bd8c1509a6170c94793ab11322ec4572891b04563d445ae4423884601e407187dd0fb6013c549928f2b92150c48d93aa8a8723842a1491b8cda073c1df929b011247a22a1cb93178a30446008b7717de45a45ac41a1a02e3282071ca930a86038c94786bd1ca6146439d8d1103423e522a1ca9301c601e494786bd2ab23e5483f905281c701e407187e715d9038e54994e70fda038ca35854281c7539c03c8a9327561fb4334927b1236019c0718dbb1baa048c00a869b057a2bd23d9cbc9155a2bdc59d8c4b187230145bd8c15067a056c18a87410b864e9c7bc8893126e285452d8997140e548ca99901b0f663e2449688dd0dfe24e2576ca9300f21e6433c8897251e1c6c91888e118223004ae58c348a87108c54980790f321fb49d595c9251e3a9429081cf0a862f2461c8c0516f630545d88b9702b61d042e1822b1ef22854720454391c246fc947866916ee30d45d68b930e820dd48fa88c115d9038e0718542a53330446008c3524422fba2a1ca9326b9147e5568b3b189630e45f98c1502b6202a071ca9300f2147c9d583bd0a3e5724a738a93084601e43f3889727561b0c2a180e28e030bac126415b908a312a087c8451869038e36180790fce225c90b8a93060a056c2a3868d1516071c0e7916d021e038c05993d30406525a0adc6c30d7e485c34d815b0e022bd61618af4a4632ab459d8c4b187230145f98c15108a202a71ace3517193836ab78b5c98b715dc420451f80f222a428f4aeda51e48745768b7b16ba55bc66a950295db012c57685af0a5213244708c0116ee30d45d68b59172607ec0608cca95db48748df88e124620fc45764af595ea42340b04aed982230044f18b588a3f2a4c3f6842300f2572494792172756147c10d808d05820ae415f87ff290211d42cd82ef2845147e361921700f22a4c44b851f15da316ca0282bd058611d2576c0790d7e485c54987ed0cd24f4c0ad854709ee383457682bd058611f2576caed05f64e9423d4e0d839e1cc49634aed8fda508c792916d0ffe071c15a847c82b71a6c578815b0e020af4161847505de1152380d4591006505c15a8e0c8a3f0a340f6824b05be0bb41758c7908e9108e54984230e0253149078078884701e45768701152650c403c83b70fce2a4c211907f28a6048c34884b1108217dc94c442380f21f9c44b83b715260f4c2a193d127a6081428f88a70bf21b1495692df23a2525ca40945508454f4683780d127a24ab22a1cad10a8613d2576c70100f22a4c5769430a41f55649474aed95261fb403c8aed024612dc42082c111524742576ca9327f201e43f686632ab22bb42fc85fd00961b1495680d1115257441a091d1056a483ca0288030a52151c27b55d185820824a0293d2ab93226403c5431906e048ca1895598d7a4fa632f85f8a6f3134c2e192f384563d42641c00f27d1203696f91c708ed1c063808c4726f21c0603c880d1526225c03c88990fba1f6c02794c51152229c64192f30e021dc410692890a8e1504aac806d010e020c8e380cd02aa47a4ad8c10f0165556642f9558ab3f02b4570480d901a4fe644b8078901b539cae48c05182a30e45498c4b16762ab438d80790f3219e4422880b17e61f9cad88c469017170c251862329fa4fe450a880d1016567aad8ca932b6201e2ae4d5c926f32a4c9bc55c9ab922a4cae7c8e1186957365e28c1126de2fbc9bb8b59175a22d4747957513d1572654980792b921f9c4708c111802572e9158beeab9301e4a738a932b631fb49d58669076649ec48d92df0682082415982c1057231f43ff880308ea11f49e982ef0a8e071c006512596ee2eb4aba9124aa7f0034a9f54e795264a3a6fbc1ef1bed46fe4708bc4952701e45498c41237e539c58a51bf80f21f545498c310fc22fac5fe84a318821f8c5b98bc10f3246fc44b8899175210d40ef94c92abf23945eb41df97820c6c606862316aa0e0407781df210546fe549903998822c564718c26952701e43f187d50fc21e649d3903917922ab457b8b3b17e630e45bd8741237e539c44b8c2f26e630542698629162a2e5c19e831519ae17342e78a9316ba199c44c95c917612a4e2698041071a455c5038971131a270c6a2825d1f4637bc285855d15252c565bd8bc9113256ec5d88ae5162a2d728dfc0790faa40e461c87410fc22fcc5e4955f274e1f8c3cc8c05237e549444b8c150b86188cad888992b8655b2adec897182956c65cb833d062a56f28dfc079274e1f8444b889929d129ae06b83b90cce29aa81cc0792b62539c3ea939d00f21f84ad8889729ce1f8c3cc88e316de2f9c5de8c0909a640e49cd8899253a2e946b38375237e285281ccb6f0f322264add929d174a2d446b38435207157261ba926d1cbb397450a503981de0e0481c55bb81ae199c8f38809255956c603c93a70faa1f84ad8889711ca56ec5ea8bcd27834f045e755bb80f2225c3ea95bb17f62efc60585c3113257228b4c31522d157263f087d517d2302c26987e316e22e9ca64843504563d445a955bb80f21f8444b95bb17722edc9158bb4ab772264add55bf8e8256fc544c4d3245656e45448b1715a62da45c28b4b071a2ba44c9898d194e455c46b94fcab771d043f187e10f32))) (q (q (ReplayFast.packedGroup 6 0xefc90e8be11b461fcc75d43db8352038c45786690ca619b402683db17822edc5df8b4517724df45da874109a61e7c9798bb311322f0430f873317322d8ca33c0ef045644f2979c8af0cd22ed43298bb90cda2d14026861f25e64f0644c8b98a5e71e7c269874101de3a3c22e913d13d22d8c1108a0928ce09ea1edc1a901c60f6c44c81dea37b170c89bc38d237936fe1f88315116a187c6d18a8929be44dcadf8dbea26f1d042e1893713ea263450a90731b162d9a544cda317c22a245fa41df915e194c3368669009a1c6c39981df1b83370445a87411b4657045f08dbf16922e745b385c3063610d40778381226d3bc6185827d04fe079c952821d08fa0b0477841df96e62ff46188ba917d61ee421a84a303bd37065fd8dc1174e2d4c5f48b710b8610d426992f28e670c2c13e827f03ce093417682eb11061ccc23d4ded96860c6ca6f43db8352038c44c955f115e19b4334861f0e364f045fd8bd51b822e9c5a98be90b8603bc18d83db06fa134c6f653c1915e194c33495c711ca4f02a73c8e517a9537e3a08b49169a170c80bd0171b1552de1b98377168d519e0f78cc2a8732fac3378b54a6530c6c89a8e7ea4a34ca461741a9a51e06a4a144c97863627d44cd87d08d5f0afc03641a98352572c3578371077a0e9c81c94df185e30945de8b8b16de2e9494e8ae9086a347c7ae46af8352572c22b80e3115e187c44b86af185e2a5456f8b23184a2fe45de8c2711622e2c604956b07e21d042e18f79126e255c4f48a1513b6263464b86b50d66362ca33866f16a252dc0608e3720e60ce45b781ef03fa1934185827f121a03a401f8965037a045a6c5c5c30e8224cc64f84a30f3e53f49a587591086494264bcb8b224248ac64b46af912e40e407188af0352572c33c88990d2a1a4490e8d8b2872539c33786af155a2bdc59d8c0518724dcc5cb8b5d17622b943a093a729d30ddc49e54e78d5e53a26c5c8af2ba6539c337830b1d6e362c23e847b030206ac2128d61057e09daae9c8e329d330e43a092bfa74e53a2357c6af257d572e07183b3112e22bc34a86912baa572c96f85410ad61594ae955d58ce657441a192df0a8215ac2db95d38a7221ec44282e310c15746057817f01b9572e1a1812b06d206ac23b4c8d912232341a155c9979256be4718bbc835306a4a1455ad8e82128c90747cf973a2e84ad78ba6835322643e781a907660ef481c8c2929bf225ca6f41a981c606a41859599aade5724373556f8aee55ba0d4c0e3112e1f3c44c869d0cf206a481c94e72b5906a607187cf24fa1b9c2bb85690ade1a6c43d888505c62184044836902c2004c0d447cf81c61f3c18583bd2b3257260c7818908f956666e486e72adf15bc44247cf912e1f3a906c3f10e991f3e0718899241a40e490e869d0cf21f3ca738371077e537c6178bf9177a2e2c6048b5107e2278aa6fd2bf11c6537c60a54e791324874457866f29ce30bc5fc8bbd17162dbc6048b5107e2108c4f154e7a57e36dc47194df95ca48745568af7167630e45d88b7b26e62e5c3a093a706ea24f295fc8e318091f3e90680e31132013c3e783bf257e4c1e9cd8b96a57f4874a6f8b15252b238cab747cf91321f3c4578673260e1b9caaa93550ad2214434d9295257e3b9409953078392063c0c6847708fa04cca0b830328a1483607188990f9e0ecc44b88af241a539c337804b24fa37243739555260e16dc27b852aa4fb105493e54e78c3e225c1d987cf0d3a19e40278673265e01a440d85692aaa527434d9295257e04cc05a903928aa539cab755718f5a2dc2ab7cc2f184a2ef44588be70e825662a73cdb70b8638744ed8d4311c6525e9b99478a8ab3ae460240e380f2038c72c8520a8a72e3c5c28b8d170e48845c15299a53230f2a18cc0913c62d429fccbd5179e2e6c5e68b6517a62d1c0fd85c306ea33f27a5cb77178a30f461a8b9317b63efcac64a93920a2f5a523c0c116ad244e3658c8b083a0b04467452181c6148448986c11c2e23347218d269227038c03c85211a161f54a2746979e96568c20e452181c62a4c52386c11c2e233448982c3277a3a24210883b0302061c34b873b0a8e14842df53bd9c2e1b0465f8cb30d21291e03c88972b922a4c90e80e300f21e6452387e70fc645a4752921d22d24fe49e85169978a30f46008c3511721d0494d4a4781c601e452387e1277a45a461e4a4781c61fb45238cb92847309ca02c8f117ad4fe6a278863117a19e47a394131d7e23b454a8b2317ce202c60453d191da30929ded2c71e8e513a963c8ed18514a6e5f78c2b0c6a30443c8937725d148c64788c26a41f43142f451f591e22e028b4ca9301c601e452387e1178a30d45c98b7726de22e43a08315126e281c4c68d4515b2201c6d58bda948f038c3f69169148e385a8b4c0e30fda2a4c3cc844f19723e5434e86cd070e35cc4f54f9597aa23c46124387a7c61d046f3838726fa2ed49f58c758946284a1c3c38717ce23c45e543878e82128c1c38e23156a134c4ed88d718e9379e5fc88f117992a4e0718e531526246c6f3944e9d4b23b46134e538d82385c466841d0ad655c26f3d3bd12f12a4e03c80e312361fb45498dd5289e19a470b927b0839375648d83b325a52bd6160834095db2ffc6078de718512a4e93f80e29237342464592cc81c72a4c07185438c2e) (ReplayFast.packedGroup 6 0x148e34e824b112e148a585cebf1801148e6148b9111da30046088b59175a1e448a8424b82c2038c58595cb1132049e40c88cf1632322c15a8c7d0d82577c44b82bb1d3e13dc43e8851057e4ebc2918ee90cde092c457852d024e04b440181ed0d1a02cc01b4523963220644678c8b1236487436095df112e0aec15f83e70d3a32e429191f526fa48649fc4523910a148c1b8937c8a4722bc291827e9617058458586c11c2e23347218d7296172264585537d9bce47d4a1888f1179e278c5a34b0b82c232e448d80e326fa113caef95cb112e29f66148e5b0cde22bc1b8921d2792577453e8b0b17822edc5638bb917662e64377842f1279577690e93c91e725772aefc6cb0d9a322c6b988cf05765622aeece5b0cde22bc6f38371185223c45eb8a81161e2b2c5e78b9b0dde24f29bec89726f956264428e9f0b794df60b0891b243a32e49be8f391972246cac455d9979e23c4604537d976e2ef45dc937d17662d145cc86ef22c947d68fa8b8aab132eac5ff8b9117b20fa4ac48c0eab97568c41487789db33b645fa4161912e0582abecca90f0951fe6f993f48dcf1b9c3d687a516ed1b9e5f787a716cd06a68e9821304fe09ec17f824c82c306a4071816128fe0ecc3738dc1115e19a4abe92df0d7e1a44a00856b0ed555f61a08343042a5744abe54b5976e2ff45fa8b4b173e51dc5f08b692a0203bc269924b1ea2267c44694b48dcf1b9c9474dff8b9e37fa8e9c20d23a547ae26491ea8dcf038c0d4816128fe0eccae5927d10721b9caebc5730ed551fe44c81610352038c33c921d28fe1c6c6e095d717922ab459d8c05182a2e5c5d88b5d0c4e0ddc0778ae51f1a324c4cd83ed07de33dc89094950abe1ae2aebd5d72bb2576e4708c10abb3575c8df922d01c63704763921d07e223845d695d916b1575e0718dc1243a22c498095d717ea2ee45d08b87169a10d41f880c106ee0cd44c68c771352402c9b08a6f027e19a490653019b82205c6f991770ed619a42dd91292b9a4c02aebd5d71785576621a8c92abaf2ffc90e8b9117560fc40718dc1086a56266498b56a107420c59f4c9381820ddc649547fa51e51fc60a8c05185e18845d88b9702c206a40718ae5188e205c6f9876b2b1212545ae949519aa01faa3fd47f251d4936337924ca8ff05840d480e327264e6e90e88170ed61db424a81ef1be656249cd8b45176e2ef4a3f937d16fe2e641bb8cfca7374e6caeac8e318114e6e9cd8eb911c62e946c58b50ab9b29bc1858517110956263378f9082c306a4071942902c2301460a85c32b124eac5ef8c151882405c44c94df17e62ec45ae950b08ba2deaac4d3ab285205840d480e3202e311c6f9cdf320b136463368df482c306a4a1481612756038c80b889929be542c6c895739132542c79c937991ca2f5c5e68bcf17362d1c5e5937916c9542e10983b723a5537e33683b9115d05860b093aaa5e71ceca85869282c350a40d4889902c1416640b876b0eda500482c416181c6405c0b095c09beb0f044574161a43a483477280b102c223945d98bcd168e2f2c5cd8b8107d603bc1bb8df482c319b445783c1009e04d40e581c5107205843b580152802370c348520d8d2a1a6c90b9401105a1daa8ded4b706fa2d0280bc6690b7622bc39e8735200a072c90b8fc9990e20e415c88849f47205c3b5876d2802085410692889be7205c3b5876d2802084410392888f6750041edd49d150e200a0ebc191034a075a0d4c89707b630e46028c41179206a438d80e30cf230547e493a70f662fcc3cf8df30a3d1ece9d38c390e822f249138669189622bc3cd8371074e0ecc1de9573172e1ecc5bd898d1f453f261ed8c05179206a407193a72756305461c8c411a662fcc6f9cded063622645d84ded8c46170c3a090169a6719a44578df320090f6e44b83db2b9e0f6c8df8d3307b6185a6e0c66d1f21362e18d83f106ee44b2699c8990e8206a469983db01c6362c6f688af077e37026f6c7410cda37026c5c741116a06a469983db01c619a4457837107660ef490e8d8b245a224c470899715d22dda6e0c8e12b99368e18d837d2b11362e470936e9a674eac1edc1a901c60f6c1b88da31a660e9c91383b3077a0efc44b921d1b162efc5d38c0b171a2d4c5f480ef07e237d26c5d21d19da10c45dc937d16fe2d8c5a28bb5294244da676cc0d29423702218c74108622f8c5c3920d16d510c63a088b51b4a170ca50893713ea537c503898d138627a450a92f32a2633b479595412136162c6c5843116ce41945c14dc1981a2e3c5b98b55237a2faa699c897113206a41ed8da306e2038c6e08bc1177e4df45d98b990e8234cc33683b9078237cc5bf921d16c63f245da4d3397662ee45e080e3168a34cc5da8669200934ce31384a309a611747478b6313d20edc67b8d3316fd3706aaf94e703520f6c6e095c10e8222d46d180e30b8637b41dc83c1243a27d44cd8a151be650ec3118d8a9be716ec6b78735026244ec297848d08a137b645a837101c64014a508ded1e724bcc90e831b076e37cc5ce50058b761cf439a8189242e07440448087200a574e4428883103a21826e0c1a907b6368c0718dc12b8323945e74dc18c3e19a445a866d1bda0dc438d8f3925e648741db8dc0a5e7170c3a089f51336285464e8d8b1739368e5fe8bfb2b8e0e9c91383b3077a)) (q (ReplayFast.packedGroup 6 0x47a2a75c7e31de30ef47788a6ea93f0c0c3f08ea310a22ffa56cd39b15b24ce65e78c9b91ca305256cc5c327562b6464d8bdf187222e42168f7913d2296c3c588dd17e6210c62385bb2671326e2e1831507e222d44e9889313de268c3c5949f0cda23945ea8bcb0faa3ba444c88af16ca3ce464d8b9aa93f23945a3885d28ff22645cd4ad9a756170c18a947f293e2f7c45c8f79126e27a44c6878b15b22fcc7748b7aa93f19b418a83f1245e50144728bcb0fc2336c77488af100e2d941b88abca8ff4eac2e1831528fe2f7c5ae83e929d551fe2e1831507e222d49178937131a23945e58b470cd2030419a837122e550164728e6e99b71f842dd8cda8a430c04290539b979a4c464728c04824f027c0939311184e4e6c9639404a73740e4988d311258e5724446874126224a3c3748cb92a8651fcae5939b2a5151fe65c8325293e1f54a3f539b99720c949b3949f11321f54a74939b16ba2ec45728e291c7a01faa74cc4707e24f3a76ac3bd06163acc38b81b31da9527e9ce8c38a623513c3a0942927863e52963cd0b1e8e396a94dc90518693a064418e8110f9049e0938c2728460e1c585c8e318810e1e7a38c3a824f027c09383871616302476ec8ed18212c2e1c38b0b178a23b45de4dab9e8e2f0a585cb0b0b860e1c374831526224a3c6858f471b564f244038933193e4b1c94d8c351dba35145bb5311862a170c9478f47279225044fa8a5d13d22264721931111ba23b4a4f4b0b96160e1e65c95c919721ba4a7495432b964f8ca9483152bba0e1c5f955dd8b860c5445a8cd709a6238c5f355cb877e19bc8b9554399725152a74ccb90dd2515444c94e92a533024a91c8e3182953a6a748b51185e2e941f8885ca9d30c544718aad16762bdc5ae8ae5176222e4a744a7d801a004453e54fd979e241460854f995b2347c73f4127824e513a76ec66f00921f9c7ac87170362069c76e500d801a00440078a3695572174806915094fb003c5574127824e2ecc4788bbc824f027c3748325062a379ca1493c32bb22aac53e93e3024e2f2c1c3c4d311724ba2093d3e30b864f0c18a83870fc6226409393c919ae134c873c8f117cd0e1e1f483251f2a439c6d2869d070d29f69e187e11132049c53e4aababb24d9ca1483150b8653e45e98acb161e2d1c5ea88b91ef20304449893713d2265c4ed860f2822421c89080e90d3a193455588d0a9f3170c18a83e9299253ae6ec898d117224daa64c8f116a1439e4668b19100e439c5ba53c38faa572a746d0191379162e2b885c08a431f8c43e41178b9a135466b409f8cf214840b08c3f1d1a532404f8741186e429c9d98741186e31146018325102e045c4ca8d050b16304c5ad9087277b12543b54117988a30dc40b8bc70cf2429c62683f1062a300c192858b16b60304839833506722de41b881ef06161dcc13f88850a36013204fd4c91d1a058408b8c3719e20584626809f2765113e18282111f15027e0b08c03178e0c5460985c3116a24dc4c689db07e2045c61b94c91d1a1484192844f102e4ef40609087013e0ce29decb5b0b1754446f94117a9923a340b08bc70a424ef418a8c3f189a22d41f893c31806304c2e189f513d224cc653893712aa26344ed8ded17e254442dd8b5b28360304839908722420cd419c8b79094a1a7435a837103de1d542c5830b0e7603a413f81b7007e045aa64ce8d2a525322a6bc66b038a1ce2514c66b0b7628a2a64c16122cd3a360b08c2d1d1a52e647694b9270535ee2db8d7aa97332e4624541181861ac42f55359818617aa0dcc621037100963d08024a28b1d248a24c979172325a1abc7a906ad181631d8604a673205c99c522f8f3e48ba649c3131925232e4658eeaa4eb1f5c93a5297882a4a5a99ec79f29f91a162e28684a623218ca084dc7a67a371a684cd091c124b32678d31119e1456e1ad80f301e24d620dcc3770371202e3d8880a804b456c01247f38f3e1fca9a5c6232695494e0af92529fb30bfc7ec5461911e5182a54c0672a85428e31190a29a630e3469844598f421162701c72b1c05520ea648dc0930b02544c253bb88824eea78ec6251e394b9e008916ca2cb170c8b248cb91964b9a919c7f924654a8e03592a2a53f08ac94f405f852e017a8a5c7ad229551ce22094a8a8631e84a91424980d60922120c06b048150962fb94d6a26f18f489b4e2d8c7638b26acc6471ab11a1645986849f37371c7cd53f98cc250923c5c6230f154ebe18294f8a6fb20c486c536b862a520a9b0c8b526c14aae3ce88a4a197195486552a18aee4a82935c6292555487e2dd921ea09b0e3c82651bd88ae46f28f1c6c70bf1240648094ea98a70c9462951c9873635928bbc8a328e545a6045926a952f123c54b4a67858647222c5c58b166e2bcc55481ef03ea07ec0fe8b79121a24b418589091f1613545ad87830efe18440768a669f170eec8f14ebf832a0532746c16126d1113e0b08c448497205c8bb416182c2092c2278f472a52513a729c81f0ed61ece3d9876c9c874d9c9b78c1116b21e447c5483ba9722ea2291c56b1075113e0b085231132113a291c6c11ca6385c46682c3277a390c210444f8a46113c0b04523849605849b581610d96092c07185231d7e0ee44898e8d115d3afe90e944f077e225c4578c290cde23b48b4452382c2092c2918dd5289d) (ReplayFast.packedGroup 6 0x3a24161806d030e48fc9128b8315b249fe4778b92a47f2e4458c900e9b6f23945c041a7834e49fca5c8c2c9617084c8e981bf84fe09ec16f824c834f027c93f81a7258e40e493f809f1616069c96381610e8236dc61c8c47251e0ecc0df4db7813e49fc0d392c7251e56bc44c809f24fe069c5858741111e22340b08679273a1f5476a923f1b6e302291fc3b30faa22bc30f81610dd248fcae58fa3272548fe4718ba516a24a745b78435070238a471e8358837f205c12587d50ed61c5c7d184b903664b7c0df4b0b834e4b1c5c59301247e2e5a0d3c1a7184e2e3c6ea8b0a834f53ac6ea928f1baa572444c8dd52a5237540b0956d0dd2170c0d392be901b1f541d9887b1056203441c41a7834e058438b85a10b2655b41d986e9252a1f544578eb310f60c24415931f2b514a566ea95e10fc61f8494a55e1aada069c0b087171baa0ecc3748ed5115e56a4ae592972aaa3d02ad4c61f0b8656a20d3d56d1baa0ecc0b081b3034e226423b847b082a4b7c20995f12a52058437485c32bc24afe6178bb1257e188445c8dbf2b962d72af8c7d510721dac25c94010ae6414aaf0c30b02c21ba4af087e110de4d547a055e18b8622bc30f95a92b964a52ad4c8b511c62e946df8b50aadb51546eacd0b1e8e3752a8aca1524d9540e3378b52a9d72e2c98094bf91da2e4a980ccb9260d49fe04f9301297e40a493f94f6a9d32d4c5d394e79c5238f46d154bfa60223e29e1c94501894c06a14891b23e936fe18d95c51c51221e403887c870f55b460a409f8cf2027c0938c03187e2f1c1c387070e0a40d403c88871b7e1d0461b8c45214e4ecc84ac303102e214443e4dbf80f2304c61f90950e0e1c1481a86e92766170c7bc89e90f162fc41818ea310a23112443c127070e2f748b388ef0d82312458c8c44870f049c61694b926d2049e04f8325024e0e1c4438bc10e822efc5e18a89179236fc8df903d8faa4c026dfcbbf17862a247824d0d91ca2eca544c6c12b51221e38287070dd24f0c963888718820fc430b8c0d17fa1ba41929514910f4b1c4478887064a1d045448d0d1b7e37cca5f8c1502b62fcc3c58d3b14ba40f2a5fc3f111c2576c5f7878b13d23574a5f804f16ee41cc5ac81cf077e539aa5fc7dd11323704a5f4df38e82573a6dfc325293e36fc44c87d51be653a26dfc04d064a30e46058be916a60fc43c589e91aba41cca758b709a1b0c943348cb724e6573c3ed88991b8222bc1b88dbf15ca056c5bd88dd1a1a540a6dfc3f11b7d573eae78c38a4e70ef493954e78cda22648f453c3a9ce1b0446693c32bc230f4af7c8ef17ad5786af787412bc14f0e9e18b191cb557be40f95e9988657964778bd8abc32f544778c34a9cf539cadfcbd72b1b239462054e7864a1d04a7393ab08621f546f993f0a9cf1c1438393ab064a37d4135881727e109ae33487e1115e16ec66d88850eda003c15c826b042d37d63a08431a9ce30e21c3c09f024e1c1438386e908622ff46068bc10b860c5445c8937131a37d4ac68387188156365fe8c0d17820c941f886172a2b527c5aa885d20d137d618a8bfd064a2f5c1f48dd911de23945aa8c3d188219b49e194d51b571f8c6fa4431813e049c38287070dd210c45dc95151b562edc5dc8325274e56345da84d30c464ba444c921cab1b2f241928cb7237d54565db832517663c1436088cd11a20b0c21081872a2a2ed43c589ed194e56345e288452bc1563640c8bc2aa2b2b649e5c8ef17893c165d9852391ca2f22218c09f024e1c14374831508621b0446688d1058656346858f47197232fc9e485230aea15c45ff95150e0a19a439f93cb08da22bc3f38e030d3213dc00a8f04ab1b1b0446688d105860f9c1928e890842061c0c595bf2bca56342df873f0c3e57b445c95e8abdb2f3c4778c10abd30c542e18cd709a64ddcaf3c8ef17955636af288b92b1a170c9b788ef179d563618a889313ea268c52d95e911323ce4af3958cabd722bc44c83c2abd3493444c8f39297e579e42288dcabcb2f34af1c8ef180157863d28ca0ab7f1b044688325119a0b0c2108187062a20649e48bff15b2545660785c313a627bc3c58bec95b319a48934431862a027c09387050e0e1ba41928ad9151210c460a85c31172274c4fa89ef14b61e2c5f98cb702b640f646e889915c932dea4f87e12bb910c619287070e0a1ba456c8a89062a19e445a84312bb6170c4e989ef0f1632dc4708bee996f22d418a95db0b8624cc6538893136224dc4c68a0713a627bc1f886692b7e1e643ed87e7196e54544708b3316ee30d4a9981fb208a544c3ae8339203624b47c485e512ba40f41e755bf9b8256fc45755df8b86335c4709376ab7f0e9c6dfc8e1297d10c645a832515b22a2418a949f08621e643ea87e30fc256fc6df8c0aab7f22d41f88315064a577cadf8be2abbf170c917893716922d9c4c69072886322d418a83252bba10c46df8c0b2602303a6dfc5c32942274c66b89ef09a63f845a4889901de2e72218c04d062a1c6c192874b1de236fc4578371074e10c2aeec6690b7629bcaa1c04b23c9527e6e081cf077e19b4ae587e3009e47a409e813b01fa3e040708303088a29a2544cc0514fa238460095dd11c23004181949f2a861d2c4708c01009a53ac54455dd97f61f549808bfeaa8737040e783bf0cda1f8c23d804f088a)))) (q (q (q (ReplayFast.packedGroup 6 0x47fe0af800d0166099c0c591fe925f2a845758b2f125d566654c8ae3164e24ba41ec57710793c9642f8f2508e9563e5cb8bb106262e5c5d88b5d2ae70ddc72548cb91963622a9ac3012a4708e413e550b977a2f4c5d28e7f16dd190e6208c390e82190a0d3c897034d5306799949782ae099e13383e2a8ab221443d82e306191c765cd8bcb168e2d945ea8b8106261c72a0ecc0518722fcc251937a8c871e7c6614639843a06fa31ac63517c218e45a446358c6a190c5a5540790721daa9a9c52f0a5a15b42e05077ab1e2f127d1cbd5174e39fc5b84f4786b63e34a0e4f3d8bb60cd2585c7dd076e2c2a78cc6e7187a2dcc3de8bea86e70dcc1bd8b5e9be30dcc6f84de986262e42213c2c3084d37362ba84c6927753049e548f99cd2494c34c41a7834e302447c8f3d1972548a124d0c51bd1074e59a83dc834f23e479e8cb9207223e479e8cb928aa373478c8c250e8230a46e68c251146069c2e188f912763c8479e829f0492074c10c8da527c62f9c03595c29e33170c49d88f90766228c0d3840106863cf4a398f211b9a32e43108fa31e320f8cae895cb1e8d3c6678c8b349f4718842e183b3080232e40e98f4791c630e476a8bf283a70ecc20083431e42572cae883e303a62cd276ac74114931e7c6c0493b927630ec49d88f91e7a32e46e688a3034e0f2c44c8bff1e8e30a249dc8f91e7a32e449d903883a732e418587e3077a3b54acc8fa325ba1a540358067103a100c0ae918d110a11f459885bd24c2074a49dcf3d11f232e4a2a8f3d1132373447c8cb910c6115c45181a70b8641dc5c5893b15be30946178ba50e820c4c4fa893712e6266c50a8a0704922dbc94e81fb0f420dd4a18904504b20d64a99843d1309092665c830b0fc60ef476a959919461c8452492dd052e080c40e8248a0ef3cf444c8dcd11f232e445181a707963d1e47186210b862e5c61c8aad26e61d047a395cb17e6525c251879f13d24dec8fd8a0906161f8c42188870eb13d1e59d8bb103722d7279ecf3d1852501c79ec8f91e8e4a3a0dcc3130b863f6c4f489f11aba256c0dc4dcd91f2228c0d38d0b2a6a3c8420083b3041a08549a987d5113251cc79e851d2a16057c4158dcd0ed621ec259808510c13cf610a820d049652e440b90772ae6238c5248f3d1eb555ce5278f3d240d54d647c93531a16228c0d393f50faa342c12594b9102e46343b6957320b22b24ab684af25824804ad488e31eb654d452455a9a40e293ca9ac4432a6955ce3ea830b2b9a3e94442535391f2342c947525382ae3dd283bc4b320ee54b214fc2972b464d4c427800f02ba0f8c14f91d49a8f170c6a34f3d82be0224ad48f3d067e48046af95729e7b057c0598f3d24a556a606480fb0165568e428829526a555ce0af92dd1dbe1a6c1ea85412a7a0d0aab6c82b1d3954e60348067107954a60338215190d542e8ea806d02ae1472a2cc3b923ad50fe4108541293a5164734943f233a1a6c0af94baa9ef1f74a8551d7a3aa475c1a1821501a601b2773c7db1dcd53ae3b881230ed924aea5c8c46873b13541ce44a9808e24ac25454b98faa4172963d5a3257947ce8f98cc291f323e445181a72796530496394f6a9172414621541f806a00c4019913ca797507c46648f9a58e23e29cec6b51c394c062a4823ea58f228c0d3942923821b2c36692bd1ae6233a053c0a706653e8e2a395392aa937ce4788f5a901b19a43ed88ae8e530584383870511320ecc3ea8a89115e3e8c3948727101a0c0c23d82ef1105203643084551019077e0b087070e0a22646ea86e903be4b9c6f98542a24b11f417084769be70b1c6ea83b31fc632dc21a831b1d5e22e42e192c7224a37ccaef88e10c462fba892c45709f219a493988af0f324492963cc3902b648fe3a09238a24b170c18d88e115de2a945998c3516ee1d0411589f5126e44944b9899b13d22854503884724963f6c3c1904501e603c449c8985227224940f9804504b532dea458bb083bf058438387050766077c7a28f411875077e0b087070e0a22646ea8cb702c21c141d9870703be4c146078f4186062144921847d25be549477741df82c21c145448dd511721ba42e181df0f16188c4f489f11a7633dc4d18a5d1a723d0418d843513ea23743a087470e921dec4238849164e2b8c925922f81e603c46354f41976248bc5d341df9baa0ecc0b087050e0e2fcc80681df06061f8c7a092432a4a4b7c23e503d9b92220265bca89076629f444c8c0517ea077c3f18f41296a013c921891b8cda47a234bc5230d2e342c5cb922d0a4640f45c8469782c2148c38287070dd21a5c5c988e1172e3d1c5c84697971a2e145c38b8f197232dc5cb922f1705148e34b8b7f1766148c48d93ca95131f8495f4697951248fc34b93ab02c21c143ea94df257e3e8cab98c46a57f19a42dd88af239a479291fca89247e2f5c4728c41123623bc61e523f95120584374923f257e246c36091a71cb64f24a098899181e170c79c88dd14b655d479c88dd14ba250418d88ef17354afe99c88b91bea4eac91f81610dd222642e192bf17be2ec418d916513ea2d744cd94df1cfe1f8c5bd52bf8b8623945ea8b9b245e2f2c3f094df168e189c6df523f979a4e6c48d95e295132e1c91f929515122e4294acb8111ca2e5a91fcb81170a2e3c5c68db7172e1b044668e17100e) (ReplayFast.packedGroup 6 0x69c8e287e31b22013411987050e0e0a441808243076e22bc13e872705da220a121c05f034e471444c87e31b2208cc382870705220c040268273048610a4539934f05ce14844418eef04f21694160806d02ae0f8c1f3939b0d1e328cae094a10b8637a445888e517ae2f2c6f68bd4848747141214a3185820872121c3010fc6090c2908eef146244741f28295227d0a4673788e5240d08ce0d3805f0fc636440268899238a0a440438301146e0edc13e827f269e08cc1078edf01062ace90b9356946f017c1488301010e069c3f18d91009a226413991c5146e29cc9a785211dde09e41608a49a42e4b7441f4a3780be0a440d387e31b2201348e283010fc6090c2908eef0b0e28c60ab806d084e38822c3d1cf0d29090e043808b05d23a5c1f283dd04f2055c1214291834e017c3f18d91113247141398291076e22bc30f907b08a63b7c6e2820f040a485c9ab8a2f15662abc51b8a310b0e1d042e18a48a0f702240ae8695242e1cb418395d28523069c02f87e31b2222648e2829108a61c942d98c810d86485c1838e9f056e331e21383dc8523017c0d38089052221840ae87e3238a57243619217060e21f415b842707c50a460d3805f052210a40ae80890fc6364444c8273238a49a4183828f2ba60f8c2d283e70d1e328cae395c12942170c6638c931e4b23945a34de98626331e5a08b83171e2e3407784d309461e7c83d4ca3982a30145cb8c9316b91a3e5d8854d91ca2e6a148c15d0fc6364444c91c51dbe070608681b503824472139c1a700be1f5444c82730e0a1c1c347854d246a0a446518a7305c20b9c6bc887d105a4992651cca302ae574441c824100da16e46638d7899470f7c1f291d505ba35e2148c7070faa57ac393829114e61d4e17088828a9b1a3c0d382730e0e1c1444c805f0faa537c82c93cd052229cc17088831af221f4391883902ae1a64a00854d002e3ea2148d1c50522055c643824316790a4688e83e50d860a4434c94011f511a3e0d382730e0e1c1444c805f0faa47146c8804d16161c941808d790ea6055c34783e704cd1a3e02f81a7238a226413986e90faa36440268b0b0e0e1c14392868f194637a45d54ca3988e571c5d595c119462d1c42e8b80994745945ab468f902e4632139c89900be1f540d382730d1e022c2d9845319463c9464086c3242e20e474f8e3585620aec1ee4ca38b661f546c88c810d86485c41c83071d3d320639d950d0d291a3e0d3805f04e61a3c44c91c51c6a3c94906923519461afc36192171c263202651cca30b0e53041068215258d4bce6518291050e4b1e9ab80828b0f475420585b90b0d48d67379305201a29f47a28a5914664f6481b520d9e4a1f548e287252bd648340ab8839190e1dac1218ac928020f74348872d1c093c9602787d5238a19b4a6f920d02ae02c47728839190e04d43b58243159250041ee869114e6114c1708731110538d60d387d51b2201345858725060235e43a986c324691d4e18087d5107201b429082111d2e09e2392ce6f240e4c1453e8a59146638e4821468fa972205ca00953b1b8612fc2dc87350cda4bca139c7d5034e0574906405f834e228c02f81270a461a5c44c827303be375428fcbc505e323845e44273834e228c09385230d2e0ecc0b087070e0a342c48d804d00c62c2c9ae82731e4a0bc417093a508fa07347ba42f188ee11d40e682e305ba3dd43ff4273a5be104c2a088212511017e0d3805f0e0a1c1c17882730e4a1afc360921725ce0bee17d935084e7069c02f87050e0e0bc444c84f50dd21c6c33c8d890d1e4b9c7578cb7088251cc28f88b11fc6170c13992531fb627a45048cf71aba38d48438313018221741bb849513ea0cdc1f3875318660a545688ec9240228ba139cdc1077e073c33691e90fda09cc23d468f85e23624347935c923737041df81cf0cda47a43ee804e91f30efc0e7891a8d1f0bc4a1f92c10d1e3c841d98ec328e6085497e834300da1fe60c2847c8d1f0bc402f943f2582069c383870511f2546ca00868f08820f8c007828f0ff147ee0e681909e5f0efcadb42f1834e0bc436093aa87b30a3c7ba880285e34eac02f86e92afe1b8444c92c7034e1c1427a88d1119a0f9c208840d257a15ac8fc8f2f01c24f5c33689c10d320f5c1ec82f11e322ffca098e5b2bbe57b43118c4323f657ba178c3c1115e04e4139826905e200daaefd5e717dd55fe49d93aaa58f4eac96388d0a977073c3368738a797013413f4af1ab9a1dac2b5806c8e430efc0e7866d026d017e0d3805f27964d7202fd5df034e4f2c3908af10d2a057402f4af18cf21c6c757851f0d3a1afc90b92c115e2515c40388e125312bc690b94a71d922bc2707c3131c1d494e4708b588e43069caef943f275a1c8425f92530a8e16fc39d8735039a229cae6806ca4a71c8465194bb24a61a4a9d6d43f0d86485c7ba828f28ae518c34694ee80bf328c34894bd25ba2bc4007805f131e0afc9d64c81842a3f92578d3d30a921c8435f84c715e22b44abf84f48ff31fe464055df834e4f2c9d555cd8ede0b043b555c982ba455228fcc411872484c28f8c40ab8730546208bf316ba2dec22e8bb0ab5f4c040ae8edf04ca0202980c08701124c029e5c6c11c2e4f2c6c48411257a15c4659873b0e6a537433681d0a45b48b45cb4f2588aa3c92ad4d5cb251d)) (q (ReplayFast.packedGroup 6 0x4eac49d95e884832e6c4778bac83a716bc26e8b0528d107065e78b9b168e04362e18fda81bb1c1cad7405f967a1dba015c1a71146017c015812702c2148c34b87050e0e0ecc39481df25063d045e1402b834e017c06e802b1e4210041d98343021a10fc0e98241009a57441f18b350fc60702120cdc11e5e1f8c02741d38766043421f844308023c8448d820d042a574490b851d0d325004a5c410d880231c423b81cf2ba100ae06e805f034e04342148443087e11040e98233009e0f5c651824109e616cc015884f0522130c121402b9722303c5d5802b16ad074e0d387d5123601340e081d30e0a090c2cd82731d3e20b441c9217039a46a20e9c1d314f9090e2d9870511060c2423492170e75074e5199305201a3d148218a59206e03bc31380c106ee0104189822b1bf1043602f81a7238a0374086808b010e527c0e98233113213cc121884310a24e2c17e83c99b4a323c5f442fd9cb62fb41e48ced271e281c6648ca1181d090e02f80dd021a074c0d382330116021ca4f889909e60c0c21382430e66201c1f382fc8793302c2e183c885fb0bf45c888d7279d0bf617e8bec8793302c6188b8d19022e9a17ecc3b181e48946194243860622042dc92c126a21cac39892f307b9074e18181a70faa074c6bc82e92741043602f81a7238a037408682fd0466013c44c83d70482090c65185b30b36213c1e4886710de048ca8b87f289e72e7c5c2831309e5320618981a08793017c0d391c5021a037417e82331132013c1eb82410486328c427859b04e63a7c1e48732946f302c5f48c31174e52cc5b843c994ce1a4217ec1a711321f546e0804d0382416443087050b3609cc6bc8e9f25823ac441c4273861255ea086c05f034e471406e81d30466013c139889907920f5c1208edf021a3ad465184c310ea0bf43f9d2c10e67450c23a44f397ea2ff45f087f317f50bf603586bf05f9130e2d990d90246485c9ab873b09e607348f7806c87af520c38388f887935494a8d4273834e074c11991c51b8222641208edf04e6043475a8ca30b66220c43d8309242e20fc17ed3570a72130a139c2412b5e328c2d9829110f509063828707194508ce3f18ef11b2201320e9c1a711321f546e0804d0382074c2dc92c104662cf47c942338b724b04416883910ee485c0e6815714d206420e9c88310f60c244158839242e4b040e6815703221cec39f847722aa037c6b1870523fd07061de873314dd037602f81a7238a09cc11980dd146e070442882e905de0f748ea840b0b721afc64086e903a61e64a0a41d3a9be0f220e0c1a700be09cc1198a3701ba47140e082e105ce074c3cc95a3048216e443991d524ca51240f78c471cb630cc5f68bff1986281c664938d11ca235c5eb8ca1179d090602f81a7238a037451b82730466070417382e103a6568c3cc8e05227e311c12086e92719090617382412402099c79982c1242e1cd439d866d2a1909068ea83d714ce15ac34941d39dde21f48ea92652402019c6e241c1834e09048ea85b903a61ba40e08799084e50520e0c1a7048247542dc94df038109061ef83dd02ae057c59a8f328383069c0e0888310f61ba416e82fd048244fc90b83c9a21e187c5f68bff07923694647d57118610f2661984a307912b4614a8dd2884f0a5412087fe853f44fc66342419b92055c1f241d39902485c14382fd1102299c1ee41c191060bf490b8c8081bb08cc139805f034e471412080dd03822264213886d053e114c76f8c810d7e1b0c8ea81d31fc90a7e433812310da022412184f510c2069414f952515a21cec8ea8081294e485a213c1a700be09cc11981c11132471412080dd084e16e42d98c8f08a60034008800f2a5a28fa647d1d502ba57241f186c3242e2cd41478e131e65109e8e28427191e114c76f83011902220435f86c3242e37161608fe4991f022464781a50e761cf435f86c3242e19b44568e131fca0824a724c8f82ba0c041ef911b07ca22042059217191e5372213c29f2a4a0a448ea952d110254ec229830d294e02020e0c1a700be471412080dd0382109c436889908a60694453873c884f070421481a700be4714139823304820f2c44c941d08a60694213805f034e471412080dd1132070422988732b92485c9f8828f0ffd29264728bca884f069c39e866d26f107060d3805f238a09cc119824101ba1e641e581c110da090c640869d11325074a02884f17da2ffc61984a3271e283c6829437181d07060d3805f238a09cc119824101ba1e6444c81c106020f2ca0e81a71162109c2d285b32a7e4c148068a7d1e8a2964821874109460c4c9a54427834e09044408291227e109c52483dc99033204336873494933bd46478017001e130e2799446852352a46e441c180be069c8e2824111323b7c0ae81c1034e057433681c50e721afc8e742418e0a1c1c14840dd846609cc02f81a7238a28dc44c80dd08a602240ae824110c24c0414f84c327620204a8c921723aa529a120d30b0b7247541f19245056e292206ec1a700be28dca6f8899046609cc8e28edf0602371412192350b663a7c4278c81227e485c06e82409b8b3bbc43e91d52a5a20fc89f82c11e65328e51990372a7e4c148068a7d2086170c89b4a378466017c0d391c504e60f2c44c93f7283914869158bcc860338d41864243811256bc430423380be) (ReplayFast.packedGroup 6 0x1b418292f2a5bb04941dd80490fa64d749c68f8109ca4b74064889d113604429c6c7d30776012491e812501f606bc0e180811e1a1384069852f0a5a15b49bcd2df273201b29aec23b05fe09f29abc4e5269f16b4295534b8fca3bfa996c41727054c9e1dd8d64824b0494335866f07764c066b29382a5e74b9413e847306ce0932972c08b010e0bfc13e8d6108e54b761dd80491e1a14bc29681c90ada4a0e96f932700d91e5601c8111040a08d413d436d87760d0c024836d25ca09f230ccd651dfd0db61dd8345040a0d0c200942f0092098c979813306da186411d879526624b74941845508f54bce1dd81cf1aca3ba49c1524d802a044230cc3bb009249340998f0d0c320db445052e59aca0c2c2378ee9254e3c3296ec3bb009200e4ada8ee108de09f2963c1af08a94a9e3358efea50703ec0e18ee0a4f716542d0873ca4ef0ecc7aa52658fb6497e3319270a4a703641dc8667254e04f2922c30d05ba0b841ee5235919e2334913c6d50839284e0fd8a13234a02ec061916aa44b19342f6520d9eea1dc410a820d251215a40365201a5b623340c58d26a3ff31144738c42a3f308843cb51ef8f8e0ed488b51b1979e18945e65093a126300a771c81d1dc621f28d6c2150ed93b4e2d78ed299070044641516d83864cb2799d4271e6519164f786108c6f19145a5863716a1450ea858c26814f33dc6ae80a70bd107ae0f58244a23b08ac12f50f79f1643ce0f3824c85af2eb41bc8b92833f24c4496890f033e03c416b50af84260ed41a04f779eee0532854c035006242bc56b419f92722424078819ea1272fc42518c3698df2fe46378c24a0f7329c6b35059990e084403646f18de246b280bc03101e9401623a847b25824b7c161818708493fae6ab8beb1fd31ed46184fe5967e539c5b04fd78636335a676c8d119da23327e8cc2717f22f9c3c58c089e830c2443e4f35866a2d7a094c479025211d2797ca6508f13c8e33290f69e2b20e42194ef587520124a9a4ef1960642a457f4edf9f462efa768c04923c9315661c8d6b1881314e6298c5517293ad6a4d925f16813a4e1dd8f229cbb08343b84e3598962e4c1f88bc49a17342c5e04e2189c2124a709c04b0a5538361ba8bae9ad32fcc60a8d691871380e10a8fd09bd33cd434a4dd598124cf461241178e8e045a6e2c307041e09fa6cdc04d04f1358e02781328417082c3b64d578f3a1ea45f44d4f860e09fc160887e9a6730ec6078bed29662dd2685cb8f07e23102676ce932181331e7eb88d08f5f312c3d78c388ec71d8c091439583860e52647d1e903aa06140c485fa99031d04189926d03f63972582c0cb0bf92a2653382c11b3529f683f8804948f0edcaae493b8e4a224422e491b97ae2d1c5e78bcb16ca1c945cd4387870e31023f9d4d517811e3e7f491e28ea71b1ca3e88d11fd243cc2ff473387a601b2394c72509a62234747472589a608ac1c080ef1a9e49b238eccbd1f52085c03584be838307045e6469790b2201230bcc0f2816351a2e0d1c703a9161e2b785c08a4732cc8fc44c78ae6131a28fcb3507c513ce44a805e898704c4025442789462f8c8908b4887af3704334852f24e6012a139d4a11c4509c6147881d0ffd09ae3c9887e8497291c5c841df971a0c4c5d341d38e3a2f4a0b0c7e70782424a093c4d3226503769608476811b1f8c6c8405f912e00ae0d388a30056017c09381610a461a5c38283b31baa2a2440681df0a3d017e0d3802b0cd2092c04691732b961f842dd83b32bba1c14913846700bd02360d3824b005619a4939808d1e4210041d9947325fa203423e8343166a073cae883e2811b069c1258f15005619a444c9273011a110c22080dd25ce1c142d787350e7a119c34e9217039e22bc3cc81d3100e515c9d441d3996e48b4189827304e20ddc92940dd8882110c3348d0b101a037438294e122d90376220844308ce46c42d793ad279902360d3824b005619a493988cb04d6037441b808d0e0a1c1c97381d3053e048c45493bb25821afc2bc873f272a380a14fc66924e63704aa141d38b6a1cac96082fb292e01b2046c24b034e00ac33488cb04d6037441b86e11dbe49ec960858707ba05740ab808d00da1e3c76893d303a64b9a06ec24b034e232c9168eaf113232dc06e829f0dd21c1497382951aae04441ee83e507ce3b943908fe310ba0bf69298b5c853f069c015824b0cd249eca8d42739d5e09c492988b12bb6185c470862713c603042e18b3315de30d41fe94ce84e3310461c8b7b24ee3832135c1a7049600ac33492730fb63704025826b00be1c1438391e50b6a1cac960847907ba0b74158943c80bf19a43ed927324f64b042c3805f07ba055c2578ac900da4b9483a426ba87e546a125c1a7005619a413987e10b7622bc44c826b04964afca6f8705200909ae21387071fd5092e12581a7005619a413987e1113222bc8e285bb04d634cc382870723ca0f5c3f08ee904e21c94441888505d20a7a135c7e1202e1c14383826b105a20e490b815715b2061c1ef424b834e00ac13987e1113216ec17e824b1a661c1c213ca730ea6114a125c7e1202e1c1c12542fd834e00ac33482730fc2226445791c50b7603741258d330e0a479417e83d7abd604c456c86bf0d16473a17ec7e11dd209c439288511105092e125881704d50a461db88ae84e7))) (q (q (ReplayFast.packedGroup 6 0xebc88b4a8b912e22646e081cf290623e40448a8aa3df297446e51e98c4e539a0e8d1e501123d6439a873d031207428e4c897112a19a43ed85bb257e203404583b3239a4c2c2cf852ea32319a4939448f94ce063c247458394ce063c3b8848f8ae6123ca78806c800322cc00080a50d0a43742c18534a2db15d465f50f78ec65562878c1b1027540863ea8f909e73197c85e46e380ce1b8a6d1cbd3174a2d446d18bbc9e53302460a86a1180d0db65fc8c6f06da17a228fd1c1081a233c6b994270306147a78dcb5111e22d1a783cc090b862fe2770c6f520cd29ce1f183dd035629ca582c42907ba3b2a538cb0514e22fd2765cf3928d93a9e7ae93c706bd3a767948c069d23389c2f68d6597e6128c61c4d3d974610bc5e84b0594e23a9a4fecc2311ca2f4247dc8e51d21234e5ef86a51799209e48c811e8fcf446c90483de8f2b1c142d787348c6b1b446634619974a23c45cd4617916e30722c5d48d00d915c6077862d21e114563338b048a2723444138e088a1f08ac4cc44df842a01b2255c4cd09a231aa08ac313140e284463b8921132e266412e8115066d12465fd8c190d3e30921cacecb184630bc34f8c0486db18d45f3863d16a10dae28a804e84df1c24978426b86f20c4c3da91ba8353233c466840f1c1105867db891e8253450496c91e6824b143c25f84ef0bea4522090cbb917322ef45bf8f07168904160368d271d3902b602483bb26ba0c2c9a08f8b1662070c05682bf08f902b6024803b06160eec9a08f8b046e02b40e1806d22da11f40d7818b026502b6034806b0b6e087425c883904d614aa01dc3bb009202b409081050fa64d7491e812500da04a418593411f16058459881c30266032401d84e12b6905862db935710a615d443f412981c619bc9538121024a01b408283bb00921f4c91e81a9264e03240fc84e1095614aa092c1050fa60492082c0e3025204141dd8d650256105c1dd834104de11f2082c129082e048407186590cca19bc05683bb0092041418282ff00da4c9c064879503f20584a6c82631142111c1b741058252105c1dd804904fa04148e493ed01f904160908f8b041e01b410283bb009209f4094841701c6032409595b525ca04140b041a9882e15bc2b888d282c312ac00884dd269d04a6071866b0cde4e0a082c263020a0932090c0ad0776034c0e48ee0820b111c1ca40fd8776012487b827c80770eec0248dc500da0eec024830b0b6e498429584ab0075038e05683bb009204e46bf836b1d2603240e180e301fa0484082812902c206a40b08121015a3a4c0e18049077604e406b87d323de4d7400892028353144c8f2852d26a615b46e2806c82c302b402480e31afe144c0568e9300920eec09c80c91afe0dac06b80e301fa04840e18105025200f4270849102c200448c882ff099202d48f281bf04fa083c74b82e500da15c42db88011ebe3f8c9288eaf0c42185a0b0c1a700f21a4490891e48253187426f94fa824b083c1828f8a82433ba407180ad00920eec09c80c91afe4d2c77f83bb00920c2c2d8827d1f1614bc0f384dd007503f607180ad009235fc07e85131eb103fe4708c1e81fb02b474981c300920eec09c80c91afe1c5c082937f00920eec0568e93038604146bf871706d603f407f4105840a27f400740ff81c601241dd80ad0272032406b8a4f1136227c07f87e50fce408207fc1a9240503f638b80170022464444d88970e2a01e40df93312675038e07180ad00920eec09c80c901ae0dac3ca81f91d26070c26e801123220bfc26f84e101fa35840b088a081fb02b47498049077604e406480d706d61e540fc81c309ba004417f84170251038e02483bb015a04e406480d706d61e540fc84171afe038c036820f275e0c149c88f8b0fa60934175812881c712ac29685290fca16b42c5856f11a502b61dd8049024a4b741b687df0fce01e4056931d01fe0dac07184170f2a00e426f8d6506820484107826f00da11cc255810501fa14a20b1c5770dbd0416056810301fe4b741b687e700f204941b58163020a0eec024861905fe0bac13a93af040a01b401c84ab0a7e137c24946199f021154271840107c60a3c14b806d007212ac78d436b8776034c0e48f0c81fb4ee424985650b1e153a07dd3af00d9038e30c836c815b0eec1b680ad01fa038c07d80d302420dac30cc7e70fca4eca1b5c417286a09bc1b584728a271f9c9a5423f89ba14a207dc0ad06da1f9c3f2812507763c348e481cf1dfd038e09280e2815b049405680e381ae17f457e8573285d02b61b687e70fca04941dd8049015a47a40e781210c3102b61b687e701621f9496e812507760124044808701f606bc0e181b11e1a034c056851309ee1244902925b01c608fc69e86dc81c7038c47d86dca40b06bc0d887371dfe23ee20b8476815b06bc9bc87e70fca23ec05684ab0a5216d42b785711dfe2c0620b88d291f706bc9bc81b10fce1f7c3f280170f2a23ec77f4a718b8a170c60348fb8b6a14a46dd87368f2b081420b88fa86db4b7409283bb00920db404481030202070c0d48b010f2a005c9024795824a0eec1b681c31e1a4b740808049035e06fc19f847686db0db496e81250776012406b80c901a604843ca80ad25e614b426e84df1f02044417f95228f2b005c10291d314e2003c3ca84e324054bce05684ab25be) (ReplayFast.packedGroup 6 0x2814642806d223202bc9514a0580ce28d249fc40d119e23442bb851d140a0adc73b806d1e6606340f4893e8f7b10341dc914106820d0c27980d301921ef4159806d119e15dc46847bd881a4b0c8ee451d881a233c4688cdd1a4e20d40c19427041a147228fc3b317962d1c5e6863d076e2d9402083a117360dc40e08bcf13da27c4077897512b6046c05a8a2b081a37ac0f787bd17b635dc28f47bd97961ef412e822b112a2f5a515c1c113e2268c5a38b9b179e03bc7c68bb2944f2ed45f18b4917c247a45ce42db866e0ccc0bb82af05b5280602089fe93bb205c3ff49b7870608ac03d493b911e0c5c18c890f1f5a247c42487808e3b19748954357903e416a166ca3918ee08ac1c18a41194e1eac3c0888f06ba0d640ce87470f0a42046a1897506ae03bc078913912124264166462199ee3fca22dc7411c3100360069034804f35640608026805b16ec3f2852e803338bc955400f8f9a116a006c011001e003401686210031144e0d48ac10a25195e4f7860e8c4323b447788e1247907e63ee881f0352394a01ec315259100de4ee8784805b003c008800d007a00dc016900d14fe3d6c0fc88f11cdd00b60fc88990022003c00680370e3a225c32b8a330cce00b4516808d0782323a016c71d0cae28cc333800d001e004444b9305144e54fc44a8f4509a61f5444c8a5903f239bc217822b005a558c9368a2b143a268c898904318ba12f4a2c402d84561eb41bd84d30c420044007800d140226dc016888d111e1d243a39189279a267c4d0881712ea329c4f7876d0f0a184426781ef1fee48ba32bc8970cae4c1222ec93b111a1172513c897260a289c51986578e3a07e4737889914b21884008800f001a195c5278f1f1642172c37a94e7145647146f94a27801a003c008871d0cce225c982874b03f239bc44c8a59006e22547a2879f09a636ac81b8a6b06f63204821471d801e00440068aaf144e1f2402f8b210b8a1c745178f450e82226452c87e3206e07e473788b7280a293c562869d23824ca45154ac5916e17143108011001e003447895ad1eb60c6c9084a278022003c006871d145e2abc51384f3164222547a287410f3e22643108037158a410c1db8897037e4c140f791f309cd2b162798b21116e0044007800d0e3a28bc55788951e8a226452c83131bda4b62513c011001e003456284f3144d2b160fc8e6f1be6003c008800d206e2b1452791c514562cc468490429663226452c831b03f239bc1bd8011001e003438e8a2f155e0fa480a8f80958b003c008800d155e171438e8a2f206e1ee40fc8e6f113229641bd84a30c421a942f489e113ca327c4cb8ac5208607ec1fc9182958b27844e389db19920044007800d0e3a28bc81b87b9155e128c0fc889914b2188444a94df1e8a28cc1158e411f9e210c2d2930a8e3b13e438e4a3f8aea01aca2a471d801e00440068657149e20a446693cd1b8652e232bd40503f32cc4008800f001a00dc38a90371132296432b9043112a07e43f087d5201a28bc96c8f450e821e6411586210022003c00684d31ace286c4f784e7144e017cadd8a330e4a224474741f996620044007800d006e1c5432b9043076622547a29037115e225c98281f9201a1c741848ac500be4ab432f8f550e2e01b43488541147d2b1680684d30f5a226452c822b0c422c8427389ed194e359c3c2953f279a210c40b94b90ffa2b14a0041f996620044007800d006e1c5432b904303f2481c01e8a7f19051c765988011001e003401b87150cae410c44b9305076622bc44a8f45206e226452c86210f5a134c38e8a1b13de139c513805f0cce197c51995b31eb51c761158d670f0a54fc9e68843102e21f238ac7e31a1d195e192800f00224bc42798b210cae1c7498286f519461c54a9f4ca3a60a40340078011001a2abc44c8325006e1d2c65188f91eb61a7c55a8f81912a3d1238ec657201a003c008800d25e22abc2798b210b8a40dc19280371f021c74517913714660efc32d93968e3b003c00887158faa1c7232bd2f109e62c840078011001a2abc44c8a59007a00dc53f95cb1eb61c54519869f153e4c1432b94faa5e3226452c903706ea003c008800d007a00dc44a88971e8a4c1411592f1201a1f84ae586630a5a49945198495145e07ec3d0811520754bc644c8a5906ea1eb4269872914660efc33388af19021f54a9f472984560dd418980ef0e524b9671e89989907238c7ad4a7f8cd24bc2310d035113218849728a3314fe320c006800f002240d444b9305006e572c47c900d0c523d6a310ce6f1be639bc006800f0022188453f8c832636239452792e78da22c62972ca7f1906003400780110c3e40d444b9305007a00dc318862d201a4bc47ad4a7f90c618844778e6f25ce3d5c9e64621a06a187c0078011001a00f401b8f81155e4b9498286210c46189c7ad900d14664bc400c8a7f0276073c4778e6ea5e7179419b4a7fa06a003c008800d155e4b94982862714660efc7378037007a187c3108f5b0c46403453f92f18fc244aa972c89720694b761f49014a4a303540e581349e6316d479845298b7614a281ad25120694b6644b9304a57f370482892a7876622ba928c00d0022003c47588e911be48f67378f5b149e1c4c9e65211a38a28aa879d0f304fd48260c786e4a40b15b42b9873aa40722441c88334a22f)) (q (ReplayFast.packedGroup 6 0x37442e28bc70d430c6c89a8f5c88bf06940d9886b1862557c221847d1782117c35083b311be30fa350c8b1100e342c46488e30d3a46a4613445f86e229444c888df187e0ecc1de8b8f15d22dca205c44727e50c460d281b310ce210c4038a67062246a420584472851102e945818b07ce10a49c1840b2852117c4578dbd112e198c7af90390bfe4b6424a8d7111921a847948c2524462f9a6b8cd71149536f630f928b072a232475c8a511496277c67992d90b8a17a446e88e30dea36f463752d991c6305a205d28b184630bc61c8c4117621bb446e874114b64b644fa831b06262f242058b96a5b3172cade529b8ffe166c401522783660032852c89726cd40a606a818f0bf53fc695e86d923813f6e33383b901ae04e276ed1a7244e2cc2555cbef11c22fca549cbef1c4a30d2482c3e307ba06ac22945878b0e479236ec4f30dba103434e8ff1120a22643f1889714e22a4c5558ba518123244774889517ce309c55a902918492aae5498edd1fe2225c44c8aab0d3a13cc36e840d11e22f3c5c08b9b22a22d1a555ca9309e61a7436e8edd1fe2241444b87e31dd222544788bcf17962f5c55a8aab17a92a4e76e8de6920b2a4c4828e8d91322e92482ca931dba22645d6890517352aae6518bd8952742947f88edd09e61b7434e889515563ba444b93e314e23ba444b8fdb15262fbc4828bca93d733dc74689eb1c392a4e96c929b09464ccc4ed8d4329fa37745498c3ca5374a6c5ea52d98fba328c96c4fdb984e30245f38ab5184a3f6c6144aab912e2aaa814cca318513f6e3ee8f9a955742947f88edd09e61b74206869d14e232445558b59120a2d1a4f5c80713d6029a746ca0919ee3a32555d4fd155640a2648cb8b18122d448908c911fb5429676e90a4a5b3522c5ec4ff189e63fc2964cbd1232b23c460b500f9032307276ec4f30dba0ef42038eeb0aee1b7c0c4847d06163b7460b88ed183d3b7627986dd081a256444a8eeb0aee101c8ca8429087e0ef436f818908fa0c2c96485c51dba30ac45b8b8b174a21141898ff111ba29744a08741185233746124edd89e63b747f8c8971ebd3b764ac8edd09e61a7436e840d112a3bac2bb8407232a10a421f83bd0dbe062423e830b25923fc452e85c5116e4bfc46e88ed0e82403c5d6831304913fc64ef912f297d3b7627986dd1dd615dc20383bd0dbe062423e830b1dba23b45ac4edd92b213cc34e86dd112a3bac2bb8407232a10a421f83bd0dbe062423e830b25923ba444b93e31ebe3fc452e8edd25b22ad497fc8b711ba043c66e9412a5b323b45f74ff18b8a103469d829d1fe24b64978cb830f162e1a96cc5c5062622dc4a04ff18e82547c66e8ff124d62fb2964cc2711da30f2961c65f240e17ec80e80cf819e0202951c5f90bf612dc8289281a5820f7a93fc3132ae548f631390cd1fc129ee5b48bfb17fa1d043d0875a817f171431e8e270bd2023c05f80b914f548be14b83e29f5f1d1c7d75211a66a31327d0c70b1f4131862608c61010145de8bb8c1316b618c45f851f3a3e62d6c8bd861f26462fc444d90eaa40f4a4497f51f3a2f6187c991889b22ed47a63b6876b042a12f403651dd81b2460e36985faa2f7226ca0d51319b761cd231bc63728dd44ae1608218a2334c645ad8c030c7a2fc2879cc250dda30626b6ce270d4a35b2859c44307b9216642b8859001941be94082e71c43110c006478d80da1b7c182954a8b174f74a214083810a15dc4bc808289db239c60f4083810a15d42bb906f075e020c11b820509d622549d944eb8f9a0c2c13b4083810602142ba856b075e020471090b301ae0cfc026889527661f348bd4083810a15d42b583af06860d0406882050102124c3c684ea8103020404144eb912a02142ba83af228215ac71085770bf20d0c0688341040a124c276804d26ba13ac006858b276543064b181bc8b172254aa28676810b0ebc7aa92df0b15020e0428083001942ce1d78343285e299c2ba85fea1334a4439f5089903616e443d505ba582110c23c5043839e19ac7495037882e2cc281ac0c10c7a07ec1ba83131c9633d485950158fc6199c44c804d21e609f2806cc030d4a308242ac85510a600327f9c73b0e7216ec33a4e758dea308a49eccbf08ed122e45989ad13ee29441e783cd0cfe23240f2848b0aae0a947c2434f9ec229c47658e7511464d9c7af8a352bb2379c44a8619296e0d3c7f98acb161e2f5c5e9874112793fce8b294c89f032d345b58be317ea44dc6054f5b8c1a56e4a508be09e9f0ac41874e618c6639821d0c3a1076628d27a2cbb906362e82799c65d204900b6335804900593b7e0778c9d1c7a4582737c1e70489394e9568afc9c3300c401989991585346e1dd8d1a92fb25f4485814905a537ce2e581a09bd7171437a8f4e9aef1c4c5d544118352349c36b841111a1343e2ea805f17462ea43a085c51742188c26991c5173222ec684921d0dea335a404d4df298e035c40492909947207c647c8cd0ed615cc3bc4c8397de2d647748b769663234436b8c8496432f448448b6c958b233406a90c0955f49fc5c04a59912e29c2527c99d12821d0476f4a3598162f54a748bbe946715d42fc416581120594ad84a2f8116114a515c4a3169124fe2fc85fb0aea216a206c40d11a228ac49f8a2d8d8e13ca515c40d119e23442bb851d0026) (ReplayFast.packedGroup 6 0x268c0d395cb2996450a0d3d367034d075634e86dd1dd24f249b38165243a274c68289ef034f528cac24165876e0d0a053c89714e236bc44a8e5b113206340c4818314ce1a7424a8dcd1b76145c2d8851b002a005c4578a0502ca029c36e8dab26ce0d3c9a9416588f2572c837936707c648749e4920f17fd029e72d83c3026a039408881af239e48749e489d313de2bb2003cc8f119a233c1f3818f112a226444b80a7000e15cc0368cbf257a0ad415f82bb243a3b2c442887d1d3e210c0b28f1f0be61b442fb8f5f152e0b7c457958910060dc428d93c910c2237413c808714ba0f0c0ea8991133a2a6c56a80e51e8d05962b984c7005616ec36f40a7912a2334467818f034e01ac2a98cb32ade1b5436586d90ade21ec17180a7199e1034a2a83b7115e187c0b285c103b20224095886104db0f6c1a241659132333c46688970daa2254a11840d119a1b2c7b086d51ebe333c765884311ba297436c8a71191e05947a290631815059669d89df076e103466788cd0db21b2c53886d51ebe32cc467818f0d3a183c30680e5099227040b280b51c3a379a0b2c2e3068a0f6c102826d10c202040998164814f21ec421889714e23d7c1f3869d191e1084775846b061611bc4578f610c3e226490e8897112a1f445c78bfd181a41a46188b2b15ce2dcc5e083751ffe10d405392368fa322643e88b8d16e22efc5d38375045610d49fe8f5c8fa3187c44c921d112e1d044e9893713ea34144f7898d14b62374a3b920f0bd642a4011849d016a1f445c38b6b16362ee45d083751fba406481147d18c3e225c833860f0992039433995cb1c2519ce6b186728843063ca2a86dd0841069e44b8899112a2334467818f07ce323c036841d197e4af415a82bf05763b2c90e888510fa3a7c42181a70da21b0439685bb14e222bc1b88f6105be1f445278a5d11ba366c6dc8741112627d44d18a1528764cf4a584db9981a1bd460d4d9ba1ca3062527d21d1322293c3f947d1811a366a16fc2df049a218400b8db8834f21f44218899243a3b2c44b8895191e56240d386df1ebe198c45785fd06e202d47b088dd14ba26444ce8f351dd2186419a8b4117021f445c34f35a43a1fcc56a8c991e692b565be8ba715aa2d820d3c8951e3e069a647c8290faa323a9a9cb4117022e245bf8b8716fa1bd4a7342df85da0b7c43e53438fae55b241fc5770582372441c883ea66b4cd449e88df11ce2dec6848b76a5ef0af4704493d927a4cd2971c57714ce4b8a92bd2571c1139f60e7912725ed24f65af8391167e3d940e78f6306e2237c4738b7b16ee4d049a1800d0b6624f492b8e091cfa1cea92bc41924ad39f62d985a126fa382473e934f91aa11846c6493d86e23d8c7b28b5f07222cfc4738b77039e4d0446f8b7b268600342d9893d0daa20bc39d85990b421ff45ba5343839e111c49e86d5105e23329a0c30326854cee49b8a0713b6330c19885eca66b23a45b75331839e0ec420b847d252e0c246b98e0916014ca60e7866b0e7d078e3a489f503c61e0a515ca2b169536d60648db482c723440b188ce9b7b105c78b8dbd19094c9e3898c329ae303bc1c08e291c7a3e32412c8251ae141060699040a6471f6c90d849b083e40e298dc1b30e2d32f600b8cbca63348d4957841f1a4d1fe620b8d7310ea1fe41a153059032333a7ccc8cd1f32233a97fce091199483628e881f234e3374003818f24194abe46788d1106a3822066c0cd0101486e41a91aca0eb57441a1503987724b82800c8171f253ca623b847d05c20c3a6dec3b324f935c640f8cdd119a063c03682bf0b0641d2412c825119a342e659857306ad32a69358bf8992b1674517c1b10019191632289d290cf1dac3b683db15921fde54b859b0ffd1fd642788510019192e3d089312002454a24dc7db0209117e0448a2e889b0dd464a440b9216126c4864311902e372440c8807108621443fb884f109a219c43588690fea00340d581a50622102c22f8c39188211346858b971762310461c81a5036610a423e8371192a2dec32583bd1899192e2148c3918822ec45cb8371192a2dec1dd8b5d06261e7465492b728b60d6407382210c96327c52088a52702187c233464b8f3a2bdc59d8167255e33044de849503de301413c804d0c963c9a654cc4118721e744cd899f134628246538a45255e31546ac88a5092a13245f9861f0a4d32561898d45192a3262226c74117620f8c2268bc91b2e2dec3d08e47194e11f41d9899f136e313233ecca91c8d117e42688191b92207440b87f510a2213c0068311081606ac3fb845f0cfa342e1f1844c8cfb22c40d281b3035621ac42188070852110c23e83711a1648746b88dbd14a2292c4c8899d19e626a446e88df1e521d044a0869b20720ef45ca867d184140e67958c9916be2db433ec67d26c13ca61b88ba7186e32641de8b709b7b22c44038dbd171a0fc446488e30d3a46a46124dbd86e222c4434880711be36f41de8b9507e223249c1869d29d936f642188071e521e846de4f299162201c5af83f11192238c34e91a916dd36f63a08dbd29b60fc455e4dbd942a28746ae89a319323caa6b8c371177e2e645bf88df178e0ef41df921b16c62d143d08d4504560452685c86b034a11f41b88443116206cc43484291b2e0ecc46f938316f22ebca76822b2522485c6018c21186e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d8c5b28b5f0b9622ec215837307d2049c49b88930c5226344d18b6f1e6a1b4405a85fa854f28546ae82a70b962e245908bba854f329c50e89a3143627bc3a0921d251a450c3688b1903aa24ca14ec0070f920d3c3f087e30f32323c538851b238a0a745fa8bfb17c22da45fe8b9f295a08ac269907b13d90a7628d91c10d3a001c3f091c527c60f2c1a78a7103a6044c3e487e30f32323c43188bd053a2b3c5428be917062f8c5b38b1317962e745f58be706260dd411582a7094a0fd44c98995193e25d46828d4505ee50447da43f5894a07ec1fa83f7066e27ac05d89730c950a7628d91c10d3a001c3f091c527c61f243f18799191e0a7454c8ae3164e2e340ef8b7118162e9c5ea8c312a3e0dd426989e913da27c46a38cf71aba271c65389a30186428c1fa8a37228a24c214ec51b23821a7400387e1238a4f8c1e5834f14e21f243f18799117a128c99989db13c227946a18c9f138e265c854829d2a8218e46ee92f1054e2daa31cc00719ca128c1a787c90fc61e645c78bd716e60c4c7e583f506e6201c50985531f31186645d85bc8a37323c00387e30f920d3c5388ecb1ec2293c52e88dd108626b42f987e10b7a146c3cc88bd0ce63e548fa86390c3119ce1a78a71000e1f243f087e3191e3d8428d85bd0be6188c3398b71177e2e9c5ea951f186238f473f4673991e001c3f187c9069e29c47b085f30fc216f428d8a4f14ba237442189ad0f3222f4687863916be2dfc5c09583171e0dec54746398946188c90e940d024e2f5c5b9837307d2415c251874d1672361c72d45f398162ee45c38bcf16d600f460645bd97d22e0c5da8b67179600f45f5451b97f62edc5b48bfd170a00f45e6434f800e1f2478f805e83a7001c3f187c90fc2323c2de81d30b463b2c2a895d9069e146c52e899d1b4618a4a1d451b8b463d846d888dd299a210c84e8b18869f146c1a745519b621b44696909e869f1544aec918b0c322d3ca738bd083a729c424885f3238a47041a7869d0b82074c5f08b4b16d22ff43948b8483a7074c4788c908be712442f994a1296917ce2f98a27179517ce51a85c1243a12442f98b4116962d1459f8b4716aa52dc96e45f3a43a28d471489e91aba1fcc3a0872512363f945b145c196fa2d845cf8b43226e2e7228bc517174516f645380068b473fc46d84551a31618642d18b650aa22f3a2d1c619243a57642e58b0d299115462e58d711e35147e2e58c1c8a3757642e592c88a2f30645f28b6d17122d3c81a8bf6898f327c66144919f022e1a210c43519390d3e6128b8d17f6302c5d38b53092245420dccbab17862dd46b88b56814f02240438860800f06e40038d73014e23440c38e3b08364b348e08819100e323c1a785fb0cbe53321a7c899243a225472d93c9112e00ac6078a71112627d449989971346285464f87f3299a2b641e4943b146e1d6c6f691fc8373001c40c80a711a235cc20d81b91b2253320dcc0071032029c8e093c9259a226490e8c8f1062234471d834f112a396c44b802b14e2224c4cb8d7308360f9c0dc434f912a17ec33185ff1156199c0268aa3002e18e2059c0b3010106e690e8b9117b22d5c6ec8bfe834f2dfc5dc8bbf17822ef45dd8bb50dd6049a053c0a7000e20c464788191b5e069c18594cc834f323c0038819106236bc64588971ebe39dc53880a710ee21ac6b9818d0312060c533869d105e201c44a8899034e0d0c8e683b311560c3404591e5069d069e72d8f5f14e21a740dc84c7115e10841b881d5034e27d449989d327c6514c1e4941912e6266c4f48c9f1a0a3864856875b1de25654a5644c7981e3d7c72d8a710c2e2e444fa89e90c3e131c6128bfb2a3e0924a8144c79266327c26391fd14f5131e4e98d051266327c30f9121241e128c2638d452871131e59f866f16cd108672d87111ebe29c48e7924504ce0f8c2328443053622bc00680170c3e15442d184c90c2e335c60741b9a43a077c1e5924504ce0f7c1f1846508860a6c4578013022219cc3378aa1165e2eac5c88c29181e2d5c0dc8bfe878713248fc43a1970a51dc5fe8bfb089a2da21b6cba90f9e2e92171ce5b283239e490742df8c2e0f2472d89d31a0a0db46198933193e1d6c16f91fc820f2f045da8dd7176d00e6083803885bf2e445ba81fb19fa2d5a0eacbc311763072053c0071ae606344188e771916323c40c8daf14ce1a744178807112a226444b8f5f14e2029c0ea8a0520720d0c0b2834f002e012c45584c52275075605388831086001c4188e771916225c5388c8f103236bc7af8899112a35cc0c681890306299c34e882f03aa0e8416f81a70116167c1ef83e308be0a6c23e80171156131429341d594e23d7c6478e5b0dba07549e4921d27c625044e98a5d13de237414e843529fd029e00388311cee322c44b8a71191e20646d78f5f112a22646b9818d0312299c34e882f100e029c17185bd069e0e8436e941708f253321d0c3a108fa53321d0c3a1077e53321d0c371112e404a1a7d3e3081a40e41a18165296a0e8428f92311bae289a171c007106239dc645889714e2323c40c8daf1ebe225472d88991ae606340c18a670d3a16c40ea82df140a40e41a18017009622ac27b852c85bf225c5388f5f113222540d383df04ce003422194cc83b322545c7831320d1069e72d93c9243a274c4498d0513de) (ReplayFast.packedGroup 6 0x89c1a780070fc21f243f18c8f112e348c5fd8be117ee2da45cf8bf50e82134c9368a15143627bc9358bf9238a1c4c684921d07e9041e0dc80070f922ff469188970372001c3e48bfd01360d3c3f087e3009e323c5358db903a5026e08380070f92026c0dc92cb17f9041e04d92cb013610340dc80070fc21f8c6478bfb17c22da45cf8b4b176e1d0418d87251d75026e0dc80070fc21f243f18799054e041c2d18be116d22ff45cf8b4b170a47f4a80838d00820c4c04d88971db1041e113834f000e1f2417b8b8f1752225c6dc810685ef487415381b9044e0d3c00387e10fc61e643a082f717c22fdc5b48b4b170a2edc8fe9501071a010445d8cb485ef0a9c3a0921d044e0d3c00387e10f921f8c44b82f716c22e8c5cc836d16f90bde00387e1112e0a9c3a0921d044e0d3c3f182f716da2d9c5b58b3f16c6134c31880ef1176191217bc0070fc2225c1538741243a089c1a7822b05ee2f945f18bb517062d2407788bb06ea44d41ae42f7912e0a9c3a0921d05ee2d043928b8685ef001c3e487e1112e0a9c3a0921d044e0d3c3f1879903f60dd417b8b4f168a0db645d803d1a46246a17bc22b00821c9412e8bb91172248444942a7800e1f843e487e3191e2e345b88be918622e9c5a988970e52302a0dcc227069e001c3f087e3191e17541b9889905ee0a9c8e2871306da145c44b85d50922528437a81b886db0a9c44c8373000e1f843f1804f112e073c1df88f90cda520c92b81b11cf90a9e17b80070f9222641b985d5044e0d3c3f08c8f054e0e8444b83bf1ebe4f8c2de8eeb119a487434e836d1ec2041c5c795ad17050e8615382f711320dcc2ea8227000e1f843e487e3191e42941d085c10c1248741898d891dd62e0c34e92408c13323c00387e30f921f8411382f707420a9c3a085d511320d3c28b83730c121a7434f8f1718510a9e17b8899069e323c87982a68c13323c00387e1044e0bdc3f185d511320d3c28b88b7214a274c9078d0518de182437682a685ef001c17b8372874330c41d08bea8c731b5465f46098baa128c5158be5225e2e0a2dec82f10ea32fc215cd4108f90fde21586a086e7001c3f083731796439c00387e30fc20dcc1a78be5116e1f246478227238a34242de4373869e0dcc1fb8bd11a1246521fbc37307ee10341a780070f92225c44c86391a123d7c47886088c732e6c5eb8bcf17660c6c3a08f610dea188c9ea4609984e302455a869d234e30a21fbcc8f17aa23c46848c2487432e3c5b9913716a90dce44c8227069e001c3e487e30f32323c0e9829d112e3d7c8e28f610dea17ca14ecc1916da2e8c60d8bd117120c4c115837b053a462217bc3b3082e1fe44674227869e089c52c42e3983617145fe42df96da17145b442279132168c1a780070fc21f8c02787c90f32323c69182270cce225c1118a6b0b96074c60c8be516da2e245d18c1b0c120dd464042279a46168c1a780070fc21f243f18799191e075444b8223979e302c5f18ba116d630345dc8e7f053a4b2c5c341d5912222342e58be516da2d3c5d187251835069e5d085cb1745041e0e98d23000e1f2418981d3069e1f843f18c8f05be041c38982f6820f074c18980070f920b7c1fb834f0fc21f8c3cc8c8f034e041c34e8f1707ea27a411194ac820f323c00387c90fc20d3c153831303a60b7c0d393e307ee1f8c3cc8227020e075445c8f1705c5069e9f18f61086a069a113c313044e2da47c78bfc844f4f8c18982231ec21d3a111d3e3062627144f495411fa20dcc85483751932402c1ac835b153a2fac37884cf0c1a089c11180f12141075664780070fc61f243f0834f054e0c4c0e982df27c61a740ea83f7020e22e41718f990ade0e8421a863906ea2d9c5b5922116e518e678783e70626001c3f087e3009e1f24805835b13c63ffc07280b521060efc099851b88de070c243c7f511010756403881903aa0b8e17183a085bf0d3c00387e10f921f8c64791c51b123bac34e8807103221d47428371077e0b7a1fbc2a703a6001c3f087c90fc6266c4d08a0919ee27bc1fb91c51b123bac9f194ad0d3a201c1b985e91a8a128c5f543f7854e001c4cd8a0919ca26844f7899f138e357467b87c90626074c1a787e10fc61e6464783f50e263c5c78793e3295a3f4434e83e72a8253fc1b99019215250447b985e91ef20dd4243902287eb396c0ea89f486e72d9c5b58ddd16e50bde72d81d513ea285469942a783a6323c5c681df174e323c00387c918621f8c5b8837504560a9c1ac8429086a232c5df42a7991e001c3e48c31264e30941a78c190fc22fa44d089ef24d63f9a0e9c89703a50a764cf8ca712ea266c5048741045649b40fd90b909fa40ea0e9c34f000e1f843e487e3191e0a742d1921d03a62fa45f18bb517ca2faca1d85cb11761d0489a41d3853a168c1a780070f921f8c64781d316e22efc6058ba717aa30646188fa309a62684ab189ef1cb649ac58c86d11849074e14e85a3000e1f243f181d317722e1c5e78ba116d653e460641d3853a168c90e80070f920d3c3f18c8f03a62e3c5e08c1b17ae1fcca6885cb11760fa44c689a9137224dc1e68e5b05022c6440c88030d3a4c3a0e9c29d0b46001c1a787e303a62e6c5be8b6117322e8c2e588bb0079074e64780070fc61f241a781d3053a199c2d182a709a61d0490e926d16da)) (q (ReplayFast.packedGroup 6 0x2e842178bce8ff3205c9d547cfa69a2ff238fcf751042207c40b871f23a2471ca7b93ab25be038a3decbc9176230545bd8d7116b9038e23e80e308ed1c7e40f88170cb70ecc9d54635903e205c9474517903e205c28b928e82ab055404045a7a3a603341a14517903e205c9d980df9046485c06f8013258613ca06fcf7501be225402f80d91e71037e7ba889500be4fe479c8f75030a208c90b94bd1042205c06f905f0cbe4c5a28ac265261a32ea137c65104dd0d5e20b8979119e06344898d27058231cc2bb8daf25421b7a1aac57708ee11d40c482bd00d906ee257808081c70b8497e406182262254071806106aa187c32d866d182214545f7805f183e30ac3758c01187a1a7c55a8c3503761f749478f9b188506ee5f7805f183e1bac6008c3d0d3e2ad461a81bb07824a1a0ddcc3d0dce115c6008bef00be307c34f84d3231e27a467b8e87093e125c69d8a0313da329c4f986eb1a8e17145778aa521ba078c0b580a51212258c1ab80770b4e06ec38f451586aa19b4a268c2a8783168c942882486af27cc2e290dd0cfe078c0528f6e86ab41c41aa80611802225402f8c1f0b8a30f41ab88af06e20f041dc83bf16ee1ef45ed4357912a018402f8c1f116e0d5460085c501c62fbc61e88971822134c31184e70dea310c4f489f119ee27cc4d185150e263c5c615869d1d0e2a4c33f84950fba483429983568a2b0d2c61e944f0a262f1483b8fd70fba1d0461a43558a2a22bc1df93aa81eb223c31184d30b8a27a450a878b0de6184465087830dee02a41aa82d901e914569d583bf112a018402f8c1f1802312c35280e317de30f494788971822134c37a86232456351c61a80b50fba013c8dc40618a2a018428b87cf1856199c9d586d10c6a17ec56292da8f9f512c030c3bf0cce018445745bd81aa1b242fd4061912e30442de8517092a038c5f78895187a1f3c60f8123298a201c61a883700c2210c91147cf912e304428a8b930b7a145c44c8bad0626225461e866701c6172c3fc8741186a1f7402787ce8f23225c1df87908ff31e645f78c3d112e30442699287034227d44219413142a04a493687dd16ed145e3fc8c4b0a2e16f67ab8c428a2f16f428a8b93113222544e0899b1aba145a4e0cbdb175a2ddc1ba8c3d04560c4c8c445178ff2312c28a8b9311322eb42de8b7706ea0c4c33385fd016a0cd419b958103f62f1428b8c348ff322f407185bd009e226433388e517b61f3e1df8897251e1e460e788f921e22a2a2dec899175a14545c983130cce038c5f78895187a17e479385bd186a1e7c3a0889718221e44625928726be4a3caac9291183e0c146f9954b10862864a0947919822134c36891e318561e4460f86290b9622dc89945bd8fba5734981876a8a2b199c06b85fd01c62264357851501ae0ee43338e0b228216f41078081096240a403645158cce004c00a85151b6a479c109857318c11abe06b83b9009e494c3e7889714d612f48a086af06891f3e7ed83b90cce399c0d18515264a0442094d07f0251018609180611545049e2e581268253018455187fc81c741c409480e3183e225402f9265186a1fe45c98c3d0cde13e408987cf1906246e189874106ea1e847d847cf8252038c60f889500be1fe45c9831324ca30d427c8c3d0226266c50a8c8304560dd43d087ce8ff30efc72980d708260d0a3e8c22b06ea1e8485540e3912a30f409483bf1dce30d43a080e30cde22bc3cc8899175a044c27c8c8306ea08ac1898897182222dc2e589f5133628543e7c35911b23902071c129077e2e4c77380e30c0f36f496940e3912a30f409483bf1dce30d43a0866f115e1e6444b8c110dea172c44c8bad1726038c5bb822b116e2ccc5528c4b251e073c4048c010d4a1f245e2831b086a55d491c899b142a212492586071acd1f262008d1928e64bf423e460781ca03cc07886070e4244e405a831d218a38723a9c6810cfe05ac2418c7a82534d7c0948897182104a66258bdb09f2225461e81130c0604a45c9875326de017c60f8ee91906226490c8bad0f7b08ac5c98313116e46244cd89f50e82310c4128c348253180c44a8c3d264630d43a087bd178a0ee43378ee9113241dc4cd8129117255d23a9c89924ca0c9444a8ee91e96310c207c753081e2b0473b88cc8ea7234436d8c848e9f03948b0471199fe3f2a378c31303f63ff2376ccfb224119ce06b91628c971f8c1de8a6f0616198c80a808b1d0118665a883771749182642a87968447088c5a18b7d07122e6a2e0c47d08ea069453245238a4613ca2dec3b718bd148e2918e588b47185c9c593c90a4728b4279878f11a2199c95e85230ea5145e95d8e77106a470a248cb7b08db23945b243f58fba4c4a1d0c8e316dd0dce4708c1f17de2d645c98bc50c7a440a1b6d34908da482498b434fa9122f7a17bcb4f1692442c5a942a799aa326214ecdc7044f48344124223a37a52dc5c041d3835e1872003c899000d041e18a89d28137134c67c8ddc800f089c1a780070fc21f8c02787c9191e026c15381070b46225c53581d317ca18645da41d3854e041c00387e3191e1f84027809b112e29ac0e987c90b460d3c3cc82230dea0a720dcc6f516d9041e153810703720d3c00387e10fc6323c5fd8be117ee2da45cf8bcd0e823aec269926d2ac6286c5db89ef238a32a2153c1070372) (ReplayFast.packedGroup 6 0x1dc1398e8305e109ce5de88ed024301dc5e281212b96289a090cb4502422a4c5de41218242017c5dd8bb7000e2f24352851100ee1f6c3348897115e2ee444c8b99153e2dfc1db91c880ef01dc1398bc5000e3c12139c07711de2eca03bcbb502422edc02f8bbb0b8a14445e087a7178a001c3ea889917922e643528aa5112e37045dc93c70c46134c30889e919ee09cc24a80768f4f2a9428888990f4e370433687dd15a91e9e5cc8bc1176a225c5dc84d302422edc02f8bbb0b8a14445a2804d1d1e1e9c4f487dd07ea0ef45858d5d037e2dfc0f7927e8f4f2ed45a28b631772134c3d2822b1d1e27b44229048824322640908b630f4e2ecc5cc8ac5178214449328bb50d5e2d1422e8a648f4f2b145e0812116c62a6c5e287a7173208ac2888a9924ca2d145da8a8f0cbe4a9c44b90f7177221145dd81d509a618c437a8036951f2ef454d8a8e958b2f040908b6317322a6c5e28b7f11de2ecc54c8b450a2249945da872914c92a6609085110cce2a649328ad517792a6e54d8b7f0a221f545e0812116c62e64115889724ca2ee45da86af0f5a134c5a293c707020104318929f12e2270c12e8f9d0a112a6e0038bc90a221f545e0812116c62e646868897177223c45a2872924ca2ed2478c6671f21048609083bd144d04862889265176a22643ee8bc1115e225ca7b861f0cbe199c5dc8bbd009a134c47881211766088447687151789280e31884d30b9627144f486110de603b44ff451194062efc5e08a9b000e2f2444b8bb911322e644718f05177a197c5378b6315da2d145628b7f254e1f845da86310a212bb632f8a6f2b962b560278790958b0dd4115865f278e2b064cc8aa79236266a288cbc1177e280c32f88991732225c5dc8741176a134c9368a1b13de139c5dd90bd2ab21af42884a9ba37e2f245018a8f177a289c509c6d10cbe17e4468916d1199280e9e08a9b00be3d845e08bbb154a2d145db8a131766280c8df8bc90e262f0a501c34b0b8a2efc3a0800717921a945018b7f243a2a9c49b861f131a29bc9f5927e9407225c1d98bb9236e280c5da4aa796fe4874060893713b617aa552ca9917792a6e02f8bb71782289c5dd85c5177e3d8454d8bb51406299254dcbbf0e820efcae58bc5237e1e6c4228bc90c0e22647748b99243a34745b14a038dea1d043cf8ab526ca1a944228a0317912a665478a93800e238c5e44a8f91da2f12545c1f51112441a542c1cf074a11ea53dd3a727921c4c5134a6b831631ca03bd4b9178500062e288b30d0219fc000814b00ee14d2532c8971771296618585bb0fca35544428819105220c46b98daf146f53b40e685a10e5e11e4177800c946b35e44148cbf1f9a23541088e088c37186c2f44a2b863202ec19b4889911222344488fc0944f2ecc509c4571e0a49e44778a03800e2f12205d0070eb61d640fa840a91a719842fd901d019522b63a0809a904f209c2f54753803e1d4a41dc79f1cd9181e0038606822b0e0408a48218c0620ea013c63f004d0fd600b83f488430c6c210481f8e0e49a20afc84d1d150566368917c81a31b44900408181a202020a9c153010104260ac80808197032c04040c981920202070c15f010102be0578080814302840404015802a0382009c0130211042e009810a8223004c08847f996da1a945b447bd91a62f4237bc187103e205c9d9465781aa1b4c25d86008a2f1bdc07990d4830f205c40f8f750a2e1c7c0dd8187112e4a3c3ee8821113236449d583bd039a18d43de86571d8d1ef61b6842901ba2b9232bd5db0d4a23845c98b59153e2eb231acc1f0b7f23846114593984630bc3758c1486e7563c60241878376289c3ee925e82fb061c0be922e854f01845ac41bb9132207c28b871f102e1fe40dd82a70fb64a3c6e0889724ca0db4aed88e117262d645d68c01145a307a1b6ca7118462ec4602945b16ba30544d080ef0c4e1bd432b42a783761fe440f851725161c7c7ba8821102e3c6431a8a130a860a9c5cb8bb116f6056c1898375045632644cf899d194e29743c288dd257256f2153c8e100c22e4c5bb8b59175a300460f8bef0846030431e8313054e389a0ddc81f102e4a3c1b68a35037628ac21487f90e3e145c7ba881f102e07342c994770b7e299c1b983548b7f205c40f85170e3e28ac51a87f906da225c21481bb1eea07342c988231042280c30f88ad0f7a1ba439d85bf0b1e16544028a87197a0a623dec89714e2466447087bc915b022c04385bf1c29164e4118821102e4b0476484791f520c3c8cf82dd280220121b6ca35037628ac21487f90e3e145c4118f751042207c40b836d25824a3c0e68f2908f222b418782dd01162a9c98b436d885251dc1b6928f039a3ca41b9c37106e62b921b6d209030e28dc23d88ad251e0db439f85930e7128de187808b010e16fc947873f0e76194c38c4a35902e06ec02784290ff23dd440f81c9077e11dc0c591b9251d06ee3fc881f102e1f6c0dd8dc1251d06ee3ed8a2b08521fe438f881f102e225c0dd947715ca2384aed88db17262d645d68e3510b928b63528a9e83773dd441092c11d920f7c7d48153037528ae9328a278ff2207c7ba8821102e4a3c509c6d30cbe280e0e690b68ff3207c3fc49eb97a217145e649c1ab862f7a41dc83b295e183c6ee80ef1691258e36992c2922708340f648258dea))) (q (q (ReplayFast.packedGroup 6 0x72e3ff88030b36152a098c12d0cd222bc1b881310b6a072c44a8899112e36f40d4923508961de446688cf00ee3b2c7a58e090dae1b4445c82b1056a29c45278c790be6297442188ef11ba0eb637a8bd083a33d2442f41cb825a074433488af075a537c1b8889508924eac030844b0396144caf2444b8f1e017a0e5c0771172225c03082b1166231cc53381cb20521ce453886e91b8d0ac676588971aae331c53882b0889304b403081bb2bc9074609885b50cd204b40e895eb28424eaa1d5c3dd0896112400641d194ce012c09885af0cd204b444a95eb112e074429684f7075657340dd92af10790eae00b8a67140a44ac1a38cef23b5074644a8a670b6a0eac0e886e10e3e2cc42628a8918b50eae5338017095e12b4502912b23b60d1a0e8c89503a2107498c8dba83a316bc2da81d124ca06ec02f95390dc9074641b8c5b08a2152c56641318cd2074444a812d275619a445781310e6a1cfc261845e826319a445794df112e04b41d683ab06e2299c70486c10da21b5c64292af056e29c46ab8b0505622414045808706021c64098873c8563396c2d180770be60ac45d586a1037208ac6dc43ab8cd222bc0968a3f07561cd439e84c30a6214bc24693ab0da21de46dd43ab947e19a44578cdb00964734098873f0756225409680610dd236f444b81a90d821b447b08a710ef2371e15888ef1fd936f609693aa99b719a422f4a3f8cd222bc0968a3f0a62012c098873f0daa4eaa51fc0690cd222bc2b993470e6a443c098845f9eb20c063348895112e4792096c7e10b7636f451f8dbd025a371c33487e1115e16ec1808ad90e6a04c40e281cb1eb229fc006848d19b620e426243019b7a04b433487e1115e371c1d694df0b76001c44a889700be482437280670396515439e8301102e3764985927b10c10c0603394552516131489f8de7002e3d0c0458eb308be0c026f3c6e914e21c640438d5f2616210c1584dcd80d615dca2a4dbda43e16ec33487e1115e371c89d81310e7a1674374873f025a0eb4a6f8007112a225c02f8f3b251629c438c8017010e06cc0d68fa92616210c43082b11b7a206c8e742b19d96293c8f7412d9b8e19a43f088af0b760ac42fe812d22750ac63f08897112a371c33488af0b7612b425b8dcd14fe04b40988f3925f61cf41588dd98116021c38c42b1a61649ec2a595d310c221ac15888029b9b44a4045859f2615371e2dd87e10cd207460258895112e07426dec5bb19b60c044424db5800e50a2676c4f32515331e3688a1327d2331c676441d8da24fa496d92350aea10726d5c0ed01d231aa6d1c08b27cd361e83394d313d1147e28f8c0e9ac7276c6a191609aaf2254a094d35a19e4582699ce3d1939056e0ad8c409a5f03543004d2d87e2383a687c49d0eb9329665282670d2a1a642cc800c994b057465240e3882e038c1a04d0d8c62139a66fc3970c8e010466f4345868a085469a83429a0f134c3188f5299fb134c5e54cf9896a1dc2677c6d12755339620893aa8adb01b494887350ada17e266ac41925fd19f65ef8bb118822dec3a0867d1cfd32f61779450996b02340304ca9838e0032647c00716b9320e3a084a31a0e041a640cbe5173a22ecaa84c7b88462d041c08b7c817f1a9405f4c6f969e03045fb4c658cbe22ba630c7e10b7619a444288af18bf493c0e84673876a19ca615c59f10c10b663c182d90efd2f6e091955881eb03d49f746af913223c43f186ae9773032c09c4bb5861616ec92c48bfa1b24a4207ac0f527c11c962e5862f18c903d64618bb51cb63cb445e88bf17722d5c9c988990cbe30cc5d58a6f16ea03d461d87a104562f145c883b3112e46dc3928c0e978b1e8418981fb0666264c4c68ca718ee2efe72388d919312ee645f8f2d11322c865769392917f3cb445f93932b9619b4046804f11321e4245fcbff176a017c60e85c51cb63cb45ab88bf0f321f843f18bed16ea18f461988970946303c61d9229138a461a45fd39317fe2ed402f8c1d0b8a22fc72d8aa1186620445758b2f18762ee45c88899254e225c5d58669181e2fb42698b2097732ed46198bff00be30742e288c3117e396c7968325176e2eac1d391b717da08cc89b8b74976f0c4c6978e0e976b237c44a8c449733071c43885b920b52dfe3528d4696c71c245a2c70b00192ce66ab8fe8965721f474f88609643189c35280ef1d1e19144f4831d19ee02fa392c0ef17da1c9431884d3112244f2585c30925212b5642a800d060621f243fc85510fd03d662380f527c10dee335912681eb2c2c623837b15aa044c1b893a90b46572c44a8897009e2fb472d83c911322eac3578bff00be307435280f5088b19b43c840f5912a017c53893e3088a0c6c03b84011b0232345718b27181630c467b80f4888b4f8c538920f13a6128c4f7844496172dd45c8838f188a0dd458544459efe547a1c9c445088e00321bdcb7517b20e4c1bd8c45161722645d54ad595aa2eac5ab8b75072e22646224ad596ea0e045ab4ac5a5be11dc23a81cd154b0c240364a9b8f9616c443d4a99860e4962205c7d300f1016e02d85630ab6102c7e5954e9527211c6774a8f874a5522532c7cd23bd24660e78d1a8f4f204449845118eda47a410a820d12c50bc67328a1084e703a405c85ed1232046a03bc89500ee289a090cc99111e391a03bc1210a22) (ReplayFast.packedGroup 6 0x2aa463543a791ee2b2a16ac7d923bd0b4615693091919047664c822b2af903fe6ae8a4d116a0fc445e831501fe047432f82d111320b54666833503de02d485e83a724ca225c2fd869d1192201c47086352bb61db4153806117de172c37a87dd0c621b821d3c11d01fe197c6ae83f1062a0b5419a80b5217a226416889ab149a22d445e85fb0bfa32dc34e8435119253d440380f505020f0216ac89905a222f465b837711c20a9a168c0ff023a197c4728d5d07e20c5416882d517aa1f544578371199a0cd40f780b50c310b5608e80ff112a23941688bd71aba22d41f883150e8227d416a8b6515d20dd4a3f42d58cbe0c940468899112e088c5e783350b9602d485e8bd085a3047407f88950cbe28844d58d5d116a0fc418a8325113229bc57682e3199a0cd40f780b5217a0e9c574861918320b545718f2b1d2a10d416894f48c33197c3ea9183190d0b567d78c31200230ea168cd5d1132197c5378aed05c60cd4052816b03e202d40f78ce3149a3e0c48786a912fe2324403903305a20b541ac899d14ba23747c9865f217a225c6cd43a79aba0fc418a82e3066a33346718a211356293445a8b61167e2aec5b98b6d1d2a10d405b8faf29ea0a8c0ee8f8512121aa44b488c9101e0802171c32518f62d841bb8b3e823b03fc4728d5d07e24db44718bd3023a30941718a61074e2dbc3f1889911e218621d3c3751d190b8e0f781fb1a7a2dba08ed36d11ca238c5e98a9515be03fc4d58d5d07e21f5444c926511e2225c5d28be716a2302474a843501de0ddc31894f500fe33346f790f903ba26840f78d4b13de34f48b090fb16de243c020895f1d7e047216fd03300ea053207fc4f3112a23946ae82df05c62fdc60c8bd125b203fc5a78d2d11322e8a07fcdc10faa03fa171c2df11ca35741718bcd17f63b1c3ea8899173e238c5fc8dc116960ddc6668bff03de4002171c8e51aba238447182e3054e34b483842e387e21714352831505c630945ea8d5d19ee0c944f58ba7074e46dc5f4823316e2013c8398b530cda225c8708c0b016a188c71349eb9c1e2d4c1df95cb011a013c5b891b906ea3a62171ca4d07e222d446488071aba33dc3ea876b0eda12540f785e914c2187c1b888ae85bf293445a83f1117a0b7c54e8bfd15ce306c3e782e3119217864078811144226ac6ae88b507e20c547bc91070e861d447c282d32036456216fc8e5116a0fc418a88e10e8227d453889eb18022fdc60f85e105be29bc32992d88bc3357450481fb0f42178419c4c0194e235741f88315064a17146008eb90ca629bc8fe8b6914c20ce41ba838d016a2e7c8658b4a944328844728b0e9443288458b88df166e02440498d5d19de33b466681ef1a7a2bfc0fd8b270faa2264932889711e22c1c5898b1b15f603bc21086311bf534f653787e3077a0c2c3338663279533be4708b3299db29b444c8b0715da0ddc57d4cdb92fe0b4a510ca211923237c59b4a21944229b64718b229443324458f85c5149a336c1f888b5119201cc038806f00aa0144029831511ca23845878b33112a3ecc4fa8741164e204c3ea88991442225c6e08b0714da2a7c58d4cdb8d4a2c7c46f8b37192317542794c8d8ea2434a642c4bb0cba17f2242c4851fe915fe2b0855f1191156e0208fcf0afe15742ad88c898e70c0c0e7954908f6299c7024b5980d6019c372419b924a249c4ae890d0aae15840cd85ee959b37ec4cc4a898f8201e251fc7cd00f12816220949d0a82546a38bd0530e2e1a42501c745064224da247c5fb0bfa123c260498b8d7a5722482c17302ee047a41ec0170395203615f818b00d90a2642887ff05124d52303c35727550eb65e783ad038116fe6cd8b53174e0434605441f9fc61bd42df435782620ecc1ab8897112a226402f860714e20aec6768eaf1fc601dc20f86f50c69107e65b831b086a3f8c20f88e1187231040ad923e883f018415386270dc10d5e098928f0766181a098c131083e0d5c1d9880c904b19a4953480d901a4a3a1abc4f306ad14b61538c01183e2eb45168c1086af0d5c09886351132225c62388e12bb60a9c600882517590d5e20f87db0a5a13cc44a81bb06ad20965168b928a5b1f6c1d991d3112a06ec3b6876b042a12e425792df0a5a01b21abc76d06ae1daa3fbc6f5181d1f264128d3c8f1f16d425c85308ef33c2c5fa441f82624eaa1abcac9097212bc0e5413182620d5c26243c18fee200a1abc41f0262148c1ab87db1dd6232c2038d8919460f0444c8897106a349c214869d0312355c5388f5f11ba3ca452e83bf13be34ecac28e4311da1c7e6488bf8883f04c42918077083e226444b8a711ebe4d9c37088ed174a2dbc5a88d7118111b865bb8b59175a35c460841318fb63a0c098441f8fb619bc20f8dc10261107e7c884c486af1f6c90d849b083e0d5c1a083b30e3d0d5e3ed921b0936107c37083b306ae0d0a38fc13109891b8698c84c48be733dc4fa8dbf191a100403b45af816a1254a9743f98596203c4088931126a262c17c83f921f23dec487434581ae0d12296c0cd28bd13166da944e8987134c4c98d5d194e0b64501445f8f5a354c81d4451900e2322224c1c720b50aee33483b31e4251cc20087c9166a517c1f190b3039e57448a6800d0d7a1e52158cdc1077e073c23d847726920aec036818f03161cfc8dc8525009d)) (q (ReplayFast.packedGroup 6 0x8451089ab149a22d45d78e95086a53d40ee82a30592232416889310d6e25ac487867b04021d0c4fa42d1949a0fc445a8315144203fc10e8161047a237c6ae8b5b1de643e419a80c1180626ac5d78e95086a53d40ee82a30592232434e80b50aa61aa4168895f12fe0b7a168caf3004225ac487820108fe1d2c94942c996f20c2c57981ef100e477c5da804d04f23a5c0c982c7101e1db461b42c78042245449882d112c2243c4fa85d1029908f646f879902c2087401080ff144226ac50488b507e20c545798b5b0516308411e8b790fb21f943e68c3717e230fc0fe81f51f5e1d044fa8e011f6e3e1466d423d81fe08741458c210f3228846ae8a4d116a0fc418a81fb071a30dc77990f90fae1f0421c8bf1187e15fc3548041119215742ab823d09a21be4423858d1386141a11ec0ff043a0a2c6ae831507e207ec61b8a4d116a3084510838d1de643e421c86a91192201c0f78c450ee22a5c0fb802115e607c43e08c3f1f5e243c4bf89ab05a6051c48489d512161f5c5f880410afe1e6438d8c6b208e3eb41e094f5058e0b244248281001a097c40081c712e225dc4368cf3139223742ad86e90c3e1cf20b0c21d01fe293445a83f10af608f446f816111921b84610828b951228fc1458c368dc303fc579821d004228844d588b507e20c5435586a90bc20f3c9b582a31f11178635486ab01fe2bcc10e8a21116a0c5433d814908722de43ec87cd186e30fc0fe903088732bcc01081fb1f0630dc3e08faf187d05862d9823d11be03fc5ad8af30f3215ec044821d004228846ae88b507e20c5440388c10bc230840b0814702920514370880f188a30dc3fa87d90fae1f0444090d916f22fc461f82f3071a41cc0208faf066a300c7d680b52522097c8a48971182645dc6a184e682c308740108a2113e626ac45a83f1062a0f3c9b588db087210dc0ee81610d011b8610e82ad100e03fc0108c6b1442311483687f503f622041858b788bc3201c544807918b203d211ec8df0b6608740f780ff1aba293445a83f1117a0c5419283cb16b6178460180c120e634b419a8b79175e0dc4185827f04ee2214026823d100e30044648367201a09bc04f45e181fe2d6c2d9821d03de357445a83150dc22ebc1bb871d110e30dc57485e116f11c765ad86e90e0a16743848eb31842304c18585cb16f2012c6b8871d22ed1b862d981ef12922de40fd8c37110e1c142d08709184221ec60985cb113a1b82443c5b3110e3a7c3b98309097a4a44a76806c929316cc2f0c30b1b79087607f8d5d07e222f418a83250796298419c8371191a4cdc9c188df043a17845ad837701820e345d78c0316f20c2c3ec8d531d3e3acc2d98887905a20e494894ec8bc3087407f8315116a0fc46ae8a61067202d464688df15e622f49c19337003e0dc44f98a4d19ee073c2f08b791bce0dd45d790cb26820404609800d0af6221c60185c313ea114454487d70f8230848068bf1187e1bd433f88c90c461d1c3a485571eda14d2228c8b50b6629344a384511e221a7446488071b6a21ea228c5b30e0a16848068450928f16cca8893290b421a74228c45110f5221e2d9866121c2496c027859d09761f5c29345e1917a03fc9c19337039e087418a88b507e235745308339016a323446f801f06e228844d5830b0fb2346c4d2842929ea4d840b580a503ca003484a8c4483cb0a040e78d1b15e6293467b8193036606bca8892ed17e2187c33086551806304c2e189f5011e07942f0890f0e8e30fc62287a7909a27722f0c95f1262053415286a51191087607f8315116a0fc46ae8a61067202d464688df15e622f49c19337003e0dc451089ab19ee282419283cb186e17845d78e9506ea0ddc0b580a516f22d6c18581cf08f6505c10e8193036606bca8892ed0c3e198432a8c032126304c2e18e2313ea441c35287431eed08765ad81cf061611ecaa48c37016a00346b082ef24c21e9c3a0821d188a30fc976800f0f9a2b54275865509de005c51847a796b649845f88c37016a007c44385d50cc2031c4a489470f321d6c70087a6928f09dc43e8a3114ce005c5518600910f2fc461b8c032126330c3af8799110d087661b8741187e1f3456a84eb11360b0c088821c8bc30c5445a80ff07e235745308339016a323446f8c3715e622f49c19337003e0dc45268cf7128e2de41c68b5b039e432c9a08de7020200342d98dc70d3a232462288070fea436490b92910bc1379e09981370cd6013a2f0cc21180629c42f04dc7839e4ca439f873b0c3e19843828c03212629c480685e8934b073c69e9548928f03fc18a88b507e235745308339016a323446f88bd27064cdc1b8832507960c2c4a38b5b0182300c4d28d530b6636f64418db5909e31126a9c30b072611ec60081c7176a00340269534934b28243cc8a3f0f9a308461f874113ea1d742e58495182619242fe494781fe4cdc646830b049e0d2c18a83f11aba298419c88df15e6115c45e9383003e0dc44d58a090226338c0e79549073210a41c989a5134e4d8469e894702d602943cc87e5018e45d46618bf09a7b16cc74f88831d66299c8d44ced864a0e3c49e8379174a2e6c48c949a99c70c2c5424cb78fea1ffa646c0ff278931ae07f88bd10c64eca1d3c3a715e5300623a9349200927ae3a08c0a8dc330fc62289f5102e1d0461b43c195e6) (ReplayFast.packedGroup 6 0x18c457d44d980de01c4029807300a201540048fb311ca2c3c44c8b070aae2c4c11584d900de01c4029807300a201540048fb30f5a025404888972ad2272c5978921200207bc12d45578fc2209453644d980de01c4029807300a201540048fb32b321d043d08899160e08ac5898897163655a42698d2113850026039807100de01540288053001224ba268c4ad0bf1121ead3821688a3105ca7144398f6e2292004c00916762254648440f912a2cda004c009166622544738b3686cf15a440140098012093c186c84d10321ffc3fe887d10f63b8c16e8565061a0b7e65f8f0e85a72c8c31482c9912e2c6a163c2b51c11025e46f8b3a80130b1c3cc8895113a1e2444d8b37160e2c6c0048b130f96239c59940098706014c02a806f00e201cc0289599049e024404b862f114a29045218975138e352c7788ffb0a1a07bc24a84a3162e00241a385ff14ce509c3fe87ff0ad20ad40364009812602d406b800915f50b1e3cc87c30f821f1459b8b13113a226c5838b1b070618bc59b8091012e22945208975138e3fec28681ef092a412c9d9428b8dfa1be46034269a91e4552121d081044a359c2c484d8847b071c3988486843b0ec4aa441f7851e0f8a0f2c3af1a31077632e8d4882df1dac3b684bd040e08444b1806c82c3081c10892c2829b103c72c4143907220b4a6140ab8cba449a010c0ff266e087401081ef18d603fc51089ab149a33dc45a83f1117a0c5419283cb02c2237c6249383039e07dc5bc830b0776346caa48429269253d49b081dd054607940b78c3704021f644b4896d134a09dc7c58d610366050c49a857f029a02ac0a48c21047a300c35985ee847b1af4861414d839e346c18583bb0fb209dc4d28d61032625745798909059205320a1caf302ce050c0a28839121230843b9847f097e1af49d8416f935603fc6358c49039e2de468d842926c204fc1dd830b2a9208740f78a4d116a0fc445e8315064a0f2c121823d02ce05bc0a28425119230841618c450ea20a2c4fa89a504ee21f416883931ac232f442692ed03661c046888b10848726ac21494f505024d8407f821d03de31ac624830b116a0c54055814913ea30846e8828b188a090c3ff82771ac20b0c40f423d83ca08744d580ff18d631240e78b791a3610a4a7a82a303ba4d845798a21149a33dc45a83f1062a0f2c11e8269032606cc16388c90d3a1ce4861861f05a2489460142c7901e0b1a168c6610caa4dd2134c1cf16f2346c17583bb06162bcc6b08455134a38c41b3828b04d2241c09d8e4d13ea198453841e5843a26ac07f8c6b1892073c5bc8d1b085253d415181dd26c207bc0108a21116a0fc418a83cb016a05ac05281e5186e08f417582d106ce4b1a168cc3715e633dc82192ed0c3e198432a8c032126304c71185c30d6645ac4fa423d81fe2de41dd821d03de31ac624830b15e628845268a09116a0fc418a926104ee13ac5f88799051630fc6108907028e178470082c711910796052816b016a073c68d83bb06161f640f289a51ac209da0fbc8bd01fe4e0c63588df15e6058410e8021144227cc4d58d5d149a33dc45a83f1062a07ec0fb823d06e20e9419a8baf016a3a5421a816b014a53d416f8bf105a6187c33086551806304c2e1808f122a24d47c189611306121481982d100ea1a940a642d3849e0fc452689f3144203fc635821d03de00840b088df117a4e0c0fd81f71aba0c5411e8371066a02d44d583a5175e3a540b5843529ea0b7c0278bf1050202946248c3703e2073c0898cf7116a04d46228817087217541698c21201a2324228906c85a707ec61b8c49102e0a2c3ff82d30fe911462e2808f0c46304c0818cb68873205c57980c729d6251461082c912110b4e127804f026a07ec61b81ef149a06c439c869d05a62322168c1f103ee3124579802119ee0b443118dfc85bf30dc0e78c49116a16eca88866b0fae251c8938c850dd21a744648807110a0c0c184800d242e1c2c6108a710cfe155c836423d81fe08740b08c6b11be312445e9383049e07ec61b81cf144226ac6ae8a4d19ee22d41f88315047a2ebc74a8375066a02d40b580a51bce03947c689a113de0b7c2dd95110cd61f5c4a3912718e628ba16fc24f1bce0394579802117e2013c09e861f0cc219546018c130b8643ec0478f82847b03fc10e816118d6237c62488bd2706093c0fd8c3703e207dc0e78af3004228844f989ab149a22d41f88315064a0f2c9a0823d18260b7c14587d70f8230840278c3f0b961bd421c8faf12fa15ec82386e126c2232433f85571f090b7e1f888b5149a058407f8c6b11be312445e9383049e08740fd8c37039e4d0411e832507960b7c02784390b66269422883090cc2426221cc1cf26820e4c0068a8508ee040418490ef02650b7e0e788bd0cd6251c8938393150a11dc18490ec847b393402795110fae251c5a2416181fe22f49d980ff117a4e0c10e8c6b01fe288445a83f1062a08f446f816116b629340f781fb186e3574839838d21f23bcc16882d311921aa46108c45102e53aa169c8070ed90b460fd8c3703ee2bcc38d802103de29347c182c90d6e41b446442c99f5e30fc7e98c4482c303fc46f8b5b047a058445e832507962de41688baf06ee0b22168c3a31aa50b2646f80ff16b635741f88315066a030487c8ef315e608f40b0871b043a)))) (q (q (q (ReplayFast.packedGroup 6 0x2bca0acc0db0eea0b4c2c28aef02b2112e02f865f0895161602f8f39016a1af40038c6515ee0dc444c8ac30b0a531c6e08abf1596386468f8ab08b0b017c44c8ac318ca0dc479c80b50c0600cc0178031006a2adc28d8acf0c6237e408d889113ce255228dc05f0d7a3ce432f85bb15b21e540c2829f221d0b4e56f88ed15de001c4718af682b3238457b40db8eea00cc01880350f320564579858515c61d046b38a15143628244f785a915de1f84567851b15a60b4c56d80db2ab22b7c31486ef0c250b4e01a80330f3216145718d67143627bc01882d28b5300d401987990b0a2b8c6b38a1b13de0564579803111c22bdc29185a88b0b05645798799006600d43ea87db15de2b3c2f38adf0c5216144e18cc91a861e0c446909a8bcf056457987db159e1f545778799006600c401a88450f0a286c4f7851b15a643dc2d4cadb05a7172c1694585959e18a42d4451b8c06188c85441598f321dd40198031006a228c03c8adb0b9605641d3cae31ace286c4f782d38dea18520acc1590c5e2b3c3eb82a482b3056455f8775114601e456d85cb0f3200cc0178031006a426c89e83cf13da1d041c789c7194e2b8c55d87850fb21f7c5778acf10ca142a0acc51b0eea228c03c8adb0b961e640198031006a187c31786250c5618cc5678ad315be2adc2c28ae31ace286c4f786150dd20b4c3f585bb02b2496c1d38af68b0b18945698633156e18bc567861f0976317228dc775114601e456d85cb0f3200cc0188035227a1d045758ae3241a13ce46f8af6879f2294717909a854b239c57741dba8062f8c31d8bf483370a5c1478109029e14fc036409f9032001c6678b9503b60a940cd809f119d0a9640c88cf109a20643fe8cb3197d076e40c8ccf000e30dc4668cdd194632fc3ec8d0a8337001c40c8bf1119e001c7ab8c03094630fc3a08819199e2e544318407178e32e418a852d0b8a22ec0ed819b061624dc5bc8a071c9d076e65f856f1e2d066e0048007080e2f1c4318cbf197214b445d8f571806171440c8ccf172a0c542a983e7187e1e7c251874115522bcc44088431ef224dc4498a15140e26c4549877f0f021d7426681db03fa3e144be9047079d027e65f8819000e16dc93a8c37033630fc04f8b790fca45c20cdc84d09e5027e0038407178e218c65c852d11763d5c60185c5062a16140fd87a1013e24dc6c1409f83f6161427c80071eae300c4318cbf197214b42e28407178e0c542a983e71172027c6098937131a0ccc7068cbf0b6e001c2038bc7062a0f9c7ab8c03103241cc19c8b5b016a196428d8fb8813f00240038bc711721e840fd8775062a300c5548863117a180c2e18fdf013e24dc7bc89ad0a5a281c4c689e9142a1bd40cd875b203641cc19c94312a663ed42f280bb054a3f841e6819d202d066e004822b0dea22dc2e287a106260dd40fd86f113a627d449b8d0513de27e44b9899b131a04343e8825900f60ccc19b8045055205dc2f3819a8b271f948ef4585800e37443a08c3f188a13ce3e5881923be0c32207d01901e2358a164c8ef11d6115c2e185d50c4e03bc1be810d22ca27a44f88d3b11160c4c18e831f19ee27cc4d18a5d0bd234e41af88dd0066103c164852d09e62e549b48d09189114b660f800718410b26019867f0b0a0b22207c8eb189a13cc44a8c23188219fc42382c98aaa120c7b7423783864924749409391c214b2039ce75182901c613e827f046e4a92037cba116862e7c5d180c10c4e1bd45bf4055a7c60e5460a8593180a35946c340538dd618b476040518d663dc200ec009003a24a4023400980de01c4029807300a201540498b3700122cec0038b3311de0b24587400994da024c59b800915fe239458788e1166629bc30f830b0fc60ef4037807100a601cc0288055081e3ecc6c8919118ca194c57d8b13009a2c5c02f8b1b04fe2c7c91584d30d4a1bd45938d4704260304581440f8126103a3a8c4071e1d1c7665f88ce8dc316e46a846b78b663acc39a45e18d9e438a2b2c30b0ac9163610983408b132ed452c857f905e32fa049c07300e201bc02a805100a623a447588df16462c3c0498b3a8acb0eec930455d82a601b22adc66125f6035490341a9880e06a497188d08aaf1ed445244d9882e35046cb44238fb235e2169c0d71c16083c97d4097860a08d4a4c4095a4ae449a004c009166e025c0048b3700de01c4029807300a2015447588e9012a2c3a164c8ed012b024c5914009812a2c8c0048b3b000e23b4599409580122cec037807100a601cc0288055000e2ccc4778b0f01271c4c4974009801233ba048c0c10c7a36a2004c8e5161e01bc038805300e6014402a80091f660b4c58182c901262c4c3d68091112e5502048c06f00e2014c039805100aa00247d988e5161e0b4c58182c901262c4c3d689cb1242024444c8b06812301bc038805300e6014402a80091f66025404883752239024e037807100a601cc028805500123ecc04880932b96225c44c8afb08462c6c58380ef04562b32164cb0300de01c4029807300a201540048fb30c3e2264583837504560b24ae5889715f62c6c31380ef162e2664932899b12365662164c89916062c4c1648b0700de01c4029807300a201540048fb30e52188c3148afb162e2bb459142d391ca2c3c12788990aae2c4c02784d90c3e0b4c44b87911636) (ReplayFast.packedGroup 6 0x1e4444b80071086022405381c50cb2179c1b888a907d61cf439c886904364a2c0f490010ed62b2454b880284371af401541e9800e1ce4218889726721b8439e886910e216e442181e90b6a086c24746e194922fca247d5bf0792134c99e8ca714be1a3c04d9291051e0b1424780b50cfa2394217807311b919f63a08b8116ca07ec66545b5a43a01dc43383c90b6a23945e88bd717aa2f3c5e587411be50fae450866d009e1e440e286e90e0e06cc0d881ad251604d43f38ecb00ee237452e8991133a248ca58943b07d606ec43343eb8fe64cf47d141e9802e210c4508007251604b439e87390b7221a42a5883d03d24764a40828120024874765807725220f242da8a71149e0fac96245e7838a19b409d85e7115d19660e2866d0772537c09d85e790da06c439e4367880242ca0f4c1e906ce20f22dac67d187114863358e1281374ce41e48a710a4223946208b7b18722fcc0398c0504561d04311809a8b534a448a4452197ae2f545ef8521179516362e586f51ae107b6a528bc681c71f94293403583da058c4518034812b073c32c8095224d00d601a86590762038c04a93b28b0b070c081813682c7058c9c043cfa5c201b21d3c7e9026d0dee20093ba82c70e9c0f6931d082e058a16ec2dd1e9d07b60f6837b27020e9e65c93dc86f707b4451837b074e4e0c0b1d29702c50e9e451932c86f70ec445180d7260107b601a88a303da4eca152cc152b4a30120f6c3b1079e00d42c285b50b520a941d393290ad215dc33581cf268e1cf4035837b10f6149c93d8c950e3204dc0f6884d1e76138600b928883db0cfc96b80a709c21e4c0f680c886f70ec401a85850b6a4ca436781cf0cd61cf42b485770d3a0dec01d87990fae179c2c680b5026e06c492681112b3d179e3fe87f510de06cc23d45a987620e9c01a85850b6a073c335873d265215dc451840108ee110c00685a1153622822c6cc0f2b4a2ffa2c2c66b25be4e241e781cf276a449c5ac931e879f19ac0e788a30b0a0f3ca8892df1c2e4eca2c2c3b111461c14383800d074e47fc81b93b2874f19ac0e785bb18e6449a01ac66b00690dee1bd8383074e13ce4748ba4879f16d435f8736874f0dec1c1866b006a0dfe46f8bb086f700ec99a42d388fa0af479442a58cd6073c893925b08ee0254a0b81b30e31056640385331001038e0e783b10e720e9c99487090b6a003496f9124812b16ec92d8c7316c500d60e7803b076202540714033839e0dea018c72f0e7900be0198af309e600bc2f3803311d62bca017c03315e616a4569803315e600d455b863f02b22aec0188ae711ce237c4748aef15ee2b7c3e6830b0b122b3c0268dcf15860e1406d8ae30f6a338401740db86161f3451a403582b22aec0198af300622b9c47388df11d223ac5778af715be2b2c185954b197e20bc370402f80662bcc31d802f006a036a0acc03315e616a40ac879900662bcc3df8acf0f6e2b8c3dd8aef2686237c4748af715be20a465f85bb11aa22141848e0882b32b4c0198af302b22b5c31285c3079e239c46f88e911d60e5c1c78aef15ee2b7c5658ab726622afa0acc03111362b9a06dc7b5201100ce018889515cd00c606d8ad7112e2bcc152858d158600c455b838511d22b7c0198ae306fe2aec16981590c8e1f5c567437f870a00cc57187d902b30dfc019c033006a1e746b38a1d13461e22018c5850b1a2b0c375815900610dfe5718aeb194613ca018c03300621bbc4cf924b158e1e241b8837906fe0e0c55f8acb1576100468a4789806200cc46f899915ee342455f46ef806600bc01a8975194e359c3c28aeb15c6210c40b888110f60bcc3ec8abb0706097a375c0db15ae19542c68ac3006600bc01a85a50b762b3c3d486ef12ea271c65386eb0a16141c6b3863b092a2bac5718ad3102e4c949488771157e55e40f7837904ba2aea377cac3006600c44cf924b158e237c8e28af68dd71ea40178035138e142c283863b092a17e45694653909e3a6a2d4c8eb1595163606d889f15ad0e9e38594d685a71eac019802f006a22945208975138e329c12f82d31ace1e141798aef15d62b8c421881710fa22043eb8acf0b4a142a109c3af0b1a1f641098415190d0b4e01980350f46524a06dc3a701b62bcc0acc7a30f521e745778acf15c6237c93a8af681b70b4c01a803302b22b6c2e580310dea18544f68ca715d6036c37587870e8216a43298ae28dd7056457583a701b6180c3ba8843108a2bbc3168ae30f3e1e845678abb0cd216ec0469273115e317c441462d830e52e443d85b3152e1ff22d4c0350066056456d85cb00621bd430a8aeb13e2268c06d8775111e1d04571818711c223945778acb1b82226455b8ac306ba0ddc1c08abf1b422aea1d3c15915b6172c06d8775006600bc01880350b522bcc1d38af70dea18544f689c7194e359c3c28ae310862bac0c3876b092a211457788e315be21ec2d285bb0a0e2b3a1d3caeb02b22b6c2e580db006600c401a8ca3074d16a60ac8adb0b96036c301862d15a61894854941f13d21d0467b8aeb15c616a4329cca315ed16a631288f30d4a2bbc2d48e228c5b18b456f88f511fe240c57b8aef1a462b2a316c8df11ce2bdc57786d116322baa2f3cacb1eae2baa2d4c49520b916164748ade82b30564579858515ee239c4758aef19722b2a2c2c15911be)) (q (ReplayFast.packedGroup 6 0x131444b8895005602bc0a6928f004a310460a937316ba08ac077838107a62fcc3d68d070e5227b45cb8ca724ee0f5c6b443d3804a225444b802b015e0534620822b251e499433183d318722b045cb40af8a4602bc623467d81de0e041af40af912a225c057821b272502be29180af27e10f06269867c801300241e0405b801241b2017c02f0012016a261c009005e130a47ac02f001236aa3a9c02f00121d4a255c02f001212aa245c02f0012122a05fc02f001202fa166c02f00120b3245ac009005e24ea458c02f0012454a16dc00905b522ae0178009140107fe00481fe833f00bc004819e911700248ad48878012405a438c02f1bfd219e0178f7c90cb00247da480b8012202a428c02f15b91ae600486b8907b002401789bc906f00bc4c2481f801200bc4ff47f3805e00247c247eb805e45d23f3c02f00123f123efc02f1f6d1f46004802f22ad00a601780090051193601780090c991f0e017800918fd1e5600491388f2700bc7dd4789801241923b1c02f200d1cde0178009208d1cce004802f1f11001601780048e5f00bc4884717805e242a347c02f00123e7a32dc02f121d192e01789088beb00bc0048c688b6b00bc004891e8ad7002401789388a3700bc00489168a23002448a44a1801224d202ec00900b9112e004893085c300244864241801224b20bfc00918d902be44b8895005605fc2fc85fb267e02bc09188af07660efc82840af912e2254015817f0bf217eca1283cb267e12540578523113220dc49f8a6f05823c848288b2126f505fe44b88950056148c32f93f4815f148c44b88950056226493280af251e13143ea88f102fe22ac12085ff267e12f475b82e11072321c03682b92b110b860c0815702a23c2423e82e108a909060bf88ab0a4602bc94787d5112e225401584c511e217d43b595cd0ede20ac41c8241101a216c0c28de9228e4c6c23b417f8a4602bc94787d5112e225401584c511e217e42fd88af267e0ecc82840af8a46225c44a802b1e72556432f90f7267e4afc057817f10724eaa057c17f203a481c10580ae83a315d403682c30582196c1a041a7912a225c10d94bd0056262c006829501be3ce4225821f1cd24e944c78a050ffe15043f3880d03a202ba06fc897112a00ac32f95590436128406f90f7203a12f4800816f0a222b240d344a1912e2254015865f094202343f18c650a360edc88844a1912e2254015865f2ab212842de86ef03d241f2250c897112a00acaac821b297a44a432f804b14fe444483f91dd20a61fd474543d3a8560ecc8b94241912e225401592ad04820f4c34c933f0ad61cca1e9c897112a00ac956893f114e22ac8e984a107a617fc57880af0e2e3cfc34844a1897a1da48e84241912e225401594eb041a09043b1933f096a05548f442419bc61daa012c899004a2ec40038bad048223b46bb8ba4804b226401288e31749017e3258a6f077a0c2c42886632029009644c8895004a017c0c38baa80bf0094397889911c22eb402f865f112e2eac6e4881d0da63c9c2fd80d50316061439c873f15b216cc4348aa322221c6453e80171bb2357c14c4025913223845d68897112a128401285bb0dde31845d5887b109e0a7a012c4a111321cbc4708bad00be00943b5876d02de12f425a8ac9034e2eaa2a6c76b097a12d40d3876d0cbe225c44a80a704d24a4490385fb220a06142da42699132225415f82b914e60f742208b2a834f225c44a81cb0ffe086c3fa82690416207a012c899173a12844708bad00be2eac347802521123b8c0364025a0d222645d3879f00be23845d68bab112e2e84269872f16fa197c38d88430fea35ac50a802100ee262c2a68ba3034e3e4453780248d1f197c44b806900ce1b4c79385fb098241fc0c5817f030a005c10f8c6325120f7c2da81b30e71128644c872f16fa23845d6871b00be22f444b8ba120d21e643f187d50fc22f6c5d38b9d1746069c0128aed0d1d07a644c889503d21fd222fd07d04e20fe694893e8804b002401786f509a61d045b081fb116229e41718b43008218c4261845f115a335c8ab91810942126418c8a0712e200941fc82608e5f22644708bad00be197c4588897174241a48ee880916860f5c5d38bab0e82372439787990fc22f6c5ce8ba3034e18c437a84e7239627a442189f31d1641f42998cd327d11cbe44c805f0cbe22f4953868e87af1f54037c83923d1017e44c8897112a017c03783d717391bbe04695cb02590f5e45e88e10d1e238c1eb8bad174a2df43f0882480df226444b8ba1112a017c5d186f5173e1a9445e906909a6188c55a86591b0e2e9c05a849511c21a3c0378bad16fa1f54375d45f0ed620ac96f406f91322e7c44a805f117a225c5d0906901261a3c4718ba507ae2e74269922b00de2e9c336902087af238c5d288bd0d1e024cae587e10b7601bc26483d68cb3134c3118d468bcf1eb4650446da43a3b2c236868f1492557c3d6811d09a64ce2247cb7b176231042478bf28b6b49ec38c873887d71f54af581e9112e16d493d871907d516d639881891b9a3f2403643eb8faa57ac0f488af000e49ec39e800d10d20ba43b5876d07d62d645948dc287d71b841b8804f112e210c94885f7057e04d45398b0501ca487403b83eb16f62ec4620848f9b961eb408e43eb86e236dc07f899b06b61a3a0f4c66d009e) (ReplayFast.packedGroup 6 0x45452489c0843702bc0038897267104563a081d509a627049368a1b13de3a3c792407d815e001c32f88971132225403e808d15da1bbc21893390dc256fc94a84d3004a1244068c7411236545203ec07d0da61b3c94880af000e00ac945865f004a225c44a80d1188230346188c1b1b7207645c78b5511ca172c077837717ae29bc184804b16e607740fd8beb0c6201048b08d711a6a409c4f48077036e02d44fa905b0bfa396c3fa907c81a301f494880af000e00ac945865f004a226444a80d1022a115c53783090436012c37a85cb03ba0f241118b832b062d045af84d30c62519a111c31305c6088c5a48b53167e134c3a0959684470c4c07782230e82224c4fa89a313d20d74683822b16cd088e5b8872917d107763f085bb14fe3a8c2cf8300822b197c05780d1000e37d444c822300fa4a4434e80af000e00ac9458025112a045410d8b81168e1bd42e5831323da25042148ecb13ee397c88d4115800e23ec21781dc81a3001c44b8c0b170e2d3499c802506ee1d0444b8007182a29bc5b5822b03f61e8408a8bc51186351203ec0af000e00ac945865f004a225c44c88950bf21254068807d181a302c5e78b8715da29bc5a68b6b045607ec3d08115207501f644a8899112e009401580af000e4a2c32f85f9092a17ec05a80d100fa023457686ef17ae2f541e483c1179501f644a8899112e009401580af000e4a2c32f85f9092a17ec05a80d10436172c828807d17ae2e045ea8223168e0c4c3a080ef0512224a03ec65f0bf6414444a8899112e009401580af000e4a2c2fc8495016a034410d85cb00fa29bc02582bb171e29d4ac18b8d16822d7c077838104561e841a989a306ba0d7c18e831f243a10a421e843b25461e545c1863122790d4e4f88a1d11261854a3084c914fd0aee02585cb004a226444a82e305762d54077828913e2458430a8631099229fc5f542bb91320b8c0128313009600ac003928b057603bc59f8b5303f61d046c242bb804a0c4c015800725160a244f888930c2a1d0426484d314fe2fa2144c0250626265c4d1833506b63e341f3842907be01da10dc0af0cbe00ac01288971132225460c8c1b17a22e245768a6f05c63a745b6822b158101f637486f522fa1ce439a8bd1039e07342dc807c81a3001c64d842f000e03440eec8e5188230e46118b970e82172c18991351be1034622b800701de23946208c3916ba1d0404686ef26f60f2c1c340af815e03449d54129a52228cc03640d181a2197c84f841d0da223344688a6b198d034632f812901a2427a094d3ab015f225450980af07660ef41df81290a86225444b802b24ca074478c802502b6070e60a8bf316ba1ca45cb4129815e0ef450983b3245a197c1b88025112e3f8c1df82fd01de009418988950a86074411581dd06b902be0158a132516197c0128897112a22bc3cc80af1aae070c72d8fe301be18d42a181290b9607449398aab09a6328450d8ca713de297c30a88dd06a606820e1c0af0cbe22bc3cc802b1426009444b889524ca1f74623815b8c6a150c0a681d0815f197c4578799142600ac012889711322254057824f0c6a150c115812924ca013c3c8814d182a01cc0ad8bf31b962d742e58631006d053611595db11c21bd42e582a717de4ddc3188f5111b200da094c24f0f32284c44a87ed2b9e284c0158635112a225c7f185cb01be00942a1822b049e4a2c3a0814d034e211415383810251069ea3a8e40829b009450988950a8608ac127865f11b210d47208077142a0aec48d922c8253225c7f1802b251600948f686a1062601dc15d922c82474b0423a40af9426074432f88af0f32284c93987dd015d037e7f186f5083e307a057c8951556225c7f1802b2516009431a85430dea172c26980af11c2211461c8c550e82286c65389ef14be185446e83531be502be44a8aab112e3f8c2a184d3005618d42e586f52516009461a82a70e8218c48e58fd72266210c03b922d0252291c1fc402b912e225401580af029a048c32f80df2756069c0e89273077a070c45741d196ee23845bd41c3912e225401580af029a048c06f93ab043652f432f955921ee2f6c454812920fe15d4420885f248e0b0c9dd41a7815e048c06f8897112a00ac12781d1034e43dc3f641a7815e048c06f8897112a00ac0a68543049e0744373821b2756070c32f8f39004a226445792bf254e0dc468891110dd2061c8cc81a711c2211490e8ae51b9604720e8c895112e00ac091821b015e037c0a693ab049e070c2a180250456197c7998fe305fa03bc1c081d1104a48b44cc81dd9336246cae741d1804a225444b802b0246086c05780df029a4eac12781c31e660bf41c08fe301de07742a1822b297a55645ed88a928d6201c420870700ce0b0c15e800d03a211d49dd922d085201dc4cc844d133630e46358c348387197caac8dc1039e43dc3f685190e7d048e44b8895005602bc0a6928f098a017c1d083d30cce0efc47895cb0b7a013caaa8dc90512048c00685f9038655dc81792ac87430e845bd43d3912a225c01580af029a4a3c262805f004a22641e988e31812309c94e8b5101de0e042848be724ca198c8b98c2507662b045c54509804a0e0444b8c0901de2254613802b015e053494784c500be1eb426980410e5218c494f8b8b12aa270c93b83b3023614241eb85ae87a7))) (q (q (ReplayFast.packedGroup 6 0x2d54a5080afa2ca539c0ec8077081a563203fc09b112e00ac03e8a71004a226444a8115030a01fc11580af17c62f2c5f28b49294210bc37a867d1c7a208203fc897004a00ac5388185113222545b28b6b16da2cfc21781b9294201fca73832511ca01dc0ea851d2b8502be44b802500fa00ac538809b015e04a45a388ef054e2394647418596d22d2c5fa8be102531eb415d41158136225c015807d14e2009444c824f022a04a40c281e916961de45f08631161a539c472831300ee30142068b8483d3009444b802b00fa29c4a5081e9169e2d4c5a488b70dea134c55a913311ca23bc34e8b4116ba4b3415341e9a94200942178897005601f4538889903d20c941898e3919260db458683e70dea2cc460e41e9804a093c44b802b14e2075460c8b890e82325c03b840d11ca308a0eac37d01de10bc45b86f522c245944f489f11a762394477888f063a282467b89a314ba0b2469c835f11ba1a8c3538777037605bc5f7800717e506ee61a8007187105be2518cc302de1d620c2ca71075a2a045e88b4717962f345ea89e913da22dc37a862709a6128c3a0879f115a282467b89c7156a44cc3ac875d045a428c353816f855a07fa094c115013600ac03e802529ee04a45e88b47179a2e0437a8a9f10ba1a743de8bd907ce413a094d4f7013601f40158025112e2264217812911ca0db2094d4f7022a026c44b802b00fa29c40128899000e104495781f907ce2ffc21794a126a6324c47782a6822b225c057d5ed000e4ce204dc89701360234af6809b011a018403e80af11de2f32057c09b011a577c04d808d00c202bc422802b004a225c44c87a5022a10bc3e4812917aa1d049b241158c46134c0468061108a00ac38d8115275622f40b788b70dea3364770416f9522202c60c41158fba3642057c09b011a018444a95ee813719b403e802b004a225c44a80af0772045400388af0faa026a0b0c56b048104560308f192bde21144778a71179e2f445b28bcb179a1bd411584d30c4600da057c02b004a225c44c8895015e018478c8aaf022a57bc1898845025223bc5e78b651796134c1ba811c825333947654115822a57bc3a08845062623bc5e78bd1179622dc6f9411591de2f52057c897005601f40128895000e026c00380af20024fc2057c007112a02bc0c393f0815f1f5403e876b015e0ae4a2a82170b72005c25f40af8faa35e4564866d115e0dc4003807d112e226444a876b10fa12fc42181e9002e085c15f8269160a4874236848e80fb00ac44c88950cbe02bc03e92650faa04540dd8129011a050c2ad876b0eda082c25a82b9019621f41f585fa825306ec0948115015e01f43ea8c6506e24994003865f0056009444b8899112a0134af5816f030e20e436985fb02c2062c0c2873f0e7216cc43b871904f2357c11080771d963a9c623899b134203fc4f78288837704a408a807d24ca02bc32f802b004a225c44c889515da29bc12c807f045606ec5c38b41170607542698f508377225c012802b00fa499408a8129113202bc576865f14de001c0e1825900fe1f546328371062632644cd80ff00ee06ec1a6407f96d606e45af8b3f16ce01fc71e8d068387070c5bd4259912e0094015807d24ca04540948899015e2bb432f8a6f086a01dc0dd825913e20a241a6cbed0603086c6074289970e2e245a08d0d1705096632f80af14de009421a8077037604545c889a31242197c0578a6f11322bb4094807d0faa31941b89265004a225c12c8be316922d9c077850e84b3197c0578a6f004a10d403b81bb08522264576812900fa1f546328371112e086c5a68b6b008208ac3d6825d04be07bc179861914d2321a10dcb750e522d5a0ddc115015e01f43ea802b112a18b40dd900115921532094c115015e01f43ea8c6506e2499401580070cbe009444b8899112a31046068c1b1b722fac2e581d92abe2bb45378b5516e603bc318804122c234d46b889f1036e01dc4ad89a30bc24b0408d8c9d016a10a459e8618822b01f4057865f23ba0f5a03ec0af000e225408a8c412abe2254057807d043604545b9802510122d541c08897181a03bc0158c1b0cbe4a9c09487e128be2fac05a8631008243348b04115815e01f410d88090056001c945865f004a225c44c8895022a4a9c1d987990fc20a24115812928be0d040f78b3506022f8c5f48b4903aa1d041c0834d04b20bcc23a847d08520694350914d07c601da1a6c89717c600ac012889912e625c46408c7700ee378433e4301815e01f410d8115076604a41a08b3503de0094144822b0cbe4a9c3f0879910124774003889705c6302c5a6874100820e0412e845912e2125466493e90f0220fc70f8c0e8253197c8ee80af0056225c96f84130bc215b409481c708de363438c42e3804a08ac1d9802b2516226444a81d509a60aec5a78b530dea1d046b39597115a285450d8a1d063628244f7892100ee185468c834d03de40ec27f825c8577134c11580ef0c620e04747913d13e2223c8da4289815e01f432f821b022a4a9c3f087991012477401580072516009444b8899112a2dac0dc8b71167e2d9c0ea87410c62134c8e58fd7108601dc22f8b7484371f8c1db8c64822b02bc0038491015e04b403e8809004a225c08a8c0b17aa2d4c22e8be8822b009444a80af025a226403e88090056001c44b821b03aa) (ReplayFast.packedGroup 6 0x2bc06f922d1fc60bf407792e5021902be33487e10b7646dc53f81dd053e1674238873c81270234127809b00e600ac945807f112e01f45388025113222545fa8779170a02bc189837501263b64025955b133626844fa89ef0e8218545fd84c914fe04c2049d5cb1d5d023604d807300fe225c015807d14e2226405c8bf50ef230145c28b69232225645f0807709a603fc4f48f5b011a024a05cc09b00e601fc44b802b00fa29c40128899112a02e46038c2316da2e241de919117ca134c08783f50fba37040268b4f037e3a3c0f789e91aba49fa087d191171208cc04940b980e601fc03e802b004a225c44c80b923222d7c5b58b7b0ff22a7c59f95cb012502e604d807300fe225c44a80b9170e2e5c5c18b5f0dea1a94269862324de2ad46c388a7171a12543b58187172102e6039807f00fa009444b8899112a02e460a8b6b077a043c1fa87dd115e370430f804d169a06fc06081ef1c4e33ec93f410f84663f8a05cc02501722fcc5b386a5153e2d240468aaa81731bd40128313013601cc015928b00fe225c03e8a711132225426986230f1644cc974811713d21d246ae808f1872311c5bd81870fba1db46e081ef06e5023e3118cf71a7227cc37a86a50042389c047840f0186001439789d112c2000204dc073005601fc03e8025112e22546068c1b17fa1f3c0ec8b8f153e2d5404d8b73011a150a04dcc1b17fa30343e78a9f16aa0efc04d862317d646dc2a1409b86ea093c60d8bfd181a1f3c54f8b55039e0efc3368db9153a4a2c538840f0136276c4f28d431372265c8b08edb0cfe0394390813b016a013c19b84f903e2136a04dc24f1b820efc3e78c4117fa306c5388e270bd202d424a91b906d6013c90f854280e701fc44b802b00fa29c40128899112a026c08a810f009e04b40398165294220844f48cf70172306c6208b7316aa389c6b880b500ee1004a2f40b980fa01fc04d810f009e04b408a81652942225c0158a7100e6225444c882113d233dc69c89f1134627cc9458025030a36940a687ad04562f945f98b490d4a389c33f80ef070217a405c835d0906155418e8866829b01f403f809b112a043c1e48799009e04b408a81652942225c0158a7100e6226441089e919ee05345b68b7b0ff2389c2f480b5092a1baa0c2c07d00fe026c087804f025a04540b294a1112e00ac5388073112a226441089e919ee05340c28b6716f61fe45ba8ab50bd207045b8418580fa01fc04d810f009e04b408a81652942225c0158a7100e6225444c882113d233dc69c89f1134605340128185169e2d245ae8b570d4a0b8c2f481c1892a52e20c2c22b01de0e0433e835d087a10ec447831d063e1e5489e4165829a01f403f809b021e013c096811500564a2c44b8a71004a22546038c0d17c62d3460a8b6b0d4a18f41c080410f5a08ac607818503de09744b98a0919ee17a47fc849502c901ce03e807f0136043c027812d022a00ac44b8a71004a22546dc807303d22f8c5a68b6b0c7a1eb40e041e98dea06e45f281d182522d3a0e0c897005622546dc804f025a01fc1d98025180e2f8c5a68b6b0702010411588db11ae04844ed89711c4e37dc12e4121999231dc090418580fe225c015807d14e222648008f2118163d14ad64165a972302a0a6c8971fc6225444b802b021e01f403f809b009e04b40e88f1914e200942a18635029a2fcc0948b5c825b01fc44c8444821f045403e807f0136225c0158a7111322254a7b810f181a36e45f58c410f9e30c431184a31c46276c6a1882111c232d2087d4f7022a01f403f809b076600ac945889714e2009444a812d14de3f8c55580df09a6188c3c589e91a76282467b8a5d021e01dc790840103de0594321410f886a3f5c46e8741021d04b6a7b811500fa01fc04d83b300564a2c44b8a71004a226444a861f114e19b4026812d1fc62aac06f82fd104203bc4f489f11a76282467b89a314ba061413d81ef0c8605942008077086a36fc925877b11b90596a7b802b02ca3b5405a8e271831061603f83b300fa009444c88950442285c925824d06f601da096c3b306161c5413f81e70e020934ab082ed1ddd045603e807f013600ac945889714e2009444a8bfd17ea1de45f084d3015e53dc4ac8bfb1d5e01dc3a08a6f0c3e3f5a057c89500fa2ff403f8897005629c40128899009e11140c2409b876646448db860680ff01f403f8bcd262201f403f8bcd000e578a03fc02b114601fc5e8809b11de14b204dc02b13f901fe03f807d0056009444b8899013610bc7658bcf025a10bc2898bd8813722dc04d807f112e00ac03e8a71004a226444a8115179e1bd40f48007015e3fb45c088dd0626297491c8d3b0e8207045ec8bd51dd20a720f4c897022a2f3c03f802b00fa0094096c7bd025a2e0454f8b470dde0d3a096c07f025a0d3a08ac07f022a07a49d5812d8cd21f84148812c83d3045403f807d0056225c44c88e506da1bbc9d541d58c96090208ac897005601f45388025000e02bc4778c11054e2e4c37a93a2815f001c45b8897005601f45388025112a4c642068edd00ee355c72d831b0fee48e204dc07f112e00ac03e8a71112a2ff45eb809b16aa1bbc44a8897005629c45fe809b16aa23bc030409b912e00ac44a8db9181a009431380ae80ff225c015807d14e2009444a809b00fe30346dc8bfd17ae)) (q (ReplayFast.packedGroup 6 0x187c61786670cde0e546028dcb11da361c02a8c4b092a24aa046c03700c2017c03f807d0056225c0128895011a2fcc04795a916b9023e01b8061185e225462085cb004a0c4c015928b0ae227a467b912f180a49947b58c38811b30bc62085cb064a4a2c7af84f90c52134c8998c39011e070c1de808c811f0efc046ccd1251d017e03e8061006e0094046808f00be02bc94788e314de2d445b795cb11e22f9c3ea84d3013502be33388e316a1026e0688c2481270a34036405f80fa00941bb80ef011a01fc2e5831300c2225c01580371ebe226444a928f11c6024c30789f1134630a41ae805f2539024e471803700c24a3c03e802506ee03bc047808d1132225430f863114de2f9c1d0929d24ca26645538c24811f00dc44a8b14811b01f403f8025005601849458897006e22540468b151f2e172c1898f5f022e238c75c8fd117ce27a44fa8749011d023601b802b00c20e5403e807f0b96009419288971ebe0234ae588e30e3d01fe0158061006e01fc60b407d806e00ac03e8c1700c201fe4718c2280fb01f401b806100fe4a3a046c03700c24a3a03fc07f0fc20ecc0308037011a4d0c8e9952925be01b4a2f80cd095e41749fa408d806e00ac030807f076645cc33183950c3e572c43185cb2516225c7af8025112a024c6208c2f16ba30140dd808d0ae1024e01b802b00c20e541d9928b112e3d7c012889511c63ae46138b51184a0434046c7410be627a203fc3b30b9600ac030928b112e00dc7af8899112a01fc4718c4117e64a344f68d3b194e2974046933d11ba30e42148ae50faa10041ef88af28be11dc0958eb6811b225c01580371ebe2254030807f11c631045f9928d13da329c1d980251086311c04683a10f5a08ac0948d6916ba1f54a5c81870d5e22bc631935b10f5023644a80611882225c6e580370056017ca7b805480ff018444b802b006e3d7c0128899112a30bc6138be709a601fc4f689f1194e268c04688d918522124423809300be53dc1ca8eb9156a3092049cc2709a62a541d0929d24da223c3a4874706c203cc078865b0b69023601b8895184e018444b88991baa53dc1d0929d202101fe5f38c271a0e3f443578b5080fb018401b930680c300dc012800700c20c4c18d8077081a52fc5c54061800e00ac03085a3116e307c03e8f57011901f6003802b00c222dc60f8f61081a2e2444a8c1b006e168c012808d00fa3624775807f0dba201c60c844d16d902364778bd080c300dc03084c480e71cbc4b04061912e00ac0308a711eae147a030c007006e01f40398d571eae225c44c88950126274c4f7808d00c2390a049c02b006e001c03e80731aae3d5c03f8895011a001c45e8c3d0e8206ea046c8451d4901fe7cd87dd044d01f60128429086a232c03b4073912e00ac01b8f5f004a225491c88dd14ba277c69d808d00fa04346048c0700e644bc03f8b86811b22540468e5b1eae3a845fe408d912e00ac01b8f5f112a0234a568bff0fb63e6a046d3210db239dc65f8835119d01f600382a7112e00dc03e93210d3a02344768c08811b175400382a714ba34ec44b802b006e3d7c44a808d1f3201a4035849b11da3f42046c007112a349c4198187106a06340c48183216a299c44a81870baa34ec4ef8897005600dc7af889906aa11f479482ff0dba1f7422a9417115e06bc2a7861f0c1a17a4264849509261dbc10380b280ff0ecc667897924fa349a03ec037112a3a943a093d080e727ac60640378056009444b8899112a01f4538807f006e001c3898cf10b46355c72d807323220d5c049893317fe02346538b57181e37043cc809b247236e472381b8813700dc03f8025085210d40d48076812700dc003807d00fe01cc8c883570e26355c2d18cf10056009444b8899062607640ef921d170e2e245af8b930f3606a437a822b0852069a046c1131cb6274c4498b9113de265c2df927f03f62dac0dc810c80e7225403f803719e21c4c72d85a3000e225c015807d14e2009444c80730d3a382420c88cf100e0b0415e929908a2514c18989d31a0a27bc5ff80930b7e023421380c10bdd024e1df81cf2a960b4a046c2f70b7e1ec45a44073912a01fc01b8cf10e26396c0038d570b46225c015807d14e2009444c88d1119a36244bc83e7100e01dc90e8435112648e44cb86e91b721de46cd8b912976484c70782f6806f225c015807d14e20094039809b011a093c04980af009e04b40e180b90626037c3d680370d4a074460340df97c62f945168b4881732e1c5c18129168100de44a8899112e0094015807301360234057824f009e04b403e928b0126070c63d80b901be08ac53880ff169a2d24a50822309a6086c3ea8037108618b207fc0250456093c44b802b14e203fc5f18f811a6207bc800830081ff2a7c0948be481bf093c0e18f1902b502e6115824f14e20a2c0f48a8d180e2f8c5c38b4d0d4a1bec189863d018201046fc85eb01ce1f9c4ed40af81360094046822b049e01cc015928b00fe225c03e8669015e044c1df8dc1039e572c77382a70f32037c42280b90a4a4ca439e8b591bb23ca41878c5b241211ec9a4856908520f540d38803186502e603f80af2b96073c1df8669011a093c039807d112e226447c91b92aee3b94158847b05ba0f92057c09301360094046822b049e01cc03f802b112e226444a804b18f6) (ReplayFast.packedGroup 6 0x4c5434e873108f20e4c5d18259062608dc51d4259872222946ac87b51836036c60c423797ca2fdc67b8d5d136a392c60c81ef1b3d08ce1cb8fd4844f073c1cf8401087e11da111cbb5123219d2103c30920b5080e3eb84bb0cba16ec0fc85310422012a0fcc65d252240920f4c3bb1d7901e61cd85b90b660e4c5624007a826210c0038c4503d208cc34e81f900f208dc11381cf1a46080c0ff92551c12495c5ff821b16ea1e64150830906e20ec41d28bed08f2088c5c88ba91c5a10a41898206846f504c0038c45197e1b540f54233846e23541198cbe846f30eca098007188a35cc20d82271a4607fc9988bff16ea2e441c782228467504c0038c4511d230a40e7820321c5089ea09800703d63112111d413000e311442181cf0406086c5f68e2d147628e45048c770446438c98a8807105230cc72d8de48447073ca0986d51c12495c65f830907620e9423c8b91175610a41898c98843716ec8938217a6fa3822103caa1147628e463b821717fa306c31d82072375085e64c8baa840f33dc4468bff0bd217ac242849f03521d2461d4203a826210c1018e090e5a4df2101c6550cd6187ca098d23039e001c6228843040620bc2dc92551602220439d879917220c2c3748b75071e298c45242038cd62fb430f9413000e311465f9315100e20a46198e5b16724cc45c881ff16ea0e3c0fd8e1b114907fe185954a83f3504c0038c451ae61b5c0f5c8e9185101e603c8f41191507a6a09938b1972185a0f3c18d0e7d07160e281010275077600685b30e1248520ecc0150fd107560fd927e818b051406281d18e5e252a0b5c9b921b9052e5c180c116910296052816b0295072e08483de838712943518e22838301744ec41bf85ca07aa0ddc82b2bad06e62518d011fdd06a605d80c303a9061e3d582cd114906160fa833281bf13a475440d791d62f2a04bc1870c56025c4518c4f11463bfc0dc8900812f228c06b8af9012e0e3c0c3862b18ae313c30f80df095a06142198c2503f64e042fe80b5035228444cb833b07ce36c20d4c0971146035c57c81870c56315c6278185086630940fd87b701be11fc54a84f918a206a444790db034d06a662b81870c56228c06b8af9012e037c30f8c4f030a10cc61284ad270217f405a91e3182e22dc2e581fb071e093c19b898d126e1d046148c270f960c320d3c88f062e0c643ae80052a0d06164518c4f01be315c256861f1e4e069a06fc8a3189e037c0c293830db635ca0c2c1870c5630a406f88a3189e4e0436c8e770d8e1fc40e540df9146035c0c3862b030a037a0d3c1870c5637246144185aad647049c140df812e228c06b8af9030e18ac62b8c4f1a56037c06a8f15184a07ec05a838f049e187c19b8993193e30a40c28c27204a17e49058c2481bf228c04b824f030e18ac6278c570c3e180425d8c2501be1d046138c29030b1f2c186938281bf228c06b81870c56313c62b861f0c0212dc0d3956b030a23f495e80de834f025c45180d715f20e3c0c3862b189e315c30f86010976309424a81fb0f6e1d74508899706660f9c06f81859a464e0a06fcdb111f9025e0c3862b0c3e228c6278b6f012e037c2fc4163908635aa06fc0df030e18ac30f8c571146313c5b780971a5612dc03680d50bf5037e0c3862b16de228c9c180971146037c20c88d081bf511441888cc812f228c695809707764da204bc8a31a56315c0248c4f0c3e058c04b8e7700da12dc2b7934b0a61025e0d3861f18ae228c6278d2b02c6061c3158305012e06a40c2840b01be06e67ab8c28830b01242c3808b030a03f20d4c30500d601243e9935d1f1641841598203058212b411b800d09ca14bc2c78595100230a204bc1a7114634ac62b80490c3e1f9404b818f0159025e0c3862b034e315c4518d2b0fca113c612804903520b0415981ef0aca079c11084570c3e313c0b180d715f2309c3a0879d1a46037c0dc8495095a17dc3ae80970272281c5d2870119da039472841b980923c8c8d584f718fa30a20d3cc57114634ac02481870c562f4c0d3890103520b0415f88f7119e4f6a0d4c7e5060e09fa0d3c8a3189e39dc47e416381aa062478640d7830e18ac4518d2b189e315c30f80d716de01241da803b034e2bf206bc8a3189e34ac62b824f01ae061c31588a31a56315c0b18bd3189e23dc9ed92cb2889069e8208672831f13942d8852e830f228c62781872b42348c97a4187830e302206bc61f23ce44341a280d72282395457085fd031e082425b806c830f23fc6084097875204e48b180970ec9061602483a9030a01b48d584ad030e08d43b28bb8830f09ec15c827c830b12dc2d6853082e310d464c41658e82056e1ba8bc4829b22042d985b908920032098cac9230904b62da896f046104ae0e29249026904561c08c98821f05c486040ff8112021c2788017049903ce59a880481bf01ac37140d1810217ea05cc5810afa142a059c4df272102be06c959100d9026e3eb902a811f03540c8408d982a1924617407f840a079203ed1d504cd01862b38c4480bf038434c405583da24da029cf6316f2566c5d74037841a43fa015ca391a862904653952b0c21009601b80612852225c0308025182a00dcaea40258056018444b80371ebe009444a807d064a01fc02f8c41185e023402a8b5d011e372c02681c300a6088438a928e80ab))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45da224c02522f511160129118887700948f94431804a18da217c0252125109e0128fde88470094722441f804a353220ec02526d110660128f10882300949d9440d804a4eda205c0250b150fe6012941a878b00941e243f5804a459a1f5c02521150f960128f8687c300946e843d7804a2de21e9c02518590f260128aa8878f00945ee43c1804a0f1a1dfc025175d0ef60128c488773009462643b7804a2fc21dac0250ced0ece0128c12875b009433a43a9804a300a1d0c02517290e7e0128b5a872b00944504387804a30fa1bec025186d0dee01287ee86eb09e41dd804c86db00949c140a99ece172c054901f13a627e4340436b8a661ff21b0c5690ff9067e3a18745033d0d763f28ed086af1f94024866b23c90d4e4bd864b206645e2015c62f09a600aa0cdc025175e304c5e38dbf16b5049e0128c1317e22e540938c3680234e2c008928a80bf1ffc0cd87fc80234e9c008815d00be038414b8353100a374c59292330a8e0b74a04845286a700949d383530021017e9d3801102ba017c012938327662acc10fc7f504e1017e01293a70022055c345821f1b924eca008d3a700be0d5c689854900210d5e012805f0a9251c434c405f804a4e9c02f83e3051e51c4652405f804a4e9c1ab9167004a4b042a0938319761afc02f4357804a4e9c1ab85470ff60f9416e916686af1a6c01293a706ae1454a38805e86af0a3c1f182c310050046aa385a1051e518c16183e122fe0bbc008435382ba1fd49d9434f9b9221ea1a6c8b70d0d0c3e0128c44861b0c6c89a8b088603009460990eb1c510bfe2e088d485ef0b7484642d38aee28ca166c7fd18c614fc793806c8593172cae2860e856715dc2b4880085633bdc036429f862a051c4a0959280ef01dc5e342898632196a04ec025184202744748c16843310041a38343075e086204ec025184202744758bd0846f15ac8a7881e820b191c6d340d189a2034204ec2cd013a041411b827b90d221ac4178d73197e1b5c51b4105846e00946108289171209ec5f28bb516da0e3c2dd829f2212235499483e7080e106c5a78d2317762fdc18a863f20e6357451d88a508721e640828c18853f00946108289171209ec5f28bb516da0e3c2dd809d0d3a1b447048bf708320c2444287990fae1f2c60c8c1b053e229431f8625169e301c0e7951105a611e214fc74105122e240fd802518420e3c04e8843147629044448ca71bb6391c5a78a8f174509ee1448b89004a30841598c190f6a09ec61182f718361d0417f829f16da07ec15886d117ee330c6588e2c85630a245c482b318320a7c5b681fb05ee009427c87ef04f6308c17f8c210f6a235498a83e7080e16e45dd888514c211bc6ae90e314760ac214fc2b304f6308c17f8c1905ee306c3a0802518421ed404e884305122e2416488d507ce101c5dd829f062a24645a78d59147629046ae8ca7066a328405a8c6f23e2301a14fc2b304f6308c60c82f718360b2446a8407013a0bbc180829f05fa0c1e0d9845485930a245c4802518421a7436882c917ee2d3c2518604853f02740e3829e860302741c9884f18390bfe1448b89004a30841bc838f07222e8c5b68b4f19c6073c1648393269e0bf217bc2f701390bf677e931485ef213460e42b385663072172c30b08450b4e1778b6285773e3488f80e702fd0ace0128c21211e0aca15cc5bb0fae21ea04ec09d046f09ec611409d813a429c60c409d846e0aec60f8217013a0ae4169872b10ee11e215cc09d05760ae460f42e388721edc0fd8e1a813b0aec60f802518420a245c483e7080e32fc5dd86d50b7220bc43d88810f320c2c2378b6d0e7e0e3c0fd861f013a229210bc217197e1b542dc882f0e7611bc4404217842e0b4c6b988771d610b4e2dc9255262a21e40974217842e2354a768d728577307447087131845066e14a828f0336003429d91690ab908de0128c2105122e2411b827b06f20e3c1c88c2317462db45a78393057613b2164c6d10dae382436a84190f190aee18585b3110215fc0ff4237804a308415982bb046e0b2460f900f110108de214802518420b4c1c98ba3046e32fc2dc84ec846f0b2460f8d2317ee0a245c48313004a30842dd8be5201e18ec92a88d50f321a744528a3b1472282467b8c7705c6306c64c8b6d03fe08da171c025184218ec3e087cd18322db40fd8ff885bb110471042d3804a30842d984ec85770aec0128c21059a21e443b925505650aee230802518420aec60f82d311e6308a169c8d125ee233a166cc1f059300944738c20857711840128c2111be308c15cc217201e2352159c8df18450a260128c2111be0a22158c61f114900ae01588a4854f0c2c1d78474853f1fd460e429d901e0b82148d5d11ae90a266119037183908d604286cf00f209f48718735038e0a24231828d046a227c085836e851b34a4068428b867e17ea144c085061611d41c98a331b1909f60e786610bc24b7c9c4427b804a237c6104269913e00d212cc46f08e20d22096c7c524e204b4331932b0b1504b63e292710cc64cac6be8829270504ae065812a81d31d046b382d9025902de18c80e9016e409a0acc8bb1126274c4a089b113f229441e6867f11920a040ac41a59f7e554a07dc5b30b72558496f8d97034a07346b080fa846f0c2c5a7839118de2fdc2dd8be50c7616cc2dc8cbf201e) (ReplayFast.packedGroup 6 0x8bc25545b18a460f6431c4551a3662c943fe85230a3a146416e800d09df4b040e543a78aaa39ec06583a686f3215c32b4311815a02242d84305aa9623541828e0885af1ff4138851900d903f607e859283030b5c02982ed06f20ddc22c837106160604aa482c083030bb41bc8181058323a45c5418185da0de41bb84590aa2073c17e926682230ddc176805308b2199c0f4811106f2499a088c45900a60ddc33381e906da0ddc33381110cd1056635285f282230ddc1b8845900a618dc248866705da0e8418982c1061609fc0f489192a9218f43318365022219541d982d10c3e299c1f38429039e0ee41db83c9002244fc2028181062201dc010899b138a27a4277873b0b4a21cc5968ded007e0e1c28284c90f2e0884925856b0c161a940ac85e913be122a277c6e90e4e1e2c44187cd070d0446185954914ce18f448c81cf04fe0edc0f48011100e438c39c873f00da4b040d985b310e611b422a8d6104ee4a9400b811109de15041c385c50e821e7c8564663839e19842f0866300d90b061b8805306ee18dc3338459061609fc24a842f0582073caa486610c7a17845338d2f00d90b0622c805306ee0b0433346699b920c3a0f4c30b03d10b0618581e906d909fe02487e5165a0b0413f437785da3ad41bb83a08527003414986968ccf0b5c02984590822102c31e8e091e2e0c3a332cead1071197e0a8856a8c7b0c14161954a8c6f18f431b865e8cc7019ca61465f8cbe18f416b465f87a6116431e8cf1082111ce214843508e64b0403b46578a461ff231ec81700c118e631385658a46150c2b645138806101490342ed877e0b5c1df8eb506e20bb422c805306165524279437f8a3215b2176c3bf16fa3ad422c82ed175a15945d28513039e0bf41bf441b91be0efa17eccbf0836101c6b986390b72505c702922705f9159647483be89df022c1778797113613ba176c8e7077d0b5e47382d683b32c440ec40fd8aca1f9418582ed01fa214c05645b18fca0c2c04585b110fe03f20f4c82f1ae632fc0f446378e36102a1c7c325071e11c231ac2dd07bd0a1604091dd12260a1490346318cb6275a0b5c6a7028a05ac2f4462d8d3a466c296462b8dea1e2a314c06b00ce15c2313c5270a7201b22cfc52f0b3e4792312cbb5009a54d45954619838e215230bc7d907ad183e30f8f130899166e2d9859b29da503a174c30305d2220212fc0410702097a303c15d0a8e15aa2f9c5b30a861cea2e0c3c108ed16fe3e086088b7b41ac00645af8b7632b22d6c7d90616071c6bc905a8b4710a448c4595a5be16e490a437786ee0e7a2c8c31303de073c7d592a9252202d4ad383370852263463b8c988b1f07fc3ec830b05aa013459582ed04f113ae9a19529265d0dd6185837509d5162e3ec8b2b10fa0bbc17483dc8b0f04b484887c10aaa22749608fcd0b0e110c22088551cde18242c8887a8b0f1f047e68eed0aaa04c41ef815323d1155625a876a8a9b15542a6458187363d5405984bd0bf210cc44f83b482d705ac4ed454d8a9a01b22a4c30b1fb22caa290c5490a4200322bfc8cf119a153465f43d187a20f340a2873289d315b4a16809c8407051c0b0c14502c107e626a849d1b0d026e04d84e91e29026e10181f9105a026a2a8ceb51232014a236c3bb08fa062c09b445f88b2067c20e84591eca2e041c88b4728820dc42368bcb0cd6117c1fa446d883a2e041c88b47288211642368bd71eca15fc2a8862f0f520fd42c388b70dea3b6c5ec89e913da4b9c67b89f3138e329c5e690a303c6160434e8e091c3a17a480c82a10ea5161e20e944107ea14b42c0c3f516322f622a8c5c3179a19842a883f48aff132444f802d19fa2f3a0cfc89f179d015e446819e805f015c017448b911e122a121c7a1048515f62e28e9084e7189c139405f964a017a1ecc06707b115d633c87188ae319e4372456f8cf21b7a2a5c6790a95027634c809c8adb1a4404e456b8d2a0272070c0e1013905560aa809c8acf1a2404e455f8d8a02722aec6c901391556366809c8a9f1a3404e415182a202720abc157013905760ae809c8a7b14f404e454d8d9602722a4c70f0139151e383809c8a871c1404e45418e06027229cc6c3013914b6360809c8a4f1afc04e45258d7a0272291c54701391486386809c8a3f14e404e451d8a92027228cc5410139067e447819e805f157c01740018d4a0002121c0030485061e1c181868a2b1ee48af4235875e08d2152c2a5077109ce2e48272891b0b0c57a4125891a0492119c7d920b106a63df8232820b0e5c082401f803e06a2289c38b19d9143e29085268a13250c47a44ff8f7e337a056c7d30159008e01188b089db19ac769418f8f96063a1aaca6706a913a6332865689bf0ebc94144db8cba3cc2268c66124a1131634f8e2485f701ac17d40d781ae0eda25dc823235912de8d883c6895b1ebc1dc449baa9a0ee2248d46506f90d961b283a8891f4efc187448399120ee2238c93d07ad11b644e845888c71a4c04e44618d36027222fc41d0fca3bd402481c50b7628a4006859f0b3a21ec7d38d4f0e6a20646d7445d972e0ee41c58bde804b009499b41a5804a0692111c02504450186012806088b300946294053804a014a02ac02500a907b601281ec8013009400442d1804a0b42229c02526e111460129210889f00947f9444d804a)) (q (ReplayFast.packedGroup 6 0x114c02b819f078e0ea41fb80d706fa0b9c33e889f1a120e8403b8315085a182c1c3874110320ecc21385c314ba3de401e89e907ae155c33d43f7833e0c3a1f4ca0919ee27d4ab2875e833f015c2cb819f11d6227c25b43d59a1e22d20cfc45300ae0f541f480d71a12145c8e288eb17aa2f5c5d98b8108be1d049558a3b1ef2170c0cf43e98b2e23ac5e640d79032035a186cd5d1e7a27d2163c8a51e3a28ec34e8d5d2176235214fc5c50d4e4d620d2c8071ae61d6c3ac81670c99015e229805708460b1c40c81a501af233406b852c834b0efc68483a10626005440c859707520f1c1be82e7070e1d048e280770c160fa40d283d70cf61714083894111260fdc1868bb7053e27bc4d68a5d132e08bc20683cd0aae29840a480f7206626044a945838a8e32da2abc8b70dea18ac46e83b7108616ec3f2887a858f0c3c02bc45300ae0f5415f855701af342440c91c519ba23341638e8901ae38222abc45300ae145c15f88b707aa342400a88190b2e23ac5e68bd517362f5c5c085c50e820c4c13589f51796266c2dd91c51d9632645b287e515324bbc7048b632a11145e22983d505cf206442687ff058f2c641638b30857f14b42a082e6856b18ec2ab41c3a4c62e3202bc4530b0a20646848057238a33744668e891c1214b415a80d7857e4a6c40185830a95015e22985851a1219f490e8ecb002a165c4758a270c162a045e68bd5179e12dc5cd8b8100ae561c33c405788a6206442687ff050219ec02b88a50f321ed443d85bb01ad015e2e18a3b147233dc6ae89ab13ea31dc6a181c31fba0f3428b83ed00ad19f68e284528cf714b458c46798b2e23ac5138bcd17aa2f3c25b8b9b17ae0c6c2e18d090f3a27d400a8e3e8ba70ea41d985c307f2174a33bc743003d19d600f83368ce7282467b89f52aca330a337c01f0d723ffa31cc5470019182e45c8a7a850717142528282852f0a5c0e545d39c6e0e7a2cbc58508a64b9c20e458587aa0c3a144c3170511144658e861c82c713240b144918b2e152a074c4c901d1116609f826487c3146404e805380a605743fa438b8716117a1eac8eb17b10f4e1da85fa851b0a3403643bd8a7a02021bcc8df114a2e5c1c88b5c86ef073c33085e086cb10fc0e78a850cc243842f0830910b651ea1a8c03316162a12182cb5704960e4473985ec85fb0efc03b81ed24750bb628889fa85cf233446882c30ada15ac659958a8537148c2b6417d8b663bec65d829702fa10142cc91230e7509de00b8efb197601a42a54275802e022c8ce829a83cf01b498f8343075a079a11bc5270c4e4b7c184881d047a11f20c0c27504ee1f94026417fa59e0202088c3db09d20d22070c05f18e10186200837923660b74006815d07bd014e0ab866d1df6038200ac061002a060422c866f060900560bf801503020ecc18282ed07420c4c088837700a611641b881cf176a345448c83b705fa004411b869d0c4e14e429282bf056a0d9431185c305ce483c187880318f250041f0903f06f90b9e24a903f085d08de0c08459060a0dc402983771a2a073c0bf891905fa0ee41d082e7258201dc0108a1513d22714a0b8111176a0edc38d80150766218c08982ed049e0ef453291df05aa0e1c3cc849109a6359c3a082d906a22a4c187866d098208dc30f86230e720ea42a38601290a032a11bc2370dfe184a1dec18108b20c141b8805306ee34540e7817f12320bf41dc83a105ce4b0403b802114b6505c008842902222ed442182ef11ba003437481ab0e72430c39d84630c3e0b444369401077a0f843b5837c877b210c0c08459060a0dc402983771a2a073c0bf891905fa0ee41d082e7258201dc0108a15002204445da83b7002a0ecc1768313077a0e1c4268060877b134c32283510f0d0b9e29393490be60b720bfc18108b20c140bf83b9013e01820bfc18102fe01dc1738305030204441bb805308b20dc468a891907aa0ef416e42e7917a0db20bfc181002a0ecc22c805302220bb41d0830511661bd42e5802113d2285452d843511c623741e988431aaa29948ef82d5076e0e1c3cc849109a61d043c183510c29005631c805308b20c1418582ed030204441bb837100c2027c00883b911360e1c33981cf1a2a246432a83e7002a12441d388810b7216cc96080750a821ce43138539143101d61db879f0e820e8403b8021142a2a4c4cd84290c060c4c1e481130b0a174c4d689af1362282c4a089f914aa38042e283a902fe01d4424860a82ff174430181130cea05fc0c986fb001a0b9c400853320fe1a0c34e8faa82ff05fc2da924b12a203da33ac147028a19ec2fa88c910220b822e9c3a100ee008450a8a9313360f2420694f5028e0a0430588011092152c2da847f12a205fc07b924a8b0b174c0a48d92874f195448c8d1506161fd44278cbd0e16110c2c2861d242a4d2440680ff10da09da00ac6551232073c44d830b0fb20b541d39095134a1fd465e8b630b0a1874236801509e119ce0c08459060a0184337c09f06d919b628e87fc8ccf20440fe875a874f1f641d3465785fa246231ed27b029918e60298459060a044407e8376877b4a6c1874305830210441de830507a50a4e1bc8519251202742b681ad05250ef60c088ed0779153e147946305ba153ca7746378a460b72182c11108b20ddc0298cd50609182e76687810efe) (ReplayFast.packedGroup 6 0x123c72684a3056a303c1638a3b100e2824a1940fd874a0252053c00716ea001c22f809f014e30cc5ff8b9117862d5c3db863f03f60c544528caf1c95029e003845f009600f46198bff17222eac5ab87b70b8a18fc21f8ab9057e16ec31f80c1007a101c6ed88a50d3a28eca878cf704f635cc2f68217039a053c24a906b08f2003443a859d0a55027e04f803d014e03f4178412f807a348c17840fda60a07aa053c40b014e03f4187840b014e23a461480fd807a001c66e8b191a1632fa053c09f03d6102c01e8751007a102c69180a7013e001c07e82c1071e22dc4748c2516de2ef4ab58bf903f61714097889b184e1d0449b8a07131a4bcc81d412f862a0e3c47488b9184a2dbc5fc87b703f610e451d8a0919ee3574444910713ea0cdc7e18fdd14561d0c011861b003d029e135809f007a102c69188190ea223a45de80a7171503f617f840a814f0c54003838f012e23a445c8c2516de30247838bf90f6e07ec21c82c7147612142528d5d220e3f0c33a409f807a027c2054007807a001c678803d0d0e001c41487d922e20c2c0978d7b0e39001e34381a5238a1a1c0d28d09014e0624607819f0dea172c0c48687007a06942c480a7000e052c226921d002a2f0c5d580fd16ad052e0a5803c834b09ac0c4c24b0312107434386890855062601e8713007a1a1c691868910324c14003824b0616029c04b819f07ee070c4ac950f034a1f946bd8e9f0ade062434641c3916e005490e845b0d25067e17f8686800f092c01e8687014e0e8c16482df03864f241828e5b086216247f581db05fe0fdc5ff84c7186230345e08beb0dea105c5c884c5062a001c0cf4417882e00f2263c2c90496070c3438305014e00f4218858905fe2ffc1fb81db1fd6396c1d184c71866001c5f68417057d131e0e180a7098e303a20bc4171b01131e164824b03861a1c182803d0862162417f8bff1fd6396c6f58bec898b2ffc1fb8e5b17220c540cf85a3247110c612581c303d50c1601e83a306161f34182442b91d2309a182c03d060a32fc417956f11990c16215803c85ff1a4401e41c38d0e0b7c01e8819038615fa16fc03d0746101c21f8d3e838722dc12580a70d0e107404b889d007a4c1416482df09f223a40e18bf885bf22dc12580a70d0e107404b8819113a00f498282c907460c2c16f8e9f22e20e4c23a8cbf0b6e070c5f042df8fca23a45f342c9807a348c343426b83d6092e01e8687013f027c187414b839e195c0ff40fd886a01ca06dc8b701b5039e1be83a9085e517206dc6f50591029e01e86870616052c07388290fb2328c8b880db025e03f444d80a6825f20a474f8fa481b700f43ec8ca310520b5406d812e8297136401e40e7849600f40738f57029607aa125c03d07ca039e0a5824b01ce07aa0e1cfeb0385092e073830e81fb227c07e41e9914a077e44f801481cf1a1c44d814b01ce07a416f803d013e077c76741e9807a07a42bf41df913e06920e1c8e9184a17145c58c2717ce55ac5de8741190646ec4998331098d069645b88e9184a2e2c6138be7174a1d0413540e78d0e226c0a5824b05be029c418803d06161f946bd8cbf01ce153446840a7807a0c2c3f28d7b197e164c59588d5014e0bbc79740e78d0e092c16f87e509f2052c21882ff17fe226c0a58687113e171445b8e5b049e00540d281c301ce30945a981df0cf9039e3ce8c271752039c5aa41a5802a171445b8e5b007a229451d8a0913ea077c90e854905820c640d242ff8d0e092c18782df807a0c2c3f28d7b05bd092e0a5843105fe0c14187889f17fe226c7f58015114a28ec5048cf7007a15fc403824a860b0bfc0a5889b061e227c18242ff807a1a1c40c857f11361a1c01e809f1032052c185830507460bfc2038ecf0582171445b8feb086219ec33c88e9177a2f9c6558c82860b3b3c7f58431002a229451d8cf7116e171418289f503be13cc5c584c517050c16ac1867b0e8219e20a5c03d0d0e0c14691814a860b00f40e781e90776195492b90e32629052e44f814a857f2e441828bec833f171445b8feb1cb611144fa8a3b0b2e22920a5c89b0d0e00f42c4841d061e3fac72d8445057e005445b88a51476282467b8bff0b8a052c4fa880703be067c296414b99ee00f42e289f503be4874a87869d0c5a17a4251814a825f00f4185827b165645c417785b9197e04bc98a46959a6e0032124c1c7088e11ea073c0c10626274c44982491a0a352c4cb86ad0d6217b493f81fd0c9a0074073811a8d2723a461244f3916e005427985c5062609ac0a58db28d2315fc4188d730a9a36b2346c03d080e1a2e16e8478860b128c1824689807a213440c8a648d0f102c01e87130d070bc4187467d8b8a1a7c1244679984a2fec33c8b528cf7309c5fe8b550cf31a7c6ed42f185e2102a0e4c3b10392034c09e460b896a05522a7c39121a10f662a7852307b1165ea558b908aaf14842ab45858d3a15aa2abc29b0ad60574006424b98662fb41258a768a5b2e7c5d38b7d16862e740608a768a2f15b42b58b1d2709117ea798470885b065c3c490b0884705ec35c441d8e2600f21fbc5c51e010bc6473803d0e26310a173c0f122c1067e44783130eb23f1c5c240d799e200f2039cd331c51015e67b8057203201ca052c2f10eb500f601e841c80af171467b89f30bd6029486e403d8b2e))) (q (q (ReplayFast.packedGroup 6 0x5d42f64059800e00441c3874107720ecc2e183f500b224dc50389db131a07a40c4883d102206120c4c3fd0d6a030c880418580221d0449b89db131a07a4503883d0312230c0c241e9817640644628334831300443a08937140e20f401188c1241d016600380110e820ee41e4831506260c5c18c8077077e10fc0c4849d051207a402c881107f607f441e9115142229444cb93e5119107a600884a5093a112c00f81e907fa1ad410bc9e513be265c528833b0eae23220f4c44b003e4e720c4c5c303120e7c01989190d3a45741eb41898b86030484381759bbe27844038c9f176a1d740fd83d680bb017412089d90c9616ac24c84cd0a05010e0218007042d010e003804303d5014e0ab8dc900a5011e2a095088087027c000804702ea237c0038feb17e6359431d83f503d2001c62087410c762ab438d8a3b148228246ae80e9138e190c6f285c50b92171c0fd81f503fa1504325892503122d7402192150b4a14320c4c0070b8a2ab406086052406158c21141759fd6076c46f800727be2fcc6b28c41182a1d0407489e9142a377446b933c81d3004433940478002027c02380e911be001c00885bb18821e743a083f52a22025407e854116c60eec5d885c506062dec18986f11cd63472074c8df000e011c04f80e906e211741c78d150066299c5da40e98022001c0008c410e821e7460a93df0936011c04f92ab1476290451c8a09151627d46538d43062654cc5d8812f01d2064c37f87f507ea43540e78033074a35540728de70d3a02d415240e9862605d412780e9005905d60038741155a2dec19e83d4808f13e404f80010e3605d444f801509f2237c0038011155a2d746208bb10c7e03043ce874125d60c4c51d8a4303123f045048cf71aba2a2c5418d4b0b8e480c3c981fb03fa196c4928047120a112c32695210be1069632885bb2a121cfc9218b6282eb237c003801107f22ab45ae93df188230541c880c10f3a1d0495581892b4a28ec5208a3914860c5c18c8cf7194e350c6a594952a6638dc24e88b505121c5c4b3892711d6011c0ba811e81cf0c2c1d1824903021fd411c8694815b09243fa400191360002017c00708a10006003802f07520e841be83b9034a0ecc0008623076e227400a830f109a02b46aa80e6815b001c1d483b30c460edc2e183b9015a039e47284b6815b001c1eb81fb109a0efc18985bb0f960ea41dc83c9006654440ea8ea3211221ec34e86e9060615c44038a670306003c0388077245e091495882dd239d01c61f88ae9086a2644245400f802224dc503898d25e61d7a000c007005e0ecc1d083b9034a02b400083b7085e227400a83bf0626039c1eb8167000e1f341d08313109a0ee40e7830b077624640ff9089134a11cc44182dd00e2169403b803f0042266c4e283590a0a0884264800e81cf001c21783b70752170c1be83b90f72469407387450e8609ec00f880f0e22014213dc1fb10220fec72440e7800e00441db837d0f720ea42e183b90a2a1d3446380e684d7001c1fa41598d3a0562000c0ad005e0e841be81a5113a09ac00a800107ad09ae003884d04af35541fa4001800e0efc1d983a907720f24000816791ca0f1a000c00703f60c4c2dd866b0f9613e44268113006654440ea8ea321121a74374840f05e615c40b3826b0e8a1d0c3f580050e5e24944e88961008a00044b989e904ae0f0c76d40018b8633dc4f9802100a2000470e426b8022170c97491eb241d02b6187802f800e085c44d8007005e237c24d402f9136237c0038011013e092c0d28113182a30e49ef889d17620c4c0568bf31aca1ed415a8f1d147629045048cf71aba441c4fa89c70bda1d0c06180bb005e007c0fe9113055e1d82056c007007a027c125889d176221340d2811309f21f2c2dd80ad000e00441898c39155a120c5bd833d114a28ec5208d5d13ea25d451587eb124a011413082f31105092e44e8014815b001c01684e5015a0fd20d2c89b0349070e00890c6834b001c44e801503860ee41be83a107520e7c1d983bf1c720f1c187884d034a0f5c18587cd14ca35544418dc9085e16cc0e6821b1b1601da10dc4050d1506960038313077207ec81a81a5076e1a940ea41c3800e070c10bc8df1809070e00381c303d7237c61c41c3813e227401e884d11be070a0eac84d0f9616ec75190891dc60c0c0368627039a53b42f986388387001c00a83f9176207541fa8d550385075600383f91aca2fcca4a891d0569070e0038b5d09062dec1bc8caf03a9057635a8022825f001c62340d782ba181c88d8626813f001c933403d800e4ffa008c011000f001c06b809e800f027c0038edd061e0bc404f8d09000f00f400383e5025e001e01e809f0e26001a0d2c6ed1c95001e341803d013e1c4c003419f8b660e4a053c23d08f1001e18782ff000e029c5ba41898c7e03046d940a7814e30ca0a5c2dd001a071c23b40a7813e471404f803d014e052c0e7834b002a22dc90e8bff17222f0c2e28435033e187c24795110436062437488431cb648e20cfc1fb0b8a1edc45b8439147633dc6ae8a8b1ef20a0c7e18677066d062601e81cf006616ec3e5821b1c1209ec816414b869600545ff8b9116ae075431f8d5d147610e2053c00716ea30cc04f91c50f6e027c01e80a7039e001c5ff8b9117562f0c1c781fb074a495c019804f17da) (ReplayFast.packedGroup 6 0xf7423382dd0882060413780130499039e008833518ce2322061c00700220ea41d080c10e820ee449b8bb713b623142f740bb866e33d43af4023800e004400e85bb0086000400d861f06fa0e1c3a083a907420ee401184950bb217944fa8937142a26344728337078e07ec1eb8d5502c6038a011c007003a000400d804306fa0e1c1d483a1004601141eb83f5014b06145da404580221d040fd903b21d2281c2ed89368047001c00e80430002006c30f837d070e0ea41d083f9073e030487483d707ea00442dd8741176a35544038843215a339c2e284c90a82038c30e87350e7a36ec0d1889f2b550076003804300020e1c1be801b003a1e841eb879907420c4c1df85bb0c3e009444f80490b3e095a00ec00707420c6418b84f9070e1d041d483c9003a12743258925004602ec089804507ea0c4c1df831500ee10fc48c8a8507ae0bcc0fd80a481770fe4023c313005f227c1df4023800e0c5c18c83c9075212743258925051226242f28313077e13e41dc8863100e20443ab802307fa0cec4c9897511ca0f1c5da83d7212e01140898025913e0fe200ec007074222441c3874107520ee400e80250eb2283c68285ef11ca1a741e38033008e0fe2012c3a107520e1c3a0801d1122201c012802f00a300cc5da869d07ae17bc0fd8a0c804b001c18983bf11220ea41dc83f9008e17bc4f08c9f0eba239405d83c6803b00440038313077e187c1dc83c910c602d406180c10bc60cbc196839f0eba464c5088a511242232447288071022203c1fa82e1176a43844c383d7007e425a00dc04306fa00041c3874107520e8400d83b7085e1e7c00e8025002a04e4008933a804b001c1c3879f0e820ee41e4871b10c600942e485c700a2039c0fa865b01d207f40ba86b3089503a61fe86b522dd039e7de8cc281770c3c40381ef03f6039c1eb4051800e0044431871b07920ee401285c50b860ecc2a085c70b921e7c3a080c10bbe0e7c168889f077e01443ac83f5193e48540e78a530b661ce4464862707ce0fc4184868b00ed014600880c10186204440782e1003e253c545822d133626641ac819d01ed0096008879f0e8203a4ad68189126e42b40e189c5142a1acc503881101762a4c66181f500b900763cf87410752007444883290656340a00ec0070f3e1d041d4889106260efc18a8077077200748d28cc51a060f5c403830f03de23941e3843f1232039a00ec00706260efc1d483b9016a03041cf80252456432c1d9401b8002010c1c383a907420df400d8015003a014409cc5c300b3227c1d94051800e004400a83710e820ea41d083b9126e281c02c866700a1016600380110e8224dc4c683b90f420f5c02c81c30eaa239419c83c707ce0fc41858475087e01da02cc011016a03041cf866b009200b444f813909920ecc072864480a3001c00883b907521d0449b89db00a2281c4fa8a1512e600541a584f90742218c02c85eb0d3a00941b8874100660e7c1c683d70fca2ed46aa830b100e210c3ad8ed71c810166003874107720f2406180c101760cc4170875d124e261c4d38023008a23941cc9431044a0be412d401d800e16ec1c3874107520ee44488315062e0c64194832b064e00743cc87a107ae05744088e1103d2125402c83c707120e7c335889f09da0d7202cc2a10c4e0f5c03b8d550c0e01620f4c0111ad9057600383870f420f5c3a083b902ba201c5da83f482bb00440ae8a5111921ad40118e1082bb282c4ef875f02ba17aa00ec007062a01dc195832906320c5c448874107520ee4681801d0046204441e8a0f1a0a17ac71380250d3a00cc303839f071a0f5c07ecd5500b31fd4187401d800e00441e4874111220ca41958d03093a0a244e784a5062a01dc1dc86b50bd6276c4f08cc91372327c660880707ea2ed421f83d7113e0e341d9839f2a6654440198a850a6a1ba4184867f0c4d006e00380110002010c1be83870e820ea41d083b900b2006c40883fb03fa0ccc4c9898d1322327c49b8a510ebe1774464401b800e01640218001070e0df41d4801b0f420f5c27c874107420ee438d83f511ca2ed40c2839f003a07a42e2854101f907a600880c1126e070c4c687551c950076003801107520e7c06083b907920ecc2e189f5126e06244ab89e913b60144170801d12ca174ca82418586160eec13f40fdaa12189c40e830e80b3001c0218001070e0df41d4801b0f420f5c3cc874107420ee44488315062601dc1df83f5176a0c2c21f83a304fe401423a847b073e01ac1f381b701822cb401f8827023e1ad44ab80591aba468a02cc00700220c5c18c802306260efc18a807711220f5c27c8bb5061610fc1d18807150a401423d83e9073e154c0db89570182007408f401b800e0e1c1d0837d0772016407e83f5030a006c40883fb03fa0ccc67a8cc0830b001c00886510b760ee41fe86b50186062419a85c51322150452895090e7a23243138807061e0c2411e401b800e004432886030b7613e43a083b9079206142e285412a22542439e839f0d3a06dc06081751516006c4ab8a151326047c64f951305c200744df824282eb17243c98023048217c467f951281fb001c1be83a100b20e1c3a083b911220c4c18b8319077e0fd407e839f018205d40f480230c9a20441fd833b19ea20f20f4c01107fa1ad410b85ea808f1a74352804682eb)) (q (ReplayFast.packedGroup 6 0xe0038001014a03dc5f9801318821e743a08a9311ce2e5c1278157135604d452e899d147a038c6ac8e4116ba000c44f81ff06ee24645d883e7258210a495b8bc903323a520abc007002219243a08aad133628ec6ac8b5d113e07fc1bb891917620f9c960842906264adc5e4835901ca08b497680b5066a26344d48157126d04d600380110002029407b8bf3002631043ce87411526239c5cb8aad1aba26ac09a80e3134629146ac8b5d113e07fc1bb8bb107ce4b041898333179227d40fa81578d1e3a5209ac79d049e390409a800281c7001c6ae8001014a03dc5f9801318821e743a08a930c92239c5cb824f11b2055c6b38003113e2ec4189911f256e2d7407281ff1d564bb2001c0110b6a038c4b780031f5e0c4c1184157800e1df444f93631761038e00380111aba28243a0879d155a146c2da8a23051227d495987df03ea205466040a5800e004c62087410f3a2ab40008c1501c602949558a411472329c63b8d4318aa54cc6b38edb11ae236411085250c26183407288910b9a222c5d8800b0aca0e4a052c0070c6618bc5ae80a517e504e632485250a82430c8be889f0a2d04d600880070df6237421e804881c7001c264801318821d043ce8001182a372c32e85bb176a0294071880716ba1254319875919624aaa07bc1a525a22ed2063c65d1aaa521c3fa40bb86f601663fa887b10fa16cc011403191be001c00992b500022e5c6208b7b067a1d0420883f511d6239c0978059179200c405d8a1514764aac05e8bf3018e2ec49bd84fb24d902f60d292910d9e207418480bd047a416c3fa40bb800e2dec6208aad141235746a2903b0ac20b6c1898049913e2ec2018c00718821d045bd8c150062266c50a8a3b255602ec5d88313177d00c60038c151882239c02c8bc911d62dec55685d5141235746a2903b0ac20b6c4488313176210fc05d92ab148228e46538d43009200c446b947880b3001c5bd8059133628ec4db92ab176202ec44f8c1481eb069496880bc818f001c0278bf31c9a35645ae40bd8b7622fc0d240bb800e18bc3198bf316ba028ea88803306a24a441c9881d0612363202cc007155a28246ae8d4520763f0c530856107de2192024c7410bce0e740d34031800e30541898bb1092a2ab42ea84f90cba0d440d3804b16ba11fc24085290c663b6c27b8f3b0a4a0a6a009c00703d6001c1b68007007a000420883f5109a004c44e87cd061629946aa88831b92207446f889b0b66073410d8bf315ca30543da862f114a28e463b866328b5004e46f8007007a00045cb833d000e120c5bd841107ea0094027889b000e2fcc22b884d0baa305431784391476290451c8a091aba25d46a1917900622f2413892910092223c889833707ce02d402c80131b92055c8fd4059800e05dc317888d099e1d1455686f522c2028c3f589451366031c1ff8f4d05ea1422024c62f087228e46a18a4112ea28ec50482e30eba012440382a90026098427e8eda8063001c5f98c150c5e10e451c8d43148225d451d8d5d08ae218c5568775062a3f0c19b80b500621494024888d00b22d7433081cf06ee430c8708601026a151c92684c080b318bc26784ff1e9a38dc1658836809310e451d8a0905c61d742b080488063004431784391472350c6798a4112ea1bd42e587250146133c3b18737144a23747fb884a804b19743e585bb004a016494882c3057a220c42a81c7006101260038aad10c61c6c2ea8a3b148635746a5804910ca03d45d880bd0a4a02ec016864716b903d61898ceb02ee0cca074c6f51cc102ee0038525005a02ec5ae8e3300822412073c7cd100e03d442691de8187072c0064051aa4e2d8a024c007155a014402440bd8022001c5218d4b147627cc6ae80bb06760cdc0b6817311221a0408286f521ad02ee00380b5017a2d7433090e080b31f2c01285bb205a4a42028c17902f60cea024c2ed0d75011e2a3865e808b16cc021c1cd043500b61d281cf0cc24d042f981c5001900963e5865d0066521c0258855031e3a8c011c303001900762dd87cb10f5000600380010821006e44e818506210006003800106d9004e4268550801f001c1b6400180860ea400d800f002a00041db862300b1000600383f50026003c00d804307520e841be8001003a008c1eb401d801e005400e801a8047001c0088371070e1d041dc81fb0f420e341cf80950766170c49b8a07131a1d743ad85e511860ce2009c5bb001e005400d861f008600041d08013078e0fac1c483d7073e1f9444f8049005a0d742988f5909ba44c2009c0430742003c00a801b07520004009801d814a0092009c31500ee10fc19588910b760dc41be83870e820f5c3d0838d073e4ca4a8881cf18e60d5423b8051258212542b4801323b20c3a009c247217e32542498764801f001c00d804306fa0004007842f07ea00441d483b70c460ecc1c384450c3e1d041d08047008a0f5c48c81ff08520f9c186899b002602d4772818b066a07644c689370b8a1504288846080274bb486580e506b60efa007c0010036010c1be83870e820ea41d0801d00461e841eb826b176a004c40385d90eaa003a009c007008600041c3837d0f420f5c2dd801b0c3e1d041d483a107722ed418580a5100e0fe41cf80c1017607bc44f83bf018617142eb85410e6a1cf45338627038e0adc07383f100ee) (ReplayFast.packedGroup 6 0x1141874075913a00fa038c43f039e0ddc1d280dc80bb000c44d83b30b961bd400783a106fa07ac1e480010042266c44e83bf08423e341cf80e501e20ddc00d83d7004a031c02780710fd6134435486ab00da0a84120401b800607ac1d08021133610841cf800f0002006c032403f80060c3c001837d070e1d0416d805703d6238400783a1000200fc1eb80750766172c063807701ee0efc21f805d01564b8c053405d83d61d041eb83b30b96031c03b871b009e0d9402e40f78e820594461833280bb0ecc1db84d30b961bd40fd874103d60f241cf844d0082472c3e8824d098602dc4238a0713860c5c8c090451c020172055c65d0b7602aca43803322fa073402585750b3a37247388398818f0c54574899704dd01d6324807500ee00c405e837b00b2071c3858443014e1ce203ac3d706fa0e1c3a081eb07e2056c017403f80060e1c16d8057001e07ac000830b00ea0ecc37a803f00260e9c6e486d3039a1014063847d089a0e8c093841a807f015c00183b30b961bd41be8741001e0e840f583c9000201dc18a802107e2041c12d827b142a27e45038a4b131a26b4a998ccd03fa07d401f869d252205dc11c8231103a203c0a281490fe612245da837904820b641a983b6807f000c0f583a100ee00844f483b300ae003c00080c7007e0edc2d9860f09cd01d616d830b001e000432480750062039c16e80a50fea2e640538fa081cf022c427814c80eb000c000800f05b603dc1db830b070e015c1d0837d03d60f2403b83f1113e0efc0a0839f06ee0eecaa5891901ce0db4a0b8a6700e90506010899b00f608bc3a08a1515260c5488f82bb0bea174424c825b05362634779816281cf000c03b81eb074200844cd83bf1f1a03941f88001001e03dc324830b070e0df40e783770776430c48c846d06da1c246e4807480af000c02b830e80cb0c4c3e6830b03d6008421a899b06b20d6c64e822101ca0e7c1ba866106ee552c40692ec80af0004007852500060e841be81eb00ae0ee42b283b300ee00844b989e9007e0e1c0ea83b700ca039c1eb81fb15d2264c64f875b1f9645e44468745092a050433085f882830edc1d9839f089a01042678e3704ba098405b82cb0011039e426800303d60e84010899b001e00043e6889d1dc60efc210814080cb21341be81eb100e039c3ff83d705022ba44c689a929ea10d444e83be807f000c0f583a100ee008450a89e907e20c541d9800f06fa00043a08065157a0f5c063803f076e2074269933d0f06235c110810b077e341c0a0c663073d0196001837d0e8207ac1d08077004228541d9953312e60c544708457079200042ea8807101e00fc1eb81fb15d201944c9898d193e26a412d903b0b9a173c0f0814113761c5c25382251c0d05060f583a100ee0fc439b85f502820b420f0cae9131a26a40fd880f102200844b981630e6609044c394f510e20be40f0403f80060df43a081eb0742008450a83b32a6627a44e2899b062a003c1e480010616031c1db84d3267a1e0c42188d911ae088444085a502160efc7c68d07111603941cf84990cc235fc01f850682170c2c1d18393150a06041b784750492042c95243cd887e0f721e1c5250c0e159442c800d05ba2b42022c84d06161f345328883008a37221dcc52502ad029e94883090806029a1d3c0030766172c1be8741001e0004009830b176a0e7c22683b72396049c42183bf087e02921ccc65d22fa16ec055948700663cec0e687f50096136ca074057913604e2008c01100ad0bf600882fc86f300441e8416b802205aa003c0070c5101d6008807486e7001c1bc436d800e0e9a1aec0070ae102a600880a880570044015419b8022066a093c011024d01560088054811b001c04643518022280a19ec01109090cee0038dca854b001c1524339802247b219bc0110ea50cce00886f0820f00440834331800e0dca197c0111f5d0cb600886a08657004432241e38022078a194c0070af90c9e00895ac8633001c6b24311800e4f7a186c00720090c160038d68822f004408b42ff800e190a17ac00709590bc6008920e834300440d042ed80222142171c00709350b7e008842685b7001c20842d180221032164c00728f10b1e0038ae48587001ca4a42c180224ba215fc0110fcd0af60038482856f00448dd42af80222a0a154c01122150a7600890dc85370044856427f802224ca13dc011128109be008889284b7004449b4257802227d2126c01119ad090e0038aac847300443404231802219fa10bc01111b907be0038bb083d7001c1dc41e9800e2e5a0ecc00716b9072e0038c048387001c62541a7800e31020d1c007185d06760038bf2831f001c60a4189800e10920c2c011079905ee0038c3882ef00444644175800e2dea0b9c0071791058e408829c82bb2ed496880c682af014c0ab86370139000e003800303d5055e09a80532501000e003800306d904d62af881b07c1038e02983df04ce0b74290852308c10296440814d0b720a549d040498c5e139a018c6491b921b4c0e6840500a21ce2001c8df0005004e0ff83772581000e0038031002600045cb8c4108220fd409780a50c9203dc5f98003142a28746538d5d134629046ac8b5d113e07fc48c8bb107ce10a418992b7066a039405a92ec8007001c0008013014a04e4620879d00062124720822f0091)))) (q (q (q (ReplayFast.packedGroup 6 0x3e61eb804f02e239341df40cb875207ac1cf84452205011e001800f005a0e8407b83b703d600844f4899b062a0e1c07c83b30dea172c26984e70c2a187c0a0844d01ca1b4c0e78839024e1f6402392ed0aaa032a093c3d7009e04ec1d28171077d03e60078003005a03e418781058da620e494887f521b216cca48800c81f319242fc901d1ab612f42a58127061d03de3eb826b007f02dc187401f805a000c082869d01f2237c0f481a702e6067418a87a904d605640c7803f03961714017863b056e28ec3a3874919ee357409785e90bd6205c3fa849f05aa007c7e18174807f000c007802d020a03e446f81e904d64a4418486d3107205cc0ce81a7007e1f64027817501ee0f9c0b481d91ab228e463b89b703de04bc18487f5047a43640cf847882d3073c726847903de1154a2487670b2103de3ec81750baa05cc0a481d91ab228e463b80f682930c5412181131c9a07bc4db899b1aba26ac1978a61066a3a540f8814903a2432201fc64925220c243698839016e221443e8e9f165600fc3988e9705de013444f847b2b4e09e41e0403fa52200fc1058555110a3a7c3f487231b1e18720b3c0b7025d041601680f9020a059646f815b834e063c0ce81598f5218bc04c84e68283113430785b30aea430a082c26b013e115c07c802d001e1c6c00188df0486069c0b9819d0282072c2e2802f0c7628ec51c8a4319ee357463b8d4b025e0a7c05b87d9009e05d44db81ef1c9a076406080270082041424f842d0a9d050632485f9203a356c25e854b025e049e0068817293903e6135800f00061f5c05b803c81af19442dd91270e6a07345b18839060616ba016c00f000600b407c81eb024e035c0b3412781f2000c016826b014e0c3a07cc003005a003c07c826b01af049c22180d6824f1f0442a8127039a0502093c7c110aa049c0a0c83910f621f42dc8aa4824f14e420285f30b79047e17292c103fd03e6016826b000600f4053c7c10f4e205c84a8a871f9900b613580f9005a003c00180a7061d03e607c826a823316ec1ab410f887e073c1d290bf268204cc23b824703162c4207cc02d0006003c01e80a7902e16c416e80a70fea181c29383d90c4d03762a081cf242a195439c85b90b66189c96082dd21bd00be3d4863b114900b6016800f01ba01dc135802f061e0ea41d985c303d60e8401089e90006043c1db8623070e134c30880e50f161ba42678a151336255c1f8831511b6235c07c839f075a278c34e8739036e071c0488617016d03e61d483b70c46170c1e480f9077e326444583d70e8e125c3ec891905e202dc0d5858481f3073c269862303d60e9402d83d71bce1eb405a87851ffe08840ac839306dd016e3ec830b049202da017c30f075215043018003074201dc08783b703d6008450a899b12ae0fc418a838707921d2c4318817028200bc093839f01820cd44c68995132226a46828a5105a253d409f82810ad61ffc34e8627108644042f88177054222342e3849f00b6204c0b48a1f023e04644a682ed0a023b3407c41278006205c1c3889f024e0efa017c435005d0506001881703d60e84010899b062a0e1c222889f077e10d4093cc9907ae1f648ef83bb06d9043e083830e81bb00b400780dd021e076c38d88df048607a40d381cb033a063c188817306761ea44528a3b148228e467b8d5d13563de44e38d4321463f743a387490f16236c09383ed0d72007c15241279fba0c541218a610cde0a8c0c2410f801e09ac00188df025e041e3eb85bb102e02dc2d781c70a8e0c24313873a81bb09ac06e803c81871504a8480c30a7220e206ec003001e205c061802d11be069c0e5819d02e61ea431d88a5147231dc06e817501ef26dc44f81ee81bb1f64063c8170f664172061c5412a1216bc1848626805b00b413540478fb239ea016c00f0a4a000c04d8139018600b403b81eb07420e1c1db83b30042134c4e2804707ae1eb418788170aca031c86188d30a8e555a063c81707ae026c1db8525073e113482a84950bfe1dc48288ac90b0615aa023c047061d00b6001800f018604e4292809b0e36218c46f824303d2069c0ce818f02e60cec3d4862f114a28ec5208a391aba271c63b812f008e05d402789b71f8607bc01681d900821f446f790550a161bf42ac81c10b55030e29281570186026c0278139072a031c2928607001a0c0c021802d087e20e406e85b9097a0ba487e85fe81bb4b0403682870755031e29285b30a8653b42b688390a3e166a061c30b05ca4b042c58839039a17cc10d40478fb20b9429280b7008e08ca05bc81700b102c63d38ac91fa5029e02982650ffe1ff416b866d052a148c20280c280eb014c23085230c69006e00d8394808b1574036403f8c9e3c9ca03401b8fb2205c82e8e7b0aaa12f4119815328f5000e01f8003001e0df4000807504d6029c0228003113a0efc00d889b0765029e1eb80250f720eda03ac03f0006003c1be8001070e1e7c3d083b707ae09ac02ec15d061d00fe01f826a80af09c4158403f8006003c38d83a106fa000422b82db00ae00fc44d805d00ee01d41df804507ae009402780a7039e0ddc047806706120bec82d88550cd20532053c3b703f60c4c1d985cb0dea0f241cf844d008203bc03980b701b634d4813843d0fd6043a047d291039e0ddc960806d09a202c4047404580ee) (ReplayFast.packedGroup 6 0x73483580f9001a21dca7686e90b3a16fc44e81bf07ba10a400f83a1073e0ecc1df85cb062601ca00fc01f11be07a418981ee811b00fc0018011025a004c007802d0036113444e806500e30f5c1cf8077076616341df4065a43a113402fc8df00870b1c00f403f800600440968013001e00b400d844d10aa42443e0889d061608cc44186d3039a16cc0068575008608ec39c921d0c1204942ff8a690852007c013c3a100ee0ecc03283be803f237c0c781d91dbe07ba00dc8550f82156c0a18f408027226c008c26b004e0e1c1d083c903d6007c1e5802d001e000c02f83b30dea172c00983a90d4a006c1db84d30c461e2c32c8d8713d227b4060849713e6329c1cf8231023e14cc1eb87ad03c60c3c008881703261fd43fe401b83d60ea435283b30dea0e843eb801b073e448418789db102e02dc4dc8bb5038e0a7409f803e803754440e7811f003606b4187803f88861f5c40b8265090e1dcc25c84af09dd006e3eb803e802700b4013805f0766172c37a8387003e003c38d800310c6026c1db84d300260e7c22684e713d227b44f98975138e329c00d81930b5a110c1eb87ad00824154047830f092a02e440b8771069a1164098401b81360edc1c383b30026113427389ed138e0e7c26985cb00360f5c3d6812920aa0efc1878495087e205c08287710ca604c2009c09b00260234027807080bf003c0138387074207ac00f802d0e36000c4318089076e033c1d486a501ae0e7c22280c11c4e276c4f089e5199226e44ba89c712b60c3c40b918d00be2d8c0c981c70b5a110c093873b07ae001c3d68041023603940da813f029e0a74342806d0df214cc902808f23b21324249810880bf26e42e283c903d6205c05b81050fea1f642bd805702fa017c3fe83d7080a35d4299854501220efc34280a1032a0c4c15f40d7861e205c8c681dd0886045a067c003001e007c01380f7019e0c3a013c02704d5033e32488170fea087c59285a9240e0b34067408f9156010411482cf0f09009e04f802d01ae009c0b24071838e01c41bb8207011d006e172801b06164b040a086d3039a4d4408c414185ca20e403682110b1d046618587d905ca003411985b31d6653b2046c66100e2004c0e78377009e4b04047906b105a0c2431e800c804f035c22b801f005a003c38d80030e9602340c985ad088603dc08b88df03b2090c0d3819d02ea072c6ac80c10f52171451d8a431bb6009c6ae8d4b0d4e125c82681190121049e22181c70b722e64960805f08ee51ec1e041178e16071c32a8103242a1ce40da85b903060d7207bc70b038e19242f087391616416a046c0d708ae007c016800f0e36000c3a588df0486069c0ce808d03961714017863b1476290c67b8d5d1a960a7c07b81d90182009c24b811702ea0244020904d0a9e065c08cc1bd02920a244b341178fb2059a07bc1dd025e022c082408d8c061c6c046851301ee04ba082c7f5001a0b7418180431072029207cc47d08f210fc1e040f78c92205c02880b7020a1fd48c6873510f2053206bc00f003e0f2c01680030b761f5c04d88df0486069c0e58089031e0b8c37a812f102e02dc5da82b9032605d442187ab114a28ec5208a3919ee329c8429081073a1324008850f0d3a125401982c28113011c3eb80d7011203dc025809501964b04235956e81ef035c328809b0fae16ec297878f09c60d7400683030085032ea8881cf20d62d8a044c0d70ca2026c172830b1aaa0d740e6927b0085007e13580f700ee07ac1d0802113d2266c18a8387003e00b40078003038e02241db80cb07661bd42e584d30c56139c30a83a90c3e113407285e1024e0c2c23682328197071c0f5802113360c541c3870b022e032c32a9215020603e439c85b9061611b41ae41178e16071c1c38649113e178439c83bf0da605c411983d68113071c03b81eb074200844cd83f1062a0e1c04480030136011c1d483b30d4a278c1cf80332a22046400381b103660f5c0b883bf074a379c23b818d031103de13580f7013d011e0e385bb008d03de00f800f038e115c0c98089005a1c6c001874b01ee0c540a088df0486069c0e585c5022e06743d48159005e18ec15b818f14761d243858cf7025e0a7c40b814903b2195408187390c3a001c58e84e109e105260178a431a9628ec6ae80c1004e392c19a849f05560b84250896512da06f40488200822f050446f81cb0b8a069c12181c70b76011c0c782e30dea045c34e812f102e2ed415c817510861eac0c395a51bb607bc05a81d902020e946f34117862a05241f683ef038e16ec023818f034e0b8c08b81cb048600cc893873b007a07640d988170182088c0ba87ab2b4a22943518a3b147209046ae89f31a86273482687c30de614d20a4c1c70b76011c171818f0396069c12181490d3a04bc7ff89e3102e02d40ec8bb5057219aca888175108606c40c38137074a07ba0a4c1c70b76011c0c787d7039600cc01e81d9102e4ef48964141838e022438d85d50136237c0d3819d02b2063c046870b0bc2227c39c81ef0da64a4441c8309046605041f3812f1b2a187458e84f107b633e20a0c19d02b2063c0278175029226dc0ec89a3148a356207bc8df02e5011e38586510e79007e00f807704d6000c007802d074203dc1db81eb004227a44cd8315070e011c1d4862b0766032c07c87d9007d)) (q (ReplayFast.packedGroup 6 0x27e16d800111be05cc0d38005042605d405181cb001e027c0f789b7134604bc5228107005e067204fc001000a237c051800f0396069c03c80af014a227c0ce80b303b6063c188809e8147004405140c180be003a05cc001039e0ec432a813a8147003c02f8394813f00bc2938a3923ee1062008c0a30022027a05bc0010a3a0442058c00100d2019c0e6841503cd00e60008079073610642bc853f0b320e4c2ba8087007254c2057c00100f20e6c10987d70142012c0578069082a169c56284af0726137429540af8002084c050804b0fae01e441c80b3057216bc25c83030a564174615402380020e6c03c8f55107202cc25e86cf1cba17fc2bc80810a6e1dc41c9833f08ee11d40e38022804f02c40378839015e000425e84b50ece009a057c0010a4a1dc42ff80af010216e429e90f48163000429281cd082a03640c885ff1a4a182a037c06f00010296000839b00d2073429c8ac50be60e4a051c00100f20e6c7aa8525107202cc25e8e5d0af20ef42ff4071800201c405940a180020e6c3eb84ea813f00041cd8f55107202cc25e855f0866107a048c001011e01b410a8e03097e476c9fd408f8fae011c05b408d8ad614740aa407b8002083469294272ba215aa038c06b1eea14649444065800201ac28c949d2512148400b8e5d1b8615b202fc0010c924774903806b0166104c10a8839061233e4162934527f60a140578b630bee356c654873880230004008839b1eaa20e4059855f0b01009e04093fa802300041d8864f068900161358001004e237c0d3817302f6063c3a0879d000a07bc47381c3001e01740ec827d006a0c44008819c80bb18cc6748420800b000446f817b034e1e743a08027031e05cc121839b00be072c18882e3114a28ec5208a3919ee27cc12b8ca719e6350c1a883232a66003c16d807900ca001432d871713a21cdc02e86f50506085c42485b50a6a051c1a6405d8002069c0c787412a66090c38b87370cb60b8c188812f046e01c402e82c880e31d04a99803303b238dc2da88492862085c0ba86e9176a04bca768dc880cb13541ce88d720cd017e00088df02f6069c3ce8741004e063c0b9800f05b609f40ec8633114a290451c8ca71a8654cc02f815b0b963b6c8b0865d06a213542848235286205d202fc03f025d0176374841880b3000432e80d0807f0004292856507260e6c7aa8dc9158a00042af851909d209b2013c027113e003c13582db11be069c0b9817b039607bc3a0831b00b628ec01f805880b70004955802f0c7e067401a81d880b3006c0f7831b02f6069c3a081cb048628ec51c8a0904ae31dc03d89b7045a05d43c9896900b2067417f8de5055a497202cc001075e1504a848bb5091a189a01fc5c504ad00b60f9914b0c6246ba015c0010a82073c1d88655046e1ce2013c001001e009c95a88df034e05cc0bd81750e82227c0f789b711ce267c4d1812f038609ac6538a4504fa391c95581d91086191c07a819c804f0004007864923ba008444f826b05b60ebc13e830b003e505c0c082eb1ac22d8c02380ff03a50086000820f040a4a44146401f80020c2c13e83af0c9255841538d990b721b3c169828b038e356c4408e970301006e1928000802b100c77c401387860c3a000c00105b5000e303856500190006000824b00050006001801506e2003c00983a1003e0e7c1c6838907ae0f1c185800100b60b943ec862510720c340e683931a7a11f2000c00f00260e84001801f073e0e241e3838d07ae006c1c3802b076e1134187837d00060dc400a830b04920ecc1d081eb0fea00040108077087e009c40d80a48003134c3cf8001000600544f48a1509ce359c29282210aca042a015c0010742000c1cf8389078e0e3402e83d6803f09ac00d801307660e1c1d081eb001e1c6c001801506e2218c00f8471005600b41db804f007e0ea402f802100ee10fc3328059061d017e2e186230f5a134c4e289e9142a419c26786ff11ae1e141148253103d01660018371002a073c9a0801f087e043c23b8101080a00343fa8056807f073c9a0866106ee071409e800d01aa16cc93d8839281d00b6001801506e2003c0158013061e1f5c33580330136073c05b81070202001c09b93432a7900ae00781cf003e004c001801506e20004330802b009e0dec18781c5027a016406a8dc88057028c1874013813e004c0074027887e048a009c00307220e3c1c58013003f0c2c0018015123207fc0e783931a7a16cc3ec80010cc249ec39f8a671101006e0ef80028027237c0ec40118f5200aa001c26b004e006c009802d00061d2c008801f03d60e841cf83a9076628b41df401f87f2007c46f88db03d2063c0e581d903de0c4c07780c1153e043491e86a313d227bc67b8d5d14860b0c1988373067a095428084a8802300fc008800f0006047c058803c807f09ac0018011014e00f601e830e804f2274008401b84d600440019091001e006c0e3803f113a009c2d6844325821702013c003001e00b4008801300362274096803f089a009c0388003001e00b40088013003600fc44e812d00c9009e001800f0022004c00d889d007e04b4013921d0026113402f802c807f4244330803f03fe40a4119403f8cc204b43e0804f0286156c2aa820b0255006e0078003002204b48488013005a006c226803f011a4b042c388390da6) (ReplayFast.packedGroup 6 0x5be13e800080ff01fc000416b9c0600020b4d1a10001059e8f0800082cb3494000415d879e00020adc5a700010566109800082ab0874000415183ca00020a4d3870001050e1b38000828312ec000413d958a000209dd1dd0001020e0418000810b0214000403b8076000209bcdc5000104ce93e8000826354dc000412b878a0002093d2df0001049698f800080c7018c0004123a3aa000208fcf550001046e7618000822f365c000411387360002088c4150001036606c800081a7034c00040e398e2000206ec341000103261a3800081670d2400040b186860002056c4090001027e2008000813b0ebc000407d87620002001c627000500d601a826a80070004029800280d70004a9b80530c4e000e04e80030a3201f201bc5410ad900d616d800111be001401a83b123ae10041a18037019212cc857882b013e395c035800f039e089c23b906b015a110c0ee815a80d7000401a80050802027c1d891d7068600dc06484b31056395c035839501ba003a035c001006e0ec4200834323ae01ac06484b30a7a124c44f83cd04ea13d2024c0a9072900d616d8001000a00d405888df016602b201ac001000a19c41d884010162237c0bd81cb006a013c0ce80e3056a003c0e7821d20d611dc22181dd031e012406b40e38002001433884010c82076c0e780b920d6040c0ee40358002001401a80b3844e003a058c001000a0ec42008d15001d02a6000840101c5001600282da80cf00040598067263d01663249206800b0014135401b8002073c562806d197a034c6f34005803601640588004803702a402c801b000a0dc400780c511be0202062c00106161f3401d827d1232345496f85b91dde55bc42a81b3083102c646f80ad82ea0e0c0f740a99136006a040c1ef070a076202cc89d0035012651d8a3919ee350c3a78110807305d41cb81d8803709ac000801b000a0dc446f8243034e05cc01c81d9072e0e140ba81ef042605ec3ce874100b20674323800f0102072c18c889f031e0c4419d80a900921bd44f48ab5058205ac50486a3064205ba054c0010616092403c80a5025e02863fa903c81030004185824900f2021409787f51036220202cc8df000a00e40ec839702ea0e140f7830b06e2003c1248d550fea04ba01cc00111be05cc0d3800506e201640ce87a9007207bc1c1831b02ea084c0bd8741001e09f408b80b7031e0c4419d824d11ae068201cc00111be069c002837102e601640ce87a9001e09f40e78079113e03c408b81cb2682063c188833b00921bd44f489ed025e282467b89c7194e428c0f1808102ea028437b80b1016601ac054905d1cba00e414c82b310de02b2054c001092a12cc2f680b51bce4be43b240398002397401c40a1833a069c17f825106090206000801b033a069c121824f042605ec18c874102d605ba02cc0010226069c1218035007602841a5817502f61d04007827d039e09a4a88803301e2072c0c782e306221ba434e81f900b227a450a86f301524584a1880e5110e379c0cc80b51ed208e202cc01b19ee27cc12b9197053a0c8c19080c4802f000403c865d002e4a443678413158a4e448f08393041217dc11f8080802f00048be8059002e3cec26d92df273e478208cc033039e35bc9a082492a9200345338d8c820b000413e92df158a0d741c980d325362cd41a440d7800209f41818309019a189c06b959d083103fe00080f1014a0c0c18480cd0c4e01b422780d508de003428f907508c503c60008079039e4d04066873b0a4e189c96f8309043903362a18638810f0c2c2dd8d550fca19740ae80212ade1adc39a808710c1008600092df2ac2365ca0b82ef1951007e00080b7061619248ee8021003e0604a0b8d61038e178404240b7800219540e789191a2a02dc0d9845525be16e463990e2816f00042ca8d1480e3000440b8071082a49f41a180b7019901763eb8ec4808700043e39116800b237c0b9800505b609ac00780ff00860414000801b031e0674317824302f61ed44528a3b147233dc63b889d03de0c6c02e8f8d03b203c413e81cb06220c6412b8e230bda1fac0bc93c28223000413e81cf039604cc05a83288087000446f80ff05b609ac0078005004a0b8c0b9889d03de00d418d80430221045e000863b0c8e072c13e81d8820b0414097411183aa04ba087c001076219841a2410b80021f0488b41098002187c0e4843a804f000484892df0f82022c03680d91a4a009c2ae83430bf60ec444d83b4820b1f04045884d0f4e3f4c82e9003150e226c6d1879681af00041d8821d039e0c0c18485f308ee00340d785470266106406992d48127000442681050126206c6e4881d25be03642ae929707a615942ff9293039a29f400b829920de3cda049c00101ae1ffc3368b3527f603640498080820b0004426808314c903fe44d800481f300042b5856d2ba2054428c84de81af01ac2af8292811754a400040878116021c2ba40d5838e151c22740cf8002355430c8d96804b000401280831769027e00080a1006900be0008d9d025d001613582db0002237c0b981a7000a084c0ba87ab019e072c068809f03de26dc4d1812f148a00bc452819d011e0b8a04fc8df013e0014068889f015e056a068c8e90345033e00088df000a084c0ba809f034e003c02f809b04fa008c0c7819d03b207bc051c5cb0251))) (q (q (ReplayFast.packedGroup 6 0x3439e800709c6073403685730a51005e002803b001e002400f80310766172c37a8017072900c60028031061d007e0028045061d006e002805307510026002800b0022003c01d838706fa1d0403b801f07521a942e2805907ae1e8402f83b30dea2ad41db803d0012006c0f6805505fa0b7c5038847109227dc822951304060a72004c00b000a0ecc37a838706fa1e841d485c50d4a1d041cf83f903f2018468b84d700d6002413f80db194e4204284406b886e50c452b821680c300140058011070e0ecc37a837d0d4a07e42e28741108e212400482df04b6036c17889f7140e03b4252829d208a0582004c00b000a1bd43528323064214240049161028e27a44f9829c8037044c2dd932902325444003811300c21fd4427886b0202111c00d836f0ad2400c4014061822601846e4835514ce034c1c980b30b3203ca030c11306c2041202fc00500b20f5c01d801f0752171403b800f070e0df43a0889f077e07b421a822b04ae0cb44cd83710702492c1cf80e5012a013c05c402d938e00b202cc005001600ec00f83a90d4a003c1c3837d013a0c2c02f83b30dea2ad402c83b7049203f202fc00b000a02741d485c50d4a0df444f81ed016e0164374805b1aaa2ed4a8485770041016e00283a9076e11141934059800a002c00885c506fa1d040f6827b13ee1a9403b82fd053a210c4238849028a051c6aa85f5076e058c3cf82a880a70edc2228dd6803f001403b800f00760e1c1be874102de0e7c00f83b30b961bd402983d7002e0efc0f6843507020ce200bc005070e0df41eb87a102de012c1d9839f0e82044c03c811f002e0edc1bd91cb10860d3c1874053800a00ec00f83b30dea172c007816f070e0df43a080530336021c2264053800a0c2c04e80790492047c024c0a1061d007e002800f02de0e7c03b838706fa1d0444f8649077e07b409d8435003e0f5c3d0822b022a267c4ba8ca71c8e0c3c4218dc901ea0edc1bd825f05e621f200fc89f013a007a01dc005001e00d4002802f0752003c1c3837d0e8201dc02483bf03da10d401d83d70f4208ac02983b30b86095c1968a15061e0dc41c08783030a0e7c2698033076d014e0028387061e00141be87a1086a1d04015839f022a267c6538e471086014c1db842f088a20ea029c5bb034a5474313403b800a0c3c002809d009207b41df802f0752003c1c3837d0e82061402983b30b8600ec1cf83f901aa03bc3fa832b1aaa134c1db403b800a002c01d922b076d014e04e8185016e15042b5837f01f20da409380b0809300140178043801e0c3c01fc11301e201e40528185113e035407f80a0805f0014007802f006b000c187402f801e04e41ca8005007e0c3a008c0050791002e0f58005800a002c46f801103860bd43dd81750236114a008c26b11be0044002802f113a00d2017c8df000a004404f800b057a05ec3da819d019e003a008c0110016237c0d387a30f56070c0178174802b0364037401191be002c0bd879d034d002e16d88df002a002c008826b000a00d601c812e80230b6c135803511be076400881cb0c7e005404088a51472350c520897503de069c0058005013e046c0ba812f04561bdc042804901a203a40c78089033a06a4179814d01ce0bdc3fa401580220054135401184d6002c00882db000a046c04f812d006a1f04848808b00da226c06c858701921da42fe85ff0da60ed2008c26b11be069c01a81d90016001408d8175001e0b6c011809b00be07bc0ce818f0146004201cc0430f4e1f0440b884d037e417403087fd0f2e3c0c63184908033192409d8058802b001404f80350522059a008c0110729002e005826a8007000c05680148017237c09782db00a6001404f88df006a076400581cb0c7e05ec0078015008a00640ba803903de10e451c8d4301d2226c0c7405391be069c16d812f000a237c0bd8741013e002c0e5803503b2090c00780150b8a00640f7808100b628ec5208a3904ae0abc6538c771a860c74074818f00a201140ba94310456391c6b388d909920d7c07280eb0c3a12ac328819c808b021404f809d01bd0066002809f01ba10fc0bc401580a607dc001400b85b6237c097803511be0764022800b113a226c0f78081031e18cc04c80e8801709ac46f81a7008a00140bd803503b2002c01c813103de003c018818f002a0064074400b80fe002a022c005008a02ac0358157013e02ec03a855d0ace057a05ec271017a05cc06c8dc881ef05f413b40dd806a00146ba83cd0226574459a80b28157001403580aa817b09c40708b2505ba05cc06c8056817704c41ca40ab826a014c09183e307be2cd4095836301b9011609a80530246099c1f18557051e0112018c0310175025e04f814308860a5a00ac005006a113404b83b901564a44184881d002a039c16e40bb81ee02f405d4131813e0f3459a814881bf045c185814b039a3724073408588820a540b4400b872a001404e8151013e00d421f8d751cc6002c131847480ff0014098809f013a01fc042817302fe12c406f82dd02f101ae002803500d604c409a80530246021403683df01b215740eb4001839200020c4c1e70001061e72e800080c301840004185846e0002070c0e1000105fe0bf800083073674000418184b200020bcc2a7000103ee07d800082e70864000407980f200020b8c2270001) (ReplayFast.packedGroup 5 0x4009800384d6001400483d7001e01dc001839f0002009400683bf002e0ecc226858d01260c3a00bc89b0001003644e80008013003c13580010f9a0c2c44e808323be22142dc8020800709ac0b7800e800309ac002830f0002027c0068009102e02140078003002e1fd44278097038e2e646af814b00ba1cf403e83ac802f021440b809f0ffa09c4070814d05720b7423484650b6614ec0c440038012000c000800d001e205c04f8051002e1fd422181c71732038c23c873b029e21bc0dd835c802f0214070814d05ba11a423285b300ae04cc39d400184d60014187800b000a000c00083b30dea002400683a90d4a17141c38817002e0edc311862b09a627a46c389f3092a08c40b581870a664a2200bc0050012000c0068001001e205c1d986f50752171403b87d7015e4d0c02e8141077e07b4093806d086a056c0928371073e0fe40394001800a0c3c0058005001205641eb8003001a0ea435285c500ee0e1c40b801b001e227c04783bf03da0edc027843504561eb4000839f088a01041c081150242266c4b88e2b0c410006002800b07521a942e281cf0caa000400b86e90e7248542dc835c80370014008800b001205641eb8003001a0ea435285c500ee0e1c007889f011e0efc0f683b7009e10d411588d7002e0e7c1c08115065a266c4ce8749091633dc1f980be802f002c008843500fa073c05c80e50206492c0ee899b133a0c0c12b847d07ce122a006c005061e09ac002800900060e1c00683b30b96003c002881708660edc0c183d7021e008c1cf8129077d0036060800880070014001826b000a0c3c002800902b20f5c03b800d07660e1c017801710861fd40078107007e151c1db80c7077e07b43d684d310da10d408e841906e2061200bc02f0012205c00687fd072a1464089807100ce018a006c26b000a005c0028009001e003418780c30a82205c0158065024e024429c807b011a00da00bc0a9061d003609c800e801300241354003861e000c0074009800a0e1c01d800f0012007c00b800d061e001400583b30dea0ea4352837d156a0edc2e283d70f421d0400d83bf000e0e7c1fc810d01de036c4f4831d063e282467b89f324524114a8983370bd5001e04285bb013e01f499495110296001c2d085991d1601a40ae401b813e044c21f8171079a35d423a8477166a57440c0400d800a00ec00b800f0012007c006830f000a002c008842f076e0ea42e286a5070e0df41eb87a10e361d04431889f077e00c41cf84450036016c63a9079101e0c7c01689e08063027c028808500fa48542d9814a801b001404f80cb00960c3c32880470b76027c0428051034a)) (q (ReplayFast.packedGroup 4 0x6e4036855300510056002830f0016001400087cb0012005c1d986f5000e003c00683bf00060ea435285c5109a355475183d7060600541cf810d0b1a27a403b89f301ee08e4122813f25620b7407140158002213400e881d0f9642240924007800a0c3c00280030002112403e800f002e0ecc1d48623076e16ec30f81cf224e31cca8887cb001a0024426800721120c1c09e401380021f3404e830b1a2a045c02681c701f6215444140118016001400183a900121a942e28001100e0c3c426800f003a0edc21780170766188c37a907913b626e41b58230801309ac002837d00060004004800f0e36005c1d98013073e112400a83b7085e013400c83d7006a0014008800b00060ea41df8381008209cc3dc85c310c601dc0f6843508420ce44cd899f0fd6282467b89c713aa559c8d74019800600043e6809d061603ec09b88830c4e035442a4015800a003c00081d5061d004e0028017001e000c000807d018a004c02780d702aa044409385b90a4e10642a38048802701f42dd9511006631cc0664009800a010c001c26b000a000400190910f82022c0368015025a042c013812707ae013c0b2816702120efc007810f00324a440e6839f076617fc0c8858d096a054c03b400384d60014007800300020024187884d01ee02f2004c005001e) (ReplayFast.packedGroup 2 0x5b609ac002800d061e000c0008039014d000e135800b000a001c007800d002e0ecc00883bf00060ea400486a50b8a0df437a8015076e10bc83c8d8713b6277c2658d43137229441808fe105ce08e40bb839f01ca0f9c0b6807d039e004caa48de707ae0c2405a80d30f72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459143 : (runProg 6 (evenMask 217) (s2459143,get4 s2459143 0) p2459143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h53 h58 h63 h64 h122 h123 h127
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459143 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2750 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z3756,Z868,Z868⟩,⟨Z1508,Z4119,Z1508,Z1508⟩,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z308 71),(R Z2909 u128 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z3913,Z1004,Z1004⟩,(R u1 Z1644 1),Z2299⟩,⟨⟨Z506,(R u64 Z3282 64),Z506,Z506⟩,⟨Z1196,Z3982,Z1196,Z1196⟩,Z1815,Z2404⟩,⟨⟨(R u70 Z667 70),Z3522,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1383,Z4050,Z1383,Z1383⟩,(R u7 Z1971 7),(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2785,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3816,Z898,Z898⟩,⟨Z1528,Z4137,Z1528,Z1528⟩,Z2224⟩,⟨⟨Z368,(R (R u123 Z3050 123) u127 127),Z368,Z368⟩,⟨Z1057,(R Z3929 u53 53),Z1057,Z1057⟩,Z1705,Z2332⟩,⟨⟨Z554,Z3339,Z554,Z554⟩,⟨(R u57 Z1234 57),Z3998,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1842,Z2462⟩,⟨⟨(R u71 Z714 71),Z3578,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1405,Z4067,Z1405,Z1405⟩,(R u71 Z2004 71),Z2651⟩⟩,⟨⟨⟨Z161,Z2805,Z161,Z161⟩,⟨Z937,Z3862,Z937,Z937⟩,⟨Z1562,Z4156,Z1562,Z1562⟩,Z2240⟩,⟨⟨Z437,(R u64 Z3172 64),Z437,Z437⟩,⟨(R u70 Z1102 70),Z3948,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1742,Z2358⟩,⟨⟨Z583,Z3388,Z583,Z583⟩,⟨(R (R Z1317 u89 89) u122 122),Z4016,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1886,(R u57 Z2490 57)⟩,⟨⟨Z769,Z3651,Z769,Z769⟩,⟨Z1421,Z4084,Z1421,Z1421⟩,Z2061,Z2674⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2858 u127 127),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z977,Z3885,Z977,Z977⟩,Z1615,Z2262⟩,⟨⟨Z472,(R u64 (R u63 Z3266 63) 64),Z472,Z472⟩,⟨(R u71 Z1144 71),Z3964,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1775,Z2378⟩,⟨⟨(R Z627 u69 69),Z3446,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1348 u59 59),Z4033,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1924 6),(R Z2567 u58 58)⟩,⟨⟨(R u1 Z804 1),Z3712,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1478 u125 125),Z4102,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2126,Z2690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z3776,Z876,Z876⟩,⟨Z1512,Z4124,Z1512,Z1512⟩,Z2181⟩,⟨⟨(R u71 Z312 71),(R u57 Z2924 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z3917,Z1034,Z1034⟩,(R u1 Z1653 1),Z2304⟩,⟨⟨Z521,Z3318,Z521,Z521⟩,⟨Z1204,Z3986,Z1204,Z1204⟩,Z1823,Z2413⟩,⟨⟨(R u70 Z674 70),Z3547,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1387,Z4054,Z1387,Z1387⟩,(R u7 Z1977 7),(R u123 Z2625 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2790,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,Z3830,Z905,Z905⟩,⟨Z1534,(R Z4142 u53 53),Z1534,Z1534⟩,Z2228⟩,⟨⟨(R u1 Z382 1),(R u123 Z3087 123),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1073 6),Z3933,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1716,Z2337⟩,⟨⟨Z565,Z3353,Z565,Z565⟩,⟨Z1271,Z4002,Z1271,Z1271⟩,Z1847,Z2468⟩,⟨⟨(R u71 Z723 71),Z3589,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1409,Z4071,Z1409,Z1409⟩,Z2028,Z2655⟩⟩,⟨⟨⟨Z187,(R u63 Z2824 63),Z187,Z187⟩,⟨Z948,Z3868,Z948,Z948⟩,⟨Z1571,Z4162,Z1571,Z1571⟩,Z2250⟩,⟨⟨Z450,(R Z3183 u58 58),Z450,Z450⟩,⟨(R u7 Z1113 7),Z3952,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,Z2362⟩,⟨⟨Z599,Z3415,Z599,Z599⟩,⟨(R Z1321 u122 122),Z4020,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1895,(R u57 Z2503 57)⟩,⟨⟨Z777,Z3658,Z777,Z777⟩,⟨Z1426,Z4088,Z1426,Z1426⟩,(R u57 Z2074 57),Z2678⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2888,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z987,Z3901,Z987,Z987⟩,Z1621,Z2266⟩,⟨⟨Z478,(R u64 (R u63 Z3270 63) 64),Z478,Z478⟩,⟨(R u71 Z1152 71),Z3968,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1783,Z2382⟩,⟨⟨(R u6 Z635 6),Z3488,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u123 Z1366 123),Z4037,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u70 Z1940 70),Z2586⟩,⟨⟨(R u65 Z824 65),Z3718,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1482,Z4106,Z1482,Z1482⟩,(R Z2138 u58 58),Z2694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2771,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3783,Z884,Z884⟩,⟨Z1517,Z4128,Z1517,Z1517⟩,(R Z2194 u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z2928 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z3921,Z1041,Z1041⟩,(R u65 Z1679 65),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z526,Z3323,Z526,Z526⟩,⟨Z1214,Z3990,Z1214,Z1214⟩,Z1828,(R Z2429 u127 127)⟩,⟨⟨Z682,Z3566,Z682,Z682⟩,⟨Z1391,(R Z4058 u53 53),Z1391,Z1391⟩,(R u71 Z1991 71),Z2630⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2794,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z919,Z3839,Z919,Z919⟩,⟨Z1545,Z4147,Z1545,Z1545⟩,Z2232⟩,⟨⟨(R u65 Z405 65),(R u63 (R u57 Z3106 57) 63),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z3940,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1724,Z2342⟩,⟨⟨Z570,Z3375,Z570,Z570⟩,⟨Z1283,(R Z4006 u53 53),Z1283,Z1283⟩,Z1851,Z2476⟩,⟨⟨(R u71 Z730 71),Z3596,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1413,Z4075,Z1413,Z1413⟩,Z2043,Z2659⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2836,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z953,Z3876,Z953,Z953⟩,(R Z1584 u127 127),Z2254⟩,⟨⟨Z457,(R (R (R Z3207 u122 122) u125 125) u128 128),Z457,Z457⟩,⟨(R u7 Z1122 7),Z3956,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1752,Z2367⟩,⟨⟨Z610,Z3425,Z610,Z610⟩,⟨Z1330,Z4024,Z1330,Z1330⟩,(R Z1903 u69 69),Z2548⟩,⟨⟨Z786,Z3670,Z786,Z786⟩,⟨Z1453,Z4093,Z1453,Z1453⟩,(R u57 Z2081 57),Z2682⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2895,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z994,Z3905,Z994,Z994⟩,Z1630,Z2270⟩,⟨⟨Z490,(R u64 (R u63 Z3274 63) 64),Z490,Z490⟩,⟨Z1158,Z3972,Z1158,Z1158⟩,Z1795,Z2389⟩,⟨⟨(R u6 Z644 6),Z3508,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1375,Z4041,Z1375,Z1375⟩,(R u70 Z1947 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z847,Z3724,Z847,Z847⟩,⟨Z1488,Z4110,Z1488,Z1488⟩,(R Z2143 u58 58),Z2698⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2781,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z3789,Z894,Z894⟩,⟨Z1522,Z4133,Z1522,Z1522⟩,(R u123 Z2206 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u123 (R u121 Z3029 121) 123),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z3925,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1696,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z550,Z3331,Z550,Z550⟩,⟨(R u57 Z1226 57),Z3994,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1837,(R Z2434 u127 127)⟩,⟨⟨(R u7 Z697 7),Z3572,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1400,Z4063,Z1400,Z1400⟩,(R u71 Z1999 71),Z2647⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2801,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z929,Z3858,Z929,Z929⟩,⟨(R u63 Z1550 63),Z4151,(R u63 Z1550 63),(R u63 Z1550 63)⟩,Z2236⟩,⟨⟨Z425,(R u63 (R u57 Z3118 57) 63),Z425,Z425⟩,⟨(R u70 Z1095 70),Z3944,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1731,Z2353⟩,⟨⟨Z577,Z3382,Z577,Z577⟩,⟨(R Z1294 u58 58),Z4010,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1880,(R Z2484 u128 128)⟩,⟨⟨Z758,Z3620,Z758,Z758⟩,⟨Z1417,Z4080,Z1417,Z1417⟩,Z2051,Z2663⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2845,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z973,Z3881,Z973,Z973⟩,Z1589,Z2258⟩,⟨⟨Z466,(R u64 (R u63 Z3220 63) 64),Z466,Z466⟩,⟨(R u7 Z1129 7),Z3960,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1768,Z2372⟩,⟨⟨Z618,Z3437,Z618,Z618⟩,⟨(R Z1344 u59 59),Z4028,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1918 6),(R Z2562 u58 58)⟩,⟨⟨Z791,Z3696,Z791,Z791⟩,⟨Z1462,(R Z4097 u53 53),Z1462,Z1462⟩,Z2119,Z2686⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2904,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,Z3909,Z1000,Z1000⟩,(R Z1637 u128 128),Z2276⟩,⟨⟨Z500,(R u64 Z3278 64),Z500,Z500⟩,⟨Z1187,Z3976,Z1187,Z1187⟩,Z1799,(R u63 Z2396 63)⟩,⟨⟨(R u6 Z651 6),Z3515,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1379,Z4045,Z1379,Z1379⟩,Z1952,Z2606⟩,⟨⟨Z858,Z3739,Z858,Z858⟩,⟨Z1494,Z4115,Z1494,Z1494⟩,(R (R Z2164 u105 105) u122 122),Z2736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z2751 u113 113) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z3760,Z872,Z872⟩,⟨Z1509,Z4120,Z1509,Z1509⟩,Z2170⟩,⟨⟨(R u71 Z309 71),(R Z2910 u128 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3914,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1647 1),Z2300⟩,⟨⟨Z507,(R u64 Z3283 64),Z507,Z507⟩,⟨Z1198,Z3983,Z1198,Z1198⟩,Z1820,Z2409⟩,⟨⟨(R u70 Z668 70),Z3524,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1384,Z4051,Z1384,Z1384⟩,(R u7 Z1973 7),(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2786,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z900,Z3817,Z900,Z900⟩,⟨Z1531,Z4138,Z1531,Z1531⟩,Z2225⟩,⟨⟨(R u1 Z370 1),Z3052,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),(R Z3930 u53 53),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1707,Z2334⟩,⟨⟨Z556,Z3341,Z556,Z556⟩,⟨(R u57 Z1235 57),Z3999,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1843,Z2463⟩,⟨⟨(R u71 Z717 71),Z3579,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1406,Z4068,Z1406,Z1406⟩,Z2005,Z2652⟩⟩,⟨⟨⟨Z162,Z2806,Z162,Z162⟩,⟨Z939,Z3863,Z939,Z939⟩,⟨Z1563,(R Z4158 u53 53),Z1563,Z1563⟩,Z2241⟩,⟨⟨Z440,(R u64 Z3173 64),Z440,Z440⟩,⟨(R u70 Z1103 70),Z3949,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1743,Z2359⟩,⟨⟨Z586,Z3390,Z586,Z586⟩,⟨(R (R Z1318 u89 89) u122 122),Z4017,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1889,(R u57 Z2496 57)⟩,⟨⟨Z771,Z3652,Z771,Z771⟩,⟨Z1422,(R Z4085 u53 53),Z1422,Z1422⟩,(R u57 Z2067 57),Z2675⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2859,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z978,Z3896,Z978,Z978⟩,Z1616,Z2263⟩,⟨⟨Z473,(R u64 (R u63 Z3267 63) 64),Z473,Z473⟩,⟨(R u71 Z1146 71),Z3965,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1777,Z2379⟩,⟨⟨(R Z628 u69 69),Z3469,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u123 Z1355 123),Z4034,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u6 Z1925 6),Z2579⟩,⟨⟨(R u1 Z806 1),Z3713,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4103,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2130,Z2691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z3778,Z878,Z878⟩,⟨Z1513,Z4125,Z1513,Z1513⟩,Z2188⟩,⟨⟨(R u71 Z313 71),(R u57 Z2925 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z3918,Z1035,Z1035⟩,(R u1 Z1659 1),Z2306⟩,⟨⟨Z522,Z3319,Z522,Z522⟩,⟨Z1207,Z3987,Z1207,Z1207⟩,Z1824,Z2415⟩,⟨⟨(R u70 Z676 70),Z3550,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1388,Z4055,Z1388,Z1388⟩,(R u7 Z1978 7),Z2627⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2791,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z907,Z3833,Z907,Z907⟩,⟨Z1535,Z4143,Z1535,Z1535⟩,Z2229⟩,⟨⟨(R u1 Z386 1),(R u123 Z3088 123),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),Z3934,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1720,Z2339⟩,⟨⟨Z566,Z3359,Z566,Z566⟩,⟨Z1272,Z4003,Z1272,Z1272⟩,Z1848,Z2470⟩,⟨⟨(R u71 Z726 71),Z3591,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1410,(R Z4072 u53 53),Z1410,Z1410⟩,Z2035,Z2656⟩⟩,⟨⟨⟨Z188,(R Z2829 u53 53),Z188,Z188⟩,⟨Z949,Z3873,Z949,Z949⟩,⟨Z1572,Z4163,Z1572,Z1572⟩,Z2251⟩,⟨⟨Z451,Z3204,Z451,Z451⟩,⟨(R u7 Z1116 7),Z3953,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1748,Z2363⟩,⟨⟨(R Z601 u5 5),Z3417,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1322,Z4021,Z1322,Z1322⟩,(R Z1900 u69 69),Z2541⟩,⟨⟨Z778,Z3660,Z778,Z778⟩,⟨Z1428,Z4090,Z1428,Z1428⟩,(R u57 Z2076 57),Z2679⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2889,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z988,Z3902,Z988,Z988⟩,Z1624,Z2267⟩,⟨⟨Z480,(R u64 (R u63 Z3271 63) 64),Z480,Z480⟩,⟨(R u71 Z1153 71),(R Z3969 u53 53),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1784,Z2383⟩,⟨⟨(R u6 Z638 6),Z3491,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u123 Z1367 123),Z4038,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u70 Z1941 70),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u65 Z830 65),Z3719,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1485,Z4107,Z1485,Z1485⟩,(R Z2140 u58 58),Z2695⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2776 u53 53),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z3784,Z886,Z886⟩,⟨Z1518,Z4129,Z1518,Z1518⟩,(R Z2195 u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1043,Z3922,Z1043,Z1043⟩,(R (R Z1687 u105 105) u113 113),(R Z2324 u105 105)⟩,⟨⟨Z527,Z3325,Z527,Z527⟩,⟨(R u57 Z1220 57),Z3991,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1831,(R Z2431 u127 127)⟩,⟨⟨Z686,Z3568,Z686,Z686⟩,⟨Z1393,Z4059,Z1393,Z1393⟩,(R u71 Z1993 71),Z2639⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2796,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z3840,Z925,Z925⟩,⟨Z1546,(R Z4148 u53 53),Z1546,Z1546⟩,Z2233⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u57 Z3111 57),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1089 70),Z3941,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1725,Z2346⟩,⟨⟨Z574,Z3376,Z574,Z574⟩,⟨(R Z1291 u58 58),Z4007,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1852,Z2479⟩,⟨⟨(R u71 Z732 71),Z3598,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1414,Z4077,Z1414,Z1414⟩,Z2045,Z2660⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2838,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z959,Z3877,Z959,Z959⟩,(R Z1585 u127 127),Z2255⟩,⟨⟨Z459,(R (R Z3209 u122 122) u125 125),Z459,Z459⟩,⟨(R u7 Z1124 7),Z3957,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1754,Z2368⟩,⟨⟨Z612,Z3427,Z612,Z612⟩,⟨Z1334,Z4025,Z1334,Z1334⟩,Z1905,Z2551⟩,⟨⟨Z787,Z3680,Z787,Z787⟩,⟨Z1454,Z4094,Z1454,Z1454⟩,(R u57 Z2083 57),Z2683⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2897,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z996,Z3906,Z996,Z996⟩,Z1634,Z2271⟩,⟨⟨Z493,(R u64 Z3275 64),Z493,Z493⟩,⟨Z1163,Z3973,Z1163,Z1163⟩,Z1796,Z2393⟩,⟨⟨(R u6 Z647 6),Z3509,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1376,Z4042,Z1376,Z1376⟩,(R u70 Z1949 70),(R Z2593 u122 122)⟩,⟨⟨Z849,Z3733,Z849,Z849⟩,⟨Z1490,Z4111,Z1490,Z1490⟩,Z2154,Z2699⟩⟩⟩,⟨⟨⟨⟨Z35,Z2782,Z35,Z35⟩,⟨Z895,Z3791,Z895,Z895⟩,⟨Z1523,Z4134,Z1523,Z1523⟩,Z2214⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u123 (R u121 Z3039 121) 123),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z3926,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1699,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z551,Z3333,Z551,Z551⟩,⟨(R u57 Z1229 57),Z3995,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1838,Z2435⟩,⟨⟨(R u7 Z701 7),Z3574,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1402,Z4064,Z1402,Z1402⟩,(R u71 Z2000 71),Z2648⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2802,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z931,Z3859,Z931,Z931⟩,⟨(R u63 Z1552 63),(R Z4153 u53 53),(R u63 Z1552 63),(R u63 Z1552 63)⟩,Z2237⟩,⟨⟨Z431,(R u57 Z3124 57),Z431,Z431⟩,⟨(R u70 Z1097 70),Z3945,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1733,Z2355⟩,⟨⟨Z578,Z3384,Z578,Z578⟩,⟨(R Z1295 u58 58),Z4011,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1881,(R Z2485 u128 128)⟩,⟨⟨Z760,Z3633,Z760,Z760⟩,⟨Z1418,Z4081,Z1418,Z1418⟩,Z2054,Z2665⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z2853 u127 127),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z974,Z3882,Z974,Z974⟩,Z1590,Z2259⟩,⟨⟨Z468,(R u64 (R u63 Z3221 63) 64),Z468,Z468⟩,⟨(R u7 Z1130 7),Z3961,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1769,Z2374⟩,⟨⟨Z619,Z3439,Z619,Z619⟩,⟨(R Z1345 u59 59),Z4029,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1920 6),(R Z2563 u58 58)⟩,⟨⟨(R u1 Z795 1),Z3707,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1468,Z4098,Z1468,Z1468⟩,Z2121,Z2687⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z2906 u128 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z3910,Z1001,Z1001⟩,(R Z1638 u128 128),Z2283⟩,⟨⟨Z501,(R u64 Z3279 64),Z501,Z501⟩,⟨Z1191,Z3979,Z1191,Z1191⟩,Z1801,(R u63 Z2398 63)⟩,⟨⟨(R u6 Z653 6),Z3517,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1380,Z4046,Z1380,Z1380⟩,Z1958,Z2607⟩,⟨⟨Z860,Z3746,Z860,Z860⟩,⟨Z1499,Z4116,Z1499,Z1499⟩,(R (R Z2166 u105 105) u122 122),Z2742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2752 u113 113) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z3763,Z873,Z873⟩,⟨Z1510,Z4121,Z1510,Z1510⟩,Z2177⟩,⟨⟨(R u71 Z310 71),(R Z2911 u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1031,Z3915,Z1031,Z1031⟩,(R u1 Z1649 1),Z2301⟩,⟨⟨Z510,(R u64 Z3284 64),Z510,Z510⟩,⟨Z1200,Z3984,Z1200,Z1200⟩,Z1821,Z2410⟩,⟨⟨(R u70 Z670 70),Z3545,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1385,Z4052,Z1385,Z1385⟩,(R u7 Z1974 7),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2787,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,Z3820,Z902,Z902⟩,⟨Z1532,Z4140,Z1532,Z1532⟩,Z2226⟩,⟨⟨(R u1 Z373 1),(R (R Z3076 u58 58) u59 59),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z3931,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1710,Z2335⟩,⟨⟨Z557,Z3351,Z557,Z557⟩,⟨Z1269,Z4000,Z1269,Z1269⟩,Z1844,Z2465⟩,⟨⟨(R u71 Z720 71),Z3581,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1407,Z4069,Z1407,Z1407⟩,Z2011,Z2653⟩⟩,⟨⟨⟨Z163,(R u63 Z2811 63),Z163,Z163⟩,⟨Z945,Z3864,Z945,Z945⟩,⟨Z1565,(R Z4159 u53 53),Z1565,Z1565⟩,Z2242⟩,⟨⟨Z442,(R u64 Z3174 64),Z442,Z442⟩,⟨Z1105,Z3950,Z1105,Z1105⟩,Z1744,Z2360⟩,⟨⟨Z590,Z3412,Z590,Z590⟩,⟨(R (R Z1319 u89 89) u122 122),Z4018,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1890,(R u57 Z2497 57)⟩,⟨⟨Z772,Z3653,Z772,Z772⟩,⟨Z1423,Z4086,Z1423,Z1423⟩,(R u57 Z2070 57),Z2676⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u64 Z2867 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z981,Z3897,Z981,Z981⟩,Z1618,Z2264⟩,⟨⟨Z474,(R u64 (R u63 Z3268 63) 64),Z474,Z474⟩,⟨(R u71 Z1148 71),Z3966,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1778,Z2380⟩,⟨⟨(R Z630 u69 69),Z3470,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u123 Z1358 123),Z4035,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u70 Z1935 70),Z2580⟩,⟨⟨(R u1 Z811 1),Z3715,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4104,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2132,Z2692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2766,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z3780,Z880,Z880⟩,⟨Z1514,Z4126,Z1514,Z1514⟩,(R Z2191 u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z2926 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z3919,Z1037,Z1037⟩,(R u65 Z1670 65),Z2311⟩,⟨⟨Z524,Z3320,Z524,Z524⟩,⟨Z1210,Z3988,Z1210,Z1210⟩,Z1825,Z2419⟩,⟨⟨(R u70 Z677 70),Z3563,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1389,Z4056,Z1389,Z1389⟩,Z1979,(R u123 Z2628 123)⟩⟩,⟨⟨⟨Z88,Z2792,Z88,Z88⟩,⟨Z913,Z3835,Z913,Z913⟩,⟨(R u63 Z1538 63),Z4144,(R u63 Z1538 63),(R u63 Z1538 63)⟩,Z2230⟩,⟨⟨(R u65 Z396 65),Z3098,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z3935,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1721,Z2340⟩,⟨⟨Z567,Z3372,Z567,Z567⟩,⟨Z1275,Z4004,Z1275,Z1275⟩,Z1849,Z2472⟩,⟨⟨(R u71 Z727 71),Z3593,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1411,Z4073,Z1411,Z1411⟩,Z2038,Z2657⟩⟩,⟨⟨⟨Z189,Z2833,Z189,Z189⟩,⟨Z950,Z3874,Z950,Z950⟩,⟨(R Z1582 u127 127),Z4165,(R Z1582 u127 127),(R Z1582 u127 127)⟩,Z2252⟩,⟨⟨Z453,(R (R (R Z3205 u122 122) u125 125) u128 128),Z453,Z453⟩,⟨(R u7 Z1118 7),Z3954,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1749,Z2365⟩,⟨⟨(R Z602 u5 5),Z3422,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1325,Z4022,Z1325,Z1325⟩,(R Z1901 u69 69),Z2545⟩,⟨⟨Z781,Z3661,Z781,Z781⟩,⟨Z1450,Z4091,Z1450,Z1450⟩,(R u57 Z2078 57),Z2680⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2891,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z989,Z3903,Z989,Z989⟩,Z1625,Z2268⟩,⟨⟨Z481,(R u64 (R u63 Z3272 63) 64),Z481,Z481⟩,⟨(R u71 Z1155 71),(R Z3970 u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1786,(R u63 Z2385 63)⟩,⟨⟨(R u6 Z641 6),Z3495,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u123 Z1368 123),Z4039,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u70 Z1944 70),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3721,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1486,(R Z4108 u53 53),Z1486,Z1486⟩,(R Z2141 u58 58),Z2696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2777 u53 53),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z3786,Z889,Z889⟩,⟨Z1519,Z4130,Z1519,Z1519⟩,(R Z2196 u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u123 (R u121 Z3027 121) 123),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1045,Z3923,Z1045,Z1045⟩,Z1693,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z529,Z3327,Z529,Z529⟩,⟨(R u57 Z1223 57),Z3992,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1835,(R Z2432 u127 127)⟩,⟨⟨(R u7 Z688 7),Z3569,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1394,Z4060,Z1394,Z1394⟩,(R u71 Z1994 71),(R u123 Z2640 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2797,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,Z3841,Z926,Z926⟩,⟨(R u63 Z1547 63),Z4149,(R u63 Z1547 63),(R u63 Z1547 63)⟩,Z2234⟩,⟨⟨Z421,(R u57 Z3112 57),Z421,Z421⟩,⟨(R u70 Z1091 70),Z3942,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1727,Z2348⟩,⟨⟨Z575,Z3378,Z575,Z575⟩,⟨(R Z1292 u58 58),Z4008,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R (R Z1875 u5 5) u53 53),(R Z2482 u128 128)⟩,⟨⟨Z735,Z3602,Z735,Z735⟩,⟨Z1415,Z4078,Z1415,Z1415⟩,Z2048,Z2661⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2839,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z967,Z3879,Z967,Z967⟩,(R Z1586 u127 127),Z2256⟩,⟨⟨Z460,(R (R Z3210 u122 122) u128 128),Z460,Z460⟩,⟨(R u7 Z1126 7),Z3958,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1760,Z2369⟩,⟨⟨Z613,Z3432,Z613,Z613⟩,⟨Z1336,Z4026,Z1336,Z1336⟩,(R u6 Z1912 6),Z2557⟩,⟨⟨Z789,Z3689,Z789,Z789⟩,⟨Z1456,Z4095,Z1456,Z1456⟩,Z2117,Z2684⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2898,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z3907,Z998,Z998⟩,(R Z1635 u128 128),Z2273⟩,⟨⟨Z495,(R u64 Z3276 64),Z495,Z495⟩,⟨Z1164,Z3974,Z1164,Z1164⟩,Z1797,(R u63 Z2394 63)⟩,⟨⟨(R u6 Z648 6),Z3512,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1377,(R Z4043 u53 53),Z1377,Z1377⟩,(R u70 Z1950 70),Z2594⟩,⟨⟨Z854,Z3735,Z854,Z854⟩,⟨Z1492,Z4113,Z1492,Z1492⟩,Z2158,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2783,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z896,Z3792,Z896,Z896⟩,⟨Z1525,(R Z4135 u53 53),Z1525,Z1525⟩,(R Z2218 u105 105)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u123 (R u121 Z3040 121) 123),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1054 u69 69),Z3927,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1701,Z2329⟩,⟨⟨Z552,Z3335,Z552,Z552⟩,⟨(R u57 Z1231 57),Z3996,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1839,Z2450⟩,⟨⟨(R u7 Z703 7),Z3575,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1403,Z4065,Z1403,Z1403⟩,(R u71 Z2002 71),Z2649⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2803,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z933,Z3860,Z933,Z933⟩,⟨(R u63 Z1553 63),Z4154,(R u63 Z1553 63),(R u63 Z1553 63)⟩,Z2238⟩,⟨⟨Z433,Z3158,Z433,Z433⟩,⟨(R u70 Z1099 70),Z3946,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1736,Z2356⟩,⟨⟨Z579,Z3385,Z579,Z579⟩,⟨Z1307,Z4012,Z1307,Z1307⟩,Z1883,(R Z2486 u128 128)⟩,⟨⟨Z763,Z3641,Z763,Z763⟩,⟨Z1419,Z4082,Z1419,Z1419⟩,Z2059,Z2666⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z2854 u127 127),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z975,Z3883,Z975,Z975⟩,Z1595,Z2260⟩,⟨⟨Z469,(R u63 (R Z3237 u59 59) 63),Z469,Z469⟩,⟨(R u71 Z1139 71),Z3962,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1773,Z2376⟩,⟨⟨Z622,Z3441,Z622,Z622⟩,⟨(R Z1346 u59 59),Z4030,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1921 6),(R Z2565 u58 58)⟩,⟨⟨(R u1 Z798 1),Z3708,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4099,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2122,Z2688⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z2907 u128 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z3911,Z1002,Z1002⟩,(R Z1639 u128 128),Z2289⟩,⟨⟨Z503,(R u64 Z3280 64),Z503,Z503⟩,⟨Z1193,Z3980,Z1193,Z1193⟩,Z1803,(R u63 Z2399 63)⟩,⟨⟨(R u70 Z661 70),Z3519,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1381,Z4048,Z1381,Z1381⟩,(R u7 Z1962 7),Z2613⟩,⟨⟨Z863,Z3749,Z863,Z863⟩,⟨Z1500,Z4117,Z1500,Z1500⟩,(R (R Z2167 u105 105) u122 122),(R (R Z2747 u113 113) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2753,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z3775,Z875,Z875⟩,⟨Z1511,Z4123,Z1511,Z1511⟩,Z2179⟩,⟨⟨(R u71 Z311 71),(R u57 Z2923 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z3916,Z1032,Z1032⟩,(R u1 Z1650 1),Z2302⟩,⟨⟨Z512,Z3317,Z512,Z512⟩,⟨Z1202,Z3985,Z1202,Z1202⟩,Z1822,Z2412⟩,⟨⟨(R u70 Z673 70),Z3546,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1386,Z4053,Z1386,Z1386⟩,(R u7 Z1976 7),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2788,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z903,Z3823,Z903,Z903⟩,⟨Z1533,Z4141,Z1533,Z1533⟩,Z2227⟩,⟨⟨(R u1 Z379 1),(R u123 Z3086 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z3932,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1715,Z2336⟩,⟨⟨Z561,Z3352,Z561,Z561⟩,⟨Z1270,Z4001,Z1270,Z1270⟩,Z1846,Z2466⟩,⟨⟨(R u71 Z721 71),Z3582,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1408,Z4070,Z1408,Z1408⟩,Z2016,Z2654⟩⟩,⟨⟨⟨Z164,(R u63 Z2823 63),Z164,Z164⟩,⟨Z947,Z3866,Z947,Z947⟩,⟨Z1566,(R Z4160 u53 53),Z1566,Z1566⟩,Z2243⟩,⟨⟨Z443,Z3178,Z443,Z443⟩,⟨Z1110,Z3951,Z1110,Z1110⟩,Z1745,Z2361⟩,⟨⟨Z596,Z3413,Z596,Z596⟩,⟨(R (R Z1320 u89 89) u122 122),Z4019,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1892,(R u57 Z2502 57)⟩,⟨⟨Z775,Z3656,Z775,Z775⟩,⟨Z1425,Z4087,Z1425,Z1425⟩,(R u57 Z2072 57),Z2677⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2886,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z3900,Z986,Z986⟩,Z1619,Z2265⟩,⟨⟨Z477,(R u64 (R u63 Z3269 63) 64),Z477,Z477⟩,⟨(R u71 Z1150 71),Z3967,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1780,Z2381⟩,⟨⟨Z633,Z3471,Z633,Z633⟩,⟨Z1365,Z4036,Z1365,Z1365⟩,(R u70 Z1938 70),Z2583⟩,⟨⟨(R u65 Z821 65),Z3716,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1481,Z4105,Z1481,Z1481⟩,Z2135,Z2693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2770,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3782,Z882,Z882⟩,⟨Z1516,(R Z4127 u53 53),Z1516,Z1516⟩,(R Z2193 u59 59)⟩,⟨⟨Z315,(R u57 Z2927 57),Z315,Z315⟩,⟨Z1039,Z3920,Z1039,Z1039⟩,(R u65 Z1673 65),Z2317⟩,⟨⟨Z525,Z3321,Z525,Z525⟩,⟨Z1212,Z3989,Z1212,Z1212⟩,Z1827,Z2421⟩,⟨⟨(R u70 Z679 70),Z3564,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1390,Z4057,Z1390,Z1390⟩,(R u71 Z1988 71),(R u123 Z2629 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2793,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z916,Z3837,Z916,Z916⟩,⟨(R u63 Z1541 63),Z4145,(R u63 Z1541 63),(R u63 Z1541 63)⟩,Z2231⟩,⟨⟨(R u65 Z399 65),(R (R Z3104 u122 122) u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z3936,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1722,Z2341⟩,⟨⟨Z569,Z3373,Z569,Z569⟩,⟨Z1277,(R Z4005 u53 53),Z1277,Z1277⟩,Z1850,Z2474⟩,⟨⟨(R u71 Z729 71),Z3595,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1412,Z4074,Z1412,Z1412⟩,Z2042,Z2658⟩⟩,⟨⟨⟨Z190,Z2835,Z190,Z190⟩,⟨Z951,Z3875,Z951,Z951⟩,(R Z1583 u127 127),Z2253⟩,⟨⟨Z454,(R (R (R Z3206 u122 122) u125 125) u128 128),Z454,Z454⟩,⟨(R u7 Z1120 7),Z3955,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1751,Z2366⟩,⟨⟨Z609,Z3424,Z609,Z609⟩,⟨Z1328,Z4023,Z1328,Z1328⟩,(R Z1902 u69 69),Z2547⟩,⟨⟨Z784,Z3665,Z784,Z784⟩,⟨Z1451,Z4092,Z1451,Z1451⟩,(R u57 Z2080 57),Z2681⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2892,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z990,Z3904,Z990,Z990⟩,Z1627,Z2269⟩,⟨⟨Z484,(R u64 (R u63 Z3273 63) 64),Z484,Z484⟩,⟨(R u71 Z1156 71),Z3971,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1794,(R u63 Z2388 63)⟩,⟨⟨(R u6 Z642 6),Z3501,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1369 u89 89),Z4040,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u70 Z1946 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z845,Z3722,Z845,Z845⟩,⟨Z1487,Z4109,Z1487,Z1487⟩,(R Z2142 u58 58),Z2697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z3787,Z892,Z892⟩,⟨Z1520,Z4132,Z1520,Z1520⟩,(R u123 Z2202 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u123 (R u121 Z3028 121) 123),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1048,Z3924,Z1048,Z1048⟩,Z1695,(R Z2326 u125 125)⟩,⟨⟨Z549,Z3328,Z549,Z549⟩,⟨(R u57 Z1225 57),Z3993,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1836,(R Z2433 u127 127)⟩,⟨⟨(R u7 Z691 7),Z3570,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1395,Z4061,Z1395,Z1395⟩,(R u71 Z1997 71),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2800,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z3854,Z928,Z928⟩,⟨(R u63 Z1549 63),Z4150,(R u63 Z1549 63),(R u63 Z1549 63)⟩,Z2235⟩,⟨⟨Z424,(R u63 (R u57 Z3117 57) 63),Z424,Z424⟩,⟨(R u70 Z1093 70),Z3943,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1730,Z2351⟩,⟨⟨Z576,Z3380,Z576,Z576⟩,⟨(R Z1293 u58 58),Z4009,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1879,Z2483⟩,⟨⟨Z739,Z3613,Z739,Z739⟩,⟨Z1416,Z4079,Z1416,Z1416⟩,Z2049,Z2662⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2844,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z972,Z3880,Z972,Z972⟩,Z1587,Z2257⟩,⟨⟨Z463,(R u64 (R u63 Z3219 63) 64),Z463,Z463⟩,⟨(R u7 Z1127 7),Z3959,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1763,Z2371⟩,⟨⟨Z616,Z3433,Z616,Z616⟩,⟨Z1339,(R Z4027 u53 53),Z1339,Z1339⟩,(R u6 Z1915 6),Z2560⟩,⟨⟨Z790,Z3691,Z790,Z790⟩,⟨Z1457,Z4096,Z1457,Z1457⟩,Z2118,Z2685⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2901,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z3908,Z999,Z999⟩,(R Z1636 u128 128),Z2274⟩,⟨⟨Z496,(R u64 Z3277 64),Z496,Z496⟩,⟨Z1174,Z3975,Z1174,Z1174⟩,Z1798,Z2395⟩,⟨⟨(R u6 Z650 6),Z3514,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1378,Z4044,Z1378,Z1378⟩,(R u70 Z1951 70),Z2601⟩,⟨⟨Z856,Z3737,Z856,Z856⟩,⟨Z1493,Z4114,Z1493,Z1493⟩,Z2161,Z2730⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2784,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z897,Z3810,Z897,Z897⟩,⟨Z1526,Z4136,Z1526,Z1526⟩,Z2223⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u123 (R u121 Z3041 121) 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1056 u69 69),Z3928,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1704,Z2330⟩,⟨⟨Z553,Z3337,Z553,Z553⟩,⟨(R u57 Z1232 57),Z3997,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1841,Z2457⟩,⟨⟨(R u7 Z706 7),Z3577,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1404,Z4066,Z1404,Z1404⟩,(R u71 Z2003 71),Z2650⟩⟩,⟨⟨⟨Z141,Z2804,Z141,Z141⟩,⟨Z935,Z3861,Z935,Z935⟩,⟨Z1561,Z4155,Z1561,Z1561⟩,Z2239⟩,⟨⟨Z434,(R u64 Z3160 64),Z434,Z434⟩,⟨(R u70 Z1100 70),Z3947,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1741,Z2357⟩,⟨⟨Z580,Z3386,Z580,Z580⟩,⟨Z1312,Z4015,Z1312,Z1312⟩,Z1884,(R Z2487 u128 128)⟩,⟨⟨Z768,Z3644,Z768,Z768⟩,⟨Z1420,Z4083,Z1420,Z1420⟩,Z2060,Z2667⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z2857 u127 127),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z976,Z3884,Z976,Z976⟩,Z1614,Z2261⟩,⟨⟨Z471,(R u64 (R u63 Z3265 63) 64),Z471,Z471⟩,⟨(R u71 Z1142 71),Z3963,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1774,Z2377⟩,⟨⟨Z625,Z3445,Z625,Z625⟩,⟨(R Z1347 u59 59),Z4032,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1923 6),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z802 1),Z3710,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4100,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2124,Z2689⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2908,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z3912,Z1003,Z1003⟩,Z1640,Z2297⟩,⟨⟨Z504,(R u64 Z3281 64),Z504,Z504⟩,⟨Z1194,Z3981,Z1194,Z1194⟩,Z1814,(R u63 Z2401 63)⟩,⟨⟨(R u70 Z664 70),Z3521,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1382,Z4049,Z1382,Z1382⟩,(R u7 Z1965 7),(R Z2615 u59 59)⟩,⟨⟨Z866,Z3754,Z866,Z866⟩,⟨Z1505,(R Z4118 u53 53),Z1505,Z1505⟩,(R (R Z2168 u105 105) u122 122),(R (R Z2748 u113 113) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459143 ok2459143)
