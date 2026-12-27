import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 111225898279995991999184976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137507) (lf 3539325) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117047) (lf 136904298930329)) (node (node (lf 1695919) (lf 140203706269886) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 1916935) (lf 11879686315) (lf 11879686315)) (lf 1679557) (lf 123710025195679)) (node (node (lf 31338296188937) (lf 3260685) (lf 31338296188937) (lf 31338296188937)) (node (lf 12685090981) (lf 136350717116456) (lf 12685090981) (lf 12685090981)) (lf 129206509461699) (lf 15637979301)) (node (node (lf 10805829787) (lf 3227975) (lf 10805829787) (lf 10805829787)) (node (lf 1414164371881811994) (lf 138553498501216) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 132506252353743) (lf 129207851638955))) (node (node (node (lf 1122437) (lf 9445818463007429755056) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 12214255621) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1581121) (lf 999920078253801626)) (node (node (lf 10134659219) (lf 70926889525313) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 12482723857) (lf 4228243495) (lf 4228243495)) (lf 118211393151171) (lf 9371954918371161129118)) (node (node (lf 7969822190145161560200) (lf 3211543) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11437260579666835849238) (lf 109963645616186) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432139) (lf 128108608643239)) (node (node (lf 53330676293661) (lf 3424599) (lf 53330676293661) (lf 53330676293661)) (node (lf 855786745484361882) (lf 139654889193596) (lf 855786745484361882) (lf 855786745484361882)) (lf 120960776175764) (lf 15906726061))) (node (node (node (lf 110512261243017) (lf 136904768684216) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 16107044869) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744817) (lf 14832853197)) (node (node (lf 10537345173) (lf 141304224751857) (lf 10537345173) (lf 10537345173)) (node (lf 62126769446959) (lf 16107044881) (lf 62126769446959) (lf 62126769446959)) (lf 99135754527523827993837576) (lf 123710025179297)) (node (node (lf 837756402579759250) (lf 3227941) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953558553) (lf 131954281152576) (lf 35737953558553) (lf 35737953558553)) (lf 5302214727) (lf 57731273269289)) (node (node (lf 1335331) (lf 3514795) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 118761685827734) (lf 69826572574767))) (node (node (node (lf 1417373) (lf 1153060608667254972) (lf 1417373) (lf 1417373)) (node (lf 129205167038635) (lf 12214255623) (lf 129205167038635) (lf 129205167038635)) (lf 13356277955) (lf 69825498701915)) (node (node (lf 100615985504407) (lf 3162371) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855301943827497287824) (lf 126454038577176) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262142083443769540) (lf 1925347)) (node (node (lf 14832378013) (lf 3473719) (lf 14832378013) (lf 14832378013)) (node (lf 101717107875993) (lf 15705227350) (lf 101717107875993) (lf 101717107875993)) (lf 8781650092566125297862) (lf 16175145161)) (node (node (lf 11342749859) (lf 3482023) (lf 11342749859) (lf 11342749859)) (lf 35738356211743) (lf 16711885015) (lf 131407411994799)))) (node (node (node (node (lf 1204359) (lf 141303419363565) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 3441023) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309471) (lf 52233044189259)) (node (node (lf 270353) (lf 70927023841377) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 16643981319) (lf 11879686309) (lf 11879686309)) (lf 47834058006599) (lf 140202833862863)) (node (node (lf 84628054252196339615170568) (lf 3211535) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103366442500260) (lf 105565330604086) (lf 103366442500260) (lf 103366442500260)) (lf 1053955576194228418) (lf 127558517031076)) (node (node (lf 10671579287) (lf 3424585) (lf 10671579287) (lf 10671579287)) (node (lf 105016045559979) (lf 136354877866086) (lf 105016045559979) (lf 105016045559979)) (lf 8265082710607389065360) (lf 1062978719843958954))) (node (node (node (lf 1105927) (lf 2039929) (lf 1105927) (lf 1105927)) (node (lf 89462576903014139050622984) (lf 12885991488) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 96716463925156082222497824) (lf 53332555817037)) (node (node (lf 12013723795) (lf 70926620958785) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 13422362641) (lf 11879702695) (lf 11879702695)) (lf 7896134315035445444742) (lf 53332690051105)) (node (node (lf 50031738707987) (lf 3424537) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015777091735) (lf 126456320278586) (lf 105015777091735) (lf 105015777091735)) (lf 14027432133) (lf 131407143297191)) (node (node (lf 87046201075363972919820304) (lf 3359067) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723839311931) (lf 1540282755513507910) (lf 16175177933))) (node (node (node (lf 237585) (lf 8389500989) (lf 237585) (lf 237585)) (node (lf 8560118009301034123428) (lf 16912449541) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728433) (lf 139103053766813)) (node (node (lf 30238247673875) (lf 141304224686273) (lf 30238247673875) (lf 30238247673875)) (node (lf 62126769446953) (lf 16912449553) (lf 62126769446953) (lf 62126769446953)) (lf 119310502125765) (lf 141302345474265)) (node (node (lf 1286173) (lf 3375401) (lf 1286173) (lf 1286173)) (node (lf 66524279136281) (lf 117661166649416) (lf 66524279136281) (lf 66524279136281)) (lf 7449731143) (lf 66527500509225)) (node (node (lf 11208532131) (lf 3457383) (lf 11208532131) (lf 11208532131)) (lf 16980123837) (lf 53332287348809) (lf 13503584176538181550126))) (node (node (node (lf 253969) (lf 1720445434923434046) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 12885426183) (lf 129205167022243) (lf 129205167022243)) (lf 15235342531) (lf 69825498701903)) (node (node (lf 118208171532435) (lf 3227907) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466515) (lf 138548666662936) (lf 1466515) (lf 1466515)) (lf 8560262142083443769480) (lf 15504007363)) (node (node (lf 8117414157133615939732) (lf 3440955) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953526425) (lf 139652339056726) (lf 12953526425) (lf 12953526425)) (lf 62127843434569) (lf 15638012073)) (node (node (lf 1351843) (lf 3375481) (lf 1351843) (lf 1351843)) (lf 34638576148511) (lf 123709622509721) (lf 140203773452463)))) (node (node (node (node (lf 1597587) (lf 141303419347121) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 1105925) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833775) (lf 1558297154291458122)) (node (node (lf 1319057) (lf 70927023808577) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 17046683655) (lf 15906218149) (lf 15906218149)) (lf 56630687948871) (lf 122610245099679)) (node (node (lf 119307280507029) (lf 3326223) (lf 119307280507029) (lf 119307280507029)) (node (lf 103366442385556) (lf 123157516910646) (lf 103366442385556) (lf 103366442385556)) (lf 5167996997) (lf 61029808136231)) (node (node (lf 14966579351) (lf 3162443) (lf 14966579351) (lf 14966579351)) (node (lf 103916399583387) (lf 16644915320) (lf 103916399583387) (lf 103916399583387)) (lf 14832836805) (lf 68727060930605))) (node (node (node (lf 581639) (lf 13872528070709319761976) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582280) (lf 14630469637) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96718788228421268019740704) (lf 68725718605853)) (node (node (lf 1243008891726479364) (lf 141304359002337) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12819226795) (lf 14630469649) (lf 12819226795) (lf 12819226795)) (lf 8486466157489704943750) (lf 106390194929471084095471648)) (node (node (lf 120407194837147) (lf 3162395) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642742935) (lf 138550948364346) (lf 105015642742935) (lf 105015642742935)) (lf 15906480325) (lf 1071984270166769830)) (node (node (lf 123705863938201) (lf 3277149) (lf 123705863938201) (lf 123705863938201)) (lf 11658900734477227884572) (lf 12617996333166656798742) (lf 16980484301))) (node (node (node (lf 630813) (lf 141304224653533) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 139271) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545760) (lf 139103322218701)) (node (node (lf 47832447000599) (lf 141303956119745) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607919) (lf 92369177608216) (lf 132504104607919) (lf 132504104607919)) (lf 128107668906183) (lf 123709622460577)) (node (node (lf 6241394717) (lf 3522857) (lf 6241394717) (lf 6241394717)) (node (lf 66524279021593) (lf 15705112648) (lf 66524279021593) (lf 66524279021593)) (lf 14966989007) (lf 15638257833)) (node (node (lf 11476983971) (lf 3342701) (lf 11476983971) (lf 11476983971)) (lf 16980091037) (lf 48934106505241) (lf 132507192090799))) (node (node (node (lf 1302673) (lf 141304358887647) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 14362001415) (lf 1417261) (lf 1417261)) (lf 1459208065340948484) (lf 52232909938719)) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824099) (lf 105564391079976) (lf 12550824099) (lf 12550824099)) (lf 1486230763086635074) (lf 15906709731)) (node (node (lf 4228128799) (lf 3408193) (lf 4228128799) (lf 4228128799)) (node (lf 16711622809) (lf 131956025983066) (lf 16711622809) (lf 16711622809)) (lf 62128917192781) (lf 9150666052579047833768)) (node (node (lf 1417381) (lf 3473785) (lf 1417381) (lf 1417381)) (lf 69823216672815) (lf 15101272265) (lf 9372022478413690945710)))) (node (node (node (node (lf 73733) (lf 9445818464107210014896) (lf 73733) (lf 73733)) (node (lf 6715398561535624495238) (lf 1089553) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588751548574) (lf 122610379350171)) (node (node (lf 1543675923) (lf 70926889590897) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 11274616849) (lf 3288719399) (lf 3288719399)) (lf 127007083520195) (lf 140202699579551)) (node (node (lf 7969714099905612644488) (lf 3195157) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437260579666835849238) (lf 136351656640566) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315529805) (lf 13208364209916567142438)) (node (node (lf 53328528793625) (lf 3211601) (lf 53328528793625) (lf 53328528793625)) (node (lf 855787295844221098) (lf 138554572243056) (lf 855787295844221098) (lf 855787295844221098)) (lf 14765719748) (lf 132507057873101))) (node (node (node (lf 1630343) (lf 136904835801273) (lf 1630343) (lf 1630343)) (node (lf 101716705222823) (lf 15435874309) (lf 101716705222823) (lf 101716705222823)) (lf 106115691389105) (lf 15101305051)) (node (node (lf 10537312403) (lf 141304358969537) (lf 10537312403) (lf 10537312403)) (node (lf 16040583343) (lf 15435874321) (lf 16040583343) (lf 16040583343)) (lf 44535120453641) (lf 141302345490653)) (node (node (lf 102815008776339) (lf 3178785) (lf 102815008776339) (lf 102815008776339)) (node (lf 855785096552431766) (lf 119859653066816) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436465227) (lf 62129454243913)) (node (node (lf 8264866511433774596240) (lf 3408225) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472891) (lf 119311441649815) (lf 69826572574823))) (node (node (node (lf 1679505) (lf 140754468831452) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 10200743943) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 9298167940976811278492)) (node (node (lf 84022336846697872777953286) (lf 9482770506747171569856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607913) (lf 109961363914776) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035269) (lf 9445746397716005126304)) (node (node (lf 12684861595) (lf 3309873) (lf 12684861595) (lf 12684861595)) (node (lf 16711622839) (lf 139651399532616) (lf 16711622839) (lf 16711622839)) (lf 16040714443) (lf 136904835915977)) (node (node (lf 8338730055520019054755) (lf 3375473) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244527) (lf 66526963769369) (lf 140203907735759))) (node (node (node (lf 1433735) (lf 140754603065566) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 15033171975) (lf 7315267629) (lf 7315267629)) (lf 1614019) (lf 105784551419033653416149022)) (node (node (lf 1253401) (lf 3227913) (lf 1253401) (lf 1253401)) (node (lf 12416606357) (lf 123156577386536) (lf 12416606357) (lf 12416606357)) (lf 120410282221763) (lf 15906660517)) (node (node (lf 4228112407) (lf 3522881) (lf 4228112407) (lf 4228112407)) (node (lf 136901614182553) (lf 126458870415456) (lf 136901614182553) (lf 136901614182553)) (lf 101553901350691461298487312) (lf 130307900137643)) (node (node (lf 56627600613411) (lf 3219847) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405471) (lf 14564270233) (lf 62129856913489))))) (node (node (node (node (node (lf 1204357) (lf 111225898279995991999184944) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 3359103) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117039) (lf 136903761928345)) (node (node (lf 927837191354318982) (lf 2105473) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 1917063) (lf 11611234469) (lf 11611234469)) (lf 1630279) (lf 123710025162959)) (node (node (lf 84626873552489231146975240) (lf 3293453) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685090965) (lf 138549740404776) (lf 12685090965) (lf 12685090965)) (lf 129207314800843) (lf 15906414757)) (node (node (lf 10805829783) (lf 3342663) (lf 10805829783) (lf 10805829783)) (node (lf 11584834534455803985946) (lf 139653010145376) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132505178579145) (lf 1071986469458690250))) (node (node (node (lf 1220741) (lf 1859763) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 12214902838) (lf 1384489) (lf 1384489)) (lf 35738356260921) (lf 120960977551514)) (node (node (lf 10403094675) (lf 70926889394241) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 12483436602) (lf 7449468967) (lf 7449468967)) (lf 127007486173379) (lf 9371954918370892693662)) (node (node (lf 1269787) (lf 3277079) (lf 1269787) (lf 1269787)) (node (lf 1396149973036613654) (lf 117660227125306) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 13758980293) (lf 131407277777095)) (node (node (lf 53330676293657) (lf 3473751) (lf 53330676293657) (lf 53330676293657)) (lf 1548349) (lf 1761367) (lf 139104127639757))) (node (node (node (lf 6198790635083801870468) (lf 1153058409375531192) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 16107217008) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744801) (lf 16980353243)) (node (node (lf 1253525) (lf 141304224751841) (lf 1253525) (lf 1253525)) (node (lf 35737416605737) (lf 16107315312) (lf 35737416605737) (lf 35737416605737)) (lf 99135754527527676485877768) (lf 141302345490641)) (node (node (lf 981871590655615122) (lf 3309861) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524816023607) (lf 136352327729216) (lf 66524816023607) (lf 66524816023607)) (lf 6375989323) (lf 66528037642313)) (node (node (lf 2617548835) (lf 3539297) (lf 2617548835) (lf 2617548835)) (lf 139100906021021) (lf 999917878962077846) (lf 69826438291535))) (node (node (node (lf 1679517) (lf 2089087) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 12214919222) (lf 102816082649251) (lf 102816082649251)) (lf 13624713411) (lf 53332690034719)) (node (node (lf 118208171548823) (lf 3187075) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499315) (lf 15704719384) (lf 1499315) (lf 1499315)) (lf 7969930299079227113608) (lf 1859779)) (node (node (lf 12684861589) (lf 3506487) (lf 12684861589) (lf 12684861589)) (node (lf 136901614297257) (lf 131955757547606) (lf 136901614297257) (lf 136901614297257)) (lf 1712209) (lf 16175145129)) (node (node (lf 11342749859) (lf 3506545) (lf 11342749859) (lf 11342749859)) (lf 69823350956087) (lf 14564384921) (lf 140203773485263)))) (node (node (node (node (lf 1335431) (lf 141303419363561) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 3473791) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866551) (lf 52233044189211)) (node (node (lf 401425) (lf 70927023841345) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 16644104312) (lf 12685025453) (lf 12685025453)) (lf 56630151028807) (lf 140202833862815)) (node (node (lf 84628054252200188107210760) (lf 3244303) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103366442500244) (lf 109963377180726) (lf 103366442500244) (lf 103366442500244)) (lf 1053962173398221003) (lf 129757540286628)) (node (node (lf 12819095707) (lf 3457353) (lf 12819095707) (lf 12819095707)) (node (lf 105016045559963) (lf 138553901154406) (lf 105016045559963) (lf 105016045559963)) (lf 8855378520966094717072) (lf 1071985919098699946))) (node (node (node (lf 73735) (lf 8658034777) (lf 73735) (lf 73735)) (node (lf 89464347826477860678582308) (lf 13422862408) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 96718788228421268288241712) (lf 68725987057755)) (node (node (lf 12013756563) (lf 70926084087873) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 13422960712) (lf 12819243183) (lf 12819243183)) (lf 8486430125394151096454) (lf 53332689952801)) (node (node (lf 10404224882845128286226) (lf 3473689) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101717107859607) (lf 15704997946) (lf 101717107859607) (lf 101717107859607)) (lf 14832771277) (lf 1071984270166999238)) (node (node (lf 106113677910169) (lf 3391835) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 12617996333166656798742) (lf 16175177901))) (node (node (node (lf 368657) (lf 8389369917) (lf 368657) (lf 368657)) (node (lf 8560081976655523119240) (lf 16912523388) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728417) (lf 15101305037)) (node (node (lf 47830433718291) (lf 141304224555201) (lf 47830433718291) (lf 47830433718291)) (node (lf 91882494649641645491191824) (lf 16912621692) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128106595147973) (lf 141302345474257)) (node (node (lf 2214830107) (lf 3424553) (lf 2214830107) (lf 2214830107)) (node (lf 35737953443865) (lf 119860189937736) (lf 35737953443865) (lf 35737953443865)) (lf 7449862223) (lf 16175145191)) (node (node (lf 11476967587) (lf 3506535) (lf 11476967587) (lf 11476967587)) (lf 139101174472877) (lf 66526963769431) (lf 132507192090855))) (node (node (node (lf 385041) (lf 1720445434923302974) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 12886007872) (lf 837765199746654370) (lf 837765199746654370)) (lf 15235375299) (lf 69825498701855)) (node (node (lf 118209782145171) (lf 3326211) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550856883) (lf 139648178307096) (lf 12550856883) (lf 12550856883)) (lf 8560262142083443753096) (lf 15504007331)) (node (node (lf 1302559) (lf 3277117) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 123159932829786) (lf 16711688377) (lf 16711688377)) (lf 62128917192783) (lf 136905372803273)) (node (node (lf 11611218085) (lf 3408249) (lf 11611218085) (lf 11611218085)) (lf 69823216705591) (lf 136903762043081) (lf 8855513644349823500462)))) (node (node (node (node (lf 1597603) (lf 141303419314385) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 1089543) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833759) (lf 1558297154291458074)) (node (node (lf 1450129) (lf 70927023743073) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 17046757502) (lf 15906349229) (lf 15906349229)) (lf 98531217821735768159698950) (lf 140202699612367)) (node (node (lf 119309428007063) (lf 3358995) (lf 119309428007063) (lf 119309428007063)) (node (lf 1499191) (lf 126456051843126) (lf 1499191) (lf 1499191)) (lf 7315497035) (lf 1612349146718330950)) (node (node (lf 14966841503) (lf 3195211) (lf 14966841503) (lf 14966841503)) (node (lf 105015911276715) (lf 16913350780) (lf 105015911276715) (lf 105015911276715)) (lf 14832836757) (lf 1639378441399271468))) (node (node (node (lf 1122439) (lf 141303956185305) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678565896) (lf 14630821978) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 96718788228420168508112928) (lf 68725987057741)) (node (node (lf 86321931657363) (lf 141304359002305) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 14630920282) (lf 16040452267) (lf 16040452267)) (lf 1646665) (lf 106390194929471083827036192)) (node (node (lf 102814874558611) (lf 3277083) (lf 102814874558611) (lf 102814874558611)) (node (lf 855785096552530086) (lf 139650460008506) (lf 855785096552530086) (lf 855785096552530086)) (lf 15906611405) (lf 1071983720075411622)) (node (node (lf 123708011454621) (lf 3318163) (lf 123708011454621) (lf 123708011454621)) (lf 12953559227) (lf 1540282755446259734) (lf 16980484269))) (node (node (node (lf 9887797121271134814212) (lf 141304224653501) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 1187847) (lf 1400875) (lf 1400875)) (lf 9445602264933595480224) (lf 139103322218653)) (node (node (lf 47830836371475) (lf 141303419248833) (lf 47830836371475) (lf 47830836371475)) (node (lf 106114751766697) (lf 100065759117336) (lf 106114751766697) (lf 106114751766697)) (lf 119310502125705) (lf 9445746397716005191888)) (node (node (lf 4093878293) (lf 3195179) (lf 4093878293) (lf 4093878293)) (node (lf 12953526455) (lf 131954818023496) (lf 12953526455) (lf 12953526455)) (lf 16040730831) (lf 136905372803303)) (node (node (lf 12013854883) (lf 3285391) (lf 12013854883) (lf 12013854883)) (lf 9298023808194401632412) (lf 66526426882073) (lf 140203907735783))) (node (node (node (lf 1433745) (lf 141304358887615) (lf 1433745) (lf 1433745)) (node (lf 3288703019) (lf 14362402902) (lf 3288703019) (lf 3288703019)) (lf 13490495683) (lf 69825364451359)) (node (node (lf 7896026202252887867526) (lf 3514795) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824083) (lf 109962437656616) (lf 12550824083) (lf 12550824083)) (lf 113813212455107) (lf 15638225093)) (node (node (lf 6375612447) (lf 3440961) (lf 6375612447) (lf 6375612447)) (node (lf 106115288604825) (lf 136354072559706) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192777) (lf 131407546245323)) (node (node (lf 1368103) (lf 3506553) (lf 1368103) (lf 1368103)) (lf 69823216672799) (lf 16711950553) (lf 1974385)))) (node (node (node (node (lf 172037) (lf 8892402629997261095088) (lf 172037) (lf 172037)) (node (lf 8486285992611741450374) (lf 1187973) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751483038) (lf 122610245001371)) (node (node (lf 1812111379) (lf 70926889590881) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 11275477032) (lf 4228259887) (lf 4228259887)) (lf 118211393167559) (lf 9371954918371161194702)) (node (node (lf 7969822190145161576596) (lf 3227925) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1396149973103861798) (lf 138550679928886) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 6241755205) (lf 1612349146650951718)) (node (node (lf 53330676293663) (lf 3342673) (lf 53330676293663) (lf 53330676293663)) (node (lf 855787295844221082) (lf 139654083887216) (lf 855787295844221082) (lf 855787295844221082)) (lf 14765719700) (lf 132507057873069))) (node (node (node (lf 1122313) (lf 140754200363224) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 15436128358) (lf 128104984289447) (lf 128104984289447)) (lf 106115691389089) (lf 123709890977997)) (node (node (lf 10537312403) (lf 141304358904033) (lf 10537312403) (lf 10537312403)) (node (lf 1450033) (lf 15436226662) (lf 1450033) (lf 1450033)) (lf 99135754527527676485877828) (lf 123710025212065)) (node (node (lf 120407194820755) (lf 3277089) (lf 120407194820755) (lf 120407194820755)) (node (lf 855784546461073558) (lf 123158187999296) (lf 855784546461073558) (lf 855784546461073558)) (lf 5436465223) (lf 62129454243881)) (node (node (lf 8265006124671624773776) (lf 3440993) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12685107373) (lf 122609976533143) (lf 62129856897103))) (node (node (node (lf 1286277) (lf 140754468831420) (lf 1286277) (lf 1286277)) (node (lf 129204361732267) (lf 10201653272) (lf 129204361732267) (lf 129204361732267)) (lf 4765294659) (lf 1826911)) (node (node (lf 84023517546408279781031942) (lf 9482770506746634698944) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7084346957107568115856) (lf 117657945423896) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107668906181) (lf 9445746397715736690848)) (node (node (lf 14832345243) (lf 3359031) (lf 14832345243) (lf 14832345243)) (node (lf 106115288719529) (lf 119861129461846) (lf 106115288719529) (lf 106115288719529)) (lf 14966972615) (lf 136904835915945)) (node (node (lf 1351717) (lf 3408241) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 66526426767385) (lf 140203907735727))) (node (node (node (lf 1695879) (lf 140754603065534) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 15033491552) (lf 4094009381) (lf 4094009381)) (lf 13758963909) (lf 123710025195735)) (node (node (lf 18143619768329) (lf 3178765) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685041829) (lf 126455112319016) (lf 12685041829) (lf 12685041829)) (lf 129206375243971) (lf 15235326117)) (node (node (lf 6375596055) (lf 3547567) (lf 6375596055) (lf 6375596055)) (node (lf 9150449853405433495704) (lf 15705309280) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 123709085573325) (lf 131407411962059)) (node (node (lf 30239724216359) (lf 3391869) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117051) (lf 16711884953) (lf 62129856716849))))) (node (node (node (node (node (lf 1335429) (lf 111225898279995991730552880) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 3383707) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200686117023) (lf 9150593986187843141784)) (node (node (lf 1187857) (lf 70927023841401) (lf 1187857) (lf 1187857)) (node (lf 12684992683) (lf 16107044871) (lf 12684992683) (lf 12684992683)) (lf 47833655337027) (lf 140202833862871)) (node (node (lf 84628054144109948558278664) (lf 3326221) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12416491669) (lf 139649252048936) (lf 12416491669) (lf 12416491669)) (lf 129207314768067) (lf 129757943185604)) (node (node (lf 12819112095) (lf 3375433) (lf 12819112095) (lf 12819112095)) (node (lf 1414163272302936090) (lf 15705358438) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 132506252353741) (lf 1071986469458690218))) (node (node (node (lf 1351813) (lf 1851570) (lf 1351813) (lf 1351813)) (node (lf 57727649128487) (lf 12482723845) (lf 57727649128487) (lf 57727649128487)) (lf 35738356228129) (lf 122060489179290)) (node (node (lf 12013707411) (lf 70926621089889) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 12885426193) (lf 7449600047) (lf 7449600047)) (lf 127008023044291) (lf 9371950412022486253726)) (node (node (lf 50031738724379) (lf 3375385) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091763) (lf 119859250413626) (lf 105015777091763) (lf 105015777091763)) (lf 14832738507) (lf 131407277777063)) (node (node (lf 87045020344130017658339344) (lf 3490135) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738222026797) (lf 52232775721031) (lf 139104127639725))) (node (node (node (lf 7379382255801213173892) (lf 2072701) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521225897) (lf 16643981317) (lf 128105521225897) (lf 128105521225897)) (lf 106115557171361) (lf 14832853149)) (node (node (lf 1286293) (lf 141304224751809) (lf 1286293) (lf 1286293)) (node (lf 62125695672361) (lf 16643981329) (lf 62125695672361) (lf 62125695672361)) (lf 99135754527527676485861384) (lf 123710025113761)) (node (node (lf 981886983952629915) (lf 3227943) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 31339772715033) (lf 138551351017536) (lf 31339772715033) (lf 31339772715033)) (lf 7449731147) (lf 66528037642281)) (node (node (lf 2886000675) (lf 3359079) (lf 2886000675) (lf 2886000675)) (lf 12953559213) (lf 122060220711062) (lf 69826438291503))) (node (node (node (lf 1679533) (lf 69826438225983) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 12482723847) (lf 129204361715875) (lf 129204361715875)) (lf 15235326147) (lf 69825498701911)) (node (node (lf 118209782161559) (lf 3195139) (lf 118209782161559) (lf 118209782161559)) (node (lf 1532083) (lf 131951596797976) (lf 1532083) (lf 1532083)) (lf 8560226109437932765320) (lf 1859747)) (node (node (lf 14832345237) (lf 3522871) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297241) (lf 136353804124246) (lf 136901614297241) (lf 136901614297241)) (lf 53331750412365) (lf 16712016073)) (node (node (lf 11611185315) (lf 3539313) (lf 11611185315) (lf 11611185315)) (lf 69823350956079) (lf 123709622509769) (lf 140203773485231)))) (node (node (node (node (lf 1597575) (lf 132507192074449) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 3506559) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866543) (lf 51133398212635)) (node (node (lf 663569) (lf 70927023808625) (lf 663569) (lf 663569)) (node (lf 15906250925) (lf 16912449543) (lf 15906250925) (lf 15906250925)) (lf 56630687899719) (lf 122610245099727)) (node (node (lf 84628054252200188107194376) (lf 3260687) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 101167016476820) (lf 117659958689846) (lf 101167016476820) (lf 101167016476820)) (lf 1679437) (lf 129757942939812)) (node (node (lf 14966579355) (lf 3490121) (lf 14966579355) (lf 14966579355)) (node (lf 103916399648939) (lf 139653412798566) (lf 103916399648939) (lf 103916399648939)) (lf 8855446076609906966672) (lf 1941613))) (node (node (node (lf 188423) (lf 8658034745) (lf 188423) (lf 188423)) (node (lf 89464347790445215167578120) (lf 14362001413) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 96718788228421268288241696) (lf 53332555816989)) (node (node (lf 801725406134829203) (lf 141304359002361) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 16040468655) (lf 14362001425) (lf 16040468655) (lf 16040468655)) (lf 8486466154191170060422) (lf 106390194929471084095537232)) (node (node (lf 10404368998033204142098) (lf 3490073) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015642841255) (lf 131953878499386) (lf 105015642841255) (lf 105015642841255)) (lf 15906513101) (lf 1071984270166999206)) (node (node (lf 123708011454623) (lf 3440987) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311917) (lf 1540282755513507862) (lf 139104396091597))) (node (node (node (lf 630801) (lf 68726792364093) (lf 630801) (lf 630801)) (node (lf 8560118005452542083208) (lf 17046683653) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7121298999747529801888) (lf 16980386013)) (node (node (lf 30238650343447) (lf 141303956250849) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030849709) (lf 17046683665) (lf 132503030849709) (lf 132503030849709)) (lf 119311039013063) (lf 141302345474209)) (node (node (lf 4093878299) (lf 3457321) (lf 4093878299) (lf 4093878299)) (node (lf 66524816023593) (lf 123158724870216) (lf 66524816023593) (lf 66524816023593)) (lf 14027448523) (lf 16712016103)) (node (node (lf 12013838499) (lf 3539303) (lf 12013838499) (lf 12013838499)) (lf 139101174472861) (lf 53332287348761) (lf 140203907735787))) (node (node (node (lf 647185) (lf 14093889002892771967038) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 13422362631) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1017924579749298371) (lf 52232909938767)) (node (node (lf 118209782210711) (lf 3350935) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388643) (lf 100066832859176) (lf 12282388643) (lf 12282388643)) (lf 1663051) (lf 15772442819)) (node (node (lf 2214846491) (lf 3350935) (lf 2214846491) (lf 2214846491)) (node (lf 12416524441) (lf 126458467762266) (lf 12416524441) (lf 12416524441)) (lf 53331750395977) (lf 136905372803241)) (node (node (lf 11611218085) (lf 3424633) (lf 11611218085) (lf 11611218085)) (lf 69823216705583) (lf 119311441666201) (lf 9372026984762365821102)))) (node (node (node (node (lf 873787397950718084) (lf 141303419314353) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 1106053) (lf 127005875298467) (lf 127005875298467)) (lf 7084410014100092207262) (lf 1558296054712582170)) (node (node (lf 1712273) (lf 70927023743041) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488486564) (lf 10200743953) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 113812943986883) (lf 140202699612319)) (node (node (lf 88520954912905) (lf 3391763) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772698647) (lf 15704965174) (lf 31339772698647) (lf 31339772698647)) (lf 5436448837) (lf 1612349146718330918)) (node (node (lf 8191210140627843104918) (lf 3342667) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911276699) (lf 17047568510) (lf 105015911276699) (lf 105015911276699)) (lf 14564237461) (lf 16175177963))) (node (node (node (lf 1237127) (lf 141303956185273) (lf 1237127) (lf 1237127)) (node (lf 101716168335525) (lf 15033171973) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421881) (lf 68725987057693)) (node (node (lf 10268876947) (lf 141304358969585) (lf 10268876947) (lf 10268876947)) (node (lf 12819226791) (lf 15033171985) (lf 12819226791) (lf 12819226791)) (lf 48933703852103) (lf 106390194929469984315408416)) (node (node (lf 120407060603027) (lf 3359007) (lf 120407060603027) (lf 120407060603027)) (node (lf 855785096552530070) (lf 109964048269376) (lf 855785096552530070) (lf 855785096552530070)) (lf 8707854109071898132676) (lf 1908841)) (node (node (lf 123708011454617) (lf 3342687) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187757) (lf 122610110881991) (lf 9298240007368015970476))) (node (node (node (lf 1286289) (lf 141304224522429) (lf 1286289) (lf 1286289)) (node (lf 1342097980676988962) (lf 1105937) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9445602264933327044768) (lf 16980353229)) (node (node (lf 47832446984211) (lf 9482770506747171700960) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030833321) (lf 102264782405656) (lf 132503030833321) (lf 132503030833321)) (lf 128106595147913) (lf 8302034753247350751392)) (node (node (lf 10805813403) (lf 3309867) (lf 10805813403) (lf 10805813403)) (node (lf 12416639145) (lf 136352864600136) (lf 12416639145) (lf 12416639145)) (lf 13893198023) (lf 132506789404873)) (node (node (lf 15235080355) (lf 3309935) (lf 15235080355) (lf 15235080355)) (lf 1564735) (lf 66526963769417) (lf 132507192058063))) (node (node (node (lf 1695889) (lf 141304358756543) (lf 1695889) (lf 1695889)) (node (lf 4094009387) (lf 14630469639) (lf 4094009387) (lf 4094009387)) (lf 13490495683) (lf 69825364418639)) (node (node (lf 7896026205551489900678) (lf 3547567) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685090995) (lf 117659019165736) (lf 12685090995) (lf 12685090995)) (lf 120410416455883) (lf 15638225061)) (node (node (lf 2080595991) (lf 3473729) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184553) (lf 138553095848026) (lf 136902151184553) (lf 136902151184553)) (lf 101553310987325458780586000) (lf 131407546245291)) (node (node (lf 25841275035683) (lf 3539321) (lf 25841275035683) (lf 25841275035683)) (lf 106115691405495) (lf 15101272217) (lf 70926084202605)))) (node (node (node (node (lf 303109) (lf 9445818464107209818288) (lf 303109) (lf 303109)) (node (lf 8486322021408760414342) (lf 10201636888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371810785588483047582) (lf 122060556427466)) (node (node (lf 1812127763) (lf 70926889590849) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 12214255633) (lf 7449485359) (lf 7449485359)) (lf 127007486189767) (lf 8265145767599913156766)) (node (node (lf 7969822186296669536392) (lf 3277077) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1396149973103861782) (lf 139650191573046) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 7315497029) (lf 131407277777123)) (node (node (lf 35736342732825) (lf 3359063) (lf 35736342732825) (lf 35736342732825)) (node (lf 855787295844155546) (lf 138555109113976) (lf 855787295844155546) (lf 855787295844155546)) (lf 14497120404) (lf 16980484331))) (node (node (node (lf 40134926082057) (lf 140754200363192) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160359) (lf 1916933) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744825) (lf 139103322218715)) (node (node (lf 1220755) (lf 141304358904001) (lf 1220755) (lf 1220755)) (node (lf 35737416622121) (lf 1916945) (lf 35737416622121) (lf 35737416622121)) (lf 99135164195684672269221896) (lf 123710025179345)) (node (node (lf 120409073901723) (lf 3359011) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 126456722931776) (lf 1515577) (lf 1515577)) (lf 6376005711) (lf 66527500755017)) (node (node (lf 8265006124671624741008) (lf 3473761) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 12685107357) (lf 122060287959238) (lf 62129856897071))) (node (node (node (lf 1417349) (lf 140754468700348) (lf 1417349) (lf 1417349)) (node (lf 102815948431523) (lf 11274616839) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 53332690034775)) (node (node (lf 100615582834835) (lf 9482770504547611443392) (lf 100615582834835) (lf 100615582834835)) (node (lf 8855234388183685070992) (lf 119856968712216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119310502109321) (lf 9445746396616225063072)) (node (node (lf 10805813397) (lf 3408183) (lf 10805813397) (lf 10805813397)) (node (lf 106115288719513) (lf 123159664394326) (lf 106115288719513) (lf 106115288719513)) (lf 16040714439) (lf 128108608430249)) (node (node (lf 1315075282931302404) (lf 3441009) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 69823350956091) (lf 15101272279) (lf 140203773485287))) (node (node (node (lf 1433759) (lf 140754602934462) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 15435874311) (lf 7315234853) (lf 7315234853)) (lf 13758963909) (lf 123710025195727)) (node (node (lf 31338296188951) (lf 3195149) (lf 31338296188951) (lf 31338296188951)) (node (lf 12685041813) (lf 15704850472) (lf 12685041813) (lf 12685041813)) (lf 129207314784459) (lf 15906709701)) (node (node (lf 6375858207) (lf 3178821) (lf 6375858207) (lf 6375858207)) (node (lf 1531963) (lf 131956428636256) (lf 1531963) (lf 1531963)) (lf 123709085573321) (lf 131407411962027)) (node (node (lf 56628003282983) (lf 3416479) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372719) (lf 136904298930377) (lf 62129722499121))))) (node (node (node (node (node (lf 1597573) (lf 111225898279994892218925104) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 3408255) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309487) (lf 1794139)) (node (node (lf 139273) (lf 70927023841393) (lf 139273) (lf 139273)) (node (lf 15906218155) (lf 16107233392) (lf 15906218155) (lf 15906218155)) (lf 56629748359235) (lf 123710025162911)) (node (node (lf 84628054252200188107210772) (lf 3162383) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12684927125) (lf 102266795671606) (lf 12684927125) (lf 12684927125)) (lf 981897982156300482) (lf 129757943185572)) (node (node (lf 14966595743) (lf 3408201) (lf 14966595743) (lf 14966595743)) (node (lf 1414164371814563866) (lf 131956831289446) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 132506252353737) (lf 1071986469458493610))) (node (node (node (lf 1613957) (lf 1024121) (lf 1613957) (lf 1613957)) (node (lf 57727112241161) (lf 12483338298) (lf 57727112241161) (lf 57727112241161)) (lf 35738356162593) (lf 1810525)) (node (node (lf 10403111059) (lf 70926621089857) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 12886089792) (lf 11879702699) (lf 11879702699)) (lf 127008023109831) (lf 1843297)) (node (node (lf 50031738740763) (lf 3408153) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107957927) (lf 123157785346106) (lf 101717107957927) (lf 101717107957927)) (lf 15906480331) (lf 128108608413863)) (node (node (lf 87046200935750735069642768) (lf 3539287) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738222026781) (lf 52232641372183) (lf 16980517101))) (node (node (node (lf 7379454313395251101828) (lf 8389501021) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 16644087928) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728441) (lf 139103053766861)) (node (node (lf 1237015) (lf 141304224686305) (lf 1237015) (lf 1237015)) (node (lf 62126769446957) (lf 16644186232) (lf 62126769446957) (lf 62126769446957)) (lf 114912455614661) (lf 123709890961617)) (node (node (lf 981886983818403986) (lf 3309863) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524279136297) (lf 139650862661696) (lf 66524279136297) (lf 66524279136297)) (lf 6375989319) (lf 62129453998121)) (node (node (lf 1306066984232058915) (lf 3424615) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 12953559197) (lf 1777753) (lf 13503584177088541343790))) (node (node (node (lf 918828892453732484) (lf 1720445434923434078) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167055019) (lf 12483354682) (lf 129205167055019) (lf 129205167055019)) (lf 13624729795) (lf 53332690001951)) (node (node (lf 100615985488019) (lf 3219847) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466531) (lf 136349643374616) (lf 1466531) (lf 1466531)) (lf 8560262138234951729288) (lf 15772475619)) (node (node (lf 14832607389) (lf 3391803) (lf 14832607389) (lf 14832607389)) (node (lf 12953526441) (lf 138552827412566) (lf 12953526441) (lf 12953526441)) (lf 53331750412361) (lf 16712016041)) (node (node (lf 11611185315) (lf 3252619) (lf 11611185315) (lf 11611185315)) (lf 69823350956063) (lf 136904298930391) (lf 140203773452495)))) (node (node (node (node (lf 1335443) (lf 141303419347177) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 3539327) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866527) (lf 52232909840411)) (node (node (lf 1187977) (lf 70927023808609) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 16912539772) (lf 12684992677) (lf 12684992677)) (lf 56630687883331) (lf 140202699612375)) (node (node (lf 88520954929301) (lf 3293455) (lf 88520954929301) (lf 88520954929301)) (node (lf 103366039732372) (lf 119858981978166) (lf 103366039732372) (lf 103366039732372)) (lf 5436448843) (lf 1892455)) (node (node (lf 12819095703) (lf 3539273) (lf 12819095703) (lf 12819095703)) (node (lf 103916399648923) (lf 16108044400) (lf 103916399648923) (lf 103916399648923)) (lf 8855446076609906933904) (lf 68727060930637))) (node (node (node (lf 319495) (lf 8120901689) (lf 319495) (lf 319495)) (node (lf 89464347826474012186542088) (lf 14362386518) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 96718788228421268288176160) (lf 68725718605901)) (node (node (lf 1220629) (lf 141304359002353) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 14362484822) (lf 11745452199) (lf 11745452199)) (lf 8486466157489772093574) (lf 106390194929471084095537184)) (node (node (lf 102815008792731) (lf 3522841) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642841239) (lf 136351925076026) (lf 105015642841239) (lf 105015642841239)) (lf 14832738501) (lf 1044962122311188646)) (node (node (lf 106113677893785) (lf 3539291) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 1540279456911376406) (lf 139104396091565))) (node (node (node (lf 368669) (lf 14020102025498287898684) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 17046741118) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595545776) (lf 15101304989)) (node (node (lf 47830836387863) (lf 141303956250817) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783081) (lf 17046839422) (lf 106114751783081) (lf 106114751783081)) (lf 128107132035271) (lf 141302345441489)) (node (node (lf 4093911069) (lf 3506473) (lf 4093911069) (lf 4093911069)) (node (lf 66524816023577) (lf 126457259802696) (lf 66524816023577) (lf 66524816023577)) (lf 14027448519) (lf 15638257865)) (node (node (lf 15235063971) (lf 3244397) (lf 15235063971) (lf 15235063971)) (lf 16980091053) (lf 66526426882121) (lf 132507192090831))) (node (node (node (lf 9961593105864873607174) (lf 1720444884026638398) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064422562) (lf 13422878792) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1613893) (lf 69825364451415)) (node (node (lf 6715326495144419672198) (lf 3449251) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388627) (lf 102265856147496) (lf 12282388627) (lf 12282388627)) (lf 50033081278531) (lf 15772442787)) (node (node (lf 2214846487) (lf 3375425) (lf 2214846487) (lf 2214846487)) (node (lf 16711622825) (lf 15705260122) (lf 16711622825) (lf 16711622825)) (lf 62127843418185) (lf 136904835670185)) (node (node (lf 1384613) (lf 3449251) (lf 1384613) (lf 1384613)) (lf 69823216705567) (lf 136903762043033) (lf 9372026984762097385646)))) (node (node (node (node (lf 1089541) (lf 9445818464107210014928) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 1187845) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588751548590) (lf 122610379350219)) (node (node (lf 1204243) (lf 70927023611969) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 10201735192) (lf 1433647) (lf 1433647)) (lf 118210990497987) (lf 140202699579599)) (node (node (lf 6789122479188201341064) (lf 3178773) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638307581975) (lf 131953610063926) (lf 34638307581975) (lf 34638307581975)) (lf 6241787981) (lf 1612345848116068390)) (node (node (lf 1318945) (lf 3178833) (lf 1318945) (lf 1318945)) (node (lf 102816351084699) (lf 136355548954736) (lf 102816351084699) (lf 102816351084699)) (lf 14832672917) (lf 139104396091627))) (node (node (node (lf 1368199) (lf 141303956054201) (lf 1368199) (lf 1368199)) (node (lf 92919941079177) (lf 15033475168) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744829) (lf 12839366271999406604316)) (node (node (lf 10268876947) (lf 141304358969569) (lf 10268876947) (lf 10268876947)) (node (lf 16040452263) (lf 15033573472) (lf 16040452263) (lf 16040452263)) (lf 57729796874311) (lf 123710025212121)) (node (node (lf 120409073885339) (lf 3440927) (lf 120409073885339) (lf 120409073885339)) (node (lf 828762948696850582) (lf 117660629778496) (lf 828762948696850582) (lf 828762948696850582)) (lf 1695823) (lf 66528037642343)) (node (node (lf 7084274890716363292816) (lf 3375457) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187741) (lf 122610110881943) (lf 1957999))) (node (node (node (lf 1417361) (lf 139104127525053) (lf 1417361) (lf 1417361)) (node (lf 96218878664867) (lf 1187975) (lf 96218878664867) (lf 96218878664867)) (lf 9445602263833815416992) (lf 16980353181)) (node (node (lf 47832447049751) (lf 9482770506747171700928) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607917) (lf 105563317338136) (lf 132504104607917) (lf 132504104607917)) (lf 119311039013061) (lf 9445746397716005191840)) (node (node (lf 10537361557) (lf 3178801) (lf 10537361557) (lf 10537361557)) (node (lf 12416639129) (lf 138551887888456) (lf 12416639129) (lf 12416639129)) (lf 14966972619) (lf 132506789404841)) (node (node (lf 12013887651) (lf 3342703) (lf 12013887651) (lf 12013887651)) (lf 35738356244535) (lf 53332287234073) (lf 132507192058031))) (node (node (node (lf 1302663) (lf 140203773386943) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 14630838362) (lf 3288703013) (lf 3288703013)) (lf 13758931139) (lf 69825364418591)) (node (node (lf 7896026205551422750854) (lf 3383707) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416606373) (lf 119858042454056) (lf 12416606373) (lf 12416606373)) (lf 129206509478091) (lf 15906660549)) (node (node (lf 4228112411) (lf 3506497) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184537) (lf 139652607492186) (lf 136902151184537) (lf 136902151184537)) (lf 101553901283135817486237712) (lf 130307900334251)) (node (node (lf 30239321546787) (lf 3187075) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405487) (lf 16711885001) (lf 62129856946225)))) (node (node (node (node (lf 565253) (lf 9445818464106941382832) (lf 565253) (lf 565253)) (node (lf 8486322024707362447494) (lf 11275378728) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371806279240076607646) (lf 122060556427418)) (node (node (lf 1234000593027235859) (lf 70926889525345) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 4228243499) (lf 12215001142) (lf 4228243499) (lf 4228243499)) (lf 127008023060679) (lf 9371954918371161194654)) (node (node (lf 7969822190145161576584) (lf 3162391) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1396146674501730326) (lf 105565599039546) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 7315628109) (lf 128108608643271)) (node (node (lf 53328528777241) (lf 3408215) (lf 53328528777241) (lf 53328528777241)) (node (lf 846779546229620890) (lf 139654620758136) (lf 846779546229620890) (lf 846779546229620890)) (lf 14765555860) (lf 15906726093))) (node (node (node (lf 79790579942186610048679940) (lf 140754200232120) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447402121) (lf 1917061) (lf 128104447402121) (lf 128104447402121)) (lf 106115691323553) (lf 123709890977949)) (node (node (lf 10537345173) (lf 141304358772929) (lf 10537345173) (lf 10537345173)) (node (lf 62125695688745) (lf 1917073) (lf 62125695688745) (lf 62125695688745)) (lf 99135754491495030974873608) (lf 141302345490649)) (node (node (lf 120409073868947) (lf 3195173) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953558569) (lf 15705047104) (lf 35737953558569) (lf 35737953558569)) (lf 7449747535) (lf 66527500754985)) (node (node (lf 8265006124671490523280) (lf 3490145) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 16980091067) (lf 122060287959190) (lf 69826572574799))) (node (node (node (lf 1679493) (lf 139104060407996) (lf 1679493) (lf 1679493)) (node (lf 129204227498147) (lf 11275395112) (lf 129204227498147) (lf 129204227498147)) (lf 5033746499) (lf 53332690034767)) (node (node (lf 118207768879251) (lf 9482761497348356702400) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855301943827497320592) (lf 123155503644696) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107668971721) (lf 1892579)) (node (node (lf 12684894365) (lf 3424567) (lf 12684894365) (lf 12684894365)) (node (lf 136902151184567) (lf 126458199326806) (lf 136902151184567) (lf 136902151184567)) (lf 16040845519) (lf 16712081641)) (node (node (lf 95119098552483) (lf 3457393) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211759) (lf 14564384969) (lf 131407411994831))) (node (node (node (lf 1695903) (lf 1153061708313116862) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 15436144742) (lf 7315365933) (lf 7315365933)) (lf 1646789) (lf 140202833862875)) (node (node (lf 48930482233367) (lf 3244301) (lf 48930482233367) (lf 48930482233367)) (node (lf 12013838485) (lf 131952670539816) (lf 12013838485) (lf 12013838485)) (lf 120410416439491) (lf 15906709669)) (node (node (lf 86441664369572614550798358) (lf 3342661) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1414164371881812010) (lf 136354475212896) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 132505178595529) (lf 131407411765419)) (node (node (lf 56628540153895) (lf 3441021) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372703) (lf 123709622395033) (lf 62129454063665))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc7a5ecca0517b1370e1b78250985b025404988af185923ee47d805291c7093c1078a9e91c3238c4704dc1953e36fe2008454993723246de8c750f5a326a6dec85d10b6195c6894dbb815203ba6dcc20f049d31d61e68c749b6f14b429487049b6b1f5c109872c9b670d6c1994db19b6232b63288cac9b63328442c885b0ca631d26d7cc030a0d36b643c887d080a30426bec4a71af936ae00984a50e561cbc3eb82189b531f5c40f4da7812202545578ab70bce1b6a6cecd990f621ecc6ce4da59586224c5674da38e6a00940138a2b0e82368651d8d9f8dbe1c223d7cd990f5e1eb46cecbe900ce366e1e6885c9b33216442d83cb17d1365e2f08b6897d319245f44d958ab2153440f4d93880221f26c8c3c90615363e24e872a9b1b178c2e04d8b8d061b4a6c4c3d70859338e0b0853319c5361e16c844e9b0b11d43844d8383d60b4c1284d81840e0cda6bfc9e1131535f63ea872a9af71e343824d7983e61cca6bbc47f0b4135d61f58d009ae70dc441e4d718dce1caa6b7c5fb107d35b647b899d0b5135ae2fd88409ad323dc4e287169acf1f346074d658cca358e1f1886a9ac317ec6ac4d5f8cca34046aecc390b51356e4f789a09ab30dc441f4d57940a26726aaccf10d59354e16482329aa307cc38c4d4f83de1d8c3834d4d891a1c4a6a5c6e11049352605e813f0159351e0f787630dc21e54383453f8a7a14fa6a2c597061d350e1b38cba98ff0d9c63f4d4185ca2faa69fc2e507660c2269ec36705b2113269dc317086134e64da88ed80de23b44884d378ae61aca69ac9c5140a2612699c33d107d34c667889889a5f11842554d2d8f86219a695c359108134a632d886a9a4f04fc1d04d258f52019a691c3c910b934864fa8d1f845e254647a89509a3b1e5440d471b8f721c6a4a5c9ef1295346e60387169a331d9c6344d1787920c2268ac47f0e09344e3d68ce29a2310046404d0f891a1ee43894d0d8bee342e3b288409a1317cc6344d07891a16a2682c20f0e59340e175840b07353406332886a99ff1a5c67ec7e710f133ee24f872a99f3219c67bcc5d136d33d615a808299e71ad4678c8ef137533be2f08cb699db120c3894ceb8326306a29fc53f10cd33a600a80bd0159339e33d85be99cb0dac41f4ce38f5e019a670cbdb1291337e0868cdd93e6336e4e0892c99b31dac41d4cd7941223bc4af831a99ab11ec2cc4cd392b628144b74cd191de27b2498c9f71261333e4f689ef12e5333623f859899971dbc6344cc9832610722a5c86b0a9621a2663c3e306353316342887c99870b941cd4cc189e611b265fcc5f10d532f61e4835308a132ee16c845499730efc1cd4cb786b220fa65ac3590be620fa659c59f19630c1c3854caf97ea1c5a656c7b110b132ae2408066929b0b8c1ac833491e323c44a64ca98d1a140c3124ca79172328a652c4770b31328e1b58c9299431ecc0334c9f8eb60dd441e4c9d8fa621ea64dc65510b127ee4fe89fa99331b7c3a6872a992f234441d4c958bc22102649c5e1107d30166028a0299231784647c74d1081323645c8c4e991717ac41d4c898dbe321e1718824990b223c641c66110d532061718353066931fe16c845698fb11fc0f787a70e1931ee3db872c98f31a142ee85be98ef18e430f4c758796019a639c2e306aa0cda638c76718d531be462883e98db120c2e04c6b8bc231a61b7884098cf11e42cc4c6588fe19342cc4c6386ce07bc1244c61911a1ee4418886918bf27a462eca051405316e3898c2113d131664f689ef13b9315e34785c498ab27c44184c53931627844f8494593ce2512628c35f1079313e1b5883c989b22cc42c4c4b8bc231264628c4786be20fa622c47f09d5310e479894e988317844c6c74d107523ce479898c987f1e7442d4c3d8bee20ea61dc64d0f4e216261cc9a113de282261bc36b119e20f24c0c9e7130130d633684910b5130ce31386109863127c617c5df0b8130b63e9881e98570f2422b4c2985c60d6419b4c278ea63096466883a984722cc1e4885a984328144e24c1f916e180441f4c1d8902165418783c7078a019a601c5251805306e2f085be98331c2438385310f56019a608c55d1821305e3f4855d01053056134878a982708243ad872e98230ae40414c0f916a21e2606c6eb0029302e293828700cd30261158c07938a301650289489807149c42c4c01871e187a5ffc6e510492ff63ec88af10f12fee06b80d517912fe618d871517ef25845fac9e113912fce207869911012fc609f861e97df034418e4bed83fe0c6a5f5c6e710492fa6323806697cf0f0c5eb4be585e20bcc00a4be38f0a1e2c149852700cd23f648488e780a6239c47e48e191c200025f0c6ed0a0a1e225efc6ed0dde00525eec9e917b728144ad4bd9938a1c4a5ebc7a50f46019a5eac50317a71a4c30e4bd185ca0ecc1cd4bcf90462ef25e6c3eb10d12f2e24f85bc892b125427f846c979308041018bc7800201bc47289f912112f16484806e978728144f44bc188ca118c3c14bbf84121cba5dec20f0e5d2eee0f482e905fe00545dcc4790b392ede0f0830c976b030c2ce4bb388fe2ec60f78708975f2c245d6c34d15d92eae06280c300ce2a5c54f8341154d2ea62e3859908fe2e9e5d38b5d0baa2d225d3c5cb0b9e2d325d2c1410006019a5d1c0230146055c0a0807100cd) (q (ReplayFast.packedGroup 6 0xdc472b4e138a162abc7378aa71c322b1c618865b0c4e384c2e3883b1ab21d9454b85d11555384e73a883b107e35643b28767067a2a5c5558a9b1c1200f44d389511c2539d62fd85f3152e2adc739c1a31c1239c673486ae9cdf23bc70c8ac71c162b0c618850b155e196c31388b91cda2a7c67285c70bf617dc2f98a9715562adc6aace090ae635544d04e6d9172024c04884011cd70d7c22a4e199ca6396a707c343069e386454f8a9701ba030c7074e0b9ca62b2c4778e0b116a3952705c8ef1ca62b2c72a8e5d1c1539a66ab89b69c170254049875f103d30c67298acb1caa220c7298acb1c1620fc41e85f3156e227c6184e0b91de220c7298acb012a024c70585f310722adc44f8ac3103e39763e68abe9ca7142c03a80710c86193434e4e0b910620ec4418ce5154e2284618c75f158523be285807500e21a8c31c86a48a17142c5678e0b159623bc4418889110a222c55b8ac7154e17cc67248ef986223bc72e8c93158d23be6188e530a16382c5658acf0cb6395454f85e110761cd447785c109061d7c3a6876715862aec54d87b903fe399e433895f9c5a1c62477c5e110760cf454f80c70ebe1d343b38ac315762a6c3dc81ff10ce2824477895f063d398605080ee9863394c54f850b159e196c313807500e21ae455b86a10c2e397456385e11cc2210419e8c309cc32b3c39a875f1cc21d943a68ac315562aec2b987b910ce39964008e63940628144ec4c3186d60dbc1b88aa715362a5c1f18d630346280c50488f711de26dc4af86af06360c742eb81ff018e2aac6188aba9cc301d4039878d157e1d343708e5f8fde1e0a72ec50b1c16396e4138aca9cb30244047833d06922a5c2f18e5781860482729c50b1c162b2c7298e55904e2b1a729c50b1c16295c50d85e106b2210441f86b90ebe236c17188251ca610dc4a68e1b81d6386a729ca5714360c2c05e8e1a9c9f024404780e51c970d9408f4e0b80ea01c4321864d0d4136fe0498091116636fa6e9c8a50ae617543564c2b9ba610c2285ce4b1586015402c86850d1e196455b865b0c4e142c56388ad0bc220fc41d88ad1855374e1ea8ce98f6e21ea615c76715361d94555833d1ab20d646728a97153e2a9c0d185d7007a22ac3578e13129626ea285ce4b1586015402c86850d1e196455b8093012201d452b8a1b105222947278a9f19d222cc1e4845706ce0da47058c2b10b6394c17b82f9152e1e7417482e70bb2142c00a883108f2374a674c68f00aa016434286591c9e392c03a807300e2295c50d8ce910a2215c3ce850b1ca6208c17282e905ce105400a887b08f21fac252846c9ca7295c50d882517fe1b8c37c80151c0b02f41874ce98d1e015402c86850cb2393c049808f00e6295c50d8ce90b6e38144128bff0dbe1b8c1108015017a037c2ce86f30df6092c1bd830c9c0b295c50d882305d20b9c7298bbb002a118c3854ce99c96015402c86850d1e19640398a5700ae286c67486e1104a0b9417482e71ca60054135846308ce3814382870b185e1f74728c1ef0ee133a6347807500e2016402a850b1ca633a40a283bf1ca221d442d4e5394ae286c41182e905ce005423c870b08da16d45dd4ce994ae286c4128bff0dc633a2728c07300ae0b941cc8bff04d9393e039807114ae015c02a8a1b05c620945ff86e10dc609b400a80bd01d602b40a2840b077e0e62726c091011e0cf41a1834f153e2a5c07285e3023d392e02a80590d0a1a3c32c8e01915e38026c6c0e51b193926061837a9c8f17bc6ac4e45812a024c40f88511035390e04a8093118239063a9881e9c7f01cc02b80130dda1e2c41282eb04d538f6176826a9c77127c3ac85eb09d138e62f588409c6f068c3574e3583fe1c52719c5730d5938c65048e2f93de257a716ca091c5727bc4e34e298f3a1e0a713c6e70f0538963cb8abe9c470f242294c2b8126024419e834318562a9a710c0e5023d387e4d289c112c538763708abe9c03380455f4e1b97be2afa606ca5714361ba46064e198122023c19e834f1c2f047c54b4e0b8e6a025404980910792115c229836710ee2a6c40f8e0a9b83024c048833d0692370270ac85708a533c667889ec9c271cd43a6875f15762b0c0ff8e11859208c2707c091011e01c452b80f101ee0d5c0904e0d9aae27a2705c7451585382606885ac9c0f23dc4ce85ac9c0b01d402c87870f0a185c23585069c0720fc21a807300e20efc65b84149c03025404987cd0f2e20726ffc2c9100537f61ea894d153d359644b8d649bf70d8c19b4df98746217a6fbc36f1079238e049808f067a0d244714df5842a1cca6f9c2150e5d37c60d18d369bdf14243124ded87ba320a6f5c8af10b525e6457885891eb23d44bc4de98cca219a6f3c573113e201a6f2c35905c60c226f1c57310013786049808f041e091a6efc7b70e29377632d861c9bb703446ecc3d70639375e048808f00e2295c061830d022e0ba417180f69bab189c237859e9ba7189c54b833d158e2a6c4f489ed11ee23bc4e289731376374c18783a307920efc42a8aa71546068c454842d0d5e0f541ee865b10fa2b3a6e9ca571436208c17382e905c6005454f846d0906129455d81ff0e2d37465ee831c9b9f0b9c17480149b9b042c6e5c95b140a24926e4c7b70e5523964fc88e491fb23f40374dc784f609dc2194dc581a2) (ReplayFast.packedGroup 6 0x36942b986ad137626e44df89ef13fa27044d089ab141a38242d4861110ce2a7c24684ed0f6e2afc55d86e71c7e20943c58be51c791fe62f08aaf0bee2aac2e388ad10f21edc72e8ac30ff2386455d898b891a256e2d489a3125b27844e487128ff3178455785f71556171c39a87390e8e20f455d8a9b193e0d8c5538a9f115639d229fcab70a7e2b3c3fc88a9114a2a9c56183c912131e9c6f547f98a7e2b3c54b8591156e171c0e780930122189c6168ac3125a24242ef8aaf0cba1fe44f789bb0d5e068c55388b31b820f2441884570e8a0d9c54d492d8b8e27c44f689e9125a27844f78a05155e262c4dd895b0bbe2aac2e28e071b7e15cc2418cf30d6a130c43e81a301f60f545538e0b063a2a7a616c53f159e073c606c8af1cba21e2496c9e9140a26744f689ef1376197470486af153e068c70049099052171c55586051b7e381c418453f952e164455b85c70c4e1984447853f0bbe2aac48489ef13da30344df89c1141a24b2606c0930122374c3578ac303462a9c46483c908ae31fc19e8a9b13271d24418492d911e1984313886710d61edc1ea892d137227f44d5861109da2afc3708e28925b024c0488dd30d5e2b0c0d18aa71192388a484c88f012a024c0488627137628246e986af10ce21ac56181a30f6e0f5455388c9181914fe55b888f0cc220a454b85c7155e18143fc89ef1376282429f47f9812a023c4d089ed0b52120c272873510620d443b48a9a8a7f223c680866110ce0a9452980850d5e1ab40cc853f00de24244fc89930ff227ac4f489fd140a26ac4ce86110b52143c22f84f08ff3223c35781a3154e1ab468083d510ce024c0488c2d153e0f241a48453106223243fc8ac28eef031c4968acf0eee109633085c714a6021431380f90bc617e42fd8aaf15562b1c44785ad133e26744d289fd140a27044d589b713d228343098dd30d5e1ab468088671586052c0b6853f0f6e0a94722806f0e6a243441889d3084a24ec0d24777925a2b3c33080c70b8e0254049809100e2295c3138a970eee2abc07a85ad133a269450289c1136e28346168ac71c2a220c44b8da5154e0d7c22a845707aa215c4378e1b8f6e207270ac0930122340435783d503462a9c4628e6a985b024c048888f1a021abc1ea81a3154e0f241a9844c8eef2a5c56785910b8e189c2ef85e115562b1c3bb885510a238546168aa69c2b223c049809111922b0c3a18dd3137626fc4f789c113da2834418886b067a0f542264c2d9c9a384c39a87490e1a07bc54d4777958e01c452b8777190e36ec4124c0d9c2a20723bbca1b14ae386c567888f018e01c452b8a9f01de396400780a70eee303455183eb10d638c418e4c0d904632e23bbc82300e601c402b841d083e0ee41cf885b0eee09b2496c5c7039e189c60685df0bc617845558a97158e381c616865f0cc633cc43c892d157638663ee8abe99e736fc44188af116620c45618aa713da15cc0d18cf2925b36fc54b80c710fa21e41ea87b71c32382c55381a3115220c44f889ed13e627844f789c1139226ec49687130d6a12e40854e19818e294c042807114ae285c54f80ef012e0c744b089e113921c543898487179130b66df8a97018e02440388a571c262a9c70588b3153e36ec43e8879104a0f543db8c2d063a2aec4b0895b13c228144e489b70e2a374c0ff8ac315360f2463f4c2d8e3a30b2709c1a311521abc678ccf11061381e72c8e4d153e38067058aa6985b36fc6168ac3114a374c4dd89ef13da20c4471c35111c62a6a6dfc7350e7a1d0c55d8c2d15853036557865d1c02382c5538aaf018e171c2d6899d140a26dc4f48dbf1c2621f41978825181a381c54b4c0d8b8e17e42fd80dd15562b1c60688a910621cf455d4e138b8e220c45786ad0d5e2b0c0d18573152e17e45554e0b9166364a703c1a30d5e220c45488ab10fa2b1c56183290ebe20f26dfc9b70b8e0cf46df8aa71c0e2a5c0d1834f06961abc5638a9b110622ac41e876d1585381e19e85fb158e0d3454d81ef1bad3806557865d018e171c0388a5701ea17e42fd85ad15562b1c4ce8a05136e374c7008ac2986327044df48f780e2295c0618e608a17016402a8acb0a161dfc32c450b8a16073c52b8a1b1c3a20945f2839511ed23be008813f1bdd1dd62718aaa8a17073c02c80550a1623bc45688b71102196455f81cf0eea1df617283988eeb295c50d877d0eea20941cb8be491df2b1c47788af1cb523be28581cf00e601c402b805511020b941cc839b11de050c0078e13104923be09f88ef10490e5e2828be1072e1892285c2e50a1523de3128505157d142e42a8acb0a161dfe45b8e548a1721540e7807500b2015432c850b116a220441288ef002204fc31283a10efe1422477c07500e6295c50d8c0d17be1faa285c8551caa2b2a0e7c6270cb6142c55788ef1862382c5618e19158e39bc55388f7153e39e454b81cf0d7221d455b894d0b9a39dc0638e07136d073e47b8a9f05c6386456383591cde23bc729850b00ea01cc038805700aa32dc2f985930d3a0c2c186861907a62094205887b039e0e84709c77d04d923de7378e19158e382c5618c310a162abc32d86271c261ae455b88f70b9a39ee73c8a9691ef2a9c73b89b711ee267473c8e09152d39e6048808f06e217ec72b4e778122023c35686af0ae6068c5558a970bee))) (q (q (ReplayFast.packedGroup 6 0x21e445c850b08293a062df80a7153e01d402c8e8107aa0fac74c8aa29d0316fc05380c70b7a2b2c7408eb11d67233c6724eb1953e218c039807100ea0164553841d03460d0474c8aa3075210b4669831c9d3323bc1d088250f021892740cac31d0221a45018a0512de3a6419e836b06de2a9c54d81a31d5f0b242184e9990821c041864e8195861ee474c8abb094a373a5efc1010c722abc7478ac7039e178460d85bd01d63a047578acf02022abc0e78e8f158e16f403880551436295c03a8059196e0b8c285882502822f7c2348dee9d5f17844318cb706b2236c756c75f10813a062f0835f107e233c5618e6d159e2104727874d1cea3a02755c9ef13112f2e2ef8bca9d5318e455b4ea79c5e0c72752c0bd061525964bd89649d47120c750c0c70b893a7e00880a71bdd3a760f7870a9d371e041d04e998f722aec3738abe9d2f07bc1234e9580e20154749c0ab02813a463ee88789d1f3a3472d4dcf9436295c6e788249d1b190c0804e8b87aa10c2744c59702313a1e45787d310f13a165fa89a29d0702540478a5700ea13a42758473096139be1df84149c67380c4ba4dd78b9238ca3bfcdd7152d109608c8a96820310940e780950122015402c81011596196436d877f084a040402a80590cb22b2c73781cf1caa025404886db110601cc0388a57119a234460d8ac3154e16f40638e791cea3a0436f874d108231a419e8359153e03bc1f1831d001e259410c897b0e5a283c3db88689d032aac241807300e2295c03a8abb09561ee439c801100261c4c07789c706b20b8c4f7884114121d9c434821b07aa0cca73fc2e51a9539f63a6872c9cef176c4184e6f839e0254212809100aa016408086590db62b2c737877f8efe2b3a737cab3155e073c04a84250122015402c81010cb21b6c565866f1106209c56388cd11a239e45618aa7152e39bc5558e758eca2442737c5d1185a2a7c1ac88410e9a369455d4e618e6a1d0c4888aaa9ca70d6442083091c8b1bd44124e3f9c1a20c2712c1ef0e0d244604a808f188904060808911157d388e5058e07900a380e4f089de9b7f17245f2c48d177715cc25d491180e6015c03a80590f3a1b843c287830a0e004c13584b785ca2092080c425039e01cc02b8a1b14ae01d402c89111776040456384b71b7e380c3f7874d0e0a1c1c71284790a0e20943c48be504d5380e456885b1c0621f26dfc07300ea1fb43f589ed915a263225bc07300ea21443ce898d0fd504064888bbb15861edc2128ab3039e0254048808f00e601d431384b70f1a21443ce86db0fda1fac55b810113da2aac3a784ea93db22946df85d50ae620044ee89df13de27844f689bd1062374c703865d155d04064528091011e189c237847f0b2e2aac6df85d50ae620044ee89df13de27844c489ed137a131441886b502020cf40908a96977701cc03a86e10dbe1faa25bc91115861edc5598bbb157612dc567888d0c4e193455b866110ce280c50289b71ba62aac3a78d14896f12dc6118aa6896f10940488095039e38fc55b8e2312222b0c4528bbb15762acc3138e450e0a1d3c3918aab0b7a12da722c425012202540e78e3f156e388c4888ac3114a2eec55d8ab31436295c313847f08f22aac41284b70b7a16fc39180a90e0e073400a44b79b7e024404a8e3f156e2abc32e84b71c1e20c271fc8b10db52eee03a89110e1e2b0c2128ab3039e295c313864d156e388c5dd8aab1c7e34bc2de8aaf0cba1234721cdd31cd216a271fc8290e0a39443854bbb9436295c5dd4e3d85d22092712c07500b2004c0e585070f11388e50d8a570baa2aac5ddc47f104a2eec38549118f6e109455981cf012a024431387a7157e1f343e586e1159e2aec7118ac71c4a2adc48885d5155638a63b08d149c4b231c36d4e238f4e025404988c10ebe2082488c66114a6024c0478085111e219c5048a07140627bc4fe8a05138e27b44d589b70d5a1abc7118831067a1c5438986110c2607cc29d845f0a1e05b4278899512da244403781fd15361d8c1274e238e6a1cf43828e1988fe2aaa70ac4830b79380636f81ef0ea21c225e1c3dd10d110962128bc30be62b1a6e0c79d157d36963dc848d19e735744334c2d81a20d0470483e3181b387c18e4bc38a7e1092485c90b00dd267624685ae93231d2c382477793ee2644278453f904e193456544258b8e2acc0e78091011e015402c8627156e19642c987770a7e045c2f185f90bf60cf45578aab158e19742128acf1b7e12dc41888a910df0da455344b793da27bc4dd8dd3181a2b0a212c5fb158e178c557865d0bf22aac07c85c70c4e109444784b715861d0c6788dd2896f223c31385c70cba12dc680817910ce0a943db8a53010a391439a883113d627a44fe8a051356267430886130b52150404e806f121a21bc4e988c912462a9c6b180d8896f282450189ef140a26844f689b70b5220c425b86ac90df223c2e38095012621bc39a883113da27bc50488670f6e3692437c09501261e9c41047f994062f0c418453f956e1ddc2e381cf0c4e2a5c29f8ac70bee17845558aaf0cba1fe46168cf31182171c04a8093157612342d489a5138228344378da59c4a2072437c8c1159e0254049809100e601d43db87f110ce21bc3cb889707aa2084553883908a933ce72187cb157d30b6567865d00e6015c50d8a571586) (ReplayFast.packedGroup 6 0x24f64fc8952926f27e449f491993f2246248fc9f7123d027e4fe809e926b27f44d5492f93fa259a0e3ca05038d05fe502817e920b28144824915940a26a2489c97b125d243e4e089a4838f24f40e3417f926a05fa486c93702fd027e48a809e920b244c04f406f921e01ba480c90d00dd014e482805291ff23fc02948eb9202014a000c8eb000123a647480009d971cdc5618a430e6a1cfc57f81ef0e7a2d4c23f87090dc62a1c3728015017a167c411830f02ce1c34149853300cd30563778c14983b009c60e4dab801a36aa5fdc02d17f52f260178bc899c702446714dad807236b23d7c8c90f5d2eae0118baa9c1f1b847914db59c9a383a65cc2ed1dbd305e1ae8eca89270b9465c42cb8dd636d20eec039182d06a604582ca834b02240d241a7811206a2058c089034d006e00d80b0803b00740ee40db805a036a06cc02d01b10816017820488e300c4249401f803e11c22bac08d0ae9304e3758c12807f006401f4579811a15e22bbc08d0aed3cfe3b28e389e1723147854f3d86d634fa776c3671dd93b1604a8ec49c9f17bc7274d1d8e963472697c0391a5d36ee01a8dba8b1f02542c744b1807212c2254c039095112b601c84ac895f00e425744ab807212aa023c033008d162604a85888b1b02542c6458b812a162a16ec09305b90b6e04982da85c3024c17041b7812206da0dec0910379010e0198042837f02440df4045806601120dcc0910371304601c8c1081df00d407740f1806a03c207ac03501e903ce01a80f2843f00dc10f4219806e086207bc03501ed0b7e04982de837702440dd421d806e0872110c0370441086e01b821a9df3024477c4e538a46394a79dc76710813ce62e98e089e6f140c30e4f358abe154440f4f339032154c4104f318a061b9c3ef87829e5f1b9c3994f2d99ee1aca795c04102413ca60f984830e5d3c9e1ba8ef48ef31de43114f2588fa1c32791c79f0f06148c3824f21831a0e6a671c85b19c6217278fc7990f36019a78ecbd710b53c6e1308398920f241c0374f1989ee1e0a78bc28704d93c56344887e9e27130c262845b08e13c4615282a306353c3e335886a9207014c4d989029ccb11bc25d49e1910e15cc7328de893bf277c4f089bc93df27ec4cf498993de26242614ea19d420c7a472c8e500013c3614d829906353c2e1dc885a9e131dbc41e4f0783a607441cc4f0598723822781c60310813c0614183988403080438a4eff84d20e6277ec4970b793bee34788809df306040aa81b89def1db441e4ef58ece20f24d0c9ef134216b2779c76f1c713bc63b788409ddf14042364eed83de34fa4edc9fb13b53bae23e870497c70e841cc815917c53ba63c688069a4b1eac6924ee7841e0cca772c3eb07013b8e5e688691dc30f745844edf842a0cea76ec64310ba33ae30f861d052605646018066981b03446068eda8833063c6754417883201f420b4df38dd637ca76dc0d10ba216ba76cc92d10d1271e38c89c713de28244344ed785920f742154ed58212041c0d18af9007a2d32769c2b304d93b4632b865500cd3b3e328865300cd111e223843706653b360c9841a9d970ffc07083349d932cac1d48b3e9d8f009c3844ec58a5a1622737c3c91cdd3b0e19f8ec187ae0c6a75fc76d1bed33d601b8cf49d7b1f6c206887a9d77008c013859c9d731d7c3864eb78bc2166a74cc4130d3221f273aca8b0105397632e8b7a920f27dc4834e5388c614226fecb730bee2d2a501c023004e167a4e2c88110f20fec46f492380de036448689d312450156080864300a926fe74285a8884b22b443c40558202073c5658639156e0154561842511122714567442580aa2b0c0808639156e1dec74c8abb039e189c21285c70bf617dc54b8aab0ebe12344e28acf0cca280c4678aa703461abc4dd89bf13de27044d08a0d0b6234046b180c71bf9280e04a80931d69109602a8ac30ebe109456789c9916a20ea212c0551586189c080877b1d3218e455b875f1576168c4e48aab091a172404a80930122023c039807510c6199475888211036233c3db87f1154e37a43708a0914061c144f78a050b2e26844db85b10d5e031c0d1842493931dac74149c59cba303a285c2c9100d01560e78e991576271475b87b9159e142c03988b900e21edc440841500aa015c1e989c905c6394a4e2c77b1d32272456581010c722adc55d862713891dd604a808f090612343ba49c5913e39d473c8aab152e17242b9848d0e72271438949c99d322aec2fb8aab0e721dec24681010c722adc2b985fb152e164c2e38acb113e073c039807100ae015431389c5139220dc38987b70f722b3c28588b9110210541e982e30615272639c848d1d6e1c4a4e2c9c5139228144f089b7130a268c26185af01f61ad275bc7b70f7221e45674eb590423ac63ca8abe9d332afc3738101039e20946e782e50a0a3a543124d1d812a024c3e58d1c9d0317dc73a4da78c7204025efc2eb104924a64f789288ef70404321877a925b24b4505477b955e3a3c5638101039e01c452b807500b22b2c5ef85bf0ef6220c6d3889f1112228c5618acf154e21e4736883f0f9a0ddc74f80ee97bf3a3c56385e1155d23de45c883e8ef7040431c8ab71d1e2b1c0e78aaf0b7e2f7c039807114ae01d402c8e7911ee2a5c0778dbb0b3a029c7408acf104a3a7c312877b1102)) (q (ReplayFast.packedGroup 6 0x184a82ec03d0981416e0c68622834b069482cc9011275415e2379002a0ab0e04829c92f12e1414601e8471898611c42624fa9806200ac7d48a6ca09f07fc5c34cfb8e9e33ea826c79d10bd412e3ce870aa0932fd438c4fb38f823eca823c3ef07da2f12822c5670912130a821c3dd132929462908588932b0ea40d1842c89e31b7c68a400189e226540298a51000141060ba809d025926c60bc817102150a7e14f82548c6f18dc47589b0a07f002c4bd503d8016274a81dc92f070140e661886ae9fbb18cc7ee50378ebe314281ad005172140ce2f085fb15b540c623f870ca05f3334554502d90ba216c3d98be8a057120c25d50298dc22dea813c6e10e0d409666b8868a02f07441354d99a02e2f5c6cc50198c064062811cb4707ae2c72810c087011608ca80fc46f0e15393e54f8a971c9e2aba80ec5eb1f4d406e3dc8b3ca0331d9441d50178c92366a7fcc3771ff140563ce8a3ea02717ac27550118dde097c3c2500f81a22b42806c00d001200da805c7950ee140265c98fff8dbe1e547ff50079726401637087a10e15400e01e84c4a0031b7c7ffc74b0e0d3ff6252860499d7217467588589dbb190c42e88590526280c76e879d0f62019c0ac81630c46167c7fdc5571ca53fe62f7883e9fef1d343af8ff596f21ee45be4ff38f722f327f8cd7f12553fbe3a68b3c9fdb15cc2eb86ac9fd7196c0638c1a88e3116c2384fe98bc220ea7f3cab914fa23f27f2c5d7007a068c0854fe38bc63f8607285be9fbf18a47eec56d0d593f6e6db85889fb30b242154fd781ca0cd2102c2330462070c1024fd58592295a7e8c79d1fa23b4442c4fd3971e15cc5a84fd18f661b8442d828f050a1c2c3c2878908f215646d74fcf8e9a1d7c7e08573170d3f3623781db1b3d3f2e7348dd69f9330e44334fc791ea283a7e2c75f0e0d3f0e1f58bec9f831d343b28b4e9f7f0ddc4214fbd87d60c727ddca0710cd3ee62ae84a89f6f11e42364fb58dbe1c127d9c2bf10093ec641183349f5f1d4c41e4fad8bf60d9441f4fab818e0cd27cdc5fb1f353ea62b984c29f4f1d6441d4fa5811a02243594fa3879a195c32a8bd71f4331d442d4f9f8c0620fa559cab3001a002400589669f3b0b2452a47778eee25f27cdc377107d04ae0b7809d029604aa1e6c85910ba0f345eb4f9985da086a601cc0308da14c429788589f2f0694475893a9f2b2d843ee8b5e9f273e4c7ca8b6b0cde2d727cac6610cca2d6a7c9cb8316d219745bb4f9184b61e1a7c7cb7f0c562dca7c6c6970d3200327c5c5510ab613a27c4c3d7075210aa2b5c26917c5136e2b8856b11f9135e26b84db10353e1e06283c706153e1606885b09f073e0c576835115a53e0e1a4834715a13e060c681429eff0d4401e82329efb2e0c3158b769ef7061c0dc4f799a4a019c240870a9eef0acc15b81d89eeb084c3994f7384d23c7c3c24f719e3e1e0a7b7c0810aae3db63c58a5b04d53dae03b807b0d393da601c80350b813d9e0c880f49ecb15442c74f638ba238227b0c55b09613d6e5bd862b16dd3b867708f5a9ebf0f741f58b089dc321ac7ac8ee09ebb06340a04f5b963e358c5834ec7804a3b1a5d1c0070dc229cc5d14f5987d621aa7abc573007a130a34dc69b0abe1a8403e81910fde1c8c2e04f558abe1fbc7a9c07d0d453d46012802306193d3e377869f85ce209234dc69f00fe1a6a7a6c80b101e1e0a7a5c6ed10493d260c880f09e8f387c18f4a8f951e3d1c2ea85db15bd3d1e5a685d915b12a3e5bf8ae70bae2d52541ca8f15053d160c880f69e871ba43954047811e011a7a0cf2315da0d045684f2386960cfc5694ba38dc211e4282859f0f06296c311879f17453b7e56e80d1161d2a3e5478b5d0ba62b7a6d8c01303ae141c3c54dab9b1219642cc4d898b3a05942cc4a73839e19045394c6181d60cd2549c2810f092a3e2e585d915b52a2e4f385cb14092a1e4b3862b13cd2a0e5bf8b650b9a2b9a53fc02500460c4253dc039006e1cca53bc33d06e20d645728b1703463622539c6170c8a296c0334a6f8bee29ae3ac884094cf0f5c19f842a94c71b8423c8a5f8a0a11b252dc783050e1e2a52bc1a3069610ca52ac3d7067e07fc18d8cd30855292e5e086e10902141c3c14a338d62277e4ef88069433232c6d84a158dd236aa509c73718c128464448de8802b290c00a4a05945e28424feca29140927e651189fc93ef292c4fc49e7946e27da4e9ca4713cd270652789d2936728fc4e049ab945626ca4d4ca1d1355269651d89a892f7287c4d2496d944e25ea4b3ca3312d9020e50d808292a7286c4b349419432254a019c021006500a65098028802f005c4a040478042011a021c021008501160108044807f021c015803e81072854041400d801a020a005c00b010500260048082802b2a1c00a4a1194e60052502ca6b002927f6531801493f32a3c00a49f794f600524f3ca8b0029274e549801493832a0c00a49b394de00524d5ca5b002926a653f8014934b297c00a497b94ce00524b6ca770029259e52b801492a7295400a407980f2005203bc077002900e601c8014806f00dc00a403380660052014c02900292506508801480f701ec00a4035806a0052029c96d00a500064b6800080df26cc037490193a62402475c9d311d523a64f388e8927f279c4a0491b93ce246a47cc9e711f1) (ReplayFast.packedGroup 6 0x224c5218c2d110620f2616c823000e00140018735185a256a6a8c823000e00140018dd710ce290c616c7b713661e5c3c14ba58e9a00844118007000a000c41e872b110623043db801510ce33dc6eb4a7f945e000c0038005224627dc02f8a4f13520c9c51b8021095212b404085550aba29fc1758f6d147d29fe00380050006288c61689fd118a28ee3a6883c864f28bc02f8a4f146e000c0028007224627dc0108ebb0bf6171c19389a89437139c83784ea864f0b8c1b58a23185a28a202fc2e5145e280c0018005000e448c4fb805f115a286c43d855f14fe1fa404181911d7617dc2fd84a9135228ec193883d0e4a0ce2193c823064e20e43974a3b904628ec41c8ec694ff000c0028007224627dc4568a1b10f61edc5178a0300be28dc01089a514fe064475d85f70b8e17ec51589a91a0e269c4b28ba5144628ec068833d06de0c7c0ff897a974b171c5158d0713462fd42468ba5107a0ce439a8d50974b28ac24685c7000e0014001836312f6368c4ad4a7f945e001c00180051406448c4fb805f115a286c43d855f01061f9451f4a1b945e280c0018005000e448c4fb805f0326286c321869c943721dc41180051ede28fa02fc823004e009402f874d0e11017e456887d14fe28a42128a370042189c00380050006269475d85f70b8e28ac6838d5b1376446452187cd147d008600380050006196c332865d149e259c456842510fa449c15c8021081e0e54894808280431094456887d0572286c02e805b00be00842098083174a44a62ac8624804322b443e8a7f084a0ae48948415004201fc0c5885b0fd61dcc3124a7f87f610040108a7ea247280c3138a37145e001c00280031d7617dc2fd8a2b224626a2894c8b5225144ae1fd88b910f9449e003805f0cb61994527887910fa1f743f387e9224d44a6003805f181e359c43e87db0fb2449e2848083224b062c31251238b8e208c0138007000a000c01287090e161d343b387350ebe20cc3c689a512f60054246803d113e15cc2618d7f1d5626f44ee8fed1002196c33287b710f2293a53fc36b14fd44863ef8f6c85eb155c31140218792016c003800500060bd40108a3b1351447e2f08eba947722b45138a23000e00140018a7f107e0f242e38a2907ae0d0451d865b22361784502511b81a20c744b1890f1c113d1684b842c9477288c53f83c914520d0451383d7074622b441e883f000e0014001842510fa0ae451d8415146e01fc0c78f45140a17ac2e2872309553d160d1834101a20c747178973085a22ac5218c1f9ace28fa51dc5e70bfa28bc51580d1063a258c4878edb091a28ec3ee8a3e804322b441f80230042000c60f911b0bde3d1408b911d830e06ea88dc42510fa0ae420a818f030a045a88cc8ab1bad445e2ee859aa22b1e843cf8066a2270dc4888c0c30615443e2d7910d9d0a1c5a885c48d0e8200f438b8d350985109e0ff80d1091a1d0401e8edb1346269c478891312ca08c40858427064112462478491178d44261e783d100cd441e09b8622a20b1184258510387360a141d0510187523e7287fc2c90e8a2012863c3af033a10ca222c64d10b2217414990c700ce14b436986dd088a43f60c381b6a18f057c0b190c6a1f7102c1cc50f983de1e843cf8309061a058c03350f7956e002c00489e6a1eb0d6419950eb8062239c87550f39b5a16f2878c8bf198943be0c480eea1db1ba437589b2a1d7151c874c17d1789439e18e82a1063d121624285aea1cb083c1b1824ca06f233c81b4cab8b3616740b38caaa1c71bfc38085349edb208c7b650e188f6423a86fc00b001a00d286ec7cb0e59436e3ca8b909b1716046c550d98b82156c69750d78bb617445b249918902264286ac08d010e131455450d38f2a2e4a848c46f212143462c286dca19f0b5c40e50cd8c9a18e45ba4cf38f7e122467950cb91a23e6a864c10b1226269a863c8c30c9a168436e86d70aa214a441d84d90b15431631c859a9a7334e433c50c388ce155425450c18ca6217285fce2b1a990f2e1e68653079542f63438683201942ee2b186daa173380c40050b7811a022c40250b587da1f044344ca18f623282857c6e10f3a0094013870a839f073c85750b38046009c32685a0839f024404a81cf0db942c6326859a87970f3478e83cb1d9d40560128027202a1c2a857c091012a1b6a67dc6df19f542b67e3886a98cb179463250ab8be242a631c8ccca14f0d2c82150518bae4142838c5730bae3fb47ee86b30c6a41c2852c9370e9200747bf42a3853a0a8c11850a3846208bc13b81a8a1430d2c0d18430a13f07e438a509d9232006a278c74f09e1426e2fb9082a13323e447f509791ea270a2b8d077097514762b8851d1001407e0ed901ea12b12142d4509388fe423a848c0af0b3d423e2ef8598a11b1b7c3b8508b8bc6166a14dc29b04614226321859aa10f190c6665059a0b202c2842c6031a1524b63e1848b125a34b2841c47f0b3942063708b3ea0ff0b143c88802a0fb1cd4420507b811a136a83cc5b120ef355c4c24a6b8c0629aa725c0e50bde392a48ac915136d41d61ee886aa0e71acc7ef9071833223f2837c54f0b1941b67ae8622a0d717dc666505ba0b61872834c7950e09419e1778824a0cb1d2c36f87a70e0d417e316905e82a317242b98dd702a21aca831c2ed20c31bbc412505f824a)))) (q (q (ReplayFast.packedGroup 6 0x220c8748015079201e419e836706d20d4c21e897b135227e43a285d9106227a462e913b12da0b94249839910be1e7478b449380060b94249888300ee254c894815b02860e645f48283061d44ee001803700720fac5e68a130f6e269479789b2a253000c03b81650c86259c0a1866109263d644b6511f8792058442e511b82ba114a874c8c921cb0f24815885aa16705840dc50af82b6050a74bc3671d2d14f629e90e8a0971b9c3ee8732a073171c7b48a8a8797000c1e5502b8f3a26ca7a8c6650d593aee45888588797232c1e54ea781a2041a743c76b0bfa20ea742c76d1085368637387e1226935463ee887a983f22bc43d4bf9831203c2527c65d0b51291e25585c49487033c33885ac947f03b419d40838106086a51bd02b0b79020e15b8082945f19bc2d64a2b8be622dc41f4a298cde21aa513c65d0b59288e246910e943f231441e4a1d8eb64392501c61d0abe1e0a405c7e30d262202214c17102e621aa013c2ab05bd0096440880b10f9008e0db86da80433a142d74007856a086a001c003148e009c0108023004a0d64186400593f625c2001c007000a000c4d990af2275017645e840110f5016e370904a804f10a45218027147e287a013c0070006001401389a500ba288c02d89d31d76171c7a88da1140620c44f48bdb17d9009e2148a43004e00943a58d9e9407001c002800300b6274c6d084291486017475d914f1452288c0128883113a22a444889f7146e293c3d3900112f2269435b88790f6e2fe2214cebb0b8e3d4400380050006016c4e9914f1452229c8aa8831085228dc511805d13d22f6c18e802100460094186830f074627d447a842b0592287c1b689a901a217745024429800e0014001805b13a6453c51488a700ba3aec2e38f510042008c0129155061a0c3c41883a313ea23d4215842d0592068c50e8a1e80bb001c002800300b6274c8a78a2914460f5c4b6918b2275016e75d85c71ea2453c5148a230042008c003800500060094186830f06de0dc441b83a312f626a402e8015059210a41ea83e300b6293c51b81a3115621f42198a030cb640e44bb4429800e00140018c1f229e28a40038005000600840118025061a0dbc4bd805d002a0b241b889a9061e0e8c7a88a2301a20c747178973085210ac0d188a1146e42cc4fb405d800e000c002802100460094186837113523aec41b830f0b8e3d448a78a291446017452783e3145627dc1df911f145e289c88d8a370cde259c31e8d5110b128ae0038003000a307c5158ebb0cca3a9a515d14f1452222c51183e3000e000c002802100460094186837113520c3c1d18ebb0b8e3d446b18a09141e356c47a842d034628dc2f38e09145d017675d8021004600941868837229e28a4511805d000e00140018a2b07aa0f5c4b6887b1d7a21f489487cd04da06341d04a2b800e000c0028a2b183f447c5024a2b800e000c0028e87134a00840118025061a0dc44d4836f12f63aec2e38f51229e28a45118c1f146e17f42138a2a983f001c0018005144600840118025061a3d441b889a922b6196c60f4e879d763a1c753c5f3146d3a1e5118f511d7600840118025061a447c5178007000600141b889a901a220dc8c68ea712e60c3c1d1914f1452068c21688a313ee461c743518d87aa32728c5c021004600948c4c3bf061d016e511914f14520f8c52788b700b5461e32d915a938f12340ff87b9138d461616491838ae620128b9c0c722e5460613b842aa2ff1f3446f517d8bc616728bdc7570e5945e613383a0a133426401f45478a8e1c4a041c2af0f09016e8a78a291446008402d8007000a000c1ea83d710fa21ec4b686890d1619fc041517784ce10341d05175999e10b233ac675091216a28b9c197023145c632d8878a2df1d6c420516d90d6152c69c4f8199b625da041cf8101060acc1d0516b8212372c18f516997b626da8b3c2190e65368601380250e6a1cfc6d043f387e60c740bd886aa2cb0fcc8b1c0cd063928fe51f8027004a1d8c38651618c86167a4b5c8eb12d5361e4648d86944f289c1f5866522b542ce2f990b2a2bf0c3421a830ea2bb259418f515b8b9a446a8acc43b0dad454606b85aca29f001c0028003229e274c00380050006454489d515797b60c7a8aac735004e009439b8da0a2a7123476d514f8042008c012914e97f307fc7a88bf8a2a30084011802507920c3a7a8c021067a3d428a7c36b061945361d98398a2971e244d951498cb62202787c3ef1e1d451e7868804a28b19746eb50158862053c21540218042208c80a438d871a09aa50ec36d143900860038005000600848a1d13b13a533ce33a8cf2a28319fc43e513f8cba446289ec20b07fa0ce289dc82713ed44e64fc83dd05d625b289bc3f11e2221a289ac2670f09280e3138a02a267067c35a4a3f8f2a28fa898c193031a0e72897c68917f944b60c78116a2531f6c3ec8082a24f179c891c8d119c943ce39787d70431008688f80209d8f038c0dd4da3849a094415482de9aa31e5c4d94c2d86f220fa193c68521e500861938020974b1b6441986d494ff0b2453343278be63aea010c027004600842ce405f824204740c181ba8043171c193805f149e28bc51b8003000a001c89189f70042280c31386430bee17ec4b38a2b14fe2e944d2848d1a0e267c6ad89351376282430884ed1aa2) (q (ReplayFast.packedGroup 6 0x2a9a06cc77f018e36d455d88e30ea22a6c4378a53142e239449080d890df02440478e1681b3472470c8aab1b6a2aec471874b158619d462e80d50ea22a6c39a877f14a6021441889f113ea23c447a80d9019e00f448587c1057e21b4150823081b32a7c0638091011e2a5c06c811f02f205bc1ae8eaf154d03566da8abb11c61d2c561875115361cd43bf80c71c322aac8e48a530122023c0428a1701a2035c06a8347152e20c408f89e918ba2f6c6ab886f0a7e425433a8e83178d21be1a381f7198e21ba741c3f10f8221b233acd570ce9238e6da8abb104e2b2c36f91cf0e0a1c1c23c81e912a602f42cd908902011dfe747877f1d0616b470c8aab1b6a2aec48789f311c61d0c68ecac31a3a2afa471cdb515764724048808f10620cf44718e57152d1dfe3bf8e8f0b31473e55f88270f3a2b2a3bfc7011b6a2aec3a88a9b0e6a47242d18e8f1d0616b448789f310620cf41a8877e9c2f0cf41a88e16a3970f544354e83812a024432d86650daa2ada70ccdb5157624463a789109b6b168c8e5853f1b6a27a470c90a91d062aaa854cd571a0d3a0e38785a31d061d8423f8ac30eea1ee45ec4e1990c6168c04a809100e201d470c4db590c6168c04a809100e201d46da8e198b96173c55b8aab21521a9408086d49b6b14fc2d191cb2392024c0488831104e0cf45658db5154e0f2422b88c915861ee44ad848d1c321dd28e5c70f012a023c03a87350e7a472c555453f8cca2adc048865b012a14fc36a51cd8186166a8e5c4e9220a13aa8e4c883111e073c55b51c787ea47140ab8bd0a38b0d4c18551c385ca0b8c58491c187522c1a8dfc76d06c620f23bec3bf0ef946f64468866a377283c47a842aa3730cdc0038334a36f22847c451b587ae299c829d05306fd46ce1348788a3570c341848163235546c61728309235f0eec1de8066a35b0b9c372830d06121c1c38481630a6246ae149806693af23b44eb51a985e20bcc4fc51a78eb631a28d2c36f06e2010a8d1c6e50e1546862f08598a33f14cc0b38066a33b0aa440d519b90ba21641e18d12a3332f5c1e8885ca32f08343965195916633fc8c891870d32464e202887ca32322cc8c7c7e9231b100c43d518b9172327a8c3ca9f0016002400689f8a2ab0644077514f85ce0ba47a6514ba2522d144488ba0a253221444e8b46a22b2d145988ec11635442617486e705ce29ec17182e51eda118c23387331c0208626bcc3eb179a0c6c3db8d7885eb0bd430f50f9952e002c00680091351439686f831b063a07fc0688ae0a1bf2fb45af50bd858e23f281cc785157d000e0019108a05b000c85e502b8006437a650c0031941403600191149e3b000c78e4fa380063e8a7e8c00321f132ae0018caa888b000c2224ceb800633aa7bcc003205936660018d989ee7000c8064f7180063de21e6c00307993dae0018fd09ed3000c7b9456b800615aa03cc00300f13c7e0018f7094e7000c5394077800601da01ac003006901ee001807a806f000c01b4ed180063da201cc003007129ee0018a7a99c7000c6714ecf80063b42692c0031a493a560018ece97c7000c5f14dbd80063c7a6cec0031b79344e0018d129937000c64d4c758006367250cc003143130660018c748f5f000c3d74be980062fa2605c003181530060018c1880cf000c0334bd780062f5a5f3c00317cd259e1728e94902b059c0ad839c89b703142cd438da0560e321c7c66f10cd0e3600180350072205400a838d0c4e19344f3838f13a62294600903921ca27cc61884db140a1714617865b1ba626aa26dc003071e274c40a801518020e3432689e7114a40e487289f3186227a46ab8c5d00f619542c6864312ce254c76882710c4e00d401c80330052250400b85a30cba3dac5138dd30d5e1ab44d5819702de453c7d089a90346067c70489fd09b627e41758e0b12da42d44e04fa18bf204621c7c38d0c9a279c32a8815002a254c7d089fd1e9a22ac1c78a049e9b000c8aa438f80060e3432b80770c9a254c32a8fa1037627f44f3807b102a163432189670c4e005401a8039006619741c789ab229e17dc274876f12f60b2408c89a9034617341a586af138623d421990a107463d3442d88ad13813e8600188c51f410e3e001838d0c86259c32689e70cba189c40a8015104600dc01c89530b9215cc6eb89bb137a356c7018d07134a1cbc39987350eb61edc402897b059226cc4fe88c51f450e36001807910be0e341c7882300f60bf42cf914b20db148c283438d850a0e32600c003104600dc01c87350e6e44a21c7c00300ee217c600895305fa167c1c7910907a2148c836438f80060f041c783c30c46148c03351558bc23da2600c61f180244e60ac81409e9b0f8c89c48158006254c03c807b00060b9441187a722aa3b4432186550cae0f3c0f88507183236f440a8f4d22b709bc14a51558006217c88482fd0902167a89dc8c710b14396418882713ee124c17189fd068627e281cc0032071124e00183c900f24394815849321d244ec4d9514f8b2e164c271513b8006217c03d86e10f1214943218506a1d30a0c1354493879240ac42f8493062243a44d951298e5e2692874c00312a63b442cb9004a1cb124c1e482e51a7e0c2c872902b10bd439600182e500ee254c0b2864302860e7c1418ed08927000c87288cb13ce22cc4e088c513a6) (ReplayFast.packedGroup 6 0x2adc7408aab1cf22a5c2eb803d1c3a01cc0388075113e15cc26189851d5631744ee850b10022a9c3db8c990e5a12a4008801301e208644a68e6d07aa340456740858bc22abc0488ab71d022aac73c8a970bae00f42468775158615cc4c480848eeb3a0455585e1155e123473c8a97012a024c3af8775154e233c81b883d103e2a7c19e87b703fe034438c87f1a2ba27323bac75f1d022aac73c8a9700aa02540498775159e22d475a477581222adc1a581a3091a175c01e86652121146e54d851b191e2aec3ba8ead15851dd60488ab71d022aac73c8a970bae00f402a8573010a3aac80184c308de1dd48d08aae810b024455b8573113e26ec4ee850b1bce200455382bf058a1edc0488ab7113e294c0428a170f721eec5679071117245c228dca9b1cf22a5c7408aab067a146c3af8ac305420dac55342a181222adc2b9889f0bae00f40428a170541146e19e8091156e3a045558a9b1cf22a5c2eb803d010a285c3f88ac3113e15cc1b58aa70543068c164850b13ba278c4f2894b1d5630c447a82310466400c26186b50d6610cc21890c7054209ec28d90ea9757024455b8e81155615cc44f8e79152e175c02a880113c227745578eab20ae46823f8c095012601cc03a89c917562a9c467898d1042207c3ca87f097572b3c0488ab711120cf454d8e8115562a5c01e805500e601c403a81a306b22a7c8f2892518ba2a8c6b18bab156547960488ab71d022aac2eb8055021a042c05780d11d6e2aba7dfc8cf1f7d478e45c8f9aa3c3172c513496b877e217a1d8c96b0761477e061859ea3bb09a43c2477f8b8e1dfc8e651d5840e0cca795c36d0bf2030c79551d387f621ea691c8b31a45474670e807300ae217c3c283bf1e9e09aa8e7c963063d39060488ab7010a285c319863511d6247400d49d7916a39023e4c9d70f91472e2008db2a15b0c7c670822ea12335b44928985021a42442604e6184f209fc219451f8a3e146435a4e4f85c643d26d3c2e31c3a20924d0c9a114112eae32d89669547225c3308d628fff119c25546a58f2e21620e7c5f71995040633285cd17de387c7c2409181222aac8e880ff9d022b1a048c101159639540808acb239e474c55183a9039e472c6d38095012217cc45b88cd0daa2b3c561865b07ba1a9455791a11d6e11bc7278a9f1eb228245078e2f1d5623d45d58f891cf60c7421680c701fe03ec2e0848309821ffc25e4bab8842015c02c8baa9c9f1a948e98aa3239e073c45b8acf07ba02446d380950be61b5432d88cd1586040456583a923960c4c8ee8e4f1536398416490ad08551a968e98aa3239e073c45b8acf07ba02446d380950be61b5432d88cd1586040456583a9239621ac50788f50d4a477454d82c923aa10aa8eec5f323b70d8c79d46a5a3a62a8c8e781cf116e2b3c1ee80911b4e02542f986d50cb6472c4358a091c5e01d403885a30d4a431454f842100ae016473c8bab197e2a5a8ecd0bf1411475e2fa8e56a3ab398473d51d39c3a12da8e8c1011cb5473e0e7810115962a9c4688e54839f04040e78acaa39704045658883039f073c2f98e54a3930d9442050bd86860c8284ac2c121793e6619a8f990671390604a80930fa6390281cc48d1d5f35b44c24ea9818e253220ecc2908393986049808f067a0d2c54d81ef0ece094270cc35b1dcd385e0f4830e9aa71d1c01e834b1aa535ee2378d7a92cf387430f8967104937060ed822e90cb0eb421545ffa09a2afa080cdc1118e230c56388b11106024408080950bfe196c36a88650bba2aba432cdc111862b1c44188b1118e17fc567807300e201d4337886515653786282861c977b1d445de4dc19b82040442c48658122040404a85ff0cb61b542e388cb154e2b3c5618e1d0bea187c2ee8a970246187470b89eb13d224bc62e8bdb157e1e748268505074637843db88650f0a094c1c883831545378654b834f155e2b3c70e807300e201d45e18aa3071604fc1c880f112a61e143f78cb9153e32fe1f18bee8bff232c5538acf020217fc1ee8aa3157e0efc82641018c7a04022ffcacf11962a9c5618e1d0126023c039805700ea32fc54b886b141233442ff833d06860d3454f8a9b03de37841718309048e1fbc42983bf202e40e22ffce19155e034c2e385ff10621d0c5554e198bd2030c8584cbf91962a9c1a78cbf155e17744358a0919a239846328e77155532fe4658aa701a6174c65f8e17869e20c43a185f1155536d60cc86ae88d311a4255492188d212c2488c2790855238e458885c90df0cec11e833490db04fc1cf477f82021dec2e58ea88a7f208c1ad833483eb2fd45058a1081b304fc31140d581522092069cdb51576034c2e789111555034e6da8abb23923864555877f018e238c39a8751153621bc41889f3121e034c29f909481a7238c39a91c90efe031c6da8abb0ea22a6c437883113d214fc471873523921dfc0638db515761d4454d886f106227c447880d50e962b0c70c8aab18ba034c4a28a9f018e294c50b886d152e032c01e88e903ea08141648aa723963202069d1c91c322aac6da8abb11c61d2c561867518ba1cd43bf80c70ea22a6c437883113e223c406a8a9f14a6021406980d910da2a5c067803d121607d615f81f5046121b6048808f06ae047a069c0c714a6024404780850196034c54b890b023e1f041ae886d07ca))) (q (q (ReplayFast.packedGroup 6 0x1c246c485330522019a8f7c9cb121e17243328d06a3db07fc3a087169d0b0dd44678e84a3d715542338506a3d3004c280826ca3cf015427e80670c7e04c430f51e581d60cea8e8c1e31eed46ce00880f0a27b1fa44404f7583123dd2885c15d036d43be0c990eea1ff1d2c39650fb8e9e1cb2877c18b0c3d43b609b839ea1d7126c2de50e98d1242a63ec8878a14f03a403b5091831e02b2528c54d14a10c8e1f58322a0af162c3694db3841636ca822c19b20f5410e2f385bca0570d7c1995017842607627f3c0d1221d3ede29285089eff189430e815b02813dd605381409ee7015443e8e5510f13dbe1a083d713293ad602a800920553ac62a685210b193ab61058332837b06ec0de815d00820472747c7cd17253a361b183a103a2086a740c4111cd939ee34b8e798fc621e2736c7e510f5396e15c87ea9cb30154005800d001227da72ac18f182139463f18b609c830adc03a4e1d81da16fa03ac05500e9384e02a86991f1a002c0049187006e00d419d44278ba2109a65fc341197d363e2ec8d8e98c30bbc6304df980aa055c0334427867e109a248c031092137ce2e8910a9b9f225c8534db19146410a4cac8a31329069604481a49b4f208c6d84a3994723f9a6c7c34f1c2534764508d1c93231ea44c84cf5914e43fa5fcc5c920892b3e2af8f6e95971d247bf453d811a14f2563c6eb1ee92b0e37791b2957f0d6c89e4abb85d643ea55bc6e31f6d2abe15790168fff15543ff4aab839643a2553c0a721dd2a7e37390ec953701540058009001a26921dcc7dd16290a8602a800b001200344fe40ff9b1e0242069c0a717f1024e3c18b9081230154004800d001629ea047c05519e901d60058f7280e70d9484240598772217202bc47f0b3d015602b82a1158e015454d8059069a2a9a02cc2a101a5015602b833d00aa2aac049808f03de1da4128405780aa2aac7408059154e015c563873501fe024455b805515561d8456188a5106227a462e807300ea396a3bdc35308020cca03ace8d1a4501ce02a8aab0e9e2aec0488ab70ec22b0c0398075159e1fbc3dc8a9f0ef62abc5088abf15963a346f9405780aa2aac23f80568ef7168c3bd805521262aaa3bfc3eb06350166150805901ff0154555877f01fd2a5e1ac8d0a8eff024455b85d90efe2a5a02ccac71cb60154555847f01222adc56388a91c3a3a3402c87050e6a1da43b091df10622a6c5618a9713ea0b240d188f51bf210ca150c055054132be25d8bd9130931661788824953f387423c8dce80ab015470e8dce80ab11e402a49678e9a313a069cac7104e2b2c74680d28bff198431586ac81a70f242ff409598b220c2038c03d069608ca02ac05500af387402c870480ab024455b8735012a2abc2e48057158e01543af87670e9a2b0c54d8abb091a01c42d4848d01222adc2b985c9134635fc261803d1cf501c60488ab700e601c403a865b0cba259c55940578122025455784b310522a7c65786ff157e015c56780d30c0a3a3c8ef40579c3a01cc02b87dd0f0a072c73f826a995f3874657405980b22afa54fce1d153e32be55f870b00b31e343ce8058953f2a7c41484b31ca12a7e04a8aaf157612340488ab70b921cd43b18eb11536369c54f83471c822b3c6578831113622a45658aa7079237aa657c1ff195e27c2726c5c91a0d39060488ab70b92223c3328831215227a26e3c6650b6230e468040959c3a371c561875f0ec61d2c5638a9b1d62025419e8351068e2a5c54f82e301ca377c38581c9237102566e38ac30ebe1d2c55d876315361cd404a85a30ef6477a6efc2e301ca0d5c19b40959c3a3ac438581db01222adc56385d5152e00f404a81ff1b4e2a7a04aceb1012a024c117894911e230844f888311106377c40e4dc78b461dec6e391a1158d371e39a8dc719a2024455b88a50baa39045538831067a168c3bd8e1d1cb2166454f85e305c62a5c1a88a9b03de1c2c184878d0792016602c8aca9c8339344184dc79b8e1e342d1877b1c3a396c42f870b1c3a0bec41246698cd21efc8de4dc793ba024455b88a50ae61cd402c88011b8e2b2a6f9ce1d00e6015c3ce8785209a1c2c0e583b904d5371e3db85a30ef62afc3ce91d09b871d7c61b4d1d875229fa5dfc4790b3d01664138ac700b21d9c049808f0a352eae0618a1786da0c323bac4a9177d146e0f78dc280b32a6c02c851b15761dd456387451a391dd654d80590a362aec7408aab0e8e347228dc73f0e822b1c150ce811555016602c8e54810b074c10c405995363874039851b0bc22abc0428abb0e9a1dd4241872f00b211e4150821913af074c41249539e0a2842150c74d1c3a1cac3db872f03e6024455b8e81155639e454b85d7007a37cc4a9809705422b3c4448bab0cca28445618a09141a283c81b8929129630c447a8aa703460d2c08686af045e371c72042a193ae39b45618aa706960a8202cca9b0a36021455d874d1c3a1dd4241872b0f6e1cbc2f08aaf1d022aac4228091156e01cc02b80590e0a1c240e48219142e2b0c3da89e10fba2b3a3baca9b0a36021455d87751a3931ee0f98c7a942f38743a687051cf22a5c81b8aa7142e2024529c3591079285e1a58091156e068c70e874d0e12076c7408aab0bae00f402a872d03e608bc2cf894f131302bc66d810c8eeb2a6c28d808515761d342f08aaf0122) (ReplayFast.packedGroup 6 0x207440b82a705021d8c16d5129a2522d0c4458b9ea4db019c934926ca60314bc93452ff8cba172c2d452fd8fba220297dc82505ce0ba401c52f990460c3293fc6df01de49fc007872b0e661d4410c52f788de380297ac2e905ce4b026bdce031afe20046bd84baa5e7178c8e652f18bc64bac061859b0a5e3b3c00192ef83d60c42976c5bd0b7e129c0718eb4a13306840d19098a5d7030c8be5045a08a10c2974cd5116294b9e36f8732a5cb1b7c3a8872ca5c7229c1a68fd8a5c30ad410c52dd8d324b72087c10f240d4b7e457924ea5bb1a5c03a49d180a627443c952db88261a2c44052d98dbe1d3c8f852d795d22e647ab8b80a5171a6434b92d7042e4a2c41182ed25821cca945c21706764a2c2dd8ac6a5af0bbc004821723c94b5601b833aa5a70bb403b52d181ca0d7419c50eb8bbe43aa967c1b908a94b36105833aa5971044209800c8223167c0888598a58f1afc96352c98eba12645e752c78d7216627c6c00d09423e32962c41301c20ce28bdc7d322f54b0e2828782a583129401c52bf81da49fa95ac00d13654a2e51f833b23ca49fc94592bd006928fe2098a3e84f709ec95a4bbd8dbe2ef295ec4a50e651b7636e86830b154aee44c8b9aa5730aac40e52b782ba06e295ac1930abe0ae4959c009001a270213dc55f03260ae4005423384f60b0c11952b181d61712957c3ff011e0b8c1a983fd1d6a0cda956c7e10fbe3ad2955c7d50fae3ad2954cb47114e2e6a953c81f102e0a3416d47298d3203b439485c4a54b1f4c45e887ea54714148fe52a185c60d54773529f894a129c0048038a53b0034004800b14094a6e171835524d54a6671080910e3e171278ac21700ea1f9c78a5297874e41ea48ac6af122a184a94ac3c70371333e2ec8745199e494a949c24f049a0a2416f52918fc62202947c2e306aa3ab2946c06709021662945c6eb0dd200d2944c351007a20c466e81089a430d4401e8d2110614a1e14482dca50b153c25452838bea48042cd528183d20c3293fc7e70fd23ad293ec1670b3d49ee46f8878a4f307c48d5870a9f1b3e342e24ccf999e20c293bc40b1101479e34091e6a4eb0ba417389c0902b14cc462881508a6113c0b0837700ce0a1c1ce83991df20604179863d02852056299828d00ce056c40a839b054e0bc416e879704d949ce1ba844f08a20b4c0b08066a4e3101443d526f9d7a21ec3ec8eb4a4db02fc185526b841e0cda934c3c7078a019a933ceb72342058c2988066a4cb187c30e813709fa019a931c5e10b793c6e1e08f1a91c71934471476f8ede17dc1b18840a4c30d5417191aaa4bf497c56b834315a5497e1a783491611496e571834f167d43f636e90fd0da5493e6ce924f24b549762fb876b1391496e42d88590caa000a92cc36b1455494e4559252a3ff47fc4335257918a3e8a92ac79f0e9a326439691eb03a21e2a929c2c9214149460f08308a49f1eb4001524d8be6448a7dcc72d1f721cba925c7e516c10996132800aa4931fa443d52479942217a922c8130dad0ede1db83b500cd490e1e183c100cd466e1e08ecea30322bc8cd491186123924187427f84fe244213dc27b2301490619f81f7198d48fe12e8398a33f0cf4186405580aa467a8d2c055234946ae02a91aaa36301548d8519b80aa466a8d6c05523590f2e02a83ca80070154001502d80aa40b2650c0551941403602a900c9e3b015478e4fa380aa3e8a193c055064d3f4602a8fd099570154655444580aa1112675c05519d53de602a8f789dbb015476e4d9980aa36627b8c0551ee10f3602a83cc9ed701547b54f6980aa3da22b5c0550ad5002e02a800a80130154004400d80aa00327c6c0551f193b3e02a8ece9a4b01546924e9580aa3a525f1c05517c536f602a8dbc9b3b01546ce4d1380aa344a64dc055193531d602a8c749433015450c4dad80aa36b260cc05518311ebe02a87ae97d301545f44c1d80aa30720eec05503b9302e02a8c0a98030154600404380aa010a022c0550089304602a8c1080cf01540334bd780aa2f5a5f3c05517cd42be1cf8399031642ba91ecb7514522e82710c05500ea0024006800b00721cc21b0c3611c4148ee02a86450c82019a91cc65d1a0d48de06181610b3548d61a785d3106126762e7899ca4670a44187503d80aa003481e4e7580aa1a4c34a8e74a46321ec720833aa45f015476787b4a45b14c4299859ea45701540f78e250e1214c48d5522997360f8c5a05227984247b2912cb1103fe2de2911c2c90462252c4b98d1ca4430f8c18e4ed98f721ce476c521f8dae1b6c295858a998b01543428cc510f2103c60885bca35f01548d7521d851e059c1e9521b85260a44188521980aa1d6427284e10c06010a90bc05517ae1e1290ac5bd0b8a17b4077503f80aa003481f4e5580aa0cdc3978e550e59484e2ac92118c4a315c30e920f82b63dd2906d20d1132226c5be520d96fe227c5cb520b913222745a052098b7e481e05080ee9e43064c79045678916159c261520590461cbc7a19203856e08622b8c5710b5d480602a864b0c9e019a8ffce2d0e2947f63c48783056609aa8fdc05500160024006896ca3f31e0c8fc87869e3f01543e68f1f0f0e21ec8fcc6ef23ef0ac413551f580aa191c32480031e39466602a919910b1452e8a58b9ca3e701544628d98a3e3015423f8ccd0e0a)) (q (ReplayFast.packedGroup 6 0x165c23f80290e0214bc34684d9270a064c9d593952732457c1738079083d0ca619280170c7200a40c983290d4632248a143298e960c9401481930de61a34047939705724bec3994325802e48ec2c885970c8a11fc31c802903261c04379852f0c4e1a3c43a88770d262094265808f09b21ccc194883f064a100c21a84390016456a192c825064a064c9d28414865321dc43a819306521dc465793c51c7a0b9c88ec07908290ca60c9865b0e6a1d8c86792b9008e447420a800b001243dc81e82a10652363c4d4536985ce0ba47684029802e00a4008846312814c9e9939368a74f123476c416582ca059c18753858ee232bc9e28416a28701fc9d34caf86aa4e0a014ccaf002e165c38086f30a5e321c20b939922be00a41739384995f005c32286f307124ed48a18caf104a3a4c3128e530ab2020443c88b9082932be65780170c86165c23f86390a5e1dc49e293c2a78f2c8c0688ad4a78b49a486053c387124f0a657c389002e48ec32186390e021bcc3a688252786100c6578cfd088210dc14a81d704dd4f0e46f841527830ae443c5143802e1bcc9da8639228613642a9881310f1450e91d86452782100c8a18caea7830e2420a80811ca6189471e8140a76b10449da53bf916631d29decb7f172e22ac5a14ccf869e333a9dcd3b92777482c5cb88a116854ee65a28b9d114e2e629dbc35727054ed665793b3a6a220929c2d3850c494ec60c7818b00ee0bbc05653afa4d20c2a9d6d26906214eae20d88d925730ae495c53a9a7522e0444b8b44a753222c4448b3aa74f020420f53a5904a38f49d1c2e700f14e86006935b80164dba9a8c2ed05de01ea9a6cb810b962d9a8a1c8bd0fb2433a657c3891ca600244a0c0290c490e2603f818b1ca61892014c15b0316050200bd35126b6005c379935d071211e48778f3712824e3403d80290ebe1d343f78cae9e6f250443b8caf8f0a261e1c988249283187c1ca8d4a871341341e083c30712019c291878882eb46bc1874017a6b64d4423786f30e024d7423c90ef08fe1204657934d08f24d4423f90ef26b61bcc9ae846f0e0212046578acf001227dc00b93a0805300248a14017a1de4d6c379935d26a211bc380847908fe12046578acf23f600244d580390052250400b808f0cb60f5439a887510ee1a3c33f904b0f0a281426c90f71536094c135848d0b9209c4140881d002a227c2b984bb130e26146bf892f1aae2f644de83870b621eec3de8fdd02a205d447e4cafa6ba1cd430f8f3726aa05042cd806102aa171c8fb8785195e4e8620d934b083d32be3db8f37135600d401b80390c3a140c62b887320961f345028a9b0b16005424686d921ee15cc657534d90b24d349d04f379e6e00229d0c87508354d6e9a8935b08f24e7e982813f13654e765f893850c394e36004855701b14d8e06c89b2a6b74e349ad870126a24d8c23c84812696107c9cc8078a7372e143dc8b8ea73349a4702c2e91c094d2e171934aa72f1fb4048539587fa1a349c9c009262b4c5472c5391a5762e845ce888d1731456621e9158a6f716fc9bd85bca6c74e349a884030de64d8a86fcb0d21be2bd29b8d269061d4d8e9ad93870d264dc2993d32726c622845a3538f904e2e4a9c6d35b0de64d4423c9305104a02ac03c8c8708294e2e72c88271ce94d6e03f8e5326b50ca608c832902414e260408414a68b4d549a28140a70f209430f861d01564e126f9c1ff1be54e16729846300f54e0e171830ca70317749be5377a6ee18829bfc8cf188d4df62df85bd1d6a4dee07584a100714de605e80788997132c9ba5377a6aa166a9b3d36720e94dd623084a8a63f4c7c5a088a316f9136626c85290b114dce3ad91669b230b8c6c85371801a4dbe00489b2a5774aec5cf8887172d4d560519354a6db2e645a288ab17014cae9958ba11732224c5c0536b80c601941e9536997422e6444a8b4483cb079414a5351a6a243bc00582b1011e1b9438082e703b14aee44292baa6cf3f1c6e75365881a103c0055363910e4c9a9b0c86b10d24ccc3dc9334a6bf000c42f535d85720ac43c2535b8326062c310535988261044005535785da4d2c06281e500cd4d560ab8140a6a301fc9a1808126a2107c176841b0e0212049a55353974e2d545b285c916fd4d1e99d8b9f268e2e829a8d34300fe003c3498bd50c3a0bd42ac814102ae056442f859b264a20cc43c49d793ae1cca9a7d22515f149ee200927aa69b306442f534ba4d24d261a98308a68f226c5c1534582b20c3a9a1c2f117fd4d0621e843910394cee99f933b17394cfe442888f1701452e1b49110a25344a48a5533d973e209c5d0533b91122dfa99cc36f06114cde5d08b670cca2e0299acb790cca2d7a999cb9b16c619945be53318e322d442468b60a65f0344571532d970e12345a9532ba6522e6c4448b7ca653221c44f8b82a64f2e6c4458b40a64b2e4c991c82717214c865b2866516fd4c7e450889f16754c761c5885ea6371bac4125319a41a2e645ce88a517014c5e1e18066a62b209c81e4dc583fe3712989c8271cb14c4617287850f3236f4876d1af21d94c3e0c480a701ed4c360908f3b008d43060f783670621286646590c114314c2e36f85c10b7e156c234530983321abc0bd810aa60f1a1c34192b380164aca868c8d321a146261729188a60b0bd47298622a607) (ReplayFast.packedGroup 6 0x4e4433f93189d37208c30d8e9a9dff0bc477f54838c460e443c449a985e226a2a40c69505e604fc8bb938ca8ff4e6c43353d98fb622f49ec547d8c3a187c291813700cd51ee1e0885ea8f309740ec5395970e221c5c651419106450498c5229a4522c5a91fcb3d07c62c4a780d42716190ed603383b5247d26a613483a0802f26a400b82e5272a14bc2cb923b235e3c040ba547785ca0ecc8a55471a8e22c529cac9a9272a16543809473890205d2a38c3e3167d51b658a8d63167d4e5600b89a90b3602f406282e5090246bc0339395073151ae3c194190fdd4e561309394a89351240784f5381023d4a9d6d3f70b354e66a388ba0a70f085c1995315a83646e24d4c9a90c86517a4fed32d16c526a698a87670e9a1d7c38086f328d612044d485910b2e27f266bc3eb19ae2f324fec9fd06d64eb24fec6392656236c65b8d5913fa397c8a788249cbf4caca3949e7a7ee4c14729807f26a926a624093150eca1d9c3a6870128d6397c1b59399269649a418883090b2a030c93a914f05ce448c4b689ab134a25ec50289f91352279c24683eb068a040272fd3150e9a1d7c379946b270e397ca3653778b1601fc2a89376a8eb2cfc58a8b851f3a2bf2a36c701260a416c9fb946f287e166c41c83109cbf50645018e5ea70f4c54a3586f30e021d7c3a68765190e1d9c3ff946d1ca601fc2ab854d270e498ca3a859510720c32a3ad3270b36473406281b70daa51ce5c99471273651746f4547196662e345cd8b05168e440458e546f8de62092a36d32713fb38f47a789fca8bb5174507546ba62a51b43a6946aa8db4c544568edca8d74c54380848128d622e4672836b24d21654188546ba62a1bcc41287670ebe005ca30936d190e38f417389fd92f625b400a89f913fa269488089f6a6db4c7c9b65461916e450298ad4610c864c5220fc009083d51a69cc937105ce274aa33d36926e151963dc8bc2a8572dec44d8b92a7933b0ca1589609d8707fc7614c559afe31525f2cb8b16ce2e645c08be516ad482e90593c8a8c7081401e80b0a8c34c54a2fc48126bd316e2468c5aa8bb23d46e7cb2b17262dec59f8afd1b9e2b8a9f5d3eb21ae174c5a4545b8bea4732a2cc0751d6a0ce2a2bcee310d2513458a538785ce4e1aa2ac33d06214e9e4138b9917162d9c5ab93e5274d514e0538034a8a320c45c85023a0462cca98ad315264951260c89448a89f35fc801544d87c62c7a990d321173d512e0c485c4a89306243105417a82e219a20fc00b083d1b163628452a88f4c0c3c24ff9904e2e2a6f4cde917862cc47fc8b2682ab0554749544581824a0a501c5031405406e80d8b40a8870a848fd9075256551061718355061150fe0ac8e92a62b1bcc41282e705d2250403d8079262950f67208338a877187c31186931ca550e65bc8d4d169950de5af8e0915c10e165a98ae5162e4cb476d4279900a09e4400429f870a0a7c1c05435801204d4a19d41100cd50c624683d7181950be3e6887ea85b12344f8942b97ea47b2a14cb23161a2cdc1eb90dea84f2c2c6838b12a84b226c72c511b82c6446a7d2cfa51569508e5978b0117122e5c5a191011631508672993ff0d2621faa0fc091158e29eaa0ec4fd0005506e0508034a8331e0c1598788a82f50543dc8b171eb22cb2a0acb291eb22c4aa09c07d0fdd50463f2940f84b61e12a06c13b00ed4b4e17792d2a817404403354098fd20834399540783d60c22a02c67b0b79500e167844ea8030b9c98d53ff8ab2394a9fecb1f07c62c1a9fdc5c101423b429fcc6ef04ca1e129fac13102764fd40334de9968e2cdc6f48b3aa7ef18749f68622a7eb404403b53f3a6aa0c3a9f8cb671716341c5ab53ef87ae2c6a9eecb6116f64f7468053ed831a4d529f5cadb0b9e2b629f4cf750c454f9e9ee886aa7c74f8c43553e596620fac58d53e3962a0fac59553e18c421b540c0937699cf177467353df96620f745a253dd96560f7459f53db8c8625e29ecc2d110394f5e34993d58d2a4e829e9c00902814f469cd88691416380c4028b8ea79f0dac18553cd801626ca9e5c2b105560a529e4cb99114e2d129e1c2610f114ed63ec85608713064c1c44029904a0bcc1788ed0802f005c2cb80290a5e1c040ba53aba74a2e045ce88a916894e969d28b4311462dfa9d2c89b113a2cea9cbc68f0b7905d61728174a72b09744d9515f8f0a1e2428187ee89b3063c75a441fa626274a014c0170de600a49ae841f0026132c56781930019107e26c80290de64d74643841e9ff32844591441f9282107a26cc0290de64d7400b8ff9099613642c88c8722bd4e166699252a2bf250420a915b917233927fcc61710ee1e0a26cc0170c72005c01484cb2476165c23f86f326ba14bc6438ff909b21dc49e2915a89b31bcc0148c8726ba1c043e687830f0a140c14284d906224d048adc94108293fe664387510fba3d3c97d9166928320947a782e900ed132e0088505128100a623c8028886b10d42658b7d112a2cea265c893112e2d0221acb83173622ac5a34329912222345a043258c7e019a014c0290326005c38086f30c7211fc2cb8591064a0ca43a684350d46450c1ac9382886b064c3468825095617041978dbb082e0ddc7fc844326190ca619280170c7200a40c987010a5e0ca4351808122864d2c20d4329864a0ca400b86390c86))))) (q (q (q (ReplayFast.packedGroup 6 0x4a8e00986ed254553f64698c7e83bf077c12f8294807f00fc26254df8dda141452d4ac389fa2b0a848c2f329be424400450ed85ca43b403354f980062172961c56b13a61bb4961456b8dde0bc42b554d185e6537aa5ad23b24c9079612f81e4a5530b948d792a8a9371e6427e858308f6190429a54938112022c218503f801240fa98bd2a91e364c5a954c39b073204dc9545457818e041a52fc6ed14bd4aa61308066a4f300c40178716a4c313f429a48658586219289dc5f129a13de6063810a99db4abc19a4c5b80ca49e23d7d26126d65102041c08329f61ebc370879d29b226923d7c7af1729237605e859e90df23747bc47af81061ebc4418c7529320374954949a8f5f53ec041886f0f3a1b8438587af19da316c1e48f7983e22fa48264c5b8f3a3de446ec28f0f3a1b840f4800309fa47f2437c8dd19da020ca7d82e32276316c1aa81ef061a51041e880031942191c38586e30dca4fdca0d84f510de31cc877808ea2770b8c1a983c906121bfc0f88be910bd316e04194fb18b61ebc3b880831ef2000c323913b10b150764f893259c06345e5c78b7b1fa6200246ecb910f5e33b404194fb0e6a4c9462d81ef0e16208c46e83671a2d23769cd9457141233447bc80030c8e216446e95010b32497c2e388309ef3217c7bc863d11b94c963d7808329f61dc462d9324a74f0cf48af8f82a64b190c42c885f079244ee85588dc9daf2cb45e68b1699db020ca7d94d918b732843d994e28f5f020ca7d87a729b21ebc37089a58e1607c40f48be923fa507482647af810603743d394d90f5e1d843b194fb0e6a2e444d28c5b0c86217c2cf830329fd316e62d8b2a934b190c42f859f00060c1c05e93f709f21c2c37289a498b72bf458a8b3f296a524c7618bdd106103763d3863d2275020e99e94fb19da4e9c04182e306aa3f4205cc62502b64032041cced29f2316c5978b9d264a2e5c9c88b010106283c47a80b9067a0d4c5a183a91dad02e60418a0f11ea33b462d9325272253e459782e316024e9c3708b9729f65424a72931503e207a48fe89d309fa019c05c8135061602b41d183c701ba2d0c57382c907ba0d2c215408399da4e9c3708c5b264a4e44a7c8b2f05c62e245cb87b910d22f0c1ea8b4306a654240418332a74f316c5c84ced98b653ec67681ef17221b84802870b29c64032676cc5b16322e249928b970f721cd4a7c8b2f27222f345048e2b1c6a2c0262dd4f9264a4e44a7d8735274e0b8c41395170ed207bc657835516ae02f40618fd115d2316c73b834f168a4d2c32093f70a4e13e438586e513ed316e5c58b990f7227c462d94fd17ea19ec6765517904e4c949d3939129f61cd43b890ab1702544ca8894fd2a2b1b8464355138bf22ed2a88cae90bb2533aa7ecb8b17321ee44f889e917ea3174389947f0906196ca7e93369fa307bc3708fd10e15543e06e8034aa1b171c5da8a82a62b0b8c385830d0dc61b9498a4ced990e33b495853a7a64a4e44a7c94fb0e6a209c5c58b3117322c6c3dc8bcd141238ac668871503fe2c0c3b493a716ae4bac57483491ced542637f879f2355457e05f83108107020ca84821122bd542e2e284d10b7d316e5c58b5717322d9c3dc8c5aa64b53ec99287950dc21c2c0f894f903d247f427e94e300cd541e71e89f8a9c70314a71451591da266c28a417b82f6541aa84c1d101050a6e0fe829aaa0f05cc08545158982130c28a8578aa0b173c0679288aa07067447e55018c72516aa7fc2e3190e1b8c37286f5262a4be2a7ed2b1190d53ee37e8016a9f3536437f93250f3e403409b82e5235e05943bc839ea17315cc85c54f790d6219c91487b9247d53d69cd8868a9e70a1c1cc54f1a4760bd2a4ad495173d53be91d861ea99748eca66538da71a2fc25e9d4cb17a553b634990a8a9d72d5c2468b66a9d30f045f454e7967e2e3c9718afca9b35364321896a90db0bcc43654e58a0a11b43c1855d28d5538e91d859ea9c3187c30e813709f2019aa6fc13f12ae2fc224ac49500f55376369844b0da9536e1b4926ca07b002481e54d99cfe4c92a6bc00b001a002494e85cf135546a617591a8a26b1f4489a43258c760c92a6ac7ff0b89291e0068eb5148d534e28187cf0f05534631c8598a99f20c44138b0306a22ba2a66c5990b3e030c30254c385ca003c09f8bf1017a530c32094c583e205d2958d2b12989255e881923a8353241c4ab81a8a99713fc03d54c989fe0032a63c6e30dca26caa62d4bf0b89530e3128525235e5306661839f056209b2a5fc6e30dca00d2a5ec00d027a1892a5dc57316913d7e7af9022a9734e6c5ca549782ea0b941419496a7df4fbc59854b78f9a2f02a5acb510baa2deaa59c039006a170aa58cb7b11562cfaa57c75f265552b6142878888a7114c41a844ca93f22d4a4f54ab85ca440aa54cb2115e62d3c5858ec31669529e15982af0e6552964528b40a9470bc412e83a0a94317ec8e6401788f2005aa4fc6930d2a21ec3ed800ca93b4ea45d08b8311462d1a922d2450da9526e5cb889516854aa619492a8a93352645cf8b43112e2dfaa4cd4991122223c59d5499970622a45a35497a35e0e62a4acb1907c62d0a5d7cbaf29270d0c1a38af0a92315442af881ca91f416c5019419001952368f78d4ca91722d475e54898e9a1fba6b4cd691309521e3e6887aa90b) (q (ReplayFast.packedGroup 6 0x40f2722c7b303ce1c2a4d2cbe910a209be0f8870a817302e401289a529f609bcabc95909bdf2cb45778dff163d203e9c48b2a865f1564284426f8172020c01289a5065e09bc4078def1c894e9e2cf94e319424e5e658885e9c8b187c4588ba9277e1cd444083d521de4d54722943f1d26217c37f93a7106227a45ed913916554dee5c3921596822c5c7618afea2732e1459f8b151d862bf2722c735104a1bd49f9919f074620c44fa88f529cd37be40780b904de187c0418025134a22c41978ba90c3a4efc39a95892b162204a6483d51c8a2ffc41286f110be44e405391b9067a20c44fa88f51bdd3916749935100c614226f7c6f12af6217a407c08304de02e401289a511620cbc3b494fb299919265bd81a315c50b860f78cae84df009405c89a501064efca7d8be90f66203c13783cf03e21c2c41186e30dca5204440830f06f655fc05a807684df2fa43d986490c8e4efcac4958b10f24f4c17088552b0e09bc9a88e44901f2fa43d994fb03da1c2c43c888110aa4f2c137824529010cbe04193bf1df65534407861f0c3a4d54a6a832f1eea3a7c5538159242a217c3ff86ff272e044c188480f8106553477d93bf0c8e192440787712a163dd4312832f1d3e37ba197cefb2b1603ac19794c917fe00d2407c87910aa21443238be91df64efca7d876903da1c2cac693cb10461b9440792b104de4dec122823b0b720cdaac8c6432a8922c631e88b119d5563e72d887ca42b542c7ba80a700c6485424b85089ba30f5c6e8558d97d221e477d954d10a255fa9c4c3d716293a7e03f93889bdf542c6f785ed1d3e03baac5c41111015536aa68efaab13104c440558780fe004427f81410c49269605c879d0dc253ec4d25585a09a187c147815900cd560e7a780769b3322cc6cc558189fa1e0aabfd3cb082955f67649474aaf70e8ca73557980fe01f43f55577917e364a05cc0b9271d55d631c955c817302e40129210a3cf22fc8c94325864a479c30e5211a9f642acab78770817302e49c7480f8dc611a428492108173203c04187e50fc61b84a7d80b9104e250472c40b981721e84802957385062f8205cc5051bc202e4951556faada48eca77859f0c3a13f46fc556d83da4012407c827172653ec012880f0ee24986370956b2ada5512407c02529f61da4ab7858f101e12bc370956b0c3e4984aa2548190461bd418454358dc252029fcd3f9286a01e2ab8c3671fa1203e0418879101e237aab7c6e10102140cab4878b04d6075c412556daad6333430f84df09a24982ab5c6452476403480282830f094986098900d14c649849fa480f9df6203caa684032a16291aab4c50314b5557e93d888084df4014385826f0529484e909887caa9f21f415c954ea4270ae4aa6950b1822484c75a53dba5b6104472c53af86ce4eba6f7d50b272e3dd424b8dee92f3100c2028e58901f100caa68eb4804b020c0128979101e4f6c4bcc0250106534ca7d876112f22e42aa9d5531711534e012808329f6534c5c855438fb6100c43f54d9891a4f22a69c7610dc21f343ca95610e1621fc77d88bb2995009601294d3010619fc347876129f653643d58d25247636242cf80c10c09534e9ed8024a88f103ca688076a7b753643d58d25026e53ba892c6e129a5009604180251bd71e9c9ed4025810600943b094fb1bd53c7e37087cd0f2a3c7caa1878527f2511c86793d904d537ae9c789798cfe1a3c37087cd14e65332012c76129f6020caaf87a701ba22bcaad89791bd62ff45f486470c920a2c14785890e16207437187db004a4f4c2849124aacf18e463b859f0db206049aa555f8106557c01254cb83e2532aab2c5250c49558e00592b4aac31f343ca953eaabf020ca7d955d0c8a34949c787cd2a7d4fce37a93f30c3d557630f859f03164d52137c6e504dd54fe370935d29031e1489acaab0e15203e73a8b91226a203c75e513584ce1f6c20691352a7e1e1a961ce750fb61034961948105e6255aa98c5032a61556e4579540aab336f4a6955578cb61ab2aa9cec3163149be175926eaa332ae4a8c8aa8a4df102c937923089b31a3c26c955292af18644ab554b968a2e0458d8b672a962ba226cd53d2a1653b401287db09b14f4e9e9800d1bdd5556a648508aaa71a3ca9e94ed004a1f6caa68a46aaa3104443d554f88263962aa6c68f031e062ca6a8624aa97068c75354d5aa165352aa4c37308a9551e206856b00f1551630f93550b3d550eaa086930b113c7e03180651e3d55063e68878a91f1bb4282948eaa7f3a6c01254e380c2538aa9ec68f10f13c7e78f806681bf037c01a4f1f89fa3c7aa9dd3f70b3d32fe5048e2f197d54e65eb864917ce2172436c26110d954de15781d1044154d609f807aa1db141403c4247851e0a2c1234779826e1de487655338b1a138a8fad1f5233154c652d94b4aa5f486c91d552d9702176457453018bda4bac980847326d14c0697595252602452aa95c26903b151965cc8b4528ca2cc2a94c15d02be0c2a77ecefd26d1549e464886108ae06bc68955258bf24732561c799158551e61789478aa470bc41cf552185620e6aa8fc259073143de00690f6aa3b36f43e88f90aa37023404486b4a3ab0bb48ea52c38ad64b0c4e9879b1b7a141491d9106aa3302340438aad091a130aa8bc36d15cd54061dd81eb05ca0c22a7fc07b0a11) (ReplayFast.packedGroup 6 0x372c75350698dc241a2aecd0411dc93c261b78f08abaf382470f8ddaabab3ad403a8c28aba71044ab555d1a4222d9aae7c1f31c9d180e3018ccaab9b1ce46a655bd903e3b167628818a4974a74201924a9cdb100c736556b916a1f6c43d49ab8012003400589aaa497492c43d540586f23bd29d3c6e10f2a4d729b0c28b103914b6296858ca5e3218c9b04de9a75237a2222c8c308891bc637986f0934b26949d3509981124262667c8a5199d4a2e208928aa513176c9444d218e92348240ac8151e1548e61b692f0a3cb1fcca02511f80aa48e27b5c2ef23c933fe1de911e995b3b747b54c3b8fba54f43738d5119fe21e434c956a918f231c61d4a19919628646568c18aad7023c399809105621e2c9ae852723d541c644f907093b722844ed4f1fa24a3c7a3bcc77900cd424609f90909bd3218c6f44f378dc23cda92ac6eb24a9551e1a995bc9abf17246af531580664c529b3c88926cd488e19f9222888b17cc22246f18dbe1bc20d4c08b035154163a49504a9131564a44530d85ca53028a0d1412721426600c9098a5171fa494549d78dd6275a944c749251134862ed8d20a5333ad494c4857a10a4c3240ac8571029384e34b8e12aa871b84ab549a5934a3b72a73d4e72415525e032949693cf165c4f35205802648122ffc8890bfd5476030951ca9731f94aa351e78d16479aa02c70f2971499e2ee94048997132c6f052398526499a6fac6eb1be943ee36f90faa45f14cc91751d18dca47428e3c5c92471447e17191c68887110c88f4327917e0c9a7b4c6ef1ed13d7e1be8f5ea94b22f4aa14e458dca3912a15c6430b314faea52942a9b230d4c6c8530790524faa940c685260d47a61739280932302048f441818dbe26420aac18102a909ee43b827aa0db118c836405585260152ae5c089011610caae4c79d204d571e3dd8bc4a24b1e54892486f8dc21e744378706ab8b0dc4ae05437a86e2c4aae1c1eb049957062f78840926320847998588825b24c409655bf968e2e0c5759023163a2c14aad8994a96716fc3708795104a1c1c05481cd296556f60f7944108920942addd5bb0e821ce457f55bb96a61cec57955b996363b0c58155b799a6373aadac8d1189d56cea8a8b94ab6307bca2051ad83d246b2ad7c8b91079472630091c8ab5b1e34400451b87ae068c06883411bb6258c7178cdb12e6042c929843100762c0c15d851aab571b845c955a9a832569e5558788ab4b04d405655a386e24212882c4e909d644142ae95a19d3e2202acfc825039a1c1aacec8b510fa02e441e8c0f0fb2359c0c583890c3e189429285090dc62094acdc2f70e1156666698ddb8682376a9ccd3272731565e36d86d302c256560c181b6ab27359c5b04a01940223d47b7558d91462cfaab3c28f00cd54ce5828fbd15d91fbe299852b104102e605c87ef1dba190c419859b0c3e16640ab801717ae279aa09cbd913b220129f0ce331a394dde9bb93e09d530f5475450f590f21f8caa74ef9856a088272fcb990f722e8247bc07f28251fbe05c94fb0fde54cc3f794fb21ea02e4ab3923b03e2401447b883506d6512247bd23b29f602e40f890050c821fbcac3876721ea559c47b89e1a6da2e3ca728b928fdf02e4a7d958729c61d9c3b290f52ace542c3f789e106d60dc472f49e1aace53eca7180b90fde43d43b3958726562e3c5c9958913c223742cc859f0c3e5574aa288330bf63be403b86e3104a0bf422894e493c302e4ab394fb29c61d94a8587ef0e6a561c5c794b91726190491d81f12436164c41f88db24d25204385878d172a2d445b089e116f55626372869ea43707c497c921b0e151fbea7d900d0fdd54ce2cc955d106621f2a69c07700f601e49e948f791ee49a42c98310a89321f443c8e9f1cb54c5601c807b2a6543d605c835905c653ec3b394e30de2316c91d8067234223742cc88330bf643d41e9830903d246e401a84f9289143d6171835918b648ec2cc85fb11ba4684a71806721ea07a4385852729a543d61718359237243d407846f18dea1bc498a50f585c601f41ff821b21e9561e31c85f30b3155fe57c8b1122022ceaabecb8f29cb55f459554359b7617120d8c3710c0202fc0d8930c8fdf1b8438594e503e207a48fe85030fde38f403c47ef8fde50d2abdc28905160c3aabac8b91b2555be0ed80af2705559e3af80b8a2bb27341a280d122b9556e6698ec2aa9b38c4190550b8bc249826afc48d1abd498693085bea9b3068c08654d39f5a4d2c3208621289205040c5894ca6b3004407752618b7a1ffc907521196622d5c5818b4529b22c6a8ccc9cd12ca44e26ccc41326b24b2c9b740b9810602e444192612422366431e91989b33556ca698b9716fe22ac6cc8b42a9a7556ca528d992855484693080b929a6484498c54e7880610144bc800b0012003444c8014a4c302e4441926119d7190c67554a5914e22a45be542ba94a2cea930c08301722e44930888329f650aca73880d2acd539eaba887ea4c32e4405c8b8f11322e4a05cc0b924c22e42a1fc6390c39483e30e920f0c49276e1d48dff13b6213a9f9c0d1068a0c7a930c0b929f6020ca738de117aa187c30e84fd24c21f9481e813b02624fca930c025287e1dc4a7d9260a9cf53ec91d94d583e24012a1fd4fb2add4fce4e9806703ce40129e5cde1281a187a9c4c403080a))) (q (q (ReplayFast.packedGroup 6 0x57ca7694490172294a15cc2b909b21fac9ea887889b313646b084fe89b313647f444ff857213fc6cc887d293e1a549ad44ff85724c4478d815f057213fc92e940310fa1a549675403882a21dcace52cf953643e44d5929d230e4ad68ae903e89ff303c43d869508290ae627f82b924ba1f6cab5919785561d7cade5159ab7a207400b85890b3e14849fb512b967a2b5c59b8b3515e24574584502b96f2228c59e4d27aba22e2a502c6f7002d13fe31c95870cfe394c30e42b9857221ec6b0840d08223b740af8f7f2c5a278215ccd611efe281403e87b705720acc27f887d0d1e3d244a688251dba057cb1682e513c1281603e87b705720accb2884ff9a4e13fc71e4839a876167a27fcf7f008a13fcb0e962a89ff3dfc411815f1dba4db443e868f0cb6278491880a11072171c27f4839907653ec2ce44ffab762d845c28b3f16a2585c85f89ba82bf22e48cb815f231e1a7c006800900ea002c27f803920951a7e3498cfc89ff22e40af918f232e4e820afc8b902be1a4c89580b9189d057e34f84ff104628148cb91e3117200242018e6d02be21f443d868f1c823dfc81588389eff1d9461e4839970a2d4458a8b6115fa4574571469fa32e22e441c869322561a7a41ccf7f09fe465cab1964f09fe22e48f191971efe558c201887d0d1e248443d82ad140a20e27bfc6e109fd281631c85f30cfe51848ac8a2a8d3f21e42ac8f7e89ff1a7c71e9197140a1a4c03d84ff22563dfa502d19723c622e496792b51cda003454d8a051e4e25ea502d18723c643e40068f4d140a5a4c8ae89aa9eaf173439d8f56a59f465c45c957508020d7c347887b1e9250f20afc3751172100ca0182cf10fa11540af8f7aa56b465c8f188b9256a100c03c946110fa21ec34782ad2d2612bc41ccc4f156e53ec30b859f0b32446c41c92cead2717dc8ad569188020d7c7cc515d891a47b40ff915ca32f22e434a91928fc31f848cb568f8952595a773c20f06c63954773568d918620eab45cb21165a1d1c5775689acb6119cb2b56878fc21e2ab42c07d05ca57d2563c013001612a43f48ac6ad0701d401c904b13655a061b88a6aacff1fa403c84991e8559f6a9481baacf7103489e4c51919e3142b3cc07d00ee0bccafa5677968a0f8c58d56758ab6157c39555f5abea0e82b39c2ad05521cb2b38c6bd0d8620eab37c2af05661cb2b36c4a7208559ae130879b0f0923be09f88ef17e159a62ac85551be9559612e839e91df55944775667968e3f645825665acae023c608872cacc700dc01c872eacc3127490c565f85e24c6ab2ec00d001658da3f6c72f0e560adc3f6477d8932481212cc2590ef9595e3978e410e55304e3ad84a91826595ab2dc5590aaa1caab2cc72d0aba1cbab2bc4a9006e1cba1cac625027e0e54b268824ac8f595475a9646acab0d8c75654f385ca46bca7987b4aca71cec6ff56518dc6593e3728078ac9b1b8c372807a9a4f0bcc693564b83fe1ee4812564981a60e82a70c0d115ad09665f8826304b2538403c540386ea500ab23c2eb06c637ec0478334ac8b5904382852700cd590e37184b6a5ab4d0c1758bdf0dc652fc96a56418e120a44382442796ce2e2c5ab8ae91606109c58d563f83e20c3ab1ec3791e7526a603f8bf3081e26a4abc527385a20ff4939563b947a2a0455e88fcac7314cc3da5637807200d42e24ef786ea233c77b545988365162b1ac1ff15e158ce7188ee0ab7f56fc5995631964e2cec5888ec315f156e659895b916895486a90839e9043208440b82ad05b5586e0768eb4a0c30bc4830560d8b7a16fcb06849b2c35582e2de85bf0ffe582ab17cd250e094e169c28ec2aaff13a427385290b1937be6f788010ae655fc5c0537ba6f62cb2a26c31d1f7a5132ae0c3792b8158b6022962b8ece58a61b795daac4f42643595623ac4630a2b12cb21230a2bbab11c08f1299588603a9292ab7756ec5c38afb0e8e2d3ab0fc3e3204958761b18ef4ac372a9c7dbc6251f6e187a7bccf790b89586659f961796f619247e986b29d5b0bac2038eacac2b217c29a9242a64b4c9450556138aaa1892b08ce0312c1583e27c9242ac1b16f42df84672c172a9c31255398b7a1ffc30e4d8181ca3602a74d53929d157a601a8037066d49ce22a844f02be06e240ad27310294ce60f79338a62357a49d04f1b916a3afa5f4c40b23a92b0e5f894e113651de617286ef04d21de498887cf001604f41cf8ac3235d21b6a4e88668ef31f441339310883b0b941df877910da3c6c01b807900ee00d420e477997d225ac3d18778a88f1a54a2356098f523baab03c06300c21ed2a95c6e105ca07a4a95560580c207c46005603a35e019c09b930cac0312348f655ff8b061392afec3712bf157ee3b3836f245557e617291af23620c2c0f880bf00cd57de38580170e0d460e39c9182abeb440c13655f38ae642544024f57891a3d5aaf8c6e115f957be5a8874115f957b63af9068abd741a45c955e98d2a579e207887cabcb067c35755e383361aca6fdc2eb1bf55786018802d005e443aa74c85929d2216aaefce592973103c4d45177a9720bcc09f9176935304f44d4807d0d2a511ca5ec505297952e63f2826729721bb4282878a9d1b0bac19a8e8d06753c0e3b58f02abbb1d9c7124d0b8bfa342aaedc1ef235a094412682a904413a9e0d183411bb6) (ReplayFast.packedGroup 6 0x1bac03b469f85724f540af87350dbe1d2c3a8882529f64c7432286410c8618e489e869f13b61f9c9e984050c72459c3c694cb0e15459e5c887b70c724d4c32193190c8248eca6592690e160a34a0e8831299e0cf40d5844c93b7057c89e888124f6459c04293d31d26584c973469f82be4c7431c93530e96190c98c82b9227a1904322862729f61d4402386df0e6a4f5446f869f10f221f49e987b7031e0614a65870b0f1a4f845cb8b9d16022cbc4ed8b42a7c3527c41894cf067a030c08b531da9f61b7c41287510e961cd415c93d502be187430f80ab2aba55142cc887d110204c42e388830f6e0cbc03b84f900ce4c7445891e70bea32240f8870b0f1a52f45cb8b9d16022cbc5a18b1927c237faa5ed4cf293f27c4701882726df2e645818dff16890cbe00981cd065e149c38551fb8c3a020403e8e532a89459e03f818b08263edc31280130dd2119c8b3513d8fd244f443c840311bd390eaae888085730ae43a58c138dbe304c23c91fa9c6738cc53f4ac796223b0459d42b982be19fc3498695158e196c15c86270c86185c721936f02be196c33f82b90c4e190c36f86170d261a5456388251c860ba403c4e43956e120c5c89353104e20e65cc8b8116ce390c5ab42b98d261a5456382b90dbe1fa434986950cfe057c412931d0952507c05280ab10714c7623c94cc8e3b518441286eb0e3a53fc440852726395186178838ca80726a44d953739942217cb079614a527589c26150ed8c3a2fc47bad65b0dd62f4a609c67f02be1b7c4ebd4cb0e1123be10692e4857326a49b7415f82be0ae40e9c5f725b1057e15c815f0d1e178460d9263094e12940e9850926d22faa284d20f0a123edc0318f7483a70ae43479263094a129c2f0965f182623bc768415f8572057c94981d30fba304c4eb869321da4dd464c49d78fba1b9c97e943b099612a4825872b13ae0ad49b950ed83a6304c15c8beb0fba1b9c349869514e62b1c048859f27ee02948764c1385722fac3ee86e720c245dc179910514f626a4a5e41d3a5260ae40af81d30dbe1d3441294032b3611e48fd943b1f6e4dd4b4780ab0e5e01f46098084a3f71a4c34a968e9d4f461c94e82a121ee43e475391faa89302f454f544785ca05d41dd8283073d074e15c94470dbe1d346478479104a164498280ab2cc6074cb2c93750e5d511e15c941328061b7c3a696410e0a20f491d88ad0b3e1ed429393f6a87b22040c58fb70c4a119c7a1543b8fce5682a09c8b51f5d4c465cc93111681500e15c93d58dbe12da9bcc7d3181d4b5691d84792a754a4e64482b89a930bb498d451b841e4a4a15cc51b2a2a146c15c88ad02be352490982e306b2321c37195e9017a4e0c18581f10df6538c1e9521385da2ffa6a4c51b08160bac6a4813f29a2255c98288dc9a93102c96a49a98d261a54006451b8a360ae445a8d490d1e178460d89a924264de47cf960ca6f3352434785e11f3e582a909d17720c2441475a4d498a3639fc6a4511d8bf658f26a4c51b26860b947cf88250dc6511ca6380f51a91441634987e30a0654c431286ed2a693586004800d006527867348f848a373e7c4f080b90a361784a85960d19a71b848f8451b93c202e415c88b5115a22dc441815f19a62cc45cc8b4517022c6c5748b670b9a146a669ccd3039e17dc4f080b9057222d445688b71106057c0219213220a3ac430e86410b1a3a7c4054cd382be0114669962b2255334e15c88b7116a4c44022888302be58acac4911d19a61b8471e8d61101612bc531950712f644044b64d618dc238f4ac48e9f095e298c6b049e19f3e27828b4c0b70b393e7e2fd91cd01860dc4a9785fb06e22ed400b884093c30ae4438868f0cb622d445b815f13c21b84539906b008a3e7c59e8b4115ae2cec59b8b09166a17342468f85134635fc7ab962b15e13e7e15c8883116e22b445a865b0d1e21c44f086e114e641ac7cf8b3117322e0458d8ae916ce2d5c0d185cd1bb615cc8b486b29f3f0ae445b868f10e227843708a7320d63e7c5bc8b5d16222c9c56f8b4d07ae0d04606c48d18193e7e15c88b7116a1a3c98888830cb621c44f086e114e641ac7cf82b9116e22d4347931102be220c32d887113c21b84539906b075201149bc8ae115a63e74b158ad0a6f34de47b7834112e638bc6ed962b28514de60d18b0b161a15cc2e886b31376356c7804f9f96462ca45838b211f3e2b524f0c2b9116e22d40af88ad13c24d6e0e7962ca6232b9458b8b7d16c62cb4967d5991edd484e5c98b3f19a75394669511d95c22bec5af8b291626566468e4cd395ca2c5c5be8b2d26f6334c7b74f9f8b9a068c24685731f0a3c7e73486b285730ae41cac36f1de90ae615c951507293666246857328250e5615c8e7f072a17cc33f80b910750e5676e815f072a4db490982b91e9e447478f8d99234a3e7c02152139fd21a3c43c85e12426498288ec87d10f6202c34a87e51cb20a8454d8009207e00348fd91872202005278fc2b91e9e0e540af8e9f1b3217dc41d80b90d2a21dc20a82b11e3e16642cd847926f13c7e91d86410c2e29cc2c68787104624842718055052235126ccc15f1d3e0ae47a784af0dc2298c71e8d619282447226cca5f11ba01e21cac2b91cfe0ae46b3867f0d2a497478f42b985721a4c43e88790ab20e5426c44ff86de540226cc2b90d26)) (q (ReplayFast.packedGroup 6 0x1e1c140881a816f057c347867f26a6021434984af0cb602ac37b8b551cea2dfc5c48b65172e45dc3f2848d0e7215cc81c84bb08de297c05b88df173a3a04a1194cd2476185c5398f9103d61bbc02a8e0513a502de32191612856297c9fb860509fa02dc060807917ae502a37bc15f0d1e19fc9a9865b010a1bdc41c8627104e0cba41cc08502be1a3c33f93530dee3fe441c873d0cb65334237882727e241dc5f249b3a2ee4c4a4d4cd7f1cca533241cc82716ad1bde76e86430cfe057c34780ab07221bdca66472386ae0cd237bd4fb10dd0e4643888750c861a548bb938d20c226a41c68825262e3a6c3d187870c460e4442f41558e6e1cf45a940ab82be2e44055815511624e3a0aac15f02aa2e4225ccb192aa6376ca8b8b00888f120c25c8f7882ab0554321938e876b0b540f5825085733814a69425987f622f443e41558156021430e861f0ffe09640aa95390b8a178c05381891d6a2a9c9098bd282ab02140af8155004a02ac30f861d076a111c45e8d93261e0ae44f38e53284236542cd843905b210fc3028047022d0ed6042815f02aa0094055861f026e0ae49ce947d1a4a079e37281e70e0d055612c8085015618743ff861f02aa54e42e285e3014e062475a8aa717a653249a88bfe82ab0964055861f0c3a057c2238723076a1bdc4f393ff0a46557c2cd930f0c0a49a49e2914b06d2011c0aa81168def0214055861d0c3e096422383b50c375514abc8e42876b0fec5f88137027a53244d982f1001613d41da4447a71e057c12c80ab0c3a111ca6693ff1ca6118c291807f110210549a888250dee4d7a223c0ab02be096430f861d17e204dc09e94c928c2111c30d838b104a217c37b94cc8eeb2fd4284461ba9920e6492184f52799111e1c88c0b10bd096604280ab0c3a1ffc30f808100fa394c12c84030c3654e42e285e31df621f45538e4105665514175844715751c8e4598cea84b30214055861d0ffe187c12c87db0c3654e42e285e31df610445534259810202ac042815f04b2237cac788788c37057c055861d0102394ca664259810202ac30e8e5300fa55142068258815702ac042815f004a19fc349861b0c82162491d864527ae1f6c1668d2510351c7606183108c3702ac6f5867f0d2a1a4c0af87230e3a02ac6f5867f02be1c8c9d588830c361a4c3ed869f05a2100c8ac94fb1a4a446c2cf472382be2e44055808502be009430d8deb0d1e19fc9a986950d26196ca6689e7260a11e42408589104e4fc45c58b571cb2243c39e872313e63494381883102b25152391c7db10360b3403381352ca2567c03c471d9cea509487b461b82be186c5c8469f8fb622f416895bc8c3702ac0af8deb0cfe1a54349868f104e0b94a668e59104a3fec06c96508a132e145b08b512c022bf2131c2f10016098c9b283988157057c347867f26a6021432d80ab0c4e190c5c89323065f2e2c5b38b57091a20e20eec36d245502ae19781dd13ce4c14240847929f6142434f80ab104a1bec9b880850d1e19fc197850902be52140ee94fb08f24c1434f89e70b36181434a869311be186a34fcf5d1366581c372959e8c3702ac0538009104a1bec34f84110c351a7e918861b942e55f4693450982be1a3c33f94cd260a120423c958926be26cc09a8ca0865f1a4c19781dd29f63fec23c8481260a036409b80671366079c9b286e529e61c1a265c00b28050cbe33f8f650d1e057c76e887526860cbc7fd847926c50cbe2cf85990c0a030405b8ca126e65854a3080790c3657d215cc15f299907760af867f0d1e5332047d3eb27790216042868f011e4bf40ee84cb065e0ae43a595610b2252ca197c085011e077434782b90c72024215cd2fd0dce2f5430f955d031653ecb3241dd8fba1b9c347967b2a622fcc94c408f810a1a3c36f808f0fa61d2c77d8d7d25ce5992047c6df010a1a3c04793d5057248ec32181dd27c25904907832d8b2216fa0eec085011e4f5434782b90c86057c0ee931924761edc36f873529f61c8c2de85c70b2607c490d870b067a1e34a0e945085731b7c412861d0c3e4ffc19780ab2a8a4b04a25408f8dbe209404281dd0d1e057c77d953d011e0ae432286410c86276c89e88df0ea24b941048405253e1caa15ccefb0dbe2094347861d0c3e47ecaae818b01564a64a7d8f74811f0774347815f05722714321808e85731a3cb3d815f17e62714710864321d907763478ce718ee499c0538189094e12940ee80390a124d9477d408f8d1e187c30e815f2cf62fc409e94c92c6e1c7400587e71389021604282b90c7219fc63b8bd51bc24bf40c584a9011e412a15cc0850fba1b9c15c869f0c8a550c048955926ea0cb234fc08527aa0ae497e84cb0fba1b9c5ea955d09520cb6a7d872a857302145f587dd0dce4f54349869514e6304c5d184a9283e53ec052859e81231f7443c92fd0dce057c91d86432ad244f446f8405012102169ea82b90d3e1b7c412832d010a18e445893e10c390cb63e9887911024b9c39688bd065a4c72042d3d30dbe209434f82b927aa057c89e93e10c3a1894322923b01563a4cb20807f08f24dd49698775010a1cba9f0c6df2cb6394c38296072c894f4e36f869f0572057c321861d299a596c729531d910250ec98e86e92cc94c76440841528760ad42548730a5cf01fca1e4775a2ce1dd403b51678dd2) (ReplayFast.packedGroup 6 0x57c0428037004a34941314141810a11fc04281410c3e18740af8037004a2374a7184cb0fb61f6430d96450dca1b8c33f94fe8c3700dc6f5815f027a4e4a265c1411c86021484794e311ba050430f861d02be00dc01282e5027a5914b26846d0dca1b8cb2889211ac257fca7f449580823e821c8c8b10c490ae61368aba8283021423f8140804b1d540124141828200dc042876105d2237405e923b0dee098a0a0c08508fe1a5434981410995098e0f8870c8283538c01b80852ca23494714409188220844176833a806f0ae4042847f006e0e440a0923b0122098c05e861b09291bde02a92328c3745dc4d4909084c700dc1c88141012248ec13184958172276a0a0c391006e2f546f0861d0c3e13f4a7188dd00ce050424a95832a89125601b815f027a1bdc9c9414180fa45dc0a04391806e0e4424a8617247619143709543201a40143f295a6892b0e4401b94e30b3e4fdc27e94d500cd107e20892cc87230e4434a8693006e057c8bb938a872300dc321916107224fdc27e94e317ae4d7a1c8c39129d100de042815f006e220c76e9485263218e42f8861d0da615f4729913a806f00dc15cd0ab010900de042847f092a00dc4d28085083e02e4a7195890c3648ec32081f12c821c3437180550571107e20f874f0dbe562405b89d39c7a598a4d2c495006e190c30f95910316190c46e959122ce26924abc74f0dbe5902458c55508ce3eda0c5d5790316220233fc06309f201dc0a04495806e530c4588263810a11fc172923b0c8207c41dd867f0f4a12540ba8263001a164c98a48b1806e021423f94c305ca187430f859f027a22c403283bb0f4a1254aaa48b19bf2149c561880b83d2468a3d2c40d2a3d1256042847f2c9a316424a467f881e04f4881403782be2e44042847f0d2a1a4c347865b02be00dc91d86430c325434a8981f10cfe208ca6380bd001238140568055018e3d9c3868411251e1cd4a6789e91aae209c2d68b668cff321cb2087350ed2533c4f48d570d3d15c62688ab6806f021423f86950d261a3c666859f175217e405794e311ba3d2401b867f27ee3ac420f81310ae234443d284e52c8a1b94b288d608f4b1cd43b494cf1f0627a45ed8b61170a2b8c58a8dc515f91a7e4138b6715d23ce458d4571a98e107c23f9645190e1da498894e50ae119fe34a808508fe237434982e50cfe0ecc13194032ca2209233fc2e508da1a3c5d48037010a33342fc847f11ba3d242cf80af0d2a1a4c0af88df26260b942069231104e15c692f8b6717162ba45a2954b1d96337491a446d8dbe209201bc68f010a33342fc847f11ba3d24a71859f015e1a5434993bf1dba2694650887510461b94371965112d600dc19d8ea6883f1d3c9f0425985ca255a098c4671ec102de24c846c81572c4456994d91611021604280ab02621f3405b88bb10f1021605581310f9a021405b825901721b843ca91251fb61e14192c70710360a9c555415588061f9443f4131864a18e404280b704b202e40aa80ab02be04c420f832582be055412c8085016e02e405583250dc204c4322923b201a04ee0f887068263378430e861f09fa04c409d8067201a079c4e9432581561b841928bd50fc655a491d432581561b840af8155010a40f434f84af14c60c94322923b201a5042192c085016e096405c80ab02be055481e87e51c1e187c2b8954484b30554055815f22ee26a4a5c903c82ab02dc05581551106550405b8155110633ac055815f263218e45ea94e72281055605580b702aa18e46f08c77010a0c9405c8259083f18e419280ab016e187427e8de117aa31dcaa2841f0fca15c220fc0ab0c722f5405b8de11162057c20f45718dc24fe48068703026a4e8c9a24325815602dc30e84fd296a4aa43d08f3684b30c9409d87a103ce01da0aac0b7015602140af81550f9a009412c85710dc21e5489290692c0a383c3838785296e53bc9fc8aaa8ae301fc18a8645247619046de90110b12206c140828b05122f847028076862b378430e861f09fa04c46de93f484b302140af8025015602dc3e694b5135249dc032879b2cd609642c4881b10460a2c14482d51221055605b80ab010a209c405815524c21a7c33f807f0f4a48ec2c894d482ab021405b8827101602e4055815f26a621bc3708c871636275c5ab8b99170215cc5c58b67091a05545f28571130a35fc61089f10e2e0c54418480b816e02aca5a917713521bdcaef467f815602dc04280b91e9e19fc930815f148e39ec5ea8ca91016237c32285931d2610dc21e830a8cff190c9e5867e93af11bc4eb49db8dc259024d4c7e30a06305488247a59bc2187c255818918ad1bde32187a528f51a7e04280b7015645dc05c87e500fa057ca9e8efb0806237c33fc6432b221204ac295c8816f02dc33f8693010a057c37b8e7513522e5c012869e9353057c37b8b55010a2e243478b65091a02ac73a87e50cfe2dfc9a9865b0e7215cc68386e1134629cc4d446f7815602dc4d9815f0cfe021434a86930dee009434f9312936722cc7d140b78cfe02ac0af80b711064eac32186a5011d02de0af868f0cfe4d4c32d80ab010a02dc01289b316aa4b0c5c48b6516862cbc68386e10f2a38944d38c8716022594aa949b3815602dc042815f004a37ac34789b3104e1b843ca8e2517162d9c643921093671a5434989b29073)))) (q (q (q (ReplayFast.packedGroup 6 0x20242e385e1106e17ec2cf8f931932189c02a84831ac20c2c1718ee1141228346ad8c310b5238de56d8b5d1c6e2cda879c6df13a61d4c6fb8a5321e620f42308d9f05ee20926d4d6731b5143ce36f90f314c5274e36f875313a545fe53187d5059945de1d4884ea2d31a1c2f385bea2cf1db463451598d0a1b4a8a9d09b1a5e01fc90351519742397c433514192fa25fc48380530a93152413c513d8f6e220289dc20b239544965888661161d446e0c885bca20b25bc62e89731c5e3b847f5944ca12342449034ee39dc64ff443450ff85e25592876d40700cd426e2f0909aa1b30dbc41f509ba1b2306a848c07f032234bc931507781a2173451350598bf645a2822cd5b22a540e64c28d57238d40462f9968c9ff307c40334fb7abae2c727c8c7a71c513de62418c989eeb121c2458bc69ebb14ac8354cd9919e336279bc62d2bc9135626a80469df71d6c41e4eeb88f61682773c6e70eb63b9a765c42b085a0af4a814eb183221a72754c6df1a0a2ef41ff8c109d4f019c6508eea9ceb17e473a837300821a8e061811c8d3b1a7401286a29ceb4c0473a82e30bf2030c2ce93af0a5e549273ac5f91e56030c0d5859d2a4a03dc2978e7481070094041420d841a0b3c1274c7f917a31fa110c2b7044139d617493ae9aab004407b49c18dbe1d3c38249958aa6157c36d40e9818a426c062806116b238845758d55168e39d44ca8df9163a0d04753830f267207a4582803d0b36189c76792012476056c5c18eb10bae068c6c484790df61c0438189c1107602b446d80c70216249449489bb0d5e1ad432d8f930ac616f40748483244e2e34955929f2ce6206a753c995018a390e0308caa9bf303141ac8d2b27060c2c38081670b41265673a8d55168e38845758b59018a018c2e385f30bc22e0c0d18eb11c862c741708359160a0c2c6fc834b007a000c8d78b771f262e84599862b0d5e26ec4e1892911ea042c75489949c8735542f98eb11c863a9a758c06100c6220ca4e80031d273b3c42e4e439c422bac6cb80d11aaa2d1c1a085f31706068c2e38e7516b201840318df906de2c1401e810b124a2f6c6ed8b331a964d0cb014df99cea3a4ca7194fb0be62e0c6cb8d55168e388457580c5061a20f438188db1c8637e2749c0c500c63b740018e929d4f17cc5c18d970bc2171c73a8d55168e388457580c500c63e4c6758e731742189c001885d1d2720dc1854e759aaa2d1c7108aeb018a01841719275163a11e4a71859f1b123b3c90085c71b2e2e84a4e8ceb170535567108aeb16b20314030836b1b863e1c5cd82e324ea2c7423c94e30b3e36243138ecf2402171c2f08d9726562e0c7c98d549ca70dac7c34df99cea2e340308df91d2638841ac8e5315d53a4e41180c525f20c2c37d927c9ceb17dc732c47f1b11394e58e80f9171a2d64022962b22ba2c12721cb590bae1d7c36f8e430e0a1c1c23c81e91c7a2702721cdc3168e068c2d186a70ebe03143c687a717425274721870329c62ddc7c9862b19d61abc58e89b906b20b8c4fd830b0746213a721c0c500c6367c0ba8479166649d48d58359259e2c72710d11d008e37aa6fccb59091a17243828e250e0e11bc2408479160a011c0f4806724ea27043a080c51bd62bac0d1834b007a13044c2898f1aae244c8e3810b16ee031cad24deb818a0dc42fd92370241302619f81ff181238d26e2c3c9118a216a4d2c8c310b62164328800281c716fc07189a49b4f1b845ca4d9596d2365c8d094fb10813586172830b23620314148806699d71a9c2d18b771f2618ac7394ce7804a2c9266ec87110e60652654c5bd0b821a5c34c80a9006a3ad43f28da698ef1f8c3ee84aa98b31b84806870b03e207a48fe852500cd315e4718ebb02c6328260ad5732545304e012808329f646820b7c17102de0c72605c02517292ffe1a08ae695271e6c549881897e71f94ac5416d8ea238920a5c16d029641625f2c40b10f92f8616481fb20b210c25eac7e910f12f4e36f92fa975b06acaa44ba98fb65542002c005109d2e8e3ad8df69587119c2544a73827a3eda531c6df0e961caa52fc1f322f5291e0d182bb0861275eb188b7893530db412449a580125972491c88122fe21f2458c8bd285d20e60e88218902307241104755a02a4112391c1ef06da0c22101c2030e291a4e17186928d2b083c972469381c21c8a347c1a315b119fe36f90fe8ccf2c9c58883d71675186e33391508aff0d0c5d644d9874a239a265d04b16f50c562548732859b1d3436f965682bf0024005968282830e8c9714131805a248a042c6e70eb61f8201bd269089d009618a923b006e05043e686451b7a4044a6f8131010a526c012807727ea0ba405e80ad031e2202012c085006e05043e6815f004a0c5491d86451b7a132c1668deb2725132e2bf850310710c56166813102be00dc0a087cd1bd62f5418a9392859b021401b814129360b3432286e109950b36098803702821f348bb807d010a526c6f0861f26aa55142cd82cd026a3d3c03c44d780fa020497e86e72cc904c634a869302be00dc6f5938b028200dc30d808502be050401b802508fe04c2166cdbd00ce0b3426b41319e9e45dc34780850b3e237426c93f72cfe04c230dd23b0c2e5472265cdbd286512e640882a70f090506042847f0281098e59784b9168505060a0923b0c8a) (ReplayFast.packedGroup 6 0x40f42499312802b0034005800912da00540af8415150e4aca20ac025059a057c441800b001200344b680151d6a588c55982a11156228487b89f7134a1e7478b87eb10f6105473782e5215e2172559c15f00160024006896d002a124c72c889f24b243da543c893112a221c9ce49c78f3a26920afc15f25662acc1508eb52c46461c1f1800b001200344b680150072315c81f833f138e474454349c79d6a588c8c38ab30542315c81f815f25660f8c744929d00160024006896d002a1cd43a687651536271c4d54c57956625b4006800b001200cc1b787672c412a1eb258a9a92f707fc812415f950e43dc2f98a8721ee22dc006800b0012057c86c897a82bf002c004800d1d6a01d40af8c569a37346c708415f9d124a7454390f7116e057c0688d5921f126fe4df871882bf057c54d81ff15660a8419f800b001200344b680150e763a2494e82c9150e43dc45b86bb239e243c2d6865b063e25847178e0312e621f443c83d50f6e10c440281972175473e0ff833f239d2ace5598a87224643da768ca2f0cde3f22559ca870be643da543ca8713561a9c4b6800b001a002401c8033156655fc54385f713552ace543876513552a1e744929d00160024006896d002a0b3454d8739150e4acc3dc948c950f002c004800d12da00541668a9b0e7215cc74486a70d3a4a7435d8025156619748e389a31ab6380c4dd86ad0c4e2a1c4fb88ad084a21643db95ac859b002c006800900720b320afc00d02bd3a260058009001a3d32711c8f11b8125b6006800b001225b44d5876b006600e42fb8e8892db003400580091c4643e44b6911d12f525b671190f90bf60024005800d1e9a4a7401c917f15361234aea91871b860a849e4896d176a1204afe4e2380160034004803922fe2a6c7a6929d2baa461c95a876d1c464acc6e182a12baa461c65f90f71d4f23342f9836f1085388e006800b001222d4711924f13ed388e0128ab30012002c0068f4d253a370c15095d5230e1aec3af89c90be617ec87b8a8721f2228c32e8e7298cb17dc66c46bb8012002c00685c71da24a7463289ab0d76174487c85c7001a002c00480331d6a1a8a35dcc651356171c006800b00123b4494e85d121f20dc435d4c658d76171c005800d001200e40198c651c4620d4744c47f09cd388e7bf86ba98cb343435d4c57985227e2545ce2f12e610c235dc00b001200342e38ed1207a002c004800d253a535c54585d321f2549432693128cab1aec744432988fe00e403b807b00f200cc32a90ab0be219346328ab309ce138c2d0929d0e6a1d3c3b087690eca158c62b8a191536005481f903d25660a8419482c90cde1ee471191bc8cab11fc01c807700f601e401990f70caa1d847c887a709ce139438686df0bee177c2fc858319362a6c81e929d21f20a849af86270c863b3c55981ed0cba40fc39f8d8e8cab01ec03c80770caa1b849d0465580f601dc03c847f0caa005487b838d006a4e8c98a806300ca1ec475384f10e161cd43b48765153640fc81e849312d6229454582a112da0d3441889e917b63b0c42f89f9060246e298ad3a300f601dc03c847f007200cc2c6931509ca17dc3a780830a0e4e843ce870b2c2a56a29d1c47f1d9e1ecc1374655a11e177c32a9314a73b0a8487b89f707964e829c9d63725394e3e3af95ed19a6426a9b9cb8126e6453e2f08b930dc2352c8a792c308f236229c6c59d0a5e3ada9c5c2f9104920464088250a6e71a9c8d1cb67293a468a9b2c87910f61a249ed53638cb61a149f8523785c648aa762d5bd246e4a9a3ebcda92ce61f5c762535187aa573a88dc2e305ce36ec960911a9d8f17841b88deb018649d408e8121118a3b1a725c37105c6392c7eb81852cf9480e3708b6ea3a31b7c64c872fa4061cba7b5cbbd094a083c3a886df2cb21a547b5966305da32e48e8961aa68b225c591831b1c5e282468046db8da61b6c991c161036d4c7602a81670dda14bc23194ad00cd4c5e23c859f00aa1c2a987cab1004a2b32973c6650cba2c740128b0ea59b3adc933859ca58738f4ac484b71da211e462c8c66a55717544185039a0723d5a951c2c90e7215cc01e81a30d6a26ec4de894b1d56380c70884c30e22460a94cc7b90e7207d2942c66f1b4949f6a7d958683eb07d46a652758bf637ac7cf92eb239a499e2978658a4c317cc86252378b12019416d523380c2196253dc86b10ce3b84a3683d50f6e0b94373856b1e9638f453d44d9874e1362913cba10cc22dd2324c649167d468e8d18ae8a4232cec5888adf1bb62c9a8d1cb4523462c6a8fdcf7d1741472e5ae8b670c562d6a8d1cba1266e468a8e0cb23197f32fc6b251a3997e358a864cae916062e045a28b1b16ea2d5c5b381a320ee00f406890c8a1e751746f4410189060402811cb0923822c6a7afc75313a723342f9883a9013408c7af93fc8fab3b7c5ad44db961e0f8c59c42cb8ea6274c0f490010596298c404883b0be60b2c53187d30ea6274c8d683590dbe07a4800880910761e9c3ca87b70f5230041b882e70e1257ec61b949d0b2a03a40ba945d1dc50b2e26d86df0ea6274c0f4870905ce57ec1658013186e20ec2648fe9250a12a43ea92a689b7274c0f48753235a1b7c60082e7106e059426d49d3a1e6233445a888313a61b7c3a99605186e060423c80670e0a362406294e301d2)) (q (ReplayFast.packedGroup 6 0xa346d1543b9a962e4a6d1c1ef1b451aee35d85bca86712945e9542f894a4bea9e5c747279550965938b1f15aa2bbc5908f4125455086a3a8b2aa83f224c5bd468f8d1e2cd2a0ed5a92cb641b28afc6df03de05b4650885322bd39ce4558e72a823064c34e4021891a0082a05c8951785500e0688f4720ed4ffe7179552a7fb0b6c40d4ebb85ce0ba403b4e958c4e184a471c8e3079e0f446508e951d7535166a2885ea7f31fe451447b38f6604ea345c6890d1546163a39184a7eb0dc43008c8ea7d722b443e887b2af24f862af869ca7b71d7c52953d7902a068c30486b2a7a70bdc6a553cd85ca0ba48fe846300ed3f1637087951f8913763b395db1e761c2426e804485bb114422b82ab05b94f2e8c293bf9cc62f0a7a2cf4510291a2e3458008a77b2aac3c34e2d9a9a38b41c742f385e601da375c0130dd63ee29d7c6fb0b3d4e8e2fb8cd2a743210441f876b11b533ae45185cd19d51f46085810d0132006a3e7c7cf0fa20022935c2e5073d2fde5fb8e348a4f1e143c585270a0d45e643c887b1d7a064c0044edf8b5216bc32e8ede860746bc181859b0a5e16727bec40722f1390e0608e428d4717ec1b886a29b2b189c6ca8f7c80e30b243a3850b0f1a01c27e5cfcb238d2f3e5e7926a9de73bcc022539d8f720e3a9c9c40f081a002240ac8ab10294c8e5c18b47086a2e6c40ac57307190ede1db88c510291e062f992590b36319c05dc0bb00ed0e467cf83bb05ca2a9c4128625073e1e041c84bf19bc22fc403b5151a2a22e2a98ac2e306b246e403e818f0436393a050d1ad05c64e0c98691b90142506ca5f931388f21c22986c6df1b3e1c1c29891aa9fef17847fb52d9aa5206e27fbd2d917063fdc3a68b790e8e38ac9868e3516214c361119306a5b31d34111915b25b22c44983c2e306b21bc441252d9844638bc18989d7256b39fc5bd52b384d2548a0afc4050806057a874c8bb21d14a7623984e09eef1bac1098f770e594a369838b6515ce17445aa51cfa39e2b9c2e392d916aa43b486b5259a4024a328e7c5c725b243b498351bf8b361bdc91751a98e0e1c140f891898902019a88dc0c50c9e166a876c6df08da38f487650d98ea24362876d11b21d9461e5758add1da22b6a897c6e70fba077482547738dce149c8f58772a2430fe41cc50f987f2002287bc3c7017e4302876c2e72582170286ec6e700125a2489050d98dbe48aa03dc07b217614c47004079918a313a03bc07700f142ee1b38f8724d243b203dc75105d20b9c411966308f2380203cc07b00f20022782cb9f15ce2dcc58c8b2f16ca19bc7828f588ee71dcc39548118eda17ec8df80451022093a857c6e721b940fe5948b3d1626376c570503d917e463a80fc28105b93fee17293f69f870d5c7eb4023a2b231e4342864f01da008a7c5c5f119993dee0f99024821f177445d8c790d0a1b5c0c1810e9ed722ec342887e9e53317c4c946d3a6461b4a78bc7a71a9d3ad60e482189d3b031c63c4e89818635762fa90b0987328a4517cc39145d30463378d5d14512ef63d38e9c86c32d1c0128b3883bb2abc3c541bd86da01043b481ef03ba46b4aed8d9f05d211d4b31418780823f840728361030e06f234ac6951ed6083c5de8c11031e0cdc25292d29cf3009473c87850f0647dc03291ea9cf300943cf87a123d647dc3c54e6f8d321a5c0044e59a47654ea725c02d005e0c7c5304cbb90ce0a94435437386e632ea49ec5cb0d5d23963b395ae853f24f44728129053d38fe3b48d149c0b479c45b8e6d1ac300243448e7898af1d1c4788d7f1c223ca42604a7b8cde29ea559c7651a1a11fc7bf91a509d61b2c8354a9b916e20ea3facafd06c62c523cbc7f50fee10ca329c4130011194642e86531e3918f63528e950f2e216c142863d0f9a44bc75d87850f0e19443768506950f3a7c43d855f10f923761b58c6e883b0d6418542838506170c17283bf017a381418581f1106e3b3c2cd40d98506004400785c3115a23143218bf101b2237420e8ffa948f2b8c58a89f98b9a39ca141c28312d6170c1df8ca10f6203146b09189106e1c0c2d049f78a6216624d5c0c517ad0a0e2e182e5077e214432190af1d9e0a0c1848d45106a1c324b6c5e1093e1d645e586bb9f1655fa2e1c2e5077e216c42e8c3f19421ecc0ad816503d24c3226ac8ad06d637141e48d230b86286426a45c3879237141b58ca10dfe457a26ac4d508a221f40b08f7a89ab101420190b308ae0a3416e407180e2407c801438d8346175c35a4329ab8a17bc7258ddf01ca08fc26a85c285bf00f428a400d868e3f0a004c015207a0024989400b83fe27c45fa873f0e290026006800900160e346a593a085431cf471f899c80eb0a3416f40398f465602019c015207a057c15088910d76002c0068009007201d401987b712da209c4fb8ab3068620c439a873106522a6c39e89aa92db27a462e8015207a218c0af82a1112225b4a21800d0016002475a80751ac621ac4fc91a907aa0cea019c015207a4c4c0af896d002a40f415088910d7600340058009006601d45438a09141e334447a8ab306860f8c4188735071a07bc5d5824b148e43e2559c15f10c60034005800913f20d54a2c83bf2b612a1e00a903d05422244433496d801a002c004865b0cca4e4a249cbd710bd10564528d3682bf002c004800d002a) (ReplayFast.packedGroup 6 0x592c5b654f3871e12344af54edacee2e82a74cb5f0e762bd200ace6f2bce005234cc8b91cda538c73d86990029538e45c8e6d10f221f43f18405002953665c08b4503462ba2a6bc8b9188d03ce6f18dff1669035606a80f2a9a72be48ae8ade884f109c5a254d1969a2d2c56c8b0b166a18aca56c5cd28a950de58d8b03284f2d9c574915d16ad4deea1b94270b5a341c0688ad89ac33a042098d6083631e848068d4b05ce06c4450c64f0f0113765b188a122010ba67a08e2f1ab650a4683903e8363352c17186e103620dbc0f7911d09b906c66a582e705d201dc17282e303624b543d0900d0f3a1e543c680c508f216742cf85c70bf617dc2f0862700aa0584a56936d26223d04864937b13fe44ac8bb9425165152b61b588b905b93d067a08ad715e20d145845101a2022c32a3ecb2716222cec56f95d716b944065b38b5f16462bd48808b369ce72d4c5a68b4915b22cd47398b0aa8c322dc7e3840f081a35829bdce2f1ab6275ca549429207e17242468ede83b307a40ec4fc7916e21f443d87e50d153c0674f92909c7b38f47a580769bf319bc58683e3166d37be36a88370db127f639d850a836339fc0d846fd9ab63b7a0d8d2d5201a1e7c3ca80c501d206c4729836b24d24f141718d0d06223884add87030dfe167c6c48c4f0c9e171c2f088831f26505c5048d5b1c5650dc78094ad03fe38d438b87b913f906c696a900d0f3a1e5437081b105c60d646fc95090be6236c41e41b1a64e03a43c688090362236c1ca8f7f1c4256ec7e386fd25e24c445048a0b0f7238bc7018def29511bf62f08fe90dfa36227e3cb8716522db457d8ae1167a2de41648fc683634c9c07480c50c9e17cc55994d10362168488b86fd10820cf4895937b165251f45898b5f15c22d3c2e895d6a6f720249bd8a0910d21ee4a30537bab7638bc715937b2852343ca5454d186de07bc26e86011e75532e57c866115ed4a1e22b928708a14b563d08e7f25a9529ea539686a0cf419c83180768fc31f8407f54b3a9662c82630cc6123aa01da8f7c7b917022d9c5ab91ef2b9953265998b21164e4a6459152d5a5aa1b84a63ce3d2b1201da09ac13500ed530e8d680bb06154b5628292d4a97f40340629260a6670bc46a542f38b2e58fc91d42f185e20bca07fc0090fbe03fa154c3330552364a5dbc5a30d4e19745db9332a25f1b9c52d912ea97b208c19b81d523714c7623a8076a50f0aac943505980f605b25dbc02516e1285e2fd80c30b3a568ca5c86a3142e030c1b885fb176e0b9c8e68c6900ee14bc82c8311263a2e3a82cc1eb048637ac0334bb781860dc42fd8bab22222edc0f5807708ee390c0334a1785d207bc50b46a381860dc42fd80471bd6395c351818320b217bc07b82e909024444ab3830c8bdf17bc72350598d460dc42fd8e570306416497580f6a97317ec5da85fb06ca2104380948181864edaa15c025116e2dc43158b7c97cf30fc1e08be71d9e21622f7c3710bde473476386cd1cad4c961e3844ca5cf064cb324d3f9a1a2104a7d859924760364012883f24fa1d7c46d88830e6a302c1e281f1273652046f28d3f0e1602e43c6865b264a4f8a752c0c300bd3a162fb93a090231db41ba8e85119e0b642fb8811010256f254fc8231d4a2a7a220cdb908824a82960cb1125ce2c328b7c5fb06f245ba918cd0116c11fb63968239103d12a625487eca2c3208c859c2e725813c2e22b844f030a42ca5eac36322dd2ede1b78bb68fd712947a140d98c8603648b087eb10be214e0628ca08fd70364a1591611dba20cc42983070e19036606c8edd13ce422441b84810006190c4f3885f0e060c421e1c3791df50ede43e8cfd17aa103c00442b38d6639a47044059915a016478583fb0a660eda053c2eb08162f9443d855f2af21fac91882b315760e841e180a70285522615a821ea72b1d7c4e4521f8f72587a369d3951715154e0db89950aa61b4a82bc1b7030a487a0dbd21f20ae06da854c69721514f4e5cc8b4515d22e0440a8b56a2ab1f8c3f280088dbb1b7436b4f4d85d2455262cd3d30f3a23042f08cad1a9622b47a691a11b120a0c62c4f4d8e9a1b8423c909b01523d3417681d701de1e243c2807d29114f4eae485e127a62102779c7672b8258ac1b78ef2a5830b8c17492c10e5d119e254846700263db47a554b78dce35443ee8e9103261a745438acf0ab637d2222c8c10be6111441f541f886a3e8ca0f8b8ea9672b542eb8b26a49f12348868d06918323049274f49866a0ccc7a4800f04353e6600480e107fe3e62a56caf315ea341c57d4fb796662bac7db8b46a93f0fac5f7549b96720f7459240ad815a01daa46c87b032621e2073c0090d3a1f6c607403581ce00d2a42cb15167e2dec5518b6ea8fb2d7c3378b6ca8f70adc1548818a3a722e48e95057a43e018c0b09056a8eb21f42028008a4e701f493954438ec2582265ec2e3066a32f40c192d8902f2ea46c944499036112440b4d939b26479ca21546197362cb45b88b630cde41d294bc3d907b60e9494b54598f3a351402d472f8e5e1caa7e3c3dd1bda3f1c8504f4583460d047a24a17816a285a9e6c2e72799515632e8e72a8a31b845c8544b8792232c43054438d12002274cce7b1d023a640044c8b8eca322a70fc0d1068a382470f8fbca87b58ac5814da38dbe0dbc0f7816d04a2))) (q (q (ReplayFast.packedGroup 6 0x3f3c5bc4ceb9aa6205457c4be1867e2f82654c34b1d9531de45595f2986b52cca124c2b862644123aac8ab0ea92fee7a090c889bb108426e49c5a3de2e82053c025014d26760128ca8865f2e9c19748d791565892436c86310d9225e2d1937a8567173415947bb912a487a36ec01321b91b664558f448daf23049f540959156025235fd3bb2845169e65f8cea89ab230426a42a18b9e0a820c5c18d0315145ea8b931889c31f7489744b9912e37b220ac5d508290ab615684b885db0bb46c04495827259e2247c8ab2309076617381d8872f0e5c178435d85d63df2177c2e31f8508fe3ee8e26846f4b2405e4147a3e6036205ec2ed028d01de05e8076826704cc03b4139827201da075c0eb00ed02ce0598076816b02d403b413f827e01da052c0a500ed02a605480768147028c03b414785de01da04bc09700ed00460088146828700440a1400f801e050a077c00f01dd03c600780f081ef003c07b41cb960634845ab409586964a8a01dcae916064a245ab400b8f3a00ec5a2879503622e74905800b17322e2c39b92d50f1a02542e385e30bba177c57494d91702237c5ab834f0ae620c44f889e913e6380c62e8c311bc6454435987b722e10256005803b03624b54806879f0f3a1e543c686e11b1211fc23c8095104a32a499984ab18ee0d7204acb57173a482c5cc8b8b0e6e397c46b8095170245440a0ce631bc50256327911702ba1b7201dc00b201a00ec2ee911a8077002c3ca879d03622e7404a8b9917161cdc96a8b7515922a34524900d02921e7c3c686e1170200ec3db8e5f0f7a1eec11b88250c4e18a424785c70bc6177c57481cb16ae27c44f985731c0630c440382bb047e196c34b86b302be065c0cc8bc511ce0b140a08b02847f1e543ce8e5f0f6e44f493d89c5080a08fca1a448f8dc2209496a879f199a319c654933309560d7611f8697252100ee5c08b9d0e6e0d746c4846f08fe2d5c2b98de30baa27747558cd1098a20c40e5803b067a107e0d78e5686bb2e045ce87370b8e178c2ef81cb16ae42e44f842378f2a1e745ce8095173240343cf86e10f6e397c41282370cb644f493d89c5080a08fc2de85c50bc636ea11fd2d50f3e1b848f58e7903ae1e2a11bc2371b1211e49b442378b8e2e045ce85e30bbe072c5ab89f31862374a0a0c367264902564419391263239eca7390f080171e743ca81b1173a2e2c5b3800b15d208dc0a0920b2722547c58d87950f3a482c441900d0f3e0254736868a812b193c90581b311061b5c36c85f10ac62d5c6f980951605050611b879d16ce06c45ce800b15d2174c3ca8b99171640343cf835d13d2355c0a08b1b06920344150823e82831e745c581b1173a2d9c80682370282267411fcb570c9e3e2a0a0c79d16ce002c0d88b9d25aa2e2c3cf900d0f2a2e641ae89f511ea27a462e823f07aa48f42008b4505c61e743ca8b99201a1b840628e3d05c207a45818141061d0d765b38b9d15d2174c39b9235299e02545a2423f818e1e745b381b1173a002c574879517322e2c39b823f246a32045a2423f8f3a2d9c0058ae9019e031c0d88b9d0ba64b545ba8b8b186a08dc353879517321cdc5648a8d0f1a27ac4f889e9126a380c5fa8c5d273a2e841ae88011006107c6a687130b4e08fa20fc29705821a2cabb8b44847f23b44cd823e86bb2e2c61a86a715922a343db87bd227a4d94476865b0d164d8c45f86bf0d86266c68385a901222d14241823f13fa2c0c3b4841f09c20bbc98e423f8aea143c28b8610846f1e745b381b1173a002c57485d325aa2dd43ca8b9917161cdc5648a8d149240340a4878d26322e04a8e823711be2d14a6c834f246a363c4f889e913ea18a47018c5d1aae23d48a88c35144e033c84a8c2b100508de3ce92d52a3a2e043ca81b126322d9c5ce800b15d2174c5ba8b99171640343cf81cb13d231746ab9151144e3ce40638d111635072e5ce8737299e025606293c480171e743ca8b9903622e745c5873725aa2dd4806952326322e04a8e934d012a072c0d7800b10620d1c87b400b96ce2e2c5648a4913d2355c5278c35144e4fc424780c717f627cc61889f111e21cdc06085f908fe12547d0811b0b422c0c01d833d0c4e002c11887fb0d59072e04a879d03622e74a91934d25aa54743ca931917322e2c39b900d168a0d0c41889e91aae4fc42fc8e64812b1e7458d952303621e543ce823711be1e3480692d526322e045ce934d047e43d437080c1012a1edc43d840b08261a742ab8acf0f16072c9db409597322e745c5873705c22d14581936f069a025211fcb99173a2e2c39b8e5f22a2282c70180c105c24dba11bc79d03622e74a91934d0f2a4c645b392d516ea2e2c5cc900d035e0d7406082371742397c76891ef018e17e408d4237818206bc200952f046e4a4400480e1182e0654969815b177d08dea9786e1046e156c2ab8ab7276508de1ae869d1d623e649628c17022e08dc11f931325a554be040807d0d3a2fcaa91c7a1288a4032a8fc88327223a046c950f7a1ee2c0a6bbc0c10c9e35daa8ecb75170219745b35151a44e4542a8bc8831e4e4db2a89cba123de2e2aa86c65d26f6356c4dd950b29a22d5aa85c65d0ae64514359862b29b1541e5b88b7716da2d2c94c8b5aa8ab2c94a598ad50c565152a81c5d125094e8e3b393a2942f285c57254ff95ee) (ReplayFast.packedGroup 6 0x235e2c6835905c6164c185816716561d3436f8f9890cb16342ce885d85c6352441286e900ed14a61998c29031e03c2106c20d0be614a42c686378e9a34aa294c20d0b1a17cc3138529239a43b231ac5f3184e127a294c20d0be62acc29446339e9e01da294cb23160e083429488d1163e16342f991a715de0cfc6138b2d059222dc4048b3311862cc444186a7144a2a8459086a32d162b549e3803d0ba218cc59290c52b0e02bc2378109125624a46bf897320064054432856f0c6d18ce5178a7a8a53163410685f313190f362f991232342446c87e85291cc908361068b2d05961632106cb27079a2ccc31a820d0c522c943198b3110ba4b5406c485d964e0f345998635041a18cc598850d0c4e4d7a335cb33164e16348b78c7121ed18d6313858d029218d43168b31164a03643738bd7104a523c75d43cd964e189c2c68025164a18ac59888ad10b221743c6911f164619741d88b21079a17ec56a8f490b9215cc2c68fc303461acc15989bd160e380c2338aef06c63bea233c7470a150f362c68b27004a2c9431589ed16610ec62fb8fa6841b0ec458f820d1662231431383cd165508361d88b1f0b1a119c10685fb06ee323a233c58d062b0dac537420d95aa2c9c3158b25041a2bbc1d88b1f0fe6189c2c68a2515422994590968b296600f42338b07068a235c59193c70cd62cac3db86e7193e167c05793f722d6141428181f30629327e2c686e718df209450fc4791d75235e1a2803d0ae6224c3138eb7234202bc2379003130a263c6bf8c5d122625444de810d02121aa4741886710d61efc18b9071058a08c2233c58d06be3244593862b164a189c2c68b2b0dce419c8318de10a0a2b3c82d869c841b0ec458f8b270b1a0dd43ad8c9f22de29bc50f8045166218ac59284410b1a1d6c1ba8a6f22de01141068a1f166231c459194b3164e2c1c9e3807b0cd61edc59586e71e62119c395466b8cca268450843b1964e0ec4590866b15aa235c577876f18e2470458348d7964e2b543f9858d14de088c021896d164632fc1ac8b068cd75a042c643b1896616341d885fb18de33da1d8cce7164e12cc21087f30b1a2b5402294b307621d6c6388b23197e2c1c1b1851b010a2caa1d8c5730966224c3f98a2515422994577968b11ae142c01e87c10762270c4c7866b0986450478943b186960b240d188f514ae398442683b099cf2c9c2b984b311261fcc313858d13ba278c7558c3119ce350c56a81a30d66196c3328b230bc24684931846f234e120cb4584ba9a8712cc593858d22de17ec0238cf706ca42e435981971cad33de2c6916f0d45339e2598b270b1a52cc2e4916f1646011c2f74c6f86ca323a335c66b2bc5315e11b8ee6986b0d2c01e86df11e2315c7e68d52984b18046ac4b298eca34524c4cd611f8d185e3af8c248b1b163417191f28b1b3bd45948d43165a185c63789890bee343423f8765234a13ac273854f1eba16324c4cb1f164e3f0c5778b07067e1cec0ff8b210d4630d4a598ad50c4e00f48ae81a31c222c8c4a789891d6d31be77a8aef160e2ca42f98ab316421a8c56a915d1646446c5958a2b8dc24b0a30bcb291dea2bbc6a18b2d0e762c1c0ff836b1b9a343456a8b210c2e17cc5158c97224e2ccc93e8b230f722c9424685d10cde26fa30bc36b1a1a2c846e68ad51a862cb477a8aef16522c9c30b85e1164643c481c8ce68c2f0dac6868b211a862cb459385731b9a52cc594915b166643c44498c9518de185c5988b250cc217fc67b94169b9b43748658b269a872c1c77a8aef16521d7c6a188b524ba27247f48b210bf6482c5914d439b9a11fc6a14dcd9dea2bbc583921f119e2c7c19f88cd164e20245998b2903fe2c8435194b315aa4d1401e81a30bc22cac9c780c71b9a0c8290fc75f16523bd45778b071fd23dfc5918b210d46482e8ae8ad49deb0dbc9058767165234345908ef511063254591921f116a233c4668b331012357c593521f8ece32545918ef5110634345908b2924162c1c596921f164e22dc468911d16662b543dc8ee3208a282290fc6a7165a3bd44418d0d1642482c58385a30b92487c01288e5115a2c9488e950ca43f168c5968b29166643c458f911d197e2b52905c76723e6208c05e84790e0a06c459551f39a962caa8f7d23705c246b48c2c6e300ed45c63158e70a25f39a48e34f739ee6498a882d09b0b3939c632e8e71238d3f0e45188ab1f853d2658f89b316553b367a98ecd1e9143de8e08ad4888b230c2224fc39f862cc286ed0dd0ebe17ec7df50dd965a0ddc59491e321ba343402385ef21e1185e69f80b9182606c4370861721eb56a4afb50f19666224c59086a7164653242e48b31250a051c59250dd8bf60ddc79d502d8e7238b2665cce716651b0e75d830e8d77377c6f9820b2059127e2f58ccb0086407471d8759093e1aec36190429a8757b4595435b85b222f42008d1106b6350c0c1929486b710041ad844e806b085401a50c98f820f9443450b98cb619947f18b22885319ac21486ae9b6b19ac6da4ea98ea23aa470c4fe19ac23a047e7c68b10f93f0e4608b2c9f43354474f92e71d213e6680691a89efb177c8f84f4580f6389279cc19125593b2e2fa859b18ce02d2732c58b0a9e1a0c2de4e278cb616f26f9c5e91fc137b6456887a8e431c844124d81970215cc5cc4d218e9a)) (q (ReplayFast.packedGroup 6 0x4e6c5a885d70cd65862821d485162a51c45078cbf11ea2d849298c7115f93f666538f0b86e235aa6e2c079194f329c3a6939a994f329c5ca8fd9167e135645681b709aa0dbc6918dc5280a3c2a7eccb95036e1edc65388ad291a1094821869d1fb237b421082831d3d410e7ec8ca70f6e2e546f683d5084a22b40db840d1cde04742018b3f18e2415c5c78e479c8e410a82bc74d1709410e5bd8afd15c64e1458a4f0b9d9e01541468f0a9fb32e5465388ad2c3a4c1a7e7c6f1190d3d262fb8cb6997b0b8c65e8f491f9b0ffc96c4fc7913e221c5bd8ea5836e2e520a8c5d70cba05448394ca78e9a329a710cb390c562d126f5c3710bf637ac7524ca78eca4e6c5c98b8f16a21d9c7da8025036e329c5bd8b85008e2bf459f8f5b1f862b8c2fd83711c423a927e1c5d701293ed68f28b8c994f1d945c78b850ece2dbc8f281b716f62bf45a891e315c640e46538b609f4f3814379859c9d3748ec09f826107760e7a1aec2eb1e960d7272fce5f17150d765ef906317e204fc1ae862305ea00248778e9a9f0b179c82185c10d0e4d627aec74d1f693d469918b588bff15cc2ff4f4987924a1c1844f31917e463c7e74ee79dce4ee2655cdf503e232ac2ce8a1f061537d61868df506213bee4138ef59b922d121b0c65d0cca0d82773c845264e06dc98f4eb38cda19c44854e8386b2545469f4e61891a17447c24799a5521de427e87990c82188ca47813e883b0b8c20e4e4582ce0154840870b231207c46fa830d067a0eec032816700aa46a4afb86591c8a2d0c3af81b70ece3fbc1ac8b41264e2d1c57887b9161220244bd4e45904e2d126fac823262e3aea6e4cdf5079f3b3c1e78dc89beb37d470ecca1018a0f442cf870308f21b0a6facdf528be4e5c702c6e5230937d6a2f859e9b93195c7678ca103e233141878d5990463aec6a2c4790e15331676781f10cae32842cb8d5890a3170c1728cc51d9e21440f88d45061e35663858e4523093316172896b19421ec40628175275e20922b2c65f0c5215943564ba595da2c2c2478b08881b21e443d840d1cdd2a6e34595e7001126262b982b2916f553455148579c22455c4a4471f83da092a36dc71f285d1b362f3911b2246306caca8ba48d77179c6ac8371239a030c36688568d132bf42a9c33f17d90bb617686ba82af055c0a1443ba64e53dc5048e2f063e0c741f19635247d06de45b8c25036e154c70288b70be620fc4c6861710f221f472d843b1329154e2f981b729ae381445b8a9b0ece1d944c686850d12479c5c28b5115fa2b8c925915d162906de2f98a9b0eca22dc4c68617036e51847e3898903621b8474f935d0d16415a0dbc5f315361d9445b898d0c2e37d43428cc5036e3724abc8552836f1a142f98a9b0eca22dc30b8ce7208606dc2a786da998b17cc45b8cc49beb22dc2f9898d170a17cc54d876715fa2d842f98a9b0eca22dc41f8b5115c645741ac8b149b9b1ef4ae34dc990fe3a7c82b4d4990f255443454d43835a002211ac6df0e9a1f4c8bd8c99046a4dd46cf458b9b6e162a69dc34b1fb10e161c28b629a6349247e74d2d8eb6341267bce63071d210e46685f3108533b624b929c99d71a0c8754ce78d0e3872665c3572221005645a948b2152005264fc5e11a55309e2f08eb297af04fc05643b7916a0edc2a89178965b22ec75e868b10f12cae6688992964f37d407583310dd21cca155c2ab00112c8e341868700112c8625780810fb2153c9534b1f9c6235d205fc36924d202fc8968450960f129405e4aef85c633b202fc0c30bf63eb46f588cd00bd2b56469926908a2113c0d982d700cd29ae345887e945f1f4c3a59001117a062633f947b1d69050e0a18189001d050ea298189028528962ee84a70b79151e69687c30a8d27b63a8808293c319cc1f3886a86e706d4469837291af0d94535458da5aa163460a870690cb155ca08485d902a19ae61a89bc8b1b1b9c833420d9cd241da08ec58d023a083431bd16f051f5a04351420d8b1a08343a686df08820a3c3d08b2a851f0a3c106858d0dbe1d34220844b0e1212042f9911b00cd112e2f9830503e21c0c90085a088831c1c8d481f103d22282106c28f06d62c7c1b791a5067a0474583858d041a0b2c596420d95aa2c9c0d18fc315de08342c687f305921104591896d16425a2ca59803d102a26ec4e18929129623d40858d3b1c21110665f94ad19950a3e1478a3b0b190a3e2c68a6f16420b2c596828f164e15cca598ad5023a2c1c106888308822bbc3ad91a70bc22c8c2258b330cd63d443328b1f137626dc4628d5b18ba2cc47c293e31422120c3738dc8889708342c6802523162c94a568b1e88831634537828f29662c9c1658b2d15aa04745838441004a22b445c8b31163e51546488b22888304745838223110616345378b2105962cb45938573041a2ccc3a686df192a46b43978b2309063d4433289e0851f16342f98c8e823b163442e811c837734c47f6411d8b1a0d6453780e1008a2b5443282cb05c608341859383051e18dc2e385f3023a1d6c5d192a11b721104013411d96422cb4593857303b611bc577968b200612044c78d7f24d225444de8ceb163d03861ac8a6f05c645bc2fd8fad018652048898047023a0a3c6f58e5701c2019c22581bb11864daa432c58d10ca235c42e859e8a530d6417182150a51) (ReplayFast.packedGroup 6 0x6c4261870b131e076c68f41bb872203bc0dd91531d6d0e462f08cb5131a323c1658b9518b227f20ddc48108f203bc2418b0515d62c741a285e1196a165c0dd88c10ebe2e8441d88cf059603a45c684ab21364b3403395bf0ab60e420ddc5970c4e11bc2f08b5915d600f45c185d717361d1c2608d7f137a3d441b58caa81df178465a8b8316b22bac2eb8b0524c6170432d8191240e3adc2ce862708de03bc5cd8b950e8e15cc62c9003265606ea077c5e10b82498c0c892070b3a120475b80ef26b202a45828aeb163a0d1465a88c10ebe45fc5d0883b171a233cadf80e9235e0bcc9664cb584222e6c366c5f30c2d08462f98f0b002632d44688b4711061fcc5ca89c70dc233dc5ac8b050e8e3b240f482e70e0e1c2c3a6883523d20c2405783a302c61204061859726664964575939904be00f41a581d903e60844708894f11e2336c4ba966707aa253406381090ba22da473292810d993c2e65a8b950dc23b24074844124b220d40f88cab0e1611e403b4ec9972a03a48064cb58be632dc67b8b590be626345c68cb5160a1d1c75286a315d53a965b485d11d4932d62f98b95138e32d4893898d0fe62e5437084b727313a965b48b1d01a212340ff910e9d0f0a143c34cf78bfa2aca2acc7850f121564283440799ee20121ccc3990812101c004482180ca14cc4104dd5919a3a1a653cf7f1a1a27f61b588da8887033c0658bc6830b23141b583c9089e115c0c2844303711fde6dc89e28feb02049ba424d849a3a941064649881e125201ac35f2432598424c92af017a4e1c1998335006a0022106c20d03a619223cbcaeb0b9a3eda212c42525ce37b2106c79716c227f43db87970fee1fd46ea8b9316f62d443db8b8f0c9227f43fb8025194e2cfc1068b6f0b921974315913f137626e46ad89350b5a16a430980c70906048c398872b1e86075441180b5015908364fe87b7171e1e5c3fb87f51baa4db4012898929a23b2459c8b3b16122b5c1068e469d932e3c4fe87f7004a1fd43cb87b71baa4db4764898997022d5c58d951d15d253644c44ec98fee00945b787b70f2e27f43fb87f51baa4db45bd865d0c56291a723c5c92a1537562128ded115a064c34e8283150d1fd65a88b7b13fa329c1448dd50fea2b8a6eac9fd167d1fd63db8ca70c920a24022802715fa2e3c2eb85730c92329c3db803d06961fd26dcc34b007a1d1c0d185d70ae6336c4798c31021a400c40a8a1d815e37521b2c74706ca1caa3fac7470dbe32641b2c72d090607cc3fa428986ca35aa013ca1d1a5a083c1b18db910460ccc144802699f71b7c7124c438ab6109251ec3771ad527f61268ca7191a2e523cbc79706d6329c3cb824d2b5e2e52407cb3f16a22dec40a8ae28f2f329c3cb8c948fef09345ca46d987ae1b6218cc2c907ae0c647178973236e494c5c047f58986310c708479786e22b8c5c7824d172a06dca588b7b167e19241ac836f15fa0b243cb90a127aa203a3cbcae3049a2e540db8b7b004a2cfc3248b8f0f6e25dc618879717263d6c40a8cfb16a11e5e5c7824d172a06dca588649194e1edc45684251076407432d85c72c3119265c7824d194e1edc7da81b70f2e2e4c45684251bda20f41ea8b850c921034737811d0806554459f836f1c8d19263cb8b93194e2d8403c8b8f049a3ed43cb8b93194e22b441d85f7171e09347da81b7170a52c43fb8649004a2dbc57187b70f2e2e4c212865b194e22b441e8b7b16a23f4c81c82b30fe91fde1268b8f1f6a1e5c6538b93115a35ca3cbcb85171e09347da81b716f6227c65387970fee35ac8f1837906ca53923cbcca70f2e3c2c57147978f6e09345c78fb523a62cfc0128b6f036e2dec44f8f5b194e03e43cb881516a217dc6958b1513f2410c5b047f7971e2b8c1268fb5004a06dc7ad879716f61fdc59f881516a2227c6538ec90bee073c69594208fef09345c78fb5194e32323cbcb8f049a3ed46538c8d171e09347da81b716f600944dc89fb138623d44de8e031376356c57187bd113e3d6c6538b3f0c9227f43fb8a3d023a3b247b7879714ae2c5419e91ef15f928f65c78ca7049a3ed40db8b7b004a3d6c4dd8d5b167e227c51e830316c128f61728ae3004a2dbc2e6865d148e289c1ac840b1f5527f60128b6f147a2a0444f884f07463b241d683af05ca0c0c99c8b6115fa1734521907b13f9410e653830385ca32542f08825060637124fcc65d13f137162f08e050b3a1bec1874ce1818e048c056466ba8922092126cb8f10c6329c126866b1ad617ec41d837711b619ac9fa939a8cd7329c9cd866b16f617cc420833d2b6a2cfc57187b70dbe2acc1ac836f1cfa2d4458a8afd03e61d1c01e8cc70f7f3384708466b95c619ac59f939b194e37143df8afd20231b7c7a24dc5994e19ac59f836b0bee21023dfcca715c619ac59f836b049a2e4c55e8a3d15021efc3e08b510e8e00f46e28d7f1d5627747ec89bd20e2199464a8b609fb31d1c16287911bcd37167e98b51194e4e6c571866b167e0dac42085c70f6e3de4261466b8d4e09344318ca70842236c41d8a53162a32fc2f08b60849b4e6c65387b701b2371459f901116f63f6457190430cd60d8c3b78d2d041e0114411824d049e0ccc0f580268cd7329c06c8dc5167e40445bd8fd915c6410c5b786610cd617dc695466b95fa2b8c5bd8b3f112a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c46bf8231204213140f981db08de412c02d870b27223ba210acb470e9a2b1419e834d068e2a9454e82e32a12305c5b48725042a085c5ac8009061a0c2c0f883b324d209ac27b878696d31b9c39992ad066d2d663738725042a085c05a80090a021e0a5a3c74f15521d2c560874d158a1cd437388250906021c0468ebb05c6129454e8aad068e173c2618c5315d52cce0618a9495d7264c4418899195a2b22502c827159104ee370813a928f0b8c8e248a19d7642ea1cfc261073d20fe37092d5090e34521dac067240233520f1c7050e0e12040f181ed1142019a074c3b501d217cc634876701d11e0636683b48dbb0ed436e94bf17291b7607483b50c721b7479d8b948dbb078c0f68780876b03a41da91a70dba2e545cd83b5170603a45c6894716d21d9c0d886e127461c1c3828b5903c607b42378479090220ec39c80671b7e220c05d8d7f0b3626f441f8ecf1f6d251e63880e88f2f0de40619111239a3e7c2ce8e4324cd1b760749167076b251c07483b50eb617dc2fd80450bc20dbc1658ba3172a236c04286e70506146c41287971d7620fc36e494781d20ed43ad8b950dce3d121dac5f70bf60114074962b076a03a41ba869b8ece47ba1dacb830bf62bac5a381a3171a17dc5ac8d970bc2171c1da88c1128e2ddc7c991c71cd21a6a4a3c3b5172a32b4419828310dd0ed65c185fb15d62d1c0d18435171a17dc5ac8d970b8e03a45d0917116ee20fc1da8b9511b6251c58e92cf208a2ccc4dd84ff24ca196c34d494785c6294c8318f4b104a01dc502859e876b2e84074876d128e03a43b685f70bf601141b783b51706171c6cb8b59086a2bac5a381a3171a45c45bb883f0bc22c7460592cf166649943cc8f5319913f4e46d8ba28dbb141482d86dc9f6f2e0c5bb91fb22893ed669287ab28893eae5c88f5b8f2a3cea7a8c78d28a21c1a79dc6e12bed3c2e45f8e6d1e75055634288bf02aa3c2a798c8bf1e623b243f393889e8722fc3ee8ec89e7722fc76491e70fc60022785c8bf1cf6479c0044bc7951229145e34ec990f621e4201868a9d731b843e687849d6315cc7894ea59aa2538c741d67525cd37e65b1889f16b9369e23c84cc9b2b21ecb4887e31d6134de5bc889f170d347e1ba8f3a998b3f14b1d4cb1913e221c64bcacd036e2ad2602c6e12c7527063ca963a936b009453a400785c6377c0038fd6928f0d8c8f74941827e0e7a41fc025107e190c5d0483f804a369c012883f172a48ec96a81ed2bed20fe012884501d24cf23d1d2f906220154afb46798b2e164465546478e96020a2fec2e317d514b62ef92eb211e16746c4804300ee019c24b883e8a2b1c14b2087b4890f1d3c04143ed879e477a14fc47f079e05ee2cf8e05018a3284658886082a713f43d186472905053e3a4883113ea23d44f48c5d13e223c401e8cdb029e23cc028804f02a621a4435817b19520a8c4f888f1007a1d2402781a9178a2b2c1188937038600720a9c749106227a462e89f111e227ac497803d07de0f741f683eb208e23b40378515035226d44a38acb046208140e18711091a121c433829f0cf1053e0a7815302191326a058c051aa5073605a859c814b004c3778558802f1b84afb8c150992009441281cd014a42242ce88db002e20ea266c0bd104913262f086e12bee56a460a84fd099207c40f48067026a53ba264c6e12bee56a42818c1512821a7223ac3e314510e464338cc510d106ee2fe8c96806b1b843b2836b235a00d40d887070e0a07c423e8475279a49a40dd8066806b1d941b591ad0efa323c01a91d1093213241c889c0806b1d943be836b261a07c4ada8c8f1a3e270401a84cd0a5a1f7c64c4d1f8eca0dac8d6847d08ea49a403380bb083933166fc84da92f72bc45848b3d203625ea65acaab010241b2077caff15ca2c5c70f8b6281d332d407780e9172a311e3708765194e1e7468a40e981de1d942fb847f1a1a03a48d28d2509d63ae42c18ff8960b0bc4412477d85c61df475d479795d62da458e8b4717063e4c2d3879705062e8241fc52b09c503be41f8aeb16b203bc5828c47171a1d04ad98ea4988f1b7c3a68b9501d23e62526c7cb0f0920fea5c86a2886b10d4a4e46a1818632aa21ac8c1086903be02385ef01dd0e463cf900d24d206ee05d93ce81df2c145ac8aeb007a32d45c185d70bc203bc0dd85c124c6031c32d8391168e068c2dd892913761a6c3af8d2a8d372e0c5cd84351a6d0e4693185e10b8203b4623835f26fe23144418c951742323c65a8b8316b22e6c2b98735172a196c2eb85a3160a06c43708d9517be1ab44dd8eab20063a0c23786a10d361c2c0408557277906ee0778b0516b22bac01e8cb51706175c24181bb08de0e445c6909b0e82031c260898f122616ec5a3835f192a1204380934a8b77068c1a5810a872303bc0dd8461072106ee07781bb094a0e4605e8beb172906ee0778aeb0bc20d6441f888305c62d645828b8d0e82327c8d086271b121674241803d196a2e0c2eb8acd149a2a443af8fa7198a316c5cd8b951d062e84033857303622ddc28684c30e1635fc75581e9137a277498a91b91fda1ad47ec85bb0cc6197c0cf88e726fa0a5c5e240ef8bc22bac5ac8b05163a0d14077848307222e340ff81bb0b3a36247028d1f0ebe58ba68fcb05171a1d0401e8cb51706175c5cd8b950ae6) (q (ReplayFast.packedGroup 6 0x13451c88c1158206dc56687b90c9a0ca439d808b011a2a945758407155a1aec1e6415386522aa400a8ac911822b04034806b009601b4024804d00b628e42498ab1261e051c06c86430f72224c55293cb1542413437081532485124e3538329155201a4035804b00da0124026805b1472005456488c115821cec111808b011a194454a9039097e2ab42f088dd154a2bac7e18db90c4e278c4bb8eb7100a293406284930499194602385fb1bd6312435144bf86522aa400a8ac911822b04034806b009601b4024804d00b628e481c834506962ab454e8c4b15490ca6034806b009601b4024804d002a2b244608ac106522ad425f8acd0ca222ac55289b32c75194600a8ac9097e2b3432888c1049a1ac64568cac8ca3005456484bf159a22b4034806b009601b4024804d00b628e44608ac10e7642dc4ee8e2b1c6a3d2454e44bf86522ad4034806b009601b4024804d00b628e400a8ac911822b0439d88630f72224c85b89d918ba17dc8438c4715621984a3f4329802a2b241948aad1736194488f89a4865306dc56680151592230c02d8edd156201a4035804b00da01240268a3911822b043dc873b011602342038895154a017e1e5963a802b01a4035804b00da0124026805b14720054560873b00be2ab41948cf71582211455a84bf1562009465344bf9962022c044808d0c561974519878d198a2af2194c05f155a00545608cb100d201ac025806d0092013402d8a390e762114111808915520ca455a8b47253245c4987432980d201ac025806d0092013451c848d0116021c04681b7159a1ee485b840713ba2ac4755958708de12fa02fc015158232c4034806b009601b4024804d00b628e439d808b010e0ca44a5805f036e449c5668aa50f7242dc4ec8c5d0d7621a454a83d507c60d2c54e95cf0461017e194894b0d623aac00a8ac1196201a4035804b00da0124026805b14721cec4228223010e023402f8acd0f7242dc4ec8f3f18ba2aa45a388670986196c241926280bf2ad400a8ac1196201a4035804b00da0124026805b14721cec422822301160234431930f0c56201c5a3951b137a380c402824d00be2cca403c32912963cfc358c06900d6012c0368049009a016c51c801515821cec0458087067a0d64118822983fe2a7202fc3291d56252c00a8ac1196201a4035804b00da0124026805b14721cec42282230116021c04687b7049a1ac44de8e03100e1e34370822915522d1c86a84c308de1c4402f870a84530ca44a58015158232c4034806b009601b4024804d00b628e439d8f3f0eca0cf411481db20411ac655a8863261e18ac65888450116022404686b50d62196c44083d5168e332440389e511ea10c419e8d0c99931e34662c6e116512d1e5548047168d0ca600a8ac1196201a4035804b00da0124026805b14721cec0458089011a25cc4dd89dd100a1edc12687b9159a4c3c0db8699156a2a9431586b10cb622041ea925308622a5419f832915392cce34c8aa487331ee420342299582022c0468807100a1e34813824c802b00546e18aa480bf076c11640158446108400a833d06960cfc54a8a9d1e06011c02f401596d2016c11182292b96524c1d183a907aa2a841728399153a0f8c5668015036e22d443e887b1e424f821ccc2e51bca393c0e4821b01020abc1cc422980d201ac025806d0092013402d8a390116021c4b9894b16661cd43a08aa90bee331469581db153a07fc1144cc580d201ac025806d009201346624c9786b20282599c94b125201a4035804b00da0124026805b1472022c0438089204208c40ed81f303fe2a74171835918520c3406380af02062cca02dc06d00d601a402680490096016cb1d4c5388f20fb260bc4a51f09302e1a382e315392e6e025806d009a01ac02480692c752e5656488c11581226644c88a7114a28665648aa514322ad25b4c8a31116325a575c8951156325a526c3a30792572c5524601867a0d3418483c91549148e2ed8b3280b7088c02d8523159229343008aeb16d221725c6d2690c963baa5acc5d50bb2172c5548b5915292da6045808d06d6323416595b510822b042e38b69137626f47558e03100e1e3401a8f5d170711bc86a4b698b8e2ad45668fa50cca17845564aeb96d22bac5624b698a462812300c5231592180442ec827158918063008aeb0a462b2402d8a4d05962b0455a8aa50dce088c0e98aa9008e2d1c7cc8deb00c62a541a5885d16d2572ca49862b07520f5455892a915412bae1658ac10e8e074c5544601954a016c7af8ac10c022bac3a38cf71551180619e834b1082180454a4aeb9ebe2b040db8acd154a016c2918a4d15921b9c5b495cb29260e8c1d483d507c62a8477f91c31c7929365648a4d154a3b9c44e88a3158a3d7c55a4a4d9106313c562889b110a2baa3d9c7950dce2932291c6e700b61e7429183cf12d5148eae487b30f3a1c14ad485231d9e4d7a437c6e70f3a1c14ae4828310de50725b4c05b0dce022c043897312ea252c701823118f642da5acd30115592d1e55a85d70b922a5493a8aac8ca3230c3284aeb959a3d0c55a447388e61672392c6e7094a1ccc2de8f390b8108562e98b3280b72d1c3a68ac50e9e2aa43a58735042a016c8e785d5156a085e0618d5d140908563a68ac506a2085454a405b95822b14373808b010e023457589f11c06) (ReplayFast.packedGroup 6 0x1c54c815383de5202081c0071532063c0198a950112021c081800715320b84057810d19b627cc4958d7f02a62ad41aa806d00d601a40268049011a012c55481870d2a28e439e8e77098a209c452846f1c0a2b245de8ac083571974332930e82a72a540038a9902a6061c0c7c3550ed247ba0c3ca95000e2a640c392a12536063c8d980f128360b820c3caa9020600cc0038a99010e01b40358069009a0224024804b14721cf4a8c898f1226043405782e082a7040c019808700da01ac034804d01120124046804b0bba339c0a9868319d616f42df8a251552120c0638a390e7a130c7f8810a82a7040c01980071532021c0448009251e082c20883d5255e31cc5668aa5018e2244a498f810215040e171800715320d5401980870112171c0a98a950bb2176c2e98ab515522ab46738ceb00123ab4947820b08220f549578c73159a2a940638891292625cc4948103015e166c858830d243a0c2a0a9c2e3000e2a640a98aad0b96005455a41538b8e001c54c835505da2ad45ac85d5030d00ce0038a99067a054c55a8033154a0d3c1a18a95153a06ac2e385cb0baa2ab40c3c187155106ae0d58ac100662a941a18a9d067a001c54c876323dd06ae0198aa506862a741a78a9502a62ad44548007153201b40358069009a012402581ab03d62ab41778ddf07aa083c51c87370f720394505886883d706ac0198aa506862a740a98ab511520cf40038a990112023433286b3137a03943a18aa9157a1b840f541ab80662a941a18a9d05c60d3c54a8153156a22a419e8007153201b40358069009a0224024808d00962b3498781ab155a197435989bb1d56356c51380c725360cd451c84130e6e5464b3e8f2a835700cc5528343153a0d3c54a82ef1bbe104496e8fe280670cf40038a9903562b044138ac9006622cc5668215153a0d2454a83cd0f72457c55c4215800e2a640f7832881cb380c6bf80e480670f240038a9900660b4c7494033867a01b40358069009a01240258033153a0d2454a83c908ae06bc78e963a8067054c19e803307920b8c2278fcd08ad00ce0d58ac1042a054c55a88a5000e2a64044808d0926142c5668033155a172c35989bb137a3aac70180e5846e42da019cfe3000e2a640a9850b159a2ad419e8033255e156c6c6403381ca2afc2278bad1fae14fc60c8033017a156c601450b8802382c43d8bad0abe4f8472092d08927196c7058acd0cc231d455841ab800e2a640d58a05117a0f246718c7e8357001c54c833d02a606ac54a8349153a281416c8d91079223246c3845707fe4ada0d5c1ab153a209c56480c31b2106ae5668153156a124c0038a991cea0cf4189850b24d2281416c88c91b0e115c8a181af035616240198d132571142e5668153156a124c189800715320b6419e882715920f2446487ad089e115ca939143035614ac95c8032897f001c54c87350e7a2ae46928cfa8927001c7768a9882a7054c54e8343154a124c55e43cd911a001c54c8e7515521d0c045808d100a276462e8bcd28ee2a820a9c0071532054c54a834f154a0b8c41390bb0c962b243d8944a846f1edc0038a99010e02343dc8abd1572083c37387331a0a120c3ae84c3155108560038a990e861cdc5548ab9046e3aa20f5c769246d054e0038a9900b70b8c00ac0c3175607ac9414007802a2b141e68c0b068e0d341a88a9d154a2a540038aad00b6171c2e785cb042a2aa455a8b8d1995016e0038aad002a2b141e6834d154a054c044808d097e2ad444786650d6626f4701805b104e2b0464d8ac8897f01a4035804b00da0124026963b002a2b141e6834d154a124e1e58a0480b7054c034806b009601b4024804d00b628e400a8ac50e7e022c04687b91009001e00a8ac5079a0d4454a8347153a302c19e805b0446377c00381c90c0228121e6c015158a124c1e68a048927054c034806b009601b4024804d00b628e400a8ac50e7e2b0444687b9216e27744ec8e2b19a2317441885c7237a1c4c32d85a5090616f455643cd879a231c55a43cd82a601a4035804b00da0124026805b14720054562873f111e0f3447889f11062171c2ea83cf205d0f360a98015158a223c034806b009601b4024804d00b628e439f808b010e08c481081ff03b62a741948aa5079a29341df896f1542317425c8ab11eb62af21e6c06900d6012c0368049009a016c51c808b010e0054562873f046207fc54e82e32042076c0a9888f01120c241878357015e2a542ec8cdf10610ca617183c92691054e566815315820ca496f8ac88653005442e422985c61dea0a9c015158a281456688e3159a2ad40a98aa51166005456288a500d201ac025806d0092013402d8a390e7e022c0468d2307922d64313885b2a361e344ef4153802a2b1455a88a500d201ac025806d0092013402d8a390e7e022c043834d065208c40a9822886530054562834d00d201ac025806d0092013402d8a390e7e0234478894b12ea2774526850b0f1a0f3c42f4153802a2b141a68ab5114a2114034806b009601b4024804d00b628e439f808b010e0234118902103f2076c00e893f139e054c52689751c061e4c285415385c601a4035804b00da012402694592c75017e02f8ab4802b01a4035804b00da012402680151592054c55a805f002a2b240a98ab51186016c76e8ab100d201ac025806d0092))) (q (q (ReplayFast.packedGroup 6 0x13451c800715322ad40d585cd1f4a040c4db8abd18ba28443db87b9158220445528cbf07ba2a7455082d385d6352a045c1eb01ca2b2410a8aad00be01a4035804b00da01240268027147200cc562800715320224046808b156a06ac159862b0b9a2a74738876f1551022e0198ac5036e2b3416980071532022c7538ac0811700cc56281b7159a001c54c836f01150b4e0198ac5000e2a6439a876d05a5085e8ed8a9c83d72a540728ac9042a2ab402f806900d6012c0368049009a009c51c8033158a001c54c808903d6085c56681b70c062ad455485c922e1085e0f58033158a001c54c837901162b043b68d6a811701a4035804b00da01240268027147200cc562808b0e72085a169c08b1581085e6868aa883d700cc5628f9f156103960198ac503d62ac40728f9f1529039610a8aad00662b140f58ab11dba230c55a81ab028e2a9498788c11582017c034806b009601b4024804d004e28e40038a990b9a32fc7d28a9d137a03943b78739155107ae10a8aad00be01a4035804b00da01240268027147200cc56280071532085c54a82d3159a06dc4568ab51e121734554912f03d50b4e10b8a9500662b144608ac1042a2ab402f806900d6012c0368049009a009c51c80071532540c0e78aa8842f00cc56288c11582001c54c83790bf6085c566907d0115085e0198ac50bf6001c54c88ad1859022e10a8aad00be01a4035804b00da012402680271472022c0468398842b001c54c8033158a0dbc0198ac5000e2a640c3c7671929017e034806b009601b4024804d00662b140c38ac911822b045758aa5042a2b34449805e842b001c54c8033158a061c56488c115822bac552837509aa56ba0c3c033158a001c54c8b6919622a9456083750eda061c55a88892b5e2b320c3c033158a001c54c8b69154a32c4560876d06ea210a013c033158a001c54c875b004e220c6fb4027804e001c54c8033158a1d6c0c38aad18d2171c10a8ab502060f549508a9d157a0fac37384b7154108560198ac5000e2a643ad8d08830f001c54c8033158a1d6c63480330bc22b12081c089011a06ac7968d00804f001c54c8033158a1d6c044808d159a06dc55a8103004e2b2445683c3107a2a541b18a9d1fd22ab40d582b2804f2b340198ac5030e504c013418780662b14003836f1531009e9878033158a2b340db8ab50c56061c10a8aa5159a040c0198ac5036e2ad4987800715321d6c8b78a6f192a2a540228aad13f2009c54e418780da01ac034804d0092012c0c34215959a00cc562800723162a620c3c7dd2c75040e0198ac5036e2ad40038a990206462c552410380662b1457588a3172900ce0038a9902062af43708e3f000e2a6455481ef042a2b04034806b009601b4024804d05a628e439b81031132061c0198e250e1608f4237821718aa4352169c103000e2a64127c6df02d9085e0038a9903de148c6fa4103800e2a640818aa506ce07bc4138df510a62b22081c215158222640c381f302062a74019808b0112085c55083d715163b0210bcabd0f3e001c54c81ef02ea03146508a04842b01b40358069009a012402589c1000e2a643b1806d00d601a40268049009630147124187800e2a641e682151106085c44c8ac1049e2ad4454889b154a2b240c382d90f4e1fbc498424f849e2b3410a88991582085c441806d00d601a4026804900960b4c0038a9905b2318a127c215111e22444428a18821f043c2cd4217800e2a643b1821511322b0210ac007153208543a88215000e2a648088589155a14fc55a83cd155200cc5528217152a176c2ee824f1cee1d0c88d84bf1581093e0198087011227cc4fa8cdb11ea042c1b980c718f22b3210bc2150b1214fc55a8aad0bd2040c54e821707c60f5c5668aa10d0a59ec97642178bd2040c54e803301160224218897312de38bc62e8217018e0c7210bcc790b7e34a456642158a7e2ad41e68aa9042a176c10b8a94846f192c868421580d201ac025806d0092013451c853f156a040c54e82371582169410a8acd09262a8430083d507ae093c55246018a7e2ad411b8ac1042a2b341e68aa90e7a00cc41889f511ea524c552824f21d2057a10ac23715820f34554873d011a021c019883113e235fc26189f511ea27a45ed8c5d02062a741b98aa5049e0f5410a886886e7040c54e8033011602241f18430849f0f3429f8ab5000e2a641b982d9008a0d9c12745a580d201ac025806d0092013451c82371582001c3b18a98846f0f34554873d006620c44fa88f513e2380c2c48aad0a7e2ad40458089216e08dc3db8acd157a1a140aa88811d162a922c4c3cd155214fc55a8103153a00cc0038a99104e2b2474481ef152a142c0688e05018a0a84650816d157114fe0818a9d000e2a64044808d0a7e06ac41382b315922a540f780c30a1514fe1e68aa90baa00cc0038a99010e02245568827159207bc1e792f3152a142c0578e05018a043478b8ca112562b043858d7f0e862e0a285c3cf0b3e120423c80030d850b4e552889d05a62b22249c8bb165a3af43ec8a9a879b001c54c882715921da40f7847f079e1c24186ce050b3d0bb63b481ef0612208c6c28eba85a718f4b1d42378066022c046873d106227c43dc8e06842b1c4418d420b8266019a0f5cab50cba3e920c3c8a51136223c5608ac9159a1e9c62641038206) (ReplayFast.packedGroup 6 0x29f4017802b249a17cc53491a714ba0d2c3a38e10820b0b64259821514e200b40188025036e29d453c81050b9216ac4d18d7f035706ac7d442d9950a022c1658a7c853f26d4548425193721ab2124cdb9129d085e04591a714f9085610a8359011629f43a68fe904922a345308883115a085c548424994c2211410a833d011629f4017802d05960dc41b5836f150a3b9c52c8a6914ba085c54881b727aa0c645324217842a0dbc52e808b14fa0b2c542836b14d20b241b88a59067a00bc015802d07c60c844b08e2f11e225cc70890a10e8e29e431a8a6c842b022c6488a7c8357022c53e802b00620b2c54287470ae6297497b84bc82f721ec43c935d1cdd022e0bd81ab011629c4017802d1fd2324c39a833d24f227344b2831f06b229820bdc1ab011629c401580311512209c54683cf053e4bcc5368a590e7a176c93c89cb11e61304237817a82bf1f3473d815f10f506ae0d58a89042e08544658102842b29e410a81ab1512022c53885df199a0f3c081421584920e640d58a8914da17547d48215130909260d58a89042e2a14464810281771c2438688230dca1b8c69280bb061d04560f7836705b21d8c8d6825104920f0c860944105da3be402281151a790f0e1b3876303de0b6412891ad24d20f1c3d48c010e1a1b8c97c847d016a01121ccc21703562a2439a87370e7a1cfc5428a6d14ba07bc1b382ed24d21ea4792421783562a2410b8a8d07321cd439b873d0e7e2a145368c7d14b90e6653481ab15120dcc5308343005e00b401887f10e2d0dce1718d4b15010c8e3718c86842f06ac07f42119c0a16720e6cc071c2106ae0d58a5d005e00c40e68a8d118222b44628283150a2a445348a650f721cec4af940a839b06ac52e802f0056073454888b511722a14534873b042229641a58e11129208566109278842306ac0db808b14e2568c0238ec6839b06ac52e8883011629c4017802b0062073453c88cd11a22a1453487b90e761c644e68bf512a2282c708886906960cfc1ea8a5905de29820e6c08b14e21c3c0e68a751f3e178452c8211182620d4a7d923b29aa34fa108c08b14e21784017802d192a34ac19e836b14c229a41f183211c5e25cc6d88a8103d739fc08e41cd9106022c538802f005a19842f081cd192a34ac19e836b14c229a41f188b6839b00bc01887350ebe2a143dc8e668357022c538870f1de604be1b7869a811b40c40f68ece8117022c540808d15121cdc39e8a8514da1b843ca8e28811b2a04045870f0dc206c45948a6d2bba1d0452e408b811a29d4017802d0062022c5448105221a16ca082c66f0cba03a40db8a7881bb11fc04391f0811b023454480dd14f2172caf0808d15122a0439e883f14d9040e4138a8c81bb02345448103151a03748558a6d0b9e578206ec73701ba2a12081c08d01ff209c544408d804a2a44046802f005600c407f85f32b0e18e423789d3150a1ee4a2d8a5902061c644e588f3199a29b42e884c082071ce46668a6c81ff0094548808d14f2199407f89a3134e356c5fa8965137628245408103150a230454681051112296468085cd07aa04bc5308c5114d241d40d1811d0d5e189c1ae412f804a2a44017802d06461e6408e41058bf60a245308fbf1aca29a2081c02f00621c6a07fc025152229e433280e5805a00c42d9408d811a2a2439a802f00621d7c3b28a8501fe29e46b480e481ff0234544875f150a1d9c39a802f005a00c40db82110f721c644e5890f24fa29d433785b281cb29b42e48fa8811b1cd4045c02f005a00c488785d314b2173c53680898b8e11fc5da40878dca1b8c0e6406d826a02b2035cb3b16fa2be49a78e1080d309a41308139025e13ec033404d91923e8a019cb7111822dca013c03322de009a019c75b0dce1f740268d2d231606dc441936d1f423ebc1db87ec804f1d6c37387dd009a02148c58d2d0e5a082401981b7004a01a40138b6717022d14a8e8b1b0b9a575c02f402780d206dc3ad87dd23161b9c696872d010a08240198025004e2ce45b58b5b161e4b3c02fc4b70239009e03481b70eb61f748c586e71a5a1cac241872d010a08240198025004e4b045848b11161a18ac0d185cd0d5e1bf44dd402780d21d6c37387dd009a02148c5872d041200cc39581b7004a009c59d8b371c42197483b8d5b1376469c1658b411bae017c59a402780d20d0403580270eb602143ee86e70e5a082401981b716ba01a4068872b090607cc7a385ae80d701a40db875b0fba462c373872b0e5a021410480330c5627e4013806b1c6e196c97e937916c620545a480ff081e39e2035c75b138623d47b7811d06de0b949154069836e1d6c3ee918b0dce34b4395872d010a0824019804d004a2b6c56f8ae915ba18ac32e84830eb6469c16585c7142e3b7c6ad89bb1bae2b6402fc4d31b4501363958c430849012e5c08b75168a2c6c57494ad16cd012637387dd0e5a1cac01288251eda1dcc8f5878500ca2aba019c6e70fba1cac737929f08324bf2013c5c7234d00660038019005623f2003c08b1562017c00390ab1551001e0458ab100662b14013805f2b0e11bc93080af0be607ac10a8aad00d201ac025806d0092013451c80071532021c044808d091a174425e898f12260414068821680bf00cc562802701160394564930f03d60854556805f00d201ac025806d0092)) (q (ReplayFast.packedGroup 6 0x16642cf80c51c0a46a438581f103d20c1c033807710c214d455b8813099e1b3c2a7858e8f4701b41e7848100061b068268b6e8c8f01b4243c3cf1c390cb6381859e86031ec4a7c406d904e01b45ba42599d763072036c4ed10ba01b2089c8231c0a1bda036c259004a209c414806d022618e491d8647266e07c442195f701061b8c372870d0c4a514c19641138c3a01b612c88271052196c32387a310be07bc581806d022603147028486822720a4012933d104e166c2cf85c708fe120423c8b5700ce3aec7c39129168a21ac1a68f2880db07a417b83050602166c2cf847f090211e4033813500da05a42db81130d82181242fcf3b108657dc186808310461b8c3728e05275a1c34311830f183a04d41e947a3904e07c479d8b928c8f20a4012933d104e18e491d8b81267e07c443588432bee28245c580831c0a334481887a316ae0cf42ea873d106109664148025267a209c1ea885f10ba221412c93df27ca0d4c7c386470c8248ec0f8934a8c8f121c9f48fb0890f57dc8d481f129f6191c24380670b3214d435e8f6484b30c3400982590dc250645018008910b0f54442861d247607c4a4b8e052bed22161ea93df27ca0d4c30e920f24763ec4045485f85ca0b8c9f2485d904e216e96a8b9290af2d9c2ee8b80803f144400f42918522215c23c82931d760c3c96a89e690af18e42cf95871c0a020cb2048538c724dda421c6df2bed18661268b90816b1b8c37280b4892b031428544098f521c32186d643061a064c9828389a68604fa186c4b72c860c340c9d23b0c8218641dd944721fe01da0b1d1af2a41004e0b18409092a39fc0098163081204f4b424163827a01f49a18389247653bc82d8193107e167c24a84f90a0a019c1368163226112569a19333092920fe23c933326090e2609e883f08f20bc49998389220520fe09e94ab004a04f403f81930c3e210c3a6875f11ee550cb218a72881304f420483f90326187c41f94ee908701fcb2089db0dc629ca41fc641288e07c48d88e490b2e38144f687088ef31de48d78261027e49aa408cb7f16ca4c8432e802516e504b60d0819b025a10622d3cb6b0b4e2ce2403c7b919f23fb23f8d03f16bd1fbe40a8ada87870f0c5a447e184ee06a23e4c4bf08311dee57a877b15ee2bec57f8ad12a062bca3d6cb4f16be2db457080d10ba23b423d3c1ff23fd1e4e8ec88668ef72bfc4438b02864303441a28320800f001c5e3414f800e3e5a015c02b000e053a3b9c02b000e3aca221c02b000e110a3aec02b000e45b20a8c02b000e05423aac02b000e373226cc00709b11c6e01592968dfb00ac0038f748d87001c01587c88d2b00ac0038ca885bf00ac00382de829700ac003814a8c9b001c0158be08c7b00ac3aa4131800e04c2300c02b000e31da2e5c00713a116ce0158007212906a601581a88b63001c0158d388a7b00ac29e4491800e12422d5c02b000e41c20d2c02b03491696015907a8b1300ac474453f80562382291c02b000e2f12269c02b000e242a25fc0070056241a25ec02b000e23b223ec02b000e2402037c02b000e01ba23dc00711d511ce003890280a7001c0294457800e23fa212c00711cd106600388fa8827001c5e443cd8c864d7c4d5908886c32cec1b08b3687872cd465f8ad887331d7c1c3cd2523510dce3a08d4c864f0ecc890431983fe2c0a176c7cd1d02358453542d9a402445a155ca1715fe2dc42e8829f8cde387a116cc291c9e104c078421796222c2445588a3162e230458d42158eba1b9c3f041ab83fe2e2a018c8bd215200c20a6c2a7203d040e08183c50209040e2fc80c30206536c23d859c82370dfc1c3814d2081041607f914a81cb06d475d8369020a3b2408d899505fa039207fcebb0bf203fa082c32723ce3552081cebb01ff030c23940e5917e479c22b82ab08a100ae0728a890056040a045c1f10cf21c2a018d4a5001100be75d94c2805700ac53483c9079e4134540402d8e86378a015c0e51512040c0728a8906e629841a18e4b00620394544837314c20d0c0458a7d005e00ac016896111e21b7c07f8a8520ca3e440ed8a6d0e9242b207fc03101ca2a241b98a61068600bc01587451c2100c607f8a8d14ba00c452c80e515120dcc5308343011629f4017802b005a0c7c4b191cf03de336c08480af0a1500c60728a8902060414548802514ea0394544837314c20d0c017802d00623a2491c8a7914e23d1c97f410581860dcc53080e5151200bc01683e3217a258c717890f141206ac53c8aa314ea03fc5469239211229c42e3810481ff039407f41ab81860db42fa8caa81cb022c53e80e503a629b2082c02d006216c45138665053d039610a8a71011629f4017802b05b206ac2e485d114f22964865821722de29a452e82c901ca2524708822d067e076ca408a6081cb085453881ab0ba229640828a9101ca19bc7cf8a7481cb355c10a80e514e106ae10a8a71020a2a4416c84b3011629f40168031035629648b78a5d0e8e0bb453c866520f23ea2176c2d9011629f40d58a5922de29743a385fb005e00ac01690cb14d21d3464791c9067a215c53041ab820a2a4410a8a71005600c40d5866f0cca29d453c958708de085c260898f12a20bb210bc5f305b21d1c10b8a5c8357085453882d9096600b401885b1134623c46bf82ed035629e2176c2d90116) (ReplayFast.packedGroup 6 0x72c56582d900ce025c14c8b670292006ca8284be829717d40a581f12505052e4138b03290205d418793711636467c59883a3168a264c1eb89e913ea2f6c47a8dd922e610b2014c88d104e11e475d848116061a9c04d8b570b8e20bc2ed8ae9239a1a840618fb506ae0da49008b1b168a07c48008175061e2e2c59883a32b724f241eb8a5512ba38bc2a082bd125e25cc1c0814b08590006413888d1606026c5ab84ed173200043db8029038611e475d84430b8e176c57491cd018648041878293050a1e1c5c94443911a209c0e184791d76120423784ed01362d5c5818b99000200a42a28a4900da1c4405780c30b2a01dc01d8ae9299e0704063803d06a227c44788d7f05464174241845f0b82110c5b34711904e37d40ba9371061e0cf45988b450746264c44d82c913e227d44788d7f11ea29fc9718b1b07b252042698ae9128a00f482e82050e2238420e1c4ed111a209c04d8b5716062e64000802909a2070c4c994cf067a030c6fa41c39052209c446809b09da2d5c5818b99000200a447089f113d227cc4788d7f17b6355c66d88cb1bea070c479c5f50b39070e44686a70ffa0cf4413809b16ae13442a28b99160601b4574803d0546116c56582310386290c2918937003a09c4475d2010b3d1ff641388570b39116e446882701362d5c01e833d0a8a1fec16484c509863bec22d801f06a625f458d84bf1362458a014c82703b607c40f4920128b62ba42ed803d06a239dc4f888f11afe2b2c3fd88ea800322344138b9916061a9c04d8b5709da000401481db03e207a4900945b15d2176c01e83511cee27c44788d7f15961ff4475c4c5098611bc241859f156e01da014c78d013620a4470848110522234413809b0f1a238423c8ebb08de2c0c5ab802924d24d2c60e937122962c6c7c180af15d200ec2ed8e77018e03444f88b671afe1704241905c805322344138b9916062d14164834d1052026c3c688e108f22d5c27688eb0e0e1dc40148993239e030ca408175061e2c6c59883a314ce25bc5c98c5d047e3b8c99e40298f1a22340368827105213b44f48c5d172608fc99e838f1786215c5b38029166123ae44688272b552386385908d0e190006413888d013613b45c986e1000223843859005201a4804062859e91c3209c3708b571052120423c8ebb11d61e8409d93c30ee22cc411f933d11e64d2c60e8b1b11c2317c5e648f3968a4efc9b748eb904e11e475d84811606019c0628df505b24dc419e8b6726de173c59589dc800322344138b9317322c0c04d8b57149213b40ed81f103d24804a2d8ae90bb6072ca6789f11c0635fc9b7880310020b142b1850f0a7223ac237848108f24174934806700ee025c22f8149128e00040fb8b1a91d7167c062900d0a6a019a470c82716060d1c23c8ebb09022e644c98e770b9e2ba45b380c3061e519c0ba83a3168a4dbc7198b3089a3173c2ed8b6725d62ba204dc827111a134404d85f111c1026e2688827111a026c470c8f309e311fc2ce8e0523e1026e446882717022384268847f00da181c2e385df0bf22d9ca8e809b11d6063c58184f129b223ec3a28b990b3e031469248fb808611fca6789e913e6355c61892ff0d66120c2b184e511e71d3c476c00b172513c641382e306a63e1c27848eb904e2ba45b38b1b0d3e0d2406889a7121e244c4b289f3063e20c439a859f015e38140848709044e23a60f78b02813701b4303888d104e177ca8e8b670bf2171c5c088e109a213b431385330b26015432c814902b623a486089471f06026a474c82715d22e045a294d913f224f458d89bb05c6356c18792ff144e07a40bbc483018e232204dc827111a2ba45b3806d21822c0c4a38b1b0d3e03444cf89a71ab6243c49a891312ca26ec4f98613063a439c18f86ad106205dc11385390212148c04d909c91c31344413888d08fe20a4465859d0be2434c98c48cb818a13c68068b9289a3223423f882900da181c26884f1113a09be0628e0504de019a44ec4f1110611fc2cf859d0bbe17c42fc9319268e4eac32c8e2924d2056c41186e30dca0c2c05683531ece464c07a44f1910622dc278847f00ca227437186e51c0a14b42cf859d0c9614ac2fc9319268e4eac021876109ca3d846d6489d88fe38a498c85f124021662268c827111a13c45c588b716061cfc23f806d09da2274031806511c207a42968b671196030c702807715d2345455b85d309061344a67925913d22e046ab92fe9197209c03288b708fe181c47081e90a5a2d9c2788b8b16061cfc2cf859d0c4e192c2e385f917025474a6789eb13d224d46ab861325fe289c34f812311952386413847f2b561c2a44ec88d08fe01b4276889d11c21c2c473c8231c0a0c3a470c82709e22e2c45b8b030e7e11fc30381f103d2019c29680c51b122d9c2cf85c70be217e40ad8b812a3a533c4f48d5725fe289c34f88cb8906031c17188c9956e02b245bc1ef0ed240c244ec88d104e46bc23f84ed11322e4a44dc3db024e415497148998dc256a4385488f8b8e0f3c2cc859b090203140019246911b13b42674861879e2182267c3cf090e133a430ce1d10c122163b0903090bf15142a0895a90bb1b843c147a3914a374c2ea8cf08c8f066c2d9458f83460d3c8ba8e7680db13b403686470b1e190c267d35f0902133a2c7c64700da13b43d184cf879e)))) (q (q (ReplayFast.packedGroup 6 0x54440e589e903e6317419983d5190904a65ab8b8b125a03e49758b6727e238b47388d5f133e1f140b8893520be0692087c829104e0b8c1a98f87017e02ec24091e90b3e14cc313894707662cc46fa81db05c22c0c1898b57170217543038b991b02043c99e92270f46374c1a889bb137226f44db8ae91ab624d47018c5d25d6184c7d986691e1e2d9c0948131144d043e17183531f0e344411481f303962ba4975950f2a3a1b8c55b832f0e4e46a205fcff9269502ee7028c8680470004446882911064c649a393ab00460b8c1a982291f0e349401480c31c0a49cc1ad91a90e96086c0f480bb26ad00a617183531f0e349411482e1128e47a401592690b3e060429593d90435008e0008829111a4eac98c882d104e026c5ab8b810baa01b430384ed004600a437281e905ce4dc403180bb80ca3dc2014cb1b27564d1c98c888316ae00a45b3951d017600ac2cf865903022e2c08a8319249d02ee5b38b1b27564d1c98c888316ae018c03093c51606011c04f84791d764dc4a6d870315d228bc8ae8b8a813f0184031859f0b3a058430294db06d202fc75d8d55022d00a65ab802900c64f14581809f0b3e16748be815b02c22ba401e80bb156e12842dc85b512f252940ca8f8c81774f145818b1b1d7602b49b880c70b6e429c2dc81db215a529493f81aa813f018c23c8ebb26e200ee37d8824805300a4015c48108f249a40338ebb2c7d00a6692859f0cb214ac9ec8e6f1b5a2adc2e290a7276a0022011c827111a2c6c000882927564d1c98c888301362d5c06180c51c0a2ba46928d4f145e2c0c5c5915d16ce057c5c94001911a209c04d8b5710520004441882b105a00a458180230076120423c809f017602bc06180c50b2a01dc5748067038200f40158b67021e44a4934814a8057209c4468ae9163603440158108821f043c7329158829720a4413939105ae34940f28b928177027c23c8ebb09022c6c5818b57222e2d9c05d937124d2076c38086fb22962ba401e915d01a22e2c85681f31f7102ee04f911722524ee4874849326ea349c3e98a62813f11e475d848116362c0c5ab85970b22480437b81f102ea4dc45989129168a4ee48008b8b1a4e4f243428e14807700ec4468827240207c4803402b924e00ac492403b904e22340148b03105a20ac44686a70176209c58d809b16ae516c2cf8ae9015e00f4068810922d6249c49281f700572f6c6ab809e8047000441588830d4e2234413809b16ae20a4171802327224ee41a98d110452100406381f30552113c22a83c524d206b490084811e2a02ec5118b8a804720a444682e3104e00040148b031056026c276802300760d4c7c38067090200aa01dc829104e2234000888322520bb45c9402385c6220c5ab806500c207c43d59481269640045749129171600f401d846f0296581401181c3103a55ec2cb859521f9070e5ab85630b0213144c28d57033a3dac43f865b27e10676208865280472ba43db880d033a1774011419d96ae2d9ca7583731a6a41720a5c7ab05c638143798d49175255ec799868b2a9d00ee01d859f0b3a1adc6a487d92a9d00a6441888d105200a4171835523de1d8c9c893b92276364a014c829111a209c0f7882b013601b42768b1b006e48040a58ebb002a2ba40ce80290902019c45080c5168a0c3c88b817507462d9c59881c32bae0f5c4ae860f207506764138829277242ec1b384811fa22e4a0a5c82703de1b8c23c814b0e1500de0f7888300ca06743718ab708f21c2c014828d27224ee44318367006e36b413d8ec8833b018403281ef11063aec4508015277201143b18d2505aa40040f3824b04422062000c6a7111a209c04d8b57105201b400081ef033a120423c88a11d762d1400a8ae9008a176c1a7883113d627a44978c5d17b6355c15e885716ce446c92c823d05c20c3c0ba957b16360e8c598911507ae37640f98381018e092c3078c790ea21d8ca0b933c847b223441388a11d7607bc70280770532091c11e81d904be2e4a11ec23d1f322e4a123d1b1280e44540f98246857b223441388a1168a2ba41a7809b008a07bc0e180af018a01dc03381c1013e0a66a208355040f081c123409f8b462234413809b16ae2ba42ed8a4900da2c6c34f80d10c1e439c242809f0b121dca0e1c1ef05c205d458d8ddb166106764468827000207bc353809b16ae38045c5819d0e16208c70292f9002a0b843fe833d15d22c6c06882a0833b223441380010297380447640bb904e215c2cc402983de1d8c01d870d017601542cf4001911a209c04d8b5709da0004014803b21a61a9c3fe882709a22c0c2cf859d24021b2436385f503e2533c385900113e2208c5c58bf52af6386c1b9402b8f52192c015403b818a3814692870b03e24804033802b8b0a14d2014c001104e2234581809b16ae11bc23c8029005602bc06180c50b2a01dc01d8ae9299e34940f480c713e240046bf8b8b20ba31b4a75402b800200a4414888d104e11e475d848108de1fcc04d804716061a9c5ab8a4900da052c57494cf007a0d444f889e913e627d44788d7f1aae336c47a900320ba143c29c8579132e26644cd8919038605d49b88b31168a0a6413887ab084a4004015819d17164cf40858e9d29d50a6652482d900ce2d9c0a48a4300a612fc1ec82328387209c23c848116062d5c0ed81f103d2) (q (ReplayFast.packedGroup 6 0x52e39a84f0805f1cd40008b9d005e2e2c0a5816d16061d0439d8b9916ae11fcaf5416d8e6a2e2c88e91db1a3e041c5cc873916ae4e8c5c9410790762334083414b80022e740178b8b0bee17ec5ab80450e821ce45818b99021b04a4b15402f800200bc5ce410793924dca06dc28d0e3d026e36f9413116a1f4c11a8a630a9e1fb2036c2090dd500be39a82cb1732008c581874716ae00a62fb84f0804707bc8d3836f1c0216546fa4001904e223404d8b5700021d243a1873d16062e645c581ef20110006446882701362d5c03680010046052c01780c51c0a0434581802902da349403d80db173100a6413888d021a2c0c01780af00da00045c0814b15d200a458d809b16ae17540118349106227a46ab907716ce27cc66d8bdb18ba27c470180450c0e2e2c08380cd02fd041e5c58ae917020c7418f810707aa07cca6c81151d2e2e648a882bb059e39bc89e918282ff209c44680291636052c574834901362d5c0008b810baa008c41889f117ea27a45ed819b005e292427680c902fe05e42a2871283373c44101417f904e22340148b1b02962ba4064802f01362d5c0008b810baa008c1a4883113d231744f88bf51afe292403684ed00de27540bc87170e260c5c2098c8508ba2eec3e34179890605fa086c02f015e2234413809b16ae00045c085d5004600a458d814b15d20d2441889f319b627a45ed89f117ea35fc4788a4900da13b401e92890386043406680c9034605e45c591ed17da120c14d817f956e1bf40e0807682f303344138b8116ae17541a4883113d2355c83b8c5d13e235fc414870f02f2066c18b8c85267905e64138b57007a088c2ea8349106227a45ed89f11afe23c40e582311e1a09dc25e81a9130615cc828402f80da223441380011702052c57480291636026c5ab85d500460d2441889e91aae41dc4f98c3119b62f6c62e89f11afe23c45248829005e069479b8fdf03562c0c01e81791716070c0bf81e5039608c478682770f9105fe5ed9309136205bc066860d02fd07960fd81f3007a29240cd84bf267a25f44338f130f6e19fc6c041c38a8214e426141ab904e07bc1b38b451b1e189c2cf848108f205d475d8b31061e0f5c1d1858e82f32234413809b16ae00045c085d5004600a458d814b15d20d2441889f319b627a45ed89f117ea35fc4788829044600f40ff8bed1c6a0dec2b381cb063e08c40bc829b08b610843f041a5805e2234413806d00022e040a58ae900522c6c04d8b570baa008c1a4883113d2355c83b8b6713ea23d44f98c3119b62f6c4f88bf51afe20a4303865b0a8618243319227034a2e2c0d58b0303fe47b4751831e835701145748b8116ae07bc1b38b4529b24f4c1c68763088e1c5c38981f30f6e092c15d843107aa22020d2cb570dbe12dc0d28b0306ce4f4c52f9114834b2d9c5748b1b04460dec0cd831f0636031c1ea85c5254a120c96b419b8e1e2e040f981fb033500be446882700da00045c0814b15d200a458d809b16ae17540118349106227a46ab907716ce27cc6188cdb13e235fc47886071bea076c0f781cb160607cc0ff81fb15962e2c01785430cc6489c0cdc4bd130641446c081318fa619fa017cdf503de2c0c5748b811492181c79b8fdf005e2d1409882c31236115a017cdf503de066c2cf848108f200ac3809269005d066e36f8b810c4e1ab46c081810e9619648598f868297209c44680291636030c0a5833d068e23a46fa414b800201b4303888d104e026c08c951d16ce030c0118b5717021754276883113d627a449a8d57144e4bfc0a580c709063bec55b83691d763e1c8f4802b015a167c0918e9482972234413809b16ae00045c085d5004620c44f48d5718ba01b4303811900522c6c4148aa3267a057c0a54119818645f42f192f3090211e465586591d760db40b28161008e07a406f8118829722344138001170201b404d8b570baa008c41889f11afe030c3038b991b02052c32d951d22fa178c2378a36829722344138001170201b40148b1b01362d5c2ea8023106227a462e8aa313e630c46ab8bdb13e2380c52487a3082a3f7c313862d03364bcc5b391c725fe150430080999e221b0a014c023111a209c04d8b5700022e042ea806d0c0e13b40148b4501322e6406d80c3290205c417081db2a3a2c0c1a682c910621e8c4f889e90c4e380c4788d570b3e123c11593f10df61c0463d40db968a2e042ea8ae929b20d3c41889f31862205430484148133223441384ed00da026c000802300522d141898b5717021754524812916060d3441889f113d227cc4fa88f11afe355c66d8c3111ea052c0af85a302e22ba4a6c803d0b760434057809901b641742628541088e143c32d8e6f02623cdc14b89171236115c25f89b10465036e237845d003e167c4be8627123e4c2406d417181860d5c2f18caa82bf2d5c5c085d50c0e2d9ca8e93f125fe1f4c2418a6282972234413809b16ae00045c085d5004613b40368029168a20a40948b03069a20c44f98c3119b627a46ab8c5d0c0e4cf491389e1197612e4642886716620f542a284bf122e04c41ab82e31fae57e40c093f082632e0457494d9007a3cdc3e841298ec6043e1aa91ee805320a4171882716ae2e042ea860708420d4c7c380bf090202ec17089471bea0ecc0ed8b310b3e189c087818100524cf4913812915d2) (ReplayFast.packedGroup 6 0x3e40d78149013e267c6ad8117110627ec4dd8d55109e1abc7ee816b0756053a015d2010c9e59042cb802a84bf18745b940b7816e3ff20a5d5a91721006e446801a806f11e4582402f8d3a00249e0887c80371cd400d810f0296006c0008b01005e2d543a08036805f00040a58b0100361cd401780c51c0a34546928b970e7600de6448b88805f00040a5802f0e6a13c42fc8ae70be2177c4088b650b8e11fc00d82e30b3e00dc0f881e9247605dca288704844f26ec4dc8d5b126a16b4670861282ef189c0008b7f05c613b402a8533128e19645a193a502b6068c35789bb1ab616a40bb85ac806f11fc2cf903100aa0c3a00dc7350036067c01b85f909e1067e061836d03de37d201bc00102962d5439a8b010e822e2436f803700af31bc38240378002052c5aa8b010e8e436c5cb401b8002052c58c873515ce00dc580801b16aa1d1c3a08b971712060436f960500ce031402b8d9f1bea11e4a34837a80af07a412f81810dbe581403380c5034a167c327815b0c0a42cc50a872f0b7202b200dc3450002291439a84ed08fe13c42ef85f10b8e2d945bf881101a238244d3891312ca2fbc18f90e703fe07dc1138b891362042c08486df12ae367c05b819f015e07a42cf80972476006c5b98917097e13bc29f40378e6a07bc01b847f09e217c445b87091046381402b86f7245a48ec0b28658806f052c0008ae7008a00dc13dce0104bf11e4125cebb08d900de000814b16aa00bc0f78b190e6a13b45c495db0e720cf41b38b971686088411e8175165e0f5c6068b6504964e9401b82d88497000458c8b551712576c19e8367168607bc5cb8221047a05d459783d7181a2d941068b7f0496189c88b424b8002576c1b38b4303de2e5c110823d02ea2cbc58c83d7067a09ec7c482bb049607cc18d825f12b909ee597836716860cf458c897312e238bc4fd82631bb245dc5b280c70f1a17749858d4e841b00045a18b97044208f40ba8b2f16321a9c1068f6f12e2097e4fd8f5122ed08f60628e05180108862408408841b3eac7c7414b8296080e88e802306de073c34d962c82db44741ba8d0d008a3c9c01195472c55052e017873509da052c2e385f70be617840b68c3703ca56ec0ee820303822bd2101cc8d01d20dac8d68c4f0cca28445048d5b0b5216b424180c7156e474403b8c81086e251a0eec6df0f6e08343968f99096e01840ee41c196921d1c5b1416d829617cc2fb802f02da3b9c0e088a315f20b2c0e5416d829617ec2f985f7005e00040b680e904be0794add8221047a080a110d5bb0dbe07945798aff190e088211ec6df004a17ec2f085f30bee321c11e874729a22d2211ecae516c62dc411e8b1684bf00942fb88b5038217ec2f085f30bee1cd41658a5304be2be45688af515ee08f4576425f846a072c123874115b237f411e8b0a848f2b845b68b13047b18ac4fc41c1966a091c578416d829617ec2f085f30bee00bc00084ed02da070411e8b35048f1d041658b3c847b171c2fb85f30bc217ec0e08735059608d40e58665047a225c6ad8a0910da51b43db81b110b908f6165835905c646b48dc80d30449072e0e58b4c846b2d243a08b5e844b0d6417182cb2372031c33285ad1ab62824680907507aa0474727821b055e0e820e0caf115f22b4457a82cb197e2bec57695152bdd05b643185fb0bc217cc2fb873503ca236c529816d15e22b445768cbf15e905b639a85f70bc256ec2f9886311b6294c0b681c084072cd43a38b4083831b7c382870708f207a47dc872f0fea3ad20b6c7350bee56ec0b685fb0e6a17dc2f9886311b6294c7a095bb0dbe178424084790b2a1c0c0ba81c10e8e4c420b6c5f310c6236c41e86df1b3e590418282f70b3e352c917414b8e6a13c40a581b701d2185c39a95b510820cf441d8883005e00040b695bb090211e436f8d2b06e23aec220844b0382080c5788aed07c6089430c87b5204a0a4c14381f3061e076403b42258dbe08ca101c73510821b7c220844b1a5606dc07486172b6a0cf441d888300021d1c9148b41162e080c08e82250c3208ce88d8f98844b2c5c76b9025141e089447a8f8883832b645798b5316162cd416483e30382080e0ba80c500ee3e6403386191ef651e20e0cb35023a3e244b98c2b1c5e376c5a4414b8e6a210441d8883005e052c0b68479038256ec695837106d63aec46d81e5040608845f58b50844300943a3857315e22b4457b8aed0346175c31586b5138623d49ea8f6f0239080e012888315ca2dc45a08b17285627e48768b6283cb2d3457c874716f907060a582cb03822d3457c81cb8e822de20e0c14b02da11e439a884106e234ac16589c90f0220ec4678481067a220c0e086e11c0a1bec0ba880903ca38bc0e594a9018e426ca148d5f0fe107964b98dce83831cd441d8883119e2724695884106e23aec1658781067a0e64062859b02ca19140ad81e9015a031c0e58a09038248fc6418b6c83831cd4420833d1a560dc40e58a091076220c0e0896319b6080c0f294cb1ac62bc20f2c74103fe2d2c0d58b3483831cd46958841067a12dc0e041cb925238bc0e581e504072b4c5858b091fca2bb20f2c31f244258d20e5d23f063a2c4a0e0c11d29525134a998741162506ae5518e31198d05b639a884102da06962ce8d8902ff38141c3416d8e6a56ec6cf83050b39))) (q (q (ReplayFast.packedGroup 6 0x14cc385870d0dc61b9470292f91f4e0b8418783530b8e2d0c9d5936b0346032c2968b6510220522065c5c70dca1b8c30280eb015a048c1c5833b0436020423492b10cb62452049c09f05c600ec27684cf000200ac5c4801b03e207bc0f4920101962d5405d859d0b8e03ec1ab85e319962d94408805513161edc04986e32a1e52f207dc5c716aa2dfc0f78b0103d207c417183130c4e2e245738605190e1b8c37c86f501d602b48dc815b06a6019c5a1852b012a2e5c41088d9019e11a40ce92b11c260cec438919c819f02043ec93fc8197027c05d81f1240200040f781e9007614b44088b6509662dfc580809f05c6189c27684cf173a020c5b9802b1712291400d859d0b8e17e442f8ae7008605dc44e80fb03f207f40658a27133e356c4fd89bb1e6e1ab4357850f034606645a184bf128e265c20c83a30aee1e4442740cb800200ac5c4801b148a13b406780cb0922256c5c887b710b903ee000859d0bf22b9c2e381db01062dcc0158b89003613b408980c7038e293c2418ab7044e02b4357812301fa03ec309822f12a226ba0e3c01b09da267c4d1893517ea184c38b812309062322089c00101062dcc0158b89003613b4513910f1346356c2418bf513761c5435687b70ac6139437a8092813f00ec000808316e600ac5c48b19013e2d540898b0103fe071c0f881e9240214b45bf8b6503ea16742fc8ae7068a500a0fac00116ca006c27680c300ee2b9c5418ab701a2120c88741c78002064c00084ed28a21c2c3848055061e3aec2b8859c82271da445b81ef0e120154473409f80022c6401d84ed099e020c5b9802b171212cc04f85a302262c040cf81ef038e18146c486590a66084438541e180ca48ca0e3c001240255b45c84113891a45748f68ae71396030c48791c711e62dfa04fc4b300022c6401d84ed00562e24522801b16ca4bac573811303c22c041a281ff007a027c37081f503b642b411780cd019225246108bdb23da38d40cd87b70dfa1e2c12981c683eb1b84385900b0e11078600081ef06ce37d40c9c0c51c0a05f60be870a8227000401d8b6525d62b9c2598b1916860d0408980630c9614cc5bf8b910002020c5b9802b171213b43708f990f061c2c0f78b010ee207fc3e681ab173d044e0008b4300764bac5738b190c4e13b42678b9d17221b84a6a920100ce2dfc062811303de1c240ba8763165e2e5c1d486d8822700ec0008b9129aa4bac2599201151e2dfc3708ae71686189c276802b17122c0404a8b97096e1e5444c403b8002120423c85971d7600ec0b2830f00ce015414294510002020c2ac8b90816f12341eb8c0d27922b9c0cf8b00807711e475d803a810700040158b8909da00940418b9f111a2e7405b86390c8a48ec3208b7f03e207840c9862504be07d469280550226145450f82f283eb07c400d800120621c348d481e716aa11e42c8945303ea4c2c5b2425fa5aa3cea0f0c025173e1ee47d58b968327196c44680b7000200945cf8639267600ac5c4801b09da219c5048e2b0e26120c55b819303c102de000802b010613b405b81e19722070e370814ba5aa43d205bc61d220e0c3404bc6e11f3100ae015874d005613b404b86db016e2adc75d40ef83c232ba04bc4ed099e00045b2814b15ce025c0158b9d0e9e1d443a58b550c0a2c046448b1901de0b3c95d8f311dcd03be1a280d1007a171c00d800109da02bc2c9810922d624ac49281f71afe355c0e18e09090a196c077825e859f32240a5809700561d3c30287510002171c1678df508da0dec1728ebb1e623c1423c86390b3d0b3e0f8870111d5052e04b85fb0bc617d42fc888d000200ac3a88b010e962e5c6448b190dbe052c5a182cf018631bc2cf42cf8dbe00045ce8b5516fe20445b286272232270c25b88f51a3a2cba0a5c001018613b4a3b83691bea1bfc0a542c385c6332a15ec36d25dd02de05b8824853301dc2cd41dd80ee02b20bed00d172103be000834501a204248b5892503f6355c7048a430c1e24140034097800203bc015874f16aa1d4458081dd15ce00f48e7874b0dbe006c2768c8921da2c645b2834501a20a6405780c5021245ac495892503e607ec0fb8d7f17b6355c0e18bef1c12121476d817d0cb62044241800724b22adc04b890500ca07c4a3c860f10a62dca14cccab0b3616741bd852f08f21c04a3441dd8dbe0aa435040ef8e9a00aa024d327036e4db2015c88d005613b436f82cb0046015c3c68029008e0a6c15e85c70be617ec41284b72b12322475d811d0e5e11e424196410e12396417b82ff1476167c91780ef01d21f74024966f0f1503be441802900460b2c00d84ed10c63e4c0ee80ef053228245058d5b1c0616a440094bb16b90af601586df10820aa64128ebb05f22ee214dc5ef0bc243b214cc0e92656219a14bc5cd15c50a365db8b62835f2b6c59b8df11691053e7a08b7d169a2b1c56f8b3b15f200f43df4149844e1aba05bc6e7013f00045c8402b911a00045ce86df00ae1e34015882500022d0c36f84ed05ca3aec5978ab708f2129424196410e122d9417b82ff1956167c2e38627240220449d285a913de45da015c6df00ae1e340008b9d148a13b42108f45104a0b9475d82e30efa42cc5978ab708f22d540238b65090659043848e5905ee0bfc655859f0b8e189c015853316fe204405b86590b52) (ReplayFast.packedGroup 6 0x3ac8dc40838356000202bc077262a46ca01ac47f09ce13ac2a7892123e1006e00d831303362234000802b03560114a1e8001006a223402b804900360c4c0cd802b008a58ac5688afb1e822bc45798aff01062bd48228c0d13760f8c0748025036e2bdc7238af88107006c01a802b062600040cd80452c562bfc579805715e22b44446804909da17840418af9036e039a041c4ed0ae6068c2eb81a5102a020c35986271bba2bda0d2c9c311ea3dbc0f58afc81fb3adc8d080af28ae426a02bc00106d6493401a801b0626066c446802b09da3434022962b16062be402b85e122b6039e0e38afc80af2bfc5798afb15a22bd424692991db603a44d188b917ea07d428440358002370c00d819b111a0004015803500531d7c3668029008a04345688b0315f62bc457a8af915e6228c65f81a30b9a03a48b8802515ed00d6000801b00561d7c64a85e106263bccaf882a880370c4c0cd888d000200ac11180e70036370c3af80292256178464a81a505521bec4118e051b8a391475b401b81ce066c44680010056006c27680fd006a2ba45a28b8b068a07fc02b8b6701a2457418f8b5712c217dc5fa8e3522b6397a02bc3130bc21a640e3403581fa039c11183130336000401584ed006a1b840d88b29225612dc2f092c32b520aa40628df4806b03f4000802b09da015c01a41c78dc206c43c1882528d623dc6dd855d0b81015e2f086e10362562496184b700c247f201ac1c701fa088c0cd8001005613b402b8b8715c22d7c3708035249a2d3c5bc84b703862db483b862b1cd2451202bc1c701fa0004015801b09da07d446888b901d21b840d887830f6e3d5425b80570f4e02e47c941f599ca0dac37081b1096e56a46fa85950e15071e07e819b111a00040158883009207d40e3889f110e03a40db869916f22b7c5ae8f7f22ba2d320fac001111a0124441819b0056006c5748b8b03fe33942e385e10bee53ac7f38b6681fb066c44680010056006c12680fd110601240fa8ae917160d140ff8e35139a259418f80d119462d9a0facfc7038f01244418a17170e3dfc672924d16a617848ae8df881fb2e3c4468b93000203f4073819b15c62cfc0ff801b049a38d44e68965068a0c7c06880c7139630c40e3884716c2493460d81ab16f6196c7f68b50838f006c1268e351c56277492681ab1a2d03f60158b8481cf00ac07e8b85003600ac44680fd01ce00042108049049a066c1898f2303fe38d44e589cd121e25947618bed063e331c08e83e107be031c07481b70356071c1c282e50bc24c2c41241c79c6a38ac4ee89cd12a207fc1898f23059238446ff8c09100a144c13e85390032071c6c08b56838f273447a90c715c506ae3b2802881cf00ac000888d03360c4c111842101fa3c8c366875f0052039c2f08c951392069415480e909021bec84d8e0507c605d406395b70639039e000802b111a066c189822308421d7c01486cd01fa3c8c00d842703561b8c37280e701d210d41f181c7198e38bc5bd8a092461071e18981ff244a2b8465f8b5e81cf108411181c7291607343ec864901cd073645a8c0f1d8a154495341c7916a00941898f230842088c08e8a8707ae039c872807d12c23b145fa87b71c6a03ec5b0902b048d06ae000802b044610843af802909da06ac45a8b21156e531a0d5c00101d20f8c111802b0626066c07e8f2321ca1dd44b040fd800200ac07e86e103621d7c02b40fd80021084446804903360c4c791802b003613b437081b10f062ca43c487b701fa2ba45c58b9916ae07fc71a803d039903f6129842104460c4c25b811d01fa0b241d491b4833705f40004193833a21cc43a856082fb17ec1b886a082f3173444b41779d0e47e20a4c8f70835044e5a5865d169903f65c38b1715fe2fdc90a40fba8722d72065c1b70dae22b4460802f1cb65232064cf73183502de6118ca10cae366a046c7690cae3284046409381863b3c42a82bc810715cc9eb403b83fe06aa000c00100562e2401d80931632020c7c58b5528b62b9c05b8b0122ba2d9488b85dd1c0a032a05bc001005600ec0498b1901063e2c5aa8b8903de03242cf8df5222e120419e836716ca05d45a180b7165d0326015803b0002024c0418e0501922d942ee80cb98ce531a064ce05018a07bc000945b15ce2c647c58b551712006c24680d10ba23b6c88789a703e62594064848100ce11e403b88a11d76076412e828504c60c22064ce05018a00040be40838002024c58c803b00562e2404181ef03d22c040ff80c916aa11fc84781f50b3d032600080931632020c0f78b0100562e2401d81ff01962b9c1a281db148a006c276803d172242b411786e1019a03244a48c2117b647b471a819b0f6e05e419687828197006c0009525239a2d542e385e316ca204492740838002024c58c803b00562e24065847f090211e45aa8ebb0106030c6fa937102ea0cf45a18b2f016e422c5b2408380022b9c06584791d76000423f8b550902020c27684cf173a3e3c5bf8093163203ec07e8b97022603147028f991721044e187937102ea0e8c5a186d9165d03f60008b7f173a1fcc11e93712756083207dc0cb08f23aeca3740cb800200ec0c9859e813f02ec2cf4093990e0004a28403b89da133c0008083005600ec04f8093019640d490040cba9022b9c17181650c4e2dcc5bf81e10cb2)) (q (ReplayFast.packedGroup 6 0x20dc2f08b5b2a0e1b7c0b691ad16de3e6425b83c7018a047420e8b0f0faa47441f584831b8d09260198b3906d62102101d6410e0a13ac1018db70f69080e38284eb09ce1e7c8374033806606ac5a54033896605f4022820300660dbc34d962a8067032401980e9116a2dc41018b6d036e2dac0be8add15ee0c0c41a82491f9e2c3a124c34b007a0b2439c81ff049208c2181c17d15ba2bdc01e80c9006603a445a8b7104062db439c81b716d622b45ba8323161e45740ff8b5b24460c0c08e4323992e076c1248d52840700cc07481b716d605f456e85d70966011406488b516e215cc21086df0e9a368c57b803d069630d41b2892b10e616ec14d80c7129a1f5201bc6e10ece009c0d880370e09042e3db9148806705f41018af700662dd4064888314622b741a5810b119a2dc4164832316da1cec3dc832d219221a4433832911e2252c4ba89dd218e594c402907f0f1e109429e432995ba080c57b80c90842010c085832306822d2c01e88cd16e22db43dc8883065a21a41ea834b06521cecae78e1086831d942fb847f006a13ac36591a0865b032444184210066080c57b8add0696042c4668b7106460ca45b687b90e760b245ba8a311412282c507894b1c56380c47a909f2ca641fc863878f08e6250c06488cd16e200741ac8d531a162d2a194cb0f09b653fa191c10b0be61d3436f823316dd042e01988630842032446d82cb15ba1084064803310c6236c3af8b6b0346080c57b834b16ea042c58785a716b6325419188231d760bdc989410b96da2bdc431882906b234ac1718c95235a46e42e38dfd16b63e4c063803d091a042c6b68924806700cc3b381ef2b922dba019c0c911061084141949b11862dac1948b5b1a02283c47a882900662bdc9298add2b461942194c283023a032446188c1105200cc4418c7115ee0c5c5a58329049a05f462c4329a7962daa18bc3cf20d5032619480c901d20cb418b8b6d06820e541c24341862e2db41c58add065a03241948b7506822dc43af883d06de2bdc1d58b5b0b4e45746ea8b4a87570d045b8875f1fd10d0606480e906522ce45ba888b062e2db4196838b15ba0d041f187b910d228247178bed072a2bda18bc38b15ba0cb406480e906522ce44c68c4116b632fc18b438ba032501419683130d450e163878b3915ee0cfc4148033112a0c64141811c865b2c3c1968b6d0e9a294a196c0c901d22c3cb0e8af710520cb45ba80331efe2d2c1948b39112a1ee41c2811d27962dac4e38b6e870b0cb42e18b74865b2c3c6778b0f27b603247bf8359196e28eca8383178be62daa064c0c916dd0646205887b0abe574c9378191031a3a32064c1b706521b8419781b101923a64163832d27c221dc0c8894c858f2f946b3831681930cbc0d886e1161e0b1c0bd87e51cde0322197c6e10e9a0cbc74842c796b606dc5b58329167232b45ba88a316da0b1c6b3887910fa2dc43f1802f081e04741d492cf1f3a2b74a028af6858f06c45b68b5b036e2dac1948b39195a2dd445186e10cb60cb43db87cd16e23dfc5a585c90e7212342b98d9917b20b2416389b7130a3f74949432d90f621943c143299e4e2bdc19481b716d60cb45a5896716da1d041c28b6f0dc206c434c8b5b0b9212341c38b0f03fe0e2c93887830aae1a721c5c65b0f6e26fa1c3c6991cda06dc2008d94870b0ca4a718b6e86671d34646432f9d063542196d69306530ca46e18b708653259c5b68f2715ee3dfc5a58f9b15ba0dac672924d1926171c5b58b5b1f2612347578f568647352c5b7431987d653fa186c57306190c5e7408879029221f2186cf1f1c990be6172914c85e7020403e869c85db3a446a883fb2712155c2ad84e085ab1ee481642cf8d9e1b4494342a9aae2120485d427d868a2fb2131c935133d09761ba88e4848322d49ed423d95ba197456f402180423532113cb0b15b22d245a692cf166908964608359065223140c282411979007e22e85110eee007a0bcc179112e172456c42118bc232444fe898c83f3218c063843b0cb6565a0e3d0912135066e828898109a502862ad920881072b5c56f8ad315c200ec56e402ba25e451200dc8890cca357c9a8924e8003066c041801b111a000401580a115a62c6c5898b0b038e1b346e18b111612085c2eb81a303f200949ca8b0f0bc245c458641f98d9a370c10b8b110ebe03a40fc8b0d041b178464a82a90dc22c520fccd5f22e20f544048b0f0f322c520e3c01b014200ac0cd8083008a00044468b1b2c562bb45858b1315a613b458b81f901d2221c0e38b0d0ba24a646d292851622196ca1f8b0e838f006c01580a116262c5c000819b15a6223458d808316160114b158aed03f213b42f081c7162907e601281b7161e2c4481c862b03d72c347e185e122b62c22050d213014105260a487e30339064eb24894c814300041ac80010d360c8c01580bd099a46e4a0d80a10df64e0a050c001099a07e42f990290056020c000819b03d607e426686e1017a46e4a0d859f0c4e486c91d86f114a613b444684ad01a6028420e816700ce14ac0c98b51170a294c44191b901a6031c2e3820d0421064e45c8193243a0ccc1d082af2be9084612685f30b8e03a47c99187100e2e3a106ca531106314445a80e916c2089459f41f9908207d61918fa7099907ae2f0835923b6069619180e7817a) (ReplayFast.packedGroup 6 0x3ee179888081e701f420795f480bf1b8c231870480530b9c70b402185ca0ecc25b8e05279d00763a680b91e7a1bd425b400587f6001432d94e31f264b5412f86e1072e3054a63400581e600cc00e862b108a472c00289dd12e60d840a482c700523e4c45a828d05920f2c32d817d004208f442581ab069610ac0f283d5227a37fa010c149058e0d840798845003a472c0be823d069600cc3158a350cda19c4318862f000a25cc0148f93116a0a3416483cb0f2221341fd841908561b8425f83d900bd007600289bb06c200a40798f93116a0a3400e832f083500761b083cb000a27fc079803313ba26b44b98149058e00a47c988b5051a0b2451a8b5d003a06ac08981e5000205f430a823d02460d2c86385d10042213c8bb8dff0746047412682e5256601463708e3c804303cc019866d0ce200144b9836102920b1c0148f93116a0a3416483cb0cb61e4442483fb08f61064215843307be24cc25f82a507c20f640958020803b1e3c0d581130ade119a002c02901e63e4c45a828d02920b1c01983610cb638bc1fd801d0cba19c451a83df07c203ec3aa87b711020f5400283a9075a0ebc0ab811d084a4b04912850d064257f411e4005805203cc7c988b5051a0d840a482c700660fec32d80fb0f6e22041ea83830dc20f7c0d8878309da0074336867107c21ef425f89390eaa197451a83cb08220014028812512e21a541004125926a1854092805e800b1044164842504561e3c00244118592013c3c8800504550e0e0798f9307f61b840a4865b07be06c407d87b70f0a094c44083d5006600743368671005222d414683e10f7a12fc49c87550cba28d41b082c705920f2c305862f0c6210941d6822b12e224bc1c1805e845710ac217834b016103ee00e865b01e63e4c0a483fb07be06c4019865d0dc238ac01488b504562ca407d43df8dc21d343ee92fd09ae326473e8e0f23d61e0c52d878b24aa47dc93b821884570a34163873b03ca074c1f0420182fa08f200ec443005203cc7c988b5051a05241fd843b0fba53a47ca87b700662d7432f8663108a472c715894b06c20b1c16483cb08220eb40ab8423258207fc10083df0456007449b852288230b2421b8a570821110e1fd80f31f2610ec3f287e3001200a445a828d02923e54439884523962d7471782c706c20f2c2a992c10d26055c56d84371fa910ee01480f31f2622d4146836102920b1c42291cb0cb622041ea8b5d086e494c208443792ee30c420dc1ab02fa1fbc5a4428d851a2df2101c47f0bee080a209c159028505260a487670606043c9ad44098dc206c4383415787460ea420e811d0816340c0ab894c829303cc7c9802707f503ce0148845004a236c16580f30052211401288db0eda0c0c0a4935a81e703cc08e8149258200941b080e9075200a442288db0cb60b1c16580b9266a3e7c761895d1c5e24bc4b98ee50246373c32d94ef0f3604ea0a4d51507f503ce0128029108a236c1fd80130cb652d43e7806529be1de2014c65b01e605241fd8d671f2600a408e883b0bee1022014c3fb0292196c6b380e901e60d84422837d14a64b0420987b70f9637a499a8a091c5e20ec76185fb0051104e0a484131d7e0b1a209c1490cb60fec6b392c106c20ea407480f30796104c99a8a55057606c440c441386fa1b9c8578a93155e1eca1f0cb79065e2d7a163caf9065e2bd20a4c65b07f605241638e911f250b1e0a483fb08260f820a4c3fb0826106c1fd8149065e0a3420980f30796211432d82c71bee44020a4c361082604741d480f30796196c5be843701d221f443c8e910fca05245bc92c11f3a37dc57c44378826218c20dc0171f250f8696a8f5d07c2210a00bd2d5002d104e079865b082620ec1fd94b520c22fc42c889da8827196c7c9887d10f2103c01787e307f72dec1978b6087c31b8400b865b1f2621e4ad487e320d90cbe332865d01d2009401940f38cb60f841978f9301d219941fd80f30f1a2d843a680b9072f0e5c6a540f3851a03a4332874d16be1ee414680e90cca1cd41b083cb108a329c3b38b4901e62bd44f18db9082305f456d43fb865e03a41f086651f26196c3a9876b017210245b0432f87c2196c01280330cba564c1b083e107f60094019865d0cb62d841978767108a13741638b6087f70094019865d0cb621f443c840f1ca200ba1f0c3fb07c1102600994b520c21f3c3cd826129be0e5c3c3894114a24d821fdc65b0e9a0fec7c98b7b1a9606c41cb43fb8cb621f443c840f005e1f8c5bd43e18cb60f847c9874d01710f863a68b7916ba009432d870f035605f43b38b4d047a2be48ae92c1058e2dea1e5c8450cb60f2c1f083611dce52744518d6716f50f861e58883189e0f2c1f08845295d0f861e5865b29c62d841e5865b29c6009472e80328797209c40840f381e6378c57943ab86d21c721c5d1eb095615743c1438589423bba1bcc6571a25021e23f80871c510d064418d9d275502264148a8301122e9a196d55b1edd0ca61e58b6e838f46840e38eb686070de46b5424986d63cfc3b395c1008a551c80895da81933ecc73190b480672dbc73f80c900662ce446788b904921d34419817d15ba3e9c074876716e2220c08e83030633321c587430395ee0d1418c4249819200cc59c88c5119e22e44688ca716962dac5ba80e9110628f456e85d70492))))) (q (q (q (ReplayFast.packedGroup 6 0xdd40c3437782fa2b4c6388b0d0b9a1a9c96088c1162e2c4c1b08b090682068c0e7830d16150d864628fa316290d065848217039a06dc4458b1c851714143738de10b3e2b3c23094a70011021e2fc808682ef12041f6408f91064eac0479499068205dc3528b9082ef05dca438b9082ef3b3c142828b06f2195c1b0802506ee3a7c5c887cd02ee485c2358dae86ef0674a488bfc86c3466c8c041898e9640043e9818886471014458432195ba2c941a4949f07d645943ae431d816a4be2181c56d0d56136421643018fca39ba038cb3d170e06dc5bc817d15c201c445685c3195a3dfc1268b4f060220544dd89bd1c5e380c2478afb18e258743f84301915a189c180885880e306dc5bc802516da2e2c31581b716f22e2c03885c70bae2d3c7e084f080e306dc5bc81a3170e01c435786b5102a196c00285631a422d3c2f08c1b19da420c8f886e5283501c65c389bb137a252c7558e03170a06dc5bc86e103622ca4aee8b4f15f615cc03841ed8ec211fc2f8858705ce13ac0f6804285cf17c49008ccc858b27cc61889e918ba10a215fc3530b0a16049578ad48567120423c847f004a06c4370882507162672152c5f30c72561c41f8c670711097eb2d8ac2847b2a9c853929f2cca59bc1ce421f8d0659b210ec21d043e522415b856a84574a2c73742138fce1fa495f80090e5228fc58385c4840306742538b270b89064645a819117c9078e59d949d20e905760ae81be82130c746e58108839b012c4618c25088a012a09cc139073505263db8d71049902c60a480b083771f040fd902482a325b45e58e3b0eb259c20a4c47d1275041e58f8fbc81fb1734019838f080e33cc50682c5057e30c40a840738aea014c4cd40558bee3bc2025c0fd020e4fd408380fd0be61d34695810701fa1b345cc914f16ce01cc5ab8ae90ba201545a2874d02922c0c61a8a0b00921b7c02594ed247a216c2204149a29e2d9c0398b5715d2174408380fd0be6323c02a86cd00921b7c3a6804b1742078c1b18b1b29da034461c885b16e9041e0258055020e53b4039914f171653ac07e8b5702922e82083c073229e2e2ca7580fd00aa012c5d08b57020e4f7c0a4c6cd1732012476c41019ab6341a07ec055229e012c07e91a30202041e175943a820301cc8a78101171653ac025805501fa468c5b38b5717021724a4e810717424f7c6e380c7021e0d6417191ad2371040602a80fd29b2012c8a791a316ce01cc5ab8b810b92527499b8b4517421b7c5ef811d20ea283461886b30596360207ec10701fa0a2458d40fd809601545a28ba107c6012c02a949d020e2e048a78b6700e62d5c5d08d7311b60b2c6af8b8a80ab453c039804b00aa2e2c9268107025640dc77b88cf16362c0c41e8377284d01563a695b50e9a30dc8a78b6700e62d5c5c085c902022c0c02a8b1b0e9a012c07e803317422e649958747147a2ba483b80d113463b446bf87b71ef24b5a080c74d02d901561af874d10821b7c5c980551b4e3d742cf80c5201901562c885931eba015420e40fd81fa041c0a48b8b0dbe04045c98bdf0b19040607e810702da2c6c0a48b8b01fa041c51e8ae91702453c5b3804b17422c0c1a2836b004246b49f2810123a1052607e8107147a453c039804b025640dc77b9436825727145cc4107a29e01cc025875f0e9a544c5cc40fda4fa56d206ecd89258502567f486b90d061a1c0e380092cde084c0ec407380961d940398c8b0bd6025406e88db08fe47c42ce92c70dc61b94a0d8c1a81bb01cc3b28e3906b201cc3b2804b0bd6025406e810680e717dc54b95a3009601cc2fb80958eca06ec66c8ca680e7012c67b91a2809700940db809501fa0524039812b116a22e45cc95a300950526313906a81fb03f404a85eb09e101ce07e809500e60d6471c4073812a01cc0a480fd0bee1dbc021803483930b848dc4149812a052407e88d70c062e4c01286e70fba1cb4395849d0932149c0abc2af107105260ab88b9116a052407e8095036e2e040128ae929b2127ca8e8b67039e17dc0218d2b16360acc2b18c4482af0ec404a4149910604ae07e8c3d012904961c394e28227072410d40fd8eca025604a8f1b0226025445a812501fa4de464e941312f210e479a40fd81fa025445a8b8b107a31441bb9436824b044c0db80fd012a049409584272ba63a3c0e6412b812a22d46b94125836e1f4c9bc82f30399044e0db8b8116ae03f45b385c9004a547404a88b50e6a1db43a98b0317164fc4a75924f134e256c0f981ff12261edc58d805d168a0d6461480c7022635bc5744113807a16ea07ec0951d1e025445a81b7181e42a443d91971cdd026e45a8c9c812b05f404d8b03036e2ba40928b4529b2044c1a581b717022d5c2eb8b990e8e360401280331716025481c862716ce03f48d0892b08de513a092cae91732026c5818b57036e2e04012803302262e2c81c8b670d322e4a089c74d0136011c5818b57036e2e040128c8d05962d145cc817d15d2175c191829b17f5026e04d8e01004a31c45b381b72a3a2e045ab876706062ba42eb825d0225026e0128c7116ce06dca8e8b8116ae1d9c1818ae90bae097423c809b02274fc46ad89bb02260e5204dcc710ece0c0c36f809a822706dc5c080250066220c45a8e471731026e0128b6704ba1d9c0db809b1f722e6428b820f1311) (q (ReplayFast.packedGroup 6 0xc74190817300a227c20b9cb4b00662dcc3a1837880a323c411b8b0f06ca1c3c1488b3906420d84164831d169600cc5b9874311221a9c4f489f518ba23d4864817307aa526c17582050f6e2dbc2b58050840b0a440198b730d4e2ce418e8b4b112208dc190874306c20b241b2870f11e227a462e89f511ea43240b983e71c062c3c67a856909a62514102803d06522b720b9d01510d6152c2188173097e134c49c894528c50d961908291167200cc5b98891063a2db43dc838713e227a462e886717ea0d944344387969600cc5b9874311220de64138831111e2dd21b2c32116da1ee41b0803316e60c745a5829116720f9c1f286a71c0633d42b483730b610d8618e8b4b00662dcc1908743046e2c3c1488b3911222bdc087832905c20d543a88add018a2db42ed8e77142627c4a4d8bf51a1e54045ad83418bba4962194c5f506ae1a8211bc03316e6209c18e8b4b00662dcc190874305222ce41a188910d4e2dd48668e8915ba39dc4f48b6f0f3a25ac11b432196e2070c4638b74863b00cc5b98827219a3e2a130c4130741082e4138b7480d3099c1308069001213dc4c8820a862f0fdc87c431591a616042c2800924d2529420182d10d890c360198b730e921cfc5a5817916d9087e1fa821e834f05bc0d342bd917e40f48f38ec90fce0022148c03316e6209c1948b74846f2f6c62e803316e644dc190421f990233fc0a18bd0842f030c94183c5057908366528298820b06d42fa82371cae49a4a7e8105008d016e0198b73069a0d0c1a78af7161e016c56e41bd8ed207bc18e92370379080e3b48cd283af2dd40e1c033104e2dca0bcc0cb08fe380207ec39d2cde09b2065c74f0dbe1df441240ab8dbe3d140cf925e81532094440878507261e143c1953f03ae1ffc23c80a90b89022e75d8e3c80b32a1c065402f83862c7407e8b1b005e0d04444924d162100be0be8179005e07ac5858ad300b22c342e88b13091a2bb43a0803d01162c5c3af86cd186e2c449608b091e82068c6b689b7124a261435780ab143a4172045c17d02f200bc07e81c303d62c2c5698059161a174458e8b1b16264a1494c8033162217cc930927d054a446c70284410522496202cc02f03862c7407e8b1b162605e4576817d0bc208343af8b17070e1ee47d384b700b22c247a08ee32046202416491ba80b300bc58a81b10bc208347d380fd16361d7c58b838702fa05e40e181eb038e189c5858b1d16262b4c1b5924d01162c4491d805883d7010c3b285f708fe00d4273849725f6381484141c3805e05f40bc8043036e070c58587650bee11fc92e80352026286c29591a0838703f458d81b716220094587862b005e2c4c0bc8aed02fa2b4c01e87410bae070c3af88b51fd22c34960848d238e267c4d189351afe18445fc801f20b9070e0bc8aed005e2c4c58d81b716220094587862b02fa2b4c58b903903d503f60178b1302fa05e45768ad3108a23040e68b1716220c5c58580fd004a2c3c81c8b0d079e071a07ec845039a2c440be8ad31616175c4608b17163a224c0178b1301fa071c58692c11b4903f642281cd1622230458b8b1d112600bc589817d15a6189c3218059a24a201a017c74d0596070c02c802f00fe05f410185e101fa2c4460b868722d2446c75d86df0882162c0c18f9924b246fc6f785972c8103f616580fd0d4e0d92101cc9500b1070e165817d093e016207ec37700b301640e68f5f0be62c5c1c3912306f1016618687f306ca0164017840511724ba202cc30d0fe601641b0836480b30c343f980590406211458e8b11161a00bc03e817915da05f45698a210e9a1b7c6538b0b0e8e15cc58a836b1f3246b472991d104320b9412f8e7d03861edc07e405980b22c5c46087531636085c58a40599622224c58e802f0682220c1dc9270805f0b2c58b821f11060d041c38b1b039a0c545888893163a00bc02c8cfd0aae156c2708b14870f221c44f8b1d036e2c4218ac21f06820b2c58b8b1b039a465458888931639087e10f83151616087c1b082cb162e087c1bb8b0d249a4b04588857302fa2b4c2eb836b02f22bb43a3803d14421d3436f91ad191a1cbc58e8483098626146bf8eab18ba19d44de89dd19763f642d5428b9ff60a2a1bbc36b1921087e165817902fa0ddc2f98379182e087c3a686df191e0024859911b08823e6422591bf1eee01da1bcccf716162c5c3a6817d15a62c342e881b7163a05e45768b0906f22c3c53d8383986a282a1bcc5f310824984a24938a86ef0b2c1b2c74d04062c6c437824d162e074c584817d15a62c440bc8aed06ee2c2a101cb1102f205f47a08b09162e010c5768ad3108a1d3436f8203161600f42eb857306ca1edc1bbc7f71749085e3738b111106085c4448ea5163905e60118178861b0b2c58b417982f22c440c3c5f31a3105e65898179061a0dd477b818700aa2c5c5868b0b06ee0d861b08b1a86ef18ac94c837900650c360e7817d15a60ddc58685cd0d4e4b0458481a306822c4c585838311820c3458b438386ee2c345898b0b02fa01140bc8b1b0c5600cc0128b1d25322c5c3b6962886ef05e4313817d039e071a0bccef302fa2b4c0bc8b0903460d0435392c1161a173435789bb1ab6073c44b417986ee2c6c353817d15a60dd477b818700aa2c5c9608b0d161605e444f8e691fd90de60128b1c830f) (ReplayFast.packedGroup 6 0x1b8c5eb4167812a003c0518e7f29ea51b43668004822305f457140f3818a38141cc40a3ac864d0c05182f10bc239fc079941b0b360444030816729810446079941b006e531403340f381460bc40ee40a38bc202549a180a328a6042c882409585ca04442f980f3012a000c33590c481e71e3436f874d08810256007802f022206dc0748023051e49347a082831ebe012473f85f3038251b45048a071c5e24d40bc82910c4e025411c86df0e9a319c0798fb8812b04447af85f3036e003c011828f1cfe319c36f874d053259d404a84a88383181c08881b701d2003c011828f1cfe196c337821b1416380c0e0863516c107061418111249a3d7c0248e7f049a008c11c8b3715ea2d8c0e08dfe847304440078023051e305c5e992628437003c08881b701d20a0c9268f5f009239fc12685f300460a3c1c88869182e306c512926307aa446c55392590dbe1d341dd94a304790446172811107660dac54f882483ab19841818fba82230a0c0078023051e0b9473f81110596236c5bd81d50006004c3a688252cbe3fa4a2486e901ea2f5a0eac2830222012c007949d01d239fc330946d03a30c0c50341118046003c14780430506012c01280030222012495a829b032718ac73f800f000a2cfc5238b6083172b4483b8af482b300147b18b5c82871ab435785730d1d03ce0f980f282231d4c3e99379116a522c8bc83b7254e504c40f855b04721cc207dc59b0b3a11dc32c40f3998e0c7ca708b3681a714cc4fb40a78f062f0427d8d8900cd026e2cc8dab0a6614943c140918a6614943c340378bc24e32007c2eb001e00dc7a5835d20c63a6a01bc359001e0bac41280370dca1b7c37194bd1a7e506c0488591273d024600782eb104a1b94371813f0b3e1904a23923a806f003c01b84ff247500de048876f06c6003c3b38c9505d6004cb238289008a026c4128dfb03aa00dc17a409b8662034cae194f0812359541b1800f05d620948ea95f5006f1b8c09f400f85d6064c205800f06c659545f48335006e57d40a1806102b20ae201bc193006e003e0c9840b05d6003c048809b115a37b41398ecf17ce157c07983c10f4a0b34053409b8122003c0c9840b036e0bac0f0809b02ce393c4a6814307420abc10d8beb2be9026e20582eb1576340c0ad814306760abc10d8beb04d902460c9840b05d6393c0e8894c801f0bac6a58193081606dc175800f104a024404d80eb08ca468204dc09b28a6034c232811081370e8488195f51da603ea048c19308162532007c1930136102c175830d04c20cec0488f071d1a05640c5800e84c3064c20582eb1c9e07460e882611e0d0c36175931a8327064c10fc2830095064e10f8192837314946d54183830606e2181c935053b18ac148c0010c21064e1758d4b108a0a4414e8193194e0b16074800316f61984315884511b63eb49d4947f141a30c44078b8e83270a445bd81290ebe327c07480030cc218ac3af8289108a0a449d4829d05d60d6469591ad0b8e46e4063805701a60c2c1de91af1a4a12042cf852b058a219c43587b707aa206c0c982a72be90b165048a0d1ab630c45138e36853b1b7c5ef42918be6476c0c8c3591f9e34aa04dc40b01360642139c8ad17c9082e78c8066814f230445680a683af047459741c99c0a05da0e1c0e9173d05de2cf850b09021c0c9af41738ad60b945f1879502e61e0c0348cc282a71e546a740518f2a1b843c28e290f06294498140338dde4772001c003164a0de40eb400380662dcc1488b3900060d0c1a6834f161e2bdc0a98adc8007070c5ba803316e601445b580030baa17645a58add079e5492001c1c903862dd41488b3900662dcc0288b6b1152000c1ee8863146205dc41883cf13d227cc4fa82c518ba30c447a8bc320ea152c7c9909325e62d2c56e81a3071a10c4181829d0a4507260e18b7505222ce40198b7300a22dac454800307ba189c18e8177106227a44fa8c5d11ea41d4354842d07461b020bbc4870e6a0c3457b81ef1c4a3814285400380662dcc001820a825b381437d94728217177c84140b58dca1b7c05a950f06ae0722001d20306f22c9408580030f6214341e883a300662dcc0288b6b05222ce44548a3102ee2b742ec834f04e604b418c427380662dcc0288b6b05222ce445488310e6a46a20bbc379164a042c0bb8002825b0f5c4f589e913ea24bc5ed88f51bb20dfc1c0842d085609cc04e812c82172ddc4848b71070e3aec6298add02162bdc0f7849519420d921c3cb7712122dc40198b7300a22dac1488b3911520e1c56e872315ee0d343a2838910620f3c18e438996ee0e1c56e872315ee0a4459c89e917b6332c5878ec308da2db21c3c90916e2042c57b81ef28b22dba085c291167200cc5b9834f00a22dac2ec88a90e8a20c44fa88f513e630c44f88e0305222ce40288b6b034600cc5b985d9115228c46678fd507aa1c6c359810b19e90de61df885086cb1b8c6a243618f9a307a190c8b3232233f4a3a40b7916602da18ec05116d600cc5b985d50112424c5a5429180662dcc1058b6f07920f3c8264031917a00c473787db231900c645e9193006108de1a185d9019a374441840f3831a03ca102c6e92596128c399405ba5ea16f2028c05b00a22ddc0198b73104e238c5ba4173a35e1204659405b8522016c59c405185222ce40198b731122))) (q (q (ReplayFast.packedGroup 6 0x230404185eb274101b604280af192a168c0138af90e9a3cfc5bc802100da00ba042c193015e2cec0138af9069603e40078b5d010a504c5378b7d03ca2d3401e80bd03e638444a48bdb1912484205ec085282602bc5be819316ba02f40978483099502f606380d1005e0ce419b819d017a1f9c102412f815e2d740c98a6f169a174459d802715f20d2c07c800f0b5e268c4d388f1122625946a98ed52ade4842042c0af16ba009c57c819301f22cec5bc8d0d169a072c01e85d122ba1234017824116fa02140f98c29045a031c02b85af1bea268c0ed88f11aa502161a58d1a80db3f3c64a402798e2064c07c802700da0dbc02a8045021901b60978027015e2d740c980f9001e199c9088e2f141201b4074843525e101b60c980f9001e02bc5ae921112c6243c017802700da0164025406d82b2073c5a64059915a0162013c0af00da009c5bd406d815e01b41658fd280db02bc5ae80e9001e047459d83dd086a1d6c0c980f900da03649ee8003141238bc908836317aa171c61c8c11018e120c5e7406d918202bc5ae80e9001e047459d83dd086a1d6c0c980f90dce01b462b8215082e484406a8e2f141228a45e1907500061edc0a4865b0e5a1264104940d032a187c0b081be80db021437388c1015e2d7407484350eb6064c07c8b3b001e0474022806d038248447178a09178606dc41241c18eb60d8c28d41b78dce230400787b70292097c7b640b192e6282480a84310a96278405841a996f630eca5b4193815e06460be8ade80b332b402c4187995a2dea038c7f3115601c20b3c3590bc207d464a41118f724f2a084c2c9001e0474414925314ae0f541ee83a30752393c0e18de50096044c15b8dec8107011c057800f023a2304025875f01062cf48158b790bc232549ca833d01d2327c0178c2b1ede49d457040838ebe32541b888c10ebe003c2f0939501d23fa44418c95067a02bc1ac802f010630ac6e740af839a211405786cd009102be36680ae81bb003c08e802f21ca3ef48079428815f061c06e800f023a06dc074819307ba33dc2f981910222285c5a98167007a1744057802f1a561d3493e932d1822000a057ca170ba206dc07485f3001e047415580d1218a02bc084419182fa168c2f9819115fa1b841194191839a21140db80e90e9a49f43bd411182fa06dc074800f023a07341d483dd0be60b240888d2b0e9a49f40018a29141e23d4215834b15b20b54570411182fa168c007811d039a0ea40db80e907ba00bc7a08a7f12e625bc7178c5d21ca376c514874d0dbe044400194bf088103760c8817d001e04740db80e903260f7467b8047005e3d040d48aff16c6037412690250536413a0d4c17d1e8233dc0d48af501ba2bf20d4c5f3001e04740db80e9005e446c0be8f41039a064c1d4882914fe3e744b78c2b16be31743a686df28163e6430c419399ee17cc00781b701d22cd45a08af10326000c0be8ad703522cdc0c888091e8243b44bd41a9801e047433782d50ba23fbc70f8d2b005d064e2f990c524fa446c7028f99167d06462f9819082cf285c1a58afe81bb1b340e68845036e03a42f386bb0dc2446c92c80651cca54547cc94d5005e1d3484d81c703f220d433c40838626020c3518f40810710d407483130d46003c6158313038e189c06e8ad101061914370839881bb1fcc007811d07d6037459d8b3515e2175c3a081ff04fa00f4812896112c61f143e188f1186208bc1188db50fc10376460804b0626003c08e8f6f15f2072c5a6922513ae00f44b08e231f8902560108095016e2bd412e80210626025405b8af5004a003c37081b10ece102438295a920da155c78040cd8d62012a04ac02116c22bf41898ef280b3003c45680588043008432d8095019a22e45b081ff0bc2306c9318fe91a66031c2418735063e4e544b0824d2091033604a80210cb607fc1118313001e04745b085e124c6120c9ca824d2b76466438c40958042196c0db800f023a538c6b380b7051a2d7459b800511563e74066804a8043088c0db8313001e047404a8021014602dc5ae8b3716c622ac7ce9101019b0e8c4568c3e816f178437082b301b9028e0db88b50f9a0142010c09503fe088c007811d004a000c0db83130842495c45c91e30d32012c56d8b4923962d7411a8345007a008405187f30f9a49c443d924b07aa14dc86f896111e22fd4118822f04ee06a4151871481472d746fc8b631fda0c0c4dc4095812a012c4608b8f1182088c05b824d036e003c08e831316f62cfc89c8b512c22123a04ac095036e2dea04acb61012a028c57191e3167d028e007811d004a000c761830312b902562f0800f023a0cb48ad8b3e8043066406683e9024e0c7c717890c802700f4851400f801e39fc0108b3e801f1084009800f05060122007c0130842059c21a8095001e028c01788c10096228c8158b5d24ba3c6c35194d31699059e0db81cd111603a207ac303133e471a009c8290026070c0128003084206dc07a804b014639fc5bd817d032500d62fb8765006903d645685c28027004c10f40f3848e2d7a009c421001e00bc1f18167140e004c50480f3054a17cc717800f005e0f8c05180951cfe05f468c8ab30d121eb2079c00f014639fc0178b6116f632fc0884013814639fc00788290c321b3407982e502fa00145bd83030006004c412934301ea) (ReplayFast.packedGroup 6 0x2b64068834500e2000c5138e1f134e070c4b288b917de0c7c1ea81ff169e35445a840718022003c08e8025028e1b740258889020d0156007811d065e1a9c0088ef706ea015401c8ad901a201c40018025028e1b7499583eb134221aa038c0111dee0dd402a8b53001e04745138d5b141201c407488931ae901c612e8010809308ac10982011101009e01c802715b500e62e480b6802300441b8908500220dc40578deb1ad617ec0618f9f008e090c01c879706223aec72180fa802300440d58092804f175c5a44023804a000a008c1ab0022008c0138dc9009601240418071004a0214ac6809b01e62cf204dc0af004e008c0d58dc9009601240418085005e01c401280030c5600140518094810b012412080719b92012c05780230356012404180050022003c074843528ba4f9a024cdc90096004401380af001e0474126804900e203a446d809b010a17846498cb7067a00bc4049025167e30ac0ff8f6f15a102160578dc900e2236c011800f009600440d5808506b20b8c1628a531d9a02e204dc01100462e12038c02300e237240258027004a000c315802303560124052809b1682285c5a981a30bae39c40b38b628137372402580270c5606ac008809b02ce2cfc5a48af51f862b6a04dcdc90096009c31580490356168c197809b1f9602de2e68ad8814b012c0138025000618ac02480af001e047401780950b460cbc1138fcb2621028e05189ad0521028e0178027001e04747178d5b0fe2062c83b8ec315ad02160578005086a0212008c0110bee1d9466940179d763bf424b8f4d185d00460be801118b205f400b809386de1a6c02280232c55005e007811d002232b445680e9110623040be8023004e02bca8a802f1e82202404283c312f60b1c146811107c100460578011086a028c0244011802e00440be809301460e540258027004a000c31580af000a008c007811d00e2029465b802f044e4c447e5809480e3009c59e8071170d02962e380270c56026c59b8b4920662d8c7e18af48137009c31580af000a008c04d8b5315b22cd45798e730286425c084409b804e18ac7e591711682068c50b4093802e00441ca8092802f0044007817d004602bc2f08c93196e0cf41b780b7010603a421a880912f6005c05e80028023008c057801111b6026c63880828137220c0088023015e236c0be8045021a024e02580af000a008c0be9515010b03a400788091e8258cc06e40119106012c0be8023004e02bc007811d004a000c45a801106de0d6405b8227262244040028e470b920ba44dd4011804602bc00880851082009400781b10dc21c04ad481b90b310216011883303621b840f481f10e0a4f3471e4011804600444198408802300940be8023015e003c6fa815d018a02146f28309016e208c75d80d50022024c23c809a812733748aa4085818a0094007936b05fa0f4c7a591ab050a029403b40598342191a01cd40501265282011c0590072009c057800f023a012c0bc808516922cdc002806b0596228c1d48adb16c6175c0d789c311ea3f540118af4810b1d3464f8c6b2b8a0b2c04280250006325405e8b3f01971b9c8598bea817b3d0402580270c5600bc024800f023a0ea400080bd1ede2b4468e8a76817b003c08e897312e238bc49a8dd91fd61842042c0af11b63fa2036c50520b60a2a01cc039004a03a4007806b0b4602bc01182cb002e093406c90f28073003c03585a3004e02bc08e8003007201b401782cb00461d34065886f0096012498882271c8e26ec4e18d5b11ea41dc0c58d1d15ad01b601c86e7001e01ac2d182e30a5238f201cc00f007201ae07086368073009c14b8c8900724cbc01740598e9a1b7c1e7882502ee3aec17f84791b3d00e60018027065e02bc5138d5b137600e45d182cb039e220cb0c40399912000c0138a27134e2594007811d005e3d046ec8b3e804f02bc007811d1676064c07c802715f201ac0368b7d010a2d741ac802f242238bc4b98d1d009600e445681a900b100e60358359005e02bc0368b7d001e047459d802715f2064c07c808516ba484471789731a3a012c504866701d210d47ac8bcd27ba4bc47c987b70dce47d401c8837079902160368085110601240578186810b003c08e806b06b200bc057802715f22cec0368b7d105202f40e1808516f22dec7ce83a9019902f60358359005e02bc0138af9167601b45be8193069602145bc934f0f7502160358359015e003c036819301f2009c021811d02a207940a781f316f617843738725298d01b60c9802701f201b416581eb010501b605788c1009601ac0c980f9001e2d74002806d1412021492e8b4d06b21744a3e4085815e003c08e81e301d101b60578b5d001e01ac0c980f91c5e0d64908406b80da03a4057806b001e047459d83dd086a064c0138af9069628d40428b79017a2df47fa92f105921cec5058a0f1c0623d4b2988050856405413f85190752172a05ec0af010a2de403680e900d62d7421a8b3b001e0474460875f0096210400285c720ea3a14504810116990216057808505962df2042cc8f0b8e28ec3a6806d01d202bc035800f167610d40138af903261fcc46d85f710de2d341c193dc80d73244057802715f2064c79f8b4d007a01b40748b3b0696003c08e808503962df47fa940b099228240ed894b1fee325c0354085815e)) (q (ReplayFast.packedGroup 6 0x449268b79001e047401281471f3e1b743698ae1019a2bec5c29515005e03441a28106803b0074038801b012600745c38011249a2de42f088dd0096456c074836b1926220c0028035001e000c3158b85006e00849758ae11fda26dc62e9515282900de00e80110bc2237492680350966019403081e1239a02fc0e3402180220dac33c8eb7018a462200ec37700210016008836b001e196c00e80050bc23254931915b01d2198400186db0171001632d801b0022493400283e10106008200ec011249a006c00e8b78804300449268005015e3e4a00ec011249a0dac64880b7000a012a00dc0930022493401a800f023a00dc03c80b700960084431932b0036001400e85e116fa3fdc7d38a091fe6321c017401b8072024c008924d006a015c5be85d701261c3c0078021016e0044926886326560dac00d85e11956031404a87b7049a028c4db8c5d10d6505c1ea80bf1c9e01942408aaf01224682051c093006a00dc111870f00f2025412681b100421f0c3e287b7016e012c00d807100060044926805716fa18ac520800f10c64cac1b585e1195603147d380391fba3cdc3578db5032e12fc20c827100ce12048d0870b01220c1c0a68aab0562114a04ac0930e1e02dc025801b00e2000c008924d00ae2df401088632656075202bc093006a00dc3878079003601c400180b70022493401088632656012c01c87b910ce28247fb862b100d006e0498035006e02dc008924d0042218c995801b009600e401e8741001e04745b18a2d16ba1ee42b985d70129008600d8035096600dc111870f00220dac41481c311720084649802f024a2d8200dc035096600dc111870f016e012c01c87410022493441485a30ba2001400d81c311724574683802f134608a4200812517ea07cc67493308037004492685a3012600d401b82230e1e02dc0258005091a00e42e8803d02fa1d041b5800f10c64cac6b68985098211bc00d8e0501462824978947f282e0f540d882e3066a1c2c0f48056814700d40498037016e012c008924d0b46001401c87410149006e01a80390ba200dc01e848d0e82004492685a30126088c05b804b000a028c94c8d6d130a1304237836b001e047490d859f24760aac00d802e816f004446283c910c1028e3878011249a024c7fa8b7d10c6168c01a80370e824ca4002879280f300d401b87410e1e024c008924d06d632346278079192a03a4441804b000a028c05b8ff50f2502de01a80a30022493403c804b06d632540028c8d0e1e21042e38c4f110603a401b87410126003c05b8a090036505a05bc03501460044926807900960dac64a8005007200dc3a08093014b356c85f8e61049a545401740a38022493403c804b06d632540028c8d1082171c627888301d200dc01a8039007a1d04049800f023a2d8c5168b5d0f7215cc04ac867019228245058a0d1d56380c618856720fe16aa01cc039012a03a40be870f0022051c46280bd0146000a01cc093006a1c3c04a80e9142e0044926817d15be224c3dc804b25322b6c03881d5000500de008924d06d600d42598039014a40cc672884101aa02dc0618ec7006e011c1219269075502de00880cd15a1029601c809501d2024c50b8011249a00d40528003028e3e7c025929915bd02963878039012a02dc0748093142e004492680350146220c6d285c90321028e04a80e90126285c008924d006a3e6c6728adf0b8e224c9424095806a024c50b8011249a0dac01280031172478c8ad80a519262b7c819804b000a227c3158fca807303e43878011249a0dac01a84b30146036445c8c8d012a324c0178af504520b8c200823b1ca600e206cc0a301f21c3c0498011249a00d407480b7017a012c99580d501b22bfc57c8071100e18ac00140d980220dac05180d50492324a06ac01115ea03363b3816c817b024c008924d06d600d4007811d24ae231403c8185019a324c39a82bb005e2d8c5ae83eb0ae6224c9e840b7802249341b580b7028e23146498f92816f196c0748011249a0dac007804b000a178464a80b91a32532a051c0f9002249341b58035001e04742d185d1091a02dc07480a307aa0fac01782e3066a031c2d78d5b14120334025800501260044926932b01d200d46d280bd16f90336008924d044a01e205ec0e90e1e024c008924d006a012c995929928fe0aa457f40b7806a1744008924d0b46029402580051a0e267c0128003126a0a74008924d04ba2be2052c01109aa3232051c0350ba2168c0498011249a02945be80a32a0636940018005015f051c02540a390c6024c008924d0145029643180930022493401a8d5f0147220ca0f932a813703446e340939b860042042c15915bd020e190804a80ab224c403403980220d7c19a81831cd500d6008803518ca17dc01c924d11ba329a01cc5f722b6004201ac011006a2d2401c869916a100e601a8b490bc200440748039169a309c1b588dd16a63254025932b00aa2d3c3dc801d10ce281c49a8071053a000a038c5e100220dac65580c5192a3e9c9618d3e803b004432d8661003a000a02ac0351692004461380390bc223741084039806a2d248938010806b004401a81ab249a2d3201ac011006a0d7c68680352a2a2d4201ac0352b46067c3514035805e015401c80430b46074c01a4039805e0154007811d065e00444148af30072) (ReplayFast.packedGroup 6 0x19ec00141858c7e000a0c1c63b000505f631c800282ef140c001416d8d1a000a0b3c4f50005057e282800282bb13f4001415987e206ea040c0810fad03fe05e936e802f03fc00b40ab821e02aa01dc33f0075039617180e482a71adc32a4151817a51920a7c5f1076905362688056805b2294016412f825e0d6a0a5cb23270105261fe8db2816b3aec05a410586d204120a3c6ed0709050e36f905882771ba495e413985ca0c9a097c8bb102d04961a98aee823b17e46bb411990464f3208bc6e72d0d0446a968056821b0db40de41098f4204ea083c6e503b104069a6805681f7496c00840f98c42000a07bc625000503ce39b87148037037c00d4005800a2042074c00505d9001e002800681c3001494640dd800a473a06cc005124503560029552819b00149c440c9800a525205ec005277102e600294cc816f00149c840b3800a4d1a057c0050d7d029e0028910814b00149d540a3800a4c6204dc00526a50256002920c812700148944091800a435a047c005150502260028e48810b00141bd4083800a2c0203cc00516fd01c60028b4280db001458c406b800a2e5a034c00511a9017e00288d880af00145ce404d800a237a025c00516a901060028604807300145b24037800a2b9a01ac0050ee100c60028b88805f097c3954027800a497c58c8bff168500963e6802711763b2401388bb0dc21f343ca8783006a0094981858120da00bc9d38009081e5582017c02711761f343ca8035260616043708783004a1614283887f14d61af412d80a6804f009c01a82670f9a1e543708783005e103c0048501160900be01380350f9a1e5401986e10f0601a466191af0a4a05ca013c0310f9a009c45e8878804f1b843e687950f06009401a804115561c2c83680390ec229443b18735006e00c4013802f0112000c9818bfd1106533c4f48d57104e057a020c6e10f9a1e543c18025006a00e43b08a51006e00bc3b1802701120ac4a9793d906c2209c5fd40398f2a1b8401c40378dc21f343ca8783006a009401b876100731c1c65a9068806f1b843e687950f0600d452883250dc21f343ca878314a200c401780350ec6011c01b88b1117a01749ec8323219e4d0440e8aab04d610fc38580f7023e165408b40378ec61f3437087950f0600bc01b8a51004e00d498188af104e349ca40952f155500c601786e10f9a1e543c18035004a155c179906d226900be37087cd0f2a1e0c01a802502f622bc0178041023100be3e686e1006a00bc44089870f9a00bc44093a70f2a1b8401a8aab0e0e3ffc3b080a8805f1e543e686e102f622bc4418031004e1e0c01a80251cde1a5c13382ad055e41b433f802f0ec241a2017c005151e294440d87350ec6533c4f48bdb104e2e2c64395b8804f001437087cd0f2a1e0c01a802516fe009c573802f006205ec0478b43115e068c5ce8f8f0072012c40d87610e961d8c5478b01009a196c73786af04ce26ec5978c8727fd01363e6802f0f2a1b840bd87830072012c40d87610e9602a2025c6e1006200d4153828102a60b6a01cc0250a421534409804c805f1b843e687950f06009401785210a9a2944283876100bd00be37087cd0f2a1e0c0258e290071009e013802e80831d840128031008214842a6804d80be141a020c5ed10360a9c14082db008213a4275849b20d900be37087cd0f2a1e0c528804b005e00e60028b5516fe13b45b28811006e2e2472682630071012e01a87950f9a22bc026930280730014012800310222e747c78610806f298c3a5825e805f001437087cd0f2a1e0c528803504a600bc018817b16322d0c4578b9d006e39bc13382ad055e2cbc40d867f07ae0ea41bf876312d24ffc58040378dc21f343ca8783110200dc9d381d7081e00cc00485010aaa037c2e240378f9a2204018802506fa3a7cab08795149500d63ca8eb8805f3f8c74c887505dd009e3ca808680432e4c4138010803f0bc409c401d8f0a01a43c1401b816602b2008c0051721003e0028b6521ae3822002c8290022006c00283330385001601b802f0022008492b804b001e006c035801d000a024c9268035023a218c1f5932b10d628246ad8085004e00dc01780930022008492b924d10c64cac002800f023a0fac4358a0d186228246ad804b003e000c01a862b20ee375c50b4027806e00bc04980110042495c926886326560014007811d07d621ac5068c310096007c001801b00d6007401a84b316ba2d8c01385fe80430084049824d003e000c00d801106d602dc3a68a3b0096323444181d501d10086008924d16f5007e008924d003e2dec007801b0dce209475d85050295007e0498011028e4934012932b006a12cc36e800f003601ac022801d06d6047401c8a1716c6015c00f8021005e48ec0688107068a2bfc3ad8d8280af00e40498b8e807300e401bc2e3006e209201cc0350ae6003c00d806b003a12cc01380930022051c926802526561b74002836b023a00bc1f58f591416283461886ad0c4e00841268037019a1d348d6872f090635ec3a38af501362b4201bc6df00350086007801b0dce2094a00806d1d75007e2fe801b80360084001401b803600745af8011249a2de401a85c901262e1c2b98005096605f406680b715c256ec57d804b007a34dc3159145137626e4755893520062fe400f86108043006c00e8b5f0126)))) (q (q (q (ReplayFast.packedGroup 6 0x69441186e51c0a0a642cf86fb1839062e0be86e11e9e062c04584af053905961a9876105c602d40b242b386a60b8c7c38d25017e12040ce859f0172381471442b19efa3814085429586a60b8c03083c72a5256c416e41cf8bba446c92c8065017e0f140f888d31a4a0b5c1b282951d7654dc9b881cf1c0a09bc5918c010b2e362c6a1924481770b8c1a98f87017e02ec0d18035235a04720d1d0930a66068a05dc0bb05c106a608a82e306a63e1c05f8d250902202c08e40a18bba061c0d4817d18ce166c2de80a10955039e17183531f0e46b405f80e72372067463381950b722ada0fac36703de37d4062900d03e90aa61b381ef1bea3814171934b0552067407583d529e9027e17183531f0e02fc0ce809e855f3aec03b937083f30da42f186a0835317740be81a90b35018e1aa85dd19ce0b8c0a490bb1646002432580630b7a15ec25094dd03f106a60c38ce726aa06a2156c19d21c1044e089948081b3013406c42ab88023862153c2bb1bcd0a261f78288833715940cd40539d6225f44bf84bf0a92014a152cf11228d0a8e0aa8212853b057c55b41918322062c004429b8be2023214bc67707de21aa0ccc5df011905be0b7866303320a5a054c023048208f412487b704263c443aa86e1001616942128e3f0c52555c0544297882a189c8498232852334c47418878851f09445148230839b0b7c01e81fd05461c620c2c1850399087e3e5821e851b065c033428ba0d2084a105d66b04150a26339886a81b339ec2069393060203620f4cdc903d1006e6e4801a836337240d842839b924fba088cdc9022100866e4802082573724095414d9b920532140cdc910ad09f66e48e5e84f337246c042779b925362139cdc9234504066e4810081b3372406c40ff9b9203fa138cdc91a4d09b66e495b884d73724b0342699b9225e20a8cdc902a102f66e480bc84c737243d742619b924cda05bcdc9016d02ce6e480b284bf37249f8425d9b924f92052cdc9014909466e493de8147372405140939b92024a126cdc9222909266e48a4880d33724034405f9b92017a123cdc91635015e6e48056809b372402642439b922ba2120cdc9173108f66e48b8a847337245c042359b922e82119cdc916ad08c66e48b66845b37241e9422b9b922c0a113cdc9166104fe6e4813e844b37240128f430179088e373904b281207cc7378ea0843f1e145498819054e0b6a10dc2d10011085645f8fe1042504fe0128b92826f04dc6de813e842737245c94211835a0ffc22a41bb86d2107a0d5c4790269044e0dd81131bbd04f606781ab035204f400440f7954e03da0b7c66302de1aba106c2e306aa4362104c7cb0cfd06860d083a7085908160ca8534832304f40c881a8837b061c2de4073837a01ca101c135035101ce0398804803f09a400f41af8aaa06ba100c62d226504fe09f813d0f9d0516244866d0b5103b637780230fba03b2077c1af0f1503b63c59669035d00be11f87dd005d03ae1718335251e03b400491d5041a01dc2ca85b91981018e03182e301de167c23b80eb18c202b49d88144837f06fc5d78070814301fc05041ab82ee06aa06dc0c5049e1d44700848108f2019c03b820901b507e675d925100ed07d60f78d59055107b61858bbf1d75007600e8bd083b30ecc0ec8da1062e002409e8cc2827f04dc0c68f69027d06360af86ed0f050236101808c822f07640ae91fd000606ac0c68116805718ac01540e38bd2038a0ecc6e70fbe0762071cb2301c507ae0128010822f0024132811683d3015c025806b00f2028c002809b0ae60796315830304a1078e806801083c31fa447741d982ee1e0a0eac6df1af9062e0bb818b0355030692c80c105b1074e39d8737010507260be8f8a811b1da423f8bb103a602340e441d38ed211fc45b8bb1104638142cf86f72c71073e03b911b020e095c92c41cd9be600fc2ee911719ce319c2de910b0956160436a41858d0600fc2ee91170b32319c697921327f5060e0c1818500cd04b63b1812c82cb510cb02926c80374bac23c8ebb0bc64bac8e6852f036205940ad81e90035072e185830f03de021202cc24f0dbe1d2c80081310fa61c140f492e10432298c02c96731036131c7ed41c78e5e595c0768124838307fc9f941a58dc611e4382412d83de353c096870c8347177c23f908f101636241e7852d00ca06c20c9c36500ed05b6094804306a61b8c70286f1128e32ac224804109ca1574258411d9912069204fc3531f0e02fc240809e819f064c0b68008810f06ac9f6800280b31f9c531855b0a9e4a94127874b2c0a033a01fc03f023a3494043403f83da0b9c3d58884803315cc2ea88a719ea200440282c10032122c0e0866309a623e40e380590346147401f41c78d6a147c31685b2803315cc4538805058209e467a85d5098612ec28e9099082a1ad4331865f0c5a00620e0c5730d663f7c02c41bf8afe01b419f8082837b200c28c88048377377c15a82ee82e71b840b940178bbe005a0dcc88903a902ae3a880aa81cb22fc072401d8066007205ac6e3016906de3418a248363181c32c41af8c0e141a0a2c6070289000e31180028357187400141a98c3e000a09fc13f000504d609a8002833b190400141978c8a000a09bc137000504f609e8002832b13e400141938d22000a0c8c6810005062e33e8002830f) (ReplayFast.packedGroup 6 0x9d402795d881df209c00480e780ca084a072c179001101663c68c89049e016445d818881b708341278e01033e09ac2988479008a019c75d80db0526072a05ac18708da50cc05a8ebb0b8a057c07b40b5a86617a40de40ad8bba43b2054c1a70fa1025640587050e165354900859f0b3201dc1378305060e13ec04a40a186d217d4350409f8b3e166c380847904b1025616790e2810f021c0af8632808708fc3ee87850086055c861904a80fb4034062859f08f2022a00cc01900fa0254ac4829c812b5354137828d0b3d01f636f870502120464236400b81021d2c36f88bd0262002c03e409181021d2c36f9433038d02063a5901080fb086403e8081062a36a2046c5c703760372044c18124d21d2c00a8067018a00a40a186df032a065c2cf81ed0b3611e41b48ebb026a01040568d7d0b72071a032c74b002a1ecc557820880bb02dc112809480871b9ca0085fd0f0a022c0ab813a807f008c3a786df0fba042470790fb0e562abc24e849901dd00663738065033a045a00ac6df2c09002e3e9805c80130064413823d008608cc00a82430462002401f800b011a02f415080d10111023611e823304620854123915d045607d41094043904e005400c8231001200fc113800b0486010c77a8241047a1cdc2e980bd106227a45ed8ddb011302441234043917e090c2e98241047a1cdc2f88215048e0344046847f0456010c0e081ff12c2258c8878bf5121e120c07985ad09c61edc32d857d04d221fa00cc827002a090c01f8241047a1cdc113800b0012006411982a31dea02f473b89e917b61a142ee8c79018e3764109824717e6339c7a7814a8033209c01f800b00120a8c34285e51dfa31e42de911b092e053c0328199021611fc702807718b609bc044832b050e041a00ac03f104e090411e87370016002400c80bd002a08c403982330b9e20c44f48bdb033e0ca41364015807e002400580730bd21a140618c7925d64bcc2de82d908c23aec06f80150dee00d40f34019820617d40618369036a03940908015008d002e413809f001200fc11382430222002c13b8ef5047a090439b80a3106227d447a89f3186227a46ab8bdb13e235fc70182390492008c048824704da0a0c83b8237085a068411883a5033202a400c8232801708f41208737014620c44f48d57016a084c00580a0816b08e4011847f016a091c83b82310332424c2ef81a31b1206c205ac23900460b8c1a98d11031e3e1c06380bf23c2068c11840a183ea352c01a81a51d75014e02984c2813f00fc05180090046209c124823d048208e439b809f1dea013403982330baa20c44f889e913e6380c6bf8d57186200648e387b7042608c400586e102f5027e413823d007e090439b80a3033e07e4039822b046204041198063106250b41234073818617e4841406385c602d4412403f80120094006c827042500260068093104e08f4113823504a2002413e824102a21cdc5098a091416283c2e38e2b19a2380c47a80f30e2600fc0cf808d014100fe12087371dea092411580ff19ea4b8c16481fd04fe14ec25a83a70c7a01ca004c827046a003477a8227047a024c004809f046600fc1238063045609b4138803b279238bc2d18281090628247138ee080c7209c031403f8fe604a401f822a813f1d8423f828a807f1cfc11a8093007e39dc1578329048500fe39f82511dea089c4f889e911e235fc5fa8c5d0a8e0a3c1449075097228a40b8865b050216f412184830bb60732004c827047a003404f80090e6a1cf439f8233045600fc158810d04e500264138213013e209c11a800d04a208f4049800b0dc2351c714826d046609c47178965141227d400482ae813f209c048d5150425018e6a382128013061c2d186a71dc63b842a587b70f8a06343c287830b6205740bb816b0012099412d81830406019a006c827047a0034120873704fa02dc0488235044e027c031824704ba3fcc8128a0903fe3344115829b033e02861198e770485018e41382350122003405b827d047a090439b809f0652090c0318231273a174c3fc406386a6018c909811c813f08e43308867141233441548830801b209c08a822b047a00340e7803f020a05b4118823304864574123400d904e04541158091046a089c11e80b30472198404f8247001a38c47ac409f904e08d404882390cc202cc11e811504561cfc0d4810102ca20c4706825e8123209c11e809f048208d407381c902fa08cca2d824301420244509825d0532084a073c827013e090411a823d01ce097450982a9820207e408840e780d208f4120873704fa02dc11a8295017e12040ce85990b8e20c44f48c5d10ce098415482ad006a039a04fc827044e08f408a822b0e7e08d404f8247001a259410989f500161b847148233055e3d3c0ca42af81664aac11c429985c60d4c7c3821b017d047e0da83690bd2047a10dc48100ca1b843cf814f040b46a438581ef006906b6240819d0b3e38142cc8d151016137c102807682db234c1718353057e3e1c69280bf0902192c405859f0a6a381403b84f30e164abc1838451089e06b410d416585c60d4c7c380bf090234940b28e290b0605b20cac17d03560a64692829d0b3e38140ca429d890211e438082ae832b05f4385859f04de01dc2c2819521c506ae0be81b3078e03140b4859f005206aa14ccd252352)) (q (ReplayFast.packedGroup 6 0x24c03c8051238e1edc7e44009800200c4009804f01061e5400d807100de070c00482d300da0874042952b008a00ec03c401b80020044000806f038600c437087951c5201dc0008013009e020ca3b80370dc21e54714804b007a00c43a0806f0386073c1698079016601b433081ff068a006c3db87cf10ce007c50483651296370200dc2e50f060074528831726823e1c10540138002075c0e1803100f6004c0388093178628247178e2b0042017c01c800100e201bc0e18d470106035400d85dd00fe339c3e740138002004c008407b8002075c03781c30062004437087951a8e38a4041804b002601c404983dd00f600e42468a291822282404d80e11c5e0ca406a407b8002070c008801300e2351c04187950dc21edc0eb806f0036016c0f883651d7601fc03d80a680ff1e5402d81f106ca3aec80286e1030a165c187807b850a1e1200dc057000201e400d866126ce00da009c0010dc21e54714806f038600c40098077807201dc00086e10f2a38a40258d47010602840b6803722ba01b203bc00100ae00e4337804b01ea01e2009c00103ae06a40e781f900da01e40598013006d01be00080111cfe01ba02fc0010dc21e546a38e2901060dcc025405180be0142037c00100221e543708f4f011611e40af94d523f9004e000811501060d1401881ff0842070c3f983eb063640944b08e2f00221f0c3e288f114121b843ca8f0f1c5201bc02589590e82004a02bc00100ad01d6062817e80c746bc1de821a800300044138e7f0425000e36f874b1a8e1e54001805f043d014e17280530dbe1ecc3a587950f96055c83481d90f061cc47078bc1035d016e2ee911b0681013e0f78763025a088469280c502e901162ee911b1956064c0f883408007000c1dd82e5026e0e7c001401f876604e41fc801e805b0fdc13382f8804b009406c40098012006a006c2e50dc20874a958e3c801317a406192eb01821204a62400383060b9409b8003032205740b1400180120004006802705c6352c07d400d800200240cf804e80030004004805b00020024413806301610006000819f03ea002458a834915c50006000819f025e002419e840123aa0b8c15582291a223e1c85d82e1031e043c03a8e0500ee164c11d80eb008246cc45f821080030024000804f001200040cf8027067a07bc170818f2b62098c1b280c5008a01dc103822c80030034004805b001a0004004833d0206011c01681f9104e02c40958c89047900b60da91d6801b00340558008801b00340168009042e01ea006c02d00020a64006402d828600240cf802d00f7209c054402d833e0004034818f2b620a54934802d008201d61708e050902034c102402dab6249a417082e3029200b403f9355005a000405d819d02ce033c07c400180f601d403d80090002209c058c22b068e091a054c2470692090a000c081000101ee000800900f60cf402782e30eae083c95086df1ca901ee171800100120cf47c38181017d016e413822b06a2090a000c00100b601d60048027033e2eba02dc001001204a4027c8271dea0d3411540018012209c000824306a20d241158129048d000641380090002091c1a38115045500060828827020604a411982390baa044c161826124d2000412f82b30902267c05c8935186500b6b0d812480130024413802d009e03bc05e80a31e86084a029c36721b1013e01688270012039c05b402d904e089c1248009009e008c0298231016a08cc2e780a904821d0c41889e913e627d45ed8d57186223d46448247028a00b477a824d0506376c6ec81f30486035c02d822b059229fc0fd9015074a12fc32684190c52451202dc751049e07bc0f08075135100b664486df0286084c12382330b9e09043a1883113d2355c5ed89f11c06008c431870f00863d0c3c6823904f24bfc30d802d054a12243614053904e01ec11580b50466039412087430012013c02d883113ea23d44f48bdb044e03dc123802300a63bd414182c91bb210c40638c79003609da029c23304821d0c02d883113e630c44f48bdb13e235fc70185a30046092438782bd03f208e413c8243054a080401e816f0336014a03dc827016a08cc07282410e860024027805b106227a45ed80f7048e02c4127807b01b5016e36f85c701ba175411c814d18f206dc34280e3018211e406f805b03e2095c80b40e58012013c3e9874b0fd6092a05ac009009e209c01f82128163088c97a8bea8153209c09f804f904e089c004823501de090407282330e8603fc123825d016a013c11885cf27f1013e1198743046a013c5048e2f19a23ef473b82af1062031c12185c7029a067c97985bf008e054a027c6df04661d0c64288690472084c3db804f1cee090c0db80c301c64a0c3d0940e809f152c85a8289097a260c23e893b123a21a43db8523190a08cc4f889e913e627d466888f11afe2f6c66d88f50efe3ef40f992e50456011c0fb804f1dea0b2405892e3074a4292027c0c70472168c3a1870f0842047c12180dd007a11c43fd90a5009e02a205ac2470e8608d405a82310b9e20c44f589e9125e31745ed8675216a0a5c3bf8fbd08fa01bc499895501e502d61238743046a02d45048e2f19a23ef41578831018e061c2e385be816b091c36f8743046a084c05a9433055e2f746bc40ff904e002407bc5fd042503ce08d81c504aa) (ReplayFast.packedGroup 5 0xd94a63400f800600040048071017a34ea005c00105c6352c008400580020044000800b004600c4a8a800f007200140258f0b0002000c02b800900f2028c0154005800201b4011800100ae00e400a807300f2001401b808f00663822007c0030002015c004800b02aa01e437080312a2a01b40fa808303fe074c0fc8825006e3aec00b834508f2051c02580350e0a033401e8709012e1e340ed82f705fe0bec11781ed129605844ee82a70899002e000801100060024000801d00da003c018800b00961ce40e187b9016e07d404181ff003e53cc01c401f8006000400580310096003c0fa80350212070c0008057001207e402d803700f219843158054803b00040088003001607d401a835305c63e1c04b400f8002004402b8009000200c4005804b0386003c01c9299031601e2007c0090002000c01881f50106545403681ff001600d40e187b9016e000403681f9012e00dc0cb8345001e00b409e400b80020044005801580061b8414d847f0be20254a6a900d240203142d0400b8012015c000803103861ee403c81b90015003e000806d19ae075a005c00900ae0004005806d00f200c40e187b900e600dc0078039000a023c4a9400f800211fc15685df021609bc6c481e28017000c0348295017e00040d6879f00210026001800100d5000e00486df0e96000c00587d311760a42005c00100121d2c00a800300b600e4037800b00e205e402580750386024c337801d00da11d45048d5b001e4a0c01b400380121d2c0bc800300461f4c5318483003e00ec8b0846c8077000402b80790072001404d85a900670c0c4cf401f80ae0004004800b00e20294001802300b2322403680790c56067c02780370026075a001c00100ae002c03c8071038600740368003154619840e840038002004400580090006019200ecc890011002e000800903021d2c00a806700ea05e4040808924d2020c0238029128e0234005806d03860074050805b240206cc01b80390b3e05a414f84790266075a00ec001001205e43a58075030249a4014800b0386251c036801500ce0204023808d0106022436f80b3003a00dc00f80390082034414f859b1872075c0ad83d500a603f200fc0090e9601d40c0926900520754048401d800201b40338179008e0234a6d947703f23aec90281d70072120c1f58c10801300040f580088037015c1d483db024e0e02009c057140245da004c0010022000400d80930026013c041806f038600c437087951c52012c3a08009007219bc246801d003e1edc3c9401f800200e437087951c5259ac01992011d9605cc07083d51821007600081c30cde1b843ca8e290096))) (q (q (ReplayFast.packedGroup 4 0xfc0118f0b002607a200ac005000e00fc00686e70f1a322402140138006015c0048001000a001c01f804b1e1601e42b980e9001a011c3ee802300ba012406580110f3e403437f808d0026196c97e8403087a44248d5401383ca015a008c005000e00fc00686e70085001e00180050012015c00081d7001a020c02e81c32a2a01b41f5801100e206fc1d482c91a3a05648da897312e225bc1298e2f125e31749208dd9198e3b942a583f3018e07cc091809d020e001c22c8ebb03b9004600081c303ae5454036801100260004002800d0106028401b80dd053e02b401c4013802205f40d58097010e027a008c003000a015c000951500da070c0eb805d00f2004433081d11eb1004600286e700321e7c8069269018a065c014807c801b09ec002400b8e1e001600080110006015c000800b000a00340008003002a1b84005800503de067c01b8027002e012c009801d0072007c0eb82e500c6072c18480c5012e086c8068067048a077c0c9401f800200c40028071001650c4036401d80b617740308a2a8027015c00180010096002c036800500e202f403c801d004618ac0f48013004a075a00ec0030002002401887390016001405e81c301921ee40a08868802f1da45d940158002015c001800b000a0054006c00d015d00563c686e103de) (ReplayFast.packedGroup 2 0x119c6ff85690131003e0018001000a015c0038023007e005c0f487dd25b60b8c008879f03ae004c03883a9001a020c37383291c7a3d2c01b80f101da32e412983d520a6003a008c005002e001c01f87dd0dce08fc017801121860b8c3908f2e802f00140018013000e30ec00e804c802700140008003000e)) (q (ReplayFast.packedGroup 1 0x146a08003000a000402b800b00120034041805d03ae001c4318023007e012c3a38015002601c4007806d037e34744b9897112ea38bc4978e030036) (ReplayFast.packedGroup 0 0x42)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h53 h58 h90 h105 h106 h114 h123 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2880,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z913,Z3879,Z913,Z913⟩,Z1567,Z2268⟩,⟨⟨(R u71 Z313 71),(R (R Z3263 u123 123) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),(R Z3969 u53 53),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u114 (R u106 Z1736 106) 114),Z2412⟩,⟨⟨Z544,Z3376,Z544,Z544⟩,⟨(R u90 Z1306 90),Z4045,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1890,(R u114 Z2583 114)⟩,⟨⟨(R u71 Z714 71),Z3645,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4145,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2045,Z2745⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2911,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z950,Z3909,Z950,Z950⟩,Z1587,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3279,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),Z3987,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1783,Z2432⟩,⟨⟨Z579,Z3424,Z579,Z579⟩,⟨(R Z1347 u59 59),Z4078,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1935 70),Z2624⟩,⟨⟨Z755,Z3719,Z755,Z755⟩,⟨(R Z1480 u125 125),Z4167,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R u106 Z2169 106) u122 122),(R u114 Z2786 114)⟩⟩,⟨⟨⟨Z187,(R (R Z3102 u122 122) u123 123),Z187,Z187⟩,⟨Z990,Z3931,Z990,Z990⟩,Z1622,(R u106 Z2360 106)⟩,⟨⟨(R u106 Z460 106),Z3301,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1172,Z4007,Z1172,Z1172⟩,Z1823,Z2468⟩,⟨⟨(R Z627 u69 69),Z3491,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1381,Z4098,Z1381,Z1381⟩,(R u7 Z1971 7),Z2657⟩,⟨⟨Z792,Z3763,Z792,Z792⟩,Z1516,(R (R Z2220 u105 105) u123 123),Z2815⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3210 u122 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1039,Z3949,Z1039,Z1039⟩,(R u65 Z1670 65),Z2385⟩,⟨⟨Z506,Z3317,Z506,Z506⟩,⟨Z1214,Z4026,Z1214,Z1214⟩,Z1846,(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R u70 Z674 70),Z3577,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1409,(R Z4127 u53 53),Z1409,Z1409⟩,Z2005,(R u114 Z2685 114)⟩,⟨⟨(R u90 Z873 90),Z3830,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1540,(R u106 Z2252 106),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2887,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,Z3883,Z928,Z928⟩,Z1572,Z2278⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3267,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z3973,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1751,Z2416⟩,⟨⟨Z551,Z3384,Z551,Z551⟩,⟨(R (R u90 Z1317 90) u122 122),Z4064,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,(R Z1901 u69 69),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u71 Z723 71),Z3654,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1456,Z4155,Z1456,Z1456⟩,Z2059,(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z88,Z3052,Z88,Z88⟩,⟨Z972,Z3914,Z972,Z972⟩,Z1608,Z2331⟩,⟨⟨(R u65 Z408 65),Z3283,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1142 71),Z3991,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1794,Z2439⟩,⟨⟨Z599,Z3434,Z599,Z599⟩,⟨Z1354,Z4084,Z1354,Z1354⟩,(R u70 Z1944 70),Z2639⟩,⟨⟨Z763,Z3733,Z763,Z763⟩,Z1485,(R (R Z2191 u41 41) u59 59),(R u114 Z2791 114)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u58 Z3176 58),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z999,Z3935,Z999,Z999⟩,Z1628,Z2365⟩,⟨⟨Z477,Z3305,Z477,Z477⟩,⟨Z1181,Z4011,Z1181,Z1181⟩,Z1827,Z2473⟩,⟨⟨Z633,Z3508,Z633,Z633⟩,⟨Z1385,Z4103,Z1385,Z1385⟩,(R u7 Z1977 7),Z2667⟩,⟨⟨(R u65 Z821 65),Z3789,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u90 Z1520 90),Z2228,(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3233 u59 59) u61 61),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1048,Z3953,Z1048,Z1048⟩,(R u65 Z1682 65),Z2390⟩,⟨⟨Z513,Z3321,Z513,Z513⟩,⟨(R u121 (R u90 Z1252 90) 121),Z4030,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1850,(R u121 Z2528 121)⟩,⟨⟨Z682,Z3593,Z682,Z682⟩,⟨(R u90 Z1413 90),Z4131,(R u90 Z1413 90),(R u90 Z1413 90)⟩,Z2017,(R u114 Z2689 114)⟩,⟨⟨(R u114 (R u90 Z880 90) 114),Z3858,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,Z1546,Z2256,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2900,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z3896,Z935,Z935⟩,Z1578,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3271,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),Z3977,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1763,Z2421⟩,⟨⟨Z557,Z3390,Z557,Z557⟩,⟨(R (R u90 Z1321 90) u122 122),Z4069,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u6 Z1912 6),Z2613⟩,⟨⟨(R u71 Z730 71),Z3661,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1462,(R Z4159 u53 53),Z1462,Z1462⟩,(R u106 Z2154 106),Z2768⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3077 u59 59),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,Z3921,Z976,Z976⟩,Z1612,Z2339⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3293,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨(R u71 Z1150 71),Z3997,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1798,Z2459⟩,⟨⟨Z610,Z3441,Z610,Z610⟩,⟨Z1365,Z4088,Z1365,Z1365⟩,(R u70 Z1950 70),(R Z2645 u123 123)⟩,⟨⟨Z778,Z3746,Z778,Z778⟩,(R Z1506 u26 26),(R Z2195 u59 59),(R u114 Z2796 114)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3198,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z3939,Z1003,Z1003⟩,Z1636,Z2369⟩,⟨⟨Z484,Z3309,Z484,Z484⟩,⟨Z1198,Z4015,Z1198,Z1198⟩,Z1833,Z2479⟩,⟨⟨(R u6 Z648 6),Z3515,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1395,(R Z4108 u53 53),Z1395,Z1395⟩,(R u71 Z1993 71),(R u114 Z2677 114)⟩,⟨⟨(R u65 Z830 65),Z3817,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u90 Z1526 90),Z2232,Z2836⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3245,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1057,Z3959,Z1057,Z1057⟩,(R (R Z1718 u42 42) u50 50),Z2395⟩,⟨⟨Z522,Z3335,Z522,Z522⟩,⟨(R u121 Z1260 121),Z4035,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R (R Z1875 u5 5) u53 53),(R u114 Z2568 114)⟩,⟨⟨(R u7 Z694 7),Z3615,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u90 Z1417 90),Z4136,(R u90 Z1417 90),(R u90 Z1417 90)⟩,Z2025,Z2698⟩,⟨⟨(R u114 (R u90 Z889 90) 114),Z3862,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,Z1552,(R u106 Z2260 106),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2907,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z945,Z3901,Z945,Z945⟩,Z1583,Z2306⟩,⟨⟨(R u1 Z370 1),Z3275,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z3981,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1775,Z2427⟩,⟨⟨Z575,Z3413,Z575,Z575⟩,⟨(R Z1343 u25 25),Z4074,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u6 Z1921 6),(R Z2619 u59 59)⟩,⟨⟨Z746,Z3690,Z746,Z746⟩,⟨(R Z1476 u125 125),Z4163,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3098,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,Z3927,Z982,Z982⟩,Z1618,(R u106 Z2356 106)⟩,⟨⟨(R u90 Z453 90),Z3297,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u71 Z1156 71),Z4003,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1806,Z2464⟩,⟨⟨Z618,Z3469,Z618,Z618⟩,⟨(R Z1373 u123 123),Z4093,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1962 7),Z2653⟩,⟨⟨Z787,Z3759,Z787,Z787⟩,Z1511,Z2205,Z2811⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3205 u122 122) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,Z3943,Z1032,Z1032⟩,Z1640,Z2379⟩,⟨⟨Z495,Z3313,Z495,Z495⟩,⟨Z1207,Z4020,Z1207,Z1207⟩,Z1837,Z2485⟩,⟨⟨(R u70 Z667 70),Z3550,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u90 Z1405 90),Z4112,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u71 Z2000 71),Z2681⟩,⟨⟨Z840,Z3826,Z840,Z840⟩,Z1536,Z2242,Z2840⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3258 u123 123) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),Z3963,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u114 (R u106 Z1727 106) 114),Z2404⟩,⟨⟨Z527,Z3353,Z527,Z527⟩,⟨(R u90 Z1298 90),Z4040,(R u90 Z1298 90),(R u90 Z1298 90)⟩,Z1883,(R u114 Z2574 114)⟩,⟨⟨(R u7 Z703 7),Z3619,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1421,Z4141,Z1421,Z1421⟩,Z2035,Z2736⟩,⟨⟨Z902,Z3868,Z902,Z902⟩,Z1563,(R u106 Z2264 106),Z2865⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z916,Z3880,Z916,Z916⟩,Z1569,Z2269⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3264,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),(R Z3970 u53 53),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1746,Z2413⟩,⟨⟨Z548,Z3378,Z548,Z548⟩,⟨(R u90 Z1307 90),Z4046,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1892,(R u114 Z2586 114)⟩,⟨⟨(R u71 Z717 71),Z3651,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1452 u61 61),Z4146,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2049,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z2943 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,Z3910,Z951,Z951⟩,Z1588,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3280,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),Z3988,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1784,Z2433⟩,⟨⟨Z580,Z3427,Z580,Z580⟩,⟨(R (R Z1348 u25 25) u59 59),Z4080,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u70 Z1938 70),Z2626⟩,⟨⟨Z758,Z3721,Z758,Z758⟩,Z1481,Z2170,Z2787⟩⟩,⟨⟨⟨Z188,(R Z3104 u122 122),Z188,Z188⟩,⟨Z993,Z3932,Z993,Z993⟩,Z1623,(R u106 Z2361 106)⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3302,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨Z1174,Z4008,Z1174,Z1174⟩,Z1824,Z2469⟩,⟨⟨(R Z628 u69 69),Z3495,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1382,Z4099,Z1382,Z1382⟩,(R u7 Z1973 7),Z2664⟩,⟨⟨(R u1 Z795 1),Z3764,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1517,(R Z2221 u123 123),Z2823⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3211,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,Z3950,Z1041,Z1041⟩,(R u65 Z1673 65),Z2386⟩,⟨⟨Z507,Z3318,Z507,Z507⟩,⟨(R u121 (R u90 Z1246 90) 121),(R Z4027 u53 53),(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1847,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨(R u70 Z676 70),Z3578,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1410,Z4128,Z1410,Z1410⟩,Z2011,(R u114 Z2686 114)⟩,⟨⟨(R u114 Z875 114),Z3831,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1541,(R u106 Z2253 106),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2890,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z3884,Z929,Z929⟩,Z1573,Z2280⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3268,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),Z3974,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1752,Z2418⟩,⟨⟨Z552,Z3385,Z552,Z552⟩,⟨(R (R u90 Z1318 90) u122 122),Z4065,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,(R Z1902 u69 69),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u71 Z726 71),Z3656,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1457,Z4156,Z1457,Z1457⟩,Z2060,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u58 Z3064 58),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z3916,Z973,Z973⟩,Z1609,Z2332⟩,⟨⟨(R u65 Z411 65),Z3284,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1144 71),Z3992,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1795,Z2444⟩,⟨⟨(R Z601 u5 5),Z3436,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1356,(R Z4085 u53 53),Z1356,Z1356⟩,(R u70 Z1946 70),(R Z2641 u123 123)⟩,⟨⟨Z771,Z3735,Z771,Z771⟩,Z1490,(R Z2192 u41 41),(R u114 Z2792 114)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u58 Z3177 58),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1000,Z3936,Z1000,Z1000⟩,Z1629,(R u106 Z2366 106)⟩,⟨⟨Z478,Z3306,Z478,Z478⟩,⟨Z1187,Z4012,Z1187,Z1187⟩,Z1828,Z2475⟩,⟨⟨(R u6 Z635 6),Z3510,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1392,Z4104,Z1392,Z1392⟩,(R u7 Z1978 7),(R u114 Z2674 114)⟩,⟨⟨(R u65 Z824 65),Z3791,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1522,Z2229,Z2833⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3234 u59 59) u61 61),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1051 u69 69),Z3954,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1685 65),Z2392⟩,⟨⟨Z516,Z3327,Z516,Z516⟩,⟨(R u121 Z1255 121),Z4031,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1851,(R u121 Z2529 121)⟩,⟨⟨Z686,Z3602,Z686,Z686⟩,⟨(R u90 Z1414 90),Z4132,(R u90 Z1414 90),(R u90 Z1414 90)⟩,Z2019,Z2690⟩,⟨⟨(R u90 Z882 90),Z3859,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1547,Z2257,Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2902,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,Z3897,Z937,Z937⟩,Z1579,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3272,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),Z3978,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1772,Z2422⟩,⟨⟨Z563,Z3401,Z563,Z563⟩,⟨Z1322,Z4071,Z1322,Z1322⟩,(R u6 Z1915 6),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u71 Z732 71),Z3663,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1465,(R Z4160 u53 53),Z1465,Z1465⟩,(R u106 Z2156 106),(R (R Z2778 u50 50) u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3095,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,Z3922,Z977,Z977⟩,Z1613,Z2343⟩,⟨⟨Z448,Z3294,Z448,Z448⟩,⟨(R u71 Z1152 71),Z3998,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1799,Z2460⟩,⟨⟨Z612,Z3446,Z612,Z612⟩,⟨(R Z1370 u123 123),Z4089,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1951 70),(R Z2646 u123 123)⟩,⟨⟨Z781,Z3756,Z781,Z781⟩,(R u90 Z1508 90),(R (R Z2196 u41 41) u59 59),(R u114 Z2797 114)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3199,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,Z3940,Z1004,Z1004⟩,Z1637,Z2371⟩,⟨⟨Z487,Z3310,Z487,Z487⟩,⟨Z1200,Z4017,Z1200,Z1200⟩,Z1834,Z2482⟩,⟨⟨(R u6 Z650 6),Z3519,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u90 Z1402 90),Z4109,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u71 Z1994 71),Z2678⟩,⟨⟨(R u65 Z832 65),Z3823,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1531,Z2233,Z2837⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3246,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1060 6),Z3960,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u106 Z1721 106),Z2398⟩,⟨⟨Z524,Z3337,Z524,Z524⟩,⟨(R u121 Z1261 121),Z4036,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1879,(R u114 Z2570 114)⟩,⟨⟨(R u7 Z695 7),Z3616,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1418,Z4137,Z1418,Z1418⟩,Z2028,Z2729⟩,⟨⟨Z898,Z3863,Z898,Z898⟩,Z1553,(R u106 Z2261 106),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2908,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z947,Z3902,Z947,Z947⟩,Z1584,Z2317⟩,⟨⟨(R u1 Z373 1),Z3276,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),Z3982,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1777,Z2429⟩,⟨⟨Z576,Z3415,Z576,Z576⟩,⟨(R (R Z1344 u25 25) u59 59),Z4075,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1923 6),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z749,Z3696,Z749,Z749⟩,⟨(R Z1477 u125 125),Z4164,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2783⟩⟩,⟨⟨⟨Z141,(R (R Z3099 u122 122) u123 123),Z141,Z141⟩,⟨Z984,Z3928,Z984,Z984⟩,Z1619,Z2357⟩,⟨⟨(R u106 Z454 106),Z3298,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨Z1163,Z4004,Z1163,Z1163⟩,Z1820,Z2465⟩,⟨⟨Z619,Z3472,Z619,Z619⟩,⟨(R Z1374 u123 123),Z4094,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1965 7),Z2654⟩,⟨⟨Z789,Z3760,Z789,Z789⟩,(R u90 Z1512 90),Z2214,Z2812⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3206 u122 122) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1034,Z3944,Z1034,Z1034⟩,(R u1 Z1644 1),Z2382⟩,⟨⟨Z500,Z3314,Z500,Z500⟩,⟨Z1210,Z4022,Z1210,Z1210⟩,Z1839,Z2486⟩,⟨⟨(R u70 Z668 70),Z3572,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1406,Z4123,Z1406,Z1406⟩,(R u71 Z2002 71),Z2682⟩,⟨⟨Z845,Z3827,Z845,Z845⟩,Z1537,Z2243,Z2841⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z3259 u123 123) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z3964,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u106 Z1730 106),Z2409⟩,⟨⟨Z532,Z3372,Z532,Z532⟩,⟨(R u90 Z1300 90),Z4042,(R u90 Z1300 90),(R u90 Z1300 90)⟩,Z1884,(R u114 Z2577 114)⟩,⟨⟨(R u7 Z704 7),Z3620,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1426,(R Z4142 u53 53),Z1426,Z1426⟩,Z2039,Z2738⟩,⟨⟨Z903,Z3874,Z903,Z903⟩,Z1564,(R u106 Z2265 106),Z2869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z2884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,Z3881,Z924,Z924⟩,Z1570,Z2274⟩,⟨⟨Z315,Z3265,Z315,Z315⟩,⟨(R u70 Z1091 70),Z3971,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1748,Z2414⟩,⟨⟨Z549,Z3380,Z549,Z549⟩,⟨(R u90 Z1309 90),Z4047,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1895,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨(R u71 Z720 71),Z3652,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1453 u25 25) u61 61),(R Z4153 u53 53),(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2051,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z958,Z3911,Z958,Z958⟩,Z1593,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z402 65),Z3281,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1130 7),Z3989,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1786,Z2434⟩,⟨⟨Z590,Z3432,Z590,Z590⟩,⟨Z1349,Z4081,Z1349,Z1349⟩,(R u70 Z1940 70),Z2627⟩,⟨⟨Z760,Z3722,Z760,Z760⟩,Z1483,Z2175,Z2788⟩⟩,⟨⟨⟨Z189,Z3158,Z189,Z189⟩,⟨Z995,Z3933,Z995,Z995⟩,Z1625,(R u106 Z2362 106)⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3303,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨Z1176,Z4009,Z1176,Z1176⟩,Z1825,Z2470⟩,⟨⟨(R Z630 u69 69),Z3501,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1383,Z4100,Z1383,Z1383⟩,(R u7 Z1974 7),Z2665⟩,⟨⟨(R u1 Z804 1),Z3784,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u90 Z1518 90),(R (R Z2222 u105 105) u123 123),Z2824⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3231,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,Z3951,Z1043,Z1043⟩,(R u65 Z1676 65),Z2388⟩,⟨⟨Z510,Z3319,Z510,Z510⟩,⟨(R u121 (R u90 Z1249 90) 121),Z4028,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1848,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R u70 Z677 70),Z3579,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1411,Z4129,Z1411,Z1411⟩,Z2013,(R u114 Z2687 114)⟩,⟨⟨(R u90 Z876 90),Z3832,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1543,Z2254,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2891,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,Z3885,Z931,Z931⟩,Z1575,Z2285⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3269,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1099 70),Z3975,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1754,Z2419⟩,⟨⟨Z553,Z3386,Z553,Z553⟩,⟨(R (R u90 Z1319 90) u122 122),Z4067,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,Z1905,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u71 Z727 71),Z3658,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1459,Z4157,Z1459,Z1459⟩,Z2061,Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u58 Z3065 58),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,Z3919,Z974,Z974⟩,Z1610,Z2333⟩,⟨⟨(R Z417 u105 105),Z3291,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1146 71),Z3995,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1796,Z2456⟩,⟨⟨(R Z602 u5 5),Z3437,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1359,Z4086,Z1359,Z1359⟩,(R u70 Z1947 70),(R Z2642 u123 123)⟩,⟨⟨Z775,Z3737,Z775,Z775⟩,Z1496,(R (R Z2193 u41 41) u59 59),Z2793⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3178,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1001,Z3937,Z1001,Z1001⟩,Z1634,(R u106 Z2367 106)⟩,⟨⟨Z480,Z3307,Z480,Z480⟩,⟨Z1193,Z4013,Z1193,Z1193⟩,Z1830,Z2477⟩,⟨⟨(R u6 Z641 6),Z3512,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1393,Z4105,Z1393,Z1393⟩,(R u71 Z1988 71),(R u114 Z2675 114)⟩,⟨⟨(R u65 Z826 65),Z3792,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1523,Z2230,Z2834⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3236 u59 59),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1053 u69 69),Z3955,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1687 u105 105),Z2393⟩,⟨⟨Z519,Z3328,Z519,Z519⟩,⟨(R u121 Z1257 121),Z4033,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1852,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z688 7),Z3613,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u90 Z1415 90),Z4134,(R u90 Z1415 90),(R u90 Z1415 90)⟩,Z2022,Z2691⟩,⟨⟨(R u114 Z884 114),Z3860,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1549,Z2258,Z2856⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2903,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,Z3898,Z939,Z939⟩,Z1581,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3273,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1105,Z3979,Z1105,Z1105⟩,Z1773,Z2424⟩,⟨⟨Z564,Z3403,Z564,Z564⟩,⟨Z1330,(R Z4072 u53 53),Z1330,Z1330⟩,(R u6 Z1918 6),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z735,Z3670,Z735,Z735⟩,⟨Z1466,(R Z4161 u53 53),Z1466,Z1466⟩,(R u106 Z2158 106),(R u114 Z2780 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3096,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z979,Z3923,Z979,Z979⟩,Z1614,Z2345⟩,⟨⟨(R u90 Z450 90),Z3295,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u71 Z1153 71),Z3999,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1804,Z2461⟩,⟨⟨Z613,Z3460,Z613,Z613⟩,⟨(R Z1371 u123 123),Z4090,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1952,Z2647⟩,⟨⟨Z784,Z3757,Z784,Z784⟩,Z1509,Z2201,Z2803⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3200,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3941,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1638,(R u106 Z2372 106)⟩,⟨⟨Z490,Z3311,Z490,Z490⟩,⟨Z1202,Z4018,Z1202,Z1202⟩,Z1835,Z2483⟩,⟨⟨(R u70 Z661 70),Z3524,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u90 Z1403 90),Z4110,(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u71 Z1997 71),Z2679⟩,⟨⟨(R u65 Z834 65),Z3824,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1534,Z2240,Z2838⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3247,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1065 6),Z3961,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u114 Z1722 114),Z2399⟩,⟨⟨Z525,Z3339,Z525,Z525⟩,⟨(R u90 Z1296 90),Z4038,(R u90 Z1296 90),(R u90 Z1296 90)⟩,Z1880,(R u114 Z2571 114)⟩,⟨⟨(R u7 Z697 7),Z3617,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1419,Z4138,Z1419,Z1419⟩,Z2033,Z2730⟩,⟨⟨Z899,Z3864,Z899,Z899⟩,Z1561,(R u106 Z2262 106),Z2861⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2909,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z948,Z3904,Z948,Z948⟩,Z1585,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3277,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z3985,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1778,Z2430⟩,⟨⟨Z577,Z3417,Z577,Z577⟩,⟨(R (R Z1345 u25 25) u59 59),Z4076,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1924 6),Z2621⟩,⟨⟨Z751,Z3716,Z751,Z751⟩,⟨(R Z1478 u125 125),Z4165,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R u106 (R Z2167 u105 105) 106) u122 122),(R u114 Z2784 114)⟩⟩,⟨⟨⟨Z161,(R (R Z3100 u122 122) u123 123),Z161,Z161⟩,⟨Z986,(R Z3929 u53 53),Z986,Z986⟩,Z1620,Z2358⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z3299,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨Z1168,(R Z4005 u53 53),Z1168,Z1168⟩,Z1821,Z2466⟩,⟨⟨Z622,Z3477,Z622,Z622⟩,⟨Z1375,Z4096,Z1375,Z1375⟩,(R u7 Z1967 7),Z2655⟩,⟨⟨Z790,Z3761,Z790,Z790⟩,(R u90 Z1513 90),(R (R Z2217 u105 105) u123 123),Z2813⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3207 u122 122) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1035,Z3945,Z1035,Z1035⟩,(R u1 Z1647 1),Z2383⟩,⟨⟨Z503,Z3315,Z503,Z503⟩,⟨Z1212,Z4023,Z1212,Z1212⟩,Z1840,Z2487⟩,⟨⟨(R u70 Z670 70),Z3574,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1407,Z4124,Z1407,Z1407⟩,(R u71 Z2003 71),Z2683⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z3828,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,Z1538,(R u106 Z2250 106),Z2843⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3260 u123 123) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z3967,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u114 Z1731 114),Z2410⟩,⟨⟨Z533,Z3373,Z533,Z533⟩,⟨(R u90 Z1301 90),(R Z4043 u53 53),(R u90 Z1301 90),(R u90 Z1301 90)⟩,Z1886,(R u114 Z2579 114)⟩,⟨⟨(R u7 Z706 7),Z3632,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1428,Z4143,Z1428,Z1428⟩,Z2042,Z2739⟩,⟨⟨Z905,Z3875,Z905,Z905⟩,Z1565,Z2266,Z2875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z2885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z3882,Z926,Z926⟩,Z1571,Z2276⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3266,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1093 70),Z3972,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1749,Z2415⟩,⟨⟨Z550,Z3382,Z550,Z550⟩,⟨(R u90 Z1312 90),Z4063,(R u90 Z1312 90),(R u90 Z1312 90)⟩,(R Z1900 u69 69),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨(R u71 Z721 71),Z3653,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4154,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2054,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u58 (R u57 Z2947 57) 58),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z961,Z3912,Z961,Z961⟩,Z1595,Z2329⟩,⟨⟨(R u65 Z405 65),Z3282,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1139 71),Z3990,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1789,Z2435⟩,⟨⟨Z596,Z3433,Z596,Z596⟩,⟨Z1350,Z4082,Z1350,Z1350⟩,(R u70 Z1941 70),Z2630⟩,⟨⟨Z761,Z3724,Z761,Z761⟩,Z1484,Z2188,(R u114 Z2790 114)⟩⟩,⟨⟨⟨Z190,(R u58 Z3175 58),Z190,Z190⟩,⟨Z998,Z3934,Z998,Z998⟩,Z1626,Z2363⟩,⟨⟨Z474,Z3304,Z474,Z474⟩,⟨Z1178,Z4010,Z1178,Z1178⟩,Z1826,Z2472⟩,⟨⟨(R Z631 u69 69),Z3505,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1384,Z4101,Z1384,Z1384⟩,(R u7 Z1976 7),Z2666⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3787,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u90 Z1519 90),Z2223,(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3232 u59 59) u61 61),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1045,Z3952,Z1045,Z1045⟩,(R u65 Z1679 65),Z2389⟩,⟨⟨Z512,Z3320,Z512,Z512⟩,⟨(R u121 (R u90 Z1251 90) 121),Z4029,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1849,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z679 70),Z3591,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u90 Z1412 90),Z4130,(R u90 Z1412 90),(R u90 Z1412 90)⟩,Z2016,(R u114 Z2688 114)⟩,⟨⟨(R u114 Z878 114),Z3854,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1544,Z2255,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2896,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,Z3886,Z933,Z933⟩,Z1576,Z2291⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3270,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),Z3976,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1760,Z2420⟩,⟨⟨Z554,Z3388,Z554,Z554⟩,⟨(R (R u90 Z1320 90) u122 122),Z4068,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,(R u6 Z1909 6),Z2594⟩,⟨⟨(R u71 Z729 71),Z3660,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1460,(R Z4158 u53 53),Z1460,Z1460⟩,Z2062,Z2767⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u58 Z3068 58),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z975,Z3920,Z975,Z975⟩,Z1611,Z2337⟩,⟨⟨Z421,Z3292,Z421,Z421⟩,⟨(R u71 Z1148 71),Z3996,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1797,Z2458⟩,⟨⟨Z609,Z3439,Z609,Z609⟩,⟨Z1360,Z4087,Z1360,Z1360⟩,(R u70 Z1949 70),(R Z2644 u123 123)⟩,⟨⟨Z777,Z3741,Z777,Z777⟩,Z1497,(R (R Z2194 u41 41) u59 59),Z2794⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3182 u61 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,Z3938,Z1002,Z1002⟩,Z1635,(R u106 Z2368 106)⟩,⟨⟨Z481,Z3308,Z481,Z481⟩,⟨Z1194,Z4014,Z1194,Z1194⟩,Z1831,Z2478⟩,⟨⟨(R u6 Z647 6),Z3514,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1394,Z4107,Z1394,Z1394⟩,(R u71 Z1991 71),(R u114 Z2676 114)⟩,⟨⟨(R u65 Z828 65),Z3813,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u90 Z1525 90),Z2231,Z2835⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1056 u69 69),Z3956,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1693,Z2394⟩,⟨⟨Z521,Z3333,Z521,Z521⟩,⟨(R u121 Z1258 121),Z4034,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1863,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z691 7),Z3614,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u90 Z1416 90),(R Z4135 u53 53),(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z2023,Z2693⟩,⟨⟨(R u114 (R u90 Z886 90) 114),Z3861,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,Z1550,Z2259,Z2857⟩⟩⟩,⟨⟨⟨⟨Z35,Z2906,Z35,Z35⟩,⟨Z942,Z3900,Z942,Z942⟩,Z1582,Z2304⟩,⟨⟨Z368,Z3274,Z368,Z368⟩,⟨Z1110,Z3980,Z1110,Z1110⟩,Z1774,Z2425⟩,⟨⟨Z574,Z3412,Z574,Z574⟩,⟨Z1339,Z4073,Z1339,Z1339⟩,(R u6 Z1920 6),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z739,Z3689,Z739,Z739⟩,⟨Z1471,Z4162,Z1471,Z1471⟩,(R u106 Z2161 106),Z2781⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3097,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z980,Z3924,Z980,Z980⟩,Z1617,(R Z2351 u42 42)⟩,⟨⟨(R u106 Z451 106),Z3296,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u71 Z1155 71),Z4000,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1805,Z2462⟩,⟨⟨Z616,Z3463,Z616,Z616⟩,⟨(R Z1372 u123 123),Z4092,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1958,Z2652⟩,⟨⟨Z786,Z3758,Z786,Z786⟩,Z1510,Z2203,Z2806⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3204,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1031,Z3942,Z1031,Z1031⟩,Z1639,(R u106 Z2374 106)⟩,⟨⟨Z493,Z3312,Z493,Z493⟩,⟨Z1204,Z4019,Z1204,Z1204⟩,Z1836,Z2484⟩,⟨⟨(R u70 Z664 70),Z3545,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u90 Z1404 90),Z4111,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u71 Z1999 71),Z2680⟩,⟨⟨(R u65 Z835 65),Z3825,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1535,Z2241,Z2839⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3257,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z3962,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u106 Z1724 106),Z2401⟩,⟨⟨Z526,Z3341,Z526,Z526⟩,⟨(R u90 Z1297 90),Z4039,(R u90 Z1297 90),(R u90 Z1297 90)⟩,Z1881,(R u114 Z2573 114)⟩,⟨⟨(R u7 Z700 7),Z3618,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1420,Z4139,Z1420,Z1420⟩,Z2034,Z2733⟩,⟨⟨Z900,Z3866,Z900,Z900⟩,Z1562,(R u106 Z2263 106),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2910,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z949,Z3906,Z949,Z949⟩,Z1586,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3278,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u7 Z1124 7),Z3986,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1780,Z2431⟩,⟨⟨Z578,Z3422,Z578,Z578⟩,⟨(R (R Z1346 u25 25) u59 59),Z4077,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u6 Z1925 6),Z2623⟩,⟨⟨Z752,Z3718,Z752,Z752⟩,⟨(R Z1479 u125 125),Z4166,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u114 Z2785 114)⟩⟩,⟨⟨⟨Z162,(R (R Z3101 u122 122) u123 123),Z162,Z162⟩,⟨Z987,(R Z3930 u53 53),Z987,Z987⟩,Z1621,Z2359⟩,⟨⟨(R u90 Z459 90),Z3300,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨Z1170,(R Z4006 u53 53),Z1170,Z1170⟩,Z1822,Z2467⟩,⟨⟨Z625,Z3489,Z625,Z625⟩,⟨Z1380,(R Z4097 u53 53),Z1380,Z1380⟩,(R u7 Z1968 7),Z2656⟩,⟨⟨Z791,Z3762,Z791,Z791⟩,(R u90 Z1514 90),(R (R Z2219 u105 105) u123 123),Z2814⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3209 u122 122) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1037,Z3946,Z1037,Z1037⟩,(R u1 Z1653 1),Z2384⟩,⟨⟨Z504,Z3316,Z504,Z504⟩,⟨Z1213,Z4024,Z1213,Z1213⟩,Z1842,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u70 Z673 70),Z3575,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1408,Z4126,Z1408,Z1408⟩,(R u71 Z2004 71),(R u114 Z2684 114)⟩,⟨⟨Z872,Z3829,Z872,Z872⟩,Z1539,(R u106 Z2251 106),Z2844⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3262 u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),Z3968,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u114 (R u106 Z1733 106) 114),Z2411⟩,⟨⟨Z534,Z3375,Z534,Z534⟩,⟨(R u90 Z1303 90),Z4044,(R u90 Z1303 90),(R u90 Z1303 90)⟩,Z1889,(R u114 Z2580 114)⟩,⟨⟨Z709,Z3641,Z709,Z709⟩,⟨(R (R Z1450 u25 25) u61 61),Z4144,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2043,Z2742⟩,⟨⟨Z907,Z3876,Z907,Z907⟩,Z1566,Z2267,Z2878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
