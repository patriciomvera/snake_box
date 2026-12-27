import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1650134 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 123156577386536) (lf 141841429446674) (lf 141841429446674)) (lf 1080969475564863656) (lf 123709085556937) (lf 111225898279994892218925104)) (node (lf 102815008776339) (lf 4362575917) (lf 6510321755) (lf 115457101795695841518534718)) (node (lf 2751766563) (lf 5033746499) (lf 876643) (lf 3211553)) (node (lf 129204361715875) (lf 12175328513094859710530) (lf 129758144315562) (lf 3375461))) (node (node (node (lf 148439304618014) (lf 109963645616186) (lf 148439304618014) (lf 148439304618014)) (lf 1387141673934684180) (lf 6241804309) (lf 1007699)) (node (lf 10805813403) (lf 69823216705583) (lf 53332690034767) (lf 70927023611969)) (node (lf 56628003266595) (lf 13691822274) (lf 61029942616135) (lf 3359031)) (node (lf 11879686315) (lf 7315529805) (lf 131957302050988) (lf 3309935))) (node (node (node (lf 1220629) (lf 117661166649416) (lf 1220629) (lf 1220629)) (lf 4362543159) (lf 122609976533143) (lf 1908921)) (node (lf 6375596055) (lf 105015911309471) (lf 123710025162911) (lf 3187075)) (node (lf 1035927981531660455) (lf 127007486173379) (lf 7584161895) (lf 3547567)) (node (lf 7449468971) (lf 5436465227) (lf 69826438291535) (lf 3375485))) (node (node (node (lf 100066162565266) (lf 131956025983066) (lf 100066162565266) (lf 100066162565266)) (lf 103916399583387) (lf 52233044189259) (lf 8657936477)) (node (lf 1297071879269629980) (lf 106115691389105) (lf 53332689952801) (lf 3260685)) (node (lf 8560118009301034123428) (lf 128107668906183) (lf 16175145129) (lf 3473749)) (node (lf 62125695672361) (lf 16040845519) (lf 140203773485231) (lf 1523770)))) (node (node (node (node (lf 13020446866) (lf 139649252048936) (lf 13020446866) (lf 13020446866)) (lf 417811) (lf 1008921229322191048) (lf 141303419347153)) (node (lf 837756402579759250) (lf 106115557187741) (lf 794717) (lf 140203773386943)) (node (lf 3020234789) (lf 13624729795) (lf 6913024067) (lf 3424553)) (node (lf 1053937981860438178) (lf 120410416439491) (lf 7584194667) (lf 3506533))) (node (node (node (lf 13825851550) (lf 126456320278586) (lf 13825851550) (lf 13825851550)) (lf 93696104730989123407855654) (lf 1531274456747098180) (lf 679987)) (node (lf 10805813397) (lf 96111964126363120197550110) (lf 69825498701903) (lf 70926084087873)) (node (lf 96218610196643) (lf 56630687899719) (lf 108203214755541699262988326) (lf 3522871)) (node (lf 11879686309) (lf 14027432139) (lf 62129856929895) (lf 3457393))) (node (node (node (lf 237589) (lf 128656283091016) (lf 237589) (lf 237589)) (lf 106115288719529) (lf 122060220711062) (lf 17248755897)) (node (lf 12819112095) (lf 140200551833775) (lf 140202699612375) (lf 3326211)) (node (lf 57728186064937) (lf 1035941177416278210) (lf 62129454243881) (lf 3424585)) (node (lf 11879702699) (lf 7449731147) (lf 140203907735787) (lf 3473789))) (node (node (node (lf 32437539397651) (lf 131956428636256) (lf 32437539397651) (lf 32437539397651)) (lf 855787295844155546) (lf 104576584816600607743361050) (lf 1711438235333001276)) (node (lf 105563922088092) (lf 106115557105825) (lf 106390194929471083827036192) (lf 3211535)) (node (lf 8560118009301034107016) (lf 128107668971721) (lf 61030076801099) (lf 3424599)) (node (lf 106114751783085) (lf 62128917192783) (lf 9372026984762366017710) (lf 1785946)))) (node (node (node (node (lf 1638537) (lf 117659958689846) (lf 1638537) (lf 1638537)) (lf 3959840803) (lf 712787) (lf 9445818464107209818288)) (node (lf 1946378261) (lf 105565801250972) (lf 761933) (lf 1153061708313116862)) (node (lf 94569275629730) (lf 565315) (lf 7315677221) (lf 3178801)) (node (lf 3020251173) (lf 1053955576194228418) (lf 7584194637) (lf 3457383))) (node (node (node (lf 3422724115) (lf 109964048269376) (lf 3422724115) (lf 3422724115)) (lf 105015777091735) (lf 1531274456746983444) (lf 8523800631)) (node (lf 14832345237) (lf 106115691405471) (lf 69825364418639) (lf 141304358904001)) (node (lf 127005338443943) (lf 12027736546106405347394) (lf 128108608413863) (lf 3522875)) (node (lf 15906218149) (lf 14027432133) (lf 69826572574823) (lf 3424627))) (node (node (node (lf 47832446984211) (lf 123159664394326) (lf 47832446984211) (lf 47832446984211)) (lf 105565532897448) (lf 53332287348809) (lf 1007707)) (node (lf 14966579355) (lf 9371810785588751548574) (lf 140202699579599) (lf 3482023)) (node (lf 101716168335525) (lf 44535120453701) (lf 7047028777) (lf 3195211)) (node (lf 11745452199) (lf 14027448519) (lf 132507192058063) (lf 3383707))) (node (node (node (lf 50031738707987) (lf 139653412798566) (lf 50031738707987) (lf 50031738707987)) (lf 4362575931) (lf 121510733373595) (lf 2089087)) (node (lf 3422871587) (lf 9445602264933595545760) (lf 123709622460577) (lf 3326223)) (node (lf 58827831861283) (lf 8560262138234951729288) (lf 109412288167125515646877738) (lf 3391835)) (node (lf 106114751766697) (lf 62128917192777) (lf 9372022478413690945710) (lf 1966192)))) (node (node (node (node (lf 1417373) (lf 128655075131446) (lf 1417373) (lf 1417373)) (lf 3422855189) (lf 6107619411) (lf 974947)) (node (lf 6241394717) (lf 69823350956087) (lf 121510666272924) (lf 8658083937)) (node (lf 1368103) (lf 630853) (lf 1603338648525766692) (lf 3424565)) (node (lf 4094042157) (lf 5167996997) (lf 892973) (lf 3391851))) (node (node (node (lf 10134659219) (lf 126456722931776) (lf 10134659219) (lf 10134659219)) (lf 101167352037526) (lf 103367511432038939215151126) (lf 2105577)) (node (lf 6375612447) (lf 140200686117047) (lf 140202833862875) (lf 17248821441)) (node (lf 127005875298467) (lf 118211393167559) (lf 127558852591782) (lf 3375425)) (node (lf 3288719399) (lf 15906480325) (lf 69826572574767) (lf 3252619))) (node (node (node (lf 100615985488019) (lf 139652339056726) (lf 100615985488019) (lf 100615985488019)) (lf 94905178124558541550665770) (lf 14564384969) (lf 8523833403)) (node (lf 8191210140627843104918) (lf 1581121) (lf 9371950412022486253726) (lf 3227913)) (node (lf 101716168319113) (lf 128106595147973) (lf 15638257865) (lf 3342673)) (node (lf 16040452263) (lf 14966972619) (lf 140203773485287) (lf 3506559))) (node (node (lf 102815008792731) (lf 499771) (lf 122060556427418) (lf 115457138711704186634747966)) (node (lf 11476967587) (lf 1597507) (lf 9445746397716005126304) (lf 3162395)) (node (lf 102815948431523) (lf 58829040083011) (lf 131407411765419) (lf 3408225)) (node (lf 864788446912544936) (lf 132505178595533) (lf 111225898279995991999184976) (lf 105564391079976))))) (node (node (node (node (node (lf 1335443) (lf 126455112319016) (lf 1335443) (lf 1335443)) (lf 450611) (lf 132505178579145) (lf 141303419363561)) (node (lf 120407194820755) (lf 499757) (lf 6510321755) (lf 141304358887647)) (node (lf 2751766563) (lf 6644392003) (lf 811075) (lf 3277089)) (node (lf 129205167055019) (lf 120410416455883) (lf 130857655943338) (lf 3391845))) (node (node (node (lf 1433759) (lf 117660227125306) (lf 1433759) (lf 1433759)) (lf 1499191) (lf 5570600981) (lf 1007667)) (node (lf 10537361557) (lf 69823216705567) (lf 69825498701915) (lf 8657969249)) (node (lf 56628540137507) (lf 13691846853) (lf 61029808365607) (lf 3408183)) (node (lf 11611234469) (lf 6241755205) (lf 130307833036972) (lf 3375473))) (node (node (node (lf 1946329107) (lf 119860189937736) (lf 1946329107) (lf 1946329107)) (lf 3825655849) (lf 122060287959238) (lf 1777849)) (node (lf 6375858207) (lf 140200551866551) (lf 140202833862863) (lf 3195139)) (node (lf 1035927981531652258) (lf 127008023044291) (lf 7047274569) (lf 3211591)) (node (lf 4228243495) (lf 6376005711) (lf 69826438291503) (lf 3391869))) (node (node (node (lf 117658348609682) (lf 139652607492186) (lf 117658348609682) (lf 117658348609682)) (lf 105015911211163) (lf 51133398212635) (lf 7315628093)) (node (lf 1297089471455674396) (lf 106115691389089) (lf 106390194929471084095537232) (lf 3293453)) (node (lf 8560081976655523119240) (lf 119310502125705) (lf 15638012073) (lf 3490133)) (node (lf 62126769446953) (lf 8781650092566125297862) (lf 140203773452495) (lf 1572928)))) (node (node (node (node (lf 17717067785) (lf 102266795671606) (lf 17717067785) (lf 17717067785)) (lf 3959873587) (lf 1080978823360118984) (lf 9445818464107210014928)) (node (lf 981871590655615122) (lf 105565801365676) (lf 6510321693) (lf 140754603065566)) (node (lf 335909) (lf 111063963566275) (lf 6913024035) (lf 3195179)) (node (lf 1053944579064430763) (lf 129207314800843) (lf 893035) (lf 3359079))) (node (node (node (lf 1204243) (lf 128655343566906) (lf 1204243) (lf 1204243)) (lf 93696104730989123407855638) (lf 1531274456747098132) (lf 13651140118577370775602)) (node (lf 12684894365) (lf 96114251527134608856825886) (lf 69825498701855) (lf 17249067249)) (node (lf 100616656707747) (lf 56630687883331) (lf 108203214782563847118569510) (lf 3359035)) (node (lf 12685025453) (lf 13758980293) (lf 69826572574827) (lf 3482023))) (node (node (node (lf 10470203538) (lf 131954818023496) (lf 10470203538) (lf 10470203538)) (lf 12953526455) (lf 1777753) (lf 140753059381432)) (node (lf 14966595743) (lf 140200551833759) (lf 122610245099679) (lf 3350935)) (node (lf 89464347826477860678582308) (lf 1035945575865450695) (lf 57731273269289) (lf 3457353)) (node (lf 11879702695) (lf 6375989319) (lf 132507192090831) (lf 3506557))) (node (node (node (lf 50029725442067) (lf 139653010145376) (lf 50029725442067) (lf 50029725442067)) (lf 103366643761306) (lf 104576584825607806998102042) (lf 14020102023849020457020)) (node (lf 123156108132508) (lf 106115288670369) (lf 106390194929469984315408416) (lf 3244303)) (node (lf 1400875) (lf 8560262142083443769540) (lf 61030076801067) (lf 3473751)) (node (lf 106114751783081) (lf 53331750395977) (lf 8855513644349823500462) (lf 1835104)))) (node (node (node (node (lf 368669) (lf 119858981978166) (lf 368669) (lf 368669)) (lf 3825623077) (lf 745555) (lf 9445818464106941382832)) (node (lf 6241361947) (lf 1564735) (lf 761885) (lf 140203706269886)) (node (lf 11275640994) (lf 5167980613) (lf 6644342821) (lf 3211569)) (node (lf 4094009387) (lf 1053962173398212802) (lf 7584194605) (lf 3506535))) (node (node (node (lf 3422740499) (lf 117660629778496) (lf 3422740499) (lf 3422740499)) (lf 105015642742935) (lf 1761367) (lf 7986798679)) (node (lf 14832607389) (lf 140200686117051) (lf 105784551419033653416149022) (lf 141304358772929)) (node (lf 127005875314855) (lf 113812943986883) (lf 131407143297191) (lf 3162431)) (node (lf 15906349229) (lf 14832771277) (lf 62129856897103) (lf 3473779))) (node (node (node (lf 47832447049751) (lf 126458199326806) (lf 47832447049751) (lf 47832447049751)) (lf 1531963) (lf 6510288969) (lf 1007675)) (node (lf 12819095703) (lf 9371810785588751483038) (lf 140202699579551) (lf 3514795)) (node (lf 101716705222823) (lf 57729796874311) (lf 62129453998121) (lf 3342667)) (node (lf 12819226795) (lf 14966989007) (lf 132507192058031) (lf 3408255))) (node (node (node (lf 10404224882845128286226) (lf 131957099724906) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362575931) (lf 122610245001371) (lf 70927023726687)) (node (lf 3422904355) (lf 9445602264933595480224) (lf 9445746397716005191888) (lf 3522835)) (node (lf 10994520702001000833058) (lf 8560262142083443769480) (lf 131407546245323) (lf 3440987)) (node (lf 132503030833321) (lf 12396644407632502292552) (lf 1974385) (lf 2080894)))) (node (node (node (node (lf 1679517) (lf 131953610063926) (lf 1679517) (lf 1679517)) (lf 1387141674337452068) (lf 5839151171) (lf 974931)) (node (lf 4093878293) (lf 69823350956079) (lf 123160135041180) (lf 8658083905)) (node (lf 56627600613411) (lf 112713432342723) (lf 1603340847549022244) (lf 3473717)) (node (lf 7315267629) (lf 7315497035) (lf 132507057873101) (lf 3441003))) (node (node (node (lf 10403094675) (lf 128655746220096) (lf 10403094675) (lf 10403094675)) (lf 855785096552431766) (lf 103367511405016791359471638) (lf 2105561)) (node (lf 4228112411) (lf 140200686117039) (lf 123710025195679) (lf 141303419248833)) (node (lf 127005875364007) (lf 127007486189767) (lf 1071984270166769830) (lf 3408193)) (node (lf 4228259887) (lf 15906611405) (lf 69826438324327) (lf 3449251))) (node (node (node (lf 118208171532435) (lf 123159932829786) (lf 118208171532435) (lf 118208171532435)) (lf 94905178124558541550665754) (lf 15101272265) (lf 8255266907)) (node (lf 1318945) (lf 35738356162593) (lf 1843297) (lf 3178765)) (node (lf 128105521160357) (lf 110514274869385) (lf 15638257833) (lf 3375445)) (node (lf 16040583343) (lf 16040714443) (lf 131407411994831) (lf 3539327))) (node (node (lf 120407194837147) (lf 4094124077) (lf 120960977551514) (lf 115457138711704186634616894)) (node (lf 11476983971) (lf 4765294659) (lf 9445746397715736690848) (lf 3195163)) (node (lf 129204227498147) (lf 58829979623499) (lf 130857723322570) (lf 3440993)) (node (lf 1080961229026328744) (lf 123709085573321) (lf 111225898279995991999184944) (lf 109962437656616))))) (node (node (node (node (node (lf 1597587) (lf 128654135607336) (lf 1597587) (lf 1597587)) (lf 483379) (lf 132506252353741) (lf 132507192074449)) (node (lf 120409073901723) (lf 499741) (lf 761947) (lf 141304358887615)) (node (lf 303139) (lf 13356277955) (lf 811043) (lf 3227943)) (node (lf 129205167022243) (lf 120410282221763) (lf 1941613) (lf 3424613))) (node (node (node (lf 1695903) (lf 119859250413626) (lf 1695903) (lf 1695903)) (lf 34638441930775) (lf 5973254165) (lf 811091)) (node (lf 12684861595) (lf 69823216672815) (lf 69825498701911) (lf 8657969217)) (node (lf 56628540203047) (lf 1630279) (lf 108203214782563847118798918) (lf 3424567)) (node (lf 12684992683) (lf 7315497029) (lf 131957301805228) (lf 3408241))) (node (node (node (lf 1946329107) (lf 123158724870216) (lf 1946329107) (lf 1946329107)) (lf 35737953558569) (lf 122060287959190) (lf 17248887001)) (node (lf 10805829787) (lf 140200551866543) (lf 140202833862815) (lf 3219847)) (node (lf 1384489) (lf 127008023109831) (lf 7047274537) (lf 3342663)) (node (lf 7449468967) (lf 7449747535) (lf 110620845065368920025317422) (lf 3416479))) (node (node (node (lf 117659959279767) (lf 126458870415456) (lf 117659959279767) (lf 117659959279767)) (lf 104466222637226) (lf 104576584825608357357961290) (lf 1711438235333132380)) (node (lf 123708011454623) (lf 141300197744825) (lf 106390194929471084095537184) (lf 3326221)) (node (lf 8560118005452542083208) (lf 128107132035269) (lf 1080992019110232232) (lf 3359063)) (node (lf 11215908654132681343016) (lf 1712209) (lf 140203773452463) (lf 1638472)))) (node (node (node (node (lf 17717329929) (lf 105565330604086) (lf 17717329929) (lf 17717329929)) (lf 3691405347) (lf 1080987069898670284) (lf 9445818464107210014896)) (node (lf 1286173) (lf 105565801365660) (lf 6510321741) (lf 140754603065534)) (node (lf 368677) (lf 1613893) (lf 7181459523) (lf 3260715)) (node (lf 1053944579064422562) (lf 129207314768067) (lf 7315742797) (lf 3408231))) (node (node (node (lf 1543675923) (lf 131953878499386) (lf 1543675923) (lf 1543675923)) (lf 93696104703966975552176150) (lf 1531272257321074708) (lf 8523800679)) (node (lf 14832378013) (lf 106115691405495) (lf 69825364451415) (lf 17249067233)) (node (lf 127004935774371) (lf 56630687948871) (lf 131407277777095) (lf 3391803)) (node (lf 15906250925) (lf 14832738507) (lf 62129856929871) (lf 3359091))) (node (node (node (lf 1278101) (lf 139651399532616) (lf 1278101) (lf 1278101)) (lf 12416639145) (lf 6510288983) (lf 1040507)) (node (lf 10671579287) (lf 7084410014100092207262) (lf 140202699612367) (lf 3416479)) (node (lf 89464347790445215167578120) (lf 1035945575865442498) (lf 7584161865) (lf 3490121)) (node (lf 12819243183) (lf 7449862223) (lf 132507192090799) (lf 3539325))) (node (node (node (lf 50031738724379) (lf 128658296356966) (lf 50031738724379) (lf 50031738724379)) (lf 104466155389082) (lf 122610379350219) (lf 1711434935858593852)) (node (lf 2617548835) (lf 7121298999747529801888) (lf 123710025212065) (lf 3260687)) (node (lf 32438613270563) (lf 7969930299079227113608) (lf 109412288176133265261609034) (lf 3490135)) (node (lf 132503030849705) (lf 62127843418185) (lf 9372026984762365821102) (lf 1884262)))) (node (node (node (node (lf 630829) (lf 123157516910646) (lf 630829) (lf 630829)) (lf 4094058533) (lf 680003) (lf 9445818463007429755056)) (node (lf 2214830101) (lf 35738356244535) (lf 123709890977997) (lf 2105473)) (node (lf 11544076450) (lf 5167980613) (lf 1603340847951921220) (lf 3375413)) (node (lf 7315234859) (lf 1679437) (lf 7584194605) (lf 3539303))) (node (node (node (lf 5570224147) (lf 119859653066816) (lf 5570224147) (lf 5570224147)) (lf 104465954168998) (lf 103367511432038939215151174) (lf 7986798647)) (node (lf 2214846491) (lf 106115691372719) (lf 123710025195735) (lf 17248952545)) (node (lf 100617059360931) (lf 118210990497987) (lf 130857454854342) (lf 3277119)) (node (lf 8707709976289488486564) (lf 15906513101) (lf 62129856897071) (lf 3506547))) (node (node (node (lf 1252030385236402194) (lf 128657222615126) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 34638710399019) (lf 123709622509769) (lf 8523833451)) (node (lf 14966579351) (lf 9371810785588483047582) (lf 8265145767599913156766) (lf 3547567)) (node (lf 97318121824393) (lf 99135754527527676485877828) (lf 16175145191) (lf 3178833)) (node (lf 16040452267) (lf 16040730831) (lf 140203907735759) (lf 3441023))) (node (node (node (lf 10404368998033204142098) (lf 139653681234026) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094124077) (lf 122060556427466) (lf 69826438225983)) (node (lf 6644129827) (lf 9445602264933327044768) (lf 8302034753247350751392) (lf 3227927)) (node (lf 10994736874783114616866) (lf 8560262142083443753096) (lf 131407546245291) (lf 3318163)) (node (lf 132504104607917) (lf 12396716465226540220488) (lf 62129856946257) (lf 100066832859176)))) (node (node (node (node (lf 1679533) (lf 139650191573046) (lf 1679533) (lf 1679533)) (lf 1387141674337452052) (lf 5973368853) (lf 974899)) (node (lf 6241361941) (lf 69823350956063) (lf 1826911) (lf 70927023743073)) (node (lf 56628003282983) (lf 112163609419970) (lf 1603340847951675428) (lf 3506485)) (node (lf 4094009381) (lf 5436448837) (lf 132507057873069) (lf 3457387))) (node (node (node (lf 10403111059) (lf 131954281152576) (lf 10403111059) (lf 10403111059)) (lf 104465886920854) (lf 122610110881991) (lf 2105529)) (node (lf 6375596059) (lf 140200686117023) (lf 123710025162959) (lf 1157564758318907584)) (node (lf 819750800968704162) (lf 127008023060679) (lf 130857387475110) (lf 3440961)) (node (lf 7449485359) (lf 8707854109071898132676) (lf 69826438324303) (lf 3187075))) (node (node (node (lf 118209782145171) (lf 126458467762266) (lf 118209782145171) (lf 118209782145171)) (lf 94905178115550791936065562) (lf 123159866687688) (lf 8255266875)) (node (lf 53330676293663) (lf 96718788228421268288241712) (lf 53332690051153) (lf 3195149)) (node (lf 101716705222793) (lf 119311039013063) (lf 128108608430249) (lf 3391829)) (node (lf 8781505959783715651750) (lf 14966972615) (lf 131407411994799) (lf 1376296))) (node (node (lf 120407060603027) (lf 4362575917) (lf 122060489179290) (lf 115457138711704186097745982)) (node (lf 93469629776035) (lf 5033730115) (lf 9445746396616225063072) (lf 3277083)) (node (lf 129205167038635) (lf 58829979607107) (lf 130857723322538) (lf 3490145)) (node (lf 1080969475564880044) (lf 132505178595529) (lf 111225898279995991998988336) (lf 117659019165736))))) (node (node (node (node (node (lf 1597603) (lf 131952670539816) (lf 1597603) (lf 1597603)) (lf 417827) (lf 132506252353737) (lf 141303419363505)) (node (lf 120409073868947) (lf 106115557187757) (lf 6510321741) (lf 141304358756543)) (node (lf 3020234789) (lf 13624713411) (lf 7181492323) (lf 3408169)) (node (lf 837765199746654370) (lf 129207314784459) (lf 7584194667) (lf 3457381))) (node (node (node (lf 1695919) (lf 123157785346106) (lf 1695919) (lf 1695919)) (lf 34638307680279) (lf 6241689621) (lf 811059)) (node (lf 14832345243) (lf 69823216672799) (lf 53332690001951) (lf 8657838145)) (node (lf 10847144912193109418018) (lf 56630151028807) (lf 108203214782563847118798886) (lf 3473719)) (node (lf 15906218155) (lf 7315628109) (lf 1957999) (lf 3441009))) (node (node (node (lf 172051) (lf 126457259802696) (lf 172051) (lf 172051)) (lf 4362543145) (lf 118761685827734) (lf 17248886969)) (node (lf 10805829783) (lf 140200551866527) (lf 122610245099727) (lf 3227907)) (node (lf 26940786663461) (lf 963883583378350274) (lf 62129454243913) (lf 3408201)) (node (lf 7449600047) (lf 5302214727) (lf 132507192090855) (lf 3441021))) (node (node (node (lf 1269787) (lf 128657893703776) (lf 1269787) (lf 1269787)) (lf 104466222637210) (lf 104576584825608357357961242) (lf 1711438235333132348)) (node (lf 123708011454621) (lf 106115691323553) (lf 106390194929471084095471648) (lf 3162383)) (node (lf 8560118009301034123400) (lf 128107668906181) (lf 1925227) (lf 3408215)) (node (lf 11216124835161333678124) (lf 53331750412361) (lf 9372026984762366017742) (lf 1753174)))) (node (node (node (node (lf 1376393) (lf 109963377180726) (lf 1376393) (lf 1376393)) (lf 3691405331) (lf 1080987069898670280) (lf 8892402629997261095088)) (node (lf 2214830107) (lf 103916332482716) (lf 6510321693) (lf 140754602934462)) (node (lf 95119098552483) (lf 4899512387) (lf 7315677253) (lf 3309867)) (node (lf 1417261) (lf 981897982156300482) (lf 925805) (lf 3424615))) (node (node (node (lf 1812111379) (lf 139650460008506) (lf 1812111379) (lf 1812111379)) (lf 93696104730988573316399126) (lf 1531274456344330260) (lf 8523800663)) (node (lf 12684861589) (lf 106115691405487) (lf 69825364451359) (lf 17249067201)) (node (lf 100617059377319) (lf 12027664488512367419458) (lf 131407277777063) (lf 3440955)) (node (lf 12684992677) (lf 15906480331) (lf 62129856929839) (lf 3391859))) (node (node (node (lf 1237015) (lf 119861129461846) (lf 1237015) (lf 1237015)) (lf 12953526441) (lf 5973401673) (lf 1007723)) (node (lf 12819095707) (lf 9371810785588751548590) (lf 140202699612319) (lf 3449251)) (node (lf 97318121824421) (lf 1646665) (lf 7584161833) (lf 3162443)) (node (lf 16040468655) (lf 14027448523) (lf 140203907735783) (lf 3359103))) (node (node (node (lf 32437673615379) (lf 131956831289446) (lf 32437673615379) (lf 32437673615379)) (lf 1548349) (lf 122610379350171) (lf 1711438234393477180)) (node (lf 2885984291) (lf 9445602264933595545776) (lf 123710025113761) (lf 3293455)) (node (lf 58827831877675) (lf 8560226109437932765320) (lf 109412288176133265261609002) (lf 3359067)) (node (lf 132504104607919) (lf 62128917192781) (lf 9372026984762097385646) (lf 1917034)))) (node (node (node (node (lf 147339658756124) (lf 126456051843126) (lf 147339658756124) (lf 147339658756124)) (lf 4094058517) (lf 679955) (lf 1007735)) (node (lf 4093911069) (lf 69823350956091) (lf 123709890977949) (lf 8658083953)) (node (lf 11544101029) (lf 598085) (lf 1603340847951921188) (lf 3391797)) (node (lf 3288703013) (lf 5436448843) (lf 893005) (lf 3359083))) (node (node (node (lf 82814444134824463330082835) (lf 123158187999296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 104465954168982) (lf 103366625961301253300994070) (lf 7986667575)) (node (lf 4228128799) (lf 106115691372703) (lf 123710025195727) (lf 17248952513)) (node (lf 127005338427555) (lf 127007083520195) (lf 130857454854310) (lf 3350935)) (node (lf 1433647) (lf 14832738501) (lf 69826572574799) (lf 3539315))) (node (node (node (lf 1252047977422446610) (lf 131955757547606) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 34638576115739) (lf 15101272279) (lf 8523833435)) (node (lf 14966841503) (lf 9371806279240076607646) (lf 9371954918370892693662) (lf 3383707)) (node (lf 101716705222821) (lf 99135754527527676485861384) (lf 132506789404841) (lf 3211601)) (node (lf 12819226791) (lf 13893198023) (lf 140203907735727) (lf 3473791))) (node (node (node (lf 87421711769747) (lf 139654083887216) (lf 87421711769747) (lf 87421711769747)) (lf 4094124061) (lf 999920078253801626) (lf 115457138711704186634747998)) (node (lf 11208532131) (lf 9445602263833815416992) (lf 9445746397716005191840) (lf 3277079)) (node (lf 102816082665643) (lf 1663051) (lf 130307900137643) (lf 3342687)) (node (lf 132504104607913) (lf 12396716473473078771788) (lf 62129856913489) (lf 102265856147496)))) (node (node (node (node (lf 13691617436) (lf 105565599039546) (lf 13691617436) (lf 13691617436)) (lf 1387139474911428628) (lf 6241804357) (lf 1007715)) (node (lf 6241624093) (lf 69823216705591) (lf 53332690034775) (lf 70927023743041)) (node (lf 56628540153895) (lf 13423386818) (lf 1892455) (lf 3522869)) (node (lf 7315365933) (lf 6241787981) (lf 131957302051020) (lf 3285391))) (node (node (node (lf 84672462880915) (lf 139650862661696) (lf 84672462880915) (lf 84672462880915)) (lf 1515577) (lf 119311441649815) (lf 1908953)) (node (lf 4228112407) (lf 105015911309487) (lf 140202833862871) (lf 3162371)) (node (lf 1035923583082487970) (lf 118211393151171) (lf 1908841) (lf 3522881)) (node (lf 4228243499) (lf 1695823) (lf 69826438324271) (lf 3219847))) (node (node (node (lf 118209782210711) (lf 128657491050586) (lf 118209782210711) (lf 118209782210711)) (lf 105016045559963) (lf 1794139) (lf 8255135803)) (node (lf 53330676293661) (lf 96718788228421268288241696) (lf 53332690018385) (lf 3244301)) (node (lf 6789194545579406164104) (lf 114912455614601) (lf 16175145161) (lf 3424597)) (node (lf 1450033) (lf 16040714439) (lf 140203773485263) (lf 1490998))) (node (node (lf 120409073885339) (lf 532541) (lf 1810525) (lf 115457138711701987074490430)) (node (lf 1351717) (lf 6644342851) (lf 843875) (lf 3178785)) (node (lf 102816082649251) (lf 12175256455500821782594) (lf 1071986469458493610) (lf 3514795)) (node (lf 1080969475564880040) (lf 132506252353743) (lf 111225898279995991730552880) (lf 119858042454056))))))
set_option maxRecDepth 524288 in
private def p1650134 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x287e18b87e4943b07b42eb86129437134c26880289433114c209899a942f134c0144a15857a00a2509c2c90051284610282031015235e18b88d70a2a1b443d94a0f857600a2505c029116e282a506c0290596282e269868e940b042c50289b09413034c2244a0789fe140443646e78f7a1b9a502c71b0435280e1838390933f149449785148def18ac4cf843480ab008402a86ed0f3e1bda500c205043527fe21487870a31278e31989e293fb09e44fdc7c70cd927e6327858b0cc92606326898093ef1934332460183c618024fac58f062e27ce332892308511d7e3dd875e93e31a8c2a689ef8cca1b3c28b47858f761e124f5c9eb0fad27b610189db048227b24e4c64d0b1e24844e486648e931eec3a449ed8f8e1c9411547298e821ca24f5c7910a49261e002803d130d27a632a867893cf00141a180610891279627f858f11dd1f0e3e287c293c710d429289e18f221daa4d3c451134d277e4d2867693bb169c2bd47c38f8619924edc27f0cd11ea63d587a893b30fc41aa49d7852e19e24eac5870a02145a375c6eb00411df63bf877c93a7193c2c4866493a3001404389869187230c2b749cf8b1e14524e6c65304f219a2481c6531205272e07d8188939323743e049c78f9a1c7c10d49c58bf21f3e3e789c38fa21e8a4e0c5ef0af526fe49b8668937b24dc33b49bb89ca19a44dcc8fb0ef126de2d489b58a0e14924d9c203043526c608588d8932b19544ca49af8b4e19da4d6c1470bf526ae08f85269353114c4d3c3f109c51b3608f862b0a4e1b343d747258f761c924d2c7d50f1f1eec3c749a38216086c38d88da9343013401f499f8ece1f143d748ab8c6610441948317086a22ac214499d83c617ea4cdc317085126663518664932f104421449958b5619da499c6a11265264e2d3868a9323093411c498f882210aa4c6c1390a79262e09c853893130e4423a4987872211f239fc64f0cd91b5636a873e930b0e4423d49838b7614924c0c4a50ced25fe20884890856248c336497d87e21a8c300497b8cda1b3e367878492f31aa41f8860092ef0ca429449758d2a1a2a4b9c5bb0a4d25c62c5866c92df0a54115496d8b16199a4b5c11f0a5122b62458415082e225a361c7bf0d851b1636283111159228645080208db71b6c00b48ef862e1452360c8ef0a291afe36086be92d30ca421a47a1862e171628a8787085105c601085c50dde1dd43d0416f82de05c4233846500da01c41be837b112d19f634f82970cf91d3e3de874e851b0c1c1d5832085170a3400c828a8daf193433487c10dae1f3c44849678266059a4b2c5d312c704dc29b49618d161a3c15e88d492830d144a0495f80be00a24aec95d108a115c420495d88b2116c428495b876e0c824aac9550a9a153c3fd49598ba6184a4abc54110a525564258551100d254e4a888470aa2200a4a8c5430a8a1fea4a7c0c701a60bca4a6c3db079e184a4a5c5d507fa184a4a4c33b0a69251e2f180289193174c46449458cae24c24a1c615039e182a3a5c7ab0e9525062e88534927f0c9429e493d823208a249dc29f122924e6332893791d21f0249ac5c9117d24ce25289318c620a6433d48e591ca10d23b4c7bb0ed11d963e88764925f23743c0490b80420aa439ac6ed0f3e1cd23bbc3290a490f0e1e1890a8de31ddc365c0210d961bc2496c27904b51d763ae87c50ef124ae31685c10ced24a6043826c8e131eec38449278cd22496367871892471b3c3af49218b6213fc292491f89fe14a248ec58f0a39246e1568236923304cc29b49178586099a48ac4a50c5e19ea489c4d11223178c345490f867a14d2486c1d70051242e1e286768e2f1f1438b4909896a1112483c8e90cf11e0e3e287828e7316c433c47218e421f4439c46f98f7a1be2482c67b079a19e2374c02100ea1ba437dc7bf0df5240e1398668920318ac38a87d10f5923fe263838b08f923f62e7868c91f71f143e148f991d21c5247bc8930e291b36366878c91eb127422248f389961122478c38d08f91c7e36a871e8ec7093c0fb81668da71b4c3b148ef885a1e1e3c387ab0ec123b63a388eb8f8a1d7238dc6d10e3523a63e887ce91cf132422447058f721c12395c6d70e551d36369874c91cb1da43dd87d491c70cf429c48e18dfa1c363cf870c91bf081413c821a91bb1f443c548db862e146246cc4ff0a2d235e32d84130c5523561ef88c091a71794468c3df0051233e0c28582919b14042c3856e919704b42ad85389193174401448c78b8e160a462c5010b1615b2461c7c10f2f1f443cb48c183b600a245fc6ab0d1522f613f869b0ccd22ee1d7847a9173021401448b7858e0b14014405180a6014445b47278e4e1e463d58790916f048c09288819102000245ac2c709a61a4a459c08708f11b463688786915722ac3b248b1899e22be2668028915b1b0c00048ab8dae1d6a44ac001021a2252454c57d0b0606cc1d7801e914f075c07e48a5870e007a451c5df0051228637486dd802e1b1436e489f8b52149a35fc6bf000122761c685809137011c44cc049112f000444ac0170d7e1ef436d48938fa21c82448c631053e19e2447c58f111b09fc333488b867a110a444c3171089221e3198524910b0ccc441c3890615220601086c30f7e1ba243fc6e900411b3e36787c690fb0c1c2bd487b864a14a243cc1330a71) (ReplayFast.packedGroup 6 0x38e2528b02811f023c37386ff01c52c8e43485ab10cd2c8620a841701452c7e07d818691eb1c8c3e9822b0cf6013c47a4b1d8822216258dc83f052a207258cc6ed0f02145a58bc34500511bd618b85510852189446d41c5837a07140a54057845629cc37a8056962b0f0c2714b138fde2c462d587f08a3b0c5c28e4b0f8b562152586c5b110712c2e41d85ab10792c2612587de960f09d40838a00960b11641ba417b82f615f2581c41108712c06102827700920872385c6fb0e1605d412e8aff805e01d257ec70b10fd2bd608584ff1362170c57a4afb8216147257cc0910dd3070437448f987b2280a285c50b11011d4e2e385348783087c1cbc62508461462000c30311f2140428280a300021c043a980e109ce0e5c1e0838095ef26a43f84af58a3221fc1d286dc95e7161c1f885ab0bf12bc607084ea8237047408d888087d70fac2714aef849620da576c11f12e52bae43983f110912ba63a786da95cf1134227884495cb0a7c1154ae38a0e16ec3b88ae18fa619da56fc3df068d2b761e8840895b70a8c15088a095b3013c11b4ad780e2225a56ac2cb00512b4e27f85011052176441541a383c6068a3cbc2050ee105be3a0879702de15ba564cac900e51bd637a86ea95a31f9c22687ea8663141428184ff0852263c18b804706611b2607086c90e052b3e1e38331866200043a24487890e0c642144acd90aa17644294ac78a062b1a565c6ff01c123e614b87c511f219ea564c6fb10fd2b1e28288808f8b09c43e24ac58cb228d2561cac3158a216c2568850958b128c252884e958721ac42c849f10c52a561058228946b28d454a4ac187a60f741b94abf8ff2153c41e4abd830a16821f7c3ef07d2228255dc58b10312ae6068808a956f07540ec80fc956b04dc29e4ab394ee15ea558c02707b2160c3dc8186955f194c327882a80cb03540324aad8fc22a3c3ef4aab8ca2193c42f49738a0e18b44b94aa980c2111a553ca95146a2a3c3168816954b0a5c14f880c946b19ec5478a3495372a6c551c58b10e92a86547881b132a206254fc5a90ad92a76068808895372a4c43a4a99940e2a5e2c58514952b207c498880a9527140428a4a918b1e162c4394a8f8c620a7c33d496b901221c440e84ff0c6a25aa546c02309ad2a2e329864d105d2a2606a8062940b1f7412287de9393017411b49818ca2194c412497f83f606b44b6c1a10af9248613c86530b1e1f4449286669157006c044488f8af61ee42d2411181f204423e8c10b11bd1f1610287bf848e042c10d47bd852a091416e47bb871a0c2a3dcc57b034e160a0d1c6350f7104460d181108f73082c14a8245023e08a4390c72105b91ede08488d88f6b1a5c4e447b38a8a28123d8c44d12fd1ebe22788aa8f5b1a94447479f8d3226023bfc54112411dd6327896c8e6f072454440178e6e005a000c737000100863ba80208dc31e7c37046c98f3e1b22363c7b90d8d1bd63dc86f48db31ee436c47518f7e1d42385c7bf0e151cce3de87328ddf1eec37747718f8a1eba3b7c7c50ee11cb63e2872c8ddb1f4437647418fa21dba01bc741006d1cc63a087308edb1dfc3b6462b8f6e18aa379c7b50c551bbe3d8862a8ddb1eb431546e58f6618aa01bc6f3006d008637780208dc31bb401040178dca005a36fc6df002d1b26370801680031b2400046c78d8e00020b7c65d02dd27262a089c891af140446b42ab8b620aaa4e2c62f1389268e2a889a293e3163c4f8499f89fe267a3d0c5430f4127962a389e494e318c45384a2d8d4628b24c0c62f1301248631689208cfb196433e493b8cb224ea51fc541147d26c62a289b09123196444848bd8c9a22f2462c64f1189297e0d18a5e94070eac5014a89834207f2543c0b309362a1600e829095070f841e98612950318341ea861494ff0d442fc47ab8716176c2bd479d8f561e7253ec8e913291c663dd87188f331f143cc4a7b81420bc253cc0d104cd29de2cd859d003d1b9e373802094eb12fc34749b5865226d2539c1c7038a08a2538c2a714df12ac33d46e3802e1dd43714a6d8c4a1452040c081001129ae3278a698b12199a278c4f10c29299e30683b50c25271634b83f1138a2602532c0cb05e9298e47d876694c302b400f49a185122682361c64d0ccd028e36180008097060c132403b8076028c0254a5f81f2045252ec0fb04c91f3e3e785fa8e6b194424186648b6708b407f811902c1048e31a81230a16149a155c5b30b6a008439a82aa94b7158c52cc4590c95295e2dd867694ab06141324a5387c200a2528c335088d293e1778a4d85ea0a240754a4b84de0bba524c0c5014203aa523c0e5010a03624e1c3b706451e2e4e1878a81570bd417780ab01d5291606a8028948717ec3338a4191f61e922d0c26d04ca0294454459f8b3e00742d048cd8c9e233251fc4ff0c5a16c42934a3d826608d251dc54f133928e6105829f04b528de4488679146b0a5c4064a33946618c431b885894672044317881c9463202c31b8822945f21c4317885285a304e411e42cf85a2008c167448f8f8e1dec2478669012e13920adc34707a20f7c307415982b605641ba4a2d87e216a42a385890bf128ae2268996945320ac139883a944f0ed42044a258d4e276a3d0c4ff0f41288e122820b052a08a22e2c41308a617123d7c7af0c5528862eb82c50d19)) (q (ReplayFast.packedGroup 6 0x66634b85b10c5a19340e08679037619dc2a084ff0b1e06643d387a50f0a23ec46c85150cca199c1d1809f033a0d420ccc64d0d2e16c431681c10cee0f2c0cc86790376030c2a084ff0b1e17e437386cb0eaa1d140f285150da21f24332839f09ba0fca0f2c3cb05f60e7419784a507e507062d8854109fe1a5c326858f0faa1f4c3eb87850f1e23ec3d488d90a2a28fc0e086650cce17ec0ce83a30372027c36e8713117a07920ccc5b10c5a150427f86970c9a163c0cc86770faa1f5c3c287a914fe14520ccc1990b6218b42a084ff0d2e19342c787a70f4a1e8c3c288fb11d2236428a86650cce19e40ce8315013e06ec1a8c6dd0e0906662d8862d0a8213fc34b864d0b1e17e42fd83ed06a214543c086d111d21f2433c86650cce06ec382809f03321b720ddc5b10a821a5c2c781c3037628fc3c585fa8e13033403047058796030c43f45fd826609340b242a18a0e227a0f0c5c70a6d064620984668087010c3ee410181de06440ba404385421fc402181008293241c3e0410184f21964102810b0a9e163c33387c70f821e1438c872b11d2145c12d83c5120a02f4080887e80871fc415085fd0cea09e432c82050216153c2c7866714861f1c3e487c103c21e1438c87a911d2145c57d822102920f0c1ce8b270dba010c59245fd92421fc2150c2790cb21fc4150867b0fa623ec2fe42a18fe21c1432c87c111d219dc2db820504f21f1c38c878505420a8c43f810b0a9e163c08085168e0b09e432c85fd8b1e199a0a4c5f9029217f2380c7c10e821192378c7310f991b6636986f28d93140437745f786b20c1418e45b98a9e15aa259c6f1096515ae08589d489bf19dc4ca85b110d9107636886e4878b196415085b90cf10de628086ec85ff141c3b84277802e1d6213ac20504ee2bfa12bc4551115070651f858f135a23620b6c30707560c72000c0010fe5053636c86de824f13fc43841078e320872080c10b160e2c92000c0010fd5008647d8722800300043ee400d87e21fea000c2790cb20814000800d0e1612244e687c10e5623a412d867b120a19e405e82050f821cac12c81c104b61f1c38c80210dc221fc38786fd0ad6105c590807502022bfa00ac9251399003614b87e30d6e003424484a30fe2081413c89cd0f8e1c643e0872b0f921ea43af867509520a841518659164e1bac37d86c9008e012403a825d002a16540f0816d0bfa2c8436384df0dde0bfc2144015840a27343e0872b0cb209e4151804909522c9c37d84a3008e01d412e82a10dc21c0c3e387cb0efa1f243ce829706f22bc407a841d0ddd004e492821c801b27ac00684830cb21f04474867705420a8c2098256801b27ac3e5877d0cb21f0447486770e561f1c38c8709052e0a8414f82a304f208141e28013002a041c13a84891596011c2298701164e1b2c3758b330df61d6436c870509ce01d400683f504ba16c40f085f702da049c0a647018b6e1fc21e2c9eb0f961df43e088e9040a09e43e3871909120f1402486c9821608821e2c6590cee081413c8719052e0a8415186c902160884023841d0dde2c943808b2701c20f1427346c98d922ccc27249eb89122732193c5c1064e27ac4954b3f939a26e42714b3d89062732371c6e30e1d2cee2088434967315644874b3788b2222a286c2970cf509d610282750a192cd659a8474927f046449f4b3581a211ea599c0e10dc21c0a598c38d00112cbe09a82348dd3081410e825b04b2011c05e86e8965b0e9c36e4b2b82d615f2578c3ef15e109ee13d8667032a0962593c2a3054221fa572c5990f6d2b1e1058ae484af1f1c3e0874108ce1194038825707922b1c377442587521022000c7f30fba109400087eb04a62a2c59340018fd610941298a8b091227343e387c10f961d043be87e909460a8c10284130dde1194233806d00e20002593c70b0fd12b2e58a84e50dce0254565470b8906128c4e6858d926e19ea246c4ff0a8a14621f5c48d07d51436083822086f30a84151820504f212a433a86eb10fe1b1c36e870b06f21634286856c8d9312a458a83c3091a1b242744425884a1fca52cc0b709c910961298a8b084a29643f5456b840a1f1c3e087190dde1cac12d825901ea15ac0ba8013020e01d4583c0470441296622f820504f212244e687c70f821c6439588e904b6096433c867b122a070424e84ab09522cac2258453160e1ff43fd86e10dfa110c52c833d047e200c32585b10abe201a583c44b03821f1c38c87850f82117c1028279160e08fc43f810b0c96088429f8047083a2c9a583c1c10e3208145008b07043a2964080841d0dfa1bbc386856b02e92cae24489cd0f8223a433d84a9095619e413c82050e5609640e0825b0f8e1c643af845f123a1b8443f86fd00ea0124110842b01de2c8257fc049044129661028b0115fe087248ec417008e10aa212c253151610943f548e58f221b9237fc4ff134512c625888e5125510963ee8b2b047e12244e687c70e321e1410282790dfe112c22987e50216192c110853f0abe109448e87f08dff2cac11f8489139a1f2c3be87c111d21f1c38c875f0f0a0a5c15082a3040a09e458a86e710fe1bfc08586f504421f94024804701c22c9427286ef094a0e5c3f3853f14b12cae2448b29939a1f1c38c87d0962b12a458a4b27964a1bb428c82110d892c9628285030145) (ReplayFast.packedGroup 6 0x305e2ec853c963f074458f4be587ae2f92384c03d0e113056186836a982318cc3f6863718221f7a609c9f5101d304616582b90592304460b8c151825305e16482cb128d305601486190c2e305460c853507ba0cec34588bf0ff6255434a86ad182e201a60cc6190c2e14fc2aa86390ab2201c34587fb0d4a130c60bcbf11001305613f861d0c32185c08582471346086c38c87c70f5a305429a85550ab2212a60ac3dd067622fc4254c138c32185c3fc810b0052178c609853507ba0cec34588bf12aa20c434a86ad107a2fc441b4c138bc6186c30c853f0c721564345883109860c5c2278837091227fa4a4c94900513046099855b1232234c29c4b93807a2e4a607c29f152930362448a2a981709fc4d9c241136530262528994980f0b0c11a4c058c9a24ca601c69913ed300613987bc97ff1a9c0e24bfd895224aa5fdc2790ccd2fe614c8ba2979313fc5e44bf796fa1ef2500c24302162bec38d8a0094db23ac3c18a6c97eb04ac11a4bf385661a32536ca6d08512fc618b8bef89122f4a5f6c9bf0cf12fae24489f6937326e44fb4be98c5e12942088489086a298c4fb475991261d641b94be789fe149a4a2c11701f9038e22680e28f2b0914318829909fe151408f85270f2a1e4439487d71682188c33c46a18d42128c4a24be586120d225f1c7c30ecd2f86249866886271244189842897bf0ae43474bdd8ca609cc3334bdb871a11d25ecc08704d52f5e2c5851697ab09dc1fa4bd38b1e2f465e2851493e716244f947338a9a1cca5e7c08708f52f3651684890f4a23ec4e94bcb87e20c5c2fc856b0a292f262448453178f0c5c3d085150c422f1636887c90cc908b631a822c9787090c3d94bc18f061d9a5dfc20b11c92ef652e813c9777188433b4bb986e61d641ba4bb78b0e15b25dac80b105e2bb441549e98c5a27a25d9c1850b01229e2b981b1114e16825d8c2c50bc21a4a564c00f06dd290e0ed82d7004a17b2477c6a514851cce2c388ee8aaf0eec059801e88d71a8c49042118ede195c23281910cf60f2405d802f0122071c37086eb10fe1bf43638b2500e608443b8409388d6119405d809315910fae2ab83e7826214da154c27905060aa439986da812f0fac27184e507ce025c4504baf89a62eb615e868e9757179415d868c82df196c0b741bd8cf2241405c81bd10fd2ea620386bb09f92e9629b8ba50a692e9e19b8008974b0cdc09c800889bb144426e4b51840618dc5a84ba3840609041144ba181be122c2724b9f8166029c134422d848608b25cec657095a19da5cdc0a50111225e2c788d88f6f02b407541e5894a138a0e2c27f0cdd046e18c831103c9040e27f81090206071408d410391b21edc081411b823621fc0a5819b0db9071608e81c50a4d042608481038206225a5ccc5610c95005600a88de968717745a14b978bb21a325cac5c70af52e4e0668062972309c410287b296eb017c11e43f7827e07645ba430f861e140c28c43c387860fda5c7c5a70af92e3632b84ad0cf52e2e20c849f08712e26244899681c718bc07145fd8ab617f25c3c47507c215ea5c2c5df099a1a4a05cc0b7017219ea301c6930c061a3a5c1c02300c52e06316800096ff078c13f8a4296fb23ec39d4b7b8d6203c615c868c81db03c4076821a805b00b444b4b798c9e0bfa16ec4850ca219a213ec413090a10aa0cbc27d0436065c16e4b77808e00da0a6c18304d9002e0a6800a96eb07442be4b738306160a5b8c1db05a92dbe0c182c504d92db613f8299040609043ea87db0e321c9436a821b0452051e0a38b6896d71a6c3268485095a16345904b6984fe1a6c16e4b67831209aa5b2c3110d8d2d8e148826696c3196c28386f296bf1a942c7866e93e3042c4f8470f823e1c3a5aec6b70abe192a5adc0130ccd2d6609e853696af04f429e40c18c620a9c11580c10cf52d56017807296a7128c32b867b08ce0a4c033826696a313fc37b49fb8dde27ea5a7c3c906ff0bf41bf4a59894e2962029c05308712d36042847d0af209b220ec54f08391b362d485070d9929be0e781fa854719641518a6e9697127c4d34b49813e026c4c74b4783d607725a2c4b90d1d2d0e0c1857c96830a6411449d78cb2275a593c8fb0cca23ac3b8850f08512c8632689da960f140c28286be95ff16642818505112d1ef60f187bc910f0ca4283888695e3042c2a781e30c4e1cf416e4acb862e042c4ff4a7f8ab20d1a51fc2b30d5e1a3a4f5c6a3134e1dec3bc876911f610d4310866493c3033c23e49d58dda1f024d6c0cf059925a635084a515891aa635489a6920f18cc4b448878b52221a44fc01b0032168a44ac6330876278429448938abe0dd23dac32b065a22023d1c40706e51d66182834c8e27101c27e470f8f1a149a155c267034a09b2116c2030a8213fc4d887b3023e1e0413f88dd1126149c1168229017e0aaa0d1c27303451c2e13f82470216189a382c54f0a0216ac28a86cb947615ae3c187a4883b140420e856a8c4f1e1438c851709bb189c10d43f3819603a21f6c31708260e7e20e851486a311e418ac47d01660eb400f42fb8a0a081c37741e5820a22520e0c2830b32199a0ddc505040e1dc20ccc6970c9a163c27f85410c5a16c40e086790cee030c0dd81990a4a267c3da878d0f1e0e8c3c188fb0f4e236433385f9013e067436d83c30dcd))) (q (q (ReplayFast.packedGroup 6 0xa262fc40716ba093c00787588cc30c5c227841109fe241c3308766952f140454b4c5d8716316e1c683468ce70c5c227862f082213fc19485430cc21d9c3c689070ce61492330c78311d61454330842898b329b43a34c578abe101c22d8b5d09e6093c007889306e60c144ad4c53862e0ca4628c543133d313e208844f0f410dae2af845b06d531362eb85d51429311e1d683909117222c1c9496f848225ba622c411185327543324c25905a1fdc414822d10152bbe08587f6936f1f443fa48d181a60b322d9c47d08ea029c0444393888611142ba8639072631041d488d107ae2f941ba85b30d26034c4868a1300520734221830907ae11142ba863d0c72311400787090006058423c8115075a26ce00c849a8b67110c22285750726310431c83a911a22f941ba830907ae18f43578695009e10cc0b78685136e008c02f80cd0bd6003c23c83870af211fc24d826d003207f44d989dd14222bbc4e687c70b66163c41e49dd8b1e20b24d9c9b30f8e199432981c5103d26ce5088aef0fc616ce392871904fe09042d989b2936f00a42f081d50722006c00e83ad052211e41328737807a02222bac68f18461a2a1c9cc4b08860c940b786950d5e26dc3e383930aea30941ef873687271a54222804f088610cc1eb830907260e3c00d801d075e0a444ee86850af217841328c51005127763498c470af926de627858f107a218432889da8e6f11142c289b68aeb2344625863d0c721abc34a832502de313c3e387850e921e3c4ee859f189a15d401483df1852160c52f873718a62194437884713b3153418b845313b1314e4d88c5318ab150c2a0884a98a713fc28a85290232058418b87fa8aeb1114027843301a60334349857504da31464c08c4b15de1f8c4f682950fc131362f0869303a6160a4eec6950d5e23446258c4f0f8e0c940b789dd06723132627c6650ca2071441a4c4d888a26de027878f18961abc34a816f0fe21fb427f85410a4a26dc2d386930af60a4c5098aab107627b440c4c4b8912121442d4c4580520024622806086b70d6c1af83bc988b284c59748d1888a1abc23e8475019a00f4053847f150e126c04483bb11a2312c19c8335188a00a2625c6af0d2a0c940b789dd93ba21bc5d8c8691792212a468ca91184a2ec446849dd8b1e27744328839108e071422983f10a9a0c5c3e38c498e920d524eec58f09fe15044ee858f17921faa4eec831038a1f1c3c789b70a4a27744244899882a041444c4c4781a6074c0144c4580120b14621c17f04c90ea61d4847d08ea029c1d9849a87530f3c1d4840c98830a3423e8475014e0edc24d4c3f91ca26da61ec12f046916860c185a0987702bc1484c39849a09b407d813e986f05ac2c14c3581aa306a619c2c9185930c62688c2f8bbe1a2a616c5e10d1930ae0ed85ea98531344613c3390885307648087c498130dc41b983b1064112fe35684bf14e905be0b78c110c36185c6048c1d09a21fb461384bf0d16177c2ea83df07b62a44221844b08b230a454884890f421f92614c44b12ba1e8423f848508ea216a613c4d10d2a1ab435786ab0d0a18ec22183d706723094613883710d2211444686cf13c9309e5e487e4984b16142bd8a90941f0af45074c1d82de30743f644bf88ae12fc222868b0886308e06988d4983b284c60f4c158d5a1a2a509c2cb142530260b7868398221f9a0b7c6190c2e30240b78683183a130c1ee83e107a6214434684890d2a1aac31c863b10ae255c5f88c14983b30240b786830c32185c34786930d2a1ab435586390c76169c1ef83d51572214442b8bcb0912255c60ac841182a2f4a341c4d10d1e1a4c31d83df088505be3f68c0902de1abc355863d183a1a0c3498695183e08dc06a8029026a04bc61287e318461f72612c58507ee2a42611c617111a1f1c3c289b0984320cc42b87fd04fe163c12387b2983f18d43ef4c1d8c6a3072341c16f0c7618f431a868315de306c60ec2350fbd306e0ec802895df1f9c222805f0fbd2ae62c5858f10aa172442b416f8fce1a3c50b868d0bae1fc42f9868f099229d434685a70c6a185c2f081d503b22a440b78999102a08d43d68aee933312244cc416f8be62a4431a87c70f0a05bc40a823513620934400416f8f8e1f043a087850be62a4424e863509122ae460d87ef0f8218d430d8619183a05bc4094c1d8f8e1e143e0861b0c3208d4126816f13621ffa60dc80b136208d412687f69573127430d861704da099403380a508ce2ae4409803d0479302631987ec8663104419842a984fe0aa2116c58f04592f1e2a18bc68d9b15243664bc98a862f225f8c6a317e11c162c3870492d30b644b44ae38c5a2b8a5b6c63116d92a662b38a9893071a7460448978a82225a2f4c62d1305179e2f380270bd10aa614282a8978f13fc5e34bcb8a9a2f2a366c6350d992bc61238af09833163c47749f38c9e27ca5f8c54d17e12dfe3528b7e8e0b1a7c38249698c5e25a213dc65304f52b8e32a8ae2954319645504b6b8c5e2daa562c253158928de32c8a36981318bc6044c018d4a30025dbc501176d143632c850c968318c45a04b91848e2e42567c301159d2ac61f08ab09307141c4c14bfb8ca62fea572c54515c9221e2a388868e67140439949e98b7627a21f5c5d307d52e363178b8c96431a6c5904a8f8cb22a3a51cc6591471) (ReplayFast.packedGroup 6 0x28cc30e84b5196d357668e8a071ab2356e33d87d50f0a2a4428a470590de21b438288389ab32024438887510ee207454d811f0f0223741504d5783b6074c2be4d3d800e0c84146801b1a793066545880910e220bc43a883f10ee078c2d482731831187630e86cd8c5a18c440b461d8c3a186c404887110ea1b3440e4d558d7618426a9c563022d34f669e8d5181ae033c23b4d3d800634f26a7c001105e20a46a6c199105925de68b885910e225dc4264d4b840a24b26a4ca9117f62bec3fb4a0190e620b4403881b0b1609e45004d478a0e149a6a2c41110ad331e66388009a8700043f04d418822208a69fc36706b2110a659ccb3004a001c0018321051a006c69ec08908f534ee3c28d39940e34de28c8a991a6b042c4024d179a2e28bc42c4cb39966001c68dc55f063d137e5038a911a3a34bc68d8a2d145e137c699c7d51a631e1428a4a2d90d6213443a8871153615ac5164d2f952221dc437887310ae344451785bb133d32de43b886f10e6201c434881b0b76047c34c8cb69a5b0664695c865094a214a116c80910e208b440e4d2990ee215c25288689a4f0ca442a49df90ee21bc4ef88729a2b0ca43f24d1190de0ca44254cb39a22001c186853f06420a3418f801d07620d642ac856319663452517c62d145d32ce25b84c7176611ec1318117004e32ca692cd1b10ee1a644344d2390d6113442c4cb3893a0a4c07e8141055a2b446598d219a26346e34b86a310d5344e43b869b107932ce68e861f1966346c3e98d131a3f137c68ccd1910b13476326864f10e9346e30d8d171a153466606886a9a2f18cc5174d159766179c1f149c58b562712659c87710de32cc42b88690c5e2f5433d4d138eb61d8447486d11536193433d4d11899a343e14684749a1b1a9435188369a17214442b8855091227ca684cd090c6e18d44294d09902218cc40b4d07901e206c40c8817145a205230fca910f0623ec682861f0a2934164468665091220da681c3bb0af5340600f8387156533fe06980cd04d933f60eb82d499f7161c280839e99f3121442e474d865210441aa874d0de50a3e00d801d051d33de1d883b709f930fe2838c3e9133236c48e8431113210a267ac0eb05e52b5e4cb84290826213a06fc5d90d25016e02d84488017037c005406d80da2b5a452c33d1149266e30d899a99e71864085851696ff16245bf46cb8b72161c3654cf181a209b453c81a50311339e09d823d19ce110455a4cef84f22fec676c6f104b533462f18cd099d70d0c00447db80be1f6a673cb7519561f6c673800896eb0b2c5ba42df84fe0b7a674c2bf058200a2673c3430a79339609d82b51955338e156826698c30f8406b88c0967b017422442b7856e0ad40144b2d8c26182c0d681f894c3134c02f8533089123be0f188ee93b7059c0b281a903f922962ae853a904b0f441a347db8bc63182034c4bb00d11cf6208862f0ded148e12782ef05e207c453043f3857a1a320deca210d1a1754014419b88f211d403f88a4805b1a6c32682990c62148c284802c813309fc34d864d0e7a1f1c3ea8b6905be22f44ed819b037a026459643a7849a003a0cbc4fd07e613ca076c65d0cb6209204ec6a7167900b613f8241040619e43ea87d30fb61c6439288fb0daa08a411589db111a065c10e80ed013a0e9c0164ce18b721c6c3e849df8b76277c4b949018f8a13fc4804adf8a6e2b7c29c4181830200a266fc5e50d1933761448287003d230e28087750b16230a66dc2ad046933660bc826499af172c2e6802899ab0994133817d19a701fc00f4cd1867614ea5ebc50117ad333e0d781148f7f18743df4ccd8b162f1a665c68d183608f2664c877053220f2032c44100c9331e40a811f10c9331627b84fb0766102a661c48913f12b262ac8ac898471a645f54239847214e46118536998329042fc4cbf87b611f44738475197b029c39b4a7981ae29e265dc1d9027932e62288906996f18b433f89a517cd1a7e34f82990cfd32d6326865110c532ce3268876830f074c0c34cb18cbe1fa25ddc7910fae1e4c3b685b10c5e114434e84a51776241a657c11f0a9614a25ccc24f0d6e2e62656c3d706120e3a034c387003e125c03d8478808b156c29b40378dba028c0228069006d238e2ae88e29957017411e4ca98046009c1a3800500c5329e2f286928e6f033439b460989ee182427a4ca5890a27da5aac07f04d511a62348465017a2d52651c5d50d15328602d8008993f034c01f4c9d8b0a0f943054bd5891212943d7844d082218b432687d50fa61f643af876911f61df44cb898f086a27dc33481e50632026c196859917a926e6309860d07ca16144dc84e28eb31d6464dc15d001d32663058425879e109264bc411089e27d264ac63f0c7213ca649c08305a20022648c64d13ee18c44de4c8f81aa035c11b4c8d899e00a2645c64105e932262aa8c72990f29b43bc4c858c86059a641c45917c9275e4eb893717b9320602d8083007d31fe22b844298a30c5c6284c7d827614da63dc64f137a27e263cc0cf005131de1bb88c4911711644454c75898600a2639c0d70a6e14d41ee890c968f03dc5a3811698e306bc1324c6f871a0e1c03f8087003e229c0044c6d8c820bba635c4b7005131a649b850c98cf16ec3ca4c6591d21d0433d867708ca071c1e4817098c704dc07e4c618bca)) (q (ReplayFast.packedGroup 6 0x37f40144e01907a0a5440d4ab580522ad40044dff891221926fec57b03aa16026fdc9cf0b62206c547882c939f20a45478816824f049c4e74df9821e03f26fbc0230bdd37d633786690ca627726f9c9cd105937c604180089bdf163c5fd4d7d805204bc6be823c9bdb066440d4deb833220f26f4c411073d31ae25d8c6a9bcf207c14c880a9bcb03945d44de3830215f20bdc07b0106007c0bd80089abb21544338d5d1229378611a8009026a00a26efc10b0fe9377609d823c952f376414f8a969bb721d454d86cf13f10d961b3836509e52a5e54b882a9bb3206455d8a929baf24544f488669abb20ac14b883a97a32924179487d8cd227e451447318d2e1fc2343c6870b6216ac436468790de16ec439461d8fb21df45b689a91061029e30e8dd710fa1a1c1828307000e1cc41db847f061a14fc1918d6f0abe158c2ac80a70bce357400c849b1bb20abc6898bd09bb300a46e9c4b707c52f4668e8bd09abb0a4c00f807f092e02cc23e8a531a4a12743668d5c814f001c16282b31ba607fc23e80a704c6097c65c801e9baf256c398431d8abe0c725b3c1d3039a06d2529c2bf16cd21f618385811aae21f4131847d01ae294a6eac5150da21e0c3e487a50bf627e44394dd3858a22ba6e8c17d0b01273e4e788769b9f215425288668d0f035c3434dcd8992372c46a868a9b9713242214dc99aae05f46e3c57d0b020e2c2f74dc588da15ec1f085ee8de3194c13c86f1139936d6002838d1b69370e6b987f29b73125c00f4bcd9082214442a8853179a215a6cec9cd1b3a199216bc02505ad0b964e9882a85c70b8c17284fa956303f4004461d8c3a1cc46dc846d1b62035c4ad8007156137062528c908de31bc412c4dbf807e00226dec4ff17a5306634d8699106d0b5e01382d68f872a443e14687804a033c501847c8c3b1cc41db832312b635bc1ac828d08fe0c3429f8aaf0d0e36e406b861d005212dc2af85591a4a2f465488bd08c3b11fc29f855f0ac6156460c861d140e2a445578bd11a26349434b82b5096a20b46a2881b1b77082c1cf461d8526187431682b50e0b1c144014db98e620a344ad80051b6b36d423e4bd1940e2f426dbcd310f8d1a1e55780051b6a11fc23e80d70d0e1a2426484cd097224340148a130a7a073415d86111522158c5688d0d0cca1f1c508875f0fda265c6104db5814e033c0444b6d9036201c5b6883c845b08b443b4db396da24c2630c8b300111cc6398828d08ea31842bd4ab1956200a26d8c1db0af526964d289e89b2b22cc6ca84749b5f00a41ec8bce9b5b349443a884d10ee21c45e6886a99df08146774dab8e1211226d4cd9b17f52ed64148bb50fed36162228d850885369e434886510ce205415088009a27344c65b86a5107d369602188229b47213422788589b4321d4426887710b221c419484110a0e16a44f14d9f934a17a26cec82b0b1220b26cdc8750b1221da6ccc833106220e4443883c9b2f009c1664d95860e0022516ca2d10ed364e42c884d154621c44cfc329133d00e601c80089b0b01746b4c33f0011357e2dd88389a1709fc5784cb9822606d2659c8e90eca19ec31087eb0caa21244368cb910a91cc66af8731051a35441ac8cb305260c3429f8d851a3a35a4687849d1a1600a426384b707c228cc6928b571ab6158c6ae4b578ab62d5a685cd851a1e127468e828d1aa20a4c186853f055a00a426384b71a4a187c6b587d30cf6345c3178d0b0ab23646420845310a1363e1468d8988f6361e04380089ad3357c6c28d1d051a3544149830d0a7e157c2b08555005211d426384b7093a345c3f98d3b0faa352433d42a1823e0a826afc731051a0a4c0ed81d7055e0b140e682bf08ea35bc1ac830d0a7e357c24e853f1b0e362429e8d8d196e35a26c6c87510ee2a6c42c8871109a1e0446e88869b13347424e84b51a4a14f43668d5a9b0f18e430847318e62361a6c2c28d1aa236126c3c28d1aa2361c6c488ab005211d426384b70abe15642b18d251b17345c6a74d89851a11ea6c3c28d1b0b00a46c0c4cd08e9342e30d862f1a1535fe43a884d10ee21ac2808bf09a931a6442288650cc22142500ca010cb219544154a01905e197443a473180460a3423d88ab08ea1274149830d0a7e35fc3988d49056a15642b186cd1832357434b8a009a930a3423d84750e62008c455849d05260c3429f85590ac630646c084b51a2e32dc557867b0faa1f4c3c288fb1a9136066928d731a9d1cc6557802311560a4c16482bb099215642b18d811a12281c0338d83184a284449687310c55360e6a284110d4a20ca6c0c067152230945088cee9aff008c2af88aa9afb00f40314d7b909a21c433088589ab7281c6ad8d709af32a443334d778d9e2f726bacd431ae718b43f64d71909a21c45518bc910d522ae18f8323000a22aa6b7c36507620c8a6b6c3b10c210d661ac8305063d35a63668a071a3a14fc6b48561152235ac699867a9ad721dc41f8a9b0d9e1eb26b4c6cd1a3a359433d8d679a761f526b2c81d101221c441f8aa30406090c13f87b28d9b1b3440e863510e1343668687f09ac710f41a34c198526306415a861d1ab135860bf80fc9a7b0b1c0144cb39a7a32cc0038293061a14fc146831f176611d406b8029055e0b1415f8d5f8ab2158c2af849d0c3a35646ae8cb78d2e344a30ecd1d093a) (ReplayFast.packedGroup 6 0x68e2af8323003a05b41838b3519ea11ec03f81810eca029c67b8d3b098e00a431c81a31a1d34ee00384d7004e06246874cf78eca15542af816d060e060459a8cf51ae215846b78d1d140e1274053830d0a7e1adc67b84c7005207bc32086110b4e306c11a86cd0cee1f543c28d3699ef35c468e849d145e2b9c5038d3b0f8e1f5433b8d370f121b4c5c485bb1986219267ac4cd144200a23b2c16d0eca0c1c25d855f115722ac23d476582da0c1c25d84b7005237f425a80a7168a15542b0855f093a0014186853f19ee33d43b28d7b1a371a6c41988390cc220c23b2c4ef1a3a345c35a849d03de184454485a71836364c11e8a071a761f543408d891a6e1e0446e87651a36363e3f38d67889e1f9268dc7ef1ace18a468d4d89940e34dc3c086ed1adb10443f34d678ffa214c57688109aa7090c10187b299ef05b425d84b700520c1c23d807f014e2d146fe8555096a15842af849d061a14fc67a84ef19ee03a268dcb03044e3822687c29104c933de68e8d170d6a07bc30885a71b26359c33b4cf58d6a35bc31f84fc99a720bc7268273107d2f3e2c385010b562f2a5c3c28711f12ac633d831d132a332247cc17715610eae208890686cb162c5e441a38392068a18ec83b126220620d1c17703aa35b400f4181966a2e1c701416d814e060434a81a308ea0eac18e868f1a4a0d940b642e980120a1c52a41a38346029c6c788f9179e2cd417484cd001200a40bf8a211aa60992174c1a303021a546c788f9166a2f3c053830d0a7e34740048cf51a36344c69285e7096e12d40148d1702fe099466e8a91140e334c2b2836719ee0ba40ee81351ab21a5c6a2881b04060e7a669c1eb1c9d31866d18da0925f31844978d3898c31a644338cc712e621920c0c1811a1d2eee43688751092215443388730d0e2eec3bb41818346334c0c088f9166a029c6308d89099a00a45108d5399ea18e471b81af1aa60c7a510c6ab14413626669818104de33d424e830d0a7e346c68fcd1d1c9a1a1c66c86770c5a38b44364cd98fa623ec6bc4cd38302068c0538d1f1b2a33646694d1f91f22f3c59a8d1f099a0024621cc430051347e47c8b35093a0c3429f8d1d1a36318452e826502fe00a41ee83e1098e12dc29e8d171522137c50385631c9619947128d370f021e2447486d31a3d318647c8d888303068c6308d8f116611d423c819b010a06bc1c581810011363e05381a31ca2363a630c1a3014e295463080a7034629546c4847304cd39465d984731c65393e09481dc9c9b38b443a4e4b8f8e1f043c288e915363926343867699a711d423c83ab19a5391e40c829910753916042826c8f9f26542d587ce9c870f741f0853c9c83358409b80289c7f05e407e4e3d8406206c2dc87f49c771a1c4de4e3990de1a5c4384e378d1e1a342668ab70bd53326664881a9c6b20e414c881694d309fc5344e33830a09b2718ca071522343428a86d10f9219bc717c4890fd538b654c86cf0ee938ae01481351ac1319e42987fd1066215463388109c4f21bc4368dff13e5384e2d5881a9ac335840144dd98af637f42f74dcb8c621f7a696ce1300c52a360138a8c945b1a643f544df945a34bc69684de9b2316c43ca4d4f9b222e4609d8234851f20245c8883e83470a3c186853f063e157c2b18559034634945f78a8b1a7e1864316886f1bfe2f4a69fcd251a9d068e18f85590ac6157c190801b051a256c14780a7061a14fc0d18d3f1a2e37646e587311c1f010c6124dd9849637620d1c31f0ab2158c2af83670642006c1468d6f12b60a3c05389c1155e14fc68981a31b22376611b873708f52ed63e387c10f0a1e3c4748dd911222ed25f7cd2510e221dc43584ff15162fba6e5c6cd105e21c443b881d09fe163c545820b1c1e2c741cf4dbd8e621fca5bfc001105d068e36681a300861fdc414882f105a207c41585b116fd27066fe8b871381068e417887110ee202441f81a3103936463238196851f0a3c67ac559063d2bbe40187c510710d6642482a10ff50a3e0538b45061a14fc190831f06b2006c00e83670abe158c6e58aef0d5e1a3c346828f099e29bc67a4aef968a389c6c88aef104e20a441184ff1c5136466c88d0d1b7938a62088e289b7b194c71087c70ebe28ac4298dbd10ad36466868d9110d138a622689fe9c4f2d147138e169723163c5c84e279a1a38942448d91900220dc123892091db2b9c4108827105220b4476882295cf2b9c6c84e25891221a25a2c6ad168931a663489029c472a2c3348279105e2c8440f4a23823e288a710c66904f2209c512881e94f709e453d4e1f8cd219945148589105a240c41e4e0f896a11d2586c6590a1a2c3433b4977905e21d44388809103a2c74105811f0a0e25dc3724b8990aa2e244334aa19542383c4154d3f896a34fa70ec0431059386e021882a9c3300f40044da99b5220ba58dcb1b105d25de3c889769c2f12244134e1381aa384a70ac299103d384e06684769c2337ec33b4e0f932a20b25c3c38b170d2ac60f481b4830306045584b0d961a20f2706c38b096e11d2558c57d18362ac2693c86d10922bac6938354940711e423d84cd140509764328777108905d612e825b037e05d2476c3f106522e2447683549c17208c70289cc94f709fc40f40a5814a29ea704c80f120e205a703c1350479381624488509c07)))) (q (q (q (ReplayFast.packedGroup 6 0x19ec33b8cc90b6238d2645c28718c3069c1324bef80fe0a42531ca6314492f462398bbb861600225dac48910892e6e2668ca28e4f047c57682030e4e2d025c4c8e9196634ac4f48dce953b09b40ee88b894df0e34185857b07be3762500cbb3030a03f41c5857d03b217ba4e2c9390cf126ce19a830a91f311e423a807f070a007a18ac08711660aac18a82668f870aac3e143698e220da2442c885001123361438a5d1c7d1f0e1a8826686d313e41b484f68097355c0254711892a36e2382cd570b9517de5f284488b9717342d044fd8716172c2bd41e78dce1c440f3446d871200a21b3c01d136507a60d7829082db11f4043817902ee002419f80a6811305b41db846d0111029e014808508f902260f480a701122d1462040898bee05b41db83230ac613f41908007000a0d9c6b7828d03d211fc053830d0a7e310423e84970e6e02240128023018a376409f84fb14021a5432386b91bb608ec3438bb510f917de0b683b70646158c27e83211ade0a342fb81e908fe029c186853f188211f424b8c7f010a007c68b8dd10bce0f8c014817711f2179c5488d1d140e344c6ed87c30d0e1c143c68527023207740ef8dd491571ff442988551022047c6a3474790ea2c8441d44ed89fe1dda236c559064507a60b683b709fa11b405381e9168a0c8c2b1849b1a1a006405680b3115507a60b683b709fa11b434a80a71a4a125c2768d13003e31ac0f48c8a88db05b4237846d093a0edc053830d0a7e27143a384b50992131c53785630ab23764466849b0166099a537c9c302d9277e366880710de206c08f89de9497337413447478e8e133c26680a7168a27140b6846f08da0edc23f830d0a7e126c00c80ad01660c8c2b18559005222ac6fe8a071522145436887c904ce280e5578e1e93ff34d44ff4747938a05b41db80a714062a3419083230936001c2b18559003237140c48b9f0e8d288e179864705d9280e4e2816d08da12741db847f061a14fc63583231bfa15646ed8d1d1a761f0c3e949c582da0edc27ec55f0645137e41087fb108e203c5118830860f07540e8853c84ab16ec63d41818e161f1a0b6c16d060e060423a41a39a5a08f20c0c1a302da0c1c0c08005014e0c3429f84df04aa2d1450184cf153a2e6c00c80a109fa158c4558a911a1a2abc67a48ab8d5e0bcc537868c89fb280c54e801b0645095626f81a3093a05b41838181061a14fc12a84fd1a4a22ac2b18559119b2fbc68f8d3f0c5a09e441444fd84aa0c1c0028d6f11560d9c23d8a9d014218e427e48ab804622aa3c4ca071a610956557849d061a14fc6358d250eca1d1c2b1855b1afe281c3438d171a7634bc68f88ed1776356c3e982550f3223323a3c53f1a4a1d1c2ac8d8a8e8f0c343a34765898e132c0144747952234943a38b7f0002369470d8e1d1042271441347478c32145436887c91b5218bc5fd88228e7f0f842f6461f897600a226fc1a302da0c1c0c080a7061a14fc23d8b3500fe292c26f86951a4a343434684cd0992169c60d802919be073c5488a0711f22f442b1824f04de2b9c6038d090a2a1e043c486d111ba1b4c3e48b890e7e3814244825c89bf292c0b6830708f601fc59a81a30302029c186853f0eca137c26684c9005231842b1855b15ce187c3a38d490fd6193c6934d49940e2a446db8d0498c30c3429f8c610aca18e466f4cf599ee34124f1cd991075137e3b28a4b02da0c1c23d807f166a068c0c080a709be009c26b8305000a0c3429f89e318c30c6c2ac801f1c6205dc5e6c26f04c9278e191801d0c7e1904223829104ca01840e8823489bf0c1c59a830d0a7e00a426384df093a0c1c59a802907c2131c0028c610c8234b411b4765949605b4183847b00fe2cd40d1849d0302029c186853f0eca133426486af0d1a00a466f85a7039e281c47c856317a22b9c1378bcd0822389c4f183291c5a212247cc0070226159418d88f88ecb292c0b6830708f601fc59a81a3093a0604053830d0a7e33d401384d70eca156c12781eb1a3e09bc699c63905dd1d9618280070c7e190422381130eca2e443844cf5893a0c3429f802907c2131c67a84df8ac6156c26f4cf59a3a001c186853f18c2092c11a813f15221564191801d031233d41324cf799ee1f1a630c305000e0c3429f8b571466356468e830d0a7e34ec3ea87851522281c28a4a4b8346029c5a28dbd02da0c1c59a84b7005206040538b451a3a12d40d1849d061a14fc5258d490ac6156c5488a071a2e31846998e489a930c1c59a84b700522d1468e84b508f601fc24e830d0a7e35bc31f8d0f1ad634ec6a78a33156134ee68b8e489a1f2a443ea8cf78f0a24ba525c49d061a14fc35c8cf70ab6093c0f58a4b1a3d33de54886b91a3a0c3429f8641039233d6137892f0da231b63e48d78925f2a4c57d8804839309940e482ee8ecb0c3429f85651a3e0c6c137876491f333743b2c8f9003d068e0b683070346157c002832300362a7423d41a382da0c1c59a8cf50eca068c4978c19983221ac353883e925f068c34a816d060e060459a8cf51a3a1d942aa855f093a029c186853f125e21d4426886b10e22a6c2c584890cc21b4442c87c9098e19b4014826f03de31b2497c56102da157c0d186951ade0c1c59a81810eca1554053830d0a7e33dc263802903de19043088c1b046a24ba67bc49d1a91) (ReplayFast.packedGroup 6 0xc5c54c878111ba0ca42f4812319a512ce424884d1062208426f858b083f1a6c4eb42e7862e34e2092c4570fcd02f602885610abe14fc55c8d17017a049442c885310822154301831715321e0446e88ab12e6092c17341259a2e281c557841f1a2e2abc0928a0709661fec4248821082208142c586058dda1e044d844b384960ca45038411089e2b6444a82e7823208d2092cd17140e2abc3d089770d8227fc3bb878d0f060c5c54b40bd80a2157c55c8d1709b62abc2b0853f08be0a4c09283bf05ce169c302885910461ff4429884110aa162c18b8a990f121e0439787d511ba1a0408e84b3017a352a302c0510a7e157c55c8d17140e2abc20f853f0abe15840288ab9024a0b9c2d38293155e157c29f87e502461812092cd17140e0494429884110aa180c2c583170a2a1e0446e82b711552ae622b890914db110c5f28cbc824b0a4c21982b7024a1e862198d17140e2abc4bb86c10f4227fe3fd88491042203c2088bbf15d91e863bb87910fae19cc33c46c18866345c26f8d350b7610441948805195e2062173c0510abe14fc1ff82e70d82345c42088550b160c5c3c4879b10a621542c5860318a20c9463b83e28d83115c484844307ae32f2301c8590b762152173c051140e2abc2af853f0866345c173841f905221b4423858b08220c5c102839e85cf014455784331a2e0a4c50385610abe14fc17386030c0a21244268679083e1f4a302c4331a2e281c3bb878d0f221e0c3eb8679062e2a6a301c1230fc90b9e2198d1707fe281c2b0855f0a7e104426f844f062e048c301847f09f20b9c6aa85851a720e7c36086d10f92085c3334603862e33344ff44df909216ec42641238ce61fca028c6050d561a2c3478b9b0c0615842af853f141e392c57385a700a238140914051824a34245738a07155e014431484df1056208470b858b0f411816355868b1736180c3478a0f1c9618142eb85a70d56281c55785610abe14fc6848e53059a11fc06484fb0896048c09280510fc2137e105880f15760c5c4cf41259a12281c5578829197e21b2091cd090b4e21044558ab9062e29b43c640519a121044372862b0f221ca43bb84de806f082c27f84110dca18ac1cf879106320c44292852702460cb40928051006e21fa615c68b18561a3a65fc853108e205c2c58317041637a2348cd9d0d2132be10588e5195d30ae65f8c2a997b11d465e847c987f081461f4e698856378e0248de2988b12246224ced8416194c1398bdd052a33b2733c3db0721365e0128d9691c3238403a4e6587be0f6c5dd4d9d804a008c2f546b38d662eb2034c71100d211d265fc3df197d261e5578e2f1b3900f601e898708fa0eb423c4a9f8a0e2a7a172c9cd05ca37ca731c38b0f7128560ed8a149cc31a3c0ed8ad49cbf0e2c4474e5d8cca19a44ee858f04e620f272dc86f105237fc2c786530cc939666a281bd1035340e1c38d0299df194c6774e57877611d272ac2c7062a0022729c6050bae13e406482cc9c9f0eb423e4d1f973600a25e1c6531a3d027e3c188fb0f32027a5a7c20b04f22f0a3a7ca7709f915c6139865311f61cb45ee82590b0a2caa0dec20b0ee1067616181bc813f193c4fc8a990eea162c5eb83a304de027c0ce82650db605ac3a7856f169e15c26b7c841082235ba301c4c917ce2e6c30185d71c6200a2725cb9b1c953936164868c9c971a2c30185d715a938c626480d3019e38c423e4e37955e38bc43e4e3186c217da713c2c51c3f2af40044e1b976a3562704cb9b1425380e33786670ca6385a5f3c4c90d151a4615e84cf0d2117ee70288331206208a0dcc7910f5216d45f381b90bf5378e023811a9bb713fc46c811b0a29371e41e8dc71059375625287ea9b9f05f45ec4ae18cb22b843cbc6590f2d371e32c829704e208145c74db9801236de0438beb11fe36a61588da5855e00a26d0c19910d1367e4e48bf50011366622a84429b2b1f8448187e28803125420084f29b27066442b4d8b8406195427f810b04862bb46c4c3c10f192d565aa807f1af7074c1334d6f840a1bb2574c17704c90bce66e82af05e50f063c1871707821dc2456c205020a35ac456877094af195452b48999082129442244ab909216ec33b8ae91b3d12a666e8cd483870c5c27f84a90956114c6a384891792070c2cc87c70f0a1d7c44c41c38c9a13fc0e08be10db61b9c2e18d6b0f1a1f4c5f381c30cf135ae18b878311d622626adc4fd005217346f14d599042240c4184d4f870e2eca64fc315193e00a26a4c38d09fa1c14053475780fe11f21fac75707e92fae043831511fe09b4265818300512b965d98a55070e3372273cae50b322faa1fac87f07ea03742734d478b2e34dc5f5c6cf17d526ce1c689b28eab139427180b90dce1d541fa83190742145256dc92b15b619ea08ec11d0b862f9a1b4c01f01ce0da25f0c28517c134de18c85970a292ba632a86770fa61e6447d87d50f0a31ec5eb8a990eea23141d1819d013e0f1c1bfcae906fd031606280a1814203a257ac5c115e9107e3c188fb1a6e2f5c4fc8775083e08543b84d3b80ba0cd40044d35905216ec4154d3187e22132575c87310ce2bac2fc4d2f897611e2477c27311dd349e1fb8d27026a371a1b0c44906c211125c7c72f0faa096433c816b171d349e07d83f69a3f09e4102825899eb33746714cb38c9a)) (q (ReplayFast.packedGroup 6 0x268c4fe849a93470eec4d149fd816602b417b49a3876618524cfc279134525d6000869904f2202437f884c91db1f84460c0010e431a643f94427884e20a2387c45d0c951b66627886e8c8f20cc3fe86cb10a914662ef8a1280df364403744e7905221c4432869d000112ce36c8428873f21344048b1d15950da64268bcb10d500de01b87ec86c3090c3ef425d8e422e8a08dc6330fcd01be43b862d1aed01460cc87f2806f01442598647006e23042b1836108b2013c22185750d2a1ab43578a11184a351c2c78bfb0f8e1e1439289b10fea1fe431a896e806f191c259805104ba158c6128d09142214fc273806f0d1e1a2c14985a7006e1812037c6950d5e363201bc58f09fe158c684853f0ca61c3c2088519073e1bbc376845b08021cbc3e3878106d2225c0c782791a9626c433687f5092600dc037811a8e1f1ff45a788108a3310443b8878d0a4e331c3518c4489cf13fc4168c1d0ca61c3c357899284bb191c68484b300a214fc12e84e70b1e14644118821062e23b44fe899e8a332bb428c85a712e9139e42b8bff09ce27f62d38c1484bb191c68484b300a214fc357868b0b4e2ffc2c7825d1046314c410425d8a7e014425986af0d16169c5ff858f0d1e0aec3238d091422194c12e8a9b07b611d423f8987108209e44bdc97b13c9261e32984ff082225ce37789fc84bb1abc34585a717fe13fc451825d10a21a8c4ff425d88221bbc3b887c70f1a261c351825c8c8f12cc028853f0f12191c4b98b450d5a0a4c3458c770ac6181660e858f0c0a1fdc40f86a51a1518162c784ff0ca6308431984111ade1a943fc82050c0935be329858f09fe2fec6b787c6983b13fc41688571a8a201c41e86530c66081460e4c7785960b242d38bff0b1e31dc4118dbb904236663198c5298ef169c13c8aed0c6620cc01488410d4a177c18b8e2d10a92bb628c8aed0d4a20c25ffc4ff105a215c6a2884b0ca618cc276820511c9191e5ff836108b2017402f844306720cd42ba80290012191c1648b2e97ff31dc05e86450d1e30cc6188ad492e725cc2b18d0d0a7e351c2c78d8d104e385c3fb881f0e161f1c5ff4d8d8b1e158c5fd86530f8e30843198d8c984308146104d8d89fe10446b7c2050ddd351e686882d100e389441e80158216091c00a49739a1a27fc31984e70b1e14644138bc9104114662c784ff17f6194c3e387c10f0a27946b744e7905a194c4b944b389ce158c028853f09662ae468b8d11151628ac1e1c279040a0f0c42b8877109619cc28c4d35862e212a688cd1715222ccc3438c519b2606644258d1118a112ce273856300a212cc31f80bc9a3313fc0cc884d17e221aa273c05109ce24863f885659456248434b88091a6a2072273c0510aca346422d828f0496351c6cc8c2712120cd402e805f09cd351e68b8051151628ac3f8820509fe06642c78809163a181239cca8b078713fc0cc858f109a2c7418b839e874311e423a8be51b5509de515897714562a2c68b885710ee3514425883d089e13fc18b8297040a1e5c1cf87390e9a1f4c2cc83a1092609dc1e144b39a8e2ed47128a8b096621ac27f8bf092431b347078809103a090c490428f9b1a18b443b828f105d36366898d77145606641474d779c3a21da627c857189e212a5d8ca91176135ae0128df69aab1ae417747399a2e2a2c5158e230f8e1f0447482050dde351439c8b1c9a9b0eec2d24d479a4a2a2c25988771a73213464b88589a6b163c5a74b298d9a383c4178b29101134660288d3f19a718b43f94cc1870a002265fc1fb05e932be34385a910e931de05e864518552efe44c8bb51922203a460c0bd0c8a1a3c615868b1c6230c44604bb19b5a34940cc8bb0971f0c5c4264b33909a0c5c6c64aed8b1e279418b86d1133e1f2441986a517b92a6e359802892ef163c0cc884d12ee20fa54cc3171b752a5e1c3849508e929b6660866494573534417470f900e206c72c870e93ff215c428884113af163c5e449779aee27924b9cd0d1096389443483171cba248c51548a38d5e1a3c34582bb057a228a3c4c6af17bd12ce3388d93033238944258d290f5d109e438878910c901463f68051126a1fcc25984270abe2ae42af87e5112b19cc3f3442780a212cc49a8a8b084d1cf63fe8833048e08144d14519889e1044194831709fe18b410287970e7a0e7c377878d0b0a13b433a8b8e884f1f8427f855f157218b42b0853f112a1fec6b787810f821c5410282790216273411084270a3122563f384ff0c5a158429f84110fba081408586ed0f02236a3d0c0f7001112ce51684b289cf0adc6f044b38c5a014449a85611a8502f65368444816f139c27f8d470c5a114c0e18d6b11b60c9c3bc878d0fa61e14272811d0cf6123c05b8b3280a318e405e80510abe14fc259886510e221b442386990b160c5c66186cf152512ce2b08051017a157c259884d108a208431687898d320002259c53f017a0c5c25987ef062e162c54c86d10f92308c3f544b380a22abc29f882f15462a6c43586d109121f2413c866c8247345c18b8123096621544338e2f0d8312943d744b38b1616ec3c4899f0f8e38146018850824734643c38a9a817b02f4028855f0a7e048c414887110da211c41c83170d3609cc7164123817a01442af853f1572345c25987ef1a2e162c091883310b2208c301841e8247) (ReplayFast.packedGroup 6 0x9dc35c873d006e116c325823f049e2844472896f0c56159438f87d1100d239635c845b0c962d1435982bb05c618161fd802884ef1f843f686050e7a01d426d88e518aa23dc34a86ad04ed23de39e807509b623dc689827691ef01d45a28c770d1518163f6807508b61cf427f88e50c0a1a543568d1711ee25be6a28199163924ee126828e91ef194c13c82050dde1f1c6bc8bfb0b0a163c6e388768c0b1cf403a80370c9609341478b4505261812472c7e71a1213fc39e80750822194c13c8a110dde1cbc3e388f71a26239247bc653168a0a4c12d806708f21f8c3f8847f16bd2396208865314221bbc3e38bfb1147163c3f8473d80ea00dc35a893b047e1cf41258c57049e2ae450887ed0fc213fc4518841133e1ff2451c6531a12359c472473d80ea1ad439e8457088a2ae43acc40709f613cc05680c701d11cf63f087ed12761d6413c824d00ea08fc35a803709fe1cf447b8d170be2228c6b3896e8e7b13fc49d875904f2093403a84db13ae1cf44ae49d792761d6403a845b089608fc35a80370c6623dc45147598fc21fb403a893b13ae1d643f3496f8e7a21023acc6531a121ad401b89e912de17c635a840709f613cc056871101d2009401187590c2a184c2ce85f093d3194c35a8b45117e175c16680c909f6101c4b7cd6712dd275e3298d0900ea1ad401b844b08b625ba49dc93b0fc113c60fb816702d203dc667811505ee06c4278496f8fbe082c472493b80ea00dc35a864b08ae24ec68487ed0ca61ad4325845708b6112c50888e4927700dc35a864b08ae116c22588f71a2e1fb4102865311cb13fc3f287e708221bf647286fc91471f8c10286530fe61f943f38297114523de35a8e09168923b612087e2914702643c786fc80eb23b44b78075105a1a8c413407591da01d447b865304f224ec3e087eb0912228c548866c92df01d447b87890d5e28440b7868b11da25bc4ee882711462b4c5578c2b188a208a4b7c07511ee23b413c893b0f8237d4701858f1c4924ee32986af0d1e0a4c345872b1a96019c23e83db1429108e50884ff04f2194c4e687f10f8e163c2a086ef16b6108c5e948f78fda23dc03a88ed111634343f5848912761f1c6f989d71ab124ee3c287f113ca1f9247bc8f7125b046c3f648f78fd61fb447b86530fc123de27f88ed1a1a122471087c70ebe1e1447b8629040a20b4411844d112e086421548f79a1a12244b445f788b200a406780d30bee11f2476c075117e175c2d38935140e2abc3558b9b0d1e05bc01480cf01a60af4165847d08f228441bb847f075a399c18488e711da38dc47b86a704fe25c443348f7903e20ec13c897091db1f1c3e486ef0f3a1044462885480eb01d4028c7ed00a21fc246fc8651b4221aa460c24f04961b3469f470d90e2345c4298d2b089a10446228435162a0cc20e1cbf10c4a27d2080c1990fe101d63f687eb19a61c3403a81010912070c222804f11bd1c3603a81010be6345c460870d0fd5238637780989183345c460470d98321224386800113d91c3660c824d1275041e392896e817b041c04c40758fd61fb4669870d0202306405e80370912070c222844308f211d439b830907ae006c04680750721070e244845903851c360808d170e1a23066ff8bfe8e9b1e5c3e9470d820217cc68b8c19091227a2080c101047e093c12586cd11da209c4358801102a331c3e8829f11ee2a52080c1010fd51bf620884ff0dca1b4418b854309da1d3428a85a71939040605e86fd1a2e00dc35b864b0896040441488711bfe109c4298d2b040a2a2c208869903ee2c9c4dc87d30b4e1e7a37ec0370d6e192c22c847908ea0e845f2844900be1cdc00d8019014a0ad4014838b07b60f3c2d1860a8203345c05e8479091229243f98a8b00ce1adc2f986990202208c2528bd50cf6295c33b82931056169c17a80a503ea3402080ca8b0d6e23041028279139a07dc3e082f50e560a4c12d40bd9b861fb43f588e10d6e1a5423f8037159618ec31e80bd088611146138335197a0eb41c8849b011a01d63f080010fe613fc5458c21154a13fc102856708be388437887c70f8205ac37788e90e56105c1518a37125a01d42d385c30dfa15f4386858502023072610c44500ba017c0048de105a624346ad81ed02c2161407f8c1d840a388413c8c290f8e1e1438c851b08460882576c54517ad2b2e47086b70d2a11fc2f989e993d227b6411882f1a82207c22684a517aa2a2c7108677122a1f1c2e1829d0ebe1da417d891d0f6b1ed421a493b92762bb2470cdc311c230743f680370c9611fc5658445009e1fac46fc45f0fc208fc60c8001049a13fc46f883f103a2c6c54589ec983b1fb423f8c1d08b21fac0e1c7e118321f8c3f285430fe6070c6344c1d88fe2b2e3f08c1913d3081427f8a8b12d338843e38d6d0ddd23866e1803712d2093c470496993fa07dc470c7e1118323043f548df98322a2c5528a111c4609e43e387c10e321bbc474872b082e27a4151867904b2096c46f85c302022c04470493b927620fc40e8b1d15162b2a49dcc1912d224ec6348c15894a1f9a49dc83317aa24ea4b4c811101a2f544b44c0589fe0c5c2594aed95da208a5ffcc19105221c46958c6910712bb6417880b103e2f546024acb920613fc10589d48d83207440786c1102127fe435880110ce20542a28d8a93fb))) (q (q (ReplayFast.packedGroup 6 0x306468b8a070dda1f04682858b1c5e1d1a5cdca270fe52ca65948bc88f6720fc40e8241040609fc43888091aca1ecc594c5850e092b86011808508f211f41d68a8706ce126c13580b116ee2b6e56d8391000e062256dc38d030a0022513c0ef12df28843558b9b191a1aac5108d3d0d1d2256330828e828705a40b281cb02851d3609f800315111c4e3b480e28cb31614306450d85922c32278c5cd0c1903be4ae80ee882b093c2b1864a81df1fb407787e08237116c38940ef806e03bc08d42eb8abe13c2077c4bb096e12e424e82eb1b7a03bc20a855f0a1a216444a88408a1b19843f244158ca6081468b84f1082a1f9a175c4bb096e12e424e82eb1a2e194c102896f0dda1dc43e087d3139a2f845fd81c10922163c56d887685d703bc68b82ea89e3116c62f4421801e2ee2175c2eb0abe1f9c3298205082b10446b38d150ded0bae3f386530d72081420881070dda1dc43e087d3139a2f845fd81c108fe12442c282eb15b62132175c6b908b6101c5d482eb16b909ee12784f1173103be1028d170e9a2164419865916520a5c138869b0922124c28687d50fa61c6437788fb0e5a105c20a842104f6096411086df01de1b1a3a6c74d0fe626be34d87e28e9b10441028d170ca61bcc37687710eda1f043e983ab17f600a42c289af12861d343f949438d6a157c2038942935f20c4286884c91b307b4570411b92ba046a390c6b7049e07dc54184d701ae299234ec6130837289c306411b8fda00dc24e811b083626bc68b87211046216442888570cb216c434e86770fa623ec70547218fc226bc20d849d1a2e1044692872110d2236443549af899a133c35789af1a12092c15c868d183608d24d7c7e1083626ba59fc2bb185926be3f387eb0e4310443da86a30fe1106e35b87211a2e2e6c20d47218fc21adc24e8ad117fe1c8442c88511c0a196434c8e0b167e00043e083e503ee158447489af0c251c863f584110e421ed25ffc4cd0837133c01482bb1619046e08d841a961b1aac2eb868c8e9b1d34586421d8842087220dc41b0fc12b862b0860c8837106c3f589698d4e1f8a20dc653040a25a420887b50fd50cae20d832b0ded25a6702896885d70bac30a448b8092122c21548d98b622b82086c593021a2362108c4130421037631980dc95eb151457a46618a8619825a3cb47022912c631984b094d31a945344acb85922b2a563c0d7158d13b62a184ec823b18b408e42a18a920a8254dc209153528be2f98a2e8dd317645f38b9712261a2c26986e897d31764356868b0972130c34680d70dd3243429e802903a6160c6ab83af1959040e2a28102879b0f34374461d8d3218725eec65718c92f564aa8cf693d71a645ea49b98d3226e247ac63111e9114622889ea89e31aec2784b898c6a362a558c67115612dde0438c9e8d7f1afc5c4425d84820972477c65311dd22ae68488aa8de308143784b5f9a3a35fa43ecaaf10f92d1e52f8b4696b71a645f444b1865a12c2193c62d064d06e62a081b88e4f091c3934a698c9e29a20e4c2af03912ca634d8c68959717946734ac7804633c22bbc57718dd2ae635b8c56872712fc1c948a7830a229a2e1c62d0b85261e3178986936b18cc4da44ed8c6613b24d5c635135504762a2811c854318d415047778c661dda461c64f1185222e25f888a8d3f18c434f4a9b882e2dda52bc62d14ad0eae22783aa952b178471346b3898a1aca517c51f195d28566d788b293ff36d45ed436b880e0daa4f6c631158d27a616c88ec85c712d417149d78ce232da4eac3dd1ac5267e3388a8a8d7f19c451745578366155a090c6dd0db621fc09086be8f6b0814244865313aa2732270c3e909c5037606e84e10f6916d625380dd09c904862da81210a4d170e14d85c30cfd261e2528a56915b16c427f8bcb0b22164c2a0862d0cb219e43ea87d30f0a22b446d497b8b621fb24aec4ff0fd924ee432886f10da20a44234921888a320c22448f788b2111469d844291cb20dc41d88311053161c5e547598d9a27fc432473d8c2a2a042044739954a1fca37ec68b0d1e2e6c2eb85f68be317c42a58547100d17c642585490ff5159660d816689eb224440a402d8fbe090404c87250dde00b45d140a189f2028423b442391da1f7a1e1cd970d250d7e05680d884ef1ad43ac4107889e104431984ff0df901d635a845b0be2192a01bc075006e1cf413b8457088a0b8c08386b90c9608fc125824f0e1211e423f8b29124238e2083c07504ee1cf463f8457088a041c1af42e388ae11141718c7e86bf20a451582e38d5a15d2083c27700ea041c55c428f862e38b2083c7ed04ee01d463f83350672115c222804f0e7a00dc17186950d5a041c49d805d00be00240148de1026a07340e9828f02ce37e41af871109ea028423c41078d9a1fc40cc858f103a20fc5ee820b020e1f1a171c27700ea115c222873d006e192c25f823f1276344c366870908f211fc211427780ea09dc35c873d006e0b8c41489dd1456208c34588e50b4e36ea171c7ed0ca601d413b86b90e7a00dc171824b0c96116c3c48c551a2e0f0c68842e380ea09dc35c873d006e34242b28c5511ee192c50887f10e722d1434582bb05c60f5454d48f79a12194c35c84db0fe206642c787f3168a1a2c15d8a9b07b611d423f8a11130e09e44bd895c8acb342427f865300ea) (ReplayFast.packedGroup 6 0x1b060c2824d1b3e04ac6748df9098e066a0a1c009090e2fac04388ff0c8618fc674814314be333c5ec4691871a1b142588bdb08f61d9403f81830b06076c2dec1b304c916ee0b887f2836706cc148448780122fac04388ff0692110c154c4cb0052060c6ab8bd9044b06cc37a41718d9a308c3e088e91965038e0c28bb30afa0e2c5f285ef03b6394422140b980ae1b1405c818514022ecc2be8117071617bc0d7804a8173002447b8765057e2faa02bc0570fcd004e009866880af0aa4077896f00ae03bc68b8171140e3474071886510e221b434c858b188a080c40b80b916120ab456c40e382e2038c3f58a071a2e1fcc208869103cb16ec3f740e381de015c0b882ad049608dc11a8b930f8609b41558a8d139502e622684110d32038c05c876711d6121a0b8c7eb01de015c15485f31a2e159c2de81710fe613fc244844d08221adc2f9864d094a1a643d781e50abe1a442d389b903ea340400d82890d8233520b8c86510e237fc40b8411089a193434c8203164e1c8c3b387790fa6038c58a879f14e224541128a7302e11b0614989eb12291a46326879f0faa1bbc2f5c2030fbd079624486c1109a19340f245bd80ae03bc156824b046a12a400d801d0b36353c68083f719ae15843908b4c8553015c07782a90b7a1abc159868f0d221a342668c1b0bd61e2c0e787eb15223424503877510de21b438688168eeb34243ba87f10d462c2445d87ee8eeb1abc1598a4e8e1b1a8c32787b08b7b0aa45038d1715221dd446f8d251a3a311449c84890cca1f1c3e0878511d2238443b82190a82145a154c0ef0b7a015c46f8d251a2e03bc15487f3091210442268d170c9a261c43788170406163c5938c230ece1de43e987c70ebe1c324c3c64d091237b40cc81e593d607943cf42a991be349411182ad0496246c254804f072a1fcc05cc489089a193425280e30ece1da447d877b0faa19a4272879f122a02e40e382a892731134244898f0eb61d7c47487c70cca366c470c4a51c9122ee32785070b121ec61018c448f17092c60347759a4a3474432886f10e221b46ff89830b1224e23abc75f0dde10a4107820d16c91d562d487ee8e9f2e4c13642a1854221c2389c26f137d1bd62d28d4d11751b161c689c114de37f46e28c408bff07440b0454983c61f3a150c83f10ee21d440e88091b3628bc2a482a10f162672290c2ab03110b6e03f826c824f080c37741238faa1e9c3bd84e90cfe0b6c2ff4057824603bc129852111be345c02b81268b7b16f445b86bf0052170e2e1808716dd148609180ef0fda34343f8858f0a421f1c68287eb0c9e122433781c504de20ec2de88b714aa1b14014818317b2170a362c023099e180c72a45218fd61f9c244875f0f0a1044226848b123a148235fc023099e021418a8e330012180e1c680a68b8717840c18a950b7f0e342c145bd899a2e141c585df1b0211f41b38d4d04c615fa2c6ce330011015e68687ed0332015c6c9412791be34344388b1d1a4620fc43b848904fe163c2a0866f0f8e1e143af81271cd2225a290c58f0a82376a27ecae1005112c61b38d4c817f0b142f085a080af1134244864d00ae27ac48a8a59017e1c4c3bd435394f20aac61d803e81bb08dc61c823c80af10443268489089a037425889eb122a1e7c0e381e5121500d63268203053209041a98a71045619e4482803500ad0fd633d86770526169c55e43538c9a080c14c824111c1079648a84a50f5e104422684b109fe080c5a886ef0dda1484152877b0f021d5206ec4a5089a1224208864d144a1f1c3e087cb0ebe1da417d88e90efa24742e184e301ba1392091c7e7144e0d4c09187f307b212741df8c191a2e17cc07781e50e9e13f403f858508f62a1c1338293040f19342c68d0483cb34745038c191a2e081c43288391bfe21b420881e4840f180c13f820710ce0fd452b420789122c843d787c1040e23a42e143f5926e1dd21a9c7e7144e048c07781490fe617cc68e8a07077e306468b84110b7a34ac43288391bfe21b40f2cc7b089a09fc590858b0b7e1f1c3e58c4516b61ec43c282fb0efa082410c851703ca0d4c1fa45bd983216f4301c6c5106d16f660c84111a3a281c68b8e2f164216f43e387c115ce1d7c35f842905360c5c10388448b7b0d3c60c8d1d140e345c59087c111d2375c14d82070fd505261c587570e9d048e51380ef0246135c5468a7901a2035406b8a8704da0aac23d8291003602bc01f8ada8247289c2f980ef15c205243018029036e0afc5ff87c31afa048c7028853106621543fe8b210b1615140c041239a3a281c60c8d170822048c6958865107237fc4368803089a2c8463d858b02161f1c2de8c450f0a1d7c17d82090dea0fd2091cd1d140e306468b89870a86048a4c3c207106e219c400827f0b1615140c08666840f1044244844d094a12c4571820704120fd4362c98710750fd6252844d0912104459087c70f961d7c3be8487181a1b141fa4ae38dda2b8c3e087468c072b8460c8d1710e221644358029163a20fc24482bf17fe09fc27f87c31a3a21d455186690f6235f461487c7043220243c28aec829303bc5708a270be62e6c0148bff1a3a306468b8ba91c0a214c428883310222894301829902912ea660c84111752080c40b88151032261e4f5898697ff1c142ce8a7703362a1c5aa4ba98c9a)) (q (ReplayFast.packedGroup 6 0xeec1f187bb0bce1adc0fb85610c29002e0058037093a008460c800b0f62306402b800b006e132c263849d049a00a4097823500ba1fcc4568e3680bb0a4c0148c190fe6355c2c287ed0c5a081a01ac1ed025e059a010cc190fe6267c3f58aa70fa623ec2448e228017002c02b8021183201743668035093a131c265843300de34743ac805b126e164a037c4cb098e12741ab85910c9a0804244806f04aa20343fc80090406042c12184ff0a8a0fd41e087d2806b017402b803508b2002c27e86c480bb306400580350abe015c22c8021001e1e5468e87b3093a1d9415f805d10de0cd41b8830d0cc621c441f880910ea09fc3934663915a19fc682827f0cc627e441d48ad8f8223a43f68a570fdd21be60480090882381a3d9c45911ee309c5708ce91c56297c63881168f2b1af43b284fc8e4f15147164713926e19fa2c9c4890b250d966bd826a86af0e343b285cd16e509563268beb00520a4c0c1867b0e262f6201ac0210016015c60c8357006a09546b840358d9a306401a849d098e132c1b284338f6600a21b2c201086616421abcc190042002c3938d1d06ae0d9441c435784fe19fc3e387850fda0d5c3bfc80110ce162c4d8435782be0d5a393c057006a1d9435ec2bf0b95139e42384df0ff61e54407425580421f8c3ef87ed0fca1f743f7854b0e4d08063268837102a36cc40040b7821602da010c7f300ae008422c84e709d2306468e86cd04aa116410042558fd6127450384890d7a20e412a883a8d7b08743ef44e780ae002c0108459183213a436684fd093a131c26580290b961c1414984e689fb2ffc61384fc89d31164126840d09d21b04613895e8d3f00240308a50804300843f9467f9c5e19a21d8cdab08f900861d886cd183200821b2c83710620d9441d421d840609fc14c824111ea23ec38b8771043a19a22d8c815101e2aec5e4459399861d1a2c8c8391bfe01ba273c585040d10ce244806f10622ca4014406f8c9a2c843e088e90cf600a414985ca806b2ffc27340218fda015c3f58433091200843e988fb00dd00863f184ff0fbe2c84010803487631fb402b800b049a1b0420684e70fd6057c1d844e9881a09344c88449124208dc095847d058224340438d6889cf052427e440d849a1b043b243b198320d5e244822b8fca33343f7405b80b638d433d417181fe058a0afc4530fc901be59087e280b7295c18e400b8fe6002c0af805b00dd05161b9837107621032037c6cd1a4235dc0b8800109ce1fdc037880a8017057c366805b006e12746908057001611643f887f3028a1f54392878f045608fc35e8a5a845728443f6877f064a111c02787df045627b470a41459bf62b146f3867e8017016c69083571a42016c01b849d02be237c0a286cd19661f4c47d8e1b1a42114c36687f10fda15340054357905e21c44bb88768017002c40f8831154a22b2005c00b0fca0a5c456412390d221143998866801716c4410880b08a60c5c1f884ff0d3e048c5e587d90e9216442c9877d06ae002c274415f82be016c69087b19aea1fca0afc6bd00ae016c01b84cb098e3484126870d00521b2c0978011046a074c0e681db1aae160c0af81b108e61bd23d7c827170221920b8c81f170220e202dcd2100ae016c0b884590d9517c62f8886f1006154c42343598d9a34744ef848906b11e7e41b886914d2219a362c443088a0ce419a870903bb11f4623847882e3348402d86cb11be077402b8201093a1fcc548817084031114613803d0d8902e6221844517ca02e20eec05b1a3a1af42f38d2100ae237c365870d03ba127410085bb90e220fc2dd887684032a44343848918061f0447487ed0c5a19da0eec443088a23dc19c805f19d200a40bf813504ca08040ee470d849a296a365ca0716be2ec4343893a840306ac10046c1857e30f2348c9a50bd116ee4048875145e1b2a2a4c819101a206c36587f4890f239441e43b59032161c40d405d810e017415f803f04ce02be057804c86b326a41ac884685532064406881b0a921fd20a1c443088a0c2405cc70908f9016e0a188df04a6348402b805b08b20aa41da8009017208b4243849d098e132c0b880290b0a1c32243c2a90d890566500804b01c706bc08b40b980ae116405c84b10f3e1114613847508f2017c2dd405b8286237c690805701c61a4402d80090c86121c26384cb00521c342c284b102b233a46f0448780ae18745008487022e0d9c1d0461d896211e423a8085071616ee2bb8028890f06146938bb30afa08d41c581db0bdd016e02b86910286237c24482531a422fac04388ff069233a4366822d00b612742dd8cb304fe187202dc057010e23fc1d0805b0d81038e0a188df1a42015c1da848701c6161425881590eea1e7e26384cb1c561e2e0d881168eeb110c5f2847482b3094c116815907410ed6348805682b312740b841438d7a015c0a1845914b6093434882a90012061436284c7099600a40948df901fa1c342d283b507720562386cd571ca11b162228c2715c20182154cbeb010e23fc154808711fe22cc57086c1950e12c402580288b771b3432689bf1965050e46f8d2100ae004434881430d82190c31f86c50e1a161425883a1093a16ea386c185000628045d9857d0f420e2c2f781cf02cd1b166cf812b057e276a360c00300ae038c25886c10742131c26583491551) (ReplayFast.packedGroup 6 0x2132147cdeb10710a163438678850721c462a8b32840320746f688168283015c04283150b19015e01180250c05008604282c105561c44697400b80ae002c2648037147e008405586ab0dfa373434740b785661a3a010c4c9072602dc31d8be70d1e0b1416188d5004217da05bc025116a0b1c35f8d9c81570094570402187b60ec2005c0570016008401b84c7099602dc22c80ab0d6e157c0a08b990d9a109c1008283105e202440e8029169e07bc2c284f115450a0e36684270d32209c3ac8815100200a42e68b4f03de1962100c6cd1a8502ae24e88c11a4a00a4055820110e2396c49b89ce84031fcc36688df1a4a267c70887d311f6122414140ab88b20ad411b8235088204bc0e5800f028a18e405540b780ae008401b84cb098e002c16c820102821b341428427051e109c4a880b6851f2844147882f10d6202440e824312e90a3e5088699104e2054400884504f2090c37f40b7884e2dfc0008a8b0f5e385c41080b70fed0a1635b824f03ee158434e80110ac9050635b81408403015c01080370996131c24e800b118200a446f831b050a08042298a8b108e34644254285856a272411a8de103a207642df414184960502100c8df1a4a2a2c24482011cb60a0e4e68a2a84031b343e087cb11d21df470884e31a6221da0a0c02900df07bc15a80aa8073006c00c85a48043002c02b802106ae00e403784590282127426384cb05061adc2af800f050a1a7c014817f055e07bc1328cdd050e080453342858996131c0028087005230241b2844113410a0e3ac8d1d0d9a094c6928a91091208b471d8c028283015c1fc806f80720d5c010800b00ae01bc24e84c70996050435b87590eca0abc0f782830d3a190452681c885071b342d381d504ca09bc141869910e2202440e8aa31aa50a0e68e8d7102b31c4c33b4143807e02bc1b241419a3a1b3469285f11b5a39243ea87d70fb21e3c3d4877d1b4e0d64683406f86ae0084005805707420d9c08b8159000601bc15882af028203f4131847d00c22482037c159000e00e41ab8021001601bc35b8057074211fc16c87c300fe36ac24d832506920f7c1e8839507760efc305853f140e1d6468e82550d32050c436884719861b3c17342558d9a202440e896b0486042c1018d8882871d646b885b102860a3c1428283054e0a94450415980ae00841d083670072002c0ac82b1055e00a40c48255001211b419f83b084ab021c1a88bd882b300e41ab80210eb2002c03786b700ae0e841b3847f062a081c3e1800900fe36ac24d8325067e0eec1d9802903de268c308853f0c82169c0e4826f02b2281c68e86cd0a4a050c12a878c851f34746b88691100a02dc424415990e221b44238699051d050e5038d1d0d9a35c433f85b10f8e1e3c29485e9023e2012037c31b00730084005805700de11640ac8371088a309c0a1870900721f0c00182b100c1056602b806f06ae002c0ac84c709960da401482af030616842548c1b003a0e1c08b85811ac20ee44d9800882b31164221844506720cd401c818519fe00a415781590b42322c100c117156d00e6004803917d60abc5bb406f86ae00840058057040201bc1b8c4c7099600a415785ca86d3132c2638da517d501be02b83a106ce36dc0378007030a052408b834901fa36ac0a0835106c901be037859b1a920022100c0210016015c1b4820080df015c03783a086af015c005824f00420dc426384cb06ae0e2422c856316ba179c01482af03d60f040bf812915390f0634f8087055609b408a85fe8713093c18d81f70ac200440b38169121a00a40e88129199e09921abc05706e2132c263849d0016093c010835708b2158c52d8b5d0d2a237c01482af03d6060c2d082650952169c60d826f070e05846ec80ff0b0a122433787c70f0a0e244388c91102d0e261e0889710ed0d5e02b83710996131c005824f00420da40fb856106ae00440b38169121a2fac3d043698996131c24e8d2511be00a41fb82af0b420da4728437180ae002c1278021081a0e841b88388881b015c1fcc00b0042116461384450e1236a43e1437180ae002c127802107420dc4100c00b040218740c28bb315ca15f41c582af0bdd0fde69288df00520abc0c18beb00120e3444e858306d316142d3836910e2205c6ff8c9086d3349424483c110ee13fc1b443c1992237b21c4c31b06e31adc0fb856113f90c6e69286ca840f00940118085014e06241d68a4a8403015c620802100160e842588a6f1b7101be24d805d80fe2cc423e402180160ab402b824b1236017c4e482350042131c2208029183637840e581d10b4209941368cdd08e6292418582f506361a5435b86ca8043002c1568021049608d408c80571236017c3e18a4900ba3474503806f040e1a5469282f505e207bc1378cdd00520e0c1fc847508fe0804432869910e1080634a82550f1a334c10042558f0623ec3368aa30d321dfa103c02100160ab412580571236017c037823500ba281c68e87c3149204643658d710d6e35cc17a82f103de09bc66e80290cfe0e0c1fc87c70f0a1e3c100884712a60b9a100c201087e0f8c2d389510a4d080632584430a7e21ea037c45911ee309c597802880bb12a400e838703360eec5d983f68043015c005824b1236017c15689c9081a1b045fa802900120e2419f847d08ea01fc24d83b3076e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12d422b8445005a09dc010800b08ae12d40168c27088a016c014804b18fe0cd404f8b710d8a17dc19c8dc9111e00640d98576813f080468984b5088a016c01486cd062a0c6c00485e71a3a281c0bf85ef02520a8410e828e80b7021406987c2809723dc274805f19d238ac088836904c900b6010800b096a115c05c800b004212d463f8be508fa021422b87750e2205b424b847f064a03a401686b50be213ec68e83ff0052016c15f826504de1fcc4a98a070b021f1c3c2878f05ce211c1a5862d0a4900b60058021096a31fc5f2847d010a115c3ba871102da11fc2228d13005a33a446a82331b0a1ee407e8df91a3a281c54880ff12a627ba016cd13096a31fc5f2847d010a115c3ba871102da11fc132831b04de3474548866b0f8e1e1401689530b760a3c173870b0ff500b6126805b067e367a010c00b004200b4025849d096e12ec04f82eb00a1027e6d2837104f600a42e5825480970084016800b0d72094c025845b082a2ae4116407599ba1f0c18a809f04ca021403f85e70b3e0cca025c021005a002c025807504aa052419c859d013e1c14083c2b10051027e2fb84a880eb094c010802d045a012e010802d1a2e002c13d8201040601d414982b1009634745038a9105060d4434384110dde1f541a4828480970a9402540758016008413d824f0f8601fc03a8cdd003e07c46aa40758bee0d62016c00b055a092c48d8235005a31ac12582ad069900b60e8874e8043002c02886b5004212dc25d8075005a116c2af84070c962ee4128855f039a17340ae402d80ea002c01084bb096e12740288d17005a31ac4a984331a3619342c985cb0e0a0a4c2c28a770b4209bc5aa402d80ea002c01084bb096e014435a8561002200a40f6802d013e073467e8b71080a058c46c81b10b45027e0f685610742041c44f88d8805b07b40088d170b960a4c0e68cfd0fe60f940b3823f005901d60058021096e014435a807508b6157c203864b074e2ee203ac00b004212dc25d805b093a014422f8c6b12a61af415f8a0700ea21c442c884d10ea0eac330809f0ecd01d64a98d1d1a36254c68b80750aca1f540f2867680eb12ac423405b8bfe00a2010c0511a2e002c1468d1d00ea008409589531aca139c2c885650a4e09fc502805b0cea0262095c0210016014403a828d0d6a345c2b0801102560a4c3f9836b08fe125c38881f3026a169c30681b10366069c0b1826b010a33f21b5c5610d6a11e404280c505aa33f427b81ed190904ae2b086b50f86021403f80c5020e00a41ff839309f61c4432181f302d206c4540410783da0e843068a670782168a010c00b00a201d41468a070256254c0108107052610fc23f836b0b1910fe1ff80270d6a11d464a83db16590dae4a98d17026a0d2c2b287c71642357c3a3434b89be211a09ac4fd087e162c13f883a820f002c0288075004204ac0138395069a1ad43208643020d01d62af80748043002c0108029057e0c543e180510d6a0d2c1a680c51726190c27d84f7047a1014238813506462eea095c00b0042014435a85610bfe01d401483ff06d6021c0628b9309f2264424a871102560c8c0f98e650c250dae23c847d0e2207cc4a6434d854e1f0a146c0510016052419c817d0b3a374444e8705051a0d341b581490052345c042814100d211e4149817d0b3a11fc135857d0fe609bc2d3843e8bff093436045778aee0d9218dc5f70f860c5403f8cd5063606cc0f48a01001117de00e8495033517c666b8a770afd17be54e826504da06ac5f744218d72116c20a84208667297c00f88cd170e0024199802882bb157c0ae80290c2618540ea85bd913e16f20e6cb71039a0b522e6c55f02ba00a42e686128543344c15045bf8a0e15ba2d8cba30fbd08b6080822c86670fec199846d1ba5050e043814286d3044416dc2db03d109564a98a071a3a09540f28a0706d21fb4173878111ba1ddc455425590e22164426832904a907960f287ec86d3211c407884917121fea13dc561002209ea02dc05b10e22164426889510e9016e68b8d1b09ce0c5c633805b1c5a0da43ea45278aca16443ea869b0cf2319c71a85271b311686326867b126e1b0a2c9c4e700b615943ea459190721fe441d8b89101916366d1839e8b0325c43a345658f0a0b9a294cb770011149e2c58e4689fb10fc13f84f089cf20c434d84e689e320e44198d99106110fe213869b107220cc3398830884f19345f6439583f206840d58264820f0ffc54084f30e22155c630402d872a1f9c101864d005a20e40838830805b1044326802d0fd90e564088d67072910360d8811487f31c4447c43f788221dc43918b410fc50f060d98ae88743008c01381d5183609b4132816300fe07a21cac811101a205c407809906520c5c2a18c48839b0734309439389f2031423c4389916605fc0bb88f900110da63b4836886e304044388859163a368c4268877120e2f044f2436990da0eac424435982020a0a15ac41110210a9623f84950e22337415a82b1055e00a41498d171b92397c2c285a70db20a9434b83578c9a271215ac7111b9e295415a43519b26214a1a4cc511c71040608087ec809722cc23a8e0d03360ad401488a7009606bc50043398e22066a18dc38d17b61c442ab8dd0856b00241c68bdb092a0c8c44787bb1cca0d2a153cb93046d0a9643888591b32) (ReplayFast.packedGroup 6 0x2415f8b670a7a23e41928ceb08fe2b9c51987eb02da0a8212ec00b00ba02ac103817908fa11e41d68367150e0e44529830902220732103c05d040e021c131800917b612c444e420780ba11f423c83ad071a12c424d8d57016214a2055c05d001602ac0fdc09f121a235429b417983b617b20adce130a9104d60bc88188223075c29e405d801604442aa81351282017209ac111062a002c2aa8135004a009c2e88021006e252429a834107a2002409680fb14ba09b403f815b0d6e337472b860a82b715541ca81b302b504d6005855500bb04d402e89650052066e04287c280bb1adc18a800b0aaa0174004804b06ce081c04f8029066e07bc2e9869c826b002c2aa813512ca00a404282ab04ce0a440598478826b0c54005855500ba002402581350612029c23e85d300fe14dc24d81cb07760ecc307404b88ea11e4042804b013d017618a822d00ba29da09ac3670016155429c85350ba6306c0c48085150e09a2088c00b02220c5409a819b004a0d14221844900c2092c11a863f0272310473285348337002c088813503361f0c04280291c8205fc09b8265050e045c12788e30ab607ac00881668143219c05088728337002c09a831504ba0c54005822d096211d45ed85731c3d04d60058111062a066c1b38135004a009c1468255055200842ad855903f60a143db8a228553001c4ad8a5d025a33741d98285051f0cec56442859a3a34941748b5e84ab002c0048c4103d30d04441413580160c5469282851a3a095400381350ab615645af834705d2052413281d50bd904d6003800b15223494115815d064a0d1c2f681d5026a099413781e90fe10956142800b02220c540cd8367152211fc6928009040e00a412a855b0ab22d7c17389f684ab2a44692822b064a0cdc5738b5f04aa27e43e0828f11d20aa2147c11502c20c5c5ea4161849e04c40f58160850b066c00584b10459066e088800b1166066c1478009050a11d2175c86710aa38bc6e0881885d32a44137867f05cf1f045ea88e9062e0aa642088451096260c4244285804e0f6c01b838307ae26342ad8cdd177a14f20f4c7f315a209545198a6b0f8223a44ca8dd50fcd066e0888d251166002c23a847906ee02140cd8d1d00520e240f4800907220994720801d04de045c5a388cb0b4e0c9456887f105060a145db8874850b2a445db825485071e74636425590ce2d6c42a41e9871223e41438264833704444598bdb05d2066a088c00b022207a418a84b118820a0c01283450f56110c224825500c218fc4c542838016044418a8c4103d212c4116825515c22a1c621425586ce0024675830b075a126c5cf8307031107a6459847508f207a41a2828f07b636ac4c6800883d322cc23c807f010a0954014838904ca07a4720825d99d6110c31f822a84ab11e403f808508ea22cc5ed838700123354100c1e91c8104461008027004a002c0888559067625241ea8255062a097400388cb12b62b2212ecc4111090956100800b0222156401b847482f320ec4398e47100a078c12e41118402009c690800b022211fc1468367150e2a445af826513ee062407d87c700421e142ad8641046a0a0a088c201062a002c12a828f08ea05e4548800907ae18a4465828502210a3625887aa82f3002c100825516be34842cf8a911a3a0a3c18f88b300120a3441283d7077a11dc03f801f02f2099413781e90cfe38fc3e0812d027223a45ea8a3315620c5c44c428d96be34845488d1d0016232c142895514660a341018d050f8e2f543c286ef0a02144c152c51d10910a865488955051a2efc07783170532343c33c428f804e00942368474851b204440a84a505510a164c682d107b634b212ac8b30bb62f6c70f420180160c5457082550ab208042588a87045a0994014822b02fe2e9a100c00b04aa15643e1807f15c20c54100802904560e2419b800904ca07a4631425595c23484005828d08fe12c4543825504ca2a445af802903a207544fb80450a6e1f1c320878505090a3657087c300fe0c54690800b040211d468e8a9100520e2468282650f8e07a43c28e4100120c24115821d0c820a165c88283822209de71e87ee84ab002c116c141168600a2115c5390a6a07642f6421d8ab604c429c4201862a002c0a08bdb0012079655e85dd005107362f68b56834f2c8c435416d92aa05b442b880710e6212c0858501062e38a20b6c16d0b5614041cf416d90920c5c62c89d882bb14dc09b80fb1c8a00a209ac559026a2e920a4c53d156a03ec722413585a22e0c2f64111822204ae3f7812996221fca088c7e30fd61fbc5198d210fe61fc432a86470172104449986c90fa903be41d8501090d02e640a880f103214045e540a193b2212204fc539183614d203ac34711960022025c309001100de1ed83d70a69008629b83df0a71002e0058021097200dc4b78021001612e401b8b450d5a1a2c51f804b08b622dc1fd83db09f6031423e404b8042002c25c86ad006e2d1451f82e30095016e35287a70f8e26744e98804809712e434585a7058e22dc2ef83db07aa2a4405084f108fe125c36c80e90d4a13ec225822b0fd900b64f487de8043002c01080ef096a00da010c00b004212d422b8c7f088a016c01686b90096309c55c840100520abc03a404b896a1dd45f284950e2233740b68265055a02e2016c00b0042)) (q (ReplayFast.packedGroup 6 0x20c2055c45f023203ec52e826d00fe25541378d131522347451986670f8223a43e387250f0a0a440c78117015605040d881a48283199c3e4879d0f8e1e14103849309220dfc49740ab8cce1f0447481e50155045e4aa8116815728cc0a040a7809601740558201001602ac2ad85590a7e017402580a71522347423f817681570174005804b014e02ac54880071a3a008401b812d08ea11fc4ad81af12aa05de3f981770f8e1cc4332420188ea0f3c64a41bf868a31fa0d7c3fb051d02ae005805d0096029c01380ab035e167c04481e90012021c18a847d055a0f6c14241af801600dc23a847d092a021c0048341061614d41ea832303571ae422d8373082a003a055c00b0096017405380ab0b3e02240f48009001615642ad853f116611fc5488d131a3a0616332817d8f8e05de3c2892f039a0c5c0b9c10b0ff502ae02e8d130016012c0538d1d077e009c1298021006e11d423e847f092a1c440338087031e002411682f906820c2c29a830d0b4e0f540be80ab03fe04f4548859f0646044c33281b508b60dcc3e387c90f9a098c1d387850e321ea411b8177009e09fc0c28a9b02e502ae29a85a7031e11fc0998a33061a046468e80ab04fe20fc419883b101a140410188ed07ed05f629a85a7061a094c137832308b60dcc055800e82e705cc0be8426830b21dc51d880882e71e140bb871904ba0a740b9817d8c5e1efc3fe4177957e24ba0b9c29b05f62202061c7850a36086437740ab9522344c68e8133146619a43e387c10f0a23a43f785011186146c08287f3084e2ac40df80c315fa05ca053c38b0bb6398c02bc71108e9012e02e800b00ae15540be804b000e2594014808503b9012e005805d00ae05f435a85550156002402583f9092a029c66e81f502ee00a4158894f148d029e02e800b00ae05f4055800907f206140bb80a7061206aa0bbc555004605dc0fd82648357061400580570aaa01740be80ab009611fc1168535013e169c042826705260b0451987f3135e109c13f87e2830b002c02b855500ba05f4055804b08fe00241fc822d0d6a09bc0d585570c1a169c2e98029010a1f0c14982c114661fcc4d7842682fb171c19c814982fa16742be4135800e000c01182b10bda052207cc0f701f204d429e4117830a045c0d2cb8f125d05b607b80f90a6e04d60bc8264822f04d42d5815b174620f202bc16d000e017402b8d1d00162a440ee80850052390407f81a50a7e156c2ac86390c82045c00e81af0816072464a8d1308fe19943e38785039b2f5c15241a5800e07740428029026e05fc720822b03f605740e78265034a06bc35c8117049e059c32583630021069600382a9072211d423e8497010a08020b6c05d00ae002c0b6859f0ab602ac0898009045a06941fc801d170e0a1c014808519ea0732116cceb18fd06960d2816c839b02ac004855b0226167c23e847906121c440e6817716ce09a20d2c1a50016156402e86390c7e331406287c306ca08b2103c185118a391c43a41a58016156402e82a9081609bc68980571522156c29f8d1d0c7218fc3208c95198a11fc38881a5040e08f41368b91117108f615f822d819200a20b6c05700ba002c11580ab19d600240258309066e11fc24a8711014e008c0fd822d0b3e05b435c8b8719ba148c089416d80ba1c440bb847f04ca002c29b85a704de0a840b68ca904790a860e78011074108b60bb8d1d039604ec0988a910b3e044c4aa81b5170e09bc689820782da19a43e38785125e0c5c426884b0b5621220f2ca33199234e40d8c675156105b66898a331a3a05060c28cc90c8e10442a48c970406212420e87fa80af0174005805702da15640a083390c7218fc66280c9005239040d88b42830b1fcc32686790fa62db447d858f0d8505060a081e482db015c0c2805d00160ce400c8207052607ec16082b1010a344c23c826b08fe09bc45481af0b4e03f4096853318fe28cc0b64207828208b40d88e4080af002c02e85f70672015c10388b31b9e00a42ab8b4280af0ce400c802300ae00240268b76840f00241c680290bba223a0b6c42710ee20fc404858f15e102ae04382071165017600580ab0aaa0174150800712ca05b401285d1128200844a485350272209416a86b70c260b8438742a980362a12150c00b015615540b685d1006e14d423e83411b0d05b6055805d001615540b6428d86ce126c0c480b317b109766a28411161e191a12ac38b054102ae02e82a9055a0954055800b0752097418d855b0ab218fc14683d708860b9e71782e6851b002c2ad828d0a6214bc1f1431b98820ea40058021006e04b423a847d08fe0a3c17383451b550b9e5488d1d1a4a2d7c1738664855309540558027004a017400582d50272097c010855b05190a862ed88ce851b11d423e836704c6251212fc3db07ae263212ac0ab004e0174005825f055a09541ed8037050b0f5c5ab4255815611f4043825484bb0974005425f801601740558027004a0b5412e8255010e22cc1b38a8714a509763d5838b096211d2103ce4f13a102ae02e8da90016081c2ad80ab04ba001c0058ae11c82045c00e83671311097600582070ab602ac0058ae1005239043c58b42840f0174005816d83f60ac457040ab80ba36a400580ab0ab2081c5af859f152201740bc8d1d0ab63494089825d010a021c12f8029121a) (ReplayFast.packedGroup 6 0x14dc0988955152234343f7864f02fa3412088c03f010a13340058029010f179400483370a69021603f803f001604440438085005218e448841138a0220a2043c00b007e04440018087116600a423e838b07060a32088c2c5194d038e32780af93ea1f92042c0850052002c01f85e3004204b44a48255006e24444aa8a910d2a11d423f87ef0c9e0612042c03f0016002404281fb194e00a2042c5e3068214d203fc03f168a002c25c86ad00bb244445b404b8b0e2bc201fc04b00fe12ec005803f0aaa0174265872101ae02140118113015e171c7198b58815f002c02e803f00fe012c25d84cb010a035c2aa81131466045c24e8d1d015e057453c85a704de1fcc5168158815f008c0d2407f8016012c01f8555022e01fc044c965005101fe02e800b007e155435b804b022e027c03f84d7068607ec0d8815b001101fe08b861f0ba607bc4ac8a6709de0bca01fc04b00fe035c042800b00ba032c011803f0ab60aac31c8641197d00fe025807f099601740898a33011212ec012849d015e00fc192834706122cd423f83671a9a15ec2d38110807f012c03f84bb099602bc573805d022628cc06b8085011238cc0058d2501aa127429a85a701c60024494803f14f215e4020826f166a11fc09a885910d621dc426898f0eba269a071c38d0616270c59a40af809601fc06b8085011238cc06a80e3001200fc0578a78826b19344df86768227092c647411195ce3494088864d0cee1f543e9876911f60284055411190b221ac43b884d0b1e1142071c089071a012c03f84bb0016017459a83671a9a15ec2d3847f1a4a0214265849d066e0c2c1db8cf514661fc43f980e30c9a19da071c7d311f602862c789f68113012c03f80d7010a132c011805d0016069401180250bda001c09a8a7f02b901fe03f804b00160894044825500510226005804b00ba01fc0448225005208942ad8e4307b20f843d58e63027a160c4bf86f5055a092c1308d328113045c112802880ff002c09b85590ab60174025807f0c72190404484b7098e0b9a044c0291c82038c0e4407f801604dc2cf8089152215642ad8d1d00ba012c24e807f1a4a2d7c0898009010e050c263802902220abc1b28ce5064a24a4137816b0cfe1f1c3e487c117aa1d243ce88e90142052430c86311c2615ba0a4c9951a690446088814882872d7c6928d1d09ae2a341748e4319c604f2089c00503d200a40a18ceb09ad01fe00581370ab6044c2cf855900ba012c25a84b700520abc5c3807f00120d1c0a4c307125101fe388805d0016012c25b8029026e167c0448005028614c4184847b00fe007c1de84ef00ba012c25b8029055e1ae425a8137152214fc24e81a30c8228cc3f882f503be1fcc34b87cf0fdd050e1578307061611cc1c28a4a826f002c025811703f600a4053892902ee027c02e8143000e390409b826d04ca11bc2398cdd0b3e038c127816706b601d418f84b5081e0ef20a1c00b0096045c0fd8029014e24a404f8ceb04ca002c053892900962a2468e849d04de377451987f30fe21a5c6bc87c114fa1fba02ec04b001601742aa81170286001c4b280290976021406b8a791c662a1c15489848287002c025805d0aaa045c0a185c70292340403f816d097608020bfc811056a10d20b6c1fb031e00a20a1c00b009601740a180230359050e2aa811703f6050c004802902b7029c49441438aaa045c0fd8005005206bc2e980a702ee1ad42de860c822f0f741f0853481f321dc2a6884c8157215c6a2843480bb0174025849d0016050c0b6853f0ab6156432080ab0996021406b8c8f1c66045a055c00b009601740a1816d0ab2156c29f80071a2612740148e4102fe089407180f904ca0d1c67484b501562d7c318815b103105b60b68023010a035c71985ed02b905b60fd80291c8205fc11282db02d9050e005805d0096062411e8143044a00a404281e500120e3459a84b10af6022429687ba828708f40c4804b0b3e0224563800b00ba012c26b8029040e33ac2208142840f081c005423d80160174025823d0c3e08965a185dd0306160c239822506c908f602584bb096a002c0c485590ab614fc02e849d005208f429881170c820afc11a4117946602ae68e8d1301562a44446883f022e2ac211ec1890016167c044820780ba012c183811112522f44136411182f204420d7c4d719d6027a0c4c18900ba012c00581af040e135c04f81fb17d633aa103c1af0312012c042820181ae0794004838d166a2a1c13341e581aa035c1a941b189ae2c5c04f41af83120174025800b045606bc0118a8d014e07ec4948cea835f01740258029035b021406b81a58a4209b20c4c00b00ba012c25d81fb0c3e06240c7c5dd0306160c4948b308313002c02e804b097607ec04f84b50052029c4948009066e06240318ddc8313347402584b51a26127451980ab179a35e20bbc1cf039614da055c7c70f821e144748ab110ee21d4399884c814f07440ea853680bb002c02583e107ba14d42ac855b098e390c1df8027004a017412a813905aa02aa02ec00b00960f741f0853507b212dc013802500ba1eac44784b1077228540f4800880bb12dc01380250b3e02240f48009142a0d9c543818917b1012e02e800b0096029c2aa86b50ba20ffc01b86130c1606b402b41418b561fba08bca910fa6343c47d8317117a))) (q (q (ReplayFast.packedGroup 6 0x2b220dbc6ab002a31040f2800d1522009c0b9802500fe002c11e81dd00ce038c508813b155e06dc0e6423d8b4e0cdc18583771b2a08ee3e4879d118a1fba0e6c82310162b4c0eb40e3955e20dc41d881f0a0208f203dc20b0a0230a2006c1e50d0a1aac0138173004a01fc0058143002a3104071800d08fe11e459a807b03630c241a3400d802a31042d3802702e601fc005814301de08ec03d847d06ee1fc454881b10a7204cc00641b19522156c0e6407b8b3e0334041807b05a20a2c004830b1982007c0d8855b10f108ee01381730b4e2a44077800b002a14cc14d80cd0476093400687f081c707942d386ab004e05cc03f801501c6091623f8e1708f2019c103c20701dd02e605c881a840f2a441228a9119da09520f2c027002a01f634982cb004a002c0f28206804f01fc005814304be1abc03e80270051097e0058143002a07fe488802880fb0b9c00581430d0a01f42ac894880fb01fc0a182e70d5e0b3434286ab0016005462081e901c611fc23a807d04be284a071c6ab15ce1fc43f3841101c61fba03ec59f00fe11e423a802900120e0c03e801f03fe0a2c0d841ff80fe002c2ad8268836307fc0d842e99a8220b44fa882085cf002c0a18015128e1a4a170cae702260b8417387ef0cba14042b6879b0ebe1bbc4cd88410c6e203a173c625082235145e5884085c32b9c428881510ce222420886370cba14042594027804a009a053c837014e20f216dc0d3019e0a6c47342d58fb6298447382d1195633aa089c827105620b40898820856b206432e8bb710350a1607d813c85032b5406f42698d260b2c1348d8080a7014c4154087810e20ea12ec12d004109561da80b88287002c00a807f02850916676881a847b2034105883303af18dc62241b799da1f7a09dc13b104d050e01185e5194e1a2c16482bb0c720a1209dc81510ce20dc2c58cec814f276441840878e6620c2029c733104100ae2538052802b22c426480150b86178400581d7161a2e5c357815d010e00ac57381430ab2029c2be858517f61f3436a813b089a20cc408885718021ff209dc837050221a2043c00b03ae2e5c2f0813b0c7214da015c015001605740eb8b970d5e2c342e181b7099e1334264849d04ba00ac41985fb1022215c3fe827317ed00ae24e84c9099a133c0db80150b86002c0eb8b0d172e1abc12e8653082200ac41b883d101a122431b820b010e0c9459d8b270ecd021e04f8559192e20c2015c00b02ba17840158e251036201c70089030416091411e87c6805709cc208800b02ba17840db82810912240c3e387cb0f9a1d7c3b4877d0daa30342da86a909c60c3412a83e507d22b242ac8325010e2cec21b802b0c6e0152140c8151002082c14a8c010ae21cea12ec827105a207c4118e1714620a041928b3b0ece1da447588fb0ef6138412e4281905a027c4ee853f0ab2208418b8c87134d05762ad815c83af002c2f084cf099a13240eb81d303f6305c2c1855918b50976413882d1c2e2e8460685b509c60a441f7825d0b2a380a00ac01500161abc5d540878bca258c0434015802a175c0058c89161909762448ba10b6a1b9c14086da802b00543f8404b8a9e1f7200ac07f002a132400587ef0fc214fc24e825d15a217940254015802a1fc2157c637103500563f7800b099201fc00a42718ad625e211ec6370e4a1da4114893f1675005656880148287209c2268822802b179424e80150ab21f8412e804b98fa2844025883308220aba025c23d052a050c3fe82710095050e32e84110a02050a11ec23d0fe9050e14a82410c6e1bdc31583250e5224f429d401584ba050c41888210ff62ed400a41439522050c39986d10f922fea0a1c143103d0abe508881f0ff2203432e86370839050e41387f707e2050a12ec55b04b908962ae8224854b219c2dc8800854304cc668429b88fa0f5c18481dc8507193c141856c85230e8c1ce84e282f72f6c23a8479070e01ec53b817a835f142419540278992009c1a281c5167a06ba146c08303b90a1634981c503f509a63498269059204cc01483d70a7509a612e82cc84c72abc47d87991af2231451442618d622eaa12ec5e507cd0956418880f0f7a1fea0f4c1e9005108f63e2871b0b7108e665e839103ba006c39b4225826214ea103c693019e077423e8201861214d20f2c0230d26033c0ee847d000e0c245ab41cd92aa21f43e487a90f3a231457541c58bc60f0a02dc5cf117d00364aa805b0f0a00343d288fb038907261648cde8363063465c41af835e16ca006c95515d617e42dc800d100106be236825f001106b612387dc834b1e1444b41a38a9e2f4a0c4ca110f8e1c640c4419b90ca1a9c41c418f8b521fb20c4c27f04350616266891082fb00a40b9c6af099e2eb20b6c117006e11f20aec5dd07cd056e2ed8e5e82b30d1c04f41498266093411c8a3c822300dc184809e810b156c099824d008a14e446a8a3c80ff00fc03f84cf058e066a03fc03f00fe1aac5108d1e80ff01fc01f800b0d5e0acc51f8cdf115d01fe01f8085001604442ac855b0a7e133403f8029058a170c66f86950fe21fbc54881490da21f24661879e82931ccc0b981cc8287161c399856b0c01044601f8085099a002c0a1811100520b140ad4143805222dc2f2815c826f0b1466f411180fe00fc0428111099a002c01485e50b86) (ReplayFast.packedGroup 6 0x80c123863101710e9612387ad04fe06143e343a382be0e8650f8428873f032466241ad835a1f8a1cec7e907da1f921cdc4d119450c764c08e208313194418e40ef81de06245014393872617b401289e6872b22443ef439394361cfa1c8c2050de50e3e11b874d04690e3620987fe81db281c07687708717104c3f4405980b20022076c0ed1056197c42f41cb83b2072c306438988b215641c1c33d166e0f84177437f8d5e2fca037c02300dd0d9e1b3868c86e32f7c3598c74842f085c29a436b986230cc506436981ae050a1b2c4c306c90d9e1f0814286cb13140144363800e2b7a1adc7010cc90d663e088e90d021fca1a9c85b0d32218a1a8c57d0b060ebc1c742bf886a127c3f4414d857e05321a6c6210c4a104c42d886117e2210a10cc7850ebe1bbc46d8219085d0d2650c884a8683244c3478cdf142d0cfe3f487df0fda1fbc101863516c10ce63f484a30fd5073634c84a3192100ee01d81cc866b3294491827c8667120c38087348343162454f84630cd9043e08781a11bf10bbe22382b5088505060a087f2830f0ac41324107830e074c08342d786660b5c17781eb029e14dc01085ec85af032416b81fa86670bdc178814f148614da12dc0d7141109662428ad6832b166c202860a81eb194439787730f8e096c12c84650cda03d4181839b032a01b2195c50109fe1fbc5f487ec864714fc48c804b0fe10c7e2038a1c844b1344269833d044a00a204bc1c7012d024e106820f0d8e0df404942a185920b2c1508028838f19dc0e3867a863b0fc4351848314d90c6e01484c3185d0c5635c864a861720d43e287fe861308143f043079582051217fc73310310be63578b3f18622ebc01442f38d46163c39a42e9925617041e5852a85cf196c17f41a18342058a171c20512010b862b0876285b7116c2af87a2816702cc24c41f98d3a07e459642d5840e05dc2e9841a856b110406a809e855f116419e85590886045c04f80d5088d084632b82110ced085e65d853881d313cc27d80ad01d1026e35c845b082900c647d88eb0ca2104c16e86650852067c04d83a50db600c410b8b070ee100c60188b268537129424f881d001a204a0fcc409003a07e214ac26f02690a0e12d8af904b10a0647486a084d322240be842884c712b459d425f963a003409d42558a021fba122cb1b0e72379a11ec4850fd108be4098299106908a634d8832840f05dc4ac41e58982115c22241cd855630ec13341c595620c74318881b101a202c2d5867c836f28dc6f38678830b042c2a7858f0c4d05f60af87ea817b09fc05e41738ab605220adc0370721051e0b3816503e204520a1c4d5001a135a09dc4130822213a089c3d507c213ea071ca35126e388a05cc27f05322c8404c87cd0e321c9436a821b028e2d02043c00d098e10f41154027801a131c19e822a801b003425c800b0d5a06143458e61001a12e4005805b01c6021c1718d83168a01fc35680b9059a2fa4089868b0b4e2abc548813b002a21cc41e881b04e6082c28080270dde0ddc3e38d5108fe19b209dc00d00fe12e40058be900b6038c04382e31b062d1435680b9135a044c34585a7155e1a9441d8833101a18dc10585010dde1e6c462837708f9044e41686a5103d021e071800d09721ab4345800b030a398404340e3801a12e4356800b030a02e40be4087801a01fc25c800b17d2021c5a286ad017226b4071868b0b4e0a4c02d851f05c611f414d847906ee14e423f82630232280c39187c9142209e43ce81b7056a23b41144087801a2d1403f84b90d5a002c05c89ad01c62fa4557805b05c614fc2ac8a91010e00544398d451036212c2808a98810f0034005807f09721ab45a280b9135a038c006800b17d201fc25c805b0d5a1a2c2d3853f0ab62a442ac8aaf08fa11e41bb847f14061f1c3e487850f3a021c5db88ef1009038e03f800d09721ab43458ad30016016c2d38be9105620b42c4881f08fa0ddc13f828281bf16744b6860c811f02d404740cf85861a3a05cc5e50d15003600686950016061405c8029099e05cc02d8d0c81731a545d58cdf0bca343464488be80fb175c72640279a8a20b4439865d0a021bbc3cd856c802b0abc42b400d802a002c00685d90d161abc06f805b00fe050c03e89ad11a2009c23c84450172191429b402780fe050c00a800b001a037c2ec868b0d5e016c03e89ad004e156429b847901730d9c2588b1f0af901f6140838b0f56395c0ad4027802a002c00685d90d1601fc06f89ff004e0d1c31c8534804f01fc00581850d5e0712006c00b002a009c00682db00fa0b540058015004e003403e85cf0b4e2cdc0b9807f048a002c00a8027001a01f42e78a91166e169c05c82db0d1e05cc03f8aaf022603bc10382950416019c14d847d11ce110c1bb804f0896191413185390e460464117861b0fca27d43f8400d801604ec2ac807f004e05cc00a800d0d1e0b2c34585cf1522038c2d380cf05260a6c23e853906ee046413187e70e4630442d8413b804e0054006868f019e04ec23f8478836f2a442d3861918220a0c566413b80fe009c00a800d0d1e033c23e837700161a2c2e78a910596169c05c8aaf15ce0ba410582e0801b0794342800d0d56009c0b9807f0016005462083a9039a06dc23f847900ce122409d41cd804a073411c8c9303b907362ac83370292)) (q (ReplayFast.packedGroup 6 0x1faa07cc7ed120e1f92077cc3305960c6a075c6a50fe1035e35680bd058e0b1418d40bd8d5a1a3c34685e106c902662568811053220ca044c48910d5021e6e58000810b00a42ed89488107120c0e6407b8a8a047c38387230f1a1f4c0a580c1023a0ba40f340758406042c58c4015802a049c40d4063924e086a030c4830c2e09fc51289250f7d014e24083170aa2171201ec363028d00b62068115003a1cf2013c81505362042011c389121d0086005855b001a0084011824f0d6e07dc1f58027005a026c39089fd08f211d4524894d18f20bd2016cb9904f61172013c00b07d605cc0fb86b7049e2e642ad845708b225044fe801100521a7417084cb0a6636ac23c40238042002c0118053004e2cdc45284cb1191009e005802302e600842ad803d03da009c016403f96d21f8a013c03d0022009c0ab802103da003401f81f30316014c07e403d8022014c005802302e600842ad816702c600f4003825d0112132c02bc00d007e190c11c8444807b002c08a840d003a015c22b84b5121200f41164057847e003401f824514220eac60c87f31c6e1cf43ef88fb0c9223d2029c00b004605cc010855b025a04c401640278016008c0b980210ab607b40138165025a00b6005800d007e015c4a08ceb005223cc17785350eca32f422b85a706ee306411d8e36804f0084006803f0016008c0b982450ab60eac0a780450b4e181c325845718321fcc71b87c111d21f7c31886788047002c2ad800d007e0eac0118011004e093409985fd12ce0d8c0d48114804f091451987f314221f8c01687ef0fca1f9c04c80bd0a02162c18b84110185008e1d689af075a0084005855b001a00fc1d5802308b61ad4203864b02e628cc01385a7119206dc25d87d309e623ec23f8e22804f14dc0a98612804738dc3e088e91aba14042c587e10fd61f9c102862f1889008601180211522003401f87f10fe605043f087e70fc618bc20f4023804201d4011800b004e115c25a8909007b06fc01e40279522002c006803f0fe20abc71b87c70f921e143d481230fca0fc42a681410bf1008601180030016156c006803f049e0084013806300a601840b48161002200a42658b3680c3093c001800b0ab6333c08a8019009a32040fd80eb05d9009e127855b0d72026c0088173004e05a2029c0750046002c2ad84c7068a2cdc0df8b3d00a500860f580210d72008c005855b001a00fc1d5817300ae0182029c00d16be08043188a91001600fc1d58345006e14d46d585a708ee11fc17289c50f8e0a7c3c280531059015e02b8029162e045c06b405789960212010c1eb049e01d4011800b0ab6003401f83ab0c9605cc02b808708ba01ec137808318820ea40428029067600840aa836e810f021c0428029162e035e01b83b0810b0014012828c8107045c26b80d701960bc202bc24f0ab6192c002800d0136115c02b407580460014001800b0ab6003401f86951a4a344c127809b02e6192c0088457004e05a402bc057022e2754115405783e21c4404d80050ab6015c23c803701060562013cccf05ad008e005855b001a009c088807500c6021429a8045060a04c40f48c6b00461a54689824f0291008e006803f004e001c0058085008a04c40c6807500c631ac1d580230ab614d419b80f9060a07a4088859f152203bc07f815b0d720526072805713c20bd207fca910b3e002c2ad80270222003403a8063000e008c0428045075600fc29a833701f204c4635818d01de004407f816903be015c1228b0b111a00b45be8b6880af07c402b40ff9422156c1d580ff199e052458586b905ad0526446827f005a271a077c00d007e093c0a88153051609140da871108ee019c67787e0810b0034005802700ea018c0118a33007e2a442ad83ab0b4e021410e813102ee0cdc00880f902ce093c68981b70fa623ec44687e2810b002c2ad8111001a00fc63585ed004a16ca011c00b0ab600340428919004a008c2f64075800e156c67583af043a14e4099839280c70034005803f075605cc030cd2500f609e43f0402780162a442ad800d007e0eac004825d025a232c29b85ed039e05e4011802700c2349403a833d00c60b4403d826f14f6093c1768a4903b901d60068d250016156c12e812d0a6e17b40e785a7007e00440b38163029208fc12780ff1c5e03ba030c00b001204b42ad807508ae238c484801100c209340b340758016156c004812d0a6e169c12e800d007e01d4031809b05a2344c3f9815b848a28cc33c87d311f6056a013c00b0ab6002412e800d025a14dc2f6802302f2169c548803f0756127401384b500ea018c04d82d11a260914519835902b72fec3f04027893a002c2ad825d001a04b429b85ed004605e40e7803f1a4a135c01382b516be00441688167049e056a088c00d070a044203dca911466069c43a886b105e097c40e848900f5069e5198a9105fe34a433387c111d20ecc25281a709ea209a1d9c81110aa208c70285ab0dad0bfe66c8aa08403206440d8815179e203a07cca3310ea20bc12f881d041621dc07c8b8f19f5071617f880e82b71fc41d581c50faa1f5c3c287a902461f943f7854d15e50446088820102b50ebe1a1853482230f6c2f68e67004604421d6c00d0fe50eae555800d1a39017602e868e84e3154c0f1858704e216e2123c6190c62203c5f8881a8173) (ReplayFast.packedGroup 6 0x1eb443040ef80ba035c1b285e10bca281c1d581d50bae1a2425f80330d5a0034338841502a205bc12f8a9101da03bc3e3866d19f204c42a28075090a204a077c78504ee1bba076c26f04f209943f040d780ba035c3568033082a003434786b312c2076c01483fb022613cc073800f09320edc1b640d780ba00cc35680ed03b603bc16380d7005103be02e80ed03b612fc01986ad01de03d42e785e30052032427b847f0d062a443f08a7b075619b407987c681eb03bc1d587e1040a19c425f825f00ba03b40ed80330d5a05bc503800514f61bb43e0866d08fe13dc27980c90c0903be3f084bf00ba03b40ed80330d5a00340778be90b920b3468480c9130229ec27b847f01e61f1c451866c81e7081433884bf04be0cac37740ed8d5a1a3a06bc3fb01d1017635680ed00ba035c25f816f0d1a1a2c149849d06ca03cc4ae82bb001a26043f082790ce2097c37786ed0ee61f1c38a80f506161214232866d06ee16146d8800481eb1ab42b187e30f5a0c7c3f840f3801a26043f082790ce2097c07987e50fce1f844c084ff07221db4227890681e721744238cf910a60c5c22784b3132e1d7c07a40d78d5a03b406b8a1081db1a3434582c506c9035e01a830880bb01743f0820501ae2fa4356800d097e1a34345836518e6072429f85550ab22044407881310320ed460888d681af035c5f486ad001a12fc346868b18e614fc2aa85590ab62a443fd88050ffa1ffc31b88d681af01743f08be90d5a03cc06b8243097e1a2c64480ec81af088c1b080f30c6e1ab43458c730a7e155406b40f38d5a1a32076c85719c2215206bc00d17d201743f080d715220eac20c832b00e9035e4308ce110bd02f615d82bd00520d943568ca2806b1ab416180cf0d1a29d42628365098607540a44033817a00d4356803305920b2c1b281fe806700cc508832b017a2fa41d5867108ae097c22d844b001a1f7c3f387e9143e18dc24284b2817b115c3f380bd0d5a03bc22b845b0896003409287ec817b115c68480330fc219c412f845b0896003406b87ed09fe064c47581a1017a204c18b8258817b112c22b845b00661f8406b87ed032613fc684867104be003410580bd01e603b20d0c843101e197c0de41938ce2097c006876701f2127449a81258fde1f942a181d90fd103ce49a849d01f1035e3f6800d08ae19c412f80330fc2342427f87df0416035c4c0877081af1ab4225845708b619c412f87f118aa035c07c849d0f1a1f944c984ec81af13fc22b8d0908b6112c3b3876b0f061d2c3c880bd101e0c5c19484ed06aa17d428a40bd8ece00cc3f0867108ae097c006820b19621dc2019c035058e0b1401486ad06ca1a2c2ea85a701ae0eac16182b300ba19c422b825f08b6112c00680bd039e1e343c988fb0eda1fc4019884f10aa0684419403391f61fc4092879911d634243f7858916f22a7c2df803310860684418403381e61fc42c48d09065210ec01987e908c20df41bd866d0d8e2d240c986de824b21b467c81251071073e01a82c7058a00a435683650d1617543f884570fce017406b81e70fde221c3f640bd8756112c0e789e3017a2124420884b1086162407c86a5090a2f8a05ec44b039e278c13f80bc839f1e343c988fb0eda03e43f1884f10aa215c0d0c485024b1a944e940bd875602f43c6879311f61dbc3cc876d01f21fb4427885510ae06842428466817b0eac4f187f10d4a02f433487c70ed203e43f340bd99f212142a3884f136a217a01ac45708b6112c35680bd024a00d402e868d039e1a3c6ce8365098607540a4867104be1a3c24e80f90eda003419f41498e9e332a01ac125017a19c422b825f08b61f8401a81cd0fca15343f68633065205243f741d9890a07620f3c45b0fc9073635681cc806b00d43f841d9862e162c56b8787152500d605e87ef006a1fb435688fc806b049431986ad08ae116c05e83ab03b200d43f0867108ae097c0a8813785c61f8a01ac45b00221ab40f387dd0ac200d409b41e7849a1f720ecc5070ce2097c2258a110c66147c379876d01f2127434741cf8d5a288409b41cd99be04de1b2868e80bb1ab402e813706c9070e3f887e10b1e010c5fd862f0f8e1ff43c2854f19e506d62ad8918835f120c20c83330ad230a209cc7fb027220c2018c485006106a63558a210736282a0cbc01b080a0edc0cb41a785021f020c6c63d046d062e5658a1a830308cc29e40cd8832120c5318434816302c424d405b8aaa1aac0e485cf00b623f430582cb07a600a2002c58b0fdd000e00280cd0005001670c80cd000905e62e381e101be2c7a0bbc4af053a19ea0b3c27f05b905961c1890e82c71ac413085cf07e625220b0c4070d76081c464894882b7092c18a415987b20da20abc4530385055619e84b5088503be07780bc827306044464059827201620a8c6ad04960dc415c8e4d03b208d2018c8eb006209f203ec07d16f6092415c8bdf0baa291411b414f8412011c10f40938c46024a0a5cb010799038e54580e28293197461f41478c6606ba0a0c62f04c500ae31b802a821b15040864069897601a2045c44d16b501de3178b9c801301dc0044005800a022a001c003011504ce16e87e8826312143ff411f890a20d2075c0eb0fc5047632887e8822f120c5a541158fca1fac19c8af68223104c41a40ff948225f207ec7e9093e)))) (q (q (q (ReplayFast.packedGroup 6 0x126a004cca103ca30642e38023084603cc3f98c4b0076111431d803f00122acc53b8c98807f1a740ef8dbf009a006c054840901b2182c14985851a0a1f3436a803e807731cc0688dbf008200ec50880ee81ef02843d6811e8133026403f81b681a710d40a487670ed2222447d877b134e0bcc42140cd802a156c2ec8125036a14d4192815d01a6003408e87e30fce1fac3f487df093e18dc56880cc81a7176450d86e90c76034a052c0a5000500b612786b703ee1584170816901ee00b20aac45502a902762c7809c80db01b43f9817b0e5a23ec3298279002a312c33689cd0b0a001434a88a30b921a341498b2b178505ee006806d0fe5027641e8869013a2182088c3610fb901b647d806d0fd6035e2448699139901b606b86b900da002c38b88fb11d61e0c3298205032605d4088864b0896116c22b8a1f0fe21f943f3827b082218bc4cb87dd062610b43b884930aa22bec0238afe822315543f8406d80da035e0bd87e280db035c33888fb11d6194c13c818f1896044433689cd0d323494209855500da0014317875310a20cf4134418f8e2e063c0c9c23f049e1f443ee418f91f6035c3f486b90ca60814129817508261fc42aa864b08ae1f9c31787710a021fbc2e3875302f2160c0ca8cac82eb1a5c6f741119896064a06bc0d70fd901b62c585970b321cb438b865304f208143cb81bb0a061444036817504ea1b8a06bc17b0ce223ec3298279040a066431684ff0ee204ec088841310c2063c1c68b9901ae115c0c9c3531399063e38b8783021615141cb822082f71cb447d869b117a0a5c2c28bc302d605ec002818f016e002a0c7c8fb04f204ca0bdc8fb0ca61eb43f84161803a006424c415187d212842714131865e0f1c1e5846482572c4c5488c7b05d5045e72e89371469026633b80990cf103d62c789f70f8223a43e3875f0cee19ec0e385b7017621fc3a880f507320c441c040f5834610bc0178b2481e732d403f8a8a8133026411740f185e606943e340ef8fc22a2c13c801281c3156422d8059080e06ac0078161066e0dd44ad8de4812b116c1ba8373060a0c8202cc4070d6a157c22d800f05b60dd41828197064100ce01980f50fce2c4c3f980ef01e6045c02c87eb01ea1fc4589809501de03cc08b80590112169c092800d0fe21fac351834f0a3e0eac54887e9107604c44064095801a097c044834f0a3e0eac568817a81130a841268a3c80b32a443f58b130fe203cc07a81170256169c1d5815100b221d4078883a80b31a8c2d385af0b5a097c0c7883f0112199469187c70f9627cc3af87690efa0c344c78193094e1b84381805907ca13ac04a80e080b3092c564828f066e0adc5c88235046e016401441938496138c1f28ac9051e0c9415b8ad9086d063e07887e282a32c4c1d687f10256045c0798b1301de169c1d587e9031e05443f7418f903a049440641518d460d3c28f813188321134098412b82a204ac3f88117069e03d40798b1307561fac0068ad104be147c0bdc7df0d4a1fbc2c481310fd1054658987f3022e03cc07785a7024631f44a4863d0596323c349414996761d9c4758996827327d4420411781ea045c3f34131893e18dc39a81af06661f1c107820d0ed22b3c21a4117825600343f487f1026204ac68687e5022e1fac24189d30fdd045e00687cb0efa1fa408b87ea826303cc58980ef0b4e1fcc092c6af02471a34639868a81eb00cc07a8123049e08fc3f88b130b4e1fcc1bf87e10fba11ac3f54033962600ca091c0f501e603bc2d3890f02461ae422b864a824703bc07980f50b4e0ebc5898b5f0d5e192c29a89d512c1044e0ab87e481eb2c4c3f980f501de048c325869501e6169c59c83ab001a00546258a910225034e29a8345088a1a4c06981fa824703cc2d38b3901de14d41d78b1308ae275431d868b16bd044e089812281eb04ac00a800d1896343407985a707562a4408980f5024a048e0948123069a0e8a094cd0d0ebe1f1c3324125844a2cda07ac3ab0256003400a8d0d1522044c3f780f30fe203bc2d3800f04a20c8c15280f5067a11641838b368227312c5e240f18d5e03c207fc481069103be0778b13075903be3f780f30ab61f7428080ef0fca04a400a8a910fd6014c3f440f58fba03d407f8271027103fe241883481eb03d4418850113e103d60f1813901fe274a079c7f10eaa1fb2077c7f10fde15640c740db87b2160a06bc4571c5d02f62ad815d0b8e25043b2817b005102de2e3857c80bb1a2c34682c5143500d603f87e080671fcc00ac0d700ba00cc35680150b9e17942f181cd06ca03bc014401580ba00340b780b706ca1a242f085d703aa0eac503800501da00543e3823d0cd900561d58671097e097c06b87850dde081410187e1006a071400a40b78ce212fc12f816f01ae01742d380330d5a1a3c0ed80bd01de00a42ef811307aa0eac503800501b613cc23f86d901e613c405b8bdf0fc228444b940f385261eb435287c70f9a30a43c286d5040a080c16f87e104260b0c44b881681df00941cf40bd80ba076c01986ad0baa24d405e80290756281c00280c905960b1c27b8a1114f611fc4fd40d781de017406b83650bc2179450383ab03aa175c344849d097e0034338816f04be2a4407680f30f8e1f043778741040a080c3f0803504da204c0338485032103ce336811f090a) (ReplayFast.packedGroup 6 0x1fac3f9869901e612240008ad10fc201fc3f480350ea6001402987e70f8e1f043b488e90fbe1fbc33b801b035d00d6192833b066e00d42c28005168607842e3813d01f60d4201ac08b0fcd009e15785590a3e01041a787eb0fe61a640798489014628cc01a811700fe009c3f887e902761134179858f0f8e0ccc0458045066900d6519851f0fe61a640798489004e038c226841100fe1fa401a8141064a1d4c002805306660cd43e38045808e0bec5674041808a0214082804514661fac3f980fd00fe1fa425180410012043e3f58699091204aa082c7f3020a0404020c04514661fac3f980fd00fe1fa425185630d3203cc2448b9903ee1adc22589b90b4e0102082c085008b1fac3f980fd00fe1fa420980f30912116408286cd008a1f543e988fb144a04045cc8839101a041e27f8126808b041436687eb0fe603f403f87e909461a640798677008a1fcc22c8b9901dd041622c856302c903f63f587f30d321f8403687d3020a03f425187e9055e002a07ec7e101fa1fca082c7eb0fe601b43e98699014603f654787de81ef1f4c47d80f585e61fc2077c7e309122c840d387de810b03cc3f987eb09121f8c51287df0f8202143f340b9819a02e2054c6ab015103861bf86af0496033c66d891b07c230d206ec17d0fca0e2c3f584811809036627f839c81ab026c07040d1897a309a01ac62f0ece1da447587d5132e00d421540c782e6002a05ec155001502e600685d90a6e14d419d833706a202c60e88284815f250429b82d50d3a054c0fc40ab8d561554054c5cf0245028e3f580a3182a1fca051c0a30fcd02963478c4d0d15028e00680fc8133092c48d82ad014a338a042c8e912650206161850d033a035406880dc80d3033c49a806880d71a340ac857a80d330cc345868f00cb14646b582d280c725044648c7d0051014e0028664809b080c6ef40178e8a1d0c0868105002e01ac051404592f61fc201fc4ff10a500f60cc8802806b0c4410840278ffa20cc05c8810803b204c40a87f500a6203a00dc629094a2454113843880331214209864d0b1e0d6c33287c111d21d044ca80f508cd004e346868b1aae286a008cb3b0fcd002606687f302ba156c0b980090026004404d8085006a009c2d385350a6e0c9419b812d0032013400d803d003a00fa01eccad111d006e03f8df11b7e019465e8479070e126a00cc0090022156c0668173002600d401385a70a6a006c00c85a50079009e04d8d25146603cc3f980270136349451980f30fe62b0c020c6770fa6312c09d8ad10fbe080c593403f807a16143f3808b0fd500f62ad8537025a004419b80130012026c06680351a4a0574042802501e615ec2be8377020e2c7c03f808102762b0c625826704de19a43e0874108ca1fa201ac0110012093c2ad85c716ba1adc3a981f706ba184a008c0090ab600442e386b70ea607dc13d869d07a2184a008c011019a36f2008c55b0012093c01a86b90c96112c00880cd002603cc0ae803f18d600f201fc13b0fe21fa424280ae807b00f40968a97007e176c01480e500d207c417b8ccf02d100fe29a8e5f0362223a01ac01302e603343f9855b1a4a00d42d38535007e127433a8ac31a52163c03f87e119de019c478816d068d00fe2ad80cd0fe605cc00980350b4e14d41928d2515ce28cc079803f00821d9c055817f151e1f8403f813b18962cec09c404191d6010403687e0808301fc01d403f80262b9c0668173146603cc3ea87d30ed205fc101806d0fc201fc09d8c4b164d00d66928a3301e600d4013c07f0fc2009c03687d2804f22440138676806b34940798ac30cee1f54016c75f0075004e2ad8023001205cc06687f302ba00440098343068a00a4016803500fe132c01f80450082169c29b812d1be211f423c8dbf070e02c2020c7f11a4a1f840798e2f04f2010436b8157101d011606680090ab6008c008802d00260d140ae80290fe605cc01a84cb007e349403f87e106861c246508479025a11fc02285a704f21b5c3ef4041902a18c414f858f06ad00fe072803e805b09ec0164035806a0394260803f88ae1ae466240359a4a312c01a803b98960d3403140138ab6008c06680f302e61fcc0ae88cb0ea614d42d385db00520bbc12d84571a4a004c625803b069a00fc137804100c70e8c3f540418ebe1f1c334403f94f236ac133403b8fc209e43f081330f8223a41ca403591d61de408a401391e6132c38488f11941002606687f302ba156c00487530a6a1fc42ed8029006a008c17784570076004c2658c410f7500d62ad800902e603343a980348013033407981730fe6156c2118009146600d40f08119007e01fc09d87df0fc6080c211869b04fe2fe439188fb0e2e1dc426e86c2806b28cc21180f30fe6344c3f880350b4e14dc08c803f00fe03dc3e387250fc62fe43ef403f94661f840368723181e1f7a01ac7f11a2628cc07980990fa623ec036803501ed00260ae855b06860d1401180290022002400984c108ae079465080c7025a331431e89da802705cc06687f11a26156c0118011084603cc3f9815d007601fc0098a1114f604b40878e2f00c607f40b8403b9a26312c05087cb0efa0452009cca1084603cc03f8df1142229ec6df8e2f0082004a004c15d005205cc066855b0b8e07840968ca103ca002403f84cb017a37c41678d0306be)) (q (ReplayFast.packedGroup 6 0x482030c063003e0004030804480c7000400f805f008209340164061800205bc020801f00be03ac00687e908261fac24482930586284c16487e10f6a1bc4503816b00d2019406d405f8572092c35780458d1e323c1b34041803e000435580410572092c03e806f071e1a3a020c00100361f84355800d0fd21944209816f0082157c325824d0fba04dc3f6404180021f841028a7b001a1fa432884130fd612241d1875b0ebe1bb43e384ff033619a201dc83d01e220e2016c001001a1fa43f5802d107a20e43fc810b01e100b60d68001001a1fa43f58489005a00c63e387f104fe06143ee402d8ca2289200fc001001a1fa432884130fd612240b7801f0c7611641b583a3140e00143ad86ed040a1f84070801b0251007e000800d0fd219443f58489003e00b43c48443064a15d4355888b00761d843af874b0f8e2894053402d8062000400f805f001a1fa42688a1b0882284c2868235025e074460d800f01da393434a863905ba051401687c68063000400f800d0fd219443f584890c7a190412583a704620dac347800509a2286c220850d028a008e094803a803f111426884d314260634665401d85f21f8a00dc6ab0102033a000c03100361fac3f9869901e6122400087e100fe1fa4251802300821f8c25184130d321224590827f0f8e1f0409a875f11d21d0433d81c702ee11942338b5305260f2403382a910fe0aac37d8751003e0074046842f00e60bf41cc820906f20e02020c7e100fe1fa4209822305b21adc04c826f05ba04d43e088e90e8219ec0e3846508ce02ec1e4890a8047370c3f9862f0fce00c42aa80010fc201fc3f4841300361fac3f9869901e61224031802300be0b041d182370ebe18f412587c7015e171c0294001806217cc00d87eb0fe61a64244806d01ae1f4c3e387c10ebe0114000862f1b8615541d180230fcd00063a0820501e61fcc00082a30dda05cc0638a070fd2159c251846508ce2f740e3830300e22ff4285403180361fac3f9869900621f8402080458c36104c00080c70fd1010601887eb003601043e3875f0fe61a64244804500c2014415783a280c31fcc68b8173038501163f5801b00621f843f98699000205cc08040318fd6006c02087c10e821fcc079803104461a64244825300fe1fa43f88413094611942338377008a018401a867b0cee071c05d85a70b6e223c48582d9055101863f5804100fe12243e3875f0fe618b431787e908261fb41d182af0fcd011607987f300fe1fa4251846700ce1a645a98ce30c5a1f8c03087ed02e61f72020c7f30fe2035c3f0807f05e61fa2018c69909121f4c47d80a10fe1009e2c78cf2803b00bc04880728037006c3f587f30d3203cc24480310fd2104c251801d0d9a009c407881700f2114c27f8bc70a861d6c3af848f064e165c2cc88e90e821b7433d81c708ce02ec43f40278fd6104c0798489004e1f543af8a19020e211a013c7eb0fe6128c209869901e6122433b85a7004e1d6c3af87410f8e1194601804500a5009e3f987eb0d32128c07986770b4e104c244802700821dcc3e38465180601161bb85850af501063f584890fe61a640798a710946071c2098a19108e13fc5fe86eb02be1d5a013ca19069500763f587f300621fa42518413004e006c34c80f30912147c02085f3008a1f1c3e0875f11d21d042328377003a001403c863114e22a3c041867b038e2f741e485690dd6024c37740799432203a00ec6b70aaa1fcc00485c70ea607842bd85850b362b74103813d119e1f8454780010c320072022c6b70aaa1a6460180530b0a00242e381e10c16072c212813d01f615fa020c51f0fe6128c209869901e612241238041006a159c02282f301fe206c3ad8a7117b9011624484130f8e1d7c1d140418faa1f4c3af88fb05e603fa01ac033137a014a018c00b0fd61fcc34c803100430024010403180fe1f8404387f2804f006c3f287eb09121fcc34c801b006a1fa401887cb0efa1f0439587c70ebe01fc12287e1004e03cc229899b062e2c540db82a3085210c43148417008209cc14140418fd61fcc34c801b006a1fa403f824501e6009c33d81b7091200c43e0872b0f8e1c643f0880d14f623b40a54035804e1fcc34c80f30912104c251804108a628643ad88eb0ebe1d043bc87c708ce13946018669006a02d40cf86cd012d010640786a1106100d628f87f30d3203cc24482f313f200d425184130c6229c43508bdd10621d6c50c40278fe61a6424487d311f600c401387e8806303cc334807f14f5009e24487d50ebe28643f2401b8036009c042401b8036002c01387eb008201442af87f30fd2128c366869901e6122435b800115a21f8401886770cf6169c14989b903ea07bc03c82dd04de011203cc4a3038e2b4420987c70f961df43f687df162a13fc53887570dd5011660185850c16100c1fe801f005201e413340318d3200c43e94035944a2032013c01b0fda11643f58041003601442f987f300161fa420986cd01e603bc16c8b5d047e1f7c27f86990912080c3b88c290b321f74085807a8037156401180270ab201043f587f30d3203cc24480a31466006c08781c300fe00d419d8337008a19dc1fa85a70a6e0d440c1813c808b1fac3f986990082006c0e1807f01ee1fa201ac2170a6a14e407d85a70bb6306c14a8186803728cc05185590082) (ReplayFast.packedGroup 6 0x1fcc3f88019095a1f9a00cc0190fb9008e0008015002e007c03f87e9090a1fcc4eb80230fe202843e088e9000200543f989d70fd21f8c3f38001002a03cc3f984ad126204040b987de8047000400b801f00fe1fa42428025035a008c41e4025800200543f989d700fe1fa4242841301e602843e088e90e820094256862f171a01dc01a846508ce0a4c2d3837700ce15ec1338039036500963fe83a51065008e00080150fe600c4590401f80fe116c20386b5003a007c27984fb01d2058406280ad01922d8a00fc45b0d6a157c325801f00fe005426c8a7901960aa4059811a803f101c01280e91506326c560401d8abe101c06a8ab903560f74210401780fe1fa4000845b002e101c35a855f01a2004c20a8ab9001e1304449801b812a00a41dc89428027000400a801b08b603cc3f987e3090a1a6c59088fb00261f7a00dc45b0abe1ad4325870d0496016200bc001002a0abc028401384060a6412088f48007092c1568099046e08d414480031c66053409f400d84960ab404c8237046a0a1c144800304da07444e54001802e000460f802a8003006c3f680170026007434a84ff0bd6000400687e90ca2104c3f58489114630a200ec013002e000400687e90fd60074015801f0ca2104c24484ff005a1f1c179881b1096080c011402d88261d7c377820300f1007e016802b003e004c00e8001001a1fa432884130fd6122422c841501d6222c24e8a1b09fe1ed43f0805d017e0b140ea805304da1f040338741032100b60158013003a005c000800d0fd2104c3f584890fe213fc32886a30b1e03c40268c288057006c3f6401d803605bc0004013803e006c00b8001001a1fa420987eb0912004c015816f003900ae0d48a1080271aac00687e90ca2281c17c89350b92127450d805d00261a340e98a7b0b0a160c33683770e010076000800d0fd2194420987eb09121bbc3e38a2503521f8413c866d003a0012011c4531809007e00b801b1a12000400687e90ca2104c3f584890fbe1fb4101801f01ba13fc2b186ef0f8e0bcc51287f10fc61aac0fb824f129602945078a650285007e3f3801b0fda005c3ef8ad11a12028c000800d0fd2194420987eb09121f740888203028e13fc5a8810b0ee21b9431586ed09660cb438387670f1a1b4438f875b063200ac0a7848b0205006e01680010036007c05487f0803f00b400b80010172001400f802315a2028c00687e90ca2104c3f584890d4626643e387cb0ebe1da43be84290fbe138c18683e515920c943f38637057d006e01680230146005c00d8000805b000400687e90ca21fac2aa85590fe21a8c2448112803f0004066802315a2005c00687e90ca2104c3f58489003e1f8c35380530f8e1d7c38c842b08521f7c6f18c0a803f00040668005005a156c0118017001a1fa432887eb02c61fc435187df0fde080c00f87e6805b00042ad80230146005c00dc00d0fd21fac054801b0fe1008e000800d0fd2194420987eb005a156c0668005055e008c09280ab005d008e0118001005a0abc0668005001a1fa432884130fd6173c469802f0d5e0af41a04023800200b415780cd000a00343f4865108261fac01185cf0bc61794014825b005e1abc1a0402f82be122409483a0804700b42ad87eb00020abc0668005001a1fa43288489024a02ac011402d800200b405582f9055e00143f58001001a1fa401987f112aa06243f2402d80020abc05580eb001a1fa432887eb09121f940ab87f0803f14040eb401b8d462b9c3288413001a122400d813918260c9410185350bb20014029833303ae1f1c1e3875f0661006e5738c13027218dc0694017802e000400d818b0002005c00d802d003e1a4a016c5e30bca00a45308b74803f284c1a281810891006e3f584890002005c00d801f005a003407a87e8805b00343f486510cca161402d401f80be25a200dc00100be1fac4b480170002006c05587f080371fac24487cb0efa2b4405187e709c60f94000800d0fd2104c3e3875f085619443e0874108ce0244232842905fa0e640178785002e0fc400d86190fca163c2ac808900961f740848516803700343f484130ebe10a4186876916761f94192855901122b2200bc223000200343f4865108261fac244801f0146005c225803b00361a54355802d0f8e1f243e087cb0ebe1da43a0877d0856119c27287e70fe2054401780b5160601543f6858f037100b600b801b0c92000434a801f00be00343f487eb0912003416e831d04de0b0c1538916803700fc1268001003e017c01d800d0fd2104c3f5802d00361f843f187ed0d4e13fc3da403f8002007c02f803b001a1fa432884130fd6122402082c30fc229ec10280450f8e19b401f809c808b257437740418002007c022403f8d5600343f486510cda161400289350b9201aa01dc01f1259005e0208001003e017c07580a3001a1fa432884130fd612240b787f100c6018401d82dd0f821cac3a0846506ee005c14982c30d0a1f843da8bc3186e281a00bc6510826122416e87c10e82119c23287c70f1e1e1411b8235009e04640328453089a00fc4298957123e34dc0788301002e04c201dc0eb0ca209fc41c803b0b1e13fc10a8c2880cb1944209848905ba26ec3e387c10f961e143af87690f1e1d043be8429123a122c5c5846508ce054414882fd007e214c4ab80b5021a))) (q (q (ReplayFast.packedGroup 5 0xc3ef40138026005c34a800f000200543f985c70aaa078429a864b064a037c22584570036231c58f807f0fd212143f3862f095a287c0a4401b806e06c2009c001002a1fcc00b86970fe2007c1258009002e1a5400780010b8e15540f081950a6a02c40098cad118d004e2e3855504960784058857d14ee039c2ce807f0e22004c321801a803f000400a87f3135e005a00dc4b50c1100260048001002a1fcc00b869b0036093c3f1401b800200543f980170d361a54007801b04f6158441888390c9619cc22b82288037000400a87f30e62005a00cc4bd037d005e00c801700361fa42428413001e000400a87f3143e10bc3af87c702ce32943f1858f003b09ec3f84019802e006c3f48413001e000400a80f30fe61f9418b8019194a1f1c00e80c30c6218b43ef81730fd9007628084ff0fde00243f64019801e1f9418b80470092005c00d87e9090a104c000801501e61fcc002858f0b32165c00487f10db61fb413d8b070c5a150c3f182190031005e0078001002a03cc3f9801f0fd2104c24280230ee61f1c5f081c1139a329402985850b1e165c3f886b5003a04446e587df04061f7436d810b0df200940238469160e0ddc5ca8016804b087c38a871d0dda1b4c287842e80471e143af80218fba042c3f28a1f0aa22bec21788db061e008200fc00f00fe1f841028279003e1f1c3c287190fca1f7450f855102162bec46d830f044200862cc85970a0a226a00fc07f0fc2002c00080150fe605d45fd87f10b0a001435a855502f202da00ec7e9090a000400a87f3139a2c8416e87e104de02643f140198f8e059a00bcdcb17c21f7c10186ef0dda1b9431587d50f021e4439480c10fba254c3f68af51355004e2e381e10ea6037c58f8c5d118d003e000845b002a1fcc00b87e100321ad42af864b001e01641268aa50026006c3f487e316d61f9a00dc0210015004e0008019001e02f400987e8801f157c203809b1572007400784bd0982006c5824019802e1f8400080150fe6006405e87e9003e026c157873104f20b7402187f10f8e00f43c2854f004d007e0008019017a1fa400a80170fc21fcc4eb8a7b05ba1f1c38c801f008618b41578aee803f005c0008019017a1fa400a8a7b0fe6275c16e87c111d203cc02880150fe6095c0b9849d155900660008015002e007c3f989d70fc200643f8806d0fa61cec00080150fe6275c07984db02021f9c3f181730c5e163c14b84230fbe0f146768905011e0b7a00fc001002a005c3f9809b0e6200660e187f2802f000400a87f300fe005c00f8023013600943988018804b026c35c845b02b600342ac80028033000400a8a330fd2) (ReplayFast.packedGroup 4 0x8c3e340078026000c0028001002a005c34a800f01e6001c3f4800b140e345c4a980250fda003418480d88017001c3f484850026000400a87f3001e005c34b87f100060014079855502b61f9c6e584ad00161dcc3e387d5032219b4033826f04f200443f0801984ce09ac15888d5016214da008c001002a03cc3f98535042e14e42d380fb0d020a4c076400b8276008a003c001002a1fcc00780170d2e1fc40098003000a1a54079800b00fe15543f0864b02b601b413c823f0ece004429a85d1042e001c002809f01ca12ec0ee84f708e20062008cdcb1b1e09e4192801b00321274008401988fa11d4033847f0cda1f1c3e087190e5628e44db40138006000400a87f3002e1a5c34a84570026002c25a80190fe2110c2aa834300ae192a009c7e9090a104c000800f08ae000c00280150fe6005c34b869501e6004c00f87f10aaa056c6e580270fbe080c37687810eb60082013c00304a9009620987df040601d41f687fa803f093c2ad864a8027007434a801501e61fcc4a987ed0c5a036410187df040a00343f04009827612b407c87670ed61e443f287ef0fda0ca42f482e70a96080c3fa4003800200543f9800f0012005c34b87f100261fb4316869b0d2a03cc3f284ff00161fa420983170fc61f74085848d0f021bb410282030fc2)) (q (ReplayFast.packedGroup 2 0x1f8403f87e9001212b40c8801100ce0062006c00100060014007801501e61fcc24287e900fe1f846b687e70c5e081412a86ed0f021f740858a1f0a35002e000801300060014007801501e6002c3f4807f0fc209e433687c71ada008a005c0010006001400b8695001e0054079845f082600343f082790cda) (q (ReplayFast.packedGroup 1 0x1f8c00080150fe6005c34b800f003a004c6b68001000e003c00a87f3002600340058dcb0c7e112c001800501e61f9c01187730f8e1f54336826f04f2) (ReplayFast.packedGroup 0 0x200543f980170d36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1650134 : (runProg 6 (evenMask 217) (s1650134,get4 s1650134 0) p1650134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h60 h76 h122 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have u124 := (R (R (R Z4029 u12 12) u60 60) u76 76)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u26 := (R (R (R Z4016 u12 12) u76 76) u90 90)
  have u42 := (R (R (R Z4021 u12 12) u76 76) u106 106)
  have u50 := (R (R (R Z4025 u12 12) u76 76) u114 114)
  have u62 := (R (R (R Z4030 u12 12) u76 76) u126 126)
  have good : Claims4 f s1650134 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4040,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1215 u72 72),Z2048,Z2885⟩,⟨Z618,(R u62 Z1496 62),(R u42 Z2330 42),Z3237⟩,⟨(R u26 Z847 26),(R u1 Z1653 1),(R u57 (R u50 Z2493 50) 57),Z3470⟩,⟨Z1043,(R Z1875 u5 5),(R (R Z2751 u113 113) u125 125),Z3775⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4078,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R u26 Z1294 26) u58 58),(R u42 Z2124 42),(R u57 Z2924 57)⟩,⟨(R u70 Z661 70),Z1549,Z2384,Z3274⟩,⟨Z911,(R (R (R Z1744 u66 66) u106 106) u114 114),Z2600,Z3572⟩,⟨(R u70 Z1086 70),(R u6 Z1921 6),(R (R Z2801 u114 114) u126 126),Z3824⟩⟩,⟨⟨⟨Z421,Z4103,Z421,Z421⟩,(R u26 Z1376 26),Z2214,(R u124 (R u122 Z3093 122) 124)⟩,⟨(R u7 Z704 7),Z1572,Z2415,Z3318⟩,⟨(R Z949 u67 67),Z1784,(R u50 Z2648 50),Z3620⟩,⟨(R u7 Z1126 7),(R u7 Z1962 7),Z2823,Z3873⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u76 76),Z4136,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,Z1462,Z2278,(R u62 Z3172 62)⟩,⟨(R (R Z760 u8 8) u12 12),Z1618,Z2444,Z3376⟩,⟨Z999,Z1833,(R u124 Z2691 124),Z3712⟩,⟨Z1176,(R u71 Z2004 71),Z2847,(R (R Z4018 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4047,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u57 (R u26 Z1226 26) 57),(R Z2059 u72 72),Z2899⟩,⟨(R Z627 u69 69),Z1510,(R u62 (R u42 Z2341 42) 62),Z3257⟩,⟨(R u50 Z858 50),(R u65 Z1679 65),(R u57 Z2502 57),Z3510⟩,⟨(R Z1053 u69 69),Z1889,(R u62 Z2755 62),Z3782⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4084,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1344,(R (R u42 Z2138 42) u58 58),(R u57 Z2928 57)⟩,⟨(R u70 Z670 70),Z1555,Z2390,Z3284⟩,⟨Z925,Z1754,Z2618,Z3579⟩,⟨(R u70 Z1095 70),(R u70 Z1935 70),Z2807,Z3829⟩⟩,⟨⟨⟨(R u42 (R u26 Z440 26) 42),Z4108,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,Z1406,(R (R Z2222 u105 105) u123 123),(R u124 Z3097 124)⟩,⟨(R u71 Z720 71),Z1578,Z2420,Z3327⟩,⟨Z969,(R Z1795 u67 67),Z2654,Z3654⟩,⟨(R u71 Z1139 71),(R u7 Z1974 7),Z2834,Z3877⟩⟩,⟨⟨⟨Z586,Z4143,Z586,Z586⟩,(R Z1478 u125 125),Z2301,(R u62 (R Z3181 u58 58) 62)⟩,⟨(R (R Z786 u72 72) u76 76),Z1627,Z2460,Z3384⟩,⟨Z1003,Z1842,Z2712,Z3719⟩,⟨Z1191,Z2019,Z2854,(R (R Z4023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z4067,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R u57 Z1234 57),(R u57 (R u42 Z2067 42) 57),Z2909⟩,⟨(R u6 Z638 6),(R (R Z1533 u90 90) u126 126),(R u62 (R u42 Z2346 42) 62),(R Z3262 u123 123)⟩,⟨(R (R Z892 u66 66) u90 90),(R u50 (R u42 Z1701 42) 50),(R u50 Z2548 50),Z3545⟩,⟨(R u6 Z1063 6),(R Z1901 u69 69),(R u50 Z2765 50),Z3789⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4090,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1354,(R (R u42 Z2143 42) u58 58),(R u57 Z3012 57)⟩,⟨(R u70 Z677 70),Z1563,Z2399,Z3299⟩,⟨Z931,(R Z1769 u3 3),Z2630,Z3596⟩,⟨(R u70 Z1102 70),(R u70 Z1944 70),Z2811,Z3837⟩⟩,⟨⟨⟨Z490,Z4124,Z490,Z490⟩,(R (R Z1422 u76 76) u90 90),Z2228,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u71 Z727 71),Z1583,Z2425,Z3335⟩,⟨Z979,Z1800,(R u50 Z2663 50),Z3663⟩,⟨(R u71 Z1148 71),(R u71 Z1991 71),Z2838,Z3881⟩⟩,⟨⟨⟨Z599,Z4157,Z599,Z599⟩,(R u26 Z1482 26),Z2311,Z3211⟩,⟨(R u1 Z806 1),Z1636,Z2479,Z3390⟩,⟨Z1022,Z1849,Z2725,Z3735⟩,⟨Z1200,Z2028,Z2858,(R (R Z4028 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4072,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u26 Z1277 26),(R u57 Z2076 57),(R u57 Z2920 57)⟩,⟨(R u6 Z648 6),Z1541,(R (R Z2380 u106 106) u126 126),(R u62 Z3267 62)⟩,⟨Z898,(R u50 (R u42 Z1710 42) 50),(R (R u50 Z2565 50) u58 58),Z3566⟩,⟨(R u6 Z1071 6),(R u6 Z1912 6),(R u62 (R u50 Z2771 50) 62),Z3803⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4096,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1372 u89 89) u123 123),Z2193,(R u124 (R u122 Z3089 122) 124)⟩,⟨(R u7 Z695 7),Z1567,Z2411,(R u124 Z3309 124)⟩,⟨Z939,Z1777,(R (R Z2644 u113 113) u123 123),Z3614⟩,⟨(R u7 Z1116 7),(R u70 Z1950 70),Z2815,Z3854⟩⟩,⟨⟨⟨Z512,Z4131,Z512,Z512⟩,Z1450,(R u124 Z2257 124),(R u57 Z3118 57)⟩,⟨Z735,Z1587,Z2434,Z3353⟩,⟨Z991,Z1828,(R u124 Z2681 124),Z3696⟩,⟨(R u71 Z1155 71),(R u71 Z1999 71),Z2843,Z3885⟩⟩,⟨⟨Z609,(R u62 (R u26 Z1488 26) 62),(R (R Z2325 u105 105) u125 125),Z3233⟩,⟨(R u65 Z824 65),Z1640,Z2485,Z3441⟩,⟨Z1035,Z1858,Z2742,Z3759⟩,⟨(R Z1210 u72 72),Z2040,Z2880,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u26 Z1220 26) 57),Z2049,Z2890⟩,⟨Z619,(R u62 (R u26 Z1499 26) 62),(R u62 Z2332 62),Z3245⟩,⟨(R u50 Z849 50),(R u1 Z1659 1),(R u57 (R u50 Z2496 50) 57),Z3472⟩,⟨Z1045,Z1880,(R (R Z2752 u113 113) u125 125),Z3776⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4080,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1322,(R u42 Z2126 42),(R u57 Z2925 57)⟩,⟨(R u70 Z664 70),Z1550,Z2385,(R u62 Z3278 62)⟩,⟨Z913,(R (R (R Z1745 u66 66) u106 106) u114 114),Z2607,Z3574⟩,⟨(R u70 Z1089 70),(R u6 Z1923 6),(R (R Z2804 u114 114) u126 126),Z3826⟩⟩,⟨⟨⟨(R u26 Z427 26),Z4104,(R u26 Z427 26),(R u26 Z427 26)⟩,(R u26 Z1377 26),(R (R Z2217 u105 105) u123 123),(R u124 (R u122 Z3094 122) 124)⟩,⟨(R u7 Z706 7),Z1573,Z2416,Z3319⟩,⟨(R Z950 u67 67),Z1786,(R u50 Z2650 50),Z3644⟩,⟨(R u7 Z1127 7),(R u7 Z1967 7),Z2824,Z3874⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u76 76),Z4139,(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,Z1468,Z2285,(R u62 Z3178 62)⟩,⟨(R (R Z761 u8 8) u12 12),Z1619,Z2456,Z3378⟩,⟨Z1000,Z1834,(R u124 Z2693 124),Z3713⟩,⟨Z1181,Z2005,Z2849,(R (R Z4019 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),Z4063,(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12)⟩,(R u57 Z1229 57),(R Z2060 u72 72),Z2906⟩,⟨(R Z628 u69 69),(R (R Z1529 u90 90) u126 126),(R u42 Z2342 42),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u50 (R u26 Z860 26) 50),(R (R Z1687 u105 105) u113 113),(R u57 Z2503 57),Z3519⟩,⟨(R Z1054 u69 69),Z1892,(R u62 (R u50 Z2758 50) 62),Z3784⟩⟩,⟨⟨⟨Z368,Z4085,Z368,Z368⟩,Z1345,(R (R u42 Z2140 42) u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨(R u70 Z673 70),Z1558,Z2392,(R u124 Z3295 124)⟩,⟨Z926,Z1760,Z2619,Z3589⟩,⟨(R u70 Z1097 70),(R u70 Z1938 70),Z2808,Z3830⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z4109,(R (R (R Z472 u66 66) u90 90) u106 106),(R (R (R Z472 u66 66) u90 90) u106 106)⟩,(R u124 Z1408 124),Z2223,(R u124 (R Z3103 u123 123) 124)⟩,⟨(R u71 Z721 71),Z1579,Z2421,Z3328⟩,⟨Z973,(R Z1797 u67 67),Z2657,Z3656⟩,⟨(R u71 Z1142 71),(R u7 Z1976 7),Z2835,Z3878⟩⟩,⟨⟨⟨Z587,Z4146,Z587,Z587⟩,(R (R Z1479 u89 89) u125 125),Z2302,(R u62 Z3182 62)⟩,⟨(R (R Z787 u72 72) u76 76),Z1630,Z2461,Z3385⟩,⟨Z1004,Z1846,Z2713,Z3721⟩,⟨Z1194,Z2022,Z2855,(R (R Z4024 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4068,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u26 Z1271 26),(R u57 (R u42 Z2070 42) 57),Z2910⟩,⟨(R u6 Z642 6),Z1534,(R u62 (R u42 Z2348 42) 62),(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R u42 Z1704 42),(R u50 Z2551 50),Z3546⟩,⟨(R u6 Z1065 6),(R Z1904 u69 69),(R u50 Z2766 50),Z3791⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4092,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1365,Z2170,(R u57 Z3013 57)⟩,⟨(R u70 Z679 70),Z1564,Z2404,Z3300⟩,⟨Z933,Z1773,Z2639,Z3606⟩,⟨(R u70 Z1103 70),(R u70 Z1946 70),Z2812,Z3839⟩⟩,⟨⟨⟨Z493,Z4126,Z493,Z493⟩,Z1428,(R u42 Z2234 42),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u71 Z729 71),Z1584,Z2427,Z3337⟩,⟨Z982,Z1805,Z2666,Z3670⟩,⟨(R u71 Z1150 71),(R u71 Z1993 71),Z2839,Z3882⟩⟩,⟨⟨⟨(R Z601 u5 5),Z4158,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u62 Z1485 62),Z2317,Z3219⟩,⟨(R u1 Z809 1),Z1637,Z2482,Z3410⟩,⟨(R Z1025 u5 5),Z1850,Z2729,Z3737⟩,⟨Z1202,(R Z2033 u8 8),Z2859,(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4073,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R u26 Z1291 26) u58 58),(R u57 Z2078 57),(R u57 Z2921 57)⟩,⟨(R u6 Z650 6),Z1543,(R (R Z2381 u106 106) u126 126),(R u62 Z3268 62)⟩,⟨Z902,Z1720,(R (R u50 Z2566 50) u58 58),Z3568⟩,⟨(R u6 Z1073 6),(R u6 Z1915 6),Z2782,Z3805⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4097,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1373 u123 123),Z2194,(R u124 (R u122 Z3090 122) 124)⟩,⟨(R u7 Z700 7),Z1569,Z2412,Z3310⟩,⟨Z942,Z1778,(R Z2645 u123 123),Z3615⟩,⟨(R u7 Z1118 7),(R u70 Z1951 70),Z2817,Z3861⟩⟩,⟨⟨⟨Z513,Z4132,Z513,Z513⟩,Z1451,(R u124 Z2266 124),(R u57 Z3122 57)⟩,⟨Z739,Z1595,Z2435,Z3372⟩,⟨Z992,Z1829,(R u124 Z2682 124),Z3707⟩,⟨(R u71 Z1156 71),(R u71 Z2000 71),Z2844,Z3886⟩⟩,⟨⟨Z610,(R u62 Z1490 62),(R (R Z2327 u105 105) u125 125),Z3234⟩,⟨(R u65 Z830 65),(R u1 Z1644 1),Z2486,Z3443⟩,⟨Z1037,Z1860,(R (R Z2747 u113 113) u125 125),Z3760⟩,⟨(R Z1212 u72 72),Z2042,Z2881,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 (R u26 Z1223 26) 57),Z2051,Z2891⟩,⟨Z622,(R u62 (R u26 Z1500 26) 62),(R u62 (R u42 Z2335 42) 62),Z3246⟩,⟨(R u50 (R u26 Z854 26) 50),(R u65 Z1670 65),(R u57 (R u50 Z2497 50) 57),Z3501⟩,⟨Z1048,Z1883,Z2753,Z3778⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4081,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1328,(R u42 Z2132 42),(R u57 Z2926 57)⟩,⟨(R u70 Z667 70),Z1552,Z2388,(R u62 Z3279 62)⟩,⟨Z916,Z1746,Z2615,Z3575⟩,⟨(R u70 Z1091 70),(R u6 Z1924 6),(R (R Z2805 u114 114) u126 126),Z3827⟩⟩,⟨⟨⟨(R u42 Z428 42),Z4105,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1380,(R (R Z2219 u105 105) u123 123),(R u124 Z3095 124)⟩,⟨(R u71 Z714 71),Z1575,Z2418,Z3320⟩,⟨Z951,Z1789,(R u50 Z2651 50),Z3651⟩,⟨(R u7 Z1129 7),(R u7 Z1968 7),Z2829,Z3875⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u76 76),Z4141,(R (R Z525 u67 67) u76 76),(R (R Z525 u67 67) u76 76)⟩,(R (R Z1476 u89 89) u125 125),Z2297,(R u62 (R Z3179 u58 58) 62)⟩,⟨Z775,Z1620,Z2458,Z3380⟩,⟨Z1001,Z1837,(R Z2696 u114 114),Z3716⟩,⟨(R Z1184 u8 8),Z2011,Z2850,(R (R Z4020 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),Z4064,(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,(R u57 Z1231 57),(R Z2061 u72 72),Z2907⟩,⟨Z633,(R (R Z1530 u90 90) u126 126),(R u62 Z2343 62),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u50 (R u26 Z863 26) 50),Z1693,(R u57 Z2505 57),Z3522⟩,⟨(R Z1056 u69 69),Z1895,(R u62 Z2761 62),Z3786⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4086,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1346,(R (R u42 Z2141 42) u58 58),(R u57 Z3010 57)⟩,⟨(R u70 Z674 70),Z1561,Z2394,(R u124 Z3296 124)⟩,⟨Z928,Z1763,Z2626,Z3591⟩,⟨(R u70 Z1099 70),(R u70 Z1940 70),Z2809,Z3833⟩⟩,⟨⟨⟨(R (R (R (R Z473 u66 66) u76 76) u90 90) u106 106),Z4112,(R (R (R (R Z473 u66 66) u76 76) u90 90) u106 106),(R (R (R (R Z473 u66 66) u76 76) u90 90) u106 106)⟩,(R u124 Z1410 124),(R u42 Z2224 42),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u71 Z723 71),Z1581,Z2422,Z3331⟩,⟨Z974,(R Z1798 u67 67),(R u50 Z2659 50),Z3658⟩,⟨(R u71 Z1144 71),(R u7 Z1978 7),Z2836,Z3879⟩⟩,⟨⟨⟨Z590,Z4153,Z590,Z590⟩,(R (R Z1480 u89 89) u125 125),Z2304,(R u62 (R Z3183 u58 58) 62)⟩,⟨(R u1 Z795 1),Z1634,Z2465,Z3386⟩,⟨Z1009,Z1847,Z2721,Z3722⟩,⟨Z1196,Z2023,Z2856,(R (R Z4026 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4069,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u26 Z1274 26),(R u57 (R u42 Z2072 42) 57),Z2911⟩,⟨(R u6 Z644 6),Z1535,Z2357,Z3264⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u50 Z1705 50),(R (R u50 Z2562 50) u58 58),Z3563⟩,⟨(R u6 Z1067 6),Z1905,(R u62 Z2768 62),Z3792⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4093,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1370 u89 89) u123 123),Z2191,(R u57 Z3014 57)⟩,⟨(R u7 Z688 7),Z1565,Z2409,(R u124 Z3307 124)⟩,⟨Z935,Z1774,(R (R Z2641 u113 113) u123 123),Z3610⟩,⟨Z1105,(R u70 Z1947 70),Z2813,Z3840⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u12 12),Z4127,(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,Z1430,Z2254,(R u57 Z3116 57)⟩,⟨(R u71 Z730 71),Z1585,Z2430,Z3339⟩,⟨Z983,Z1820,(R u124 Z2678 124),Z3689⟩,⟨(R u71 Z1152 71),(R u71 Z1994 71),Z2840,Z3883⟩⟩,⟨⟨⟨(R Z602 u5 5),Z4161,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1486 26),(R (R Z2323 u105 105) u125 125),Z3231⟩,⟨(R u1 Z811 1),Z1638,Z2483,Z3425⟩,⟨(R Z1027 u5 5),Z1851,Z2730,Z3756⟩,⟨Z1204,(R Z2034 u8 8),Z2862,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4076,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R u26 Z1292 26) u58 58),(R u42 Z2121 42),(R u57 Z2922 57)⟩,⟨(R u6 Z651 6),Z1544,Z2382,Z3272⟩,⟨Z905,(R (R Z1742 u66 66) u114 114),(R (R u50 Z2567 50) u58 58),Z3569⟩,⟨(R u6 Z1074 6),(R u6 Z1918 6),Z2783,Z3806⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4098,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1374 u89 89) u123 123),Z2201,(R u124 (R u122 Z3091 122) 124)⟩,⟨(R u7 Z701 7),Z1570,Z2413,(R Z3314 u126 126)⟩,⟨(R Z945 u67 67),Z1780,(R (R Z2646 u113 113) u123 123),Z3616⟩,⟨(R u7 Z1120 7),Z1952,Z2820,Z3866⟩⟩,⟨⟨⟨Z516,Z4134,Z516,Z516⟩,Z1453,(R (R Z2271 u76 76) u106 106),(R u57 Z3123 57)⟩,⟨Z749,Z1609,Z2437,Z3373⟩,⟨Z994,Z1830,Z2683,Z3708⟩,⟨Z1158,(R u71 Z2002 71),Z2845,(R (R Z4015 u12 12) u76 76)⟩⟩,⟨⟨Z613,(R u26 Z1492 26),(R (R Z2328 u105 105) u125 125),Z3235⟩,⟨(R (R Z840 u89 89) u113 113),(R u1 Z1647 1),Z2487,Z3446⟩,⟨Z1039,Z1869,(R (R Z2748 u113 113) u125 125),Z3762⟩,⟨(R Z1213 u72 72),Z2043,Z2883,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4044,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 (R u26 Z1225 26) 57),Z2054,Z2894⟩,⟨Z625,Z1509,(R u42 Z2340 42),Z3247⟩,⟨(R u26 Z856 26),(R u65 Z1673 65),(R u57 Z2499 57),Z3509⟩,⟨(R Z1051 u69 69),Z1886,(R u50 Z2754 50),Z3780⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4082,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1334,(R u42 Z2135 42),(R u57 Z2927 57)⟩,⟨(R u70 Z668 70),Z1553,Z2389,(R u62 Z3280 62)⟩,⟨(R Z924 u3 3),Z1752,Z2616,Z3577⟩,⟨(R u70 Z1093 70),(R u6 Z1925 6),Z2806,Z3828⟩⟩,⟨⟨⟨(R u42 (R u26 Z431 26) 42),Z4107,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u26 Z1386 26),(R (R Z2220 u105 105) u123 123),(R u124 Z3096 124)⟩,⟨(R u71 Z717 71),Z1576,Z2419,Z3321⟩,⟨Z952,(R Z1794 u67 67),Z2653,Z3653⟩,⟨(R u7 Z1130 7),(R u7 Z1971 7),Z2833,Z3876⟩⟩,⟨⟨⟨Z580,Z4142,Z580,Z580⟩,(R (R Z1477 u89 89) u125 125),Z2299,(R u62 (R Z3180 u58 58) 62)⟩,⟨Z781,Z1621,Z2459,Z3382⟩,⟨Z1002,Z1839,Z2700,Z3718⟩,⟨(R Z1187 u8 8),Z2016,Z2853,(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z4065,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R u57 Z1232 57),(R Z2062 u72 72),Z2908⟩,⟨(R u6 Z635 6),(R (R Z1532 u90 90) u126 126),(R u62 Z2345 62),(R (R Z3260 u123 123) u125 125)⟩,⟨Z872,(R u50 Z1696 50),(R u50 Z2547 50),Z3524⟩,⟨Z1057,(R Z1900 u69 69),(R u62 (R u50 Z2764 50) 62),Z3787⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4089,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1348,(R (R u42 Z2142 42) u58 58),(R u57 Z3011 57)⟩,⟨(R u70 Z676 70),Z1562,Z2398,(R u124 Z3297 124)⟩,⟨Z929,(R Z1768 u3 3),Z2627,Z3593⟩,⟨(R u70 Z1100 70),(R u70 Z1941 70),Z2810,Z3835⟩⟩,⟨⟨⟨Z474,Z4123,Z474,Z474⟩,(R u124 Z1419 124),(R u42 Z2225 42),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u71 Z726 71),Z1582,Z2424,Z3333⟩,⟨Z978,Z1799,(R u50 Z2660 50),Z3661⟩,⟨(R u71 Z1146 71),(R u71 Z1988 71),Z2837,Z3880⟩⟩,⟨⟨⟨Z592,Z4154,Z592,Z592⟩,Z1481,Z2306,(R u62 (R Z3184 u58 58) 62)⟩,⟨(R u1 Z798 1),Z1635,Z2470,Z3388⟩,⟨Z1013,Z1848,Z2722,Z3733⟩,⟨Z1198,Z2025,Z2857,(R (R Z4027 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4071,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u26 Z1275 26),(R u57 (R u42 Z2074 42) 57),(R u57 Z2919 57)⟩,⟨(R u6 Z647 6),Z1538,Z2359,(R u62 Z3266 62)⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u50 (R u42 Z1707 42) 50),(R (R u50 Z2563 50) u58 58),Z3564⟩,⟨(R u6 Z1069 6),(R u6 Z1909 6),(R u62 (R u50 Z2770 50) 62),Z3801⟩⟩,⟨⟨⟨Z391,Z4094,Z391,Z391⟩,(R (R Z1371 u89 89) u123 123),Z2192,(R u57 Z3015 57)⟩,⟨(R u7 Z694 7),Z1566,Z2410,(R u124 Z3308 124)⟩,⟨Z937,Z1775,(R (R Z2642 u113 113) u123 123),Z3613⟩,⟨Z1110,(R u70 Z1949 70),Z2814,Z3841⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u12 12),Z4128,(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,Z1440,(R u124 Z2255 124),(R u57 Z3117 57)⟩,⟨(R u71 Z732 71),Z1586,Z2433,Z3341⟩,⟨Z988,Z1825,Z2680,Z3690⟩,⟨(R u71 Z1153 71),(R u71 Z1997 71),Z2841,Z3884⟩⟩,⟨⟨⟨Z607,Z4164,Z607,Z607⟩,(R u26 Z1487 26),(R Z2324 u105 105),Z3232⟩,⟨(R u65 Z821 65),Z1639,Z2484,Z3427⟩,⟨Z1032,Z1852,Z2736,Z3757⟩,⟨Z1207,(R Z2035 u8 8),Z2865,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4077,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R u26 Z1293 26) u58 58),(R u42 Z2122 42),(R u57 Z2923 57)⟩,⟨(R u6 Z653 6),Z1547,Z2383,Z3273⟩,⟨Z907,(R (R (R Z1743 u66 66) u106 106) u114 114),Z2594,Z3570⟩,⟨(R u6 Z1077 6),(R u6 Z1920 6),(R (R Z2800 u114 114) u126 126),Z3823⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4101,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1375,Z2205,(R u124 (R u122 Z3092 122) 124)⟩,⟨(R u7 Z703 7),Z1571,Z2414,Z3317⟩,⟨(R Z947 u67 67),Z1783,Z2647,Z3619⟩,⟨(R u7 Z1124 7),Z1958,Z2821,Z3868⟩⟩,⟨⟨⟨Z519,Z4135,Z519,Z519⟩,Z1457,Z2276,(R u57 Z3124 57)⟩,⟨Z755,Z1610,Z2440,Z3375⟩,⟨Z998,Z1832,(R u124 Z2690 124),Z3710⟩,⟨Z1163,(R u71 Z2003 71),Z2846,(R (R Z4017 u12 12) u76 76)⟩⟩,⟨⟨Z616,(R u62 (R u26 Z1494 26) 62),Z2329,Z3236⟩,⟨Z845,(R u1 Z1650 1),(R u57 (R u50 Z2490 50) 57),Z3469⟩,⟨Z1041,(R Z1874 u5 5),(R Z2750 u125 125),Z3763⟩,⟨(R Z1214 u72 72),Z2045,Z2884,Z4039⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1650134 ok1650134)
