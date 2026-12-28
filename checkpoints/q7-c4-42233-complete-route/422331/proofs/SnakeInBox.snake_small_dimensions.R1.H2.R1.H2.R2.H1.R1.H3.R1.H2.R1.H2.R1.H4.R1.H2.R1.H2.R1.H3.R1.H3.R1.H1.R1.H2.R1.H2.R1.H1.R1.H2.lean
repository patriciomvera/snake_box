import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1873794 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 136354743648356) (lf 141841429446674) (lf 141841429446674)) (lf 68723570860061) (lf 141302345490653) (lf 141304358969585)) (node (lf 101715631349909) (lf 128107132035271) (lf 66528037642313) (lf 3375413)) (node (lf 6778298403) (lf 5839151171) (lf 69826438324327) (lf 3359083)) (node (lf 16040468655) (lf 12765570287955625000986) (lf 974935) (lf 131953475846196))) (node (node (node (lf 148439304618014) (lf 139654620758136) (lf 148439304618014) (lf 148439304618014)) (lf 1597507) (lf 6913024067) (lf 3350935)) (node (lf 2214830107) (lf 5436448837) (lf 1117024664621449416) (lf 3277117)) (node (lf 15436406946) (lf 52232641470487) (lf 140203773452495) (lf 3506547)) (node (lf 483379) (lf 14832853197) (lf 140754200232120) (lf 1638472))) (node (node (lf 29138736029715) (lf 13758931139) (lf 1892455) (lf 3260687)) (node (lf 2080595991) (lf 6375989319) (lf 68726792478821) (lf 3211601)) (node (lf 129204227498147) (lf 66526426882121) (lf 141303419314353) (lf 3473789)) (node (lf 11437512781245633052694) (lf 69825498701903) (lf 14020102025498824900700) (lf 128656283091016))) (node (node (lf 5838725143) (lf 118210990497987) (lf 1908841) (lf 3244321)) (node (lf 1318945) (lf 53331750412361) (lf 132507057823917) (lf 3440993)) (node (lf 11879686315) (lf 15101272265) (lf 13651122103079349665842) (lf 125354526933016)) (node (lf 16644513972) (lf 140202833862815) (lf 17249067231) (lf 126458467762266)))) (node (node (node (node (lf 13020446866) (lf 131956831289446) (lf 13020446866) (lf 13020446866)) (lf 1564735) (lf 141302345490593) (lf 141304224751841)) (node (lf 7969822190145161576584) (lf 8560262142083443769480) (lf 132506789404901) (lf 3522869)) (node (lf 6778429477) (lf 12470404365078690807826) (lf 69826438324271) (lf 3285391)) (node (lf 12819226791) (lf 14967070923) (lf 113643749955258445950943320) (lf 1523770))) (node (node (lf 13825851550) (lf 5033746499) (lf 1876069) (lf 3514795)) (node (lf 4093911069) (lf 7315628109) (lf 59930565173323) (lf 3227973)) (node (lf 3288637449) (lf 103367511432038939215151126) (lf 9372022478413690945710) (lf 3408249)) (node (lf 33538661834789) (lf 16980386013) (lf 2072811) (lf 1867876))) (node (node (lf 12147925139) (lf 15369609413) (lf 108203214782563847118798918) (lf 3195157)) (node (lf 6375596055) (lf 14027448523) (lf 68726792478765) (lf 3408215)) (node (lf 1053944579064430763) (lf 53332287234073) (lf 8892402629997261095088) (lf 3408255)) (node (lf 466997) (lf 69825364451407) (lf 14020088509751603462204) (lf 139651399532616))) (node (node (lf 118208171532435) (lf 963883583378350274) (lf 66528037642343) (lf 3457315)) (node (lf 1297089471455674396) (lf 62127843418185) (lf 139104127590573) (lf 3228003)) (node (lf 1433647) (lf 16711884953) (lf 8389566565) (lf 136349643374616)) (node (lf 34638710399003) (lf 140202699579551) (lf 2105473) (lf 138553095848026)))) (node (node (node (node (lf 630813) (lf 131957099724906) (lf 630813) (lf 630813)) (lf 69823216705583) (lf 8302034753247350751392) (lf 1157564759124345056)) (node (lf 50031738740763) (lf 50033081278531) (lf 132506789404873) (lf 3473719)) (node (lf 319523) (lf 14765719748) (lf 132507192090855) (lf 3441009)) (node (lf 1450033) (lf 68725987057755) (lf 113643749955258445145505848) (lf 123157785346106))) (node (node (lf 5570207763) (lf 13624713411) (lf 107598678058756990325784612) (lf 3195149)) (node (lf 10805813403) (lf 15906513101) (lf 13355938164705535475786) (lf 3375433)) (node (lf 10920940896786848186376) (lf 122060287959238) (lf 111225898279995991730552880) (lf 3506553)) (node (lf 93091568025196665124454420) (lf 9298167940976811278492) (lf 2089179) (lf 2031736))) (node (node (lf 810733705035423890) (lf 47834058006599) (lf 108203214782563297027211302) (lf 3277079)) (node (lf 10805829783) (lf 13893198023) (lf 68726792429645) (lf 3539287)) (node (lf 3288703019) (lf 14564384969) (lf 958563) (lf 3539327)) (node (lf 991289) (lf 123710025195735) (lf 2089087) (lf 126458199326806))) (node (node (lf 13745439023113) (lf 44535120453701) (lf 8121032807) (lf 3424553)) (node (lf 2617548835) (lf 12396716473473078771788) (lf 1957999) (lf 3457381)) (node (lf 3154468903) (lf 136903761928345) (lf 8121147495) (lf 1474612)) (node (lf 11584825526706189451290) (lf 1843297) (lf 70927023808625) (lf 128657893703776)))) (node (node (node (node (lf 1679533) (lf 136355548954736) (lf 1679533) (lf 1679533)) (lf 105015844126878) (lf 9445746396616225063072) (lf 3195139)) (node (lf 120407194837147) (lf 1053955576194228418) (lf 136904835899593) (lf 3391803)) (node (lf 6912532515) (lf 1761367) (lf 140203907735759) (lf 3359091)) (node (lf 11879694508) (lf 68725987057741) (lf 141303956054201) (lf 131953878499386))) (node (node (lf 10403094675) (lf 55530505183301) (lf 15839592677) (lf 3326221)) (node (lf 14832378013) (lf 1695823) (lf 62129722712165) (lf 3490121)) (node (lf 10994520702001000833058) (lf 1777753) (lf 141303419363537) (lf 3375485)) (node (lf 1482900) (lf 69825498701915) (lf 1794235) (lf 119860189937736))) (node (node (lf 2080579607) (lf 56630687948871) (lf 130857454854310) (lf 3277083)) (node (lf 14966579355) (lf 16040714439) (lf 130307900350669) (lf 3277149)) (node (lf 4094042157) (lf 136904298930391) (lf 974931) (lf 109961363914776)) (node (lf 66524279119897) (lf 123710025162959) (lf 14093889002893308969022) (lf 138552827412566))) (node (node (lf 88520954929301) (lf 99135754527527676485877768) (lf 7584161893) (lf 3309867)) (node (lf 11476983971) (lf 1008921229322191048) (lf 62129856929839) (lf 3424615)) (node (lf 7449600047) (lf 52233044189211) (lf 8523800663) (lf 123157382692916)) (node (lf 33539064504365) (lf 106390194929471084095471648) (lf 70926889590881) (lf 139653010145376))))) (node (node (node (node (node (lf 1335443) (lf 138553766936676) (lf 1335443) (lf 1335443)) (lf 68723570810925) (lf 123710025179345) (lf 141304358969569)) (node (lf 101715094446217) (lf 128107132035269) (lf 8121098345) (lf 3391797)) (node (lf 55528894275619) (lf 5839151123) (lf 61030076833871) (lf 3391851)) (node (lf 11745452199) (lf 12765561280206010400794) (lf 2039929) (lf 136351522422836))) (node (node (node (lf 1433759) (lf 139654889193596) (lf 1433759) (lf 1433759)) (lf 4765294659) (lf 7181459523) (lf 3416479)) (node (lf 1946378261) (lf 6241787981) (lf 1925227) (lf 3350935)) (node (lf 15436464295) (lf 47834326425623) (lf 140203773452463) (lf 3539315)) (node (lf 417827) (lf 16980353243) (lf 136904768684216) (lf 1753174))) (node (node (lf 29139004497941) (lf 15369543875) (lf 57731273482279) (lf 3293455)) (node (lf 4228112411) (lf 7449731143) (lf 59930565189709) (lf 3342673)) (node (lf 102816082649251) (lf 48934106505241) (lf 132506789224625) (lf 3506557)) (node (lf 11437512784544570589206) (lf 69825498701855) (lf 14020102025498824900668) (lf 131954818023496))) (node (node (lf 10256777031044749778962) (lf 127008023060679) (lf 62129454243941) (lf 3277089)) (node (lf 53328528793625) (lf 62127843434569) (lf 139104396091597) (lf 3473761)) (node (lf 15906218155) (lf 16711950553) (lf 8389599349) (lf 126454038577176)) (node (lf 16644513944) (lf 122610245099727) (lf 141304358887647) (lf 128657491050586)))) (node (node (node (node (lf 4899151881) (lf 136354877866086) (lf 4899151881) (lf 4899151881)) (lf 4228341807) (lf 141302345474257) (lf 141303956250849)) (node (lf 7969822190145161560200) (lf 8560262142083443753096) (lf 136904835916005) (lf 3359031)) (node (lf 55528894341157) (lf 14832836805) (lf 69826438291535) (lf 3309935)) (node (lf 16040452263) (lf 999920078253801626) (lf 113643749955258445950943288) (lf 109963645616186))) (node (node (lf 1204243) (lf 6644359235) (lf 107598678076773038304280644) (lf 3547567)) (node (lf 6241394717) (lf 13758980293) (lf 59930564976683) (lf 3342661)) (node (lf 10920940896786848202788) (lf 103367511405016791359471638) (lf 1974385) (lf 3424633)) (node (lf 93091568025198314593337380) (lf 15101304989) (lf 2072795) (lf 1884262))) (node (node (lf 10537345173) (lf 1026932878649893058) (lf 108203214782563847118798886) (lf 3227925)) (node (lf 6375858207) (lf 14027448519) (lf 68727060930661) (lf 3424599)) (node (lf 1053944578930204834) (lf 66526963769369) (lf 9445818464107209818288) (lf 3441023)) (node (lf 3825639449) (lf 69825364451359) (lf 17249050861) (lf 119861129461846))) (node (node (lf 86871620378770) (lf 1035941177416278210) (lf 62129454243913) (lf 3178789)) (node (lf 123705863954585) (lf 62128917192781) (lf 9298240007368016167116) (lf 3375461)) (node (lf 3288719403) (lf 136904298930377) (lf 8389566517) (lf 138548666662936)) (node (lf 33539064422427) (lf 9371954918371161129118) (lf 70927023841401) (lf 139652607492186)))) (node (node (node (node (lf 147339658756124) (lf 136355146301546) (lf 147339658756124) (lf 147339658756124)) (lf 69823216705567) (lf 9445746397716005191840) (lf 1157563659344281824)) (node (lf 50031738707987) (lf 58829979639883) (lf 136904835915977) (lf 3506487)) (node (lf 385063) (lf 14765719700) (lf 140203907735783) (lf 3457393)) (node (lf 7583703087) (lf 53332555816989) (lf 113643749955257345633878072) (lf 125356808634426))) (node (node (lf 1812127763) (lf 13624729795) (lf 107598678076773038304034852) (lf 3244301)) (node (lf 10537361557) (lf 14832738501) (lf 13355938164705535475754) (lf 3408201)) (node (lf 1400875) (lf 122060287959190) (lf 111225898279994892218925104) (lf 3539321)) (node (lf 1507509) (lf 1826911) (lf 2089147) (lf 2064508))) (node (node (lf 1237015) (lf 56630151028807) (lf 131407277777063) (lf 3490073)) (node (lf 12819112095) (lf 14966972619) (lf 68726792429613) (lf 3359067)) (node (lf 3020251173) (lf 16711885015) (lf 958547) (lf 98966247473176)) (node (lf 8120639513) (lf 123710025195727) (lf 70927023726655) (lf 128657222615126))) (node (node (lf 84628054252196339615170568) (lf 40136939708425) (lf 7047274569) (lf 3457321)) (node (lf 2885984291) (lf 132505178595529) (lf 62129856929895) (lf 3539301)) (node (lf 7449468971) (lf 1794139) (lf 8121147479) (lf 109963242962996)) (node (lf 11584834533905444192282) (lf 53332690051153) (lf 70927023808609) (lf 131956428636256)))) (node (node (node (node (lf 13691617436) (lf 138554572243056) (lf 13691617436) (lf 13691617436)) (lf 139650796044462) (lf 6913040483) (lf 3219847)) (node (lf 837756402579759250) (lf 1053962173263995074) (lf 136905372803273) (lf 3440955)) (node (lf 6912598055) (lf 52232775721043) (lf 140203907735727) (lf 3391859)) (node (lf 16107577516) (lf 68725987057693) (lf 136904835801273) (lf 136351925076026))) (node (node (lf 10403111059) (lf 1459208065542299714) (lf 129757943210180) (lf 3162383)) (node (lf 14832345237) (lf 6376005711) (lf 68727060930667) (lf 3162443)) (node (lf 10994736874783114616866) (lf 53332287348809) (lf 141303419347177) (lf 3391869)) (node (lf 4228276263) (lf 53332690034719) (lf 1144052859522465978) (lf 123158724870216))) (node (node (lf 47830836387863) (lf 12027664488512367419458) (lf 1071984270166769830) (lf 3440927)) (node (lf 12819095703) (lf 16040845519) (lf 130307900350637) (lf 3318163)) (node (lf 4094009381) (lf 123709622509721) (lf 811091) (lf 117657945423896)) (node (lf 8120639513) (lf 140202833862871) (lf 14093889002893308837950) (lf 139652339056726))) (node (node (lf 84122774184073) (lf 99135754527527676485861384) (lf 66527500738633) (lf 3178801)) (node (lf 11409866915) (lf 1080978823360118984) (lf 69826572574823) (lf 3457383)) (node (lf 11879702699) (lf 51133398278219) (lf 1040503) (lf 125356405981236)) (node (lf 33539064504349) (lf 106390194929471083827036192) (lf 70926889525345) (lf 126459138850916))))) (node (node (node (node (node (lf 1597587) (lf 139653278580836) (lf 1597587) (lf 1597587)) (lf 68723570810909) (lf 141302345490649) (lf 141304358904033)) (node (lf 7969714099905612644488) (lf 128107668906181) (lf 7584161865) (lf 3424565)) (node (lf 3557138469) (lf 6107586627) (lf 61030076833839) (lf 3441003)) (node (lf 12819226795) (lf 12765570287405265141786) (lf 66528306077785) (lf 138550545711156))) (node (node (lf 1695903) (lf 5033730115) (lf 7181459491) (lf 3449251)) (node (lf 4093878299) (lf 6241755205) (lf 61030211084363) (lf 3547567)) (node (lf 3288653861) (lf 52232641372183) (lf 8855513644349823500462) (lf 3252619)) (node (lf 417811) (lf 14832853149) (lf 1153058409375531192) (lf 1785946))) (node (node (lf 1243008891927830546) (lf 13758963909) (lf 61029808365639) (lf 3326223)) (node (lf 6375596059) (lf 7449862223) (lf 59930565189677) (lf 3162451)) (node (lf 129204361715875) (lf 66526426882073) (lf 9445818464107210014928) (lf 3359103)) (node (lf 11437512784544167936022) (lf 52232909938767) (lf 14020102025498824769596) (lf 136352864600136))) (node (node (lf 118207768879251) (lf 127008023044291) (lf 66527500755045) (lf 3359011)) (node (lf 53328528777241) (lf 62128917192783) (lf 139104396091565) (lf 3490145)) (node (lf 15906250925) (lf 15101272217) (lf 8121131109) (lf 128653061865496)) (node (lf 1531963) (lf 122610245099679) (lf 17114718431) (lf 131956025983066)))) (node (node (node (node (lf 1245321) (lf 138553901154406) (lf 1245321) (lf 1245321)) (lf 4228341791) (lf 141302345474209) (lf 1157564759124410608)) (node (lf 1269787) (lf 1663051) (lf 128108608659657) (lf 3408183)) (node (lf 10773348927599370608674) (lf 14564237461) (lf 69826438291503) (lf 3375473)) (node (lf 16040583343) (lf 1810525) (lf 113643749955258445950812216) (lf 117660227125306))) (node (node (lf 1543675923) (lf 6644392003) (lf 107598678076773038304280612) (lf 3383707)) (node (lf 6241361941) (lf 14027432133) (lf 61030076801099) (lf 3227975)) (node (lf 10920940896786177097736) (lf 103367511432038939215052822) (lf 111225898279995991999184976) (lf 3449251)) (node (lf 93091568025198314593337364) (lf 16980353229) (lf 2072763) (lf 1917034))) (node (node (lf 12147957909) (lf 1630279) (lf 108203214755541699262988326) (lf 3277077)) (node (lf 86441664369572614550798358) (lf 14966989007) (lf 68727060930637) (lf 3473751)) (node (lf 1053944579064422562) (lf 66526426767385) (lf 9445818464106941382832) (lf 3473791)) (node (lf 8120639541) (lf 69825364418639) (lf 17249050845) (lf 123159664394326))) (node (node (lf 117658348609682) (lf 1035945575865442498) (lf 7584161895) (lf 3375401)) (node (lf 88521290514584) (lf 62128917192777) (lf 9298240007368016167084) (lf 3391845)) (node (lf 3288719399) (lf 123709622395033) (lf 7852564533) (lf 139648178307096)) (node (lf 11584834534455804051498) (lf 9371954918370892693662) (lf 70927023841393) (lf 125359358771296)))) (node (node (node (node (lf 1417373) (lf 138554169589866) (lf 1417373) (lf 1417373)) (lf 8523341871) (lf 9445746397716005126304) (lf 3162371)) (node (lf 10404224882845128286226) (lf 58829979607107) (lf 136905372803301) (lf 3522871)) (node (lf 6912598055) (lf 14497120404) (lf 132507192058063) (lf 3482023)) (node (lf 7583703085) (lf 68725718605901) (lf 141303956185305) (lf 126456320278586))) (node (node (lf 5570224147) (lf 111063963566275) (lf 130307766132933) (lf 3260685)) (node (lf 14832345243) (lf 15906480325) (lf 13355929156955920744490) (lf 3424585)) (node (lf 58827831877675) (lf 118761685827734) (lf 141303419363565) (lf 3187075)) (node (lf 12349513876) (lf 53332690034775) (lf 1925339) (lf 2080894))) (node (node (lf 17044108140563) (lf 56630687899719) (lf 128108608413863) (lf 3195163)) (node (lf 14966595743) (lf 16040714443) (lf 110016382146554406048989228) (lf 3391835)) (node (lf 7315234859) (lf 14564384921) (lf 958515) (lf 102264782405656)) (node (lf 3825639449) (lf 140202833862875) (lf 69826438225983) (lf 131955757547606))) (node (node (lf 84628054252200188107210760) (lf 99135754527527676485877828) (lf 66528037642341) (lf 3522857)) (node (lf 3422871587) (lf 132506252353743) (lf 69826572574827) (lf 3359079)) (node (lf 4228243495) (lf 52233044189267) (lf 991351) (lf 117659824472116)) (node (lf 12819325099) (lf 106390194929471084095537232) (lf 70927023743073) (lf 136354475212896)))) (node (node (node (node (lf 385055) (lf 139654083887216) (lf 385055) (lf 385055)) (lf 139650796044446) (lf 7181475939) (lf 3227907)) (node (lf 981871590655615122) (lf 1679437) (lf 1117024664621465828) (lf 3522875)) (node (lf 127005338427555) (lf 48934106587159) (lf 140203773485287) (lf 3424627)) (node (lf 434227) (lf 12839366271999406604316) (lf 140754200363224) (lf 138550948364346))) (node (node (lf 84672462880915) (lf 1459221259950268482) (lf 15571132612) (lf 3211535)) (node (lf 2214846487) (lf 7449747535) (lf 62129722712141) (lf 3457359)) (node (lf 102816082665643) (lf 66526963769431) (lf 132507057856721) (lf 3416479)) (node (lf 11437512784544570687526) (lf 69825498701911) (lf 2072701) (lf 125357748158536))) (node (node (lf 5838675991) (lf 12027736546106405347394) (lf 127558852591782) (lf 3522847)) (node (lf 14966579351) (lf 8781650092566125297862) (lf 139104396091621) (lf 3375457)) (node (lf 7315234853) (lf 136903762043081) (lf 811059) (lf 119856968712216)) (node (lf 136901614280857) (lf 123710025162911) (lf 14093884494345342271550) (lf 123159932829786))) (node (node (lf 101715094462613) (lf 128106595147973) (lf 8121032805) (lf 3211569)) (node (lf 3020202019) (lf 1080987069898670284) (lf 69826572574799) (lf 3506535)) (node (lf 11879702695) (lf 50033349713947) (lf 7986798679) (lf 126455917625396)) (node (lf 68723570860085) (lf 106390194929469984315408416) (lf 70926621089889) (lf 128658162139236))))) (node (node (node (node (node (lf 1597603) (lf 128658296356966) (lf 1597603) (lf 1597603)) (lf 11658617006051033448476) (lf 141302345490641) (lf 141304224751857)) (node (lf 7969822186296669536392) (lf 8560262138234951729288) (lf 8121032777) (lf 3473717)) (node (lf 6778363941) (lf 6107586579) (lf 69826438324303) (lf 3309933)) (node (lf 16040452267) (lf 14967087323) (lf 70926621024345) (lf 139650057355316))) (node (node (lf 1695919) (lf 5570601027) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 6241361947) (lf 7315497029) (lf 61030211084331) (lf 3178821)) (node (lf 2617548809) (lf 103367511432038939215151174) (lf 9372026984762365821102) (lf 3375481)) (node (lf 1482805) (lf 15101305037) (lf 2089213) (lf 1835104))) (node (node (lf 10268876947) (lf 15369576645) (lf 61029808365607) (lf 3178773)) (node (lf 4228112407) (lf 100949364644900102929465414) (lf 68726792478797) (lf 3359063)) (node (lf 1053937981860438178) (lf 66526963769417) (lf 9445818464107210014896) (lf 3383707)) (node (lf 1515577) (lf 69825364451415) (lf 14020102025498287898684) (lf 138551887888456))) (node (node (lf 118208171548823) (lf 127008023109831) (lf 7047274597) (lf 3391779)) (node (lf 1297054836638056472) (lf 53331750395977) (lf 139104127590605) (lf 3514795)) (node (lf 129754184655018) (lf 16711885001) (lf 8121131061) (lf 131951596797976)) (node (lf 34638710399019) (lf 140202699579599) (lf 1153061708313116862) (lf 136354072559706)))) (node (node (node (node (lf 1638537) (lf 139653412798566) (lf 1638537) (lf 1638537)) (lf 8523341883) (lf 9445746397716005191888) (lf 1157564759124410592)) (node (lf 50031738724379) (lf 58829979623499) (lf 136905372803303) (lf 3424567)) (node (lf 1368103) (lf 14832672917) (lf 110620845065368920025317422) (lf 3408241)) (node (lf 8781505959783715651750) (lf 53332555817037) (lf 113643491687329514818043960) (lf 119859250413626))) (node (node (lf 1812111379) (lf 13356277955) (lf 107598382910851810972958756) (lf 3178765)) (node (lf 6241624093) (lf 14832771277) (lf 61030076604459) (lf 3342663)) (node (lf 10920940896786848202760) (lf 122609976533143) (lf 111225898279995991999184944) (lf 3473785)) (node (lf 93091568007182266614972436) (lf 16980353181) (lf 2089195) (lf 1966192))) (node (node (lf 12147990677) (lf 56629748359235) (lf 108203214782563847118569510) (lf 3227927)) (node (lf 10805829787) (lf 16040730831) (lf 68727060930605) (lf 3490135)) (node (lf 1417261) (lf 15101272279) (lf 974965) (lf 3506559)) (node (lf 466969) (lf 69825364418591) (lf 140754468831452) (lf 125358687682646))) (node (node (lf 1253401) (lf 1646665) (lf 66527500755017) (lf 3408169)) (node (lf 1335331) (lf 12396644407632502292552) (lf 9298240007368015970476) (lf 3424613)) (node (lf 4228259887) (lf 136904298930329) (lf 8523817079) (lf 102266661453876)) (node (lf 11584834534455804051482) (lf 9371950412022486253726) (lf 70927023841377) (lf 126458870415456)))) (node (node (node (node (lf 1679517) (lf 139653681234026) (lf 1679517) (lf 1679517)) (lf 8523341855) (lf 9445746397715736690848) (lf 3187075)) (node (lf 10404368998033204142098) (lf 12175256455500821782594) (lf 132506789388489) (lf 3359035)) (node (lf 843815) (lf 14765555860) (lf 132507192058031) (lf 3506545)) (node (lf 1369155862660497452) (lf 68725718605853) (lf 141303956185273) (lf 128655343566906))) (node (node (lf 10134659219) (lf 1613893) (lf 129757943210180) (lf 3293453)) (node (lf 10805813397) (lf 15906611405) (lf 1941613) (lf 3457353)) (node (lf 58827831861283) (lf 122060220711062) (lf 132507192074449) (lf 3219847)) (node (lf 12349513876) (lf 53332690034767) (lf 1925307) (lf 117661166649416))) (node (node (lf 1677910035) (lf 56630687883331) (lf 130857454854342) (lf 3244315)) (node (lf 10671579287) (lf 14966972615) (lf 139104127639781) (lf 3440987)) (node (lf 3288703013) (lf 123709622509769) (lf 974947) (lf 1245208)) (node (lf 8120639541) (lf 123710025195679) (lf 14093889002893308969054) (lf 136353804124246))) (node (node (lf 84628054252200188107194376) (lf 99135754527523827993837576) (lf 62129454227529) (lf 3195179)) (node (lf 87650737709102135901454371) (lf 132506252353737) (lf 62129856929871) (lf 3408231)) (node (lf 7449468967) (lf 52233044189259) (lf 8523800679) (lf 119858847760436)) (node (lf 104466155389082) (lf 106390194929471084095537184) (lf 70926889590897) (lf 138553498501216)))) (node (node (node (node (lf 647215) (lf 138555109113976) (lf 647215) (lf 647215)) (lf 139650795946142) (lf 7181492323) (lf 3326211)) (node (lf 1286173) (lf 7315497035) (lf 1080992019110461640) (lf 3178813)) (node (lf 11678310562) (lf 48934106488855) (lf 131407411994799) (lf 3473779)) (node (lf 3959857203) (lf 15101305051) (lf 140754200363192) (lf 139650460008506))) (node (node (lf 1220629) (lf 13490495683) (lf 15839568068) (lf 3244303)) (node (lf 6375612447) (lf 5302214727) (lf 62129722712109) (lf 3178833)) (node (lf 102815948431523) (lf 53332287348761) (lf 141303419314385) (lf 3441021)) (node (lf 11437512784544570687510) (lf 53332690001951) (lf 70926889492541) (lf 126457259802696))) (node (node (lf 5838659603) (lf 12027736550504854511682) (lf 130857387475110) (lf 3178785)) (node (lf 14966841503) (lf 1712209) (lf 132507057823949) (lf 3408225)) (node (lf 7315365933) (lf 136903762043033) (lf 679987) (lf 123155503644696)) (node (lf 12416614552) (lf 140202833862863) (lf 17249067247) (lf 125358956118106))) (node (node (lf 101715631349911) (lf 119311039013063) (lf 7047258185) (lf 3309873)) (node (lf 3557072931) (lf 6107619411) (lf 69826572574767) (lf 3539303)) (node (lf 12819243183) (lf 12765570287955625001034) (lf 974951) (lf 128654940913716)) (node (lf 68723570860077) (lf 123710025212121) (lf 141304359002361) (lf 131956697071716))))))
set_option maxRecDepth 524288 in
private def p1873794 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x170a497c5ed05da24bc48247138e261c54371499f833a160402e81cb0382244c196499d9216234c49c46198c320002354c7250d5105b60b7816d0379266e01f81ac93330b7c1268288932f1d142974995872217024c9c5010bad25561dc8954925b14b437ac92d0de913b639d870e89d713ac00c84ec9323106c2bb84fb0895263e0d0820f03dd26362bd85810fb5262e40785790fa1087606d80df10bd086e10e80230435262639f86e10736171405483f6930f085c1e785da930b24bc41a49838be2162a4c0c05d06860caa4bfc6010b3925f617684f308d612ec296497b8b6216e43cf478f8fd616cc3c7497985620be238dc71b0ac125de2bf811712d61122454c35d115125d61a9831292e704244b988d091f3106c20e88068e57160447c872b121d18ee39a863a92e722140d5497184620a62466c449119a10aa4b7c5610e560c9a4b6c19f035525662be895892d7213c0de4969833a21224b3c4c10b810c96192827892cb15a42fd84770b82164c21646ef8e5a1bba4aec95d0e99258e0ef85a28867132c21989310b811ad639686b492c30d444194937841224da4afc04903691a56352869492bb1bec224495b821206ba4aac5f312a92566193844912af1bec36649558b12254e44185d692a324dc199491b8676246a4a7c9150bad2536245845892970d342c84949849a0c9a4a3c7150e2525162458438928712e44a0487789f6095443b85d6928310742164851837e21440de463f8c7e008249fc255065524f624484369277121c2c846e58dce1b9249cc4bb0b8124de02981be926b1b741fb493383fa171236ec6c70db920fe000883f0cbd24c64338738925f14b43a2c745125b1d1c386492b91a6175a312c5fd068e120449586250b1124ae2fe82ed068e0fd2486c24d1219249e01f89269253078c0db41e183c201340f14927846e0c52468c56d02122192345c8d10d152496084843092470d7c46b4921824a14ba356c6ad0041247e131849306ba0a2248ec1170895246e17683f48c47045c2b0844b0c461c6a48cc1bd122f1d2c347c72d0d1d24563a586f98e5a1be2489c6cf0dce1a4a395c6c90e7a1c6a312c6250e55243e2c0890e92231b1c393490f80ba0ca2486c4f10891242e27a85d6918f107425c84f50bea231c21648e191c210b2484c8530859241e2808448920b0ef42eb45938b261bba481c2ed0a592406280844a91ff08e421548fd89821722422c38d108923ee26085c291f306842b044758aca107425c84750855186639b86188c6318c401048f7833a06fa47ac043035918be2b8858e8c2f18bc00946158c2e1852385c255064d143e010850f0c861b6c38546bb8e6a1aea479c2b1055a10da478c517023a116246fc26711bd23be003826511db115c22e8517023d23a6474848508f21ef2475c5170a9923a647487fe80ef0754005807691d311fc3e148e788ce11fc3df436d86da105a472c51308ad238e123843c91c3214c2c446b78e2a1ada46fc51508ad1026087845e8113102404448dd841e22e246dc10f08b123661b485a091af07742d048d5838e1682469c8810e7123463a386ea90ef21dc19346cb8e5a1b2a363c7470d8d233e1b485a2919b219c37548cb84aa112215ec2bb0579191613182888c4300843108644919307f40f748c7917e175a462c8af04f5230e117826a918315dc28585d68ceb1ccc096862b8c5619d2338c72d0ce122fe44086ea917b1374272c247086d138e27184e49177164c342443389f6106c224442f885e154421948b9877a15e42ed48b784c6115a45ac1890051189631286e09167123c2ce42bd857a175a341c73d0d0522c61e88332915f1acc376c73d0dd91396272801a915b20e433648ab8e62194e37386529153126c2ce48a78c4a1caa452c0df043d0b162ed82c50bb1228e2b1858c8c7b008404b863d0cab1cdc32a48a18ae6163244fc6fb089919ce39786fb0895189e3138672913b13a400d489b8b8a2266394873b8e7a1cea44bc3530b4522561a985a08c47188c37b48938be60ee42ed489187660cca447c3db066522361f28336911713c422c488987b60d3c1994887835e1a263158688910b1bc434348838e4e22063a3874490ff219c393487d8722171234bc1ed0c5b18b434b487b8916167235cc72f0b1d18a639882770c521ae243cc3670b3921de365872d0e951ab631f87250d5921d62be82ff078a0964193487384c60d4419a48718c161672437c5670b1d21b6281844890d7067c0fe81aa90d317ac2c548678e8e1bd2432c41b0859218e02681dd03692186301836f0b41217e1a98332827305ac09c485d887a10e415a84e10035063616c818c90b7107425c84b290b317ac42bc56f0bb1215620e84c109611c063a38700831b063401448538dda1cf4394485180c2017c426484f8d221bee38a86fa909b046408d882f905e0002425c72f08561bc631386f0909301740df4847822e06f2422c237062d18c631e861b8026186c318484389e6112a30ac6150001210600080130c2a1cd4317483f8e6a185241ec1bd10771c9c41cc7470d1520de2b381aa906b15ec10785d89067098c19848318afa1122417c0210c321cdc31e482d8c7a00822c9c6250e7d16462c9854f0b2111a623485710b1520ae2b284750b1520a641387cd068e1eda413c33d06821eea412c1cd0ee1) (ReplayFast.packedGroup 6 0x1d2c45389ee93e7258443988b705b627c606e83ea93df27543d849ed83ae16324f3c9e70f5612344f5c7a1068e1ec24f4c1d70b15279e23087350e96229c4f2c5890f61278e0fc8105106d27861fa838f134d276e00083530b3a122c4ed87e90fee1e14411880d077222824edc3530b3a122c24a846113b60ecc198824d0f6a278c1dc87f30fde16a427d89e10fe1278e3f287e109f616a43f189e1883e11244efc6fb0e9a20d24edc9db0ee1277608b890093b71ed41a989d98b3a22844ebc48b0f55271640882ed0f811aee35d861692b30b0c2eb40338dba246a000c9c50f9600cc00087e90fee1e143ec882305fe256419c833b0f8e19544e8c8a1101925664ac87350e961b2c487859d06d21daa450c735041e072408b88a092b3125424584991036203443b87c6800300043da44d789ae10e2000c0010ee1228648b89b8904f09544ac40018f4e1f2c00087a306720cec0cf87350e961a3c3d0820f0caa07240de8719822e1eaa000c7cb0f4600043d24647812e01143258656888b083c0df4427883e140436282518e92175a000c42704a2107c2118425088a06c400042b985b209a2000c4a305fe000419386690e9e1cd2000c48b05fe093411a845d09e2062c2eb85270e961d3c15c86850d961b94194805f00021eba222c427083e1eaa128c2ff04a21ebc26e8495086e1114459830b0b9d111624a84dd086e08dc3d5844504aa11cc19386cd0cd21adc3a782750bae0b7c278854484a30bfc39a874b0e9a1d3c36589470dca0c9c194824d088a1214176825104aa246c1fd87ab07260e3c05e823509e214c40c981950c6111163d087ad048e126426b8436884f0bfc0cf896f0d8a09343a485d709e208d40d882c38f56097627d87ae846b122c22b41b189ba125421c4033938a10a43e581b10fd21fdc3c2881f0fb2208c17f819f03ae0cf42c687290e4e1a0c35e86c5110200ca0d8c1b10ee108ae230895509ea14043c084890ef906c611587b48003000430a86af0c8e097448d8393071e06c4082861684571f2c11587d703ae1cd43a588a70b1a162c41484610906091c4e887d484571f2c39a874b114e08ac3fa81d70b16163438c882684571d2c45387b103ae0cf42c640c7848608d2019c1d70bb6084410985d70ab60cf445087270e621b1c3728327065208ac22282c3018e18fc07f8033084d2756412858c93a71c9c45ec8810e69209e4138461117a1fca4e8c4dd086d27164e287a8939f064c29840338c3a12b401949cd8426084431849c58f961e8c4e287a49397123c2cf49c993921cd24e2c9c50ee127263a581a10cc9271e0498840938b270c0cf82ff138a1b143a485db0f6927163d9841d03d316a43d640c7818e08442eb82c30c6a18ec326866303620e041fb808f03d106c60cf8393071e185c0fc81b112da00b40ea80449387083c3da41e983d2039c0ea896c806700cc1c246558926167204ac6550129270640285790f9d26fe327863e937b039c30f866293770afc12e80010d5d195632a882c8f9726ec3e587dd078e1f323e5c3b9077a1f2a4ddc7f90fb60ed43f549b9834206f21f4c315045e0cd21f3c3e707d200a24dbc2cd05ae0a22175c4790f5d0b9617582e50c6126d602e832c9367036404e413183b6002c09849b1830e062c07d49af823a117a4d6c5750b1126ae16b82d304691d9e3b3876312fa1d62480c41f0aee24024d2c7350f1121a6434897b902e1304402497389e612c2434c8170e6e20123a3c8f90e7b13042154737883a10aa392c725102213043ff47358af6083c2ed472d8eda1fe43e4834905da002c13c471f8e3e1cb41a3834d0ebd1cb63dd834b0eb11c7e3fa876906921f1238ec71f0e391c9625d84cb0ff91c8e02e875c8e3f1c7c3e683450ebd1c8618a80bb06211c7e19e834b0eb51c763fa87d7067e1da238dc1fd09961c5445d85c286470c8c0e04719890615cc2c5471582120542384c3670dd3124c2d146e786ce1b6e24c85a28dab041c43244338bda10ca369c46712e51b3e2f7897a8d47158c43440138d46004a000c6a30001008636d80208c6b1c2431a461f8e12187a213c725084d1876392861c8c9f1c94327464b8e4a192a33bc7370ced192639b864886131cd418446658e5a1992362c73d0e35190e39e86428d7b1cf436a46998e7a1a6232ec7470cb919063a386408d4b1d1c36940cd8d4a033234ec6a50d3919a637386ce858f1c5416340f78e2a03da2b0c7230ac1199e39085608ccb1c742b0465d8e32158232dc71f0ac1109e374842686131b1418442c78d7a0b1a07bc66901ed190e33380f68c83199407b40cd8cba033231cc65b0199008632180208c6b190401040138c72004a319c6330025187e31a80128003187c000461d8c3a0002428c57f10a110ce2318432925f15e44974965899625924b9c56d12e5233620d88cc92ab15bc4aa40438ad6010a4d1c57b1345261e2bd8986932315ac4d2497d8bf625f24c1c56f130526062c0898092f715e448248fb8ad223ea434c56f10d124ce231899091a315ac499486b88ce23420a8c56b10d504e60a8813892e30aac4b8478f92f61e3a4d4c2710a591a1639686848e071cf4381463b8c7600824d3c27904f6088c11e49a5873608142e2417782f205dc0de49a3842e0f0c2ed4043808608140d6463780261b6c31b49a18976)) (q (ReplayFast.packedGroup 6 0x1b62073c2ff0e9e1b943a486bd0e961a3c3a6820f037a06fc089831f00be01841728291071e0dfc073822d107d0a4630d8617105a185427e8291058d0c5e0ea874f0dca1d2c35a868500160bb44fc89d707ea18cc11b838d0d520c5c4d3803f12b50cf6038874b114e075c4f6858b067a0d1c23887a30f56075c347819f041e06fc02988730f4102ae19d82ed123602ac1fd407180e21e9a25ec2e9097a14b236cc08f07011a5e005827681cf0b9407340718e6a1ec41de83b30d2e1f6436c880d12c21f1c24380708db311c40384011801609e4008827a8d2f0ee432bc5ab0f49192e02983328c7b19dc09d44d5833e07ec47a415583fe170c0aa81ec888b134c36a43c183421112000c77100021ed2017c33d0fb500063d3802f00021e941c883b911a222f439c439d87220ee446888d30bb500be01787b482e7106c2338430805f00bc3d340ad833e07f446885c305521a5c06080a7015a07bc0d686850d3503061ce861f0db100be000820f0392025c01740a38182025e0cf81fd014500be1b9819f03fa05cc39f87390d0a18b444081ad03de176c01783c3012e195c3258041008905ce1b980c1833e07f4468839902e6176c3a587490d0a1a3c34c81ef0cb203040df40a393221cfc39c86850c5a028a021c9911176010a020c3c10786067c0fe81730e7e1ce4342862d110206b40f781ed0bb2010431e417387820f0c0cf81fd11a2170c1cc86970c3618dc416870702e617643a587490d0a1a6432c81ee82e7067c0fe850902e613fc0f684d50d361a1438a4697833e1a5a4fac39913e926f64de83fa940b091c1884a0381fe2102500c243062119660cf81f9035a187c0178659012d266e341899b06251a5e0fc81550d2e1a024ffc6fb0cb527f620e877e93f71e0427d877c93e71dfc27a878093e3124445b48918d1a1d240df85db00a622424f7c65d0dd610b24dfc1bf02ee26fc03149e986ba195212ec7a90fce125412e49e38ffe13d43fe49278f5a192627a87ae83f307e4082896c824f12542cf4001800201ee2d587b280e3207c1de83c107860ecc0eb807b0e521a0c493872710721cbc35b8699033e278c2ea807103f6028e0d680a303dd01c627887d90d06207c0eb8127035e06fc0de8177005a043c08b882d101a192430d896108be01143e3824d069601c44f4412789e2207c0eb81bf037a05dc029810f022e049c416880d0c36258422f83330f8e093419c89e985ce09e24f3c00b025d278e40f81d713c201ea4edc4db087d275e005827a80f7162c2c6846108fa11c42438339067a0d2c401880d0f8e1f6403d876a81cf039c1fc49d383ae1ec2217c109085d18f60b9863c8c8f00bc32349d18a22115a493c1d7033e278a41bc4fb10691f9e4eb87a88fbb0bb41a483f4800300043d3425f8766014c42f400180021dc2115c3070c39000600081e90f6500c61dc87a48023088c12f40018f6a0044000819f006208ac1d983b90fbe1f9c20e810906a60c2419885a108c209340e380f70dee1c3c48387e112c222cc3dc87e50972130e17684f50a5908ae018822b08c21ec4184c3530b3908ae11587490e6908ae01887a90456071c44a87b08457042420e819f01ee0d4c3d84031833e0c640eb822b07721f7c20e810908fa162c39486ed0d061b142168431106e06bc01884c3098a089c0fd83090c2d08ae11587dd08c211f423889f30ff51f761a881d7033e162c39487a9083a042407b422b845611f424387bc8457075c4e9858a81ef1bb43418431124e06ba008c00113b608ac1d980110ff21fdc3ee87f50ef216a40eb83c907961fc407b896113a21fba07bc7f503ae1eec243858b0e521cbc39380f711021fbc094865f0fe504a627a8834802308ac1d989db000200441dc83c307821ddc3f487e703ae16a43f1812912c21f8423885010b1627863938881106904a62d487e303ae10a43dc83470b1a1ca439787270d06251c35b88810fd61f84094865f0fc92756244843882530d1c17684f502511fae2808834802308ac1d989db0002208441187eb0f0e16a40eb83b70776205c0088961101e2746238858b0e5203dc3974011833e075c3e48347090e1634394872f0e621a0c4a386b70dca03dc407872d0022207432fc48913d500463e48487068e10a4176812909f218ec310865f0d4e1abc008472d88460c1436240118f920bb4214831904be09e413a872d001608f41c6801101ce0ff2094c487033e075c298852d032a064c25e863b0d4e185c4d381fb025220da07bc6fb033e107c3628307060a213422585050c7e187409b80ff01ed08ae11587b492a70b7c2a5472d8ff21f2417682750e5a08dc1aa8310845708ac3d3462592a6162a115c9db000208ac3c2881f03ae27443f486250e6a1d2c453858b090e120c3e3881b12c221cc46f89f08c4b10a42308489091a162c40d87c70e5e1c9c398862505da0d1c35b88810dca0e4c1fd89550bb613fc27e82130c76197c35380e700162782115c9e70f061ddc2d4877f04561df423885010bae1d2c45389f6845708ac39a874b114e275419c834706961dcc3a9807b848e21cc131831500f60a1a115c22b091a0d1c3b949e793ce27bc3a588a713d21ec24fcc38f13e927a623889e893ef20942c549f585ce0fd24f7c5d70a0207a24f5c4dd0871279e4f389ef0f5627cc4f549ef8e6a) (q (ReplayFast.packedGroup 6 0x160442444db889a016c42644d98cba1ce2253c57d0e1510ce279883087e70d3c189410b82162502177c4db09b2006a174c57d0656255c226425984ae096441742bd8d2a1582136c22f04d9096e3778685085a15740d5422381aa03b20bac65b085505be2b4820309a6170a065c5ed099615a420d84630aee13ec17485d90bae032c0b781750892233421986f70df20a94376873b0e2221942e1852d015e056c30b82bd0c7505d62f684fb0aee0ba42ec816f0bae118c20d84cb0ad205d4388870f0dde1cec432842b0b82170c15280af02b609c20bac5ed09f615dc17485d7058205d42ec816f0196118c20d84cb0ad214b431d86210d7e1abc111842b0de21d042e082a307e60bba111c2c104460a8412d83bd05dd0ba627d84630bda15a43a5874d0dde1be44a3861482eb13ec2bb8463083617b4265856902ea175c3a5874d0dde251c4d4842a82eb05d427d857708c6106c2f684cb0ad21c44387870d0dde1cec4408865085617042e185d902b608e4057816f04e3186c253417589f615dc231841b0bda132c2b4852d0a5e0ba4138842b0dd61bc444087410bb217042e1816f094e02bc0ac861a82df13ec23185ed099605d40b789330dea14ba298c0d700d5129e1608379819620b20fcc1bf02ea07020b8c41f108504ee23e858a81ff121c35140c5866a0b5c46140ad869a0d0c3eb4071846e0c42022c2491279010e01b8050803b01c41b8801d0f5e083c0e481fd033e0fc402280ad0e7e1ce4342862d110205440fc81ed03de08442ec80ff018a010a056c379015901161e482c511a602b200fc69b0e96129a00ec1fd033e1ebc10785db0e961d243a6873b0d32251c46885c3099e07b40f784b7099a132c25d81c90d0a067c0fe81ad02a203fc053867107e2187c31b861b0c9a19e4360813b003a007c27f819302e2196402288bb08c214c4097800b05dd22ee21c87a886f30f2c1e481fd033e23442678379072a0e5c0f7861b0d3a20b43a88210894f07b425385d891430e541cb89cc8d4b1ce4352837e808b024c047804483d3121c45386a280e301c41b881e90f660d8c1d985ab11421e8c30483a9091a217c45d8079082522ee30483a9091a217c2098037016e0142450c3c70f49227613e86e9845e092a331c39f06250c9623c866283d301c41b887b306c61ebc37487a908f20c943a586ef0cc607a241fc41308320b3417d46e98c122762331c10912850f3e23a88bf121501c61b883cf00e21eca32dc6f10cb5084610884ff0bb1139e273889c8caf02dc20c448d87520c4a1e7c7b313a620fc3d889d30f5e1b6c3938881064b242c0f442a7883e1b12051c247091a10f2038c9d30dd21ebc03887b10766067c36d87271072083c3ab86570f460d6c4a840718f5e274c3d883f109061b6c394872f0e4e1cc434189470d6e220432981f909aa0a9c16285d909fe1e841a6807101461e8a153c4830f42002c1a68325054d02fe44089a48147002c1d9834f06620ccc126805304f201d417480bf01450c9615e82c104f101c626a800b03f20f3c1e682a70bb213fc31a882d0cc601c407482e9064a01d2153c5d5139a0ba429682a713ad20fe3d7820f0cae20fc2ec874b114e228241fc4f109f620fc450c6db0f6120fe39388390f561e8c131845f021e26e232bc3c70cad20ce3d589610f451c1e1ab88328dd3083c2ed874b114e1ec40eb87af0db7120c2c546d986760954354c4490ab60c9a323c48f0b4500461a4801087370e6c10085c48c7b1aa43194533832a14ca267c1ff099e170a30ac933099624844324437825e04b40ab819687f3045c4dc42ab84620aac125437186e21dc21cec4950c210dc600087b4814701c4416400180021e9a04bc3710db5010e41684f50c79010645d81ac800300040fe819f073a0ee41e1820f0082072404b80a30e7e1ce4342862d035a191c0f74041833e075402183b900810e76107839d0bb61d2439d81c901450e4e24a87a8871f142c129895d11810cf61238314863f0654267852e862f0d4c0fdc48b0b45049624988b681cf0dc4374407b86ba20ca000c07b00021eca038c1d509aa07e430d400180e2000418b831f0c0e1d2c34287af0e9e1b943a689470d1e067c3d2875707720da410781c9037e06f445081f900a6043c08887ab01ce003c3d082ed090a07ec08481250fce222c29841fb80a6067c0d7896d007e00b40fd8085008a038432683f9071e187a073c3b90e921af43a586cb092621cc3d182ff0cca08b4073894908b90c7e0f287a50772269218bc00100e2181c0cf806f03aa0e4c3a586850d1e1e943d7800d062e13f427f84fb0f56083c0ef81bf0e1201643d0833d10590c5e3d283b90f5e07543a5868503f213540cf831f0f420d242428316863f1d240ea819f06ce0c7c230849309321b643d5431f8f5e1d344a3874b0dde10dc18f84b70c291b663d48109083603da18fc52d05be0a2c11b8247063d18563d283b909ca1ea408488c703d110de3d784790f52091c1fdc28b086e0a1c15882cb05f90e4e10780310bb50cf6242800b069213ec3d584f10772075426a81f90c360b944fc86e10d6a275c13c8239049a097422b431f885e1ea2163c00f01150a461b38a0480e3000403885bd0c1d01c6038874b114e0a443fb87f503ae162c230847d09061fb44f587f285230cf43d8422d8726) (ReplayFast.packedGroup 6 0x2082551c8bf085524be27a892e95430ef43f64a9f8fda1fc441587f4953b1f5c3e787d508ea1f4a54dc5fb0f4d297e2c0857f0fa117f652f881b103e17f43fb4a99815e2a5e0ac80c0952b0e7c1b082f70cc62a4e5278410838b15ec0e248e5891e2392548c57508ca286443f858a89cb125c2724a8f8416083441641d98aea0764237858e951b0f741ec802895170ab4159841882f7159431741618a9605ec0b049a993521ec2544c44910fe163a1b6c2f706d92a1e1aa8a02950b0cc4199826700ce00a2541c04d14d9271e04789c680a30c543908050880b10142008310950309940044953832212dc4a98278942b17dc40e45158a2a145c01441658a9a15140b281989377146c28c80289157006c124831080e7076c0058591115601ca33ac1db001619d42c8494f86ca295c18942178a12085a413c501083e209a2a0c5410a76059a450c3530661088e20c8223081d22161b3849b12fd15be19288850e2913f6280894f12010ae622c82b908b913362b785630e521c9c39d88810422285426684fd079226ea266c213099e228431d84cc942b1c9c44082110e521cec26785db058a0f2c31d882d142a133253fc3970c6129f601488b5030a03ea0a2c145005114fe29f841294f70a3c3184a79836607840dc4a778aea162a287c56f10ae0b142874a758ad215ac3bd483d838e06dc412415f82be187a2b8c57108e2045c41e858a94e71fa4499882294e3106c232842a87430e941d0801a94df0bfc1da84a694db0d5418a493f868224fa506c41d141929ae2bf8867107227e42ae81c094d3045c3f74a678ad61d1a532c413082e0abc17d4a638c1622a2530c4ed0a59297e52f85f70bf21fca52fc7f50bf6206252ec5f70f5d296e1998a59806e01aa170c25305c209e2447c359111d295e1d383ab003529564e9881e94a71bec3a684fb0af217d44824a51877a21da4fcc11708e6113217ac0d713f1029e13382f5014d01e603c8a4f816e03b2526c48908b1292e0128027043d2926280877e8d37107434d4a4780d200220e2c20f03420712522c2fb081d290e2e0857b12552906065878082c305840cc4a3f86b20cc251ec92b12cd28ee12a8501119928e61e980288e7b107439e4a3783421dba26cc4d90b8128b60848792940f036c10c49f98076026a4fac18b005110260d084088cf311b433c47478ba227e2000c1a70001109e2bb842689bf128c3a344638bea27d20e5c1cb09bd0de623183788217131408543258ada0c92483c577120d10262bd840881ef15b407b46798afe19e200ec5d1003925b62b6896c91c315a450346c18aca23822b9c5730d8119ce23886728db315f436c49f9834e0072000c5d10001209e237882684b715b412d464d83ae19323a3c5690e8d27d62bc8a2c937715bc4fa43cf8be20f3a4b4c41d13f1137e2c0896886f315a41bc404589be0112085c56d02151b5623386d4845308a44dd4131890e04c24dac5811369241e20f8906888b119c22249678ad2259a219c46b08651aa628086a8926715e4499493d8af224f251ac34f091908ce16882328a6300ec2984a33808e00f2518c1a1054d28be10789b8945b0ef44854a2b80060142261c48509850aee30d82ba945317bc2e04a278ad607f42e14a25846e10f2445c10f1115288e35786fe92db0724084842f110a25b2510c19d0381287e07c811e943b08dc21548ad838222b40964a1b800a014250cc41b0895285e1c889668277159409d4233846609aa50ac397072a186a2cfc48b0b3d284e12a84db0d6113fe27f821510b1284607183f6941f15942c4885308612836260842c879f15bc1e744a586fe12942eb4a078996281c21548278682209a367c6fb0e9a1b3a505c73b1271282648a85d8940f1bc43a085c094070134189426d851209b414549f9897212c24fac5f10bad0c8e2c0855f064527b63cf89dd0f2d1aa62bb85d8899b17042e284cd0402185a26dc8670d8e1aa4193832d0a16156c180830309b51aa643386c70d511c6e0ee800c870b0d4c188422b860a08aa16ec5690bf61c6a061c38b0b72033c058809a814f14541ec82dc812b0e141bf80c3014e02524f5c2f706c2103a47fc56909a223fa222c569088902a64fa83f507ee0b84054863093b3258443980dd00d5274e3d989a98bd61ed2415c82b10a611d2204c20f106a06f4278840893230124027809c852f06742c0856d052d25961fc8581037a06fc08b805d0ec50fe63e8878d0afe0fe24aec2b5049521961e385d686f3132c43242bb85760de24adc04f037121061de83f4820f041c080884092af126c4a8c36b0b3925261b5865492870f1c48543cd879a230249ec2ff1279250616f81910a9124f61e3832892670f1c2ed492185fe0ed419440f581ea03c40d5491b92260caa484c10f038523d630588b291a70da40424105820a280a463c4f50bb122f6068806c9177077c2d048a382122592424c255133d01062b580410b85210e08f845e842f141c31d40c98af6085c0df80c90bb520c62bd82170e1701640df46c1914624441954297883625ba112c225052d1abe34a81c08d430184194461f8c3e1a84103469b8b16197439346738afe045c0e886730db519e6279841f0c4519c61da891a8cb314444f8464d8ace11f408489090b1518de20a8595082118b633489808867095420f84328c2b)))) (q (q (ReplayFast.packedGroup 6 0x213c30a483b8f3a207c3ec876b0342083c0e886151076163a3eacb2116522084434876d0de2074c35c473d850a0a0c20746a98f3a20343f5881485eb0bd43c9464d935a074439487270dda220441c86a90c9a10243ce46a988121e4a326c40905eb1cf43cb41e18b6207841cf89a9165208dc2308af916421aa41428283092210443d9892905ea1934412820f0f5a1ea4554876e8d530e7c4d4823708c20aac125838b055a02341fc8339061a0d940f1cb2903c606d43548729135a1ec2354cb290dda10c435487a9102a1e1420e892488631e4c3cb87d5083a10c2354c699165e263a1fcc38b0822033c58942f58626012450180c316922a520f0c5b113522ca411b846115f20bd457f81e10922214c0e88ae50e5e1c9c37d8881107227b44d2820f15620fe445c86a90fe1078617a85b104960acc3fa8461046e26a455e81e1061a06e20f0c9a9157a0c4c0f081b2925326a442942f588c208dc2d88acd0556092c00b82b307160bd4199830d06720d5449448538f36083c4294929935224a455e4b49804a25c2554caa909821bc439787410b16289c3cd4b478e5e2b125a2c7a91687259c3d64b41968213ec27a8806968320242808810967f125424d824a967b1c9c4408b1091c32004409841d11c12a7e3e983bd0fe12a7654f8729077a1bb454e46318a1218c2593c7b30f6217e43d3481996022084409880b164e2062424c7910f3e1dbc3c587950f1a1d5408b83bd0676212259dc7d70fb52ce60e88570966f1ed43d385f50f5d17c62f887ae96332cdc58c85c0966f23443c089390efd007650a801c966b02ec0dc4b338f1a01743aa4a5d8f6629743d84b31834219e2597c1fd0ee12cb6185833096571ecc360c5ef0f4d06165948acb06e21e5c3c9879d0f361f54260841d0d8105fe0c2817f02cd2ca656188010ad2207a470c801103e238440c4b2782e224543544b2592ea0d4c01b83348c5320843e48787101e1f6c3b6825503b2002c31446978f82201c3e986970ec92c8e3548795033e07f400f8a26962f20544ee880c95b72c844fb8adc95831e1c58b8a2691932bbc59087c513ee1ca439787270d321bec4408adb0bb229240ce89ed11922b024f6c9ed0f292b6e3cf81a115b52c862ba857b10412b763cd8add1041285650a8823103e17c440d4b1f8f3a208c3a3878493e727cc3c34b1d85ea0e2a00ec79d1046207c3c2857500391fce3f987ef02e21fc23ebc78d14ce1dd234bc2550d2d1f1641088130f8a1f5c40586a904aa2c6e48a890696331e5c25d8798962f205c25d881c962b1eb43d187a10f5610cc3d74b118f5a1aa43d54a2d94060c4c52c804915020cd2462c371115f29d458847d5945a1dba3e6c805104615a445747258a9e22bc2bc87b70f9e1f643ea87d30f9a1d6c00587250e6e0bb446248af8fb61fe43e4876d103a21a4176833b115e275a1e7c7970f261e343cd87910f320ef41e74b1396260e2a524ca490ef928ee4008813103e1f143eb880b098228ea589cad706252c46401856d0f092c3e565802f15fe176c3a586ef114e2b144008813103e15a439e4b0d80920022585c27d160d2c263d685010f552c1e117826893cb1cbc4f24abd95de2a9655e857b06e21e5c3c9879d0f361dbc2608aa4960b2054581c50110192a6e54d87ae95b30a0c15682f8957b201440b841d157905c608b817095772b6443485db0e96229c2c58aba95ff15d457f8820960315d440585771041285650a88210bda2062576c82115da1e1a56bc03915ad2bfe2bc87d695fb2aac411881b0bea1fda57dc7250b852be62d887b490d321a4411464d90a615d447c88250c9a162c39487270dda220442b8abf15521eca57bc0c308212bd63d98ae90f692bce2bd857f101d2bc62cb81b2942b17ac50a4aef95de158c2b5878295df207c2b3878495db15d44028817103a07344154aeb86961db2573c72515ce200a462c349118928362b48a0c8287050c07d4ae98bda1eba573c8150972206a572c1d10b152b8e3fd87fd0d522b8648a89dc95bf0dc44fb879a95bb00743c14adb90421e1c0eb880f0ae22082429c85310412b6637586f111021cbc2ed858b10412b5e059809a8feb20a43e287d706761fd2565ca5510422b2c4114ad5804e009410c4ad3833e23224b6c1fd12d92b4620f844a959315d456487d6959f13cc3394acd850a09f41984acb8bf21fe2564c5750afa202a535c7c9102e208c40287db101e1db412a84df022e01740e78a6b0dd52aa647c8a7515512b1e3fe87cf0ff61ef412a8906955310c426f81090efd262e554898b0fb52b162c48ac38ac615944014abb9026200439e881e94ab295455d881e94ab17ac2f987f68c9b208440b8823100a1e1c260864c935326a452a4ac1902a1aa4406485390262004405881f0d5222fc26f402f9042208c01787f90aea17e42b1858910a621a255fc7fd0a021fea55ecabd0f0d2ae655c8822957b208440285750212283a55dc5ef0fe92ae63fc8821100a25ec3c385750bf21932556c7c7155a206a55bc56911992ad64118ab38fb20ef43fb4aa195421f3a558c7ef077a1f42557c81d0faa0ef43f94aad90461f6440a87f7101a294c219498b8aee262a47cc8f90ffa107c3fd4aab955620742f787f2955717b42fd87f8955315f44c54aa78fae0ef43fa4aa5883a1932017c7f9005e) (q (ReplayFast.packedGroup 6 0xe342308a7915de0072151c0ad0b620a8c1cf8aca854716c40568461061e1ec415181b915dd0a8e1cf82a285a30cc4126890685472c041c681b906e227dc3ce87290e76074a00ec8250b161ca439d801d03a70f3c2e241618b82033e3d684bb0f5d02b62d585b1005e08dc23085b5019e0a8c24b8489015a0b445658161104e08dc05682d1159605840eb856303a5075e58b89150d51074e11b80ad05a205845658b0103ae2a1c0e9871f03a21e5440688070f7e1fbc3b189ad041e0684394872f0e4e1cec34c86b7110220e41cd815513ae20d406482c505ce18c20ebc3710d71074e11b80ad05a20584565862f0a022a1c38f89ad0e5e1c9c37d8881106a27b20b0cacb16021e7c4108823101e1f243ea87f9120a2a1c0e88347022e06844d6876d0ae21ca4397800b0cea0834105873b0c4e1adc170812f04f620b41cd815705ce186a056c1f1015a29543fa87c50c5226b439787270df622044f687eb02c102b60f880ad13521f12056c1f1160202b42a88aef0ac6262440688150a02074a056c1f1160221fc0eb85eb131202b441d487f83e22c0443f898913ee1ca43978727114e1cec37d888113da2c5c3f588070efa263e1078b228fd71fac317487f83e22c0405681d1135a1cbc39386b70df620e434b89ed10fe1f443b1805d078121fe4d6872711021faa0f8cb011042205c40787c90fb61f5420f81d1068209540f848278f36204c40585010e3b277c4ee462f8e3a1e5a0f8c1f10c5d18a62a985630fee20343ec87c7102a0ef441341d795de2c0431485eb101a1f643e38785102a140420f834103ae0954544462995de2c043cf88230f921f6c3c381d7068207f40cf858f0c521ca41b2899a8ed3140443f88ca815b1da405683450f6d26261b28a02854716d42d882a291c30b5c13542d187a20d3c589897105a20cc2151cb21142a11841b987b514f22bbc15183f10e79232625d852e85472c8450a8adb003a14a442487290e5e1cec4a382a2907b1cd441e879690331e6c1078818917f20744108817101e107c5674869949e104a424c7990e8e1e02151c4bb134224e427a852f0a5a02bc1518a968a531e5c3a3877e807700ec00442f595821e7a0b0cab105e9033e011802f019e12242d885b5004a25c4306849704d6223423081230a522c04434838b07ae2b64307816101f629e40048aef120a28cc424486993522c040468a7915de23243da87c5041e1ae6412858b10fe27b2306c0dd117d033e01785b10b6a091c012897104920bec50a84610c1a033c59086b907ca0e2c06b8333061a06e4577873c8d732c8450a87f50d722abc47088690faa158c559486990d226b2470caa7104121a6393888110d21ed235cca790d711f163cd820f0f8922fe06b838a90d31eb427a8852819f0f5c067838a907b242c3cc47d59042158c411473d86e21e2235ccb21142a2bbc35c8adc819f033c20a46b98fea285441286b88e3b06840e888688d7316443938881134a1ed2326c7d1121e1d8a24ec7d3121e1d921e7cb2f0f110f362b187b083e31cbc37d89f883df07bc0f8820b041a04dc417402f8b5616d401742f58e6a1e5216ac3d106610a163ea8928830b032c3d7402f830a16c40178285073e2854250823708c20bd41d983d115fe0f345764285805e128413e8285093a08dc23083cf159a0f941f1838700520c4c45f89b1135d00be2508283050a1274017839f0cc60124326845305aa0fe41e98527030e03ec00442d585aa25c2326c28304fa0a144af838905eb183439e402f942a128413e8285093a08dc23082f5070e0c4c501804913b2193401742f5942a128413e8285093a08dc2308acd005e1ae41c6830f142a23840178aff165220f417a858b153a2aba35cc23708c2280c326c71d1652193455386b88c4b15d431243cf965200bc57f8905079d257e00489af15ee0f5c51c490595960dc245fc335117b00dc0044869841e15c2429c7b506ab1e8c48287a6830b16d40c2432395ae06e20f0c19d146d06162d585b1046e11840f083b3030a0f441aa849113520c8c400caff07990c8e47c8aff165220143cf88210fb6208c434897b101e0684375811703a205d44338839064611323eacb290b161eb43d487290e4e1bb444084df1606175a1aac5b103c2061411b83548ed31d6c1a0875886ab0f4457f83b308c20d544d483cd879a1ae6594879b1002204c40f84c10e6a22fc39b43cd83a20bd65948abb0b161ecc39486ed05e90d5657f8b290f9220843ed886906821bc40e886b8830b16c456581e107662ca411b8461070e0614142849111f22c041e6876906aa280c56f476994062ae21e6cacb079a20843fc8aeb0fa90f365808b2910a62b941aac7290e4e1bb444086a905ea176a0aec7f5165228ec47c8ac50e521c9c45386ed1102176c2eb8abf141e10ac0ae8b0509be1e5c3e988070fe20f344c489cc830b118411b808b070e2b2c1d98b2916421da40c28a0306720d5458787b305ea1bc439789ad041e1e6a0c2cacb165206141b8879b0f160d1c3c847699642022c5658b290e3e22f43cd8769041e073c55d48bd96422ca456281d10e522aec37687b305eb083c17a408b95962ca43e4882110d21fe42ba86f1068e2d1a043c08b12be22f40434925900a205c41188690b26259a0e9c79d0f8e203440f87d90ed6068410788cb03a6) (ReplayFast.packedGroup 6 0x30e0688a64803b16c400e89050b7208cc11f849e803b0074045839f07460264159823708c2125444e88a10b6a16e40b3401d8b62007404c808b06160acc482889d06610076580808b073e0e8c565838d046e11844828b290b6a16e4492801d047e1fd443f827d158a1ca4397873b0df6170456384d109822a7c0ae409b903615a43ff4099870e022e41d808b0b6a16ac04c809b046216c400385b9000a030c1178237048608fc12081e31142127c0da80250046149c42141b58716118456b8b1306d2166c0da41e386c60f3c208409b891e125411885b10b720014061822f046e1184450809b02cf18a457c40ad86d2280a04dc36303c502662d885b9013620ec2da808b02ce008c01383b3000e08dc121823f01320fb41a98afd0046118424f8a2d115e2b9c1c480ac8133059c013823f04820bec1218023046e02642cb849f03660f441d983d681330d8c04c841882cf08bc0038243047e0b540b342f5915e2b9c57e82f50d720dc43eb852910921e2c497879085eb155c4e0842b0de21d0417a85790f1a289c3ba42d585b6149a0dacafd036a1c943f741679086127a0a6c42f0e6e1dfa04dc5ab013605342d880b6829b022c2da85b9091e12541d9823708c216c43da82d5134902de59587b4813716ac2da808b07a216c424784951316126c11b84610f6a1ecc3d487ad0f461eac3d084c10a02095455b40998626168405b808101d9022e41d84a10b5616c44d4883b0116026411f82310b5616c42da85b9071608bc11b84610486026c306888d0509026e594823715ae0c4c19c832315490266045883b000a08c406189050716001c2da85b90136008c04c814d0482059c00d41e38a7e104204dc38b011a16ac2dc823708c22b5c04d80150626253c57c833903c5059e0b385410a861052045c5ab07aa20ec250883b047e200441d85b90b6216d412184610c1e022c38f822f07c60f9456c854b00511c7e11b828596522bfc3fa87a90f6625c43d6408b846e022c1d98b0112520a144b6874b114e2b14414871f150e2092400c5b1107616e42da8243046e2be4230880092e313044f286f10e6d20061d983d1100125b658485d68be317c43da495f8f6a17cc3d3454b8a2e152c0be845e87ab26a41ea8b268943090c11f84a0922b1eb448587ae920b090c41d487f965228ea41ec6f9119520ee2dc82328fe72d042eb44f5921613d44cb47cd85ae0b6c22f4769823a00a239ec13f01f51a5e40485ed101d17f63e088070eca284c34b44318f5213043d6427d9592207c411880d0fb220543e38589083e1da20a1c143005108ce2d582330b62007413e8431091e17f439e43898af60e2239ec8af15fa2be42bd873c8bfb124c155824b002e0acc247823708c217f43e682a3076616d457c857b0f661ea42b487f28f9b16d450187250f9a1aa63d986a90ff315a43d446a98fe61aa43d347f395ce2bf441e87a90e961bbc39b87ac8d530ef43d1443184fa007411985b1046e1184218849b167e0aac00b82b30d521fcc1a985b50c521ed23f9c5b5115e1ed459587f305460ecc57989a506e21d2c37c89ec8fe71ed4595898b0fdf22bc39e46a989362cfc1598017055608dc2fe88630626012435482a307ca0f8c135806b06691aa62da886308c229ac314cb2b13160b5442987ad134a140455844318466127c2d8827d15fa1ed45798233046e11842da8b4105aa214c4d283b315990b560eb874b0dde1be44f687ad09be1faa13ec01d046616c411b839f06c609f424982ab04960ab41fc86a907660f4c58582d507af22bc24785b515ce118457a8af9131a0e264d285290e961bbc21887370e8e1dea16ac3630cc60fe41e983d7005201244af89b1001109f600e83630cc60e7c13e8b3f0c16005c15684190b420204111427d846609f424f40ad900a1e7c411881d015a1e1a13ec5b10c5200741b1866304660e7c501828304fa16c411b846115ea0b544c587b50b6a2b9c47c8b4107120fe41d985d70e96075c37786f913da1fac2b4842a8fd7083c57142338b5600742d88233061e06e43f546f5926224e233acafd15e61ae43d98af3167619d43c587910f2a1e6412a8a53022e13ec22746759676299c33a877306761de2224c5510a9e15ac3b987810efa1de43bf897d0dea11223f5c495073e2bf42458af30ee21ae43c487c594ce1eca3b3cb41106a1d2c34783c085c32bcc57e8aad0f6a2d04429874b0e921d3434786f90e76251c3d187f313da05843d6820f0aaa0b8235cc2e710451aa61e883f88ceb0dc42a98b3b14ce1dcc3c0877d14a21de2173c79f05ce1e1a119c233003a122c24a85b10c53118457a85b50c5218c60eb88228c532bcc3da82d30f110e264b88389059300941648a9285cf15ac1b842d394ce1dc2119c01d0b6208cc2da85fd0932122c1898a03009e0b4c15183e507c62964135833485a7125424c8249079e280c2458af315ea118416982e6879f0bec01282cd16250b4e189804f14062bc41114233803a16c424a848b0932118411985b512e2009416982c911420f3c2fec30d0b3606da1e7caf315ea0c4c501804f01da1044173c611155a16840e387b51682214c3a5874d0d1e1be44a387a30fe627b43d6820f03420b8630a876685472c7419940ad899625b2017ca9b0f65007605683a30f6216c401782a3015a15d4244839f0bfa))) (q (ReplayFast.packedGroup 6 0x62c293458b88ba27d422b42d988b20b6422e458983ba21822b8c2cb082d0c2e18587be8a97239c3de84730ff506160c287aa8a8f1df43c3878514821dea17ec91713490a1e1448287055a0bf21d0c1dd07410cb61968809090a1efa268c7ab09a21eb22a1c7ab0a830fdc3d6453f8f561eb408b84d08a7b24642ec453b816e175a219c4330f4114a600a885c886713cc176843308d624b2136c49b0c160dac17b85a50e3609b20c2c1850f51149637b844889fb1534180c9790a8d095e180825712dd0d56595835480e70d3403941158aee04520b8c46d02e107662b381d889bf15d444941ef834207ba26dc57b112106d653a81b483c715f40f144cd8bee1332173c57910ed0b1e2bb82e682bb15d40ae4073890e01ca04bc097058d13462bb84fc898717d426144c58afe247208ac467022905c62bf8170894315f446541d9869a0762224c57f13f111162ba893e885f15d441543f98aea1b6a0e6c57503990fde2bb899282f711940bd43ed867629ba1f1c56514e10f062bd83c0827715d409d43d78aea21ba1eac5750b1d0f3e2ba858c8747141408d8ad087430d7c2d140bd903a20245a080bc871f213c227432d88e611b43e142e78a020a9c3a485d885c3105c20780b90473034407641b58f121ea43d68b2f11f9032e2338a0c803f16ac00f405b879e0fe200fc7ab0b62007c0658499003a06d402d84610472059c450838515fa09341c685b515e618c41738b4105c211245338b19126227b2170c76f0f0e1c743bf4239803e032c24c801d036a016c23081670ce9078e4ff88ca83af206c27d8822836b16c400f80cb003a06d4188859b036506d6230801f0196016c00e816715fa16d45798499071a06cc0e381dd0f6a0b8442f80530ece1e22065c5b1003e016c23085b509d6022c0b38afd0f6a1ea45a087b3019602f20b3c39f06c60c4205ec81115c2059a056ca610b81016e2da805a810f01340ee8369010d016e3d5805b0bd216c4230863100b614ec045801f0c1616542f485b1092a1184188838d0f6a15dc0568b450e7222043d6850110a502b6450824d168a1cfc37c89070f59016e3d587b30b621ed4230801f093612542d883a1074615a447c83730aee0f540eb81e30f2e1f4c3f8833b077a17bc1c780bd118a02b42f787d3077a0cec12a85770ad21d942fe84db04721bac39c8445036a0e6c45c86170e961b2c37c832d022a016c31d41e386e6118400f849b074212542d883a311f20f540eb85770a0202dc429874b107a1e8a0ebc5770f76078c2f781d687ab228412687ad0aee15a42608501120e233437b82370e760e141c68a290f4d0e8e40287930fda17bc3f543a1803e0e7c1b1840f062214f404543998e7e170a1c5c26b01b60e26002806a864729243c3430b8f8214043e442f5957e201215fc7010e190a96279896882ab0a940aa42a9804a008c292414982c60522150c41f12e50a163d485c109961eba13ec4e30b9d090626286d48433009401385190432179a119cb2f0b85007e2d8801e8463019400441cd839a23da00fc01f0f6908960cf865c83ff1a340de401f8b5626a400f41e38f6e0ef43dd41d78f8214042eb81d7163502f612a838d0742053c39a874b0e921d3c36586f90e761b9436c832d0b8a0fdc28680bd015106d60f181b482df042c2c9816e83c7134c0ff85c2803f1ec42da801e808f011c00441b58736273208ac1150a1a28620aac2a90855007e00f81550f59007e00f85ab158505563d581b502a9075e2eb87490e061cec3a586ef147a283426f88fb10aa0a940ad80af057e1aec11241b583a2140408b8a9082ab007c3d4410d873e27aa010c1091419007e2da801f004216ac3ea8a15117d00862d589a9003e125c29585b50b560dcc3c784610041007e2d589a90b7216d4230801f103216e400f85ab0b6a10a4230852b092e207c580810d0369007e580801f08c216e42d585b503ae158c0aa401f83c616ac2dc85b508522c04230852b092e007c0eb41e38b5616e42da846103c61eca0f8c8110fe227142964167906a1e620aacb4102aa2b945a089e082ab1e543cc8797083e19ca07ec6210d8609dc13c82a105e100864078817083e1f243ea8821160207c418c81a103a2045c2b8858b041a082c394872f0e4e0a9c31386fb10722b444fc81c10a06093c01a8a8f004218fc30c867f0c9e04dc32080fd00c6065c4f3410d9602209c00fc01f03a21a8a00fc563034e1ca43978727114e1cec34c86fb110220e44f682330f7e201c0d081d1041e032441a81bd02aa085c088866b021a059c00f85c282cf201c3938881106a06840e888390192085c33d85090ac61ca434c873b041e055439786270402065c11886170262059c3b1838d0732262453442338ac62774317401d886a0072118c807098e06840648835042e185a0f1caef160227dc394872f0e4e229c39d86fb110227b40f1877f13ba1df20f1cb0103c6263c40341e39602263c31741b583c2202c40987830f3607244ee8117041e25aa0b3c7290e5e1cec37d85c1162d05762c485910ac6076c3b540998c7619ec0cb408b88c208dc04582b3013200740ae848b0926123c44e830b07460e7c45085b10b7216d457c816705ea1eca0b3c61111ae1c94354415d8b62022c1d18099011608dc23085b50b7208cc1178243165a0e7c11f8acb0509) (q (ReplayFast.packedGroup 6 0x74408b8a2e8583230428582c1089d0cbe1b08a04860317e450b40e1888a24440ec40758ca619a403a832901c20ecc53240f7821203da17cc361075228120b2c315056625d207cc4fd01f20592179c06700ca17f400441818f7e060428b830085cf0cbc06e858a85bf12fc29942d18aa617ac35186250e5e0ecc37d82d0853f103c20b8289817203b212cc3a300c2214412c886c84ff0a4c28184b084eb226c53b425b92ea0c5412483b082fb13ec2fd846b067605f41de855b05cd066613a816682fb1b3c25040a58ad6096c1cc40498fd61e9c02480a507661ed43f5848f0c0225fc28985e711ca16cc56a818d0046059413f84fd01f30be400c8198814b01243da848f014a180418487a2814b01240d981dd0512123c052876d0b6218044bf85130b021d7419c82ff01f21cfc3a186cb0dca0c9c1fa824d05be116c0b2817d0a9903e60d981dd00921db43e487610512259c2d78764814b012414487c9091e0cfc3da85b10c02144c2c0805d014a1e9449083f50d920b7c39d8545096e2652052c6df0e761b84365833f0b7a26d4127824d0b8227443ea85b10fa501263e48049101e03e405287a881f311041d983bd106502962e881b3014a2634407804906ce1c6c0ee81c70512123c07c896705561d2c34787ad0a221164087829f0fae070a157c01507610aae4d2829f8b6e1eb207cc73f0e861b2c37287570f460cfc4208999136902960d985d100921c6c0ee87eb123e2584131887313b20bcc06e8b25070e0faa024c7eb0f4e123c3e482890366138c2dc81dd0fd6069c3d48049053e23c42db80a5009e0abc1a988df0bfa08741f281f701f21164278857b00620aac2eb43e58a6226cc19942af800e17443e582b901f20abc278845704d2009410f899103ed0abe2e8898d0b7a0aac29d4049834e01242db80a58eae1ea43d285bd07721eb43d084310ece259c1a4847f0e7e02943d186ef06a619ca155c4350e910a7e24781a70f921fac14481b30b7a17440ee84e30b7223b454083e5131a1f2c00488010b6e1c8418883b1056e0abc14f84f10a761d2c3a486cb0e7617043e987ad055628f4127876089c706cc0e387eb09c61e9c2a485390f11152614487c90b6a2d1229cc5d10fae1ce439d8881117206842e887d70f460d4c26d44e38366123c0e382890fd61f243d3803109c602fe05f873889c717445a285110af611644d2810f0e961a3c3e1878887cb1ed43d383390f4a1e8c3e580a585fe1ecc3ab80a5121d0aae3e789670fb10a261c687eb09c60a243d987a70b620a8e1c887a485130e3427187b3101e0e443d2838d1016203c1c882a30556191c38d81dd1166123c3f584e30b720a2412687d7016e1ed43d188b9077a1d2c3658757067e26d2144c4570a720a22155c48f0f4a0c4c18882ab0092200400442ab8c8e07740e384e30fd61f24247800711e20ae4087898d016e0c444ae824b00320ab40cc854909e216e43eb8af90f2a1d2c34781c285470e34405880f0722191c0ee848f0f9223bc4ba83850092013c00489d90556237c2fe87a50b720f94151480f8fd61e9a405c7eb071a138c05b87b30f4e1ed41c8835306d21d5c3d187a5039e01741de85b9100f26943c4874b0d1e0f02400c22f11d9138e30385cf12b6138a3fac41d0f590296365874b01491fbe34781bc8fd7123c30583630b391d9e3b387ac8faf270c3c441c393722ccc0e147d592f6208a3e9c7df0fd213043f147c9891e14a4022895b00351f0e4e189b88f7f060447547b78c160d642ce479b87ba0d64199429f88b215240c0811e84bb0f6c20740a58e7e1b5c2bd85d70e6a0e4417f838106fe023405285630ad21ec43d4825d0af626942ed82090bae13c40fb85b7122a150c5268187143d02962e085c5053e02940af47998af624521d6c335066203741d647978f2229623cac8350f111e4e1c68384818b0d4c062885e8f23009406e878f918622821d6ca5900d60c4c00283ad049500de18a8051006e0014129c85f11c20cd2127c05d0b020cfc49041a986c618320aac4dd09c9042e1278253105d03063768a0d0206042c39d841d12ce23ec0aa81a9040a1b14319822b01811e2e16782db082d1e1e20e84b91546242a3c1c9270f6907fe15381fe8eeb131c2648632837b236c0de4767883a1ea2392c7a30f5a160430a841d05791c7e24484568e3b2034468877c8db71eb420f86da8e0313e44e746a194621eb21dfc3bf0d411b6e3c482250ee11b560d086d48db30bac3d446d58b0225ba192c7f10fda0c943bc46c38eae01743d146a98de21aa224bc49711c51aee3d486b989961eca354c72f14ed19fe49c873f0df205c221ac73b168510862b381ae84af108412b42bf85da12c415f852c84eb10d4045423d847a09d2275c5ab09d519d619287a886f31bbc1bc4673943a0c52335c5690f9d193e3d6864189e61eaa318c7ab0eae1e8c31087a08c5f068431044338f5e1eb43d587a708661e8a314c49910f113ae275808a8c4309542be8117039e017451184488c2f09a42c5460d8c121672073c1dd01cd17f647880288bef12dc4ea45a585ae0b6c22b459b89961ea20c0c18102fa1162201c403080e16720c3c183030e11621ffc3ff080216722cac267147d164e4f18804831b162c45a818d08b1163e3db87bb0f86118c3e0458d833a1dea0c5c45d08ae) (ReplayFast.packedGroup 6 0x93403b83cf0ae61c9c02f88390d8e18640de8327078a2a3a03bc34101461e8201ec08f05fe014435e802d03a215d41e3809303ca16dc2d687ad0f6600f43a58933130e21942a1817909e2141c31f80950d8a1cb43b384250e3e1874126805f014601dc2b940958346069430e8295012900f601681d1114e00f2049c3c70ba2023c17f802d03a215d43c489a513921d2c34788a70f8629dc1e7844308c20d043d584fd0f42028c2888766811f00b40e885630aca1ecc3d485ad0b4e05543eb87b50f4224cc1a0888312750146016874900a2158c3d985ad0b56169c3eb87a512661ed2028c02d03a21ca401eca77079e11841a087a111c604ec3d4402d83a215d429d8771033a159c01687b50be2274c2d685a90b561e243eb87ad0f4a00f43d4841d00a21e8c17f83c70d8a1a343a487c30bba043c27885010f56117c22c824d09221b5403bc3410f41014601689d312be17c402885e9075228d4025827c807b00b44e9895f0be217a426e83a90b9d00b6028853b0ee2159c0ce85e903a215d42c185b10b4e16cc2d787a50f66297459387890f5a2cbc03b87a305fe00b41f083df0bca00f43d582a70db61ca434081ad007e023c3d4809308e21e8c1ea8341048e1e82049c43f09c2253a047c5750ee2159c36d87390f5a107c0ce8429098211940ba8845036900f63b885670aea00f43d4841d0cb60e8a01ec02909121c7c3df843d05ee2c1a016c5b10f4a07442f4853b0ee201442d387b30b06297459385b30f1216bc3d68b2f00ee1e8c17f8567033a15d410c80930bce082401687ab007a10743d484890e3e0634075836d011b2c1c21e403d8b661e242d387b3033a089436286810d1a26e40878a4d0e2a1ea2016c5e90a761dc40ce856700a2160c2d38a5d164e16bc3d681d10b621e943d985b30f122cbc03b87a30432024c2f38209011e0bfc2ba841f054e1b6c0ff85610d1a1b2437b8681021e03d434e81cd035a2b4c0f6802d00c200fc046813301f600f40048221109a09642c38874812716c43d282ff09e2144c28d87ab0052107c075836d0f4211bc0f1408f8b06169c52e85e90b6608642d887a503a214ec3b880510f662c9c3c485af0f5a2cbc03b87a305fe159c0ce857500a6023c289851b0f5600a415380eb0d920db422287a0811f014c2d887a503a217a429d877100a2169c3d9858314ba2c9c2d987890b5e1eb459780770f460bfc2b3819d0aea179c1048a07039a062434682a70d8a1eac20e8a4d0f5101de2b3819d0aea0d6c1ed833300a6019c4dd85e704120734346873b0d061a64396815115a607b4049808f01e6054c30e89c70eea0e542e440518a761dc42f481d10b061d5c03b85a70b6616bc52e8b270f5a03c43d080e107b622241a7821906620144289817b091211543d481090261014613588c3000a01420bdc5b30a2611642f38189140d03863ab80f10f420d3403b85b30f12160c2d38a5d0b621e942d7853b0ee2159c0ce85e903a215d43d1817b00ba0bfc07087a90f561224289845908ae043c126891b038103c603b85b30f12160c2d38b2714ba16bc3ab853b0ee2159c2f481d106c203c40bd84970f5103c617b825c80ef1d5c29d87710bd21ed42f8895f13a616b42d587d70f4a072c3d1807706720d343d083a9146a0bdc074c657044501de29d87710eae1ed44e9895f0be216b43eb85ab0f4a072c3d185a90f5a1e240e8857503b20f04029807706ae0ccc19a83b3049a098c3d585010bba1d2c37c8345120d01de3d0875703a2274c4af85f10b5a1e243da853b0ee206743eb85ab0f4a072c3d181d90782015c2ba87c3106216a43d685f30ace121c1ea87290e621a0c396865309aa0f5c078861d0cc203a451a803f00ed0f5e207877083b31d5c3b886950e660f5c1a287a103b211ec3d5865f0f51103e210803f14690d1617b835708c211c400686450f55072e1a2805d0396244c49e42898512103a12ec3db0a9a097420b8023051105ee2d887a50f460bfc1a281a10f5a15d420e85450e56082436283b30bce1ca4289817b0f55153617b85b306ae0f6c10c85498666105c06880288a8b1e8c17f87248263121c005834d149a117c3d4824d0aca10741ea87290e5e1bb431386b7085a254c098453b8b0629e21b2c04d06ca1232205c7070f4d06ee29c858313521ecc3d5846f0f6a15d43518727110220e40dd8b1109be176c49985b70f4e0ecc3d1878906b6192c1e041bb8f5611bc3da87b30d461c9c440872f0df6160c4d487d70b6e1eb42a18901077206ec20587a68a731eac237875703a214ec29c87a48a771ed42c185b50b5616e43d989a90fae2cf435145398b0614e43d685b70b521e243eb87b3135206842b18b388a7311bc3da834d0a0214e43d985630d46255439787270f4e1bec440890110b206ec205c46f0d461ca42b18501083e15d420587a3054e0d3c168453988de1ed42d687890733277442783988a671ed42d887a48a2f0bfc1a887a289fb1e243da855d0aae26944e187ef0e9505e62eb81790bb502b617685fb072202b2271c1a70c060d6445d440b85fe078a148c3c712860aaa145c4990dce091c314871b0516102c14844b186b21832250c2b5062111f64ad84e688b70d4c131849312c20a1e4db8286886b17ec2b484cb13290f963de84b90f810e8e23e802081fb002c07e43998aea))))) (q (q (q (ReplayFast.packedGroup 6 0xf43d1802d03a215d402287b30b5216b42d387ad0f121f5c3da81a100a21e8403480730f562c44153874880e727c4131849109e21174087853c80d315940aa87a880a301143d985ad0f12169c3da85a90f5a01443d5846f0731014602287b30b5a1e242d387b5005a074402884f1106a1d2c453806880a301143d9802d03a20144034c487127629dc4a583470ace1d5c032c7a706ca1dc2028c0450f6616b43c481a10b4e1ed43eb85a90f5a00f43d1852b005a07442ba872f0e4e1adc44088390f2a03244d28409058a137c3e183c10a120ecc12687a7021e014c199835b08b20ce43ab846101f90116295802d03a215d42de8563008a1eb42d785b70f6a1e243eb81a100a21e840dd808f088214443e1810f149a1ea423d8a770e4e044c44080c90a1d014602287ad007a1e8c02886590f55014602287ad0b6e1e240d085af0fae158c0168b38808b158c01e802d03a20194022873f114e29dc02884870f41014623080510f450196251856306e600f43d1802d03a20e341c887a7069e0c4411b80650f422814122823f0f520a6c26080690f5603c435483e280d321cc4b08491014e0b9a032c4a30b7a0dcc01e87a3071a0e443d383f300ca16ec1a78311046e158c01681d1037601a43d4841d08f613044258a7680d300f43d183f3069e122446f806905ce0f7419a8029031a17f40c38a81007207da034c489007a1e8c1a783f3007e00b4199806300a601cc3ab4065869e181444483db0826034403c40458ac600d401681d10aea259c2e285c10f5212dc26484c7008a1ed42d98789034213943d0848714ee1ca435e86c50e5a109425489c70705011625b804509ca1e82022c5d10b7a00d401e87a3005a07442ba81bb0912011419c834d0eae018c1d9806901fd018e46f83310666019403385fd150101160e885bd0ba206ec24484c70992158c01a803d0f4600b42ba83cf0e4e1cc444088390dca011403187a7069e01a41d983c907960ccc029807710ae0854416861b013e14a400d407789e21754484845880d31c9c44087290d7a1292031c3b9134605e40544035807a1e8c01681d10aea154c01a87890b6616dc2d685b90f6a1eb43d987a500ee1e840318339069e0f3c3d387290e4e1cc41dc83910e76220437289950b8a05e44d1806880c7074401a87890b5a16e43d285b3007a1ed42db87ad0f6601dc3d0848700c501a626480a880c700f43d181d1005a154c2ad80350f1216cc3da85b70f5a16b43d985b90f4a0c1418380770f4206ec049806906660ecc19a824d0abe14ac2ba8a770c4a1ca4397872709e2141c28486ed0e761adc440883908b2032408782170c6a18fc0e0869f0d4e1afc328822b00c60d3404a87a901c217dc2e040e187220e54178823c812b283447d89670206056c0578206812711842448a770f521ca426086ed0e76170421688ff072e041a034c1d1006a1e242d685b90f4a16cc01e87b50b6e1eb43d980770f4206ec3d1802d11be0b9c198848700a6157c2a9857514ee1c9c4408839019207e40e0810f08b213c428a862500d20f24540863f01de08aa03bc7a30a2e01dc3d5883310e612442d282e680ef140407882d0806b157c2a9803d0f4600b40e88575006a1ed42d885a70b5e1e943d980770f42024c3d580e101e229dc39487270e7620e407587a7111224dc04a40f188c2119447187a881d70e444ca8b45096e1392070c03d0f4600d43da80770f4216c43d285170b5e1eb42d387b30aa600b40e885e50a32146c2ef8331066600a42a6826100ce01a43d3875700120d2c07783cf04561ca439d899507361dd2049c51313e101de01a87b50b5e1eb42d387b30b621e942a9803d0f4600b40e880770412083410580930f56144c04a87a7068e0e441e787290e621cec3728995073621f426484c70152186c1db8a8e812b18141ed85e6812701dc10480350f6a156c2a9803d0f4600b40e8857508de29dc39786fb012618141a783db066224342f3409383a2154c016846f14ee1cc4372872f0df61ca439d80770416083401a87b50b5e1eb42d387b30b621e942ad87a7068e0e444ca839b10fa132426380a904e2112203bc553006a1ed42d387b3011e16c43d285af0f5a157c01e87a3005a07442ba89b9037e01dc02987ab111211bc08c87a714ee08ac1c8872904ea1cec10087751329023e01681d10d2a1ccc2438a7680ef00d43da85130b621e942d787ad0b4e1ecc2af8553007a1e8c01681d10aea26e40df810f00a61164526888908c21ea43d38a7711320c0201ac55f007a1e8c01681d10aea174410780770e5e1c9c35b8881107220d439a82c50f860f0406484f102ee0ecc0878053006a26fc31f8337066601bc1268339011e1e84049845908c20444005861d044e09da049c5d10a71023e28b89f10f4a16d458840778aa600f43d1802d03a229dc23084870f42014647187a908ca1eac419887311be0b9a01ec02d03a200f43d285b10b5616e43da87b30f12158c02880770e4e0f3c18e831b100d01de44088390e6a0c841e04051807a1e942dc8789034216ac3d985630b621f5c2da87ad0f6a014401681d10aea0b1c36287ab083a1ea42448077079e1c9c4408839106a13c40de403d80a200b40e8857505fe023c01e87b50b4e16cc2d787b30f121eb40d086c50e5a0a9c20e84250f561ea428984890e3e) (q (ReplayFast.packedGroup 6 0x121c1a6800b025e250413c42c584ca099c17940d7858a035c00142c58076035c00242c18c12252215ec1df03f50a6e36e824e8283059c52b85bb028203ea148c363070a01141118289855a097208cc4bb02310a1e1b788d684ff0934227427d892a21c213ac0c5062909ce1da893507d9098e17d8025059a21a20a2c35d001a27a448f849304c605142038a3e84e30f0c508426d85de10e20e2c73f0e721a3c440883511160712130c04b09ce10e212ec2fb05960f6419840c18ada030212cc579052107462b681d084230c6410842578af614f2122c57d04ad05d60d0817481eb15fc07a423f883e09fa11ec57f108d02762c083be80731fac136400980720022015c02b00110016002809c8007000c04e406b800601aa036c00300d908ee338822787221eca0aacaf515e61ed416187ab0ee206740e48154844b240c3d042218932238a10bc04b11a5084652f864d0652129c02e8758840f073c3ab4201878e1e8a0ffc4110b321052077c6cb01dd07b6411879d0fb2054c3b541e9904615ec58f41938422064c4cb41e380a628820ecc25505fe04ae2bf841f054e1492054c391015103de0ce841b0392119c07b411588ce045c337868d0dee1d2409580c9022a0b0404c41d591c602320e8c19d021227ba0e6c36910f501ee249807a8397168c2d585b10b4206641ce40ff86ce03fa0dfcb050ad20bd20dec66b0fb106ee1fb8907076606d612688a080f701ec45b418b84d2062a0d8c26508ad06261b3865482f31dc40ce8178824706240914187892a25fa0bcc6790f5905ce03f8a6482db1a5c40640f1830a1eca05cc0b90f160b3c14440d38172034c53240ed8eae07543b840b994ca02e40764087852629ea016c179093600b40078086805b05e424787ab02f2126c3d085a70b5a05e424781b10b5223e40b9849b08c206d401685550c6100b647c8af3005a1f6c3cf862f0ed900b608b88f902da073c01682550f1a083c078402d91f2112437b86fd030e19a44c0802c836b05e424781b10c0e16a447c85a715e616b424d83530b4206d43eb81c7049a06ec08b89b90f1105ce0bc849b001e06f4043c1bf010e05ca0dfc607124605ca0dec60702f2126c24781b108c216b42d5818d0f4616a42d383530b42071c0da824d0f561f5c2af855b037a0c2c4bb41bd8fae157c2ac855b108e06ee34886fb089106d61988335075a037452c8314831b157c2ad82ff0f721d7431087e0830f23e4362417383621ea40bc848f0f5605e424785a715e605cc3b8811703921f0c2d6878882e71dc40bc846109361e842b686910df6189c34686ed0836045c2248109039204b4139817282f70bfc3d241798b56169c303859d06a60d8c3e58369067216b43d287a30f6a1e2417f81530ead05d6107861482db1d543ad87650eb21d8c0d0850103c5056e4fe877a82b31f441e387e080f70d74249826300f60b6c03440b994ca005c05c8a4482ab045c29e415380ba073c4878913078105461ac8106828b0a1c198403180621e9a09dc44b0f5504d62a884bf026a12ca098c4e90871046623187450985041e301859c820716f430840ff8b46168424d8610811b0b64046845c81fb114c21c40f583920674435868b108d03ce42784c481e3068415e89b881df0c9c19583b50e4503ae13385a5114100ce01983ec81c31c4c1fa40a98bde0ee452140a787221a944ca40958f6a024e2d787ac811f00a408e81450a3e063a03cc11d1362116203bc26500e70cc41ec806880e304fc0fb4069866a0b9c198406594ae22aa028c02907ba0ccc0688410808b013c1d58312807b00a408f87cc806b116416c8526805b06843c6401383a200b401a87af008a1e8400987890b6e16b42dc87ad0f661e9425d856300a224e44ca803d071a1e9c3d4836100e210ba028c0130f1216b43d985630b721e942db87ad0b661ed402287a1006a1ebc01681d10aea1cfc39c88a7110211a448a89430f560ecc1dc840b0f4500f63d984bb127226541c6832f0f4d004e01a87af005a074400985630f66169c3da803d00a2120c2c840518ac61ecc2d587a50b4e1ed402287a10aca1ea417c87a7077216a40168585014614fa009c0350f5e00b40e880130f66169c3da803d07f1004e01a87af005a07441fc81a1008a1e8401a87af005a15d4394803d0dda1cec3da84cf0b6216bc3d287ad02c21cb41c68391072e0e543d3801306c21aac502823b08ea1ea2022c0350f5e00b40e88575090201143da85b10b4e16cc2d787a50f661e243d68563011e068425d8a770e521cbc39d8947099e05841198995071a0e5c1ca87a71312186c3ab806509ee13e40284065834214b429782e302da0146547870b1059011601a87af090200b40e88575008a1ca43978727007a1cec4a388810f1216dc2d685b90f5a249c48a87b30f4a12ec25e852f07920f2c2b184ff0b82170c0ac8a7e808b12044c186a3129616442b387b30eae0d1c032403d841e00d43d7802d0aea1c9c44088c70f5a16a42da87b3099a1e9201ac02d03a215d401e87a3006a01143d285b10b6a16ac2dc87b50f5a1ecc3c487d70ac6068416387ab00e61e8404787c3021e01443ca84f108b22934230869b0f5101462ba81d1005a00f43d180450f4a16c42dc87d70f6a1e240d085b50f5a16ac3d980350ac60b1c3d580730f4207a43a54045806a) (ReplayFast.packedGroup 6 0x5c20083a70756217c45080430dd20c5200bc385011608bc1f98047009a092c00b8a2b117a01e403a802b053a23a43da80ed10be0ecc1ac88b10c1217a403983f3007e0e1411b81e50b6e0102039c0730f11022e02383f306b228fc19a83dd14b1010657388af0082200c40d88150af61e1a020c07501161dec2c687df0ffa164c020857b040a175c3a587490d0a1cb408281ae8117053437986f10d121d042e08afb015e022c0ad8780811704240ce81ae80f30d642d0804d008e077a026c04706b201d4026830905220e9c52b83a9093e01dc44e826508aa0c54586873d028101de1ac8a3f066a0f74038ca590712092c18a404d86b2011c0268a3f066a0f742008a5907e501363048075009a03c43da404d86b2013403b826700e20e141f9824b161a0ab4028c07900a101c61ac80770c1217a4022804700ea0e341cf8401074e295c42f824b00a6035c18a8b0d14b6087403887890f6a1ea43d98569038a0a12026c359008e013420283150622059c1ac804510be035c52d821d093e295c304807504ca1154586807102810136304804700ea22741178019074e0ab415a83f301162c3402683d907ba09ac22a819b0286086c04785ba809b0d64022885f047218da023c359008e235c0ee83a114062a0c026840d08020e9c04b889d114101fe3d5867f0f59011e1ac80470c1216843048359146a0ea4040841905120e12023c00500ea2bd402387890f6a01ce45780730ee1011e03a8af5008e00141ac84610f5e1ecc04287a90f421dc426581c90b6e01fa042c0750f6901fe2bd8771124e1eb4084819d00fd011e25887b300ea0d6400284b10b461ebc02387a9038e1ed447487a10ee215ec35d8af5033a16dc08489270f5a01fe0528a0d02de081437586ed11021c3c26d89150a5a12f410a82ba808f071c57a88af0f5e1e240f087d703d2011c11984cb100a1dec039c57b0e8d011e39d84db0f6900163d78359000a1674042807300ee099c17b804708020ccc03380890461011e1ac85a300ee01cc133897500fe011c1ee808980f200a203fc359066601fc0ff4085896201d405c85b9065a1ecc57a87710ad616dc3da87ab0f4a1eb40b8853f02f21bdc1ba8a0a800b0d6400780050c12165c0428053011102ee0b181f6811301d43da807508c2122c3b88af308520b0c3f38117039206740e081070d220ecc37d827f147d02160448332800b122c1ac800f0b42034c45883330f360cd41ec88c304d600a40958005010229b2002c48b00ea021420c80bb000a0ea452b80b9027a055410481f6817302e43c4412b85f60ac421f40d386b2168403f80d30766299420b82cb147d034e3b8807506b2122c02985a100fa034c2d681c7033a1ed4083caf515e625643a5868f0e320702069c0750f1228d405ccaf315ea1ed416987b280eb180c1b1807504fa041c2d08499017204ac447807f01a504ae09587890b5e01d430180b906c609f43d78287020e10a42d887e70ee205cc2b583008257024c3d180750c0602e41438363020e126421485b10b5a1f9c3d087a50f661dc42b5819d03b1034e1ed83310ae22992061c70306f60a8205cc5af00ea0d8c08384990c0621ec13e80c307b616cc06982a90171030e301836300ea21ec3d5807506c6041c24c860310f609f42d887a10f4a1e8c58a875704aa0bfc31686fc80eb0d8c30185b10f5208640618151025616242d081d10b5e16cc3f585210f120c043fa8569038e06843d287a30eae0bfc02e85810f420d0c00580750ccd0746095858902a2030c3d485b306161eaa0a8c0c30f520d8c30185b30b4e255c32a81d10f65030e1ed83630666030c0a884930c060d8c10c82f90b420f6c18d8a3f0502105c03f829e863716bc15440c38c060d8c10c815105f20f6c18d85230a42223c06180288637180c1b1821902a2127c17cc3db0a36146429b854884330d8c30185b30256162417c831b07b6179c51f80d304320ccc3f5838a86370be4095860306c616242d987890f5216c418587ab0b5e1fac06983b30f421e943ab87a30f5a0d0c17f841d0e5615a4180430b8f120684220841b0c610be609587a90c0616cc1b1810712ae124c2c482f903a20c062d387b285f3180c1b183db0bce28fc199828101b60a7a0e8c5b10ad21e243d587af0b5e05ce3d287a30f5a0bfc598412b82e61eac095877081a7179c56a80d282571ea42b682f90c060d8c2d081c7020e07440b985b3093e077c185830107b60cc42d7824d0f4204ac3d6430b8b62180c2d987a506c6168417f87a307b6223c198821900fa230c18a43018836127c01687b314be15b43c4865d0d021c5217cc5a706c6041c24d86030b42071c0e881730f521ebc3b885b30f121ae43d981fd0da61eaa0e8c5b303c105ce0e887710f46180c4a4836311ea168444783db0b2a05cc27141d183a207243b841d18ee2169c2c085b30f1216bc3d483630b62041c47a846105f22b9c17f87f503a10be63f487e50ade1f8a17bc8f305f5056e3b785b708f2132c29584290ba227cc0ad82e30c3e1c3c18f42f58ba21dc4179c98d0e8d0bc61c882ff014e12b426c42e78cee19f2171c5690dda1cec21585c1046e1e4a045c08b02cd0b6e2bb819d021203dc08a42d9913e1a42168c467033a04240d586870d021bec41c84c50ba608f2167c36911650b360ef89ca858f))) (q (ReplayFast.packedGroup 6 0x153c456812d00b2015c337866d10ce20e422484c5023612bc321810a84f31ef42b6877283eb07d43f342778efe15b43fe426f8bea175a0f6cb0d062506f63da81bd0aa61e2413785690ed61f1c55a834303d909be3b087bd154205520bbc34300ba1e9c3d2890302ee2482017caf500ea00ba11dc7f90f6508e63b8856b0f6508ce3fb856b0ef108be3f4856b0eed08a601380230c2d089e2b58770843b206c2b5878084371e042b681d884331ddc2b687de81c30bb40708902842b1fb42b68778840b17d44c241fd8f5207d62b6877082ef251c366408381161ec40bb8461035200b40fa8083001a02bc0ff408382ee11840d4802d03ea1ebc46781fd06d200b412380af01060c52042c085015d07d60bb81f501161ec2100c47908ce20220fac02d0db105de3d981770ff1031e13280c682ef05dc1e687b282ef05dc0fa81ff8f5e07f624287a083eb1ecc2b5877112b606da0bbc46111c5046e2aa85510a9e05dc08d844a83e7271c0f9414988fa10fa02dc39f00b60b2414c405b873e016a06fc4310b81036e133826503722c3402780db14fa10f421f802308aa0bbc07d81f50291036e586830d14fa036c06f833283d708c419941e987221e9a0edc19d0ee1055e1e387b903a21d7204cc1570131074623981d083b31ffc016880283a3095408b805d0686073c4c082e90da215743574039807207163d380e50f4506de24a885c835b295c1f940cb8f561ea406587ac834b288c22641a38b3617020cfc3e71509049e0ef812682f715fc11e8117071d02e60d1817b06c61a0c39d81fd0ad602e43d78a270b8a132c1c687a9033e071c0fd87ab0aee1d1a0cfc0b903fa15ac0cf81a7035a00fc4ba82f4834705ec0d1819b0f51068e34181c90e29066e1b1827c82f71e9c2b585ef0af600020bcc30f036d02fe05f828482e7175c0b7c2010f49023e3d582c3011d058624c860912a104c621a83790e7d04ae05b802d166d01f603e80c4824b07ec3e481de8207037452c816480e30d4c450833501ba01c207bc0f70ded03f63058956819f009c01183ee814f245c11e40978c2218a2042c499048e225c0418a6c8083249c04280408127249c0208075025606a4411404180221e8c04b80cf0f4e249c57c87af012e010409887a50f5a17ec2de826f08820bfc0c480a30206024c3d487570ad20cfc0534097825601043d9878306ce0572020c0110f46010427887af02621e0c2d3802f0b62025a053c3b50b02265417880a70e7e06940d186cb04520c9a04bc7ad0f4a1e9c3d087b3029a039419d86710b021b8436f86cb0e760c9c4b3824d046a1ea2026c757053608ea020c0110f0616c40bd87a2802304ac44b8041026204ac27881250612058403a802f0b6201343d787ad09ee13e40ef87570f661e9c3d08097090a004204bc7a1090a025a020c161009a04c409584f10362249c4118af502c60d6418488b7002e08d422c80eb05ee05bc42f81730cc601040dc80fc80830c540dc804082e72964068843d061e07fa0b7c401151a0fcc08e8b0d03bd058e308830882c3249c0a8404d8256249c1af804d02ba1ed2026c927009a1ed20a1c61110f501362788131024a07743d6812b03621ebc2d880750f4e050c11a845904ce01340338769046105762ff859c82b7077c44b4051861e0144586412b924e04aa0aac34302a504ae09581518b4e1ed2095c12b15f2192409585b1124e205a0a0c343127904ae09580750f0504ae3d68131091604ac3d781410f4e050e0a1814d844e1e920a1c7a90f661e843b8841d11450506098848b0256118427b84f90f4e00bc3d98011854611043d487a50f4210d4176873f0e86218c35a86e50eae19c43ee801107761ab2098c64f0f5d04ae3d787ad09261902086c0b914b903f61a985bd021a03f450088bd062504361a9810d048e0af4062410d86a60ccc1888721021a0ffc1d882b7087504361a9848b093200da07ec38d12c61dc42b587ad0f5e1bd421481710fcd022e2b185650ace1ecc3d4808b0ee103961da83bd0a6502e62de8af500ea2a6a057c24709320d9c1fd40398f5616c43da857700721d2c3478863040e045c3e185b90f1100e62d587ab0b621ed42bb80af017217a459588a9021a0f4c01c40d384aa0d0c4da40b98b6a150a057c7b512b20b0c57a85dd0b5a1f5a049c7a90f661ebc2d887a5086a1cfc37780e70f520bac3d987710042024a04bc5e90f4e0d2403787b3012e1ec4309860f0ac6076c0ae84890b62144c394872f0f4a293438f873b0c4e1adc1c8810f049a170425b82c6812f1ecc3d3848b015e289404b40af8bd21e9c1a4800b0f6609bc3d7861105da16c43d280af09e214742f187ad0976089438887170d6a1b9413c823b049a22843d140af8f661e9c2d887a507221ebc1768349001608d412682790d661adc35a873b0d7a1c0c37187110fba0ff41dd80e50b5e16cc3d6878902c212ec16f87010aa2154c2e38087070607ac25a4097891617a41a4800b0f921dc42b58097049a09dc359873b087212dc11989950f1202962dc87a4812f122c38f845d0a6a03f2047c1a1022e095a045c07308fa10fc0dc804f0492006c2e781310366165c00987b080e701cc0dc4079848610fa039c3af09ce0c3c21f404d86be21ec2f083328087213c11e404180d6009415e88c2802f011c1ac804d00f2) (q (ReplayFast.packedGroup 6 0x6740e481ab0da60b4434184d3022901860af85c4806b0e1401a897480af0d4c1c28721076101560e7823c8057073c0ba89170251008e04587b1005600b43d7802b0b521eb401585a7004608842d485ad0f121ed402b812b005a16ac0fe88630082020c2a9854f0eae1e943d487a7052a0a3c25c83b900aa064c2eb84f504261d240ca80bd010d015e1b3822103fa218c1d481a900ae0a0c188405589721ed42a9854f02561e9c2ec819307721d243a6875109ea1af43818947032a08b442d852d0c660b9409b861d01c6024402a80cc80af18241d48045044500ae01182210475008e01587b50b4e008c11c405189760382011c02300561ed403a805106d2169c2d883390f4208ec2d780830aaa15443d381c50c6205343e4848b0872010401787af096e0382028c0230f461e8401587b50b4e01d443185b10b5e08ec0c387af005e0104041854f0f6601443af87f1097605da028c863004615542a88631067600ac3da85a710c616c42d7823b030e1ebc01780410106154c2a7848b10f610e42ef84b708ae240c12680ef0e2100ae2e880230a9e00ac0288057005a16a42d58041166e218c0b9874b0df2015c016802b0b521ebc08d81fd06d221ec24585cd00bb0984189405784fe00aa028c02b04fe013e1b4802d07521824246831111b20204545883e8057008c3d180510046153c3ab804f005600b42d485ad00ae01043c487bb0f72083c1b18609078e16842ee81c70e961a3c0ba402b809e1d5c2e880230a9e08e4015807300ba1d2c0b980610b6e1f5c04a856914e5017602e86cb0f4205043d2409580ba17442dd87a906c601142e885550aa6153c0cd826d040e122c083815702b1013e3ab80510b5616d42dc802b012a013c3fb40958f1201843ca874b0d1e081c0ba406186c61744020819b11ea06fa02bc54f005a16a42d585ad00821e2410780570ebe1d943ae83630c120a4c14a83c70b4217740e3874b0d1e0f040e1806100be0444089882e80af16b43c485ab0686154c3d283c702a5014602883bd07e2008c2a980570eb20cfc48786cb0e96025401685a90b1d025602b805107e2013c3e3405780a20fc4011805700e7013c3d9405786760ef42a9854f005a16a42d585ad00821e2410785dd0e961d243a786cb0e061b94487809d093a1ebc3ae828f05da17d409a80ab1379014601187a2809f008c11c802b0ad21e9c3d085550aa21ea402787c90c61013e3ab833b077a154c48787af0d9604643a582aa806f0584108833b0eb100ae2e887b30ad204ac2f483630b3a0e4c0174023810615441a9804f0206008c028821d053a22bc14d80ed00e600dc0628289046e090c0298a5900d625d4015838d012a1e2409985e90612007402b87b502da0f042f681d701e5015e11788af06a601d42d7823304b60a642fd809f051e0a543c2880d020a015a099c789001608740418551053e1ed403a85af046601041a482ed04f61acc358873b10ce131438e4095810616cc2dc85b70f6a08bc14c8293052a025434886fb162e27742b5877c812b15542a7883103f2070441681110c3101ce45781df062d01460118103009e0d4c04185550b7a16a42d585ad0b4e056c02087890f6a01442458017042a09e410d8277043203b4176820f0bea0a3c14a820504ae136c25f84ab02221a640f940518206008c1a98037018a0a2452c89750b9a22ea011c10300460144039847d029225d421c848b00690146027802f009e01443da80750b5e010404a87a70f5e1c6404185510a9e1e843d987ad0976240c38886f90275031e2a8854f0df604ea04ac10306a601443da8207009e16bc02080750046020c2aa854f10f6177c2f0894d10be043c02987a703821a444a387af0f66025425d822480e30d4c0a1405182061d5c2e880230206013c1a980510c2221ec18480710e420c4421f82b7076216e41c3801e80e30d4c00e80c5051229644ba8b3504b50146011804f06a60a3402280650032097403880c7091603ac21e8051037101c6027835300460114032801904ba040c0d981cf01061554038859701f60ccc06283b313b614fa07dc5d100a6041c1d982e080e310f40dc80358f2e0312018c73504be0f02011c1b30046169c11d40238476013c0818017038e1ed459b85a9008216b43c487d70f2a0a8c08787490e061d2c34785ab00e200c4133826506a60f04029833307d6008c01a8281161a03ec09987af0f5a216c14842a38aaa095a018c04f002e020c24f83090bd208ec2d485ab0b5a169c018428186a625d414083148207218c08181fc853f15442a787890f8a27ec3be84c5041e2822081c863009e1ebc02383530a9e08e42d485ad0b4e01043eb87b5025617643a586f9023621ec24585cd04c225d2027c02d009e08ea038c353066a01c40818330809f00b411c81b7009e2cd44ba429d8ed615ac3a9429b8f8e15ac3b94299902a15ac3bf42918106154c2a787570f421eb43d287a700160d241dc828f05da242c3a587490d6a1af438189a7045a04d431e42898f220312140c2b3113a01c213fc863047109f6127875682c30cfc108415189f60542021c04302e102f635e822c806302f459b87b50082153c08d86fb0e9a00c42eb411b8f5605c43d640af844a1eba042c3eb0f1d00360168161015e0214006410b80320aba02bc00b022e073c04185550aa2) (ReplayFast.packedGroup 6 0x29202fc2cf05990086010805100be00b445787b3012e170439f848f000a014445785b703be1dc43d48897033a1e9c09387a2804316dc028805f005a22bc3d980970b821cfc377848f000a0da44bf87b50af61eb43d487a70ee20ee40548021033a13c4178847f0f4627c43d04097800a017c01681e90f65017e2d685b90f4a025c00287b300a222bc02f85b70f4603bc2c082ff0e7e1dc40ce87670cc9025e02f85b70082001404b87a50b6216ac05e88e90f4e02dc376870f015d02de04b87a50b6200142db85ab017a014445787b300be010430880b706121c3c275873b0f5e0e141c681a2812f16cc04b40b78f4e23a411281f10f0200843ff409780f61ed42bd805f0b6e0104002805111d21e9c1dc85d7012e1eba02fc0050b662cda002c5b90f4a01d43da857b0b6e1fac02085ad009e0d8c02880b70146122c0fd802f038e077c00287af011a05cc064810f0e960e341ca83970d0a1a3c189803f0f460bfc3b8819d0ad628840d786650f5a017c2118104816f030c05b84610b7201d43da857b0b6e1fac02085ad009e0fc4028802f02e61dc43d687a901821d2205bc5b900ea1ed42bd85b70fd601041b180510b3a17a40b987af0e961bbc3b880898cea1eb2028c5b70b5a1ecc04480510149022625b8945086101461b9805100ea1ed42bd8863040e16b43f5802f0b6e01041b187b3034e079405d89150e961d24347873b0d7a03a4079838d072a0e5c04480b7019e122c50084390572043c21e811b0492155427785c3029e187a067c5b70b5a01443f5802f00ea1ed42bd80bb122a1d344a387b300821d2435e80f3072e0e5439d81a703ca1eb43d480db11f5022606780510fd60d8c03a88630b6e280424581ed0b4a02240c540f381e6290a067c05100ea1fac00b80cf114a16dc16a8363026203644c88312826301441b181f7012a0c4422c845f0f9a2c2a074c5b70b5a01443f5802f00ea1ed42bd80bb122a1d344a387490e7601041b187b3034e079414587f901d2170c1ca839701b71ebc36c831f0c3d02ee02880750f6a11041d983c710661e8c05bc0510fd60d8c431885f1142005c02285310916019406d80bb087101c61dc80f504a101463d380a50b5a16cc3d980b7009218440c487b50af6218c2db83b900a224540388749086203d2028c3910b6e01040e281ff0f421eb43d7875706920142056c7a90f421e9c3d7856908ee02b2094c3f505da1e82093c6cb024d03b639f868f01da26340ed811a824f0bfc1278665083a1d9208ec1cd03be167a08dc6c30381045615b84a0822706143da41118f6604360008770820f0d4c0b240b58f6600b410081d908da1fea059c0b3016a25d207ac73b0d7a03d200ec467003903d61c8899501e7154c011837e81df26543d340c98f5a1e8c4c68771078e15ac4ce401d85c60072061c7eb00f6005a04bc74d128e1d2c37782250649020e1a8833c8003020c1b3801109361eac47187a9110a119c0004083812e01cc3da85bd016e1e843d5808306a61e8c12a8a5f038a0da43ab83390ad6034c3ab87ab034e1b4436586950e9623042eb80ed033a03244cf8245088e2134181896e812f020c1a98073038a0da43d080110f4e069c3008097024e1ea2041c011010618040c385a10f52071c08485af01961bcc34487150b661e2204bc7ab0b621e943d182ff04aa0cec14b40838f561e842398000803b1bdc3a481ba800301cc2de80b70ad61eac3da857700021e242db87ab022e07243da857700e616f405b87ad0a7e27741d981c50dfe0ccc34a81e2802301cc3d3801d0f6a16c43d280110f520424079401180e61eac2de810d0f5e00743da85b10f4a1e9c0a680110f4e0d9c1a987a1038a00cc3d140118b7a01cc3d3801d0f6a16c40a687a50f5e04343d58011038a1e8c01982210f41004600e87b500e61e9c2b580830b621e943d787ab048e1e8423585af0f5a004407740838b6216f41888057056e10fa00ec7af0b7a04343d580730f4e15ac2e8857701e2184404b87a102fa1e8c1a9830900021e240ce801d06220e342db807e803b16f4078801d010501ce03a87b50f560d8c0e480c30a56066c07e87a90a9601cc10182db0b7e03d42e9809c81871eac0ce80750f6a15dc1b1856b15d21d1c3c485b901071e942db87ad05861ebc57487ab01860f1c04187a2818712ec2bb87f3084e290c06187488107107c2bb83b307960f2404183310df219941268451060a0c1c42641038f120bcc3da40f98afe068433782a70f5903de3d081ff01de1eb206fc5af0bf614ac1af819f01be148c2ce84590362178408e81ea81bf122c02080df09da17ec230848b08620892079c7af0f5204c43d540ef897602b2074c0411256037a070c3110f661674027802d046e169c2d487b5166e16ac3d287a70f421ebc3ab83b905da0d243cc84610e961ad44eb404f8f6600b430480e1009e0ea41b18311062603a4156826281c31ecc03a82c10c120dac2d081c7005a16b42d48789019b1f5c021c7ad0f5e1eac0d08042817b18444f440ab8836188a04fc45b12c2247c2498402813b106c07b84c481130c2420083d907ba022401a40958306287a045c60100ea123c28988df030203e2043c7110e7e232425e893915322682041c4bb0e0a1cfc15083770b8101263e487f9009102062bd87b480e715dc20d81090ad2)))) (q (q (ReplayFast.packedGroup 6 0xc02785bd00ea1ed43d080150f4a005c2a7856b0ee2218c3ab80190f46081c00540198aa6000c3c483c702a900563d78015001e0d8c03a87b5009e000c3c4819900321e8c4c68a670ee2218c022875704da00ac3d6401986c6059c124839f1402198c001804707a216d402d4017801e1e84001804f0b7a01d43da8373002e1e8c02382070af6002e00585ba802f000c3c48319078e0bfc17a886302aa1d5a00ac00f00ea1ed402780030f12005c47487af0f461e843d4856905ea218c3ab8343002a0f1c17f8152802b013c3d484cb0ad21e841f887a502ce08dc2da87ad00821cdc3778086801f013c2de80750f6a088400781c70e1203c2007c00f0366003c001878900ea1ed40ee87af002a1e8c3ab802b02ea1eb4347874b04b216d43d24015801e1c6c110804f0b7a01d43da809f01e1003e110804f0b7a01d400188af001e1dc40618102801f013c2de807500e6151a005c005009e16f403a87b506b2000c3c48017008e002c02280650032097413689db091603140d0803501f6165c0bc400b80061e2403a87b505a6013a002c60b112a1edc230819b14c61fac0018789009e01d43da83590342083c26d80050e760e341d3800b10c601dc12687ab00061e240d087a90eae106c08b82d900a9002e2de88af03a50026016857f00061e240958009038e081c44b8863092a2312004c12b06a600b43d980030f121ed410781a109b602e40048035071a1d5c29580030f12083c0d087a70f420d24239811700aa002c12b86910d26143428586270dca04b40978271013100161a98313070a01f401a40018b5e00041d9811700ea15fc3d183530b4e217c45087b300a609340028041065a113c37c87110f5e1e9c3d0897d0f59001608b857f00061e240d08601030e235447c854b034900062d7830100ea1e9c3d18001000a11cc3d0400180021d5c004c8630ee1001608b85b10f4a15fc001878900de073c00287a100161eb40048353022e16c43d280030f12003c02084f30a06061c31d863f0cf61ea421b85690cde03e4376822b0202032a007c0750b7a16c401a810b022e1e942bf80030f12068456886ff0c561a5409781c1047a0644029820910be005406283e7000e015c090814b056e063c03c851b003500260018789034205a4282820b07ce06d40bd40058342038c02c820d0122070434786388007003c0048003000a16dc3d187ad0f5600043d387b3005a1ebc0b886fb0e9a169c23187b4801f00240028073009d00263b888630eae00241b18771000a1eac00187a3001e01d43da8a5f0b6e045c2dc87a505fe0f1c0e884d10f42119c14587a8801f002403a87b5009e17b42f480050006297c2db87af0f461eb43d5877112ae107c14387a10eae18c42af81d0801300140018a5f0012003c3d187ab0ee204ac2d8888510c606343d081d10ead003e00181c5000a16dc3d187ab0ee2003c2d880390f6a218c3d085410eae1d2c36580d2801f1e9c00287ab0b6e1eb400187a3001200b43d981c503ca1e940a682ff001e1e841f6833b04e61b2439d86bd01ea0e041bf84c70142008c030400f805a1ecc3d380050f5616dc3d6800314be221424d87b50a0201c447184308013000c00285b7001e1ebc0e287ad0f561dc43d385ad0f6612ec219803902e21e9407a86f68007000c3d480210b6e000c004802d0f6610c42d987b5000a23e4012801d0f59009600287aa804300942f480030612118401087a8804b16cc3da80050b6e2c22010c009005a1ecc2b485b30f6a17a42db8003086214ac00288f903ca225445481c70f5a1eac00087a10ee2277408b89230dee1bfc3ab86ed0e0618ac005842d048212cc097810102d6065c1738138801f16b40174009801e16cc004401b886202b2004c003000a044a001c0030b5a218c01087b280070d4c0018a01071a090c18a8721000a16dc50d85ad0b6606dc3d985b90f6a01043d280091322296c1d989ab07d600a452b813d005e150c3a481f702fe1af425b80f28013000c12183530e420c5450d843d0b7216b450080090f36006a004c0250b72088439081b70b5a034406e80090037012c1d8400995e22992001c005001208840018863002a01ac01280dd04d6228200ac35304a5000e00480150e7a04fc0018005024607da00ac01506a6006c124804b822a10fa010c0050219005600485b90f4a16b43d980050b6608841a985b7002a1c84062828900d6012c18981ad071a04ac01084b7087212543d7823900fd00860028af30f6a16dc000832300e21de2004c00306a600142db8009117a291c04183150626008400a83a5075616cc0428027028e087c0fb4021801222f40dc8009117a00841a980050b5a1ecc12d803b80e61dc2010c009046222f41a981cb0372077a004c353000a217c19a82d7044209aa001c353000a000c004803b010609d2001c0b30b72035c00180d910bd001600284b7128a00142db8431001f16b43d940058b6e00142dc87a5001e01042d685b30f661ed4555857b00e21e9a007c5b30042028c007848b000a01441a980eb024a01a4162806307d6035410b885c80a30084245805100be10f412187a5005a1ecc2d980a3001e00140468229021e025408f843910ba14d411a8269004a292c0368097042e02c40fb40978f6a1b0411380ed01dd008600285b3025616cc3da857b0042) (q (ReplayFast.packedGroup 5 0xa1200fc01f0031005600281c50256005200ec01b10c6005c110801d001e16d4010c0030fae001409587b50f12068410380190f4a0ee43d580a71349007600285af0b5216d4095802b0f65006e2d48005004216bc00d801d00061e2400b8005112a071c2d780090f6a04ac3eb808e803b005c00285af0c2200242f485af003700140e2801710c600563da80030fae081c17e8014802f005c00d802d0b52010200dc01d002e006c24583090b9610e200dc017005a1ebc00b85a9002e006c2ff87b50bd200740168863028a00642d587a50772009438688810f31009647482250f5212e43d6401b803a005c016800310c6051447483530b7a006400287890b5616a43d280e10b4e0e343da812b077220d43a6874f128e1b9411281290f5a12e41f283490ec1005e00d87a30052122c012802f0f66001400b87b50c22248c103802b006208ec142838d09160e142da84ea8063000c3c4873f0e721a3c440803080571ed400180190f4a1ea41c883b90ad202fa00bc5b100521e942458025002e1ecc3fc80348053009400b87b3005216c43d2802b006b16bc3d78019008203da015c0170f4200940ff87af005e1ecc00c8551004616bc02087ad09760afa014c00502c5009600b87b3000a022c0958048802f039c00e89e9028a17a400b401d8f46006e002801b0b6204ac00b801d003616c43da8579063216d400285b102561ed400c85ab15ce0104308835503121d344748947015d007600d85b10f6a00643e485b5014616ac3d987af0f4204643d6401b90c600643d2801b004a007424580a309ae00bc3d7804d0f4100960028017004316bc095401f8d9609f200ec01b00061e94431801901ca0c6400285af0b521ed409587b30c220e440c481bd017d006e43185810032006c19f87568037000c00f801901ca1ea43d28789003a06242f4801700821d5c12786c90f5a1ebc381801a803b000c00c80e50f521e9417f8789003a00b411d87ad0eae1074395401d8f4a0bfc00c80e50039007e3d282ff003203943e480a3003b010400e890f0ead00763d2801901ca1b2c370874b0f5e09bc3da85a70f6600bc1c8812880370bfc20e896900461caa00cc0050f4d005e01680490f65003e442808b0011002e08b87ad0a02095a004c7ab063200140008008800b000c3c48075009e16f400285e9005e1fac0cd80fd06c601cc3d587a90f4216843b8841b038e07743eb81a1047a18c434880350df60e9c224824d00ed0016001878900ea1ed41b1800b0fd6182c2ce85a1038e003c0ee87d715e6001400a868f0e961cd41d9801f02dd0056001878903422592007c00b009e1fac01d400b801e) (ReplayFast.packedGroup 4 0x1dc400587af06ba1eac008846d0f6600343d48151013900563d180030f121ed4002812b001215e40fe83708017002c00a86010012017a00ac02d0f66000c3c48009000a04ac040822706e1003e1c683b906fd002e01687b3021a002643180170f56001400c80170036002c00787b3003a0024001878914be00542d887a507220714000818d003e00dc36b86c906fe008c3504015802e002c00e800900290076007801b002e00140018789003a18440108895038e0332010c01d002e005200ec0170f56003c00b800b0f6600642d887a5072200bc00080e50f4200cc3d7400f8b4e000c3c482070036005c01680cc8017088400b87ab0016003c3d2400b8036001400187890b6216ac3da812b01fe071c3eb81a10015003e1b98017001e00744428020803b008c00b801b11f2010400e8029098a11b404d401d80361bdc38187ad0f5e0a943d4400f822e15fc00187890342006c00b800f0fae1ea43d68885040201043d78a19003a12e437b8305060e1a64381896910b608fc1be81e703dd003e10380030f1206841b9801b002e08f434886fb00520094010800f008500a647c85bd005a024c05a84c4803b15fc05587a88037005c00d8863003a08842d48025803200143d981c5002a16c43d28885072200bc3d182ff003e1b5c39f837f0046))) (q (ReplayFast.packedGroup 3 0x1e3d580090882169c0884001801600243b8800d001e16c43d280010f6615ac01a4001801e00243b881c900021eac00587af06a6000c0f085ff02ba225443d85af03ea1f9c0ef80890212001c379803f110d003e0048771039200043d580030f120d4c0f0800b003200143da812b0fae15ec533874709b61ecc2a9802303fa07d435e887b0022056c02e800f0f49000600687a100161ebc0048319000a000c3c484410afe11ac00087b502560b0c41b874d06e2045c0634011801600142d885ab0c21001e1a9800d003200141898107062a0e34125800704ca0fa44508067070e00f401383eb01be0c02006c07b0012) (q (ReplayFast.packedGroup 2 0x4003801500061e2400387b5000226343eb80050256002c00480190ee21e8c46e81c90e96023c347848b145e043c0ea40078002002c0048019000a16c43d287af000e0034051848b023a17a42ff87b3038a0e4421c84b701ea1b7c3d086710f4500360018789001600243d780190ee21ea40e482dd0601) (ReplayFast.packedGroup 0 0x130f62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1873794 : (runProg 6 (evenMask 217) (s1873794,get4 s1873794 0) p1873794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h82 h84 h89 h91 h94 h96 h106 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u20 := (R (R (R Z4035 u32 32) u84 84) u96 96)
  have u27 := (R (R (R Z4064 u32 32) u91 91) u96 96)
  have good : Claims4 f s1873794 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4150,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1491,Z2464,Z3295⟩,⟨Z565,Z1831,Z2664,Z3563⟩,⟨(R u20 Z849 20),(R u57 Z2078 57),Z2817,Z3801⟩,⟨(R u71 Z1146 71),(R Z2299 u61 61),(R u57 (R u27 Z3015 27) 57),Z4059⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4166,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1640,(R u57 Z2502 57),Z3328⟩,⟨(R u6 Z635 6),(R u6 Z1918 6),(R Z2699 u84 84),Z3602⟩,⟨(R (R (R Z948 u67 67) u84 84) u91 91),Z2183,Z2849,Z3840⟩,⟨(R u57 (R u27 Z1229 27) 57),(R u106 Z2360 106),(R (R Z3101 u122 122) u123 123),(R (R Z4090 u32 32) u96 96)⟩⟩,⟨⟨Z424,(R u106 Z1724 106),Z2594,Z3386⟩,⟨(R u7 Z697 7),(R u7 Z1976 7),Z2758,Z3690⟩,⟨Z1037,Z2231,Z2903,Z3877⟩,⟨(R u27 Z1346 27),Z2390,(R Z3179 u61 61),Z4108⟩⟩,⟨⟨(R u27 Z493 27),Z1774,Z2647,Z3471⟩,⟨Z739,Z2016,Z2792,Z3760⟩,⟨(R u70 Z1086 70),(R u106 Z2260 106),(R (R u57 Z2929 57) u61 61),Z4025⟩,⟨(R (R (R Z1423 u84 84) u91 91) u96 96),Z2418,(R u125 Z3240 125),Z4134⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4154,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1534,Z2471,Z3302⟩,⟨Z578,Z1850,Z2674,Z3570⟩,⟨(R u20 Z860 20),(R Z2086 u42 42),Z2821,Z3823⟩,⟨(R u71 Z1153 71),(R u125 Z2316 125),Z3073,(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u1 Z1653 1),Z2541,Z3337⟩,⟨(R u6 Z647 6),(R u6 Z1925 6),Z2706,Z3635⟩,⟨(R u20 Z963 20),Z2193,Z2858,Z3859⟩,⟨Z1274,(R u106 Z2367 106),(R u125 (R u121 Z3136 121) 125),(R (R Z4095 u32 32) u96 96)⟩⟩,⟨⟨(R u106 Z457 106),(R u106 Z1736 106),Z2615,Z3413⟩,⟨(R u7 Z704 7),(R u71 Z1988 71),Z2762,Z3718⟩,⟨(R Z1054 u69 69),Z2241,Z2908,Z3882⟩,⟨(R u27 (R u20 Z1377 20) 27),Z2396,(R Z3183 u61 61),Z4112⟩⟩,⟨⟨Z513,(R Z1794 u67 67),Z2652,Z3483⟩,⟨(R (R Z763 u8 8) u32 32),Z2023,Z2797,Z3769⟩,⟨Z1110,(R u106 Z2265 106),(R u57 Z2951 57),Z4029⟩,⟨Z1431,Z2427,Z3264,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4158,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1549,Z2483,(R Z3314 u96 96)⟩,⟨Z596,Z1863,Z2679,Z3577⟩,⟨(R u27 (R u20 Z900 20) 27),(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2833,Z3828⟩,⟨Z1163,Z2332,Z3077,Z4082⟩⟩,⟨⟨(R u1 Z377 1),(R u65 Z1673 65),Z2565,Z3373⟩,⟨(R u70 Z661 70),(R u70 Z1947 70),(R Z2721 u61 61),Z3652⟩,⟨(R u20 Z977 20),(R (R Z2217 u105 105) u123 123),Z2884,Z3863⟩,⟨Z1294,Z2379,(R u125 (R u121 Z3143 121) 125),(R (R Z4099 u32 32) u96 96)⟩⟩,⟨⟨(R Z468 u66 66),Z1751,Z2620,Z3427⟩,⟨(R u71 Z717 71),(R u71 Z1997 71),Z2770,Z3724⟩,⟨(R u6 Z1060 6),(R u106 Z2251 106),(R u57 Z2916 57),Z3886⟩,⟨(R u27 (R u20 Z1384 20) 27),Z2409,Z3211,Z4126⟩⟩,⟨⟨Z529,Z1800,(R u20 Z2656 20),Z3510⟩,⟨(R u1 Z795 1),(R Z2035 u8 8),Z2806,Z3780⟩,⟨(R u7 Z1122 7),Z2269,(R u57 Z3001 57),(R (R Z4050 u32 32) u96 96)⟩,⟨(R Z1453 u61 61),Z2435,Z3269,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4162,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1581 u91 91) u96 96),Z2487,Z3319⟩,⟨Z610,(R Z1901 u69 69),Z2687,Z3591⟩,⟨(R u27 Z913 27),Z2170,Z2840,Z3833⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),Z2343,Z3097,Z4086⟩⟩,⟨⟨(R u65 Z399 65),Z1705,(R (R (R Z2589 u82 82) u113 113) u122 122),Z3380⟩,⟨(R u70 Z674 70),Z1958,Z2754,Z3658⟩,⟨(R Z1025 u5 5),Z2223,Z2893,Z3873⟩,⟨(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),Z2385,(R u125 (R u121 Z3150 121) 125),Z4104⟩⟩,⟨⟨(R u27 Z480 27),Z1763,(R (R Z2642 u113 113) u123 123),Z3446⟩,⟨(R u71 Z727 71),(R u71 Z2003 71),Z2785,Z3746⟩,⟨(R u6 Z1071 6),Z2255,(R u57 Z2921 57),Z4020⟩,⟨Z1391,Z2413,(R Z3233 u61 61),Z4130⟩⟩,⟨⟨Z554,Z1824,(R u20 Z2660 20),Z3524⟩,⟨(R u65 Z830 65),(R Z2059 u72 72),Z2810,Z3787⟩,⟨(R u7 Z1130 7),Z2280,(R u57 Z3011 57),Z4055⟩,⟨Z1486,Z2459,Z3276,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4151,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1499,Z2466,Z3296⟩,⟨Z567,Z1837,(R u20 Z2665 20),Z3564⟩,⟨Z854,(R u57 Z2080 57),Z2818,Z3803⟩,⟨(R u71 Z1148 71),(R Z2301 u61 61),Z3052,Z4060⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4167,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u1 Z1644 1),(R u57 Z2505 57),Z3331⟩,⟨(R u6 Z638 6),(R u6 Z1920 6),Z2700,Z3613⟩,⟨(R (R (R Z949 u67 67) u84 84) u91 91),Z2185,Z2850,Z3841⟩,⟨(R u57 (R u27 Z1231 27) 57),(R u106 Z2361 106),(R (R Z3102 u122 122) u123 123),(R (R Z4092 u32 32) u96 96)⟩⟩,⟨⟨Z433,(R u106 Z1727 106),Z2598,Z3388⟩,⟨(R u7 Z700 7),(R u7 Z1977 7),Z2759,Z3696⟩,⟨Z1041,Z2232,Z2904,Z3878⟩,⟨(R u27 Z1347 27),Z2392,(R Z3180 u61 61),Z4109⟩⟩,⟨⟨(R Z496 u3 3),Z1780,Z2648,Z3472⟩,⟨Z746,Z2017,Z2793,Z3761⟩,⟨(R u70 Z1093 70),(R u106 Z2261 106),(R u57 Z2947 57),Z4026⟩,⟨(R (R (R Z1426 u84 84) u91 91) u96 96),Z2419,Z3245,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),Z4155,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u27 Z1545 27),Z2475,Z3307⟩,⟨Z579,Z1851,Z2675,Z3572⟩,⟨Z863,(R u106 Z2154 106),Z2823,Z3824⟩,⟨(R u71 Z1155 71),(R Z2324 u105 105),Z3074,Z4078⟩⟩,⟨⟨Z368,(R u1 Z1656 1),Z2562,Z3339⟩,⟨(R u6 Z648 6),(R u70 Z1938 70),Z2710,Z3641⟩,⟨(R u20 Z973 20),Z2194,Z2859,Z3860⟩,⟨Z1291,(R u106 Z2368 106),(R u125 (R u121 Z3137 121) 125),(R (R Z4096 u32 32) u96 96)⟩⟩,⟨⟨(R u106 Z460 106),(R Z1742 u66 66),Z2616,Z3415⟩,⟨(R u7 Z706 7),(R u71 Z1991 71),Z2764,Z3719⟩,⟨(R Z1055 u69 69),Z2242,Z2909,Z3883⟩,⟨(R u27 Z1378 27),Z2398,(R u125 Z3186 125),Z4123⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R Z1795 u67 67),Z2653,Z3488⟩,⟨Z772,Z2025,Z2800,Z3775⟩,⟨(R u7 Z1113 7),Z2266,(R u57 Z2953 57),Z4030⟩,⟨Z1436,Z2432,Z3265,Z4139⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4159,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1550,Z2484,(R Z3316 u96 96)⟩,⟨Z599,Z1866,Z2681,Z3578⟩,⟨(R u27 (R u20 Z903 20) 27),(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2837,Z3829⟩,⟨(R u20 Z1170 20),Z2333,Z3078,Z4083⟩⟩,⟨⟨(R u1 Z379 1),(R u65 Z1679 65),Z2567,Z3375⟩,⟨(R u70 Z664 70),(R u70 Z1949 70),(R Z2722 u61 61),Z3653⟩,⟨Z1004,(R (R Z2219 u105 105) u123 123),Z2885,Z3864⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2382,(R u125 (R u121 Z3144 121) 125),(R (R Z4100 u32 32) u96 96)⟩⟩,⟨⟨Z474,Z1752,Z2627,Z3437⟩,⟨(R u71 Z720 71),(R u71 Z1999 71),Z2771,Z3733⟩,⟨(R u6 Z1063 6),(R u106 Z2252 106),(R u57 Z2917 57),Z4016⟩,⟨(R u27 Z1385 27),Z2410,Z3220,Z4127⟩⟩,⟨⟨Z551,Z1803,(R u20 Z2657 20),Z3512⟩,⟨(R u1 Z798 1),Z2043,Z2807,Z3783⟩,⟨(R u7 Z1126 7),Z2276,(R u57 Z3002 57),Z4051⟩,⟨(R Z1454 u61 61),Z2437,Z3270,Z4143⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4163,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R Z1582 u91 91) u96 96),(R u57 Z2490 57),Z3320⟩,⟨(R Z627 u69 69),(R Z1903 u69 69),Z2690,Z3593⟩,⟨(R u27 Z916 27),Z2171,Z2841,Z3835⟩,⟨(R (R (R Z1215 u72 72) u84 84) u96 96),Z2345,Z3098,Z4087⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1715 u2 2) u42 42),(R (R Z2590 u82 82) u113 113),Z3382⟩,⟨(R u70 Z677 70),(R u7 Z1967 7),Z2755,Z3661⟩,⟨(R Z1027 u5 5),Z2228,Z2896,Z3874⟩,⟨(R u27 Z1333 27),Z2386,(R u125 Z3155 125),Z4105⟩⟩,⟨⟨Z481,(R Z1768 u3 3),(R Z2643 u113 113),Z3463⟩,⟨(R u71 Z729 71),(R u71 Z2004 71),Z2786,Z3756⟩,⟨(R u6 Z1074 6),Z2256,(R u57 Z2926 57),Z4022⟩,⟨(R u20 Z1395 20),Z2414,(R Z3234 u61 61),Z4131⟩⟩,⟨⟨Z555,Z1825,Z2661,Z3545⟩,⟨(R (R (R Z840 u82 82) u89 89) u113 113),(R Z2060 u72 72),Z2811,Z3789⟩,⟨(R u71 Z1139 71),Z2281,(R u57 (R u27 Z3012 27) 57),Z4056⟩,⟨Z1487,Z2460,Z3278,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4152,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1500,Z2467,Z3298⟩,⟨Z575,Z1839,(R u20 Z2666 20),Z3566⟩,⟨(R u20 Z856 20),(R u57 Z2081 57),Z2819,Z3805⟩,⟨(R u71 Z1150 71),(R Z2302 u61 61),Z3066,Z4061⟩⟩,⟨⟨(R u71 Z312 71),(R u1 Z1647 1),(R u57 Z2506 57),Z3333⟩,⟨(R u6 Z641 6),(R u6 Z1923 6),Z2703,Z3620⟩,⟨(R u20 Z952 20),Z2188,Z2855,Z3854⟩,⟨(R u57 (R u27 Z1232 27) 57),(R u106 Z2362 106),(R Z3103 u123 123),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),(R u106 Z1730 106),Z2606,Z3390⟩,⟨(R u7 Z701 7),(R u7 Z1978 7),Z2760,Z3697⟩,⟨Z1043,Z2233,Z2906,Z3880⟩,⟨(R u27 Z1348 27),Z2393,(R Z3181 u61 61),Z4110⟩⟩,⟨⟨Z504,Z1786,Z2649,Z3477⟩,⟨Z752,Z2019,Z2794,Z3762⟩,⟨(R u70 Z1099 70),(R u106 Z2262 106),(R u57 Z2948 57),Z4027⟩,⟨Z1428,Z2421,(R u125 Z3251 125),Z4136⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z4156,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u27 Z1546 27),Z2477,(R Z3312 u96 96)⟩,⟨Z580,Z1852,Z2676,Z3574⟩,⟨(R Z870 u2 2),(R u106 Z2158 106),Z2824,Z3826⟩,⟨(R u71 Z1156 71),Z2329,Z3075,Z4080⟩⟩,⟨⟨(R u1 Z370 1),(R u1 Z1659 1),Z2563,Z3341⟩,⟨(R u6 Z651 6),(R u70 Z1944 70),Z2712,Z3645⟩,⟨(R u20 Z975 20),Z2195,Z2880,Z3861⟩,⟨Z1292,(R u106 Z2372 106),(R u125 (R u121 Z3138 121) 125),(R (R Z4097 u32 32) u96 96)⟩⟩,⟨⟨(R u106 Z463 106),Z1746,Z2618,Z3417⟩,⟨Z709,(R u71 Z1993 71),Z2767,Z3721⟩,⟨(R Z1056 u69 69),Z2243,Z2910,Z3884⟩,⟨(R u27 Z1379 27),Z2399,(R u125 Z3187 125),Z4124⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R Z1798 u67 67),(R u20 Z2654 20),Z3508⟩,⟨(R (R Z786 u72 72) u96 96),Z2028,Z2801,Z3776⟩,⟨(R u7 Z1116 7),Z2267,(R u57 Z2955 57),Z4031⟩,⟨(R Z1450 u61 61),Z2433,Z3266,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4160,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u27 Z1552 27),Z2485,Z3317⟩,⟨(R Z601 u5 5),Z1869,Z2684,Z3579⟩,⟨(R u20 Z905 20),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2838,Z3830⟩,⟨(R u20 Z1176 20),Z2337,Z3095,Z4084⟩⟩,⟨⟨(R u1 Z383 1),(R (R Z1687 u105 105) u113 113),Z2579,Z3376⟩,⟨(R u70 Z668 70),(R u70 Z1950 70),(R Z2725 u61 61),Z3654⟩,⟨Z1013,(R (R Z2220 u105 105) u123 123),Z2887,Z3866⟩,⟨(R (R (R Z1318 u89 89) u94 94) u122 122),Z2383,(R u125 (R u121 Z3148 121) 125),(R (R Z4101 u32 32) u96 96)⟩⟩,⟨⟨Z475,Z1754,Z2630,Z3443⟩,⟨(R u71 Z721 71),(R u71 Z2000 71),Z2776,Z3735⟩,⟨(R u6 Z1067 6),(R u106 Z2253 106),(R u57 Z2918 57),Z4018⟩,⟨(R u20 Z1389 20),Z2411,Z3231,Z4128⟩⟩,⟨⟨Z552,Z1820,Z2658,Z3515⟩,⟨(R u1 Z806 1),Z2045,Z2808,Z3784⟩,⟨(R u7 Z1127 7),Z2277,(R u57 (R u27 Z3003 27) 57),Z4053⟩,⟨(R u125 Z1469 125),Z2456,Z3272,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z4164,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1583 u91 91) u96 96),(R u57 Z2493 57),Z3321⟩,⟨(R Z628 u69 69),Z1905,(R Z2695 u84 84),Z3596⟩,⟨Z937,Z2174,Z2843,Z3837⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z2351 u42 42),(R (R Z3099 u122 122) u123 123),Z4088⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z1718 u2 2) u42 42),(R (R (R Z2591 u82 82) u113 113) u122 122),Z3384⟩,⟨(R u7 Z691 7),(R u7 Z1968 7),Z2756,Z3684⟩,⟨Z1032,Z2229,Z2897,Z3875⟩,⟨(R u27 Z1344 27),Z2388,Z3158,Z4106⟩⟩,⟨⟨(R u27 Z484 27),(R Z1769 u3 3),(R (R Z2644 u113 113) u123 123),Z3467⟩,⟨(R u71 Z730 71),Z2005,Z2790,Z3758⟩,⟨(R u6 Z1076 6),Z2257,(R u57 Z2927 57),Z4023⟩,⟨Z1417,Z2415,(R Z3237 u61 61),Z4132⟩⟩,⟨⟨Z556,Z1828,(R u20 Z2662 20),Z3546⟩,⟨(R u20 Z846 20),(R Z2061 u72 72),Z2814,Z3791⟩,⟨(R u71 Z1142 71),Z2294,(R u57 Z3013 57),Z4057⟩,⟨Z1488,Z2461,Z3281,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4153,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1502 u32 32),Z2469,Z3301⟩,⟨Z577,Z1849,(R u20 Z2667 20),Z3568⟩,⟨(R u20 Z858 20),(R u57 Z2083 57),Z2820,Z3816⟩,⟨(R u71 Z1152 71),(R u125 Z2305 125),Z3069,Z4062⟩⟩,⟨⟨(R u71 Z313 71),(R u1 Z1649 1),Z2511,Z3335⟩,⟨(R u6 Z642 6),(R u6 Z1924 6),Z2704,Z3632⟩,⟨(R u20 Z954 20),Z2191,Z2856,Z3858⟩,⟨Z1269,(R u106 Z2366 106),(R u125 (R u121 Z3132 121) 125),(R (R Z4094 u32 32) u96 96)⟩⟩,⟨⟨(R u106 Z451 106),(R u106 Z1733 106),Z2607,Z3412⟩,⟨(R u7 Z703 7),Z1979,Z2761,Z3716⟩,⟨(R Z1053 u69 69),Z2240,Z2907,Z3881⟩,⟨Z1375,Z2394,(R Z3182 u61 61),Z4111⟩⟩,⟨⟨Z507,Z1789,(R u20 Z2651 20),Z3479⟩,⟨(R (R Z760 u8 8) u32 32),Z2022,Z2796,Z3763⟩,⟨(R (R Z1105 u82 82) u94 94),(R u106 Z2263 106),(R u57 Z2950 57),Z4028⟩,⟨Z1430,Z2425,(R Z3262 u123 123),Z4137⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z4157,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R u27 Z1547 27),Z2482,(R Z3313 u96 96)⟩,⟨Z590,Z1860,Z2678,Z3575⟩,⟨Z898,(R u106 Z2161 106),Z2829,Z3827⟩,⟨Z1158,Z2331,Z3076,Z4081⟩⟩,⟨⟨(R u1 Z373 1),(R u65 Z1670 65),Z2564,Z3372⟩,⟨(R u6 Z653 6),(R u70 Z1946 70),Z2716,Z3651⟩,⟨(R u20 Z976 20),Z2214,Z2881,Z3862⟩,⟨Z1293,(R u106 Z2374 106),(R u125 (R u121 Z3142 121) 125),(R (R Z4098 u32 32) u96 96)⟩⟩,⟨⟨(R u106 Z466 106),Z1749,Z2619,Z3425⟩,⟨(R u71 Z714 71),(R u71 Z1994 71),Z2768,Z3722⟩,⟨Z1057,(R u106 Z2250 106),(R u57 Z2914 57),Z3885⟩,⟨(R u27 (R u20 Z1383 20) 27),Z2401,(R (R Z3210 u94 94) u122 122),Z4125⟩⟩,⟨⟨Z527,Z1799,Z2655,Z3509⟩,⟨Z792,(R Z2033 u8 8),Z2803,Z3778⟩,⟨(R u7 Z1118 7),Z2268,(R u57 Z3000 57),Z4049⟩,⟨(R Z1451 u61 61),Z2434,Z3267,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4161,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u27 Z1553 27),Z2486,Z3318⟩,⟨(R Z602 u5 5),(R Z1874 u5 5),Z2685,Z3589⟩,⟨(R u27 (R u20 Z907 20) 27),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2839,Z3831⟩,⟨(R (R Z1187 u8 8) u32 32),Z2339,Z3096,Z4085⟩⟩,⟨⟨(R u65 Z396 65),Z1693,(R (R Z2588 u113 113) u122 122),Z3378⟩,⟨(R u70 Z670 70),(R u70 Z1951 70),Z2753,Z3656⟩,⟨Z1022,(R (R Z2222 u105 105) u123 123),Z2891,Z3868⟩,⟨(R (R (R Z1319 u82 82) u89 89) u122 122),Z2384,(R u125 (R u121 Z3149 121) 125),Z4103⟩⟩,⟨⟨(R u27 Z477 27),Z1760,(R (R Z2641 u113 113) u123 123),Z3445⟩,⟨(R u71 Z723 71),(R u71 Z2002 71),Z2784,Z3737⟩,⟨(R u6 Z1069 6),Z2254,(R u57 Z2920 57),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u20 Z1390 20),Z2412,(R Z3232 u61 61),Z4129⟩⟩,⟨⟨Z553,Z1823,Z2659,Z3519⟩,⟨Z814,Z2054,Z2809,Z3786⟩,⟨(R u7 Z1129 7),Z2278,(R u57 Z3010 57),Z4054⟩,⟨(R (R Z1475 u89 89) u94 94),Z2458,Z3275,Z4145⟩⟩⟩,⟨⟨⟨⟨(R u7 Z297 7),Z4165,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R Z1585 u91 91) u96 96),(R u57 Z2499 57),Z3327⟩,⟨Z633,(R u6 Z1915 6),(R Z2696 u84 84),Z3598⟩,⟨(R (R (R Z945 u67 67) u84 84) u91 91),Z2179,Z2845,Z3839⟩,⟨(R u57 Z1223 57),(R u106 Z2356 106),(R (R Z3100 u122 122) u123 123),Z4089⟩⟩,⟨⟨Z421,(R u106 Z1721 106),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3385⟩,⟨(R u7 Z695 7),(R u7 Z1971 7),Z2757,Z3689⟩,⟨Z1035,Z2230,Z2902,Z3876⟩,⟨(R u27 Z1345 27),Z2389,Z3173,Z4107⟩⟩,⟨⟨(R u27 Z490 27),(R Z1772 u3 3),(R (R Z2646 u113 113) u123 123),Z3469⟩,⟨(R u71 Z732 71),Z2011,Z2791,Z3759⟩,⟨(R u6 Z1077 6),Z2259,(R u57 Z2928 57),Z4024⟩,⟨(R (R (R Z1422 u84 84) u91 91) u96 96),Z2416,(R u125 Z3239 125),Z4133⟩⟩,⟨⟨Z559,Z1830,(R u20 Z2663 20),Z3550⟩,⟨(R u20 Z847 20),(R u57 Z2076 57),Z2815,Z3792⟩,⟨(R u71 Z1144 71),(R Z2297 u61 61),(R u57 (R u27 Z3014 27) 57),Z4058⟩,⟨Z1490,Z2462,Z3291,Z4149⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1873794 ok1873794)
