import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s960429 : Store4 := (node (node (node (node (node (lf 548883) (lf 66524279136297) (lf 8265118743802991411352) (lf 125355600674856)) (node (lf 101715631349909) (lf 1564847) (lf 1062977070777794724) (lf 101715631349909)) (node (lf 55528894308389) (lf 1035945575865442498) (lf 132506789224625) (lf 55528894308389)) (node (lf 401455) (lf 1745107) (lf 3375413) (lf 401455))) (node (node (lf 1679517) (lf 136901614297241) (lf 53332555767885) (lf 116560447045686)) (node (lf 6241394717) (lf 13356277955) (lf 66527500755017) (lf 6241394717)) (node (lf 1368103) (lf 8560262142083443769540) (lf 141303956185305) (lf 1368103)) (node (lf 106114751783081) (lf 990910679573217476) (lf 3490121) (lf 106114751783081))) (node (node (lf 46732801155093) (lf 12819341483) (lf 14967038159) (lf 1638472)) (node (lf 14966595743) (lf 125907571876035) (lf 132506789404841) (lf 14966595743)) (node (lf 89464347826477860678582308) (lf 14027432133) (lf 70926620958785) (lf 89464347826477860678582308)) (node (lf 1466515) (lf 66526426882133) (lf 3457383) (lf 1466515))) (node (node (lf 47832447049751) (lf 1423172670715166748) (lf 15504007363) (lf 136354743648356)) (node (lf 1008911880453079196) (lf 56630687899719) (lf 9150634525732254580904) (lf 1008911880453079196)) (node (lf 95669055742114) (lf 999913480378728646) (lf 3178761) (lf 95669055742114)) (node (lf 1396149973103861782) (lf 66526426767385) (lf 3383707) (lf 1396149973103861782)))) (node (node (node (lf 1597587) (lf 66524279119913) (lf 14967087259) (lf 100067638165556)) (node (lf 119309428072601) (lf 1581121) (lf 128108608643271) (lf 119309428072601)) (node (lf 99517413499043) (lf 99135754527527676485861384) (lf 1153054011597390000) (lf 99517413499043)) (node (lf 11879702695) (lf 14430134467) (lf 3522869) (lf 11879702695))) (node (node (lf 1433759) (lf 136901614280857) (lf 15101304989) (lf 136351656640566)) (node (lf 10805813403) (lf 14161633475) (lf 62129454227529) (lf 10805813403)) (node (lf 56628540203047) (lf 8560262142083443753096) (lf 140754200363224) (lf 56628540203047)) (node (lf 132504104607917) (lf 52232641372183) (lf 3490133) (lf 132504104607917))) (node (node (lf 117108257235091) (lf 12819259563) (lf 106390194929471084095537232) (lf 136353669906516)) (node (lf 12819095703) (lf 117111747322053) (lf 136905372803301) (lf 12819095703)) (node (lf 101716168335497) (lf 15906480325) (lf 17249018049) (lf 101716168335497)) (node (lf 1387139475112755220) (lf 53332287348761) (lf 3482023) (lf 1387139475112755220))) (node (node (lf 963857191877664914) (lf 12953559197) (lf 195720049893412) (lf 1884262)) (node (lf 11476967587) (lf 113812943986883) (lf 131957302001868) (lf 11476967587)) (node (lf 4094009381) (lf 62128917192777) (lf 3326221) (lf 4094009381)) (node (lf 855785096552530070) (lf 119311441764505) (lf 105563317338136) (lf 855785096552530070)))) (node (node (node (lf 40134926082057) (lf 66524816023577) (lf 14966939803) (lf 117659824472116)) (node (lf 7969822186296669536392) (lf 96718788228421268019740704) (lf 127558852591782) (lf 7969822186296669536392)) (node (lf 125905692598437) (lf 128107668906183) (lf 1728691) (lf 125905692598437)) (node (lf 12819226791) (lf 51132995510293) (lf 3350935) (lf 12819226791))) (node (node (lf 10134659219) (lf 136901614182553) (lf 1826911) (lf 1572928)) (node (lf 12684894365) (lf 55530236715075) (lf 57731139051561) (lf 12684894365)) (node (lf 127005338443943) (lf 113263389532354) (lf 17248805055) (lf 127005338443943)) (node (lf 12282405043) (lf 12617996333166656798742) (lf 3490145) (lf 12282405043))) (node (node (lf 117110136316053) (lf 104466222563498) (lf 141302345474265) (lf 126458199326806)) (node (lf 53328528793625) (lf 954875284611965122) (lf 136904835899561) (lf 53328528793625)) (node (lf 8560118009301034123428) (lf 647239) (lf 1157561459784024256) (lf 8560118009301034123428)) (node (lf 103915996881045) (lf 66526963769429) (lf 3424633) (lf 103915996881045))) (node (node (lf 84628054252200188107210772) (lf 1564735) (lf 128108474425509) (lf 84628054252200188107210772)) (node (lf 15235080355) (lf 127008023060679) (lf 843855) (lf 15235080355)) (node (lf 15906218155) (lf 132505178595529) (lf 3260687) (lf 15906218155)) (node (lf 1515577) (lf 136904298930389) (lf 123155503644696) (lf 1515577)))) (node (node (node (lf 13423018121) (lf 136901614297269) (lf 122060556288154) (lf 131953475846196)) (node (lf 1302683) (lf 9445602264933595545776) (lf 66527500755045) (lf 1302683)) (node (lf 1026915284316102818) (lf 128107132035269) (lf 1693423836756508728) (lf 1026915284316102818)) (node (lf 62126769446953) (lf 121510599237829) (lf 3522881) (lf 62126769446953))) (node (node (lf 12013756563) (lf 9150418326558640242840) (lf 1843423) (lf 125357748158536)) (node (lf 14832607389) (lf 55531042054213) (lf 128108608659657) (lf 14832607389)) (node (lf 127005875364007) (lf 14027432139) (lf 17181687998) (lf 127005875364007)) (node (lf 1499315) (lf 999917328870719638) (lf 3457381) (lf 1499315))) (node (node (lf 954862087519248530) (lf 104465551409306) (lf 9445746397716005126304) (lf 136354475212896)) (node (lf 10625612834976808796184) (lf 1026937276964864197) (lf 136904835670185) (lf 10625612834976808796184)) (node (lf 8560118009301034107016) (lf 14966989007) (lf 3285391) (lf 8560118009301034107016)) (node (lf 846776247694688404) (lf 66526426865689) (lf 3539321) (lf 846776247694688404))) (node (node (lf 119307280507029) (lf 12953575607) (lf 1062977070778040516) (lf 119307280507029)) (node (lf 55528088969251) (lf 127008023109831) (lf 141303419347177) (lf 55528088969251)) (node (lf 15906218149) (lf 1008921229322191048) (lf 3277089) (lf 15906218149)) (node (lf 66524279136309) (lf 136903762026649) (lf 98967321215016) (lf 66524279136309))))) (node (node (node (node (lf 548899) (lf 66524279136281) (lf 9150593986187843141784) (lf 126455112319016)) (node (lf 119307817394325) (lf 1564831) (lf 7047274535) (lf 119307817394325)) (node (lf 55528894341157) (lf 1646665) (lf 1153054011597586640) (lf 55528894341157)) (node (lf 385063) (lf 14295916739) (lf 3391797) (lf 385063))) (node (node (lf 1679533) (lf 106115288703129) (lf 53332555767837) (lf 123157516910646)) (node (lf 4093878293) (lf 13624713411) (lf 66527500754985) (lf 4093878293)) (node (lf 30239724216359) (lf 8560226109437932765320) (lf 141303956185273) (lf 30239724216359)) (node (lf 132503030849705) (lf 990910679573217428) (lf 3342673) (lf 132503030849705))) (node (node (lf 46732801187861) (lf 12819341467) (lf 14967038111) (lf 117661971955796)) (node (lf 10671579287) (lf 117111747289283) (lf 136904835915977) (lf 10671579287)) (node (lf 89464347826474012186542088) (lf 14832771277) (lf 70926084087873) (lf 89464347826474012186542088)) (node (lf 1482805) (lf 48934106603545) (lf 3285391) (lf 1482805))) (node (node (lf 100615582834835) (lf 1423171020843745308) (lf 15504007331) (lf 1867876)) (node (lf 1008911880453062808) (lf 56630687883331) (lf 9150666052578913616040) (lf 1008911880453062808)) (node (lf 1417261) (lf 1712209) (lf 3178765) (lf 1417261)) (node (lf 1396146674501730326) (lf 123709622509781) (lf 92369177608216) (lf 1396146674501730326)))) (node (node (node (lf 1597603) (lf 66524279119897) (lf 14832787611) (lf 105565196386356)) (node (lf 6789122479188201341064) (lf 35738356260913) (lf 128108608413863) (lf 6789122479188201341064)) (node (lf 125905692565667) (lf 128106595147973) (lf 1153054011328954544) (lf 125905692565667)) (node (lf 12819243183) (lf 14430134419) (lf 3359031) (lf 12819243183))) (node (node (lf 1695903) (lf 106115288604825) (lf 14832804045) (lf 1490998)) (node (lf 10537361557) (lf 15235375299) (lf 62129454227497) (lf 10537361557)) (node (lf 96218610196643) (lf 13893214411) (lf 140754200363192) (lf 96218610196643)) (node (lf 864788446912544936) (lf 1540282755513507910) (lf 3359063) (lf 864788446912544936))) (node (node (lf 117108525670547) (lf 12819259547) (lf 106390194929471084095537184) (lf 1736788)) (node (lf 14966579351) (lf 125907840344261) (lf 132506789388489) (lf 14966579351)) (node (lf 128105521160359) (lf 15906611405) (lf 17248952545) (lf 128105521160359)) (node (lf 101716973740197) (lf 66526426882121) (lf 3252619) (lf 101716973740197))) (node (node (lf 963870386017198226) (lf 12685058221) (lf 1603338648727093284) (lf 136355548954736)) (node (lf 15235063971) (lf 127007083520195) (lf 131957302001836) (lf 15235063971)) (node (lf 11879686315) (lf 12396716465226540220488) (lf 3162383) (lf 11879686315)) (node (lf 828762948696850582) (lf 123709622509721) (lf 109961363914776) (lf 828762948696850582)))) (node (node (node (lf 145140366901257) (lf 66524279021593) (lf 14161633435) (lf 123157382692916)) (node (lf 7969822190145161576584) (lf 96718788228420168508112928) (lf 127008761233574) (lf 7969822190145161576584)) (node (lf 125906229469349) (lf 119310502125705) (lf 15168323762) (lf 125906229469349)) (node (lf 855780697969082534) (lf 1531274456747122756) (lf 3375425) (lf 855780697969082534))) (node (node (lf 10403094675) (lf 7084382990303170461848) (lf 53332690001999) (lf 116561655005256)) (node (lf 14832378013) (lf 46734412128323) (lf 62129453998121) (lf 14832378013)) (node (lf 100617059360931) (lf 1679437) (lf 2097374) (lf 100617059360931)) (node (lf 1482931) (lf 122610110881991) (lf 3514795) (lf 1482931))) (node (node (lf 117110136348821) (lf 104466222563482) (lf 9445746397716005191888) (lf 131955757547606)) (node (lf 53330676293663) (lf 1026932878649893058) (lf 128108474212521) (lf 53330676293663)) (node (lf 8560081976655523119240) (lf 778319) (lf 3195139) (lf 8560081976655523119240)) (node (lf 846777897163571364) (lf 53332287332377) (lf 3449251) (lf 846777897163571364))) (node (node (lf 84628054252196339615170568) (lf 35738356211743) (lf 130307497681093) (lf 84628054252196339615170568)) (node (lf 15235113123) (lf 118211393151171) (lf 843823) (lf 15235113123)) (node (lf 11879686309) (lf 132506252353743) (lf 3195157) (lf 11879686309)) (node (lf 35737953558581) (lf 123709622493337) (lf 125354526933016) (lf 35737953558581)))) (node (node (node (lf 13423149193) (lf 136902151184567) (lf 120960373571738) (lf 1474612)) (node (lf 1269907) (lf 9445602264933595480224) (lf 57731273498697) (lf 1269907)) (node (lf 1026919682362613922) (lf 128107668906181) (lf 1693423836756377656) (lf 1026919682362613922)) (node (lf 97318524526761) (lf 121510599237781) (lf 3457347) (lf 97318524526761))) (node (node (lf 7748434236364146507923) (lf 9150449853405433495704) (lf 1827031) (lf 126457259802696)) (node (lf 2214846487) (lf 55531042086981) (lf 128108608659625) (lf 2214846487)) (node (lf 819750800968704162) (lf 13758980293) (lf 1818814) (lf 819750800968704162)) (node (lf 12282388643) (lf 1777753) (lf 3506533) (lf 12282388643))) (node (node (lf 1237015) (lf 1548349) (lf 15504023779) (lf 1835104)) (node (lf 10625756950164884652056) (lf 1630279) (lf 9150666052579048063176) (lf 10625756950164884652056)) (node (lf 11745468587) (lf 13893198023) (lf 3482023) (lf 11745468587)) (node (lf 846777897163456660) (lf 66526963769417) (lf 3187075) (lf 846777897163456660))) (node (node (lf 119307280507017) (lf 12953575599) (lf 1062977070778040484) (lf 119307280507017)) (node (lf 29140078338083) (lf 963883583378350274) (lf 132507057856721) (lf 29140078338083)) (node (lf 15906349229) (lf 1080987069898670284) (lf 3391779) (lf 15906349229)) (node (lf 35737953558569) (lf 123709622395033) (lf 100066832859176) (lf 35737953558569))))) (node (node (node (node (lf 141841429446674) (lf 66524816023605) (lf 14967087315) (lf 131952670539816)) (node (lf 119307280490633) (lf 12819292335) (lf 6912794663) (lf 119307280490633)) (node (lf 95119098552483) (lf 99135754527527676485877828) (lf 1153054011597586608) (lf 95119098552483)) (node (lf 516143) (lf 14295916691) (lf 3473717) (lf 516143))) (node (node (lf 13691617436) (lf 101716973658265) (lf 15101305045) (lf 125356540198966)) (node (lf 6241361941) (lf 15235326147) (lf 57731273269289) (lf 6241361941)) (node (lf 56628540153895) (lf 8560262138234951729288) (lf 141303956054201) (lf 56628540153895)) (node (lf 132504104607919) (lf 972894631594852500) (lf 3391829) (lf 132504104607919))) (node (node (lf 10182836931263069331474) (lf 12685041819) (lf 1843297) (lf 123159530176596)) (node (lf 12819095707) (lf 125907840311491) (lf 136904835915945) (lf 12819095707)) (node (lf 101716168335525) (lf 15906513101) (lf 17249018097) (lf 101716168335525)) (node (lf 1387141674337476644) (lf 53332287348809) (lf 3408241) (lf 1387141674337476644))) (node (node (lf 118209782161559) (lf 12953559221) (lf 1035953273856082082) (lf 131956831289446)) (node (lf 159431736459299) (lf 56630687948871) (lf 132507057823949) (lf 159431736459299)) (node (lf 3288703013) (lf 53331750412361) (lf 3195149) (lf 3288703013)) (node (lf 11437260579666835849238) (lf 119311441764553) (lf 98966247473176) (lf 11437260579666835849238)))) (node (node (node (lf 13020446866) (lf 35737953443865) (lf 14832722075) (lf 109963242962996)) (node (lf 7969714099905612644488) (lf 96718788228421268288241712) (lf 127558852821190) (lf 7969714099905612644488)) (node (lf 125906229436579) (lf 119311039013063) (lf 1859795) (lf 125906229436579)) (node (lf 11745452199) (lf 1728707) (lf 3178813) (lf 11745452199))) (node (node (lf 1695919) (lf 136902151184553) (lf 14832803997) (lf 116561118134336)) (node (lf 14832345243) (lf 8338874188302428700867) (lf 66527500738633) (lf 14832345243)) (node (lf 127004935774371) (lf 13758980291) (lf 140754200232120) (lf 127004935774371)) (node (lf 1080969475564880044) (lf 1540282755513507862) (lf 3408225) (lf 1080969475564880044))) (node (node (lf 117110136283283) (lf 12819194011) (lf 106390194929471083827036192) (lf 123159664394326)) (node (lf 14966841503) (lf 125908377215173) (lf 132506789388457) (lf 14966841503)) (node (lf 128104447402121) (lf 8707854109071898132676) (lf 17248952513) (lf 128104447402121)) (node (lf 101716973740181) (lf 66526426882073) (lf 3375481) (lf 101716973740181))) (node (node (lf 963870386419859607) (lf 12685058205) (lf 1603338648727093284) (lf 1966192)) (node (lf 11476983971) (lf 118211393167559) (lf 131957301805228) (lf 11476983971)) (node (lf 11611234469) (lf 132505178595533) (lf 3211535) (lf 11611234469)) (node (lf 855785096552431766) (lf 119311441666201) (lf 116558433779736) (lf 855785096552431766)))) (node (node (node (lf 110512261243017) (lf 101717107974313) (lf 122060556353738) (lf 125356405981236)) (node (lf 7969822190145161560200) (lf 141300197728441) (lf 1908841) (lf 7969822190145161560200)) (node (lf 125906229502117) (lf 128106595147913) (lf 2039929) (lf 125906229502117)) (node (lf 1450033) (lf 1531274456747122708) (lf 3440961) (lf 1450033))) (node (node (lf 10403111059) (lf 9150449853405433594024) (lf 53332690001951) (lf 117661166649416)) (node (lf 12684861589) (lf 55531042021443) (lf 132506789404901) (lf 12684861589)) (node (lf 127005338427555) (lf 5436448837) (lf 2097342) (lf 127005338427555)) (node (lf 12148170915) (lf 999917878962176198) (lf 3375461) (lf 12148170915))) (node (node (lf 810733705035423890) (lf 104466222497946) (lf 8302034753247350751392) (lf 136353804124246)) (node (lf 53330676293661) (lf 1026937276696404162) (lf 136905372803273) (lf 53330676293661)) (node (lf 8560118005452542083208) (lf 14027448523) (lf 3219847) (lf 8560118005452542083208)) (node (lf 846777897163571348) (lf 66526426865737) (lf 3473785) (lf 846777897163571348))) (node (node (lf 84628054252200188107194376) (lf 12953575607) (lf 130307766132933) (lf 84628054252200188107194376)) (node (lf 8338730055520019054755) (lf 127007486173379) (lf 1974385) (lf 8338730055520019054755)) (node (lf 12685025453) (lf 132505178579145) (lf 3375385) (lf 12685025453)) (node (lf 31339772813353) (lf 136903762026697) (lf 136349643374616) (lf 31339772813353)))) (node (node (node (lf 147339658756124) (lf 101717107875993) (lf 122059885199514) (lf 105565330604086)) (node (lf 2214830101) (lf 9445602264933327044768) (lf 57731273498665) (lf 2214830101)) (node (lf 1026919682631049378) (lf 128106595131529) (lf 1693419987324829752) (lf 1026919682631049378)) (node (lf 106114751783085) (lf 119311307415701) (lf 3227975) (lf 106114751783085))) (node (node (lf 1220629) (lf 9150449853405299277976) (lf 1827023) (lf 131954818023496)) (node (lf 4228112407) (lf 112713432342723) (lf 136905372803303) (lf 4228112407)) (node (lf 1035927981128999074) (lf 14832738507) (lf 2105473) (lf 1035927981128999074)) (node (lf 12282388627) (lf 53332287348821) (lf 3539301) (lf 12282388627))) (node (node (lf 47832447000599) (lf 35738221977645) (lf 15369789635) (lf 126459138850916)) (node (lf 864779649745649816) (lf 47833655337027) (lf 9150666052579048063144) (lf 864779649745649816)) (node (lf 11611234467) (lf 14966972619) (lf 3514795) (lf 11611234467)) (node (lf 34638307581975) (lf 53332287234073) (lf 3219847) (lf 34638307581975))) (node (node (lf 119309428007063) (lf 12953575583) (lf 1044961022799544484) (lf 119309428007063)) (node (lf 55528357404707) (lf 1035941177416278210) (lf 141303419314385) (lf 55528357404707)) (node (lf 8707709976289488486564) (lf 1080987069898670280) (lf 3457321) (lf 8707709976289488486564)) (node (lf 35737953558553) (lf 136903761928345) (lf 105564391079976) (lf 35737953558553))))) (node (node (node (node (lf 1335443) (lf 31339638497305) (lf 14967087307) (lf 1376296)) (node (lf 119309428007061) (lf 12819292319) (lf 1612345848116068390) (lf 119309428007061)) (node (lf 99517145063587) (lf 99135754527527676485877768) (lf 1085497268139327664) (lf 99517145063587)) (node (lf 11879702699) (lf 1761491) (lf 3506485) (lf 11879702699))) (node (node (lf 148439304618014) (lf 136901614280873) (lf 15101305037) (lf 126456051843126)) (node (lf 6241624093) (lf 13624729795) (lf 66528037642341) (lf 6241624093)) (node (lf 56628540137507) (lf 8560262142083443769480) (lf 136904835801273) (lf 56628540137507)) (node (lf 132503030833321) (lf 990909030104334484) (lf 3473749) (lf 132503030833321))) (node (node (lf 99516071190675) (lf 12684976283) (lf 53332555735073) (lf 126458065109076)) (node (lf 14966579355) (lf 125908377182403) (lf 128108608430249) (lf 14966579355)) (node (lf 128104447402149) (lf 14832738501) (lf 17249018081) (lf 128104447402149)) (node (lf 1387141674337476628) (lf 66526963769431) (lf 3457393) (lf 1387141674337476628))) (node (node (lf 819742003801809042) (lf 12953559213) (lf 195720049893444) (lf 136354877866086)) (node (lf 11208532131) (lf 12027664488512367419458) (lf 132507057823917) (lf 11208532131)) (node (lf 4094042157) (lf 53331750395977) (lf 3260685) (lf 4094042157)) (node (lf 855785096552530086) (lf 136903762043093) (lf 100065759117336) (lf 855785096552530086)))) (node (node (node (lf 1122313) (lf 66524816023593) (lf 14967005339) (lf 116560312827956)) (node (lf 7969822190145161576596) (lf 96718788228421268288241696) (lf 127558852821158) (lf 7969822190145161576596)) (node (lf 99517413531813) (lf 114912455614601) (lf 1859763) (lf 99517413531813)) (node (lf 12819226795) (lf 1728659) (lf 3277117) (lf 12819226795))) (node (node (lf 13825851550) (lf 136902151184537) (lf 1008927826794610844) (lf 136352327729216)) (node (lf 10805813397) (lf 1613893) (lf 66527500738601) (lf 10805813397)) (node (lf 100617059377319) (lf 13893198019) (lf 136904768684216) (lf 100617059377319)) (node (lf 1080969475564880040) (lf 1540279456911376406) (lf 3473761) (lf 1080969475564880040))) (node (node (lf 117108525703317) (lf 12013887643) (lf 123710025179297) (lf 125358687682646)) (node (lf 8191210140627843104918) (lf 125908377247941) (lf 136904835899593) (lf 8191210140627843104918)) (node (lf 6789194545579406164104) (lf 1695823) (lf 17248821441) (lf 6789194545579406164104)) (node (lf 103916265447573) (lf 53332287332425) (lf 3408249) (lf 103916265447573))) (node (node (lf 963870386419851410) (lf 864795044384964764) (lf 128108474425541) (lf 2031736)) (node (lf 12013854883) (lf 127007486189767) (lf 925799) (lf 12013854883)) (node (lf 12684992683) (lf 123709085573321) (lf 3244303) (lf 12684992683)) (node (lf 855784546461073558) (lf 123709622493385) (lf 117657945423896) (lf 855784546461073558)))) (node (node (node (lf 11275534473) (lf 101717107974297) (lf 122060556353690) (lf 126455917625396)) (node (lf 1286299) (lf 7121298999747529801888) (lf 62129454243941) (lf 1286299)) (node (lf 810742502202319010) (lf 119311039013061) (lf 1693423836756508760) (lf 810742502202319010)) (node (lf 35737416605737) (lf 1531272257522401300) (lf 3506497) (lf 35737416605737))) (node (node (lf 12013723795) (lf 9150449853405433594008) (lf 15101321431) (lf 123158724870216)) (node (lf 14832345237) (lf 55530505183301) (lf 136904835916005) (lf 14832345237)) (node (lf 127005875298467) (lf 6241787981) (lf 17181687998) (lf 127005875298467)) (node (lf 12148170899) (lf 999917878962176150) (lf 3391845) (lf 12148170899))) (node (node (lf 954848893111279762) (lf 103366039781530) (lf 9445746397716005191840) (lf 1753174)) (node (lf 53330676293657) (lf 1026937276964839618) (lf 132506789159081) (lf 53330676293657)) (node (lf 8560118009301034123400) (lf 14027448519) (lf 3227907) (lf 8560118009301034123400)) (node (lf 828761849185206420) (lf 48933972287513) (lf 3506553) (lf 828761849185206420))) (node (node (lf 101715094462613) (lf 1581247) (lf 128108474179749) (lf 101715094462613)) (node (lf 1351717) (lf 127008023044291) (lf 13577380161131920359472) (lf 1351717)) (node (lf 12684992677) (lf 132506252353737) (lf 3490073) (lf 12684992677)) (node (lf 31339772813337) (lf 119311307448473) (lf 1245208) (lf 31339772813337)))) (node (node (node (lf 1417373) (lf 136901614297257) (lf 1810525) (lf 109963377180726)) (node (lf 4093911069) (lf 177026070249539) (lf 66528037642343) (lf 4093911069)) (node (lf 1026919682631073957) (lf 128107668971721) (lf 13872528070709319761976) (lf 1026919682631073957)) (node (lf 132503030849709) (lf 121510330671253) (lf 3457353) (lf 132503030849709))) (node (node (lf 46732801122323) (lf 12819341491) (lf 1826975) (lf 136352864600136)) (node (lf 12819112095) (lf 117111478853827) (lf 132506789404873) (lf 12819112095)) (node (lf 1035927981531660455) (lf 15906480331) (lf 70926621089889) (lf 1035927981531660455)) (node (lf 1466531) (lf 48934106603593) (lf 3359079) (lf 1466531))) (node (node (lf 47832446984211) (lf 35738221977629) (lf 15369789603) (lf 131956697071716)) (node (lf 1008894837821505688) (lf 47834058006599) (lf 8855486620552901755048) (lf 1008894837821505688)) (node (lf 11745452195) (lf 14966972615) (lf 3547567) (lf 11745452195)) (node (lf 1396149973103861798) (lf 66526963769369) (lf 3416479) (lf 1396149973103861798))) (node (node (lf 88520954912905) (lf 1564855) (lf 1062975421309026468) (lf 88520954912905)) (node (lf 55528357437477) (lf 1035945575462789314) (lf 141303419314353) (lf 55528357437477)) (node (lf 1433647) (lf 14430150867) (lf 3522857) (lf 1433647)) (node (lf 66524816023607) (lf 9150593986187843240136) (lf 109962437656616) (lf 66524816023607))))))
set_option maxRecDepth 524288 in
private def p960429 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x161618483a685bb0b741d540a581aa029422540db86fe0f941d04027804e036a2bdc47b08fe133c16843fd87fa15ea063c0c7082915e61c781bd0a2515be1e283690dca0284226455d8612106a063c0c70835036606c8027804e15e2223c13909250c26055803300a90ace1c3806482870b341d040118b0e15dc2ae85850b3e01041e9801105721b6c31e8447061100162b5867b0ade00142b184210565004e0098142830306040c18140807f0f4428d85cf0d5e15ac2b7867b0ac610841598005007e1b42159c2b307251c9e069828e8e1f0d743804421884610842aa46e98b6e160c23686e90391019603283b68def11f423c8179022d1b263648378877f1bdc32283bf0c6d1bde1de83c50c650d961b2856487070e0c16382ac8bf712f4295422f87f208bc29645e38bc6083c10285f88bc717f4104860a8887110c10082090c11110e2fc81f90bf511062208443005d0c5e18b831b0a0d0ec602e83b08427178c2fd82130bcd178e10182010bc517d606080de8bd713ac01282cf08fd177e09a849286fb12fc24640cb819601b21acc35906f90c061af8300860f0da400883068bbb032c03443e18bba177c1ed83e10be1177e31b83df0bd5177632c85f507ba18fa2e4c3cd0b91172e065806e83fb118424641fb83f617ec0fe85e283f708340fd85e6879b172c32683cd0be102de1d280b70741172e1e383df0bdd170e00381b70b85172632c8655079217d22b9c0e90ae5170e026859b83ae07540bb81188b230fd42bdc4c30a5d0a4e06b820d052515ce0b681168ae303fc234456987121bda00ec5910039009e2e18026800b172c00245578bba15ca072c5df01c90a7e2e4859b053d03962bd80e4804f15c4013401d8ad20072002c5570009162e101858a8ce70f2c3874599871e166228ac5150ce515f613f857c8d8f118c36346bf878e1afa38dc16d0e351c0619d87008e4b1344297458b879a01742c5851a8e470f3436e4721817210bc38fc02304dd1a3e347851a8ad715ac0134185830a060c0ef43458a0a0d14285471d806602ac02c471b81d2047238cc16d04a11c5e19f84ec8e2b10ec29d4713870e144a388c5490a691ace220853a8b570b2c23c44eb89ce1aca274c4e9004613aa2c9c5930b551c3e25082e10a2e1b7c1d8470d8d1e0712385c5450a511aae24c85190d56121a384c1d703a602d402b4707868a0de2382c5450a691c0e21d85328bb70a0429a42a9882e106415483308ad7176c2b5470185460cc237fc53b0a6609dc2a846fd833213da37dc1b90a251be6119852e85e30f9417846f780120bdc03383b88dcb0f1437246f5825a123a2e3c5c90b8d0c16170836906091bce28b86bb07251bc61bf83b48ddf078434681de8adf15bc01345b385c20eba2d8c5b30b610bc61bf82f08b33002404d85988ddb06cc12946e9807a1ba2375c23500a208ea374c2af07491b9e1e885168b3b167401346e586d21122371c00700121192370c45b0a251b46368851a8dbf1ae42e646dd80ba0eb236dc2b907250346068844c8d7b1af423446838d2211a22ccc3310839163e23285128abf157c2cc45678a860da427b45598932145a131c01d0ace15642c782628bc30abc233458b8d06078215dc2bb08cd15d62c585e10ae9129e25384668acb159401346d980ba078a36bc10108d1158e2b1801c8dab0ae423346d385c20eaa368c5d70aba0e52367c2a306760b5a366c381082d1b2e01b80668d930d141a084788d8f04d4247465f868e0b42302c34705ad12ce30284b30bfe12ac31c44b3896612a430046058c0a197a362c45b08f918f6103801100e9181631e84b10c09126e24d863b0962180a24dc49b093a17fa361c2ef09191b0625f848e8d7f08142a0851a8d7b1a4428b459f8b92167a35dc6af0b9d1ae62f085aa84f309e429a46b7836609940e945a58b4a177c2d646b581360962359c4e5004915fe2af857e8437086c29646b1859a11e22e9c1b904fe094a2e8c191005d163625e852884c3163413045838bbe160a2dbc5df0b6d15de2d985768b2717842c945958ba2174c2ca457d837207a414a825286e70dcc284455b8ab615f22d4c381084a105a2c4c55f0b1107ae0d8821503d515762ae85a88b730e5c2dc85c90b4d1abe2ef85a48d5b044c0a846ab8b7e1732354c43b077116862ae85a086a70b941a983aa8b3b15bc2e5859c8d1f1a3c2c1458183ea04940e484870b0216fe2f085be8d4f0ae423646a588fa11ec1a484e700491a8e23e847b06920b42350c5450a651a7e19f817100491a760af82588d37144412284168d33094c34bc4090a751a5623185128d27117c28946918b6e1a3e2ef85ce8d1b018402f868c8b8317242e0468d824e04a42a9c55300091a2e14184430a751a2604d84168d0f156c2dc456d80ba07822b2c56d0aab00742aa85648d0b077c341c5cd0d0317842c5467f8366099412942f185e20ed233ec32f0559154e01385530bba15b233dc56d004d19e625385188cef01441d2449f893e145a30bc617093e186233ac2050c3919ce1dd867107420b34335c66b0c9a0f6c31a466b878e0f2c31b466783e2074c332c6610c3a0814304466183f207fc30544978cca198433384970cd51996332865d093e197a332c499094e1992338c6710ce6190c1e386448ce70f441e0864c8ce3192432a83bd0cb1) (q (ReplayFast.packedGroup 6 0x10f41a840a38cc619a4303862b0146186a1e9c4b70b4104fe09f80f485ff0bfc22f81bf0e250826331861b0412181a1e4c1d303b2089402b4241837e00b4005827f087a09041e4845f099e11dc25b84d10a2604fc1c080f505a2093419d8418879310f41208277037e0f0c1ae8381049a090c04b84150a260cac075876d0a6613642f443c3801610f43678350877b0f4c1de85ed079219121dec3bd078617c21e9c64d0c860f4c2f742e78abe16f2120c1bf05ce117c12083810a250906173843d0a6611dc22f843d04ee09fc0df802d04e214f42a88513070e0bfc18d83190972134c1658455027e03d4120815d004a02bc0ec861b0c6219bc31586690c0e081434242ff88ee117c0df800b05a20cec1a0841906c2093417f848b01e90b9e17383c68a7f19b4337853f0cb50b9e21e800b05ce0d4620a838105ae0b541a0830b06c10b9e13b85510a7a10f413f802b00160abc19583550d9e0b4c1f786d708aa1e4c02881858cde061433686310cc608142d241858c12186430a86610b49030e061803500dd004e09283510b9a1a0400981e303be061417380bd0b391eee1c0835d0e02106a347c3a7074200f41dd868f038d140e2848503030e05ac26681aa836b144c0da81b700190dfe028837e8f73124c248845b09c51ea622d84bb091d08f622d87a880c7018c11e43078bee19b4183865a8e6b0f9439a47b78032053a3dac12f03dd1ece1d280b700a901e61d3807907411ec62638730871300bc17983888f5f118c249427584ea094a0d6c15702aa05cc0d647ad82720a140f3444180360ffc048438988820e241dc47ab84fe14ea1d7c3c1075e16ca2f4c02d004a0f9c0d784e902f90f9e27f84f902f908461f386f08407080c2f481ff0bcd080e10882030c391c2e1fa84d50e1508362a18199041909a6134826700491ea625c86c28f4f09fc3bf853b03de08742ee47a582ba0942301c6030c02128c32e4603893212bc30147a38cc612bc30346858946049434285188f4312640814767897e1cc617784908dab1b0424682ef0ba116fe24c84668b6b10b4215802486ff0dfc1f483a48b670f0428b4589879616ca2bfc461001912760bc81d887db10f41c5c43f005d044e089873108fa0d243b3426182f605e40ed40a58892029436a41f588c20716231800c83030ed41dc83ed00cd059e0a083b706fe0e2c02b41418062019a051c1f5024a1274080846d0b6a16f42df86810afe162424381df03c606040a081c503920d4405e81670516028c2b582608f3f0f14369479d83fe1bba3cdc2cd028611e423e80b7069605e40124799824a12942434797898a123a3cac1bf00191e4e05780dc8f2312d4247478f8972123a39ac2ed0769081e26b8206823f039c39a811e8f1b007c217478b867a0cc23c4c15f04a11d2e2778668815b1b3c20e8415015a0d1c21745a18cd213bc3364207802a055a008c207002107de0fb856c896302ac012401189620042104c2090b4115c624e85708bbf118c2ef46b783721ada1c1c45d07050bf61ad82fc88e711cc3a5472f806a1cba361c6c3005d16e601a85b88f0f012401d478583e607123c1c1bf0a251e061bf85128eff06e413f81e68efb08940eb477b896e14ba117c549045d1de607481188d530e1c35445af84ee14d22b3c4b101ae06641b4844d0b5e171c2b342fd854e0bf23bbc3e9076d1a261c786888eeb015c0ec477381ee1af2348c5170d2211b23b8c09b04ad1ca602484028dab1ca41b544a989521b523b7c09b08351db615282d28e970a943a54561812a024c018806e81f301441d140138b9a1a040f1805f00ba077c05e85d50ab60b840c285530ad603e42b080128ecf075c0e980b50ecd1dae0d981d304db09ac13680248ed306d422f81d703a611ec23e80b506921d9e0bd80248ecb06fc3b1c1c100191d861c7838d00191d7e1a580b9004919e60d986788ebb0ddc1f784528eb71304098848e8eb309ec29a475788ba1d5622f800c8cf301440ea45a58cf21a44253435d87020d743664395877a010c3a885a507291d4e0f981de8ea30354211844a8e9f02d402a474d8636197a3a5c34905a51d261fb80548e8f0fdc046470d815e0a6a35dc1f90e1a1462353c101039101c602e8070832f1aec1cb40418082065a2dcc0c300d1065e15c85b90d4d03fe0cb80ff02811d1613f85348e870fc42a3852c8e830f0428d42798a9a09e239fc5450b190f1e21e853284bb09740e2816505190a3e098849084bf15041e3825f01aa0a3a39ec4c1091d1cee2a3853284e707cc139806103c116562a58532851f146c2ca828e8e731314297401180820042353c10109621a9a36fc35b09250ebe36f83ae8e6f0e041d3439380c20eb219bc3e900cd0cd61e08394813f0a4404f828c81430cd419b8392813b029c14780a1013a0e52053c0a701460e5239ac1a103251a0e21c85368b4312bc08086830a31165e2d085968023040400881c88e6704940a0435d86ba106a227c0e301ba113c05f853688d3022c060c0c101c1040e08184688aa70b8c172855282df094c0b782588e63044c23d46b784fe0942111c2230d6d1cbe06180668e5b0f041d6472b86160a8416946d7870210941d144ab89561b5a394c01d0b451b6e1f784250702050a31ec4bd0a5d083610680d7052101961c383ed00c9161e151833b05a5) (ReplayFast.packedGroup 6 0xb3e21e86d28597041c23782cf0f76026c16542cf8972041c23787c50ede0b2e3ca8512828f051c0c94107847e041a080c1010c0d041e1c785110a760034207869d07d903d611f81b301ea041c1a3839f0b6a09b438c8674820f03d41c081b3020e0b3c165831b073a149c2c381d70a261dbc075800c859703d41c081b30746013416880f507020b3c11f83a3059613242c38381018e06cc21e851301e61682165c04d00a60b2a168c69500190b3e0d9822388de144a083c0f50702088c18d839d059e161c264876f0962041c006838105a1041e0d984e1079e041c00643cf89c21df421d8402859f11dc1678674844703d41c083a30446013400682d183661a52165c1b3079d088e07a83810746013400680f5070208fc07c83a300a6013411182cb06760b2400c84e1018e0b441a88604859706cc165422385a206cc2378477059e17ac136822285a306cc16884d48c0b06cc083802f02be04ac0d18251039e053a26ac4db079f0b2416542d183660b3c165c26d004a088e3e6825081eb08fc07a83470c0a197c13686ed01360b2a07ac1b3047e0f3c111831b05aa11bc389876f05a2008423b84b107fe1a0c28980f50ec1088e31a82d504461354235c4c30b41088e31a82d50c2612fc258853f05ae008411f83cf0ede0abc24a87150ce219bc28b86630b9e1dd411185b701ee11aa309c635047e0f3c3ea81b306a21bc430980f30fad1a4633186710d2219ba3ebc1b30a251f56258863505ae008432a823f079e1dbc24a84dd001a041c3b781b306ba129c11183c90aa21f5c29b840f04b112c611f84b081eb1f5c3ea80f48faf091c0af853b05fe0e2a3eac0ed04b2103c29d46938d2600ba3bac4b10b3d18d60d98634844706cc13282230ee918d6378846f047e144c309c7610a7610f4207869d005d133e21c84ce860b14fc33883050cdd12c621c853a859711dc0d982cb04da19d412886ed0f9a12c21e7c1b306761b3c136847704a21bb433a809b0962057430943bf877e18d41e786428d0707640e9822900ad18be2a386828b3f154429a43058a2e17542cf86690cae19b432d83050c810fce325862f0cad02f605e867a80ef079c03b81ee842b0fcc07c41b1836208540e947d3882e1c3c20d47d1803208dc0a747cf847e14ea3e4c54d0a691c3633486570ce6190205ac0b50e191d1e21e85388de308fc21f853a8da700bc2ef800c845707e410585e681231d1c048822b01c100d6017812f03ce07bc10e80348cc304c424944a7855e1b3c20a84390a7e19c433785170b9e16dc2534629821e074a21bc4370de118262fb83ad00ba18aa031c1ef03ce018c00645e98cae19a436986408b1f079c0068133005d15ee33086290c1113262c382d3068e1052080c1010c3509260d2850881e71194079802f01e214d427f81928483198c32086690cde195c17082030d5508fe2f48241068e0924264858f08de11dc268857b070216d40d7c28104ee06bc11f458f84820d1c12482af05ae0b4c1c0839f0b6a1364261858f04fe028a2c7c1b30cea04242c7431d83660c72264c4c909aa0b4a11fc23f0a250d863e38360849309242f4c38d0bd20a94151838d0e9a1f1e14087c68e9b107412585128c2b18940fc86148e570d8401745e9819a1f2218ec1bf0235092618e8249097613342d042498482092421282770bd2150632d866f0a8218c22f4c27f04821d341248283063a11bc166801b084a09dc21680e1073e0d1c23b8675046a02542f4866f04fe09c424a85ef0d97173434086570c3618ac0fb85f68bd30e0421d87810d960eda18ec2410492109413b842d0506038413f85b5073e1d341a382af0e560b4c18e835d0fa205dc0b687cf0bd205b40bb81b3021e1f4a3e7c4d70f9e06cc3e9c1d504ae08ec06187468fa319d413b827f0bd21f3e25f84d701450d7621d835c8ceb06cc33a47cd82ba0032124c2410c0a197c26584b90b4108fe124823f02f91d361cc874c8f970804342442988520092379c1d903a6085c02b462f87821bca0fdc5e303f618ba3e4c02b018a1c0420e467584da0762120c2410ce91e4e344861308291dbe1c7876e8ceb1e4c14086750f8f10f4017467585021e4c34486130ce90f2e31983cb0c851f1619d82a305a11e4e01587928c270a8c006460b861601a615082fa806b00d403445f98c32185430685f90c26182c2b385e48c9b0c641a08378879f0f3c32646758f8200ba314c6750c5207cc31746758cc219d23e1c5b307aa18d23e0c43d0ec210523dfc66d0c62150c32d47bd88ce198a3b5c64b0dce196a32ac30b05420b52120c2410caa1dac31f43b387660bea3b5c0cd018a1b3232ac2410caa117c23b876b005e1e4e04c80cd0e0210623b5c1bf03221a4e0af80f48cd70a0432cc283005d195612086cf0caa033431f46558832026431fc281005d147e221851e8bdf110c28c45e98a7e0612143c287050a00ba2dec66b0c7e19541e286588b4b0c6c1d144a78cc6129c336459d892603bc2894197832e145a1e1c091012602bc02c435d870e0ed217fc43d083109060df82ff07021a4c120800b06ba1354169833b06a10d7612082ff06ba025c1c0802b001610f41a8832b06b60d54169831b063a135c1da83c3099f152c22943c384fe009413b80e107461bac2b0830902121daa17fc2410786132c21e82fe86a3))) (q (ReplayFast.packedGroup 6 0xb2c12c42ff822e15cc205828104ee090c33581ab05fe0d54284440b81ce06fc12c8097013208b41e88747005d0f460d28192844706fc008847704ae13f404b8513004a104c1a6413d899a15cc0b981770216109c35b813d05a619ac22b822285a70b4c3e042cb84e209fc11f4265802211fc13282cb068706cc086834286e7145c1b986690c820b8432b43738baa170433486070c821e6431543438ec2144a165c54d0a9613342b982cb022e16d40df872104ae102c28942cb899a15cc2a58177021608bc1e88427070214c41408283001a144c017824b065e1072132c01108fe13341b98115021a11bc13682650686140c25382810595129e0d984a688df06cc1208097081200941a18539050209dc1654373899a15cc1b9846f022e16d40df84770e4209dc253c259081214e223bc1bf04ae094404b828104ee19ac01281ab06da1422237c4cd0ae605cc0bb810b045e109c1e8828105060034017832f0a120d5c1c143d18d2e088a1b9c43907a205cc29d828105060dcc017446b837e096422bc19308530264017442783821dc2202c5b5074d0a8e0d9809b05461a221f9c09b0d1205bc129841d0b6a0f4405c833d085d0f561c085b507a70e9c3a483a0863f116418f8456844715cc111811687a3109c214434785fa0ee218ec42507410c6e1d083a700a2100a16cc1b30702001c04d8689009a0a8c21581150ce90b5e0b785b485a70cbc00642bd865e00ba117c0230f19041e11783d1020d0a8e20e833d04da09063768257031e058211fc6690c0e19bc318862b041e1a12116c17704dd088e0bb825484370e3401780990839066e33a81b302da086a008c23f0a76004429e823f0a69004621d801080b309a412a401180b2066c0088347044608b423582d8845b01640cd83d2844708fc02c862f03360044218841f055e1254111824109861ef42dd85b1045909060cd85a0844700442da823f0812101411182c7005a1d8a116c65b0c82195c372866c8337016411f870480b310ec0088059083e0abc24a843f045a031a04ac08d0475016602c82c7057e0a94150809509b6138c0a6c66107d90256008839900b20a841ae823f002210242da816f037206cc02c82c7084a0e7c2168399057e002415784950b7a172c21e843f07da19341168185033e056c06081930242066c260814b029a0254120419b80360af2063c3f30cdd0166008823f068e101402c82d70eca088a02cc4090b6a00b43b1816e805b06fc0ae8258802300b41c682a3082a08fc008853d0a690046169802d05460e3420d8097018e0c6c2188059047e0f54060843d087600bc0cd8011098a1682008c3d3054a0a8423583bf09be006c29a84930a42148c28981390ac206cc2fc86410c96181c331865b002217da0cdc2a505420b1c15f82c30a260094122819b06390f5602c823f0e210c760ad84df0a26091418e817d0312124a18dc059005a0a8c1c680c7087a0c6626e802e85a708fc3178059805a0a8c1c680590829091e0be83e70a021162117c63307b619120cdc19b01e9016601682a3071a031c02c822d861610f421c802f0a8219340c24059805a0a8c152838d0836025c06382a1092a10f421d8439005e08b402c84a7057e136c33084e280b300b41c682a30836025c152843b0872031c21e802f0c9a08b41508009047e0abc24a81850182091c25f84c1092604840c68139018608bc28983ff003616f40d98059057b02340fd82bd0cdd08be260853505460e3420d8097054a0b0c012822f04010af628b85cf0b9a16dc34084670c9e189436c85f2840308041f34247845a10c415282af092a091c338869101ee0b4c15e866f0ed60c162e686b90bd10b4e012815b033e08bc0be4247845a0a9415f82c309c200940cd80f5045f0914289422d854a0a84157847705820b1c162802502b608b41178513097609143dc818902f908be24a8304845b056c23b819f02fa0914111421b84da0942100c31d04a1051e3e18516827f145c373810787aa18da07ac15b028e05f201ac1ff040217f2016c035020e03d411f82af0632086c3448415082e1e4c26a869b0e02091c34a8177005a08b426486cf063613641d1813f0e9e03c4117422d88de134409f421b8632041c387841b048a025c063876f006a03d411f82af09621a5421e802f09ba088c28980eb01e208b416b82d500460c6c26c826f0a92086c051422d855e08b418d84d907461d3c117c077014508b616984df004609bc11781a1045a1eda26ec5450bb504fe37d813e89631c3c1a8c76f00190c66083823f06321e4c26a81bf0f490c66387876f018e10f400681bf0f1200ba185c4390a7d0b2e0d585088493178c28c4035896217ac083823f0fa6026401a824909ae161c1a8802f02be04ac0d18192849300d408384b10bd60b2c07a823f09c20c643e787d3012e06fc15783ed02be09440c2826f033e064c09980a2830b15341244035820e12c42f582cb01ea08fc24a84dd09b60c6c185835d037e1f4c04c853b087a00bc0af82510872025c157853f094e0b240128267006a06122f5c10708de1e0c25844d5882a105c19d8097004912c608387d3079f026c00642cf81320962165c23f05961eec04c809b059d0e762318782859f14ec21d843d0c161b4a165c2cb020e1b3c32a876f018e0b3c20a42d1837e118c3498135005d) (q (ReplayFast.packedGroup 6 0x117c2058347001906c6141800d03030e3c1f94125828e049409e414789ce13ac04b8412824b117422f840b05b20032079c1150b6a0c6a05ec33d0839004e009866e80e31534299405384ee14e2009c013006b15342d740138cc6014c21c87ab006a02f4381849500e2138418182b3083e004c063c64b0782195a009c5170baa170433486310c96181c31580c703fe049415a8013090d01c601a80bd0e06125426b807080a700d405e8703092a092428b85cf0b9a175c2db86b90b6203cc26b80530e8a198c21886570cd218c4325865b0c0e142431583ad0ea213cc2b8835300c21592029c0f309ae02f401a80530386198c24a82490e06145c2ec855f0b9a1ae42e786af0b6e195c33486310c96196c3038509041e13cc2b883530a7209c404e826281e7125401a80bd0492060205ec053006a0e0405e8439084a16a426f8215082a026404b84e101ba116427d83390a7209b4012824d021e091a05ec03500a606cc38180f3086202f426b81b10e8a051a05ec49509c216f428b85cf0baa17342eb85b70b821ae42bb80bd0cba18e432782e10ce60b74278848700b61a3409081eb0c4903ce01a805303661c0c07984d70f5606c40a3c1470cc506c61c083cd096216ec0288011069216d40bc8674828f125428b85cf0bae16dc2bb850309a208ec109835c81e7125427085bd0a2e173c2eb85b70aee198c05ec5bd0702140c18d85b5085606c2038c377028d014e14f80350e061254038843900a501c601a8703092a16f428b807108620c12038c495006a1c0c029c6630c62186c10287ab063d00d624a854b006a10c421d80710386014c33885170b9e17342eb85d90b6e1ae42d8855f01e6135c33486630c62192c32d86570a12181c3a883ad041e13cc1a985710aaa02f413140f3892a19c40c04053836614c421d843f087a13e400884fd0a960e0428980f3055600bc052831b069a135c029826d02b60802052c40905ad01c601a843b0862152c27a849500e219c428b85cf0b9a175c2db85830d7216c40c0830309ae178c33486630c62192c32d861b0cae142430384670d4e040c1a98391014906061bb851680e300d421d843109f200442a58071053e16f4182414f80120cc201ac54b029e0cdc14380350302198c2ea85c109ae0c0c3d584950cd218c432b862b0c0e07fc092848705c6004a0c0c7ab070e1a2c38a8281005e0bb40c08007068f1a2411782a2850f06cc26b87ab09f200442a58381050e13442eb823b042615dc2e1834709620d761ae87370b36075c08485b4868f1eac345806708ed0cde0a7829f89ae08220b3c271047d053e27c801109fe152c2708167053e0e241c0814f06350a7e3d584950af614642e78337053d053e34487ab070e1a2c38a8417082a0a0412582fd068e00bc28983b500ce0b4c03e807b01d603c40a74337892a1eac2bd81670d120e04366841501320bf419b8663063f0c7c28c4337868e0ed43d5833682cf059c1c4c03506ef173c14fc5b70795059e27084f9002213fc2a585b50856059c2de80710bae15dc14f81b1821e09b42b98675036207c4112835d807a0196318865b0c56195c03285f6853f1734340829f0ba90c7e33486410c56195c158c5d50b820b8424384f10b9a1ae42e785b70b12119c158868c853f1eac29d857b04e20a0414186630cd21904017862b0cae0b841a786ef05620a7a0b3c42b0b6a10b4270868b0e2a1eac1388281063e0dfc08786750736059a18fc4e1092a15ec28c85cd0d020e04318862b0c3607843a9805b02420d1c1db8389083a0fa404d87d1020a0032159c37708720c7c26783fb078e113c01080a905510926381867080e3125428b83cd0b7a135c2688248806b152c24a85170a320f7c1dd8035020d019606b8070806b0f6433884d700ca0acc01a8620850f13e4008854b092a145c28c83bb07c212c4253835d04060bb4143853a868f11dc1a34405803e1012029c05300490f4613d83d084fb09f421f853887bf0f7c28b40658a2e14643738671006a10ec03243df87b217b437385f087b30f7c1ec864484c309842da45eb83f207822f0c0af016207522dfc4f10d1916ee1fb80f8831f063c12945a582b609422c2c6e30382144a2b9c26b021e06cc0e943e18776129c1f043cb8cc619a4320864b057216fa0a3c1470796145a1f9c1c107e5034600e85550b4619ec1b580d080a716d41c0840500a61692032c62300ca17c2284c2bb0c950c761c083ef0639140e24a85e084c7155413187270cf514060b6877889bf10943ae44db809a1cda268c3f7094d12c61dd86710b92129e1c0867688ef0ee418883b688eb104c2da858488e318340fc861e880b0e04029840488df11d4008427584d209d222bc17104a109d60dc8274882716d436643738f9214ec21c84cb087610c4205847108be1174287850d099a12542a0837308ae0c6c23783cf082511be00f816f04d6026c37944578a7610e42a0843b08621a64204826b082709640b0818d03de016c386866e86e710e42a0843b0b7a0dcc337440b899a102c138827f04ee19ac1e3853d047d102e29d843d0f9211742878757013605bc129826f004202e41a1c3310edd0bfe22e800c8597025c13742658756195a09ec01108fe0d0c09e42238bb600ba09ec01108fe09942668573027a045c0df822305fe14f42a6822d012e) (ReplayFast.packedGroup 6 0x1d0c0eb835d072a0e041fc87390036086405f853a843308a42b041d787020d7418982a90442087c10c82cf08b615e40eb800c859f0aa4167858707020d7418986fb08c20cf63b6842b06a10b3e10c822104fe06e416785250e890b3e1c083a10f6602940c042a987020d74167835d07f21dec154431383761a52167c27f0df606e423181e90f5a16e41bb42a986ba0e041fc863d0a5e13a400883a104fe06e4052853a854306e405241e7870211d20dec43d087e14c4017812f03da079c0de85dc84c30fe41ee422981c202bc05983a281f30fe41c080f900a208a413083f90452129c008852e82ef0f1c2ed817684fb11cc00841d7858e1bdc29387b2826f1d3c12a411987021f4c39b40ed8a921d6205ac0b500a9022e2a4827c806700cc21f8047850614ea014c099050610fc014802b07220ddc1c681b3082e0aa411783d8806700cc2a284dd078e00ba019c35d072a113c01981b904fe022c023800901360e3c129843d005e1eb410c8342811709fc23181370efe022c2474047872a00cc13f81b906ba011c1cb843d005e1eb4045c5230a69011e1ca803306ba140c21e802f001a04e4230848e80670d742278033086210ec21e808b098a12dc261829301da00240e0809b005e04640c782810a6a148c1a181d7008e19b433186310c0e190432d833d0bed0a4e00584ed005d03b6019843b00de0d7404584c3098a006c25b843d005e0a043b0800d0a6a118429085230fae0f0a045c033087a10ec218844f06ba023404580090382026c017818f050214d412d83eb0a7a061c0c6834309220b6c17d80ed052608a41fe4293877a19b431886570c0e196c31585f703320a4c2c983b081db089c189408d88c606fc33582ce811700cc21e835d0116116c0068761091a1f5c01782a1091e04c437b408b889e00cc21d80ed00de10f41ae802f05021d8400681fd0a6a1184153848f09b21f5c098801b011a022c020408d8936106a045c0970e3a0234060808a81db0d74073c46f001900ce227835d050e0e3c0768495098a12dc261801b072e118c0df85330a7614f429085230a260e1c03783bf0066100420c809301cd10662f080e081cf1c2407380e90926095c16d820184b60802200c01b078500ce00d809704860384049803303aa01021cbc35d096e113c1c7857f089e0e3c143802f06ba1d8400680ad08ed0e3e1438007071e026c344802f083a0cac2674287850214ea076c35d0a06118c017848f067614ec36180e701da0a1c21b40ed889e140c017835d08c6123417c86c3077e0b6c29d848f01da039c09685330a7a06fc200841904ae096c284822903ae00f4331864b0cda0e5c2d3868709521902284c4b3040318c430382010c81106604b82430d051006281802f06ba118c24682f900de123c09686c3003603b419d8533037e113c2008419012e1c7404680e101171494045441988321c8412b408d812e1c74070808c8803100437c43c387860102281c35d0afe133600682f5099a14ea280c2b30a0d0d0e26b8721068513fe0c683ea89f71b1c01744ef88220cb402c44ed85f6177a273c41105590dde1bb82588313062424744d9831a123a17ac2f5091902f604d80bd0d110aa639082a909af008438f44cf845e10bc0b080b9084d02f605e8598899b17442474397877e198c1cb80e385721902067c1a5069101ae03580e3019d129620a848d054e003224dc72104a911de17a867c88df0bac0fe42cf891e04d407682cf005d11ae344800c862714bc189815688b30a9c246433b86b61232123c41905520cec123444f88721cea21bc41d0136092c205c7570a250fee1ad8320859706fc235825104b205d416543f382e2109a1f8c32d06990fae0e086b4841f126c31c820f0cb9010632586630c82186c30380410bed0f8e0b883ad04ad0f861ef8479067e00921efc47d02f211e21eec2310e490f5e0d1812f02ad0f2e22f8782831f063c12b43b7870e0ed41db83cb05da0f5a1e0c387076a0edc17e83c087b3058412a43d78e5e0f3620e878b082d07ce0f981e087970e1c1da83b7054e0f06397841c87670e1c1da82fd08290eb60bd826e872b15242d74373812e10ba0bbc373005d0466280811902ee109a1c8c43f03610e2e27285aa8713008400f84ec870b007c08a86a4848309b4012809704810dde0b7816086e710fc141853686c3034c226435f8dc615e21aec3530b41084e26c821286a713742a283c70716151426e86590a6d0d2628587070a090d1e197834681230054048411f823e047219ec3dd0679092622e824881e70e04079434785060d82048c3f70121047e38d811e867b150c2b342418366090219cc4630b390cde21183948337008c0cd404187ae010218fc4bf0da9097e102825e860f0f8c21b40cd819a1f1a16cc45b0f1d0b5e1c28786856b0d7c1d942b382f61d7a021c04308460cd214fc43501a6112a143c50d071a1a8a124c4790e2e0ab2123c33f08f10856086876880af04343514033806602ac02b4213846214ba107c4a50c01080633681990cb617dc1838597052507ae274801083870e0421283f10741035e073800c80eb035c03a413d8ca213bc329412587d6019a05fc0bf0192024a009c013024a10f421f822308de13e429883730279049600984cd0f56049429c827104ee08fa092c12509f2152c09e850d08ba)))) (q (q (ReplayFast.packedGroup 6 0x524337414d809a012a0a4c5bd0a2e173434085cf0b6e196c31586570c82198c318861b0c0e1d4c080846d04be09cc09182b70ac904b631586630c36040435d411b891213f439541198106033402a853b05060a1c3d584c1070200bc08c835b09260ce409d4119819a14ec1c0874c81df118423b802e81af0e0420a84170d12025c121824d057a00bc006835b06561ebc01280d707cd033602a8083070210f421f829301de16d420380cd005e03d6140811b0019033623080cd07da14d40ad819f09f2064c008848b055903be21f843d052610e402a808301de00bc01c83810bb600342a684f90382026c3b78011031e0cc418d84d681df020c21c8055098212d401c80cd0a6a14f42a684f900220e0418d84610b7a1bec39b803d01dd020e01c8381010603d422d83cb0232109437f41198702144c0e08287082e0b4c21440f580aa00e42718083050e0e0407a84250b5210543448099057a071415e800d052604b436f40f580721bfc041c43d087e00bc07a845b0702144c0d981c100721bec02a84bb087216f421f843d05260a0429a800d0a7a01ac16387370742100c043804f010615440a4811708fe0464337414984ce067414b411982321044196869f00b104660d984950a3e17542e38381055a106c245824f03260654320866d029213da07ac43d00aa00e427180f50c1609f40a640f587da00e421f843d052610e41c082810a6a01ac07a800d0136046439483a081eb00e421c8381050214d4035805509c60d642308661054e106c04b80f482930da432d40f589d215441a68269034203d4012406b8b6a10ac204815b00b2154202ac38100aa05242c3806b087a10fc27d8069091a07f419e414988b60b1c1e587630a2501ae14384c90b0e05f202ac38100aa0a1c3d5806b0a760a0c017807702921054344806c829300bc1c085b5073a0516006809b083a0d541ad84910276069c283817b07e501de23082f480d701540358287070210942d484150d120264017806d8676118c169406b80721bfc02ac039070210f421f8439011a01ac02a8223005e14f42a6853100da1cdc1d08145080606e409c8076828b0e0418d85bd0e6e0e8401e840300920034230875b01df19bc332866301de03e625684af0bfd03be28f85cf0b06186c08081c880db16d4215840902b6067c1bc850104a901ae21c803908b60f7c23e80f3022e0fb409887a880ab01540358277087a023401c8439070210fc21e87370742100c0438083009200bc006846108b2144c0c4841b048a0a5a035c2770b6a10ac204805902b60fb202ac039087a10fc21c8551044500e61ae803900aa10ec178405580720fd41ae84c30a52151c385859107020e7402a828700d600ac17787310d861eac0fe813b0a1e11ac00682130292026c0368325073e00ea035c381017a01ac15f800c80d70e041d0842b001a0dec175832080ab0e041ae839d00720fd426185290a62039c0e0809b014a1eec1d0403980720d7421d821105ee0be41c0839d017a003201cc03900d60e041ae845b0a2612dc1ce87d70382003416383df08fa11e437b85b5028a09841d3873d07120152035c35d01de1cfc035858706ba0e040f580f9050e13240bec46105ea086a07cc06b03d60e041ae839d0b0e10f403480f90ede15fc24640f988561db42748011091903be01c852502ed01ae1a98381038600e40f8839500d603bc3df817d01f208c4259866d0c62196c32086070cc6186c08083690dfa1ba42e2417d8702070c03580ef074a00f41ca803903e2075c1ae817d044e1ecc0c082710cb618ac32b86410bee186c1e281f70aea01920bec39d04661f5c026857e81df00e4292853280d70e040e1803903ae01ac1d080ef01f208c4259841f072a1efc218803903e20e0432d866d0cae1904331861b02021b9437485ac81df0e041d084090b6a0e941ae839501de131411385290f6614c408dc1c1014903be11981cd017f09ac0c783ec80d710fc21e85250445012e0d9867504d605b412b403986ba0e04025806b08b612dc3bd82c70a260e643dd8039001a03bc247406b8702012c2c3835d00d6046c1cc839d0f261f0403480be823707ac29740bf87020d741ce858707321dbc1f68281001a14d429081fc816f118417d406b8a8a17ea025c35d07020e74025845b096e1dec28987d707be0fe40e086f70b6a079c3d482d3087e04c4017404b80d610f421f8319016e01ac0d6835d087a10fc05f8381073a1d0c02587d70b8615fa025c1d7019610fc21e83950702046c0e0809b005e00ec0c78281009605bc137411b87020d741ce811b07760e541f682810a6a003429e852108c211640fe84d903120b6c0be855d074d05f627484b30b6a08040be41ad870214b41d08531014a07040d987b2817f131439c802f02621e5c2488461056901ae35081d7016e0064106806b07020d7410f838106ba0e740eb81e7036206b205bc74303ae0d741ca838107f202fc39c80b7087e006c0608560835b13a408d853b0afe06ba035c35d050e1d0c1ca8381098a14ac2a281ad025a06c4006806b08c210b425241b1870200240e0809b036201b4344839b007501ae0068461099a0a0c04c806a841b02fc3a1835d070218f439c820d043f1f5c2e181f4841b0e041ca87b3030209c433686310cb6181c33185f70c36083417384aa817f) (q (ReplayFast.packedGroup 6 0x1c8c315403180460e040188019059a136c0d9840a8063008c1c08019059a1cdc0a183f70612106c1f6843b009e035401c803d0a2a0a0403c8073038200c40c7825b006a15f429a4035806a1864115868e806b00d42e78517093e146c30b81f90c4d01ce166806b030e057c0ad87370702050c1fb830900aa021c3a7800d015e09d414b824909a608e2027c4b90231003e06b85d70aee173c2c1866509a605440ab80f7001e013c0e486110bca0174039406b87d601aa011c039004619ba088c26d0289043e0d980a4820b10242da802d01e901ae1c083a10e6e0fdc1848136804710fc21e802f00d6008a079c1f5019901ae01c828100d614d206ac2a70601033617582ac810f00841648054804710fc21e802f087e10f414080230366021c136814504a2056c1204087870200640d982c909b616840fa8512806b160c043861a804701e401a83810046161400c843d087e09a40a2800d057e00e424b843b08620e041d0805507760fdc04b851704ea173435c86090279008e01a80230031021e11581c680470b240118021070216141ea4079807201d6140859e80ab0e041e94035850210fc21e8019007214d42a8807500aa0cc4134803480ab1544011811f05a200340e0809b07d6063c0c68187052a0154104407587020afc175846109260ab40c684ee80ab131c0a8404f8c46179c03a861c806b1dbc0a44019806a013c01a80190a7a00e40298540803300d400c804f80aa16542d04019807219bc00c8095003201e40d98781009e10ac13685b5006a015401c811b00261eac043876d06fe0f041cd867503aa043c11d407980f2006404ac2770e29021e1c081470796033c006845d058e0f7a03cc035009e16d402a801902361eac01c86690cb61904318861b07b61284102851d0b9e17542e685830ab61a043158079010e03dc3318785022208fc303828b0e65021e318861b040a19041ed80550cd2128428e85cd0d021dcc03cc62b00aa186c318803907021c54138823f0ea617ac0d3812100b61ddc3e84051834e043c0ac401980aa00d400c80710b410066027842b0b6a10b401c801907320e7c02881b304da066c025867503aa0a0c13f80c3021e038400d809480a3013c00c80390b7a16d401a80550262004c028827104fe1994043851b028e0b1c2e680790d020332067c09b017a10741aa850702d605d421340cd8cae18c4315861b001a07dc0f981c1013617dc02d82d680a3015401c8013006a06043d58087028e0b1c03c800c803300e42de804f085616d4216803500aa04c4009805104fe03341368019028e03cc2404019836616f400c851b01ae07c433c40198baa170433486570c8218c4315866305c207fc3cc86ab0c0e04840d38629021e054c1128018819b015401c8013006a021c0a383df09021174116816d084e1d52043c6650a3619a432b86410c56198c04282b0809f00d402a8381082a105c17e804f07660ee41f487ab0e5d013e02a80390262004c1c08035082e105404b808700e2013a043c3810b0e1e4c26a84eb00f3117c085847a809f00e40988381063600d420a804f082e026404b868900aa004c3d5805104e2092c017832b05a6009411f81a7020a01e2042c499094218e203cc3810e6e0e84289830901e202140a94051806a14ea027c287006b015401c843d087e10e40988035085a16d4215837900a214f42a0802f0352013c13d8185056613ac0b8829909c2052c1e84051807219bc09880550072004c21c843d006a16d4028854d03520d22028c13100aa00e40098439087a00d421583790b6a058c216841f087616f421883ed02fe067c1a485070a620acc275817102f2064c06685170a36180c0f8812f01aa035c02881da806b10fc21e802f006a14f42ed4035807200d4337404f8a9a033a01ac131006a0e04027870f0f761dbc03c82c70796003203cc13100aa00e4009843b087216f421f843d08620e0403c81b30a260fb43b68473054a119407882810682141c0d180870b1e07bc10b85dc810f083c043851680f3025c09880550072004c21c843f087a01e40dc802f029a0de40a08024829b0b0c26b8149828a003203cc055007210ec21c8148809f04c402a8039002610e421d838100f20f2c39b83a10806013c02484eb05fe11e20a0c19f028105262de84310cca146c043c5d50b9a170435c808682830d242838531075a115a043c6690cae190431582e1094219cc16e85bf090d01e621c843b00720e0418d80550b7a10fc21e84310e6e0e842018079010e05020a2c1bf005e057c3358250828319a432b86410cc618c4017861b0ab20b843398281040a173435586b909e2048416e81ed0d1a18aa089c225022504c62d0805582620154381854d0a7a1c54138803908760e0414387ab0d1600bc17c83b9076a016c1f485690e5e050403384170826001c215814500961254260866f0bde173434086310c3607cc315413180aa04c418382f90cd61c52098c0550876046e01c86fe8233116c19d870108f20e241f040d78406146a06ac51b08e212b430a40cd8bae16c4320865b0cae18c42258449053e03541b38364816f15343ac40838262123c05b849080ab00e41c08055092a020c25a84c1019a0a1c3d5853b0a6609c414182770a7a152c27c801101ae16d4215816301de0464231811b081a0cc4006834f029a) (ReplayFast.packedGroup 6 0x104412c4041807210f4020804d0d8e013e07380098012001c04d81c10686063a020c007087600e421f843d05261d8402580408037006c21d800707fe10fc21e856101c202a405780210166110420d814f0b9501061408041037204e437d846100c5010611a80410063006c1ff856101c202a405780b1088200c4129404b8982020a01cc007006601d201bc0fd0d7900c601b85ca805b116c16c84b9026a12343b082eb03690096346802385ca1abc19b827300be154c33d80e501f610842aa80a108910066263828e802f1444207869d0ec1002e15282d4800f006401180070872152c26f4007800e00e42a0853d0b5d001e003802d001600942da842b0032005c15f839f0cea012c08483ce802f006400584d1004a10ac2da80070072008c02681b30f5600c402781b304da01e40178371002e19d406e81730a0d005e2e4803d0736005c194404781ae19ba012c0390702002c00c85bb000e105401287010e6a172416481b30f2613543d5826d021207640e9803d00a9009600387ab001606cc39b803d07020e841dd801901b610142dd84150072008c026804706e20cac1ad8323004a09b400bc0170c5201560f88118808f0e0420b80990c7e14ea005c007001600b603880228017006400580390046001c02687ab00aa10b42da839f008e0164016804f0b9201ac29d40598f56008c00c838100b20a040178735018601bc0e083e3019d01663d581810e2a01ba02ac0070f56006400582cd055e00e4011804d0702105420b86890e020d6c03683710e6a01542e4830900b201ae138866f0d96035a02cc38109aa1e4c0ae81bf00460064128817b02ea0c5c1d1405587ee0c9c00a80a2801f02fc20e400b800e008c00780710015003e01c8023003201341c0814700b2120435885b502161174067800c801700e400c8023009a001c00587ab00aa0204027800f008e01aa02ac02300320e04039805480d7172411b85b5009a00bc1b8806b034e141c0bc808902a101ae00b832305de0ba400681bf02ba19bc035825b02ce0942044c1210cde035c2e6868101a9020600380390032008c026838107ee0154023808080ab02f404d8055083902060038023003200e4026800f07ee02043d5842d07020fdc070802f06e20ca4190801505b60bbc0448735046a00f4037808e811319bc33186030c3619a408086070b0218aa040c381082a105c04c802f00ab0dc41fd404f80320f941db402d81c20fdc048400f800e0a1a005c00700b20062003c00b087a10fc017800f0e1e001c016876e809b12fc009400f8016008c00c800f0996001c0db84db009a16d406e804e8093178c28d400f804610f421f800b005e10ec00c8381000e06dc26d804d09a216d420483a5007603740cf80cb06be12fc09c80550091001e005800f000e10f421f802f001203d2007c43d001610fc007802e80ab0c34283400f8012008c00c809b0ede0704140825306620dd419f818509ad002e00c800f05920afc005843f087a0444006400f801e0fb2027c1150901012625f8490801f002c007802d8502043a007c00b080a10fc00c84d101be008c39b800f0a9a069413d829d039e0a6a007c00b0e6e0064268843b0bba00e4258803d050206cc00781e903de073c0c68250801f19bc06b82030091002e21f843d005e006400582bf001a003c2da8409050200b2007c023016e002c00c82bf001e003200fc285026606ec0f7400f8f76006416682af087e10f41408145012e057c11682cb05a204cc09580a2801710fc21e802f087a008c00c8381003e132c3ab879b08fa0e2c1ef83bb07ee16d439b83090e9e106c198800b022e068c007854d04f602d2007c5b50e6e008c0d18309007a00e421d80190502174c12a8237031a003c337401f8046006401c8381003e10b42da8407033e0154009804f0a9a09ec28282b305320a6c2fa808901020e92027c01f085a03040274093843a00541eb4091812208d4047405583ea0152027c023003e16d40cf8407081210ec00c803907020a04027815b014a04142e582550326143c07982ad0566048400982db0a0e0c3418787b3012607c4331866f0d5619a2043c1510e36064a035c6030259015606686c1026a003200fc43d087600641c083a100aa021c39b83f7003e1d3c055841b0662002c15582a7023a0e0439b803d00320e841fb83bb004600e4140806b0ba614d40c3818d0a9a0df411b801302a207ec08cc66f01ae012602485d681bb0acc24e40d58cae17dc30d862b04161b6203fc2850f69008e00c80390702008c29e830b0a7e10941f7841508a60dbc380831c804700641c08023084a10e41f785a90db6105427480d50e020044015836f06b6114c22a83270a9e02a406e807f0dad03de00a813a81ab008c18e8018817f0d6c15383cc80f30a042d2407380320f941fb8007036101661c084170d12025c02a4031850602640b74023823600e43378031004610242da81b3017d01262bb8064804700c4204842b0b6a006401182cd009209dc02c80a502da05c4287847e809300c42da801900460b3421f843d07020124017828102b60fac3d984070b6a006416682810eae04141ef8311070501260188049009f09fc15040498062008c21f843d005e0064166838107ee0e940248407087e10ec01c82810eae04143cd838309a60c543758218806b))) (q (q (ReplayFast.packedGroup 6 0x4c11780970136092c1218005085e0ccc1a58507032a06ac083851301d6199c1e4851b0b9e17542ec86690b6e17042af8631010a121c148809f0306196c069867b0cc6186c3d08554802b001c0008387001202b4001802b00221acc17c80ef04ee0ce4002c0110012001c0068689045e05841518721084d000e0048011000200bc38a83870192031400786a88003000400480710dfd000633780230cae18ac0038671006a00543368013007a18c400c866d03fe1d042e686810012196c334801b003a128c303853b04e2000c20f868905a61d5c0df800102521d4c0f2861b00ba007a000c1ff0e82173432d84a30c0e175c2bb868100020194089861b09061d4a001c1ff0da213cc000c1ff0e82173c35785d90abe02742e686b9002e00b434085830cf6155c3ce856d0002000c022825d000900760ff87410cb6173c35785d70aee0024279853b04e200840328335083e1a241698757037e007430d87cb0226181a010c1ff0e82173c35785d90abe02742e686b9005a005c279867b0aae1a043ce856d00020074022401b80220024003802f0052026414181bf08be0964129824701d202e435240198c6218ac0ff87410b9a1ae42e786af0bb2157c2db86690012196c331802d002e126415d84f30cf615ac00d80190a7609c404e828d04c6059435e40158cae0024018853b050609c40038011007a00e424a802f00ee005411e8021006e19943a085cd0d0200ec31840158022002429d8283005e1254004853b04e2001c31586630f46162c25680250bee19043b0801505de0dc405683228073001c33880310c62001c28b85cd0d0200f4004853b050609c40088039096a08f4010802f00ee00ea01bc45b000e00da01dc12108b618ac2c587530bee186c3b2811300ae04ea01cc0090a760a0c00885170b9e16dc3318467005e18ac13882af05721904026831f0ece0bbc1b8858b08c60c8c07b85f6806f1f5c351810d0ec100d627a80318aa20024299402380121eaa00ec7410b9a1ae401680170b9e1abc2ec855f0bae16c434085d50b82160c021801d0046049c0ee825d007d008e24383a9004500b617284330755009623186f48043116c3c8401f822617da00ec3af090a078a00dc2bb0206010c2aa40198a2e173c35780a70ac605a435e4017886a0e4a008c2810a76002621f843d005e0024076866f0876195c21d8011000e19c4004827b02fe10c400b854d034a004c13c83450a160d8c325801b03e2006428d401b84d20a6200cc2890b9a175c35c85b10e5a0eac334865b0c560b94224844d0dba018421180d8802f1684008c43b0cae19bc01e800904f6005c05b843d087600443a085b303e21254046801901ce0fac0e0809b031a061c3d6867f05b2021c2214019892a020c259845b091e04e422181b30dc1004601e8007001202dc21d867104f60a2421885cd0d720eac16d85df0036004407384ff0921004621885cd0d720eac16d8019097213a400882090bbe06cc33f809b00a9006e338865b0b9a1ae41d582db0e5a175c2d885cf0b6e05fc33686410ade12a41b482df0cc6113422d80bb088e00d406c4009887a00e4004835d0e0a151425e81910316002e2c6849106920c3428540098cde10ec32b800700720a0400d83030876002c009867109ea10fc2188009036600ec00e864b003e1d042d981f10c06068c01680d700de0054103805102b20634095824104a200840e88468803f0a040d9864b0b9e17542e685d70b6e156c35c85b107561cb402d817f0c6219a432d86630ea20b9424c82bb003e18ac03f81e903de181c0f88217024203fc06885f6803f1264172805f00c219ec2a980370aa9007601d843f087a1d5c1c5838502220902004c0070072006c21d800b002619c4325800900921d040f886650e8a024c0de4009801610ec01c8007086213d4338864b0b9e173435c83ab0bae16c432d872d00b60b6c34085b700360c0c0bf861b0c6219a419b82e505c600743318009004a18aa004c43d00820a0400b81b9003e00240f7800d031a0b042738258803b126415d8103003a15542d1867b06d60d8200dc66f0876195c01e801b03660a0400380390876002c0098671087e10f42188047060a1d040f8821500620fac12882590eae003413684090d92139416283f080630a04338818d030e1dfc06b86ad0061011e1828517010a18ec256865c807b001c325401b8cde10ec21e86570012001c218843b0016006c338803d00921d040168664807b001c21d800b0ce2173435c803c808300243ab403d887610c42f4402d837204bc3d3401b8c921914321862d0c8e18cc30786bf0b9a1ae43cf400b807210f400584b50d8e006c016804e803710ec01c800b096a116c2478139000e10f424682db0d8e1d843ad8671086201a402085130d8a072c00d803d008d010621e843b0072002c25a845b091a01a4363875b0ded002e01c804100160134363803b01cd00f62e686b904c900ee140809b07d61bb40c3826d06ea141c159833f0edd002e331843b0cae001c21d8041087a00e402582810c9610fc1498671007a002c33780f90075002e034800b091900f6003843b008210f401c82810c96176c21f82930ce2125427c80110cde00ee0d98761086204fc2e686b90e5a0eac02d82db00aa026c01d803d01c6065a02ac76103ea003424982ad031a) (ReplayFast.packedGroup 3 0x261c380010872105c0078451076900161c3800108721aa409283b48007000421c82868003000429e800306ba0f1c002802f087e022c35087be800b14f43ac85350322062c3df84bd0015000e00183ed0002150429e8052800700042a0853d0eb1000600080070065000633780090f56000404a8001001a000c38a8387001210dc1e5832f000900360008095000200241c38011076a1aa4001802b002a1614033807d00f61c5437f8271002600340df851301d603c40aa823e801b001c00682d3065e0d1c20e836d06e5004600a800700060d3c00083870022002416d82ed06b60bcc1ab87150dfe105420e827104ee)) (q (ReplayFast.packedGroup 2 0x19b43a580030016001c0048099013600bc17c80048017000421c87aa800f14f400380010c96195c2a786310c5607fc3a085d90abe173434085cf0d5e16dc063854b0cda000c21c84450a7609c4141809d005e0d3c0f081df0ada0184090800d0c0e1ec43d4800a801b066409180270521002e32084a90cc5) (ReplayFast.packedGroup 0 0x84390e7619bc0bb80010a96)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok960429 : (runProg 5 (evenMask 217) (s960429,get4 s960429 0) p960429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h21 h37 h49 h53 h54 h122 h123 h126 h181
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u117 := (R u53 Z2700 53)
  have u55 := (R (R (R u53 (R (R (R Z2723 u21 21) u37 37) u49 49) 53) u54 54) u181 181)
  have u61 := (R (R (R u53 (R (R (R Z2725 u21 21) u37 37) u49 49) 53) u54 54) u181 181)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u61 (R u57 (R u53 Z3110 53) 57) 61)
  have u63 := (R u61 (R u57 (R u53 Z3116 53) 57) 61)
  have u45 := (R u61 (R u57 (R u53 Z3122 53) 57) 61)
  have u29 := (R u61 (R u57 (R u53 Z3123 53) 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have u93 := (R (R (R Z4088 u29 29) u62 62) u126 126)
  have u109 := (R (R (R Z4138 u45 45) u62 62) u126 126)
  have u127 := (R (R (R Z4167 u62 62) u63 63) u126 126)
  have good : Claims4 f s960429 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1384,Z2271,Z4041⟩,⟨Z565,(R u127 (R u93 Z1575 93) 127),(R Z2593 u122 122),Z565⟩,⟨Z860,(R Z1798 u67 67),Z2904,Z860⟩,⟨(R u55 (R u7 Z1120 7) 55),(R u121 (R u109 Z2096 109) 121),Z3563,(R u55 (R u7 Z1120 7) 55)⟩⟩,⟨⟨(R u70 Z278 70),Z1411,Z2340,Z4066⟩,⟨(R u6 Z648 6),(R u65 Z1670 65),Z2655,(R u6 Z648 6)⟩,⟨Z898,Z1846,Z3095,Z898⟩,⟨Z1194,(R Z2164 u122 122),Z3658,Z1194⟩⟩,⟨⟨Z437,(R u93 Z1456 93),(R u127 Z2425 127),(R (R Z4111 u62 62) u126 126)⟩,⟨(R u71 Z721 71),Z1722,Z2680,(R u71 Z721 71)⟩,⟨Z973,(R u70 Z1944 70),Z3283,Z973⟩,⟨(R u121 (R u93 Z1261 93) 121),Z2226,Z3789,(R u121 (R u93 Z1261 93) 121)⟩⟩,⟨⟨Z493,(R (R Z1505 u29 29) u62 62),(R u121 Z2528 121),Z4150⟩,⟨(R Z789 u72 72),Z1754,Z2697,(R Z789 u72 72)⟩,⟨(R (R Z1053 u69 69) u117 117),(R Z2005 u119 119),Z3351,(R (R Z1053 u69 69) u117 117)⟩,⟨(R (R Z1345 u25 25) u59 59),Z2243,Z3881,(R (R Z1345 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1390,(R u109 Z2306 109),Z4048⟩,⟨Z572,Z1587,Z2623,Z572⟩,⟨Z876,Z1825,(R Z2909 u119 119),Z876⟩,⟨(R u71 Z1142 71),(R u121 Z2104 121),Z3570,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 Z311 71),Z1417,(R u109 Z2359 109),Z4074⟩,⟨(R u70 Z661 70),(R u65 Z1684 65),Z2659,(R u70 Z661 70)⟩,⟨Z916,Z1851,(R (R Z3099 u122 122) u123 123),Z916⟩,⟨Z1204,Z2188,Z3713,Z1204⟩⟩,⟨⟨Z451,(R u93 Z1465 93),Z2456,Z4120⟩,⟨(R u71 Z729 71),Z1730,Z2684,(R u71 Z729 71)⟩,⟨Z985,(R u70 Z1950 70),(R u127 Z3297 127),Z985⟩,⟨(R (R Z1293 u25 25) u58 58),Z2230,Z3830,(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R Z522 u67 67),(R u93 Z1510 93),(R (R (R Z2563 u49 49) u54 54) u58 58),(R (R Z4156 u62 62) u126 126)⟩,⟨(R u65 Z824 65),Z1773,(R (R Z2800 u117 117) u126 126),(R u65 Z824 65)⟩,⟨(R u6 Z1074 6),Z2028,Z3380,(R u6 Z1074 6)⟩,⟨(R Z1371 u123 123),Z2253,Z4019,(R Z1371 u123 123)⟩⟩⟩,⟨⟨⟨Z161,Z1394,(R u109 Z2317 109),Z4053⟩,⟨Z577,Z1612,(R (R Z2645 u119 119) u123 123),Z577⟩,⟨Z884,Z1833,(R u121 Z2944 121),Z884⟩,⟨(R u71 Z1153 71),Z2135,Z3613,(R u71 Z1153 71)⟩⟩,⟨⟨(R u65 Z396 65),Z1421,Z2382,(R (R Z4100 u62 62) u126 126)⟩,⟨(R u70 Z673 70),Z1696,Z2663,(R u70 Z673 70)⟩,⟨Z931,(R (R Z1901 u69 69) u117 117),(R u127 Z3247 127),Z931⟩,⟨(R u121 Z1246 121),(R Z2195 u59 59),Z3762,(R u121 Z1246 121)⟩⟩,⟨⟨Z463,(R (R u93 Z1476 93) u125 125),Z2473,Z4126⟩,⟨Z746,(R Z1741 u66 66),Z2688,Z746⟩,⟨Z999,(R u55 (R u7 Z1977 7) 55),(R Z3316 u126 126),Z999⟩,⟨Z1312,Z2235,Z3860,Z1312⟩⟩,⟨⟨Z550,Z1534,Z2571,Z550⟩,⟨(R u65 Z834 65),Z1780,(R u55 (R u53 Z2818 53) 55),(R u65 Z834 65)⟩,⟨(R u70 Z1093 70),Z2043,Z3386,(R u70 Z1093 70)⟩,⟨Z1375,Z2261,Z4024,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1405,(R (R u109 Z2326 109) u125 125),Z4059⟩,⟨(R u109 (R u93 Z622 93) 109),Z1635,Z2649,(R u109 (R u93 Z622 93) 109)⟩,⟨(R Z894 u66 66),Z1837,(R (R Z3074 u58 58) u59 59),(R Z894 u66 66)⟩,⟨Z1181,Z2154,Z3619,Z1181⟩⟩,⟨⟨(R u65 Z411 65),Z1425,(R u127 (R u109 Z2411 109) 127),Z4106⟩,⟨(R u70 Z679 70),Z1707,Z2676,(R u70 Z679 70)⟩,⟨Z942,(R u70 Z1935 70),(R u127 (R (R Z3261 u119 119) u125 125) 127),Z942⟩,⟨(R u121 (R u93 Z1255 93) 121),(R Z2222 u123 123),Z3780,(R u121 (R u93 Z1255 93) 121)⟩⟩,⟨⟨(R Z472 u66 66),(R (R u93 Z1480 93) u125 125),Z2485,Z4144⟩,⟨(R Z760 u8 8),(R Z1745 u66 66),Z2693,(R Z760 u8 8)⟩,⟨Z1003,(R u71 Z1993 71),Z3324,Z1003⟩,⟨(R Z1320 u122 122),Z2239,Z3864,(R Z1320 u122 122)⟩⟩,⟨⟨Z557,(R u127 Z1567 127),(R Z2588 u122 122),Z557⟩,⟨Z849,Z1789,Z2896,Z849⟩,⟨(R u70 Z1102 70),(R Z2059 u72 72),Z3472,(R u70 Z1102 70)⟩,⟨Z1379,Z2265,Z4032,Z1379⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1385,Z2274,Z4042⟩,⟨Z566,(R u127 (R u93 Z1576 93) 127),(R u55 Z2601 55),Z566⟩,⟨Z863,Z1799,(R Z2906 u119 119),Z863⟩,⟨(R u55 (R u7 Z1129 7) 55),(R u121 Z2098 121),Z3564,(R u55 (R u7 Z1129 7) 55)⟩⟩,⟨⟨(R u70 Z279 70),Z1413,Z2342,Z4069⟩,⟨(R u6 Z650 6),(R u65 Z1673 65),Z2656,(R u6 Z650 6)⟩,⟨Z903,Z1848,Z3096,Z903⟩,⟨Z1196,(R Z2166 u122 122),Z3696,Z1196⟩⟩,⟨⟨Z440,(R u93 Z1457 93),(R u127 Z2427 127),Z4113⟩,⟨(R u71 Z723 71),Z1724,Z2681,(R u71 Z723 71)⟩,⟨Z975,(R u70 Z1946 70),Z3284,Z975⟩,⟨Z1269,Z2227,Z3823,Z1269⟩⟩,⟨⟨Z503,(R (R Z1506 u29 29) u62 62),(R u121 Z2529 121),(R (R Z4151 u62 62) u126 126)⟩,⟨(R Z791 u72 72),Z1760,Z2699,(R Z791 u72 72)⟩,⟨Z1057,Z2011,Z3372,Z1057⟩,⟨(R (R Z1346 u25 25) u59 59),Z2250,Z4015,(R (R Z1346 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1391,(R u109 Z2309 109),Z4050⟩,⟨Z574,Z1589,Z2630,Z574⟩,⟨Z878,Z1828,(R Z2910 u119 119),Z878⟩,⟨(R u71 Z1144 71),(R u121 Z2106 121),Z3572,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 Z312 71),Z1418,(R u109 Z2360 109),(R (R Z4075 u62 62) u126 126)⟩,⟨(R u70 Z664 70),(R u65 Z1685 65),Z2660,(R u70 Z664 70)⟩,⟨Z925,(R u109 Z1880 109),(R (R Z3100 u122 122) u123 123),Z925⟩,⟨(R Z1210 u72 72),(R (R Z2191 u41 41) u59 59),Z3716,(R Z1210 u72 72)⟩⟩,⟨⟨Z454,(R u93 Z1466 93),Z2458,(R (R Z4121 u62 62) u126 126)⟩,⟨(R u71 Z730 71),Z1731,Z2685,(R u71 Z730 71)⟩,⟨Z986,(R u70 Z1951 70),(R u127 Z3298 127),Z986⟩,⟨Z1297,Z2231,Z3854,Z1297⟩⟩,⟨⟨(R Z524 u67 67),(R u93 Z1512 93),(R (R Z2564 u49 49) u54 54),Z4162⟩,⟨(R u65 Z828 65),Z1775,(R (R Z2801 u117 117) u126 126),(R u65 Z828 65)⟩,⟨(R u70 Z1086 70),(R Z2034 u8 8),Z3382,(R u70 Z1086 70)⟩,⟨(R Z1372 u123 123),Z2256,Z4020,(R Z1372 u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1395,(R u109 Z2320 109),Z4055⟩,⟨Z578,Z1613,(R (R Z2646 u119 119) u123 123),Z578⟩,⟨Z886,Z1834,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z886⟩,⟨(R Z1158 u119 119),(R (R Z2138 u41 41) u58 58),Z3614,(R Z1158 u119 119)⟩⟩,⟨⟨(R u65 Z399 65),Z1422,Z2387,Z4102⟩,⟨(R u70 Z674 70),Z1698,Z2666,(R u70 Z674 70)⟩,⟨Z935,Z1905,(R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127),Z935⟩,⟨(R u121 (R u93 Z1249 93) 121),Z2201,Z3763,(R u121 (R u93 Z1249 93) 121)⟩⟩,⟨⟨Z466,(R (R u93 Z1477 93) u125 125),Z2482,Z4128⟩,⟨Z749,(R Z1742 u66 66),Z2689,Z749⟩,⟨Z1000,(R u55 (R u7 Z1978 7) 55),Z3319,Z1000⟩,⟨(R Z1317 u122 122),Z2236,Z3861,(R Z1317 u122 122)⟩⟩,⟨⟨Z551,Z1540,Z2573,Z551⟩,⟨(R u65 Z837 65),Z1783,(R u55 (R u53 Z2819 53) 55),(R u65 Z837 65)⟩,⟨(R u70 Z1095 70),Z2045,Z3413,(R u70 Z1095 70)⟩,⟨Z1376,Z2262,Z4025,Z1376⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1408,(R (R u109 Z2327 109) u125 125),(R (R Z4061 u62 62) u126 126)⟩,⟨(R u109 (R u93 Z625 93) 109),Z1637,Z2650,(R u109 (R u93 Z625 93) 109)⟩,⟨(R Z895 u66 66),Z1839,(R (R Z3075 u58 58) u59 59),(R Z895 u66 66)⟩,⟨Z1190,Z2156,Z3627,Z1190⟩⟩,⟨⟨Z417,Z1426,(R u127 (R u109 Z2420 109) 127),Z4107⟩,⟨(R u7 Z691 7),Z1710,Z2677,(R u7 Z691 7)⟩,⟨(R Z945 u67 67),(R u70 Z1938 70),(R u127 (R (R (R Z3263 u119 119) u123 123) u125 125) 127),(R Z945 u67 67)⟩,⟨(R u121 Z1257 121),Z2223,Z3782,(R u121 Z1257 121)⟩⟩,⟨⟨Z474,Z1481,(R u121 Z2516 121),(R (R Z4145 u62 62) u126 126)⟩,⟨(R Z761 u8 8),Z1746,Z2694,(R Z761 u8 8)⟩,⟨(R u93 Z1032 93),(R u71 Z1997 71),Z3335,(R u93 Z1032 93)⟩,⟨(R Z1321 u122 122),Z2240,Z3866,(R Z1321 u122 122)⟩⟩,⟨⟨Z562,(R u127 Z1569 127),(R Z2589 u122 122),Z562⟩,⟨Z850,(R Z1794 u67 67),Z2897,Z850⟩,⟨(R u70 Z1103 70),(R Z2061 u72 72),Z3479,(R u70 Z1103 70)⟩,⟨Z1380,Z2267,Z4033,Z1380⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1388,(R u109 Z2303 109),Z4044⟩,⟨Z568,(R u127 Z1578 127),(R u55 Z2613 55),Z568⟩,⟨Z872,Z1820,(R Z2907 u119 119),Z872⟩,⟨(R u55 (R u7 Z1130 7) 55),(R u121 Z2100 121),Z3568,(R u55 (R u7 Z1130 7) 55)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1415,(R u109 Z2356 109),Z4070⟩,⟨(R u6 Z651 6),(R u65 Z1676 65),Z2657,(R u6 Z651 6)⟩,⟨Z907,Z1849,Z3097,Z907⟩,⟨Z1198,(R Z2167 u122 122),Z3708,Z1198⟩⟩,⟨⟨(R Z442 u2 2),(R u93 Z1460 93),Z2435,Z4115⟩,⟨(R u71 Z726 71),Z1725,Z2682,(R u71 Z726 71)⟩,⟨Z979,(R u70 Z1947 70),(R u127 Z3295 127),Z979⟩,⟨(R (R Z1291 u25 25) u58 58),Z2228,Z3827,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨Z510,(R u93 Z1508 93),(R Z2537 u117 117),Z4154⟩,⟨(R (R (R Z814 u21 21) u25 25) u49 49),Z1763,Z2791,(R (R (R Z814 u21 21) u25 25) u49 49)⟩,⟨(R u6 Z1069 6),Z2016,Z3373,(R u6 Z1069 6)⟩,⟨(R Z1347 u59 59),Z2251,Z4016,(R Z1347 u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1392,(R u109 Z2311 109),Z4051⟩,⟨Z575,Z1609,(R (R Z2641 u119 119) u123 123),Z575⟩,⟨Z880,Z1830,(R u121 Z2942 121),Z880⟩,⟨(R u71 Z1148 71),(R u121 (R u109 Z2107 109) 121),Z3598,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 Z313 71),Z1419,(R u109 Z2362 109),Z4091⟩,⟨(R u70 Z668 70),Z1687,Z2661,(R u70 Z668 70)⟩,⟨Z928,(R u109 Z1883 109),(R (R Z3101 u122 122) u123 123),Z928⟩,⟨(R Z1213 u72 72),(R (R Z2193 u41 41) u59 59),Z3759,(R Z1213 u72 72)⟩⟩,⟨⟨Z457,(R u93 Z1468 93),Z2460,Z4124⟩,⟨(R u71 Z732 71),Z1733,Z2686,(R u71 Z732 71)⟩,⟨Z987,Z1952,(R u127 Z3299 127),Z987⟩,⟨Z1298,Z2233,Z3858,Z1298⟩⟩,⟨⟨(R Z525 u67 67),(R u93 Z1513 93),(R (R Z2565 u49 49) u58 58),(R (R Z4163 u62 62) u126 126)⟩,⟨(R u65 Z830 65),Z1777,(R (R Z2803 u117 117) u126 126),(R u65 Z830 65)⟩,⟨(R u70 Z1089 70),Z2040,Z3384,(R u70 Z1089 70)⟩,⟨(R Z1373 u123 123),Z2258,Z4021,(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨Z187,Z1403,(R (R u109 Z2323 109) u125 125),Z4056⟩,⟨Z579,Z1626,Z2647,Z579⟩,⟨Z889,Z1835,Z3052,Z889⟩,⟨Z1163,(R (R Z2140 u41 41) u58 58),Z3616,Z1163⟩⟩,⟨⟨(R u65 Z405 65),Z1423,Z2389,Z4103⟩,⟨(R u70 Z676 70),Z1701,Z2674,(R u70 Z676 70)⟩,⟨Z937,(R u6 Z1918 6),(R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127),Z937⟩,⟨(R u121 Z1251 121),(R Z2217 u123 123),Z3775,(R u121 Z1251 121)⟩⟩,⟨⟨(R Z468 u66 66),(R (R u93 Z1478 93) u125 125),Z2483,Z4129⟩,⟨Z755,(R Z1743 u66 66),Z2690,Z755⟩,⟨Z1001,(R u71 Z1988 71),Z3320,Z1001⟩,⟨(R Z1318 u122 122),Z2237,Z3862,(R Z1318 u122 122)⟩⟩,⟨⟨Z553,(R u93 Z1561 93),Z2579,Z553⟩,⟨Z840,Z1784,Z2859,Z840⟩,⟨(R u70 Z1097 70),Z2049,Z3432,(R u70 Z1097 70)⟩,⟨Z1377,Z2263,Z4029,Z1377⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1409,(R (R u109 Z2328 109) u125 125),Z4064⟩,⟨(R u6 Z644 6),Z1638,Z2651,(R u6 Z644 6)⟩,⟨(R Z896 u66 66),Z1841,(R (R Z3076 u58 58) u59 59),(R Z896 u66 66)⟩,⟨Z1191,Z2158,Z3645,Z1191⟩⟩,⟨⟨Z421,Z1427,(R u127 (R u109 Z2422 109) 127),Z4109⟩,⟨(R u7 Z703 7),Z1720,Z2678,(R u7 Z703 7)⟩,⟨(R Z948 u67 67),(R u70 Z1940 70),Z3264,(R Z948 u67 67)⟩,⟨(R u121 Z1258 121),Z2224,Z3783,(R u121 Z1258 121)⟩⟩,⟨⟨Z484,Z1492,(R u121 Z2522 121),Z4147⟩,⟨(R Z786 u72 72),Z1748,Z2695,(R Z786 u72 72)⟩,⟨(R u93 Z1035 93),(R u71 Z1999 71),Z3337,(R u93 Z1035 93)⟩,⟨Z1339,Z2241,Z3868,Z1339⟩⟩,⟨⟨Z563,(R u127 Z1570 127),(R Z2591 u122 122),Z563⟩,⟨Z852,(R Z1795 u67 67),Z2902,Z852⟩,⟨Z1105,(R Z2062 u72 72),Z3512,Z1105⟩,⟨Z1381,Z2269,Z4035,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1389,(R u109 Z2304 109),(R (R Z4046 u62 62) u126 126)⟩,⟨Z569,(R u127 Z1579 127),(R (R Z2618 u49 49) u59 59),Z569⟩,⟨Z873,Z1824,(R Z2908 u119 119),Z873⟩,⟨(R u71 Z1139 71),(R u121 (R u109 Z2102 109) 121),Z3569,(R u71 Z1139 71)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1416,(R u109 Z2357 109),Z4071⟩,⟨(R u6 Z653 6),(R u65 Z1679 65),Z2658,(R u6 Z653 6)⟩,⟨Z913,Z1850,Z3098,Z913⟩,⟨Z1202,(R Z2168 u122 122),Z3712,Z1202⟩⟩,⟨⟨Z450,(R u93 Z1462 93),Z2450,Z4117⟩,⟨(R u71 Z727 71),Z1727,Z2683,(R u71 Z727 71)⟩,⟨Z981,(R u70 Z1949 70),(R u127 Z3296 127),Z981⟩,⟨(R (R Z1292 u25 25) u58 58),Z2229,Z3829,(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R Z521 u67 67),(R u93 Z1509 93),(R (R (R Z2562 u49 49) u54 54) u58 58),Z4155⟩,⟨(R u65 Z821 65),(R Z1768 u3 3),Z2792,(R u65 Z821 65)⟩,⟨(R u6 Z1071 6),Z2022,Z3376,(R u6 Z1071 6)⟩,⟨(R Z1370 u123 123),Z2252,Z4017,(R Z1370 u123 123)⟩⟩⟩,⟨⟨⟨Z141,Z1393,(R u109 Z2315 109),Z4052⟩,⟨Z576,Z1610,(R (R Z2642 u119 119) u123 123),Z576⟩,⟨Z882,Z1832,(R u121 Z2943 121),Z882⟩,⟨(R u71 Z1150 71),(R u121 (R u109 Z2109 109) 121),Z3602,(R u71 Z1150 71)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1420,(R Z2381 u126 126),Z4099⟩,⟨(R u70 Z670 70),Z1693,Z2662,(R u70 Z670 70)⟩,⟨Z929,(R u109 Z1889 109),(R (R Z3102 u122 122) u123 123),Z929⟩,⟨(R Z1214 u72 72),(R (R Z2194 u41 41) u59 59),Z3761,(R Z1214 u72 72)⟩⟩,⟨⟨Z460,(R u93 Z1471 93),Z2468,Z4125⟩,⟨Z735,Z1736,Z2687,Z735⟩,⟨Z998,Z1958,(R u127 Z3300 127),Z998⟩,⟨Z1307,Z2234,Z3859,Z1307⟩⟩,⟨⟨(R Z526 u67 67),(R Z1533 u126 126),Z2570,(R (R Z4165 u62 62) u126 126)⟩,⟨(R u65 Z832 65),Z1778,(R u55 (R u53 Z2807 53) 55),(R u65 Z832 65)⟩,⟨(R u70 Z1091 70),Z2042,Z3385,(R u70 Z1091 70)⟩,⟨(R Z1374 u123 123),Z2260,Z4022,(R Z1374 u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1404,(R (R u109 Z2325 109) u125 125),Z4057⟩,⟨(R u109 (R u93 Z616 93) 109),Z1634,Z2648,(R u109 (R u93 Z616 93) 109)⟩,⟨(R Z892 u66 66),Z1836,(R (R Z3073 u58 58) u59 59),(R Z892 u66 66)⟩,⟨Z1174,(R (R Z2141 u41 41) u58 58),Z3618,Z1174⟩⟩,⟨⟨(R u65 Z408 65),Z1424,(R u109 Z2409 109),Z4105⟩,⟨(R u70 Z677 70),Z1705,Z2675,(R u70 Z677 70)⟩,⟨Z939,(R u6 Z1920 6),(R u127 (R (R Z3260 u123 123) u125 125) 127),Z939⟩,⟨(R u121 Z1252 121),(R Z2219 u123 123),Z3776,(R u121 Z1252 121)⟩⟩,⟨⟨(R Z469 u66 66),(R (R u93 Z1479 93) u125 125),Z2484,(R (R Z4130 u62 62) u126 126)⟩,⟨Z758,(R Z1744 u66 66),Z2692,Z758⟩,⟨Z1002,(R u71 Z1991 71),Z3321,Z1002⟩,⟨(R Z1319 u122 122),Z2238,Z3863,(R Z1319 u122 122)⟩⟩,⟨⟨Z556,(R u127 (R u93 Z1564 93) 127),Z2583,Z556⟩,⟨Z845,Z1786,(R Z2885 u54 54),Z845⟩,⟨(R u70 Z1100 70),Z2054,Z3437,(R u70 Z1100 70)⟩,⟨Z1378,Z2264,(R (R Z4030 u62 62) u126 126),Z1378⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1410,Z2329,Z4065⟩,⟨(R u6 Z647 6),(R (R (R Z1661 u37 37) u41 41) u49 49),Z2652,(R u6 Z647 6)⟩,⟨(R Z897 u66 66),Z1842,(R Z3078 u58 58),(R Z897 u66 66)⟩,⟨Z1193,Z2161,Z3656,Z1193⟩⟩,⟨⟨Z431,(R u93 Z1455 93),(R u127 (R u109 Z2424 109) 127),Z4110⟩,⟨(R u71 Z720 71),Z1721,Z2679,(R u71 Z720 71)⟩,⟨(R Z949 u67 67),(R u70 Z1941 70),Z3281,(R Z949 u67 67)⟩,⟨(R u121 (R u93 Z1260 93) 121),Z2225,Z3784,(R u121 (R u93 Z1260 93) 121)⟩⟩,⟨⟨Z490,Z1493,(R u121 Z2523 121),Z4149⟩,⟨(R Z787 u72 72),Z1751,Z2696,(R Z787 u72 72)⟩,⟨(R u93 Z1041 93),(R u71 Z2002 71),Z3339,(R u93 Z1041 93)⟩,⟨(R (R Z1344 u25 25) u59 59),Z2242,Z3875,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨Z564,(R u127 (R u93 Z1573 93) 127),(R Z2592 u122 122),Z564⟩,⟨Z858,(R Z1796 u67 67),Z2903,Z858⟩,⟨Z1110,(R u121 Z2093 121),Z3515,Z1110⟩,⟨Z1382,Z2270,Z4036,Z1382⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p960429 ok960429)
