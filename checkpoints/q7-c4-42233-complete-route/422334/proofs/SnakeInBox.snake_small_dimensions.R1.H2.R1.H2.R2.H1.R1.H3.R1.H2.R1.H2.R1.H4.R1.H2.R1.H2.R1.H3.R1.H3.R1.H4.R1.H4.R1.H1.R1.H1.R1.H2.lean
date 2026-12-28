import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s1650216 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 119861129461846) (lf 141841429446674) (lf 141841429446674)) (lf 106114751783081) (lf 1531274456344330260) (lf 17248886969)) (node (lf 7969822190145161576584) (lf 1531963) (lf 69825364418591) (lf 3350935)) (node (lf 123705863954585) (lf 9371810785588751548574) (lf 128108608413863) (lf 3522881)) (node (lf 8560118009301034123428) (lf 5167996997) (lf 69826438291503) (lf 3359103))) (node (node (node (lf 385055) (lf 131956831289446) (lf 385055) (lf 385055)) (lf 3691405347) (lf 6510288921) (lf 1711438235333001276)) (node (lf 981871590655615122) (lf 4362575931) (lf 140202699579551) (lf 3244303)) (node (lf 11476983971) (lf 9445602264933595545760) (lf 131957033582760) (lf 3408215)) (node (lf 129205167055019) (lf 15906611405) (lf 140203773452495) (lf 128653061865496))) (node (node (lf 1677893651) (lf 93696104730989123407855654) (lf 999920078253801626) (lf 140754603065566)) (node (lf 14832345237) (lf 35738356244535) (lf 141302345474209) (lf 3211553)) (node (lf 56627600613411) (lf 1614018) (lf 129758144315562) (lf 3408231)) (node (lf 12685025453) (lf 16040714443) (lf 141303419314385) (lf 1490998))) (node (node (lf 118208171548823) (lf 35737953558553) (lf 123709890977949) (lf 17249067249)) (node (lf 14966595743) (lf 106115691405471) (lf 7315677253) (lf 3359031)) (node (lf 1035923583082487970) (lf 58829040083011) (lf 131957302051020) (lf 3391859)) (node (lf 12819243183) (lf 131956429430990) (lf 811059) (lf 139650460008506)))) (node (node (node (node (lf 13020446866) (lf 131955757547606) (lf 13020446866) (lf 13020446866)) (lf 132503030833321) (lf 103367511405016791359471638) (lf 1007723)) (node (lf 50031738724379) (lf 94905178124558541550665754) (lf 123710025195679) (lf 3547567)) (node (lf 123708011454617) (lf 1581121) (lf 127558852591782) (lf 3162443)) (node (lf 8560118009301034107016) (lf 6241755205) (lf 132507192090831) (lf 3473791))) (node (node (node (lf 1695919) (lf 139654083887216) (lf 1695919) (lf 1695919)) (lf 3825623077) (lf 15101272217) (lf 2089087)) (node (lf 6241394717) (lf 4094124077) (lf 9371950412022486253726) (lf 3522835)) (node (lf 2751766563) (lf 4765294659) (lf 61030076801099) (lf 3440987)) (node (lf 1053944579064430763) (lf 6376005711) (lf 8855513644349823500462) (lf 102265856147496))) (node (node (lf 237589) (lf 105015777091735) (lf 1810525) (lf 140203706269886)) (node (lf 2214846487) (lf 69823350956063) (lf 9445746397716005191840) (lf 3424553)) (node (lf 10847144912193109418018) (lf 56630687883331) (lf 7584194667) (lf 3359083)) (node (lf 15906349229) (lf 8781650092566125297862) (lf 8892402629997261095088) (lf 126456051843126))) (node (node (lf 118209782210711) (lf 35737953443865) (lf 53332690034775) (lf 141304358772929)) (node (lf 12819095703) (lf 140200686117047) (lf 1603340847951921188) (lf 3522871)) (node (lf 26940786663461) (lf 12175328513094859710530) (lf 1957999) (lf 3539315)) (node (lf 16040452267) (lf 679955) (lf 8523800663) (lf 123158187999296)))) (node (node (node (node (lf 1376393) (lf 128657491050586) (lf 1376393) (lf 1376393)) (lf 1080961229026328744) (lf 122609976533143) (lf 8523833435)) (node (lf 87421711769747) (lf 105015911211163) (lf 140202833862863) (lf 3178765)) (node (lf 1335331) (lf 96718788228421268019740704) (lf 7584161895) (lf 3211601)) (node (lf 58827831861283) (lf 13758980293) (lf 132507192058031) (lf 100065759117336))) (node (node (lf 1812127763) (lf 1387141674337452052) (lf 104576584825608357357961290) (lf 115457138711704186634747966)) (node (lf 10805813403) (lf 499741) (lf 53332689952801) (lf 3408153)) (node (lf 335909) (lf 6644392003) (lf 109412288176133265261609002) (lf 3490145)) (node (lf 3288703013) (lf 6375989319) (lf 62129856913489) (lf 119858042454056))) (node (node (lf 1237015) (lf 101167352037526) (lf 761947) (lf 8658083905)) (node (lf 4228112411) (lf 69823216705583) (lf 843875) (lf 3309867)) (node (lf 100617059377319) (lf 118211393151171) (lf 925805) (lf 3285391)) (node (lf 4228259887) (lf 1513262256791076940) (lf 1007735) (lf 105565599039546))) (node (node (lf 1253401) (lf 12953526455) (lf 69825498701911) (lf 141303419248833)) (node (lf 1318945) (lf 105015911309471) (lf 1892455) (lf 3440955)) (node (lf 89464347826477860678582308) (lf 120410416439491) (lf 62129856897103) (lf 3219847)) (node (lf 8781505959783715651750) (lf 5973368853) (lf 7986667575) (lf 139650862661696)))) (node (node (node (node (lf 1417373) (lf 128657893703776) (lf 1417373) (lf 1417373)) (lf 483379) (lf 122060220711062) (lf 8255135803)) (node (lf 120407194820755) (lf 103366643761306) (lf 122610245099679) (lf 3293453)) (node (lf 3422871587) (lf 141300197744825) (lf 16175145191) (lf 3424597)) (node (lf 129204227498147) (lf 14832771277) (lf 131407411994831) (lf 117657945423896))) (node (node (lf 10403094675) (lf 1499191) (lf 122610379350171) (lf 141304358887647)) (node (lf 10805813397) (lf 105565801365660) (lf 106390194929469984315408416) (lf 3195163)) (node (lf 11275640994) (lf 111063963566275) (lf 131407411765419) (lf 3424613)) (node (lf 11611234469) (lf 14966989007) (lf 111225898279995991730552880) (lf 131952670539816))) (node (node (lf 10256777031044749778962) (lf 4362543159) (lf 6510321693) (lf 8657969249)) (node (lf 6375858207) (lf 96111964126363120197550110) (lf 7181492323) (lf 3424565)) (node (lf 127005338427555) (lf 117661570228418) (lf 893005) (lf 3441009)) (node (lf 7449468967) (lf 132506252353741) (lf 1007715) (lf 123157785346106))) (node (node (lf 6789122479188201341064) (lf 106115288604825) (lf 69825364451415) (lf 3195139)) (node (lf 53330676293661) (lf 140200551833775) (lf 108203214782563847118798886) (lf 3350935)) (node (lf 101716705222823) (lf 1053955576194228418) (lf 69826438324327) (lf 3441021)) (node (lf 62126769446953) (lf 5973254165) (lf 1908953) (lf 1884262))))) (node (node (node (node (node (lf 1335443) (lf 123159664394326) (lf 1335443) (lf 1335443)) (lf 132503030849705) (lf 1761367) (lf 17248755897)) (node (lf 7969822190145161560200) (lf 34638710399019) (lf 123710025195735) (lf 3449251)) (node (lf 123708011454623) (lf 9371810785588751483038) (lf 131407143297191) (lf 3547567)) (node (lf 8560081976655523119240) (lf 5436448837) (lf 110620845065368920025317422) (lf 3383707))) (node (node (node (lf 148439304618014) (lf 139653412798566) (lf 148439304618014) (lf 148439304618014)) (lf 3691405331) (lf 15101272279) (lf 14020102023849020457020)) (node (lf 1286173) (lf 4094124077) (lf 8265145767599913156766) (lf 3260687)) (node (lf 93469629776035) (lf 9445602264933595480224) (lf 1925227) (lf 3424599)) (node (lf 129205167022243) (lf 8707854109071898132676) (lf 140203773452463) (lf 131951596797976))) (node (node (lf 172051) (lf 93696104730989123407855638) (lf 122060556427418) (lf 140754603065534)) (node (lf 14832607389) (lf 69823350956091) (lf 123709622460577) (lf 3277089)) (node (lf 56628003282983) (lf 13691822274) (lf 130857655943338) (lf 3424615)) (node (lf 15906250925) (lf 14966972615) (lf 132506789224625) (lf 117659958689846))) (node (node (lf 118209782161559) (lf 4362543145) (lf 121510666272924) (lf 17249067233)) (node (lf 10671579287) (lf 140200686117051) (lf 7315677221) (lf 3408183)) (node (lf 1035927981128999074) (lf 58829979623499) (lf 131957302050988) (lf 3424627)) (node (lf 16040468655) (lf 712787) (lf 679987) (lf 1572928)))) (node (node (node (node (lf 17716936713) (lf 139652339056726) (lf 17716936713) (lf 17716936713)) (lf 132504104607917) (lf 103367511432038939215052822) (lf 1007707)) (node (lf 50031738707987) (lf 94905178115550791936065562) (lf 123710025162959) (lf 3383707)) (node (lf 864779649745649816) (lf 96718788228421268288241712) (lf 1071984270166769830) (lf 3195211)) (node (lf 1400875) (lf 7315497029) (lf 132507192090799) (lf 3506559))) (node (node (lf 13825851550) (lf 4094058533) (lf 123159866687640) (lf 70927023726687)) (node (lf 4093878293) (lf 4362575917) (lf 1843297) (lf 3211543)) (node (lf 303139) (lf 5033730115) (lf 61030076801067) (lf 3318163)) (node (lf 1053944579064422562) (lf 7449747535) (lf 9372026984762365821102) (lf 105564391079976))) (node (node (lf 86321931657363) (lf 105015642742935) (lf 6510321755) (lf 2105473)) (node (lf 4228128799) (lf 34638576148527) (lf 9445746397716005126304) (lf 3457321)) (node (lf 96218610196643) (lf 56630687948871) (lf 893035) (lf 3391851)) (node (lf 8707709976289488486564) (lf 1712209) (lf 9445818464107209818288) (lf 128655075131446))) (node (node (lf 819742003801809042) (lf 11511056563710617518104) (lf 53332690034767) (lf 17248952545)) (node (lf 14966579351) (lf 140200686117039) (lf 1603338648525766692) (lf 3178809)) (node (lf 31339370061861) (lf 120410416455883) (lf 62129856929895) (lf 3252619)) (node (lf 12819226791) (lf 6107619411) (lf 8523800631) (lf 126456722931776)))) (node (node (node (node (lf 368669) (lf 131956025983066) (lf 368669) (lf 368669)) (lf 1080969475564880044) (lf 122060287959238) (lf 8523833403)) (node (lf 120407194837147) (lf 104466222637226) (lf 140202833862815) (lf 3195149)) (node (lf 2617548835) (lf 106115691421873) (lf 7047274537) (lf 3342673)) (node (lf 10994736874783114616866) (lf 14832738507) (lf 140203907735759) (lf 102264782405656))) (node (node (lf 5570224147) (lf 1387139474911428628) (lf 104576584825608357357961242) (lf 115457138711704186634616894)) (node (lf 10537361557) (lf 106115557187757) (lf 106390194929471084095537232) (lf 3424537)) (node (lf 368677) (lf 13356277955) (lf 131407546245323) (lf 3514795)) (node (lf 7315267629) (lf 7449862223) (lf 111225898279995991999184976) (lf 123156577386536))) (node (node (lf 47832447000599) (lf 855785096552431766) (lf 6510321741) (lf 70927023743073)) (node (lf 6375596059) (lf 69823216705567) (lf 876643) (lf 3211569)) (node (lf 127005338443943) (lf 127007486173379) (lf 7584194637) (lf 3309935)) (node (lf 7449485359) (lf 1513271052884099148) (lf 974947) (lf 1523770))) (node (node (lf 84628054252200188107210772) (lf 101717107875993) (lf 53332690001951) (lf 1157564758318907584)) (node (lf 53328528793625) (lf 140200551866551) (lf 61029942616135) (lf 3522875)) (node (lf 89464347790445215167578120) (lf 129207314800843) (lf 62129856897071) (lf 3375485)) (node (lf 1450033) (lf 6241804309) (lf 2105577) (lf 1753174)))) (node (node (node (node (lf 1679517) (lf 131956428636256) (lf 1679517) (lf 1679517)) (lf 417827) (lf 1777753) (lf 8657805373)) (node (lf 120409073901723) (lf 104466155389082) (lf 140202699612367) (lf 3326221)) (node (lf 6644129827) (lf 106115691323553) (lf 132506789404841) (lf 3490133)) (node (lf 129205167038635) (lf 15906513101) (lf 131407411994799) (lf 119856968712216))) (node (node (lf 10403111059) (lf 34638441930775) (lf 121510733373595) (lf 141304358887615)) (node (lf 12684894365) (lf 103916332482716) (lf 141302345490653) (lf 3244315)) (node (lf 11544076450) (lf 1613893) (lf 130857723322570) (lf 3457381)) (node (lf 12684992683) (lf 16040730831) (lf 141303419363561) (lf 139649252048936))) (node (node (lf 100615582834835) (lf 3825655849) (lf 761933) (lf 8657969217)) (node (lf 10805829787) (lf 96114251527134608856825886) (lf 6913024067) (lf 3473717)) (node (lf 127005875298467) (lf 126457663250626) (lf 892973) (lf 3457393)) (node (lf 7449600047) (lf 123159329751244) (lf 1007699) (lf 126456320278586))) (node (node (lf 7969714099905612644488) (lf 12953526441) (lf 52232909938719) (lf 3219847)) (node (lf 53330676293657) (lf 140200551833759) (lf 108203214755541699262988326) (lf 3375425)) (node (lf 97318121824393) (lf 1053962173398212802) (lf 69826438324303) (lf 3473789)) (node (lf 11215908654132681343016) (lf 6241689621) (lf 1908921) (lf 1917034))))) (node (node (node (node (node (lf 1597587) (lf 126458199326806) (lf 1597587) (lf 1597587)) (lf 132504104607919) (lf 103367511432038939215151174) (lf 140753059381432)) (node (lf 1269787) (lf 33539064487979) (lf 123710025195727) (lf 3482023)) (node (lf 123705863938201) (lf 9371810785588483047582) (lf 130857454854342) (lf 3211591)) (node (lf 8560118005452542083208) (lf 6241787981) (lf 132507192090855) (lf 3408255))) (node (node (node (lf 1433759) (lf 131957099724906) (lf 1433759) (lf 1433759)) (lf 3959840803) (lf 123709622509721) (lf 1711434935858593852)) (node (lf 1946378261) (lf 4094124061) (lf 9371954918371161129118) (lf 3293455)) (node (lf 1351717) (lf 9445602264933327044768) (lf 61030211084331) (lf 3490135)) (node (lf 837765199746654370) (lf 1695823) (lf 9372026984762366017742) (lf 139648178307096))) (node (node (lf 1946361877) (lf 93696104703966975552176150) (lf 120960977551514) (lf 140754602934462)) (node (lf 1302559) (lf 69823350956087) (lf 9445746397716005191888) (lf 3227943)) (node (lf 56628540153895) (lf 1671365) (lf 1941613) (lf 3457383)) (node (lf 12684992677) (lf 16040714439) (lf 9445818464107210014928) (lf 119858981978166))) (node (node (lf 118208171532435) (lf 4362543129) (lf 123160135041180) (lf 17249067201)) (node (lf 12819095707) (lf 106115691372719) (lf 7315431461) (lf 3424567)) (node (lf 1035927981531660455) (lf 58829979607107) (lf 130307833036972) (lf 3473779)) (node (lf 11745452199) (lf 745555) (lf 13651140118577370775602) (lf 117660629778496)))) (node (node (node (node (lf 17717067785) (lf 123159932829786) (lf 17717067785) (lf 17717067785)) (lf 132504104607913) (lf 122610110881991) (lf 1007675)) (node (lf 10404224882845128286226) (lf 105016045559963) (lf 140202833862871) (lf 3211529)) (node (lf 1008894837821505688) (lf 96718788228421268288241696) (lf 130857387475110) (lf 3342667)) (node (lf 32438613270563) (lf 7315628109) (lf 140203907735783) (lf 3539327))) (node (node (lf 1543675923) (lf 3422855189) (lf 1794139) (lf 69826438225983)) (node (lf 6241361941) (lf 532541) (lf 53332690051153) (lf 3227927)) (node (lf 3020234789) (lf 6644342851) (lf 58830516477995) (lf 3408225)) (node (lf 3020251173) (lf 5302214727) (lf 9372026984762097385646) (lf 1376296))) (node (node (lf 10470203538) (lf 104465954168998) (lf 6510321755) (lf 8658083953)) (node (lf 6375612447) (lf 34638576148511) (lf 9445746397715736690848) (lf 3195179)) (node (lf 100616656707747) (lf 1468220762757849154) (lf 7315742797) (lf 3441003)) (node (lf 1433647) (lf 62128917192783) (lf 9445818464106941382832) (lf 131953610063926))) (node (node (lf 963857191877664914) (lf 106115288719529) (lf 69825498701915) (lf 17248952513)) (node (lf 14966841503) (lf 140200686117023) (lf 1603340847549022244) (lf 3359035)) (node (lf 57728185999397) (lf 120410282221763) (lf 69826572574827) (lf 3449251)) (node (lf 16040452263) (lf 5839151171) (lf 7986798679) (lf 128655746220096)))) (node (node (node (node (lf 630829) (lf 139652607492186) (lf 630829) (lf 630829)) (lf 1080969475564880040) (lf 122060287959190) (lf 8255266907)) (node (lf 120407060603027) (lf 104466222637210) (lf 122610245099727) (lf 3244301)) (node (lf 2885984291) (lf 106115691389105) (lf 62129454243881) (lf 3375445)) (node (lf 102816082665643) (lf 15906480331) (lf 140203907735727) (lf 105563317338136))) (node (node (lf 82814444134824463330082835) (lf 1387141673934684180) (lf 104576584816600607743361050) (lf 115457138711701987074490430)) (node (lf 12684861595) (lf 106115557187741) (lf 106390194929471084095537184) (lf 3490073)) (node (lf 95119098552483) (lf 13624713411) (lf 131407546245291) (lf 3375461)) (node (lf 4094009381) (lf 14027448523) (lf 111225898279995991999184944) (lf 126455112319016))) (node (node (lf 47832447049751) (lf 104465886920854) (lf 794717) (lf 70927023743041)) (node (lf 4228112407) (lf 69823216672815) (lf 811075) (lf 3375413)) (node (lf 127005875314855) (lf 127008023044291) (lf 7584194605) (lf 3375473)) (node (lf 7449468971) (lf 132505178595533) (lf 974931) (lf 117660227125306))) (node (node (lf 84628054252200188107194376) (lf 12416639145) (lf 69825498701903) (lf 3162371)) (node (lf 53330676293663) (lf 140200551866543) (lf 61029808365607) (lf 3162431)) (node (lf 97318121824421) (lf 129207314768067) (lf 69826572574799) (lf 3391869)) (node (lf 62126769446959) (lf 5570600981) (lf 2105561) (lf 1785946)))) (node (node (node (node (lf 1679533) (lf 139653010145376) (lf 1679533) (lf 1679533)) (lf 417811) (lf 6510288983) (lf 1711438235333132380)) (node (lf 120409073868947) (lf 1548349) (lf 140202699612319) (lf 3162383)) (node (lf 11208532131) (lf 7121298999747529801888) (lf 15638257833) (lf 3539285)) (node (lf 102816082649251) (lf 14832738501) (lf 140203773485263) (lf 123155503644696))) (node (node (lf 84672462880915) (lf 34638307680279) (lf 122610245001371) (lf 141304358756543)) (node (lf 14832378013) (lf 105565801250972) (lf 123710025113761) (lf 3277083)) (node (lf 11544101029) (lf 565315) (lf 130857723322538) (lf 3506533)) (node (lf 15906218155) (lf 13893198023) (lf 141303419363505) (lf 102266795671606))) (node (node (lf 118207768879251) (lf 3825655833) (lf 761885) (lf 8657838145)) (node (lf 10805829783) (lf 106115691405495) (lf 6913024035) (lf 3506485)) (node (lf 127005875364007) (lf 126458200178887) (lf 132507057873101) (lf 3482023)) (node (lf 11879702699) (lf 131955422773452) (lf 1007667) (lf 128655343566906))) (node (node (lf 7969822190145161576596) (lf 12953526425) (lf 69825364451359) (lf 3227907)) (node (lf 10625612834976808796184) (lf 7084410014100092207262) (lf 131407277777095) (lf 3408193)) (node (lf 101716705222821) (lf 1679437) (lf 69826438324271) (lf 3506557)) (node (lf 11216124835161333678124) (lf 1531274456747098180) (lf 1777849) (lf 1966192))))) (node (node (node (node (node (lf 1597603) (lf 128657222615126) (lf 1597603) (lf 1597603)) (lf 106114751766697) (lf 103367511432038939215151126) (lf 1040507)) (node (lf 50029725442067) (lf 94905178124558541550665770) (lf 140202833862875) (lf 3514795)) (node (lf 123708011454621) (lf 9371806279240076607646) (lf 130857454854310) (lf 3342663)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 140203907735787) (lf 3441023))) (node (node (node (lf 1695903) (lf 139653681234026) (lf 1695903) (lf 1695903)) (lf 3959840787) (lf 14564384921) (lf 1711438234393477180)) (node (lf 6241361947) (lf 499771) (lf 9371954918370892693662) (lf 3326223)) (node (lf 2751766563) (lf 9445602263833815416992) (lf 59930565173291) (lf 3359067)) (node (lf 1053937981860438178) (lf 5436465227) (lf 9372026984762366017710) (lf 100066832859176))) (node (node (lf 204821) (lf 93696104730988573316399126) (lf 122060489179290) (lf 1153061708313116862)) (node (lf 2214846491) (lf 69823350956079) (lf 8302034753247350751392) (lf 3408169)) (node (lf 56628003266595) (lf 1630279) (lf 7584194667) (lf 3539303)) (node (lf 15906218149) (lf 16040845519) (lf 9445818464107210014896) (lf 123157516910646))) (node (node (lf 118209782145171) (lf 3825541145) (lf 1826911) (lf 141304358904001)) (node (lf 14966579355) (lf 106115691372703) (lf 1603340847951921220) (lf 3506487)) (node (lf 1384489) (lf 12175256455500821782594) (lf 131957301805228) (lf 3506547)) (node (lf 12819226795) (lf 680003) (lf 8523800679) (lf 119859653066816)))) (node (node (node (node (lf 1245321) (lf 126458467762266) (lf 1245321) (lf 1245321)) (lf 864788446912544936) (lf 119311441649815) (lf 8523833451)) (node (lf 10404368998033204142098) (lf 103916399583387) (lf 123710025162911) (lf 3227913)) (node (lf 1008911880453079196) (lf 96718788228421268288176160) (lf 1908841) (lf 3178833)) (node (lf 58827831877675) (lf 14027432139) (lf 132507192058063) (lf 92369177608216))) (node (node (lf 1812111379) (lf 1387141674337452068) (lf 52232909905995) (lf 115457138711704186634747998)) (node (lf 6241624093) (lf 499757) (lf 53332690018385) (lf 3277079)) (node (lf 3020234789) (lf 5033746499) (lf 109412288176133265261609034) (lf 3440993)) (node (lf 7315234859) (lf 7449731147) (lf 1974385) (lf 117659019165736))) (node (node (lf 10470228117) (lf 104465954168982) (lf 53332555816989) (lf 8658083937)) (node (lf 2080595991) (lf 69823216705591) (lf 9445746396616225063072) (lf 3260715)) (node (lf 127004935774371) (lf 1468229558850871362) (lf 7315742797) (lf 3457387)) (node (lf 3288719399) (lf 62128917192781) (lf 9445818463007429755056) (lf 139650191573046))) (node (node (lf 963870386419851410) (lf 106115288719513) (lf 53332690001999) (lf 17248821441)) (node (lf 8191210140627843104918) (lf 105015911309487) (lf 1603340847951675428) (lf 3391803)) (node (lf 57728186064937) (lf 129207314784459) (lf 69826572574823) (lf 3187075)) (node (lf 16040583343) (lf 5839151123) (lf 7986798647) (lf 131954281152576)))) (node (node (node (node (lf 147339658756124) (lf 126458870415456) (lf 147339658756124) (lf 147339658756124)) (lf 450611) (lf 118761685827734) (lf 8255266875)) (node (lf 120409073885339) (lf 855787295844155546) (lf 140202699612375) (lf 3260685)) (node (lf 6644080675) (lf 106115691389089) (lf 7584161833) (lf 3391829)) (node (lf 102815948431523) (lf 14027432133) (lf 140203773485287) (lf 1245208))) (node (node (lf 10134659219) (lf 1387141674337337364) (lf 104576584825607806998102042) (lf 115457101795695841518534718)) (node (lf 14832345243) (lf 105565801365676) (lf 106390194929471084095471648) (lf 3162395)) (node (lf 94569275629730) (lf 13624729795) (lf 130307900137643) (lf 3391845)) (node (lf 11879686315) (lf 14027448519) (lf 111225898279995991998988336) (lf 128654135607336))) (node (node (lf 10256632915856673923090) (lf 1515577) (lf 6510321693) (lf 70927023611969)) (node (lf 6375596055) (lf 69823216672799) (lf 811043) (lf 3391797)) (node (lf 100617059360931) (lf 127008023109831) (lf 7584194605) (lf 3408241)) (node (lf 4228243495) (lf 132506252353743) (lf 974899) (lf 119859250413626))) (node (node (lf 119307817394327) (lf 12416639129) (lf 69825498701855) (lf 3187075)) (node (lf 53328528777241) (lf 140200551866527) (lf 108203214782563847118798918) (lf 3277119)) (node (lf 101716168335525) (lf 981897982156300482) (lf 69826572574767) (lf 3416479)) (node (lf 62125695672361) (lf 6241853461) (lf 2105529) (lf 1835104)))) (node (node (node (node (lf 13691617436) (lf 128658296356966) (lf 13691617436) (lf 13691617436)) (lf 3959873587) (lf 5973401625) (lf 1711438235333132348)) (node (lf 837756402579759250) (lf 4362575931) (lf 140202699579599) (lf 3211535)) (node (lf 11476967587) (lf 9445602264933595545776) (lf 16175145129) (lf 3359063)) (node (lf 129204361715875) (lf 15906480325) (lf 140203773485231) (lf 126454038577176))) (node (node (lf 1220629) (lf 93694038668630720082395158) (lf 122060556427466) (lf 140203773386943)) (node (lf 12684861589) (lf 1564735) (lf 123709890961617) (lf 3178785)) (node (lf 1368103) (lf 630853) (lf 1071986469458493610) (lf 3359079)) (node (lf 11879686309) (lf 14966972619) (lf 141303419347153) (lf 105565330604086))) (node (node (lf 100615985504407) (lf 35737953558569) (lf 123709890977997) (lf 70926084087873)) (node (lf 12819112095) (lf 106115691405487) (lf 7181459523) (lf 3522869)) (node (lf 819750800968704162) (lf 1663051) (lf 132507057873069) (lf 3359091)) (node (lf 11879702695) (lf 1080987069898670284) (lf 811091) (lf 131953878499386))) (node (node (lf 7969822186296669536392) (lf 12416524441) (lf 69825364418639) (lf 3326211)) (node (lf 106113677910169) (lf 9371810785588751548590) (lf 131407277777063) (lf 3440961)) (node (lf 128104984289417) (lf 5436448843) (lf 69826438291535) (lf 3539325)) (node (lf 106114751783085) (lf 1531274456747098132) (lf 17248887001) (lf 2080894))))))
set_option maxRecDepth 524288 in
private def p1650216 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x91216dc5710ae6008c35382da937b15e431749bb83460a4a4dcc29d063d26de06d80b1021926d6081809b01dd1d5600781888e7f1d5439f49b381d600aa4d8c5b50c3e26be3ba87568ac70a6c14980b510a115862b0801d0ac521e63048878935b13442f3856f09f126ae0aa824c91ff055447f49a98a2e24aa4d3c21f059e0a224d2c83d0c62268e16187be934326842f585f1101526863e185e90f9d267e41185e910090c060ad825485ff0c0401282fe933b0d641db83c50b910b9e173805f049d266e3ee82a10fd926661cd83da932f197444d499584be087c1608240932717bc3e047618ec217924c8c59505ea190a4c7c4a1093e00aa4c6c4a10055262e176802a9313086410b87bc930f0bac0154983805621844c1498580560bec4c1c4a10c8925f6098897d12752606074841892ff1344269881e8d3b1dbc34e497d912e08ba4bdc33506f122d627b88b509cd24b62f2892d08091abe01180570d461d443574979843208ba01bc081010600dc0374977854e25d63bc862492e7085c42d49718c12152c30e49138c0e244a4b7c6070c391c663b6871892db165c320496b8d0613a239cc76d0e711ace3b686b29297085c44d825912d5231e3038551118e252c30e496b8ef21b9412146e98e061ba248bc0050076245a4b4c60f0c61259e002835500d610624b2c2790639258e498862e92c315a429d489b855a18823adc75d0eb51c6e38d889b0461257e161863092b7151c4ad495d80a6098438f82c5125e090a4adc4d309d11a8635080228e631ccc39849598c12152430e4957800a027448b495590de14c24a9c55109cd254614e8620929f183415386208d971834365494d8242069a4a5c8830ee525263bf86df045d1e063c087558f061d524a3c8e10c412516470862e928712d431089418eea1cb249fc56b09b213da49ec217045d24ee09888809247183c49149398ad218ba49bc1690b6924d602382329267051427c46e58eda1b92498c7870e871db43a1492f8e4a1ccc373492d8e421ddc3b048d791ae247a38fc5f100a6101a345c7150be2014c345871f080d24964928230925707e42da49298cb21872493c3e307f9249646a86d4924715b431748dd8cae2372490c27504a1247e1f183fe923b056c286491b82b6142248cc379087d245e1bc84468e03182431246898d121c0248ac57909ed244e238862e92230f8c22a83ff11921892341c6830e71243e2bc84f8921b152c312490b8a96187a42ac14509f51536269854d067e139a33cc7710cf119ee33d833d10a91a7e34f80229213011411846918d22005a483c46709951d4e1f18677808e0ffa33ac6770ce9160e023823086c7008c2c186a50e561d4a0c7c18f032210cc218808901160d941b188428e13174c0988709112e13a2384c5d7008e04c4133823286871dbc38442b9866a0e441a142b78572006415b49058c0e18843b9868b0f0220f2481c155030d24062c881590a0d23fe136824c91fb190432282ed10fd23961ab88e491f71fdc47cc4230fe523de3fe85170f5923d62c885cc91e7144440248f18ff223be28987ac91db0374074832291d70f041da85cc91d3042404048758b2221d2473c61111b523962c7850491c71874470c8950ee5237e2c3886a91bb11c446dc5eb058a18ca46cc88d08091c8e3b6872291af214c20248d58f061c7a45ac8830e691bde01182d90d4f1a8c3a886f687530ea445a468180461a0435348d3854e0a2238bc7170eee1cb2468c5e70afe18ba467c09d05351b263b686c8919b1884465c6830db123263418718918f15bc26884f6918b134427d48c385ba093a460c1550a0d22fe23885e90c6522f624f88bb8b42190245cc1eb005522de36b86fc916b0eac31746d78eee1b5a39bc48308291bee3bb87368d6b1ccc35a46e18dc21e0c37d46b78ede1ada1d9c633076618c235cc7710d7122ce10683248d970a8431046858d0a1b2a458c5e50daa1e0c3af48af892a0dcc22348ad8b1a190a3bac7770ee922ae44a86d4915320fc36a48a788ce1052452c4990831228e1ba84468dbf1a2436f48a184f608340c346878d0e1c6a44fc233113b1c6c44dc7330db922663bb8716912f1cec36d48958f061e02449c49708311b163b586c491230a1c376c68b0dd9223e1a58405076613da446c7230eda1e1a445c2fb05f200aa444c6bd0d9f1d44367488784320a9c1174885842e096c0a2823309f61b54441c7830e7d220626884e890ff0f14436487d8b460f14015487b8346150a43cc4d30a8e14c243bc14f0a3a142243ac58f005521ce2c2854290e3134c2a5852e90df1dcc3a4c7830e9121b60f7802a90d719843204869855a194430f4867872a1112432c27700d9218e04d802a90c30bdc17a802a8e8b1d743a248339066000242fc2f70942192242ec09d08851cee342873a90b7014c121485390a61c7a42cc49d10af126c01548558cf20002429c68b0e29210600081331081214629e854303920e5400f484f83d6048a426c36f003d212e2ce802a8d3f1a7c424c0170d2719ec34948478ad613e233ac675000121161ba854090870004420c0170cea1dbc348483f8f061b8241ec5eb059e18c241dc55110730ab430f48378bda13da41ac371067120ce01186790ee21a7a418c69f00451a0e3418778905f0d1c27d482d80c6105a415c1550a11) (q (ReplayFast.packedGroup 6 0x8d2367c219054e1b3c1d988918f0e1e1436c87750dde290c523894f0512116c46c86b70d211b3e10c82a70d2e1a7435e86cf129e187c22d845d0d22291c0d788910da91b3e10c87790ee61b6437688d90511089610c82a708aa253c3b986ed112a0a2414386310c6611dc23a8a670f5a106c0ea87790db21ce43b9842d04320a9c3678257106204c430282350a1e010c1f882248d9f075436c821912f2291c11888d9024e0fc435e86a50d9e14ac0c94a6788aa253c3b988950c6611d423b8631054e0864376828703aa0a243bc86d90e3210b4277869710621af40478049046a0ffc08a8a5a9483012411a4a21884e28e246cc2191486290411844ef87d2010c1ff43f9850225f41fc87f688ff11fc46c88d087f31eb4536825708aa253c510841b0ef21b6439c877304320a9c0988605046a143c024804307e20fe435184ef09ae13542ad855910852886536826704ae11544a782a70f2e1dcc44a877d0e6229443bc87230db20b4416782d3043204c411a804314ce11c41f18a21080d299e3f987790e721dcc21386050a1e299c4184a6d88aa253c3bc8a6b8db21db21d5c4b50c5e12cc07883ab06420c9434e81c10d7e0aec05180fc94a311d45284a6993c20f6a533c3a7044b299435184eb044a19ea532c4d709aa19e2531c4711489298640b85791031297e40d856d10312976229867714b70f9c1f48678834b04840d24a2185a62882453c6e30f0a090c3198051114d296613e842705ce018c20a824f092a0b9401548b7853e22da52bc3e3101529563f882c10f9d294e351873509d11ab61ab802a83b3074c0ec817080b3090c4ea86ad00b129461d484b2949f134c3fd4a4d8fda15b43f74a4b84fa09c43c84a4985861f8a523c2a3025a25e245bc04713d222dc1184199833214f2522c3e3080d290e10c82a5009208c2366c6b90d9a064c1458a41805e023a1c5c13109a224ec2c0838a915703f425b489f826213ba26ec4dd10651b062c2850488a7115c229884887eb08cc1d3c5df07ea13aa1bfc047113e19da000c3311156134c26b867900021b0438680fd096e0dfc1d38368947f099c3cb4677884219da51ec0470f1d0e2e27588310716212251dc46d0fe928e60318414897303f425c4141828605044194a3780c6093a51ac2710fd128ce0a2890e946309dc3d0434386861a42517c41d0fed28b60fc8263061528ae26c85790e4e1e143174a29878a0d62513c3b707b5289616982d10d3d288e028824e831f1c0c3a4818f0a61285e50b808c8d77086c33e86ba943b134426b8a1c94430b4435746ad8d5a1a821a7c4d709aa134448f8043069d287e33f86c2943b0eb41a7c34f00021c1a50dc453067e0ff250cc8070b2e201250ac4d5142922ae161876b115618ca50bc6b91061285626b883294271c2c1b4476b853e1daa3ebc6130c221f5a508ca111426203423c8802942711b42388800942320744058469102927c610f82409347268c4f84a0f8346158a506c3cf079a1a7a505c54b0f95282607380a0940f05642864a0593b214ea501c029077e150c0dc81a49403183430487dc93ff182c3048810921f13642f3890e93fb0b0c16787be934718cc4f589a293eb27d44fdc54b104d27e64f587cd12461f2a4fbc0e7013d27d64f7882693e725fc2a584e693e31f4446d87bc93df134c27349ed8aa2152c41249eb8bd60b3c31948558f76208c3e784d10bde21524e9c025094d25f630686070fc1244e075806c92230044041490b80ce093a463c60b0c1a1f5a41dc21103861e0e0db853c8eef0a9c30685510eda232c30f47718036027a3b7c53b0372159a09bc11f026d1db609888868ed708643b4c263026208ba3b3c375067106e629d81bd0a8504de0dc81368dc31b841854765825e22023b1c64d118d1d86289897c8ebf107448847518cb620ea399c64f12251cae304890a8df307744f540178df2005a000c6f90001008e39580228d2f1d4434b467f8ea219fa33ec76b0cf91ab63b586ac8d1f1dac347470b8ee21c2a366c7710d991bd63b786f48d4b1db435247278eee1d82377c7770ddd1a8e3c186a28e071e0c39340358e0600d2379c7030de51c9639987248bcb1da42f246a98ece1792352c7630bc91a8e3af85e48d371d942f240358d5200d2011c6a500451a5e3518022802f1a6c00b46958d2a005a33fc697002d000633f80008cfb19f4000418f8c2e063a463c511118d22162f7888485b715bc16d495d8be2257245ac4d11169223e2f6888e938317ac4e949138bd2244a4d6c51113590b9e13782e69277144c49d483d8c2620f2434c60710d121c6304887092f706e44e04391872225ea4f5c1b7042527a607d82650619279e061846513cb007415e49e3878e0ee42e649e18b8e0eec2e7475d86e6166429d474f8eba1d3a4efc89512451b663b686d88e971ddc3a549dd81620c824edc0e7052927662ae855f003d1a7634e802293af1234322445988b20ac431049d583b6076412049d385ae274623b8632939f011415882308d33005c3958698939b152430f44c38986173a1cdc5c7073617324e5c0e10649102e10b85f100a60974122892f081527263ba8720938f02f400f49c58c0e187a33cc67900011a4e00b86930da5270e01c80b30099270608f813a937f048414947818f0216d2353c60b089a18722b8c509027e) (ReplayFast.packedGroup 6 0x7541d980d3004620c20b6c0310c5a1ff430984ab0eee0fdc3bc877b0ee61ce436c875b112a04c428b855102e605b44bc816f10920ea438883d08293184c378878708a500c601884290ffa28fc3bb4031854e184c01882d10c661e143ba814885a300c41fb86130ee62254317857504320a9c3bc86d90e720b4416988310262145c2a8802309d10fde15386130293154430f4031854e184c10c81490c661e1c3c286d90e461dd4377894f0c3e045c14480a7071a19fc35e8a6b04c6099c12d87ef0f461f342288813006204c452c823510120fdc52241498c260afc16782d105861f343f782710cde1814287824d027e052413387a302120c9419081df038208420a4c131054e1db436d86df0d0a1dfc0b8894f0c3e06cc0a4845d08b61a4a0b7c5b302de16da229c2870a4a18c21f8c7730e0610c21b0c6f30efd0cb634386a88623134c35242a984ca160a152c517054704c44ad428b8c5e248c2b7881e83fb122c01541f78e761a6a0eac61305a215dc31841af89a61a8a0c6c0170e2505ce10c82a5148105b619f8553113d05ae4d68551126e22020a4c1fd03660aa430f412d84d203ec18841278a4e253a000c0010ffd046e2688822819f1b64118402382622364532400180021fda005c7750dc500063d680010016184c36682a7019e11dc23a8455129e1dcc44a863104321dcc376828703aa0a243bc86d900461a5c41886d10d7a14ac1f48a5b011e049c52040cf8c261afa020c8cb129d002e161800b0fc5004e1338582801719b4005801308aa0b3c233846d08e2052410c82a7129e1de436c87730dda1dec3a7875b0e3218b423a82d105a6184c06786a10d72010409680430092023c145811b0aae07dc0c685b714b619f425786a5065a0ff208dc219129e1dcc3768613054e0b4c0248475019e1ae42368043011e0a2c16886970d861de43be87310ef61d3c1618361035e046c1f886a482931f343d18a21101104b611a816d02d6049c52d83ff095e16e43fe404184320a9c2368613110e08c45238a43024e010c1b04015919608c2009c6130432099c22c846d054e11544a787790ef61dcc36c874f0dda221c1188a470081002e50a89e9001611343098773112a18bc10c87790efa1cc438182c305a20b4c1f280890d4a10c42298a1f066214a400a8a13019d002e4f4877d0e62184c3b988950c5e1bb43bc86d90d920b0c16882cf05a60a9c10c8a2d0026005409682a308aa010c50f80cf0d021a842a786b90e261a3c36284b7011e002c1e9828b0ade07dc2d8818d029205ca516c9e90efa1cc43b9889504320a9c3bc86d9145a01240988234945b184c31782c305a20b4c229ca1f08a61ff250fc5750ff928561338a6c93d311544a749cf87da10124bcc1f70aae16d2020c041024e0d82455c94f128212ca1d5c265075522461f1840488a720c434b84530d86224225cc2670972291c42444df853e28b2227c2c30c650a8e10c82a309bd0f3e455843e8113113c04440fd896a12cc06480fd079e287a484c2c3053e27a2044c089086522ae07384449123283445546eb86ea0022367c38d109112e610c82a512110eae10c88b684d7062c29e41af941a12e208bc2a90c3e06bc14340cf85a60b444184021854203ec18640018ffe0084140897d019e00043d987b1089a1b344a782d3059e0b4416187790ee61c64381889508da18bc1f2867708620ebc34e86eb04d500060678021050225f412d826700021b3c40687c70f3a045c319845107551b3e140897d0d9a1f143cd81170d7f115435f43ab91c2253a000c0cf04ce096c0108219050225f416982d1000220343e3879d022e11441f2894f0ef21dcc3528703112a10c4219862f075e022c50a4001819e099c131825b04ae008416882d3057e0a044be8455129e1de43b9877d0e06225439883ab08da0b4c10c83e50d4a10c42198089011600021d5c7c50fce1e6c08b83ab083a28dc400411788ce288450840cf80420864153828112fa1b3c3d987b1089a11b4366894f05a60b443bc87730db21c0c44a8979046218bc1f280430d4a10c408b80ce8d9f29b43fb46cd889a11b435fc94f0d332384319454f81fa1a7435f40cf875e0cc44194031819e00c4047445988b2232c4e745278efa1cc425a43ef805a0fbc20344df825a08d21b0c2d105a6086415384750c5a1a84418867d10921b341b0854f09be14ba240c38f07b50fe61f78031080d008601087fe844b032c25a402184320a9c140897d07f208943d9852700421b3c12d826304ce1f1c3f4879d14b2200c1f184810d3218ca367c6cf0c6629ac3c346cf84320a9c0698a670511149e3d9842d04320a9c36781cd1122096c13182670f8e1fa43ce8a5910060f8c53786310f0e1e1435287750dde187c14385450a4e062c40c853d0a820f04173802a94df073410c82a70ad215dc2c081d51036205c14385190a0a1bcc3bf861f05ce151401583b70b89224610c82a714de22443184a6f84320a9c0ea828714cf29ac37846cf8f6610b410c82a70d9e096c13182670f8e1fa43ce8a5910060f8c53386998f0e1e1435287750dde253c30f828708b61174293811b035e1a64368819294cf0a9c31883b30d2e008c34e86bd0da214ac4a7861f08b611742ad86908a5708643bc87730db21a943768289050e046c2958193002604b404788d98086))) (q (ReplayFast.packedGroup 6 0x25ca2edc2650bb5242632b8908811318640444a1d86622872501c3c71405245626c8914951f18345474a5b8af2296a28dc5910a3527462f489d089af194426b49eb8c2627aa4d3c613134d06960f281a494fb0ef453e43f780760fda554c5ed0ff12a7e2f687f90be22a7c3e04aa38be21f0254fc2fb05d20be454f8aa915461f8a554c2f905f62a9e2d0802a954700ac3d682ad0bae17440988263045e1b643bc875115461414552c5190ff92a8e1e1886b0ff92a862d0887d1172142254fc1550a3a230443e8508945b00ec5164a9d859e27c249ec25912792a6e238892295330bcc1264a978c9e25ba54ac60d054e1d8a549c04704ba08c2548c47511a12a3e153861e951b0b141554a8b829a0932544c00300992a1e1718642950b001c1ac4a83928e18c2540c45512dd25064a0896e94ff17a423883e308aa10144e4896e93d3134427c4979827a048a3c4c26513d11d1e20e897884bf097c2f582c509a2144c0a284f90e8e1d1437487890d86177431848e78cae11b44734a7d866e0d6a53dc45d0c4129e6174864490b7098402382ad042e1b6c42d4a77808e08da53ac60d0542187a42dc2c510b529ce1ba843e94e3027414c4a6f8a9613a20c6c18d07a5299e2a88a6709cd29b622a895894d702742224a678e761dec30e42458bde0912531c9bf02bd29762a3852e94b7179c4b44a4b83461502427c533038e213c2b14a1794961d4e20f8752939f07bc18380270b5526c632d89b0886f0e84061801e814f10dc21880d1014e285a28dc51b0deb054c28342d9854e0abc16c86f50d211bc601584a10d1b0bb432246158b460bac321418f8c2a063a0e9c6310766032c0e988308753138c1d44329842e17c437842ab842e096412040f981f2115c25a40758652273a006c04701f62964155807514ba1a340064907818602dc14b424584b60912421c61108f218ba3b2c5511101076605c832283a302f4086417188e212ca0a1c2ad0c4d050619f833d03a104a6268812f0252050c0a0412991021d940944141828220c40b881b31091050e0a181d909f101ce203890700e504be09781298252210a52cc12b043608ca523c51f0c09010602088868d8b166c3624a418b2e190a51fc5850a7528b6071806c85570aac0998236943f126420a4a1580d20952022c2b1008a08da44ec16103da2272509c0fb00e527a622a85db0bc619da4e8c61108f218ca4d6c3eb08d2101a4d4c455124d25e62f48a62835b14740d64975887e0f1c29d40cd8b3a126c32440cb8196033431945bb8c9216ec322495f884a1cda37ec5e70001199e3ba86fc8233199c174864282270464089822e805b00b4421490781e2241a4aec41f0e3d256e228860b0c4124de1f2845107fd06c6155822f03620c2a01ac0430069249632e89e891b3068414d48b58dfa1dd444d489d83ca14f2429c1ef0609211e0d082f50535210615682c5042e09643c3878d0db21b94344822f048205a60b4883f855a19441854837834e0a62419c61509b21aa22edc2ad008e115421082310dba1b64343877907fe176c4cb471b808e107c38d87528eef196c2a886268d170f9420f875308f21a2a3b1c0150c3d1cfe0af85068e2f057c28640d78bd60b5c12180d70c651c4e017808c8de711b4308863308660afc04282948de3134449646db915208c20b9c42902e51b4e352897486cf0cac1b3445987ca1162112c4730449015602a84068da3026c2238539053507de28b81f688b3011c22c42d38c260b4c4e846cd840207c2364c4870c891b160d0853c8d870b1412046bf8c26257a35ec7750c3a226439384e107f9135e303889a89ab135426b86748a4f1364293469787c6107c02389250e3d1a4e20f895c8d1f04c428b81f907a21bfc18546858be2216a33fc717096916e617186650c8916de07284468b670cfc19e88428b071a8c3b94557883a0f8c38f88530ced154e07282fc8a57038408745278ad620da292c01b00321592257c349069620ca256c6e90bc9012e025800885b70a540dd829a848b085c28884d112761d840a28735055a220c41f84f9048a090406a82da88ef0ab4131813107a10a8e4d486fb0ead07de26981f705450f4639c86d909d20ea62f0822e870b038408542d1888607ee22380c30726007a0ebc4d704361a920e8c12b108105ae157855b0c3d036632686070aa2134428885e70ade05ac318862f01b207440eb84f7116a1d8c3a0874307121bec3ba87591102187c2d980af036a1a441d4869c83af19342b785e70c0e05ac31881d10c5e1444268855103f61d643ab87390eea2204273861d0c3e0e2405781b503ad07ee303864d0ade179c0b5862f076218c40e880d90a2213442a885b30d3a1a04387870703f6139c39d877b0c3a0e1425683d083f70ec41948383069a11c41e8416b8ade1444268864d0c0e15443c387850f121ce43a187750eb6220427389ad02d6187430f85b5036a0e240e780af10921b4c43481fa83af212416841d18ade1444326855103ae07444d6873f0b6911661538451046222741ff4453893e168432443f781c601aa168c3b101b220c20d6c15504ea06120c9c4d9108d05ce084808282df1614283416d87ca10ca011c0230f5900c608a81ad0325008e00080310ffa05b41538613043204c428b85510c3e1de43b987390db21bb444a84e90512) (q (ReplayFast.packedGroup 6 0x134c395854b12a92c9616e824c964716242c5802a96430a4c14a819b012e007a537c4d314dd2c7e0e2813a8ed3175c3b44b1d8c8628c412a4b1b90520b143f74b198f8e051440b4b17899213341cc83dc962b11544b84a818c9e2a02556c2510a122ab42834b138782111c449843f162302dc37c49db81da276a587c1ed02bd2c36303860b1029291e13d866d148d2c2e1de833706ed2c261b7801f08c2024c2214b078a3a141a582c06704a92c0e012802906b200140364b018b46192237cc0e30df116fe26485bf098d2bfe228896e95fb025c14c471381ca110a21ac1090999034e21a843101a61c4a493c5930c81019603280088ab700ac4808008831b03a401e4171866e0d62055c45508e210741f185e70c0e1e1c3c2878b0e321c8c3ba8731124e247c202896f0c4205c419f80ab0696156c0c649418b9a171c1e58545128212ca57dc5c509030ed42404af9859e087c1234af78bf217cc2624af58c0e25bc2f5894495e703ac076824e95e312740154aef836e083a576c51915c12bae2fe81868d7f1afc4708a7495d3019404c803c95cf108c2094ae582ba141a571c609128a25c2570c0ed0a0e14141e188b88d9b0474366813c909f0dd41b78097013a007c427800895bf12140154add91c2113a56dc8950e0618cc317843103b60ebc1b14ad98b4600aa56bc37306ea0d62474c27d11d12b561c9837895a7107423484b295a30f8c567c5830c392b2e09887a895931db43d34ac584b2098c3d34ab181d20bf2504c447087e02dc04f437b8826105429a837b14fa2b124b0c01908c924fe2a887de8df300ec04f45358c8a2ab4320437b958e104c1a387090c9619942fb893f0ef20dec29a8ab1078a1be21bdcac70c9624fc3bc8743082a0144209834708060ef419b837b06ee006c00e8395057a25842b4863b0a72167c5648293005601a40308a0893ff0984160802092c3192429e80e903ce00aa49fc9ff0aa21fbc409860b11351be620a89ed159600ac030854500a224fa29acac5158e17dc2f986650c960d1c38489ff0ef21ce43a189610ac22b2c29a802b078a150c4bd86f90ff224ec56785110ff92b3e26884fb027e06043d645358e861054028840301d201a403080e30c9215a429a8ac90536282646386d90e322b1c4c48a09159e1e543f383e50ced2b3e156894b04b20b0411880470f252b2e2cf864903ce150a4b0c64b0cca2b14563896093ff187430581430fcd24fe3a18719158e1994325870915962b34268851109ee24fc2b486490a760afc44589ff0fda252c3e54acd902e1fac3c4879e9597206c3f787890f452b2640b881b09a2144427b4ac788aa11444064ac5888e10fc05b844908ca0e84332864b12c30d1c38487fd0ff2154426885110fc6050c3bc8743127e13dc4b087fa9587067414943df87be111c21f80b7073211921efc3b5071e0f7a560c2b9088e10fc05b839d08c919fe21080fb0cfe19da55fc1510499284e02382651425158e0d08562957b02fc15e4abb84ea0a6c09081609573062c2a14ab781d628c255ac2f915512ace24f8aaf8b3a1902554c59f0c8524a613e83208d6b07bc2d44073842e0f8c0298047083e097434286e30dce226435a872507fe112403946db8db61a12246c663091a275a384c709153e175c4948aa9093e1fe42f78aaf0c820f14209842711f61f043cb82e90bb61f8a557c49f0cc619942fa8aaf0fed2ac62a2853b13d92abe3f187c10bb628e43cb498785da261a554c70915521fe2246c423091a10543208413155b03a443f4aa99116264a494c709153e1fca384caa90e121fcc24f86450c9217d41e284128e131fe455489290cc6199433085f7155a2abc324864b1326093c075802b02ae054455a85d7156228dc55987ab0f2a1fbc28887089567175c55985d110721de439c893a956b151444e89ec95671ecc2ed878e95631f9440487af055a15441318760955b17bc5564aaf925217d42fb86650cc617bc2eb8639141228c4556c24d0f8128c60f6802a9413282420a806900c21f1c3df85db0f2128263e188030fca093c02f85db0f3124a62f786430c8a24a43e18a3103da28d401580eb049e09d413b87af14121e6251ac54b0aa2201c2c38808946324a42f787c30c8a190c126825504ea09dc07587af0f32144c01587090b3e16544f649298c8a263432181ed0b2a167c2f7892913da1f34126827504ee1ee43d18a098a261c22494c5af0c8a125c4eb86430ad217bc2e8859f03d207b44f68a0912521f1c1268751146924a622a8928941316bc4f685ef0ef21ce450487c7049a24ec13a87b294131de43b987030e321ce42d789ed08ce17bc2ea845514122ab455787cb0cee28c41264aaf8ee617bc2ea85d3155e063c3e24aaf8ef21ce43b985d50ba6093413a818f12761ec2556c7bd1276093413a87a89413119c2ea85d105360a4c04280b5086628243e2803b04a92a6e02f802a85b30ab416c42458aa20912011c629004528ae2f38a2a908317ac4204697842e1a5a4f9c52313e525ce3298a9a922b09744b947658a221d922d3c5e7122916962d280290b4d0b6615882d88d1f098c3474aab8aa226c208bc60d022d28ae3078a2a93f3184c4fc44598432116234bc25d0d2d008632e8020934b184c4d24a9b8bd22a6a52ec4d314b9113e309844e8d8717ac36149738be2) (ReplayFast.packedGroup 6 0x15243ef86cb0fdd2ffe2e18324949329243e94bf5900e26a440c49f993f22fd43ee4bfd807600225dfcbbf0fc1295652a87e097f711543ec4bf98fb60b0c3f54bf781d6038c2204bf592461f7a4bac37312e907fe0ff81ca833f067c09143918886111424d839097e71f545f8894e93bb0ab43e840b5816a27720ecc0bf03b12fc622a880297df15040154bed863e0c8c13c89b6940f00ac503800892a7115440b45418a7607a42a0411b8236254a5f5c13502452fa601285ac97cf189c310860d127d2f9604c800897431544547427380560544126825504e62e825f1c0d90f992f8606c87ee97bf080418f4adf89122b7a5eec7d1058a1ef20ccc0930132007c0cc800897b3201c40c8bd9117d2f6e0ae825497b31f7416187ec97af18844b8899a97ab2f542b7856d103d2f56410857910492f4e0f381e103952f462a487ee906f0bbc41b4bcf833615024a9c95310512f3640384711031197e074802a86c318341538361129d027e0028375013d195632f8bcd103619543f44bcd8ca6195c3f7465f903a20a432f87f09797118400f4bb9929e2ee430e4307804e0c1a18cc1ef0c810c5e18b831909992f262388af486c30d841434b61807a002256cc6510c9e1fa2183c029060d027e04f844685730ae42ecc39d0689027e05b80e5013d0ae65b085d905722b62420c7cd0f7221043f74245848a20a25e3c84111b52d865e385d916c229cc42e800895b32b6429d4bc796c2176415c8b89178e00ac501843e978f07bc29d49319262296a5e2c02b077e29aa5e1c64d0ff92d0e10c8b4297831064209842707ed2efe5db8a8e80cf1054033841296cf2d9c5c7865b0fe12ef649885a697731f742a487de976f209c2a48828976b00a417e406780ce0d440044ba1807601b25cfc1390395298644a86330c1e1fea2eccb9f176e0ae45c48ba116c20afc19d850f176a2d945308bb908ce17640158495090a0f1c4d08b6d17561c5e28e87168bb32ed45dc846716ca0ae45c482bf0676143c16e802b092a12145b685d913ea1e1431985e90fe52eee04e800897730ae421f4a61973e2ed45b282b917120afc19d850f0a3e1464015843f092a12142338b6314c1064e0a28192973f2edc15c82bf03de07ac16f82f503c20bbc21f839717420cec2338bb90a1a1ffc5c78b9e977317cc2e54bb585722e245da4bb785722e243b882b908892ed60158bb3893610fa5d8c64f0fed02ce05986130c1e1f72059c7e10c2e209a01cc03901652ebe5c083e30cb61f925d6c7fd0c9a1ffa5d5c97f0ffe18cc3c3873913da139a5d4c77108812e9e4f6861e974b179c3fc477186820d140028770872f0e5c1a24ba3872e172a5d0c33306812e7e5c5897f16ca143c5cf851f13da27d45bc863293eb20a43f889f50d061d425cfcb8b16ca2e6c3198b9d96f61e1a5cdc7cf0f76208c3f889fb042e096c156876097172e2c3e785ef10452e6609a81ca96bf2d7c3fe4b97881a0d625cac5eb0f812e4e0ce812297230bdc0154b8f8c9a2d9a5c6c1ef03ce14f25c5c5e70bd61f22096c68902592e2607680e5088102ce059809e91a708644694b8780fe020405c804c970b136427c4b838fbe1fbc40d83ab0f452e061f1880896332c643d94b7f80021f4a5bec3e30fa929863ff8b7b0f0e18cc31b864f14c12dee39c897f16d313ac4f981310f6d2d8e5b1899f10150a2e4bf89ed16ca1ff45b487ff133e0a2c5bcc78716ef1ce42734b7581b22dce40b8471100909163dd8823048a1f3a5b8c829101211c440d490f90522084487882496df014c3cb499f8bce267a5b6cb691052193c40d4b698c9a2da25b5c81d083a202a5b4c65910392d9e41486510fdd2d963038609104d2d8e2f6899e96c3001c1a04b5f8cb619643f44b5d96ba107420f879c96bb200c210879896b72d6c2f885ef10092d6e3e185ed0f9117664f686fb0eea2d642ec84e696b320e430e84550fd12d5e1d0853a96ab0e7419c4b53803e0dbc5024b5183d60c1257cc0e3007601ba21ac5eb15f10aee00d801d05750b36338843485970b2c1668830969f0b941924227844e19f25a6c5970c912d2e209841506ae01840154b49808e1e425a3c5d3026213a2151c2a50a8e0a8a5a2c0e70536276c0dd81a689bf199c26f4b3782ba095459b8411140d2d0e1538a8f16830d841444b3f889619da59ec2fb00552cee1aa8008967301a427a4b37942a2c1427a8b359662002250ac2fb14290c36156830c96670bbc178802a96630d542864b2f82ba0b945824b0985ba0a5256cc3c701da21b24e3c067083126c62e685c50386083a4b1c4a100d2140c20c484d83f226c23c6c187030a06fc10946ff876e0d62367c15d05f2093227ac5a115b10e361798648870b122458441d384f60c7c1908207138d06ce4c886430b2600aa0d8c15504a1044e221843f012e2132016c6510c0e0b142f584f509b600b2054c2ad0ca2181c37f87790f0e20fc1868869113606cc0e980a90d9d02b62678385098900b61568259042e18c43c387850f1a1b6437287750d120904121889b107206c41188113015a0e340164897854a225c3b6412d8cbe04b2487c57912c6243a096c1f902592cb63b584d1116128a62838a290a110a163c387850e961a941428530833f067c0154b2b8b46190a594c2c1055517062e084c8964f0ad4159801e92ab)))) (q (q (ReplayFast.packedGroup 6 0x6f41494a6b86f229aa4e4c9c9132d2fd621e8bef867200225e6c49b124d298644a8a6116e6296c5e64b7586ea0ce429d83c516e92fb652581a302460dcc29e81ed0b592f2e4718630977f110c21f809706da007a5d5c44906be10fa0fdc09d10ba0b6c0fd8294973b0b6c5ce49cd8eea27325d1c2b3137e30825cec2d105292e1622f8bca884b10941664b7b971a2b625bcca7d08312b662c585628b130dcc2c4853a93ef0dc40154961803a25824cac1c5057925d6223809d032e06540048351122300ac04d8446921f27f452a4879904e135c3f647b9970a1fea056c5d901591cf65c587b910421f340a2890e8d071ee43ef87a30262099c0204541964e0a5a18ec3230c020c721c8c7d30f5a1fe43e089950fc50cee0f481e50a190cd623b8778815b0d0419a80ad087d08f613b806c815b0d0419a8975000a02b411e839113ee006c1a242838bb61e5a11ec0ad047a0d0419a8975050600942a042839402119c19d850f15be2db438086830a3a1ffc5ea8b6316f61ff461587d30ff62eac3c282830e9621e2341c50f06761a0a380c495093200aa341c9ed16da2dfc2e984e70e761dec5df85e9151e1f5215cc3c70b550a2e244802a815b08f41a0833512ea0ae419d850f088a0f3c056828b0c962db45af86430936125c0158b2b03c627b44bf852117da0a7451784e70e7a1cec343877b17ea3054380428b815a0d0419a83cf047a25d415c833b0a1e1a0c145849b0056244428e8ad916ef18243fd4ad992fe27b45ac8b770ef1244629085f316550a2e34180ad06820cd42228097079e08f4233897505720cec287828b1222147456c8275157d2b665b287ff17162eac4dccb1b01b2306a488c029094e14ac1998005068a004400e85f90bf6105c02682bd01060a4c035839783ca0932145c335079e0cec287802b092a0a2c2338335079e00ac1e38495088a025c2958005072e17e42fd824f009a24440364683815a0d0419a8445079e08f44ba82b90676143c4dc849b0cca190c0158b2b03c614845f6829d0d061fea4dcc0ad06820cd41e7823d08ce25d415c833b0a1e26e456c851d04f60804615829d16d317cc18f4ad996ca0cec28785f30bf6235414e89ed15b127d622a87c693730cec287802b092a26e4145c51d051526e65b280070676143c4f68345003a069c5b48292872f0ccc00387170ffe2d9419d850f16f61e1c39c89ed12fe139a056c341066a0f3c11e82b90d921214241802b015a1ffc5b3864b072e119c00285f90bf6133c46a8109053a244c461864d113f20243e686970f4502b61a08335079e1214015897505721b245b28483047a119c19d850f137202b428e89ed12fe2d8c3ff8b79185102b619a83cf090a00ac3648b650906111404b84670676143c1cb85f9113e27d45bd80ad1342236a5bdcb631851227e4f687870e72227a4dcc4670676143c3378b7b0a3a09ec10089b918552dee4f6866f16ca0cec28785fb11aa2da614e8ad9913e1cec3bd8ba6913f27bc44f87b691ab0a4c0ee831e8ee32ec43ff423d86820cd411e8005068a006c4fb84448b832b6440e865d0fe108f61a08335079e17043ff8771047a2ec23b8c345003a0d0419a83cf0b82111404b8975047a0ae43b888d5092a00ac2f98ba317dd235600384a70052069c5f74771847a14641a0833512ea0f3c2e087ff0a3e0e5c5b2897f08ce0ae419d850f0cda1dc424a802b040a17ec2e58569146209345c5862f0f0e1ce45b447718ffe2d94233899f145e25fc5bd87790f0e18bc5b4873d0d0e2fd42bc8b15102d170624d8991005508f61a0823d066a12242a0c771088908f61a0833509121214015854109060ae436485190a3e001419d850f173a170411e8883986e1ffa11ec4bd16ca2d8c3358467040a04242e589130ad228c43ff825512fe2dec3c38637187a2da439a888311aa08f461fc7f31877107c3cb423d8ff608f461d4c3d92fe2da439a88830d461fec1f18c3b8f5e201451987c29873096c10b8760986f19443f14b9d86821224242802b0cd60cd4222809717460ae436485410a32120c28f84670676143c2e084bd068a00745ce8bee847b291411e87c097df0af41494b9d96ca2d8c33582050b961ffc2b48b9d0c5d170633583970bf2133a263c5c1098d284e3f6881914261e820ffc2b303fd236e31988db12462c6a0ffc19503fd2e8e0ee8ba291b71fb446d87ca974706540f48ba3003d25d61e7897517dd30d600482b313752646330899098572d946158bd5186618bc2f38683103d30ce3c28775174d30c63e588070d2e1e82617c54b0ff52b0e561802a985b292c21e8c1698571a0c4134c2997aa18ba613c7cb058a1fb2612c09b05351e06491856d0f01308e1e183c70a192e4e5c98159005530860cb8122983f085c3e682a50f4d307615687e296372c6c3e64c1b8fd60b143e44c19855a273260bc1a30535305622a87f68d0727cc341872a97ef15b43e64b93972600aa5bac53b0a8216b2036cbf700d9274e01489d285171ffc3fe8b75051502b60568c1382ba0932608c0d90ff9303e1538012815b180413b80ac981b0f8c3f94c0b8cb21fda0c9c7fb03261eb2517ca2f0fe5302622a881a8d93198c3644add95ba1b2a603c97d0c420a9c3f084d70fa126560a28994980b188415387d9132e1f42601c2a713b93006310861d1336) (q (ReplayFast.packedGroup 6 0xfec30284491996105402887f704ae170421680310fa225f460282ad0ef21c6436c87890f26288413f8989159608ba018c2570b82000413a84d100621fc43e78a5512fa252a521c4491996100c21388fb0507170414187d10f2625f4602888591921e22141c21905061f8a3d4c7a9174a1ffa3d4c44907f6290c12b827b04e209f42fe85bb14b6104c1a38bab194a000456587a90f261ef4268851311092eae3d9879d17561f1a652c64f0f761e943e78bab89a2144c6534a5b9312329465f87d89487331c10688878fa6023e66187f6804317043ed8823102e1fac5fc879f1756199c01040318b8225f44fe8989180e0a9c3bc87730db21a9444a86ed07d2296c1698631050e0a2444385810062290c0474c9996c63262665c7d31933170464c87fe999320743d988190f8e144c5194cc7998a331c2324cc587423312663c0c3017a0c9a662c3990b9d2dfe66187e10c9e2dfa661c0011983193c3ff4cbf90061e74153871a994b26246528b7d15960dfc3c94ca58002193c15387cf0f76096c65245bb8b761f6a65ec9c300f132ee3f287af0546201a524c59d11150eae3fb87d314921e5c1d587e29963179c3ff4cab865a0ff21fdc3fb0ff1245e38d879690db096c13387908dc31b8415546b584321f4a1fdc3fb195621b435a8b5b07f6245c3fe8cb10fa5245e3e983fb1956199432087fd0aa2191417586b516b6262430689170cd20f0421f84490fe6302e30684d107c625de3528976922f1ff4268884b0fe60f8c35287791816245a35accab07f62ffc35a8cb98ffa1f4c6588cb78bda1fca658ccb1196b196c3f146b58d6a31bc2ff8645156a2acc59e40418262098c0204cb396be1fcc2f687fd0fa632c62a884d1151e32be3068c4d0ee532b6221843f14fa2f025f4c02717d132ae1fd8c9c99530e842b34ca7826222160238884994b202c38d87a499470db40044ca184220c9264fcbd50ad6209a35acc6f0bfe1ad2636cbbd182a2bd43e0486d98de17fc32286b50c8231b4559886c94eb196c53a46698cd200aa64ec7fd193703643ff4c9786de117c21f484b8cca191432082eb05da212a5ffc66514f116ee4118c97102d0fee3fc85bb11be1ffc2dd88df12fa326c1fd86510fc632443e984d10bce147c5ff8c9f181f1eb462687970daa08646074bff89a2179c28f8bff193913ae64f8bfe87f716ec64d88df12fa1f4c2688c910bce147c28787ad189a1cd43b986d504320a9c098894f046a0fec2754bff8cd6147c008827d021210a404084cd006e03a45ff4c9f84e2147c00881090852020404184c700b611840264c9d8f2e1eb43f987c100a60f8c10f8145095a10d264dcbb10bce16ec46f851f16fd32663f18c15177a2b7264ac3e30f5d31be63784148b771fe428f85bb192a1ffc3fb87d30bce325e32780008d7f194435f4c958b76147c64887f30ff22d8c500897f0f5a1fec3e983e30432152c35187351275324e2a5893a9923108c39b8c6f882629f458845798ff615e43ff4b418fee19743f145bb8cc22f342dd8645130e31bc4bf8a010a3e1fcc4c48b40991f087c3e04b4196b60f8c589c5e50dd20e4235ac6410d6a19124f4c5a913d11ad658986b4962310fc588844682830ffc024814095a311545684aab843e18341508a7505822d020fac1f50ae62aaa646c9350f29322e1e08378976b009c5da488985821a12047c889011d32263e386770f212ee61e283c117dd16a601380250b5119a6334868c870b2e141c2843e96270f145894917940230545dc403b8076245c22383930885321e2248712990b0dcc0dc498b83de262a641c64503de2cf2640c3730edd31fe06f80e9010124fe30e8621127e154415087ee96af0dbc5ab4b438c1a2d0a63ec3a1087d31ee17b81fb001131e606d802a98ef0e4c2234c75979a00aa615c60d185531ce4ec858883670bcc0d94c4d8fe60f8c62645bb892e316c5e685bb0b2a31b40154c6f979a31ba638c2f90c8531be32085bb0b2a2cf2636c49718d703a40728b79088d31a65008c1517ad319e13c832498cb0bd4631ca0f0011318660a8a7a98bf2f344454c5d8c4e187c3068bfa98b7125c32049e985da127432346cb97e21f9436587d48b6b017400441cf8e8a1d6c2b989e9039e16d207ec0fd14890506021814089cf1344440814109cd31660cd8a7098af036440d4c5592162a2c0044c5390a61dba628c0d9101128ce10b860f09a204c412d8a3307eb0fd43a04afd95fa025c627c1e70529313610c86a2989706541494323964e0b7c19143f58df61b5c1fa872698931fe43fd89bd8c1e26f25dec7f308e21fda057c7fb0af218bc0578bbc988f2c9c5904c45854e1f725d5c7db0d961faa53dc7d30d961f8a512c36f149506360fd818d005527ce1ba858916f62442388c097088d12de38884b6939b02740fd88af053612640d0802a8d3b292c4dd836f164d12de41883d301ea12da1c3c4b50966032c34e870f07a60cfc1c384e691a32344512863286cf0ac453d4343867e156427340af8c1e18bc3c2874b0eea1e1c39c8ae314de27cc3958871071206d405783ad06860d9a2bfc0db016302c4085438b8afe0e2a4b8c74b0eea25c45d58870850b1e1414289cc98870f6400f4c418912110a426c2a1109930f602d800898570a9c10c828684df2c9c584406d84aa0934137806c9837) (ReplayFast.packedGroup 6 0x23a142c54905091b36366813a88ff17b423f46db842e1b6a59bc65b166d2c6617c8b18909f03b442749a9883a26a201ac21d006929ee2d78a7a95b7165c62d8a41117a19042508ada96ff165c3318641090e124432180ed15b722e4286802b03ce150c5c68395161504a62898128801b099400640fd883a03f2308c61115b50a1630b82848157193c05548a78bd6229a261c671098528ce2f78a3291b718a446d418d813a0632530c57314c101ce2f880728dc30964370484d8c1a21321b0c21906c12d165008c0092f728045eb46cd92f61b3253fc64f14fd11fe1a5847e83eb14440fa41cf8a22073a3dcc5ed0f712cde3048c1891ab0b7c46a4add8ca22b7258cc5a3166d1a4e1f18692909f00945a245378a6e213a1bdc48d06f5216e2f8885a8b03179c2c04a5b8bd2296a499c5ef12651c4e076871292ab18244aa4ad388962b4a54ac219152900d61f48034937b179c4de4b138b3e319253dc4f1193d29a65e2885c813f027c539499f87ca2cfa487c281121d2126184898a862f120c18b46758c522e3a31ac3c3172d15ce314899e886f072421b414790921a4441881470ce912c610c84550c1a160c4a744af81ea12c425741478ae6051c27c4581858e160431a4a5b88e226f24fec5831809252e5c58cc9102d245e53485ce916f1f1c45b879091f719043228bcd0b2a27c228ac7fd0a2a1eb2469c7f10fc220744a587a4915328c40c3488f808e1e5a36dc04704ba1b6a444c83d0f8d1ea6214871a805b1e4412c80a90dca1a9401682aa8163132c05884408e3709fc302466985861c6a29acbb50c9112e605e80ee862f108c20a8ae70cc614d2018c317192200c218bc7d3062e1fe21fdc66f085209f430243178f5212e418b8bff19390c5e01887a90cde12e41fd88890c0a1ff464d86c90c820bac18b83bb0cd122265ad866f09561ff406c85510ffe1b2432082eb0cd20f0421f84491312302c47d47a98ff212e465c471b854208640474261843e098444444b980621c6c12b88a904e209ec13e8c9113121fe43e982cb8fe6134430688f116b60f8c61d86a30e4e1e5c39a86d50e421d043d483431592223c16584b90f5922a60188c910fa61fe438d891704ee00c412b88d316c622a248bc7d30ff200c438d8a5b0fe613443068b5b07c6245c13f89891625245e3068b5b04ae245c4fe8796922f19ac364886b0b2a0bf4153898901be1324224891694b72d6c018871b095623ec30684290f2e095c53d89fd8ffe27f452d4a7b84ae1b2415f8a5b991e1ea61f184d10e4e1b8c34287c08e371f4c01883fb0cd61814214800f084612ac38d87a916c6130c3fc8a35854e0864306879711f613441f186a310971b543eec0130f59130e10681870312047458f813b064e071c26147a98cd61b245e689868e3700c41fd866b0c0a108c52d8b5b10961fe444184d10c1a19ac302842908461b2446f886b0ad216543d482fd13120a9c0728797088611243ee862504ca1c6c51a4a5b87f619ac302842908460a9c10c88d316c6296c3f5879f10462fe40474a5b91521e5c13287e291530a9c26882191151234e3358c5f0d91212e01883fb0cd618142118b5b0ff2134433586050852108c4c4884b054e234c4c587cf0f221efc4fe808e9317096412e879491a70a9c26888a98c1a1e5c0238231189a1b52425c60d0cd6181421186c911be21ac2b485950f520bf4643894e806322a44c58a7b115200c452d860d054e234c3b9884b0fed262e4c587d294f71f7c32c87d89097115442589ed0c49262e0188a5b11520a9c469877317ce31742a88c0891a718343328645057e190437688d3010a111c1e0898a8fb71f6c40b87eb12961e7a52dca5b115231bc2138b5f0fee115458c877914f52c6638c87e30f121e5a565ccb70ff1296e3fc88a9196527c6635802a92832804634865d08aa1f723d4c98905fa1ea4072835f088d22a6018886b0b2a15a446f897f140219845e686450e1200ac07280e905da0bec223844313120d7c224839319160cdc44987a918d21f7432e82ad121a20623eec7d10fda0a9c48647a98ef21dec352874f07c621c440345bb902e315c40e403180621fe2144c82316c620145b9841d07c62b442028a51069d0a0e64d8828806300c464e40cf8d4a02a2047c265008e033c05440318fee023c0188c6f08aa109c141408f96c6332c018c03104ae09ec1388b8b16fe1f6440e87b30f8e2c643b682cf115227c2018c7f700620a245b183fb0cda181420d808f0fb6208c4a985bb100a2dcc10c897d07c6193c10686bd12821e142b4873285130fec3368443087e32b453e841900d21be400d8019016a0b94015837307820ed42b285c4811f2d8c1fd8031088610fc60a87a9136e25f404787e11016295c3d2821909a20cb43a9408f92fa021433685af0c9e023c3ea8471015618cc4de862f057e1f742b48325016a082c5a9408f92fa19b40478219054e253c1068773064a1bb415f82888f5319b43ff897d0fa6193c042800104320a9c4a7820d0ee623ac3768289134e0afc3e082e704e500c601887a90bea31ba521c51314dd12be25784048f5300c433687a8929708642ed47a999321f4a018c4490f52170401885d10bae2d8c5c58c0514421de438c8acd0bce1fc440e85db0f4900c63d4844907f6290c3028257006216ec13f80208063))) (q (q (ReplayFast.packedGroup 6 0x16ec5b1827304720b7413888c3188e01441be80ca84e711541f1841d16c6181c13988210f92085c2a886bd15021c8439687850ef21c6414442738c0e11545f180d9015702ac13987328197115420e860708e21d1c39087230eea1cbc3c38621096a1ccc45f80cb03b60b622c4c41d08aa247c38a8719112a1de430e8bb70b0311c4614457d84e22a62279cb6d16ca205c4108823103e254c4b9854911c5139e1f188d6895f1ffc23fcc110ff1116e2b38ca910cd115e0fc8780858f0b6c0d3421b95f201fa08dc097053503de22b80f70969003638c86b30db2003202cc21b022a0a0416385bb16c6016408d40cd819a21841e5802b070f0e1c04e8846858f086c08a87f916be1ff42a882c70ef22d643fb860908aa189c0a1829d0fda033443089bb08b600ac0d08a71070d116e012849d076631ea163c7f70fe6115438c873907c610742aa84ef058d0f2e012849d013607ec60b800907670dd448843878b3e068458983750a85033624d80cd06e616745d9844712c232a4148853e8283305c004405996be1fe406c805918a1046e2dd8b5f1046295c5b587f11052115415685510a22189c3bc87390e32046c0a08764858f154428884e68487130c0154225842e160a06ac9611951016620e84550c0e016405588bf044a03541e5872e83af276c16d8abd0079033e1278abb04a901661f1860708aa10740eb847f015622fc39981db04e61bda019c607042e0b1412c80cf1382090c31883b300660162067c607042e0b1412c80ce84e722fc23883e3083a11fc268821706521a9435184f305aa1cbc39a838683af11c420e845507c6181c4cb87790ee61df438c872303ae225439884ef0b0212cc25784b484371fcc22d82c704e61ffc1df8467074a17045b185af022a086c6398589012e151422289e7052a0afc25bc6070d322d6210dcb6512fe17045b1821b102e1fac4a9881f07c612da10dc67b055a086c40c857d1379086e22a84d70ee6086c44a85808afb238439542c78fe6116c13981150af61ffc2d78b6512fe0e942e08b6307c60b1c5b988170fd6254c40f84b795c6135c2a5857d096e1de2163c5c1058e19ee33d87e8858f17045b2897f16c6305426b877314c20b1c10d87f68af70dcc3888c7288bb2d9440e8a570f9e27ec22a8217159d09ce22d811504e6129c4e989db01ce03ac07689e705360b6c22282bd003602fc01e845c84e7116c2d7811509861d843af802b039a0bbc4258b9d04e615ec5f888050fca201c3d784d70a96144c19a457b96ca25fc2e08b6307c6200c5b988170fd6254c40f84d715c6152c3bc857b096f2b440eb821d096d200e5b2897f0b822d8c10d87e910321ecc156854b0a260cd430f421b87c6115420e847108fe200c10d821d096e19ee44187ec896f11c420e845507c6135c3bc877d0e321cc450d89a90cf612da401c6a314561dcc43c475f898617045b18823101620740158a570fe21154177884b055a13445ce8b65104e27ec310875f04e62b3c3bc822d0f761ce45214761822a130c22d85af0ec200ac42587f30b820f8c40182170f921f1c3e588838156296a425cb7b0abe276408989e715f9200e30385c116c625fc351877316b2152c60a88788ec3116c3ff471b821e02ec57e46958fe21f3c12c8217055a208c3dd8b9b0ec215145bd44c3804a026c22184470726279c4b08465053203040c6845d88ba0de400381a688bb0dd40d1800888b704541f9c9910cc22f34578866113222e4432243e9885200da1e5c7230e8d098638f892f04c10b2e17c8bc4822b200c08a87f8850f147c38d41158fa600c41e58489090a121c2338287022a2eb20ecc80b0c9a202208ac11516c60764165851f0c1a303a1f3c6a310961e5a165c00f0cde08645b184ab022e28d4302825704e20b2a143c48708ce2d8c14341d98cde0fec084827d0852147c00880370106020402d802b009a081417281d8850f1fcc306821907c61a8c39387730f0a253c1b3816b08b623443ff411784f6130c523411584322d8c441880b0fca184c56e82c3053e194422d845d089e1e1c3c286d90d4a1dd437783e907ce0fcc08b8287046a1a5408a867c9107220c1f1821916c6183439387850fc6113c3ff488184062e5a1e5c3cb100713443fc47718cda09ec10689e3094e03b44e5456f9332171a1e5c7f90062119c44083cb12722d8c3b887d51016200c40486130ade194c31787850eea2fca3b8c7d312722d8c3b849398e121f4c1e587f30fee0f8c25886590ff924b61758aa8879719b41e58b63179a2f5a1e5c7d30cda119c5fc8a2f07961dc63b8892c8797202c4018bf10c26193c5f988ab00021dcc1e5820d0a3e225449c85cc97f3126c5ebc49d00560bac5e24881996e22025e2c6610b2a190a5d5c3f304612d061328790910300c43e988810fe6183410c8b5f07c61a8c3b98c6091031f4c23382190c1a22042e08b4107c61a9425887870fd2113c40e4b4197e2202c56e87e49103220424d849d168219842c38643181a183410c86a309621dcc36a87e900562d643b581e10a8a1ecc5cbc51f0b8d25062e389990b9924b61f184b10fed0fb61f6834912592206306821911022e5c1f186a30ee625043fb4b97900619743f24881995e31a22aac04908ae0ffa099c555026622025c7c65d096112be2f684ae8717144c1c5408f855a) (ReplayFast.packedGroup 6 0x1714287897f12962d9411d864f028a1fe211dcb8b0f761f3c42a825b0262085c1fa41458ffe1f040a2823b05620abc16b82d50d3d090e02c8021195a25840a8800d04860b8416f802b034e09a400489f706a208b2134c09d05a229c2121c1510296008400684af0cda01646568961089207ec1b88b9d0012025c5e08465068e0d441d083990056081466285cb0a1e17ec2b488d5053a1fe44bf8b65171613dc0a282690e8108ee19687fe828b25fc5b28b8b0ffe176c3e087790e8613ec2d381450f6d05460a58021001a01641218151092a126401582df15b1054602c8cad12c208ec0a88007034615ec09e835b02462f040b282d1006505460a8855d13e60022121c021001a01641ce824287ab0b7c015415180b20544656432d8a6e1fea0a5c059001a0cb424a849904f612bc523820d0a3e109c0078187031222e401581e502962c7c149439d893212542338b6d0b7600ac20782df0ac60f54616432d80b2003413d8021073a32b2121c00d04860cb40d18a4b0d3a14f41b982df0b5912de12e8934881f2db42dd802b05be06844e6800906ea21142a183d58a8a15a41ea88230f92254c57a43d596da11543ff8af517c50e76257866d041a147c6634371804e009404d8911034e0e4c2a0424380b22b04010800d195a03545ba80090477273404e82e105be22bc015415188ca02ce04b86eb088d008600682dd00b209c44618069049a28dc0108495016600aa010c00d05ba0084138824d027e01644618069146e2e744db815116ca25fc121864b16da0c941908205053a2c9c015836b07aa10fc224823b102e193c411423b8c9609a43a08cb1047509a637d87750c4a27ec327875e8487008400682dd04e2016451b88c300d209340a8897f16ca2e744db813f095e1ffc3368ba5064a0c84102829d164e00ac2ed836b07aa1de43a187f9047708ec20783c90ad223bc27c423b8c0a104c287882e82a3311c00e836f02260e84525889c8167077c0f2829b136e0c9433684ae804301640068271118601a416e890b0e5e15f4545802b00120dc41a88447087e025c2328399073a0e841e487670b4a19b4106851f0b9d003602c800d0062119c01085c1093212bc0a88c6901662e2c2e08773112a08ea0a8cb8b0b8225f40a887850477268c3ff415192fa17043ba86ef16b2301c2a28bfb121e30ac0c58b230a7900862e08059001a00c424c849502a2033446980210c4e19ec2f3873300021e4a066c06304ee03320a8c5c100b200340188499092a119c13a802b02a20934121825100c6234c11d8c6884870afc01585c10486234c5c685450fb6179c25b424380c603360668a3680431fac3da879f12a609a4010423b8ef21dcc38c8895159a26f440c87a10f121fb20b3c8e10bb500ce6278298801b003425780590b8208ec5c5803316ca252c3ff8167084e1cf2019cb8b0b8200cc23384950932090c34ac6950055090e12186d08477016411d87ff0e561f8a3afc7b3192620623a3c2ef15b11cae3fb8c150e55097e3fc85790f5a097c3e0472b8e561e5a39ec7e30f2e1cce22a872a8da3181c3f487c7178e1eca006c00d0ffd176e60a8620845b2f04223400d845a2e2c25785c100b21ccc5b2800d084e059e4bf87c10fc6085c15682c504b2229c3ba86d70e4e2eac310400d97161b4400687eb0f92176c3cf400d97161b4437e85c102ce01642018c15171600343c28775162a21e2399c0590066119c24a849904861fa43e3802b058a2dec2a284b6848711543f1860709ae1dcc44a863300560afc56c40339096090a006c7e30c0e134400680328e57221426b40338f22135c0058032845b016425782750afa1cbc121822d02ce1fdc37e872a848715ec121472f84ea15f4380472b8fc62d943cb800d88aa00343bc8996845b09d41164711824a060a37ec4210f2d13a6209841514fa13a2368c7e90f8e1e741628699842e023a2edc2170bb519ee3ec86fd102d189e3e886fd0fd5064e3e08b8b16ca064c39e45898fd2206c59b88188b03111c56a84428afb0bbc55f45379262169a151c7bb104e29ec15145158f961efc3e682a30f4d13ce28a87f88327064c3fc44578f961efc3e684570f4d13a61fb844686c7071409e432d81aa110c21f809b06e614dc01542d9838e04f215ec41314fa10fa144c2930393072415e42738392116a116c22d144108ee5108277045b28dc24a8b32819b22e412840bb864a0c7c05d810c80b301643f940cb802a1882055c32d0ced0166066811507e6016408a8b63045a25fc5b280ab102e208c40f89530c9e152c54b8ad10ef2085c38c87c90196285c16e8a228157033411d80ab0fed08ee3fb811500b20b74138824f00a208e45b187ff019710741f1864f0e8e032c3908899143508b606685af16c6148c1168273102e208c4a987c907c61074303864f042e1af437187210e5a1e143a38a510e66270445f823b13aa0d8a139c7f7019a08b4055cb63198216bc22a87c10ffe181c055422d80b2045416e8271049a311c00d801d0aba28945a9889d1646147c3b886d0819b016408a80cd045a1994171864513d2190c24d8a310afa1fdc4f68b5b12fe1ff43fd87c10cb2182410b8ad0845b03344bf8b6313da13cc2dd8b6d16ca2b442c484550c3a1de43b98739112a1604414822d0a2213a2066c115019a016408a87ff16da)) (q (ReplayFast.packedGroup 6 0x117c5c28b2712ea0a4c16e82df09d200ac08483b70999019e04d80e9173900b6010800d09062b9c1a38423057a29f4224845f08c22e142238975013600b427480af0ebe090c4788b651736019c156862680cf019c5cd40af888e026c0a88c5304d100b6006802109062b9c53e84470136108c15e8b8512ea118422483471442042c016866b048613345b283d70056055c1778293053a1ffc033c8f112fe173c3bc87430ff20d742f384f6805b0034010848315ce29f4223809b08460af45c28975089210545b3802d166621fc12580670372048c5f58b6512fe27b409288f112d61872016cb6709062b9c53e84470136108c15e8b8512ea11241498269053a2d944f686230ef200b447882a30da211dc3d6402d84ea055c1a88c5480430034010802d015e119c242848907aa053408b802b15b21a620a6c66f03261ffc015837b05ae0b4434b829d05260d6c0d08698815f0084016800d015e053434c857b0506157c0bf8b7b05c200aa0bfc73d188d05361408021005a02bc23f8244815f00340108117095d00b6006866f05ba09c4461824d015e2b7c01640af83ca077c14d8325021228b2016c27105ba00343378b9d0f3a270c1fd8109085213ac0bf8082804302bc00680210912121423384af16c600b456f8695186e097c56c8b7b057e15144ec8693053a2bf2016c0af001a0084244848508ce12bc335851f0ebe003c0158203005a05341f48b5110a60f640c18881038e15920a6c2030a3e103c0a68525110100b65b18ad9057e00b439540af801a0084242848902ae119c257842d15be1d1c3ff8b65186e23c45b180af0ff1055e2be802a80431d8401085670042003425787610cd62d8c28f875f001e055c15f872b076611242308b85041216942b485c7038e07240de81830532026c5a843b38ebe147c3358443013615fc1828b510992080c57541578ebe147c3358b9d0136025c2bf814d00560f5c1d984cd170a17f41048189038e27820a6c203081e171c1cd84f30ac9008600684af0ec205340108157057e132c22483f50ffd132e1eb80290cd610fc57b83c113610fd65b185a506bb15e43fc41578ffe00342578021029a00a42908157049a04fc3b084ca82af19ac2fd85fd07e90086006802100560bbc0fd8b9d095e19ac1ae85ad0f3a15fc51685fd099a132412a83d90876055c1a28bee8b5b05343b0800d004200ac1778277049a04fc3ff84cb91e216b20a6c00d004212bc335851f0afa1d7c01583d70f6602742bf8a2d0996248422f8b85029a0d141048bb90b991ece2218447170a0824475479d973a28b41274761895e2d8c006857b0506066c2af8b7b0a7a15a43ff802b013605042218299057e112414e85628ebf19ac28f87a88afb09d42be42a3904620a415187f084d31cf45ce81fb012e2c8413481c9132a2fb4004473d803a117c089472f868a0ce2121cb2313b214fa0a8cb6516ce05445c589b904850fa642983e906091cae40587f10f9e1e9415686da8487090c3c2877510f225bc44d8bd08da32f843f5469f8fca1efc3ca83e312b91a7624481408237046c4ca46998ffe23c43fc87c10ff628cc3d641178cd6147c08b87a9001d1a4e303863311c2271233dca2d0535189e3f587ab0fda28cc3df45cf921a21e22d6c7f90fe61f8c2bc87fb0f7219444b887408b4f063400443b3876610a426245a5983a158a2b3cb9b04bf1f8c328825e8ac730dc29bc6071505148610781b703820a4a1fac3d713c213145c28437183500b63e083f5042e1f8c1f186070d2600b43cf44fb838e04ea27ccb85177d13ce0e48c4a881f009401481e914620a6c1498183012e26521fac7e50d321e621f4c1e10b990f2e40587cf0d2e1e921d9c4cb0afe110a1cec85d033a06545df800886f719bc1fd827d021210a401b817f8a4205fc192435b84f62f7a196c27d02120fa2172c3e30f850b5e628880485ab085c54942d18f3e03643d142b185c20f52141cb85022509a61ba8a73170a10dc5e7424397aa18c211dc7850eea21a43f141f1842e1a920c9c7cf17c61f220a0c059013607ec0a04059804a009c1d9402181360bc416d8b851881003602c800d092e00c4010866111f5058e17186448043125c1bd81630bea316c32282f505e621fc01089f082cf17bc3fc4163804e217c17b83cb0b51051601384c280430f04116400d80b200840188499092a003425781451716221c336827b148e083428f84271282003c45441458cda09c4066814482a30a0c411414b808e08d20a2c02b0177081417280ba821b006c00c8566804305440a58021001a0164008814508ce125424c81930cda252c12181630476001438082df040a059c0f889410bf217ec46a8325164e0ad4147810d06da013403f844508222d520b3cb8b0ad207a4149829d04d2059a11dc35b04760022121c94b171600ac16f819d05260a7412182698c9e208c3dd87cf13f630e2121cb650ffe176c3b98895189108ee336809d005600cc16f8205056a0a6c0f489410bf217ec20b832500ba04320b3cb650ffe059c317419396ca2e2c5b684f30ffe30a43c38743032505160a58021001a01646568961027a090c001814505c20b7c0b281230522111c5bc8a7d00d6109c20941458486001c0a8814b00420034257866d00b232b45ce8097178211941a3835b078a0edc1be83a1074a) (ReplayFast.packedGroup 6 0x5141ef82d908ae17e41d083bd08260c4660a83108743008428e83a10a0213fc1e44457804200c421f844708920c441ab8bc0862327b418843f586e205140148027006a0084182815b072600b428e83a08767166443d43a1887e111c4b0829112f105460a887fa87270f041de891c86e30514014803500420dc416e8393078200c41ccc3bd0e2d0e4e0a28447013a0fa216cc2d900410dc60108035028a00a4013830505b20fa404e885d12c2279c41b42d98eba0dcc06a843e856331dc4ab4145806a0ac401083710a3a051416c80070042130c5c9813d003a258448c42d980420dc428e81450042130c0158b9305b21b121b8c03500420d6e1a282e10985051601a82b100420d6c3ff8035061e2db40a2809b013a00ac45c82ef0a1a2cec0bf83b2828b008401a814506b60c3c2238443072625844f38379106e0cdc059824486b700d41ad809d0522002453980d510890d6e01a844708860e4c1ba80d508ca2e3406085a6828b00d40108145068b042c45c887f0a0d0c3e0f785aa847b2fdc28a4113847a1f2a059c1eb0a1900d601080350a320c3c47283450166044a187c03503f6008428c830f0052163c01680310a0a0d4c1db8009029e04844df829b012e0d6c3368b2718fa17121adc5190a4207244ce430f8042146418780b3068b2404015831d81362e72059c66d03f6008428c80b3029a25841b8802b040a16444a0430f804214640898007120200ac04d81d1853604840e6c3590a11044e0fd80210a3202cc004814d02260cdc48884470b22025c283846503be0e841cc85c8829b10fc221809b02160cdc00440b383f60af405989d88227258401085190a1214142c88a31034e026c088c9e7052d00d6010814d03f6044c01a802706ae104c20c842700d609c412685f902b62b045dc8504806b00840a6811316da07445b289ed061e04445ce8085013600ac5c981cd033a05640928293053a0acc09e86cd04f623fc28e82010ad2061c3ff800f084e176c20a87790ef61dcc3bf80510e721d3c44a80350ff621c41af843f0892134c276833d0fee1f0433e89c115ea11d4350430f8042044c0fd834503a307ec01082bd01aa10fc539853318c5044e010814d03f6044c4b0830f004e00a41ad83e908ae00b428e821107ea0c740e8827d16d1115e4df83f596ca2db41ea87fe87d300840048ac1078b0d4c41a437b8bc60f8c0a58798861f0c3c08989ed08920c465b687ff078a25ba187c1130042035415e4113829a008442e8113061e0dec00483110882025c1f443f39032201c60a8bc90f950fa62b08b6516da1ffc1a083d5137e0a4c0cb801f07460eec1db850c87ab0a742ed83c58ee622543f987f70ffa25cc3fd431180520f04018836b077a247428e8b2714c61432089c14d10ba008421f84430136044c015831100120de45c9801d016204f21cec81914fe201a188c39d177e0acc1494113829a21745398c3502250536010814d062207ec06a8ac107aa009c1ab875d082610641e2842700d617e448d43d5804205340fd8ac10622035415e83c50986279c56143c592c2002459d833907261194483833b034d0c4642e843f08860c441ab837b07822f0448e800886232174221809701360c44015839d052626545c983459676104c2fc82a28623110c04b809b087e2174539836f00122c84134c995172508f63f68825184e1edc0fc86e0829b09a4014865500420534224835b12c2279c4f687ff052625bc0d381210ef200b439c851d0bf609341a2414d84d207ec010830f06f610fc1888009077a178c43b823d02990d6e06a875c86230084134830f0ffe19542b08b6506f60d0442e800906b61bfc1de83a30882025c00f819705260a744ca85db18421dcc0ad889506210d6e3ff865513da2d940108877047a23dc4d0835b042e2d643bc8a4f0d490ece4f68c6c86f700a401389f7087d0d6e3e187c708e2115a1a8c2170f8108f60ad891d060209341e0823c861f21742cc8a7318c509a62618655004209a422480d513ce0c3c14989ed0ffe00ac0f281e912de2c1c28387790bf61ce41a8426989862e7404b81fb0caa0084134843f16ca27b4015839d16b20a4c3bc89950e722e4c004833705460a342fd835198260d160a68c1f0ff50c464d08bbd11b50c3e01082bd82821b1401542a38a1214140f685aa851b14740a9850884d307ec010814114e609a212fc25f141d09a61ac8a0704bf166c01542458b561c5a121ca5f103906f628381590242309401541938a1a281c0908c24829b05340bfc7fb02af1ffc0a8c56d0ff905363f187f70ff6268432a87ff0ffa183c65d87c107c623741888786822b151c3fd410b8a1228c428240b186b221dc004403187820ef4282402d8a0e0f142844021801a0084243803107e6008400684870cc6190401886c905e60afc2dc8861005a16741e083bb085227b42b0843f088e13343f1844908be2e1404e8291051a03c415687fd068a2ee432d81430efe1a24186830f158a07cc5cc40af8cb61d643bc892b12b21eda016c2f3090e190417b88610b3a0f041dd89ed0ac202c43f18449170a1ff4156865b02861de43bf86d90d12019c22382bf05220a34016406790922d02016c30b03e6072c092893d169208da010c00d00420454241803080430034010848308462b9c016866f0906105403382bd14fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce18780b28347129c59d810a82bb057401a800b0042068c0fb84a702160d144e68b3a83ef068c0ae800b0136076607681d700120dd41e789e70529075e07580ed03ad070e2ec83ce834f129c356810a8347057401a800b00420a8c0d1802513a601641a288cf1675068e01a800b0056066e04d80ed032f0b1c14d415d804200d40058489068a0a2c0ae81958b3606842a188cf0dd505760108035001612241a2848300560164467815d182621945ed415d96ca002c2418b6708ce26840a08ba7053a0a4a0a6c1e303be141a0a0c773112a236c3ff405983ca07a428340358042002c1e383c30a0a147424a8c230052009c01a82d902b60c1402c40358042002c1e183c70a0a0efc2428029004e00d43ae876f01aa0e7c53483c5001100d62428029004e158405683c5001229a44b089e7034e29c2005c0350042002c0a085190cd6163c1eb80310b9a17140e18144822727b411d4059827e26fc14e8b6713da2d944d0861f0ef21b94089861f0ee622540d180588283002c01a8195033600840ca851d0022050401a800b031a05340ae89ed16ca009c224845f170a2c9c0cb829305ba0cb43fe87ff0c9a071630e81cd0ef1065601a81410cde0084005818d029a05742b089ed16ca00b401883fb027e056c08e8121087e112422f8b85164e2e8c0e582bf062a181420d84bf038a06542b48505068e07343bc861d0c9a076431587cd08161e8a0e6c7190fe61d4c3cb41c590161f3c03987a4832b26845e5864d03b21f3403987a28283002c01a8141032a066e21f83b515ed06560058021028214742878035029a06520a0c021006a002c0c6815d029a00a4013802d006204fc0a7815b087e0c1422489bf053a05020c6c35715cd05065b389ed16ca26840a0861d0ef21dcc37288950346044a0aec021006a002c0a68029031a05742b080ad078a002404e81fb088e0b741e0839882bb0574010418d8042002c01a814d031a158405683c50012008428e850f10ba065622489ed16ce2d9430e87790e7206060c0819382621eb20c6c0350042002c0aec031087e111c22f809d00120d4c397414d86e616646428145970a10fa005c0350042002c28c815d028a001c480802b013616020a2c021006a002c0ae866b0a320514004814d09f2117c0c68b270416065401582e111da26d20c6c0350042002c0ae8145001213e40c6819512220cdc0c941958a3200940ca83450525064e0c680210016146401a815d028a053422481d30a0a042c28485690b22026c14a82bf05e2057c4d0875f0b4a1caa0c6c0210016146401a815d028a0534224800909f2074c335829d038210dc2e385690b2200ac488809b066e2e7428482bf05e2057c4d0875f0ac61caa0aec585050605660cd855f0a7904f60038003004a0b842d581928227063408987fe823f047408f8507061e0a4a089c1130ada08f415587ee80170574003803500162d9401089ed0b02026c0158b93024a0564287851d0be617ec09e801d038a0f7446a8af716ce112430e87790e72060653787fa82b3001c2c0809b005605640ce8b93068a06f40f18293030207141fd813d04f6003c0c34181800e0fd41bc843f088e118404d826882bb00d4005802102ba158428e8145027200240e9818109f200740ff82b30056026c13781cc83a72cec5734181830205720e6c1450012147409c8561088e110c19b8b85048a06545e9829683030734010851d002200d42f985f90bf62c5c0e981811386086c2bf4181973a00cc0c041d383a607dc5ce41cd804200d41fa83dd053a002c28e85f30bf217ec57b8b17170a06ec0e681d3053607de609886283a70bbc0c0c0df00550576005803500420a8c0a28b3b0012053419b845f170a2444012834502ba15840c0866f03fe2c9c0e98138830300d45c2819508c20a4c01085070ad20a744ca8181028209541268277160506060f1840f030209fc007415d832a077c0ae81530ac204e40e581ff053a07360bf8140838f15b43fd41a393421ffc31688da82832d9c02cc9a116ca063458d8cbb07c6145410b87fb03ee1eb2005c0350042002c02c8141050617cc2fc8b1701be00ac5c981c70d89063618986070c621e1442087750aa227120a0c14104bd016600581a3006a0084141801900b20afc1a282f105c2026c5b384430532112414e8851038a15a4091814f0a062b9c4d0831a80b3050415e81c71725002e010800b006a1cf414183dd00b2073442e8c59005610dc36240598506006401280590d3a00240c680df009e17cc21484cc801700d4010873d05060064158802500b21a74004818d01d20b84027895f00150ac61a281fb039b00241ba802b0b361dba005c021006a1cf414180190562066c02c869d00121c4c15f8c5908920a7442885690016073218dc537062720a43f887bb0aa21a3a005c9a116ce04fc29b88290fe21f3c2a882ab0016050a158c2b1068a0af40e48b2085630bc434e4145813a0ac442e40358042051428c80350742000c003890106b6009c2c788e5005a14140a7815b02421bfc008830500de19b42e6831b062a0c4c3028299197a10aa1fac01b13c90ece3f482ab0f8d0e8601081450a320d6c2c780310a0a111c1a98bba86b7051401a80210a320d6a1b8c9a1104e134c22e40c392c211940d380c314e10b661b983b2828b00d41fa82dd06e2) (q (ReplayFast.packedGroup 6 0xcdc28241cd804a19240728581088e001c19b8716838b25ec3bd874f10e21fea0e1c5a10a69068e2c6886a833b085c156819c815f23dc0578739034506f617c8b2a834f06ac5cf41a1834228220d1c7fb054a1eb20d0c9f7072600220a1c2630f1d00561568143042e096400a419d802a050a0cdc7390ec9065e28b8a66832b2a543e94181902e19743f54159893622ea0a0c11f005504f61748271049d047e332849d0d19046e0898031088d04462cd86f4821f166464040c386b2042a04ec15504ea2ab44d540978fa21ef442d879280df00c419b810a80db14740aa8275160e142443f89aa8067002c019849d05ee0c72019c00b006619844c88c748067002c010809700da01bc1798111021e001404e80c3052a126c015838700650446179815b09ea2a6428386010c85043e005809700de0bcc010810f0282126c01586cf0c022caa087c09700de002c010811b093600ac2d18ae4812f002c010866505c616e4595885680df002c08f802100de1474287849b00da00ac17a83871656192c3fd81810e761dec58a858880df002c08f849b092e008404b806f000a00ac2d182f5119e07941ac850a812f00ac43085a3037901e617a8b2a80df01b4005811f092e01bc24d80210056168c17a83870012141432183370a0e01640a98011012e01e409e40978222111203cc0971386043c2958078827b27b45af87fb0c122d643bc8c150399047e036800b004204f4061811f005617cc45d414180da030c010800b027a0fa401540c38042002c09e8003013a2174015844706e60dac061413d85ea2c02096c6090c3a1dfc3fb87e30f5a04b43cb411f823600ac010800b0b4214141ab806f005a053c16c8031023e22ea03cc60300f1043e04b89c3021e01ea08fc9ed0022192c2fa85f7087e2e1c22487fb0c12071208dc00b0042002404d8345160200aa04dc5a106a61412036c00b0d9200842438663006b22ec430403387ea279c535400b801601b424480210066146401a84990ee203b404d80250236047c2c28c170e7d047e0108035006601b4012800b0912126404d80ed0a321dc408d811f022607440128196823f1464003815f0a0e16140cb406d8042002c0198519022601b4059c901005501b601a802100661464336800b0226042c03684a706aa0d140d3811f001101b6089828b0b22081447a839b097a0c8a019c00b006603b404d8021006a0384012806d0a3a0b6c2f985fb194101b60058033093200d408d89a100da12240138467027a0d1c1ac8337079e11244b08ca90a7615a4059413d801600cc2448499006a046c4d080ed013601b460b802116da119c2828569027a002446789db0a720a741e7844902721ffa09ec37503860ce209cc607128e18ba08dc27115e502ce5178b6d0ffe181c31787870f0a1c8c3ba80b3015b15444b7406d801600cc076809b0932009401a8021032e009c0038359027900ce019800b0042068403682d9005501b6010800b006a00cc03681a10056068428e8c23077e0f1c3ae8c8502be150c41d845b05ba09c41478b6880db044c0d0802a8067008408d851d006a002c01985f30bf601b42428495062101b60158b9306c62352019c0210236158405689ed0a3a2d9401a800b08ce01b45b687ff0272002404e8141092a00ac16f8033165e233c14e818b0bb61dec3b9874f112a1fec0ac85d30bd62fdc298415992461ff20a0c7ff16da2d9425389d307aa308c584815e827300141e2802b02822cec253406d8042046c28e81390ac200d40058483090a00ac16f81ff00da00241ac833b119d01b65c280350042002c242802b0236158405680050282140419b8445012e007c1d184bd006a0084005848500560b7c3378483023627b428e80110a1e119c03685fb065a26843fe88d5064a0a740f983cb0c9a1e04618414185be0cec19c843d06da150208dc0210016044c1a2802b00b2233c01a811b000e2e4c14d8293087210f4593856106c602c41a0848307c20e8a08dc0210016044c1a2802b00b2233c08581a316760a4c0108059119e002c01a83fb12262d94233829d17b626841e5889f0c9a2e9c3b989df0ff500d60058021006a1464089811b000e24040158499013603b40e8411b8042002c01a85190226046c2c2815916a6025c0a0848903b105763e182e5080905061a281950055046e010800b006a046c012819a82371464089834502360024015811f80b2233a08dc51902260d14002802b0346164402c814d0cd6171c292828882270f0c1e38504816720245c08404806b00d40058467004202cc08d85fb0226126404d80ed15e6305c0a041138042002c01a80b3023614745b3846700562e4c0ce81a106c60a4c59981130ffe17ac11e87ca8237046c012809b01da305c2d581bc82370d140158b93033a068408d811e8167008401a800b02ba07dc05981a10056026c0eb800906ea0f3c06a853b015a13f43b340b383ee05740058561015a213c010851d002200d400584a7005602cc2068b3b0822027401e85fb0e3600cc05f8081009d02ce059802083ef008401a800b03ee0a2c0d0c6c50b3606842a1843d04e600ca0fbc00b0912120c010815d006a119c01581f70a0205042fd82ef049905064d0811396ca2d9c0a089ed10721fc408988da83ef05740108561015a02ce01a800b067602cc4678bf50535) (ReplayFast.packedGroup 6 0x22ca1dec02b09222aba1dac66f0c090eae3f3876b0f610e8e5da8643078e1912130c7d30fe61e5c13087c0874319944968ab30de10e7e32c85510d4d0e6e0db818286ff112c1f2837e8733086459643938a3e228202ec06100ba156a1c4c7e30c9612ac3cb8379007a1fd460a899f0c1623244cb438785be05342c8856e87071044075810a86f31ffc3f184ab0f2e0eac00587f507ca112c236867e86eb2c3c2844261883e09821b5c47108d21f3c01e87c486b71e443df841f0cd2011c04b893700661f12107c9b112820f6c00e820e86a7239c3f14323900e152c105431d88e222fc44688908637295c01e81c4862f0afc149831285fb0d6437f802905f90c563f283e303850c4e52a890f17b90c4632887d0861718c4317830b08f21fca185c7c5058a1f9a17ec58f13610b8e32887e485bf053447a42d9891e108c20a42bd952a27743b1428f85b62af414a42838f8e11b43e2426f934a2f7431842538f221efc48487bc847f04c428b855107a108f637e87f6843728e4128824f091e122c45c42158a3a0272105c7c30faa2aac3f241f980620de20f0c187030a081c09d41d7894600f425341cd838a2b1c1ff41c587ca0f8c40041a782a608040c34169958e2f9a0acc2d7101505061dd83c70999043e02e8b3481530ab40fc865b116a0c2a049c2ad058a135c054877f0db21b94344822f02d21b0a020c03d092a1034151403d807a121c010866302b21904641803d090e00840d18141034e0c5c5d786c90066198c08782fd16fe07143208569140227b40e68041104a1fbc3e682a1043e134c04986a506be1de45c484490c4907360a08cb5034d07163ef865b0fa1069e0a0803d090e198c320802102b2320c0d34141807a121c331802102b2043c0a041c38f7e1e5410f8310834f00f4019848700422dfc0e186c90cc6043c2a981a70c8215a415f8159034613c418b8581088e09cc221800706be1424224823b027e057c5a286e30f521dec4c482a70e9e071416c898b0481070e01e84870042068c3fe803d00422dfc24381a30cc619042b481a70a1e14744f687e3109a1eb20d3c0330fa506862af87830b8d04be2a4854d025e27ba08fc2f30c89043e2d18640807b00f4325802102b20354015849d023e068c5af40d58c96185459585a303c22d7c28c8940813f03fc63340958b2a31c2049cb810fbe209430b84d30d4a1d3429740418416202201ec283004200f42cb86410cca2d340d18033008202542a98ab10126110c20a809f0bfe141a049c0410506008401e81a3012a024a04fc96101aa069429e4095857a0dcc3ae8c7d021d024e1418021007a165c3208033169a027c04983590be61412049c0330042056433281c2807b0084141803d01260b8c04a82df00420a0c01e8093012a16342b487c105c6191408f80330fa61f8c0d082c1043e021413984471126104c1af805100c217fc11d85090dc604fc424823e812700f414180930c8a03940d384490885069e14180930c8200f432285690066047c07281a6838b27b42b485d3153e09bc50c412d938601f205eca010fd21fb43e884d3051d02be10f84d3159d024e096863b0cc200f408f8027006600840208283158202f4057844908860f3c0b88092815f0a0c5608569007a047c0198021008202bc04981a7888e0d7c0e240938ac2038c04c809306020adc00483391946007c0d3851d105502be01e811f0ad200cc4f687e300420a0c281827301c6094c13b8275015e1a0a0d0c1a10fc502f6330812d0ad21f0431d803d023e009c0198021050617cc3e987e303420214139844708860d7c11d86e30b020db410f82c108ca142405e813f01de014412385f10fe506864f68aab0f8104b601e8283012b192417d8027004207340eb403d8066008402080950cca00f40d0802a812b0084020828300b722ec015403d80660104189866505fa18ec330802105062b040fd803d089210fc04a8393111500f6010804105062b040fd866107be28bc4f680330626199417e863b057e0c5448e809500560f24004836b08761194060803d00a2092c02d850b1706147410d86b1025a284a04ac5610066110c21f802b00120dac04a801f042a0adc0d342158066008428e823c834f08540d34315806619843e9828313da0c4c15f8273010a2d0a189c02100820a0c553864886231f943f685f10d0a134c256430f8e4a1022182c77518d1068601381a085c703a4072827311250b7e59c896311260c045828b3a85b31f2c30b8a5d0f990b1e090815e857b2cf45a6423d8c920bec11e8bb285630d2c237889081f703ec3cb4297829e00b2147c7bf043e1f94145c5f115a10a263ec87c710321fa42a58aaa80ab11cc02a428380822162088c51d0221010602080210cca1852097c33d0a2e04bc537420b8be21f32020c0210066082c3f187d30f5a3054020420b8a3a082a139c447077a0cdc2c0426f8c1214bc4378ba681e703cc506426987120e0c259425f8aa22d0a0ccca73087e110c1b7809313b2066212ac4db07d9068624b802906ae070c4e381a0848b02642c0423d8c9208f417c815500560ef4285423d84160bf211dca010eea1d2c5d388711335086e3ba897a8417168c37a41ff8eea20e45a187d083f70f1401541f781fe25920eccb1106f2160400d86f8833b06743e041d78c9203942c0844703a3))) (q (ReplayFast.packedGroup 6 0x4ec27d801d00de108c24187370076074a037c257007a002c189898916ee17044698c69122e12743ba8603114d01b60108041042a00b428e814f02a601aa033c02100820854016851d0406019c0c2814f00d7008401e800b012e239459d802b114a0f64282870100a22c4420d84230ad20d7c2e08c690ef21dec359874f10e2284a033c02d041200f4005802100820854189851d16ee04ec0ba829710ee2c1c05985690b7a1264302842304e617044698c69010a1dcc3bf8289112a1a2412985eb0c610106010851d007a002c5bb800f008209d40aa81ad120611840df813a80830c4c4d087ff0082262403580670f2e011c0368a0b057901b615680470552216c15e86d9100e05243ea406b8f7e262c0fc404186220b8c32882a70f2a1b6c3df402d808200b403789ed007a002c03687a30f4a0f543c9879900d61e52036c0470fc609940ca406b8bd21afa020c02d00de01ac01081d10846120c39b803b831a00ea016c06b0006008428e803d001609ec020802d016201b43aa827b0006008428e813b0032013c00781a715d200aa016c27b0a3a19bc0078215005a0622036c06f00d6008428e849506ae271c04c404184020104337806f00d6008428e803d00162ddc10a809700d9026601e87ff0f8217ac4f6802100162ddc1ab80310a0a2f042b48441089207b45e54097812e00ac35681130131025e24c809680db02bc0558c448083080413d806b00421474302821500da10ac020809700561ab404cc0310459025e0028027048901b613d851d0c0a001401e842300d901be03580050006008428e803d0016192c5b68b6704f60854302800f084600b40c4806d80da044c31a82a280db081c5c280050a3a051422180310132030a016cb1f005901ae010851d007a01ac03781e301620a342828b070666054c0fd8adf00da192c5b3827b041501b601e800b00d6001c010828d160e054c0d581e301622b7c5bb806d0a3a14143ff833303f601bc2b089ed012e05dc0e5866f0417040c0a285b70649072e4d0831308ba0db20bbc9ed0ac2008428e806b00de00f40f180b1000e01b41468b0716ee002c3ff815315be06ac04b800f02ee06240f981450626293441c80670cce20fa0a2c207028905de4c4851d16ee049458f8177149a19bc016417790720ab40338948812f00f4005827b02ee05e415b831303962e14220808504162d0c04b428d807a008403581e3016201b44d0800b131227b428e8b770ad20a340a9814d001e1ffc0c3818304ae09ec0928b6704de1e1c3c286d90eea20e4646428d80421474037803d00162b7c2d58027078a17645d4406d8042147401e806d1182009c01285aa83c7001c28e8b3b07820a342848155057102c601e802113da14740058b7716ba02c41a387ff073a0854055cb6d1312268405580ae81632db44f685090a0a05542b4898913420dc405783f30157134c15387930fb22fec5be80aa80d7008428e803d00120a5c0a785070b56078c0128315004200240a7851d0162108c39b800f00d609d40c340b180421474004829701610db604b87d4862b008428e8297007a053c28385ab03c62db4007818704f60de2037c03d06da01ba057c9ed13420c54413881d0fc20c6c3e78455015d0c564d089ed09e60c545b844f3986627e218ac61f0ee6225418a8471048622243ec43158f86201c3ea8bf10ada24120fcc3150fa1074601e837880df01bc0e881f887830d54282406f878216ac645802500dd13b601e87fe806b00d4322416583d60592049c21704c617ac04944eb84c61d44156823f0ef10f8656383e1113513a60138103091e2c5a26dc0df162d050e26d81430f29136e13382650f55132e24f892689871fa433b879486f30de43fb44bf8f3e203c59f881685730ae42d5802712cd0ae64c782b8896f1fc42f487e4874729042cb896d01da075c1d18a0307862472256c24f049a244c001816089571e5c4cf87f4894f0f943d843998fa61eb43f183990ff10dfe098837e8947134c3f682a90f4112764c487bf0f8e1ef432b88b68387070c3e8449b8056075c2ca886a83db0b3c3e941df83da077c2e344978cca2a1a243c1090ce20c9a05dc025017511ce239864288ef08145a7437586ea1412079c4b501e612ca23acab3156a2612160c7c105821f4a07dc4b501f61f8a237c49108dd11ce1e381d688df124c015430f861e1aa2230c0071451117e1f8861c88bb18c44708a8e872b2034327881486ef14f42a1839506ed116e1568a7685df0bbc46c443d917a10f222bc8bd10c210f63228b2b131910e61f287f4886f1e6c3c8879f0f42085c2f78832881f1fdc206c6770f2d102e327846d15e90fb610b84b6851f270c14741cd8e3228bc0e643e995fe0f864648936873711341f886a6826b04d41cd8bea87bf0d541eec41309160f6620b838308250f563d2856d0f410f46089810a879f1f4c4f587c0863f04440154307967614145dc82a2805b0f3c183831f040205d4283802d0b550c1e06f830706890f3e193832102ea273c283438f8fae18ba1b9c0ed13010d962c2801b0aba17241c78a04844715741ec85c4844309f40dcc4270c0902de4578373092a10fc05b85990eba06e46398ca8842300f440041b7836e0842053c221044619f41b280a68797184c30c83c98fe200f43f341db8c5e076c319427984f2) (q (ReplayFast.packedGroup 6 0x1904638846e80f301e4331864108de06f43e0407980f2198c321864115c214743d6407980f21f4c5bf8663031e051412d848d0c822bb40a4414584b6063c2f886630c822b8428785190289063e33186428293202444b8806828b00f45bf80790fa605245bb83eb028905264098897102105164f68a4f016502de17582ed005611bc331892680e7196c26f8b3680b7198c17980b7023e190c4eb8277092611bc24881e904e5014e0a481450cc6014c17c82fb08de016a029c14916fe2ddc03987d3028a10a4211841b0cc617e43e088f9031e0974029418f88521e5a029c989057e18a418d85f100a61a1412586e30dce1b5c392871f0812119c1a388bb02160bb40e1829f0945052621187f3028a071c17c82fb005611bc331814905d201cc21183a516ee1f4c314831b007a25fc49389ed03ea06443f187fd14ea1dcc3fa87f90ff611442b5818e83eb27b43e987fd0eea29d43f1419193da1d043f187f9054225fc314831b007a17b43fe87f50ff6144432d81f508f61144293856b12aa2b3c35083490322089a0e3c7f9007a108c314831b00e61f4c5ad84d10f82087c0e387270c321fd20e3c4290f82051415f86e3122a1e5a039c4230fe6051417b82f50056198c237864107760bcc15f84290f2e01cc3e04145884610a420d8663028a23e40e380790c86090c32285a908de12440f482730c8a119c314831b02aa1c8444c8725007a10dc131875284e719ec58e41c791f205143148423063610a420d803d0fa609143fc85ed0fea2ddc10c87fb0f2e136422880470d46071a136c62504c711443fa42558fea11643cb425390221e843db826708b1092e2f885e5061e1ba41a38570848b198c12242438cc6264412142459656090e237864480f3198c01a807908dd008e3fe87d30aa2008c54785e90ef21ebc39c8517168d08ee28e88c0845f11341f5839b0a522b3a0e8c7ad03a21f8a116c6611322132c4c1421b88a2139a105c5f7049d082658c898e8407092c286420187d611344e4840483ff030423241fb8a3219840de858d034622b42e282fb077200aa050c417082601841e8405d86aa0d5c02e40038142038c00140a197fa038c05041f98b0a07b60b781a10349078e23e82c90c650786156895a83b32b6c52082e90745074e13883b4829305240a241d1866a20e2076c277015e109c0318a370042105c51c83c301da129204ac095023209b41748a790b2626cc12741cb843a010c11941c78e2a0ffa053c5dd014d06fe30385da82ab100c0aa40a984c602a20dcc5ed04a906c6132845a835b107415840558be2015207bc42101ed04ce2888132812312241c2404d8bd2210a004c09100110016002804c814300140504003800602820d5c2fb117106a64ad879a834f11443f3418786b61f0a0c1c8130c9a20520bec7f708d21fd20bbc3e50fcd05d649587e282ab2d6c3e08b6f080d052655a82fb0779051633186450c86167c237413b88aa2072096c0630435039600881728187113420540bd84fa1994174824d0c8a190c17383c7146102de54c82f30cc619143218493092228c2059c2170262294a058c8cd045d02be13b8427147220b4058890b015d02c6213882d06ae28e407680cc815f2cec2088300815703b41a24097889a1744156899711961da2036c0210132002c05b831e80d711840f0406789f604ec00e89168083262c3c882650f7d00ee3e3836b0f85002e010851d00ce00e4460800a8073054c583400b807a002c010851d005a09fc01d806d005600e40208b77007a239408d808500d500e628e827f08521ea42428031023610fc5888039098201f2036c02d04fe008428e803d004e01b4214875f02021224151827301c604b2036c03d004200b404c89a100ce00ec28e800b16ee17041b8809708ce01b44d14097804e00f42e08371145e268418985070a0a04fc1a38359066e01ac04284410892025c3c387850dca1dd41d9831d0d95025e2e08371131226841898bd909a631a44fe854b0ef20b9405e86e5055501ae2e0837106260a241828785117e0c8a033c03b005a008401e800b16ee15a4033875f10ea01ac04b8099884e018450f40978b8226841b8826f00db0c143c2406b84fe017c0d840678042085401d802d04fe008428e803d0016010421487a90ffe00f41898b6713da2ddc03389a104de1e1411d81ff06be021422384bb0889019e24183df0e6e06340ec4041807a002c5bb86730372010201dc02d0042147401e800b07f600ec21382210ffe291c10a864b13da1f04033856900d6119c209841501320d540ec406b8bd627e457a878517f61dd454740678042147401d802d042a109c523803d0782141c1a0814f02a6025c183403b805a00ec010851d07f600845bb803d00160854020cb6d0ffe27b402084d3104a071c1f9404193121f044d087f315a20f8c12187d910362064142883c8077008428e83fb04fe00f4336820d198e1dc421f84430a3623ac63c802b01ca09e2016c02d00760104523811708550106010851b042a0834336827b148e147421188e5198e003c0158941072612642818bc1088500ee0108041042a00b428e803b040601ac01d800f00ce05f40168203007a002c10481a900da048a01dc00f00da00840208215005a14740c381830076001c14b80b3093201be01e800b0bfa076420a403b8042) (ReplayFast.packedGroup 6 0x8c43bc86e50f822a343f1423183de06f401981a90fa503a607486ac83f307bc3ff85690b0a16645b387fd005603a40f6c9a1038705043c28775037a00cc0dfc0130fa506f60568751034d0506185803304dd03a621380610c0a0b643394015822214742cb8153047614142838347027e03a40de81bf0ffa00544c487d30c520c6c01e8053158e28bc463893f00261fcc3bc86e315461a940e1803b165205020c7c4050e421fdc3ba809b873e1fd200ac1bd0a3a165c0df87fd0222054c11d8507029e03a40298a2f0fe618a418d803d158e165c283813f0a0a0d1c55181c308ce00ec5a682170aa20afc17b802b0062026c2a18291002a00fc5b08051081224bc1234015802a063c3fb41c3880a1c843ba87e3055a1dda0dfc66101bd06f628e85970c96037a074c597131e2b6c2fa80e88307263c5a5411d901a0f942f5862916da24dc1f487150e3a1a8c36f84e307d902d605a800280cf09ec336820d0a3e0e4c0c4811d00cd05362e285c70a0e14141eb814d150a057a009c0130ffe060c37787750c1a0a9c0298ac70c4a253c2a28c2f0c9609842c38643057e09ac6154183807a004c3ff40d9822602aa04ec86d0f4e09743c7402d88aa193c4a740138eea004c5d882a7037d00762c281ed0a79004e00e802d00421dd40d48aa507f61e5c36b8219054e2a940e180130f5a027408b87cc805b00b400ec01d0fc500b63ba802d158e2ec44a7402d805a18a436b877501b2060c0de825704f60a9c10c82310eda28f20dec775005a18a406c81830cde183410c828103520f943fe8519022e181420d84230fe617a439384d304a6161436081f90a86088c58541a98c9a2e820c1c2a707f614643fe864d12b5036636b877501b20fec28c881303062e8206cc2a704321e6c0e180130f8a08543d8402d8ff2007431487750c1a0a9c10c80d90bce134439381c502ee0f9440981a9094e291c0168423072a253a0d4c6d70df604c428983a70469007637787750ca221a416185451856062c00e8c2f06121b5c3ba82a704322494154895b035206f401041a98dae1dd415383ab101a1d7c0d4401d8eea183400e42618aa21ff200ec7510ff9006600e801908c5097e0278005187a093a125c3cd08d612ca122c34d075a0ec4218422f98262a6c12740f98fca03e434f41978aa225bc3b988950ef21c64317863303b615d406888310e16065c1c0833d06d1065e0cb8401005e29920e0c5bb038211b406c880e83df2c34019897c8383204c236881a83370e7c0cd877882ff1f4c4be82a7019504be03082d881cb09f4084832506420aec0e0801f017e039207cc4790fcd01ce2f5864d058a2cdc470896880b7016c03987f30fee09143fe817f01f22d7c01e8b770ff61f043fa85490be211a410b822e81f307bc0398245042a054418d817f007a1ff45af87f70fc62b1c5178b770ff61fcc3d687f508d229b43bc87730efa1ce438c87030e62247c2198ad301f200bc2d8812e848b05442b4815703de1ffc0a9c66501bf190c570864080e7016c03980df04fa095c0a8856909da08f43ff849704aa1f4a02dc15100b5037e0ab81ef00e615a41e081510ffe199430285050c6a23f2039c1510ffe01cc0ab824b03de15a428283570a0e2ddc01e805301d2263c1c181530022091406f8080848b2b1c12240e98a0a0d5c20a864901d20d12125c1ef0ad2055c28283c102a218d42fa86410ffd01ce0bf8053007a2b1c0398b77048b27b4121c07904531fdc113c439081901e65af87190ef21872039c27f02a22ddc03c87e30ff61ff413f81ef015e089c3e982c100e61eb2113c1ef0ad2055c282856910be014c5af83570056055c2b48b770a0e054c4f681f591ee074208ac7fd0fea1fec3d687f3022a1f041f584d30be202ca0abc15702a213b20abc7fb03de14743d6815700a61ff43fa87f7073e1de439c82a483df1ff43fc856b0ff5071e1df854283870a9c16a413b8ef21c6421c83fe805b108c60a400d958e0034224802d0275066628e81110b0a23943808199005500b628e851b11ca00b4380802b0b0a066209dc449158e00cc3e9813b001a08544fa82cf16da30240e181110e02110c042825e8387002c56341bd8b0a14f20c8c60f0ada29720c7c46908e20f220b1cb6700a62d7a0a0c03d0fce17842ef85d307960a043f780530fd210742258469054e2f9c35e88ab0ef21c841e68719069e101206fc07f017214aa05bc6410c860bd44c740798fe220a427587ba80b71ffc029c07900a6198c02d858d0b461684122846f01be00aa02dc079007a1c2405b846f0c7e167c0f48b7712fe30bc0a4805b0ef209b202dcb770c52123418d86a50432085c3e9805b0f8102de314848d06361c2403c80530cc619140f780b701be00ac2ce814107762ddc4bf8c2f01e2131422487fd031e1f8c0b18a790fa626244bb418f857e1d4432d87790efe2b3c39c86890432085c18687d304520bcc3b287c881bf009c26d40b780f207bc02986630b26237c05b802b16ee25fc61780df05f60bdc2648989180611243694149853a0a9c14987d2828b07bc32f40798cc6063c03c8149028a123438486430c82119c23782eb007a231c314831b0ff2134435287270ef21b8c1c887e304c21d443af87fc828b198c0a241498cc6063c0a48988831f190c32082f508dd052602d86b4828b)))) (q (q (ReplayFast.packedGroup 6 0x44461787c10bd627044f580c30c66076c30883af0a521a8405386a4822319b428c87ff00121614360816f0a76157451382df02be21ec1e740ff8cda14643278a9700ca1514004858502de17140ef848102be048429f401b8ffe11b40f7864f172a115407c87fd003600243d640fd873e1ff207cc05b128a019207bc0210fee1ffc32780f70017002400540f780661f4c3ff8b95000103ce3fb87ff0c9e07bc22a80f301f21fd401980f706261dfc3ba88bf0d1200cc18987d30ffe193c0f787c10fc61fcc10f89ff0f2e109c12c88a681f303cc3ff83530f8103de0f786210066300a079c1ef08aa1ffc32787850eea307431040ef892e1994138811f164a230c1e38ab681d30f843fa40e78e921a8c217819081c7085401040e183ca0b1a06ec8e50a0e0e1c4a08179041d036e33085190b1a037a067c0130eae02d2065c5850d8205bc0d081a515ae21ca05cc7f701721ffc23887f2817302e43f940c58c8a19042c98986817300f40be409f85da027a05ac1750f5902c64048159073e0842055c0db01c60202050c27111860b7405a8b08813319bc084892881270bcc16581b301d6039c0674091823e237c55a8641010e1912047c4770055021e5248be9060501f6329838e80db075c01583190c8901ae472887515ca00aa033c41306ae2c5a032cc2f0c39005e3838705026604ac00b80870cf1018638c834e809f1344402403b864a00ec14d404b8f5a1f8c04987c0807707740db401b88a20f94303855108be18743b988950e06248c0cb8432801f190c3208b8d131d0036195870b0a960da2004c0090a3a00342c2866d0d82083408b8941076e1732006c51d001209ec00d866f07f6003c00a8215001a1ffc088804b15be00ea025c7f30fea11443e0868b0f2d00ee035814f192e00ec2cc802b020602441038327163e062201dc505190205c43b7401b801a00241848215002a1ffc28e8b6d003615a4282803b08ce18b45088b710aa200cc3e98b43010a228c08d83588077147400a87ff042a0024184800d003615a42828347145e268401d8721009322443f9403b802a1ffc10a800d134214740048309003615a42828347037e28bc01981c50ffa063c3f9401b96da26840f7801b00661f4c01d80130f0900ee41e803b0c5d006e5b68a2f03de07145088ac70c5e1e1c3c2878b0e321c8c3ba873100820ffc03887fd0fee012431082af01fa1fca006c00904f600540f782150ffe044428e800d04420fec213864b0cda1ff4050806d06aa0d5c563802b00c203fc20a808100fa119c055801b00960a744ed82a70fa5012e5ca8138803700fc0628ac70a4615a42bb85750a0e053c0bd804b03ee214414e81bb003e0df421c86210ef21dcc38c870308021fd42188681067a1c341b4400d8a3a002410a80150ffe0444007801b06aa0d5c0158067009e00cc24c808f00ca00342b48507029e2f94223844316c20dbc0ff400d96da1f4c00682a7120a1f02032c01500121474007806700360d5c088802b0ffe08540278499011e2db401989890fa60d5413d83f700ca110c0a78449160e06142b48125054e026448287908133253c15387790db2052a047c103011d019e08b8066809f013c081848f011f108c3378b16809f07bc5b687fd011e15dc563823d00821c7444c86df0e5a1e5c023804f0f82085c16a83ed023a06d407b80f2811f08f40208715112a1e5c0278b950c5d013e02382831476085c08e4041958e08a200dc51d002a07bc10a87ff022221dc36085090a0a04fc2b4859900560f641b9842316da006c56380410872023c14e804f081d023e4ed8bc1052901063e982a70fa62b1c020816900a21de43b984190e322254233883d0c5e1754644404f8e321de431040418fa605a43bc86e5086a1f0200dc8a509320fdc4518064801300543ff81110a3a002436085050ffa1664015804107b2108c213804f0036126456087668083147400485050ad2085400a86c10ffa2d9c0f781ed0ffd002600a81ef042a1ffc28e83470132010400489a1016205bc09f808f0066071405c80cb0f2a1f943f381a70d15032e10b80410ca20ab454686e30eea1b5c39383a9138902e63e187910f8a011c20f8479043502c64d0804103de1ffc5b387fd016215a4283813f011e00cc0de87790e321b9439180f9151a061a047c9a10fa60c4c4c480130dc62a743df808f0f2102c63fe8b67134207bc0e140098132044428e835506ae00ac00780090036123c21182d900ca03740a78b170bee1e3200dc215002a1ff45b3851d001e01040f787ff0222013c019801b1312300c0a78135001a02c41098710809f08f45b38ac7015a223c09d401b80ca01040f7803317ca26246018b61001a00fc0654009822200ac10a80150a3a16140b7814f00ca0b640048033093206645f282ff16ae12e4232400980ca0b642e08585008207bc3ff8ac701c210542fa801b001228144ec8afa803725040f98b61009e006c05c83db01de171415f854516b21de43bf87190d1220fc0bb84c281c32b840738b61007e0a3c4c4817e81330d1c10a80150222147413f81f90a0e04fc0a780e90ebe05741e086ad084e0264030841501ce03845b08081009605ec5028365161505763ff89a1145e1f8c11886e30e422a3401d815c84631dd400984d70fa600cc56340e98ffe2d9c3fe80e91342) (q (ReplayFast.packedGroup 6 0x3c409389430fa60ab424b87e2808300f43fa860b01b2037c0d1896d15421ff447b8c2f05da19640e8402d945e1f043f985f1031d006e61781d0802f147402d8065135e19642878040801b00040068017003600b402b82f305d218f43e981d9185e037c10a850f0a32055c3fe8163019d015e00d801704ee003402b85f3022608ba02bc001001a005c0578277011100b605782770c7218fc044401b801a005c13b800100361684445822e80370034000801b111622ec00d800d042a00b2020cc2f016900b600086610ffa1fdc22a82e9057e00f43fa860b0fc602a43d6401b8c92000200bc00d0002005c104802d0082006c3328646808300040068017042a00f43fb802d071a1f4c37e8040805b16842d1802b12c6285200dc88b06ae080c20c40178fee1154000800d002e006c016803d01fa1fd2016c03d0fea182c30e854503f5006e04580db02c5005e000808b007a1fd41f287f708aa1de438c80170cba130a00bc00101161fdc22a877d0e622d7405c80fa801b00b400b842b002e000413b800d053a0ab43f182e90cca0c8403b813c801b00b400b87f30ff201c4034841b017208e4000803d0fea182c1f287f708aa006c32c895b12861de43bd87730e321c8c0e6870307fa29140d683ef08620e0406480570d5e1aac00681ce80371fe40348001007a1fd430583e50fee11543fe801b0fa61344035877904321a92035c6250c4230bc32e858702321f8a034c02d15950146027841d11220fe450e401780fa0004016808b02c602e401e87f50c160f943fb84550e121ff4034808700d6256c3b986ed0e0610c41af8017057e0bcc31d87d3096230ac55c897e802f182c1f2845512b61dcc381843308621de43a18739049e0934028813f011a1074027880511e623141a1819b065e005c122406b82c6182c15687eb00d61544268822b159d023630583e508aa256c4a187790ee61df439c87190e461d0c381873107fa13bc2aa89ad086210cc12582690656013c40288f3018e04cc0a3408780d200b40008087011101a6000802d011601f413b827500d1021e000870900fa00b40458163007a1fd41f287f708aa0afc179888b05f21f4c258836112fe062c0488087038d022e17482710cca02263228af308e501f601680010cc201f41748271012a02f405d84ad0c8901f6000801b0e1200043e982191806198401e87f50c160f943fb845500fa1034143839880fb1c5438c86a30ef213440c0862080d71fbc0cd87ea80d3000401e87f50fee01a43f787eb0f5604c40cd40698286000401e87f50fee115403487790e321ff41568789047e1e3a034c60b132d01060a18254805b00b4000803d0fea182c1f287f708aa1c2402085f508ea10344bf8c2f0e2a1a8c10c87d301de006c03c4041800200f43fa860b0fee11540348bff00821c643bc89970fc501a603e800100d601a401e87f5093e263c445824d03ca28c40a48c710c96256c3bc8719008101f6000806b007a1fd430587f708aa17dc138824908ea1914617898f0596090a035c415093e1284445820b163900b60008277084e018c51c8a3704a2127c0d5401f87421f8a00dc6610126047a000c07d00361fdc3ff864f03de115400087d300661fd4236802d00d61f8c23683e50c9e115426b82ad0ef21dcc09c8719112a1c0c31981db03c610c421986f3057e0ebc04283f510620b6c35c870b003e00bc0518401011a0cac1c0821d035e0da2035c7d300661fd41f28239061219b4050829d12b604e43b988950e0618cc0ed8431086603441d786f6805b00043e980330fea01f400d87f70ffe193c0f784550bce00b40458733133e1fac38c866d0ef22544050402d803603cc00d82150ffe17a42eb80010fa600cc3fa87f7005a1e643d7826706fd00b603e851900021f4c01987f507ca006c3fb87ff0c9e07bc22a806b00d20bc4206824f0e3217dc138877901ba1614032400180361fdc3ff864f08aa00b43bc87190112103400d87f708aa1ffc016864f011201f42d780130f0a1dcc079800081171ffc2f3857301da1e7a000c703043207bc3ff800105a61a8c10a80e312fe1fd4291846d086210cc30881db0662022c54884dc80fb006c3fb87ff0c9e025c3e9807d011317541f2800101c61fd203ec0970fee006c04d87790e321ffc327845500fa0224076840c81131ffc5b18215004501f63fb84550036026c3bc87190cee1ff404b87d3054e1dcc38187ff03de029432781d500020b4c10a80e303820b443fa807d089e022407685750a9e0b5c20e8942812f1fdc00d809b0ee61c0c3bc87190ffe07bc05282390c9e115414080330fea1ff41f2846d133e10c4219835f012e029c07c86330c5e076c06885690aea1dbc37b830907e9029e3fb801b01361ffc01984550ef21c642f480c3044d025e0f787ff00661fd42368433010a193c3798b090bce029c04b80f3097e08543c740f38ffe17a4061c0ed0fe5029e3ca80ed096d026e3ff87fd005a1f4c019809a814b193c22a87850eea02b43fe402f805e0294046401b81ee1fd400d8b8b0f820f940f780c3014e1e1a061c7ff0fee193c23681ef0c5e15a41f2845506ba030c394877908622a5c1af85450a75030e0f783e5014f1fe426881f080371fdc3ff80f70fea11b41f280f30c9e07bc22a84f1003616bc07f87790ee62254381843106be) (ReplayFast.packedGroup 6 0xd8c05f816503ce048c00285b4803b005c01087f50002002c0978009002210a402987ff082a122c06688e9003d005e000800b025e003c3358009002210a428c88e510ea0fec30283dd068a00ac283825700ba0b7c0ef8415097a151403d803f051e0652007c00b0ffa003c13e85510069003e000800b001e04bc017803b0056007400480110852014c00b8023004a062c0f281e9007a043c03f8737051e1fd43e9831308a20d8201ec0010016003c097802f007600ac01281e5001204dc00b819f185e00d201dc48b03190096000800b001200bc007801700a607bc012803b0a8a14f4617403b8002002c004802f001e005c01ac00100a607bc00481f4804b23dc2cd801a804700040058009005e003c00b801d00a61ffc17f80330049005e00884290cde0424274817300ce02044e1848b082200ac19d8017028a22e428640178cde0a6c072400f803a002c3fe8009002200042148053002e003c196866f021209f463f80ab00750076017800b0ffa002400880010852014c3ff8277025a008c0078b2505ba02640b9815b056a097a004c0010016014c3ff875f08fe000402987ff00161d7c3fe8009042a14740a883fb0ff61f0403987e28017007400587f508a2000402981ef0ffe223c3cb803515fe1dcc01e87fd08fe002410a81510ff61f0457a84d30bd6085c073403d80161fd400080530ffe0fa420d84510cd6045c28f87e30c0a099413a819c806b002c3fa845107ca00042a880350ef21c6436c84010ffa139408b81b10fc500d62a8800b0fea00040f080348073045c3fe40358ffa00b608b87e2803b000402981ef0ffe00743fa83e508a200dc394877906ce05ac4a78aff00ca15142a885590ffa19ac01a809d172a1f0410b803d0f1e1a4409886b70072010c06984d506be28fc0164039807208ca01ec0470072064c49a40398daa1b74351868709c2100201bc7190db21eb40988797008e099c2008a59046e072c02282af0b6500763cb801d006e1de200ec0330fa6008400080530ffe06a454787fd0a8a30bc3358519003900de01987d3054e086436c87dc806b1fd4228800100a61ffc4a784d712b61f4c14e80a10fc500be0008053095d00b65ca83670f82085c35286a30d3617943c387350e8a1ba406b87ad11e21fe41c58932804b1fd400fc4510095002e0058020802f008c3ff401582620fb2007c00100a61ffc33a80330fea11441f281ef015a1dcc44a8703001e11e42f489d1009a03e42188433057e15a41af80850a760a5408681c8801f1ebc27587e4800709c416e80a1049e093415a8003182e0bbc0b0400d84e20b74050824f049a0acc15a8003053607944a64001801e0034000803d0fea1fdc00a802d0c16134400b877901f9005e1f283510d49005600a87f9001a264a007c001002e00543fb8455007a1fd41f2800f001a009400f81670f8100961168988801f198401e87f50c1625fc1d088df0b0e119c4c780b7001e190c0f38c030a8a150c312835f07e1007e000803d0fea182c1f287f708aa1a943bc8997045a1f4c1538625003e30ba00bc015001a000401e87f50c160f943fb80b916b6005c2d78025083a196430583e508aa0e7c3bc87730efa1c6439187030e620ffc4d484ef135a10c421984b500ea00d406486a509621aec0174035883a22442778a1c804b2d6c3e180b1009e089200bc7f3006a00943fe800d002a02e4000803d0fea182c3fb845516b61fe4330803d0fea0f943e087e3002e1eb428f820d013e03144f1849a802f107412d8016806b003400a8001007a1fd430583e50fee115401a87f7083a1974006801516b602e4000803d0fea182c1f28455132e0ab407482010ef21dcc3be89430e321c8c381873101ea26a4218843315a609a41d6805107a62e3c38786b7005d00d65ad87c3009e085c2c18996805b00543fc4017842e06e4268832902621c9c34d85e50d4632ac1a586c70e421d0439d86df0e2a0cfc02a81cb0aaa04a200ac017002a009605c800d0fee11543f987c10aae1e5a00ac017000200f43fa860b0fee009428e8015185e00b40a980db006900b601680170002009400a8c2f007a1fd430587f70b1a21f401a866505da10f2016c001004a00546178017007a1fd430587f7005a16342d085a300560dcc01a8665087900d622a8079095500b6012851d0a0900960008017004a199422b87d30fee1bf40068001007a1f043cb825d04a9009600080db007a1fd43fb802d15b6016c012402d802e0e243fb402582c6182c22a8c2f11ee01943bd87fd0eb602d200bc017001a000401e87f50c161fdc01280b9006a1ff432c802d0a1e14742f98a41022900d633088ac805b28bc30583e5007a115401687f30f820d1c10b85050b2e30bc032839b05161de41d68060804b005c000803d0fea182c213843d08a6060c06d864b0cca17cc2d1803900b223dc1e083770035005e000803d0fea182c3fb8455006a109c0c18029004a168c17580d503d6079c1a280db16620ddc00b87fc806b0034000803d0fea0f9405c80350cc218ec2f987fd0a0a0d1c016403581720afc0068001007a1fd430583e50fee115401b851d002a036461781a3006a1ff43e989890cb21f043f9836105160e6c29687fa806f28bc05c800d000200f43fa860b0fee115400880410a3217ec2fc87fd18fe196403680370b42))) (q (q (ReplayFast.packedGroup 5 0x14c0f787ff0a0a0dd42848569024218dc15f81488023071401b40078002014c3ff80090c9a1ff40078003185e192c0f78021006614643e9860507f6074c00982a704ae1c8400a85050b1e0dd40038c2f0216040c2448581099210ec0084015972a30fc1538347002e004423380488023111c21f8085089218943bc87730db21bb44d38ac8801f000c00080530ffe0024326864b0846003c010848300761ff4209851906aa01bc302400f8fea0f940008423000630bc02987ff0012193432581ef001e00443fe851907f6074c5ca801b0f82085c35186d50f5a00543cb401b8006293a00cc3e50f8202cc3d6401184f61474302400f807225fc3fa864b00a607bc3ff87f90bce002c10b87c1043200343e9400b87ca1a8c39a893b0f5900160e2847902aa1c8444c888f126d000e005800100a61ffc00486510c9a192c3fe800f00061f8c2148021002209f40b983fb0212020400c80eb003a00140fe40038002014c3ff800b001219343fe800f0ff2179c328864b03de00843fa83e509a21e5c3f187ad04ce04c400188b11269000e0108219042e1f4c00187c0801f003c004864b0002014c3ff85850a3205bc2828605068e068420d84290846005c43981a500661fd422887f30bd211e444784e6802f00c40b8400f8002014c3ff80090c9a1ff400b82710016002432580010b0a14640b782230a0a03840078b0b10e5003e2c2851904e205bc070853d13b2041c2af8033170a032c2fe800e802f000402987ff186e0022007c4830b7d002e00080530ffe0024328802d0002014c3ff8bc30013000402981ef001610a40048011001e19ac00b801d00361464302825704ee2684011814d0a0e141400f8545027e07ac0f282fd02920cdc30f85430ef2149436c86e503920a4c18b87d31312090456440238002014c00b800b001e19ac214801b0a32181413b89a10012004400e81ef0ffe15a42c28141185e1e143ba801315fe1f4c01987f4803f141c282815f000e0bf200dc00100160024008800f002e0074335842900a607bc3ff80210fea007c13b86050046006c0128b2300520f5c01389d9020a020c06084ce804f14f457785ca804b008c254802b003204142c589d9171a0e5c29e401b91e2006a00cc083098e133400c80c11885008e080805f01010076335842907f6042413e8081003a008c63f80eb064a170c166402384fa0424335808f06590076214810904fa02040b9866b004e0f5c19682cd099e0efc1e185d901820ce45448c3c802f0004007866b0012004400580530ffe04bc00b80210fea0074031801f04fa05cc002802b07ae122c21240058212018c1028487064a) (ReplayFast.packedGroup 3 0xa9c3e980330fea001423c816d0026021400a400d800210a4001800900a607bc3ff84510c361fd401987d3181a1fcc2f48219149e0f9a005c001000e10a40078003185e014c0f7800b0fea00cc3e982a70c4a1de436c8037192a04c41bd400b8002001c2148003185e0024325805303de10b41f2800d0fa60a9c31280370ef1001e0078003185e000402980090c9607bc00387f5002225fc5b188f100321fe400686b50015004600387f508a2003c00080530ffe002432687fd000630bc0f7851907f6074c3f98b9508f2004439487790f0e05b43128085053a0a9c00987d3002b0a5414c82e110fe038428340138002)) (q (ReplayFast.packedGroup 1 0x2432887e30002014c3ff80090c9a00e40078c0d0002001c21480530ffe003c006800b172a17e420d8003185e07bc3f980370e521de43c38625053a) (ReplayFast.packedGroup 0 0x80530ffe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1650216 : (runProg 6 (evenMask 217) (s1650216,get4 s1650216 0) p1650216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  intro h36 h60 h100 h122 h123
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u26 := (R (R (R Z4051 u36 36) u90 90) u100 100)
  have u42 := (R (R (R Z4102 u36 36) u100 100) u106 106)
  have u50 := (R (R (R Z4106 u36 36) u100 100) u114 114)
  have u62 := (R (R (R Z4111 u36 36) u100 100) u126 126)
  have good : Claims4 f s1650216 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4123,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1194,(R (R u42 Z2142 42) u58 58),(R u124 Z3096 124)⟩,⟨Z578,Z1428,Z2401,Z3328⟩,⟨Z772,Z1583,Z2630,Z3619⟩,⟨Z999,(R u6 Z1912 6),Z2824,Z3880⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4154,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1231 57),(R u42 Z2236 42),(R u62 (R Z3181 u58 58) 62)⟩,⟨(R Z628 u69 69),(R u62 Z1485 62),Z2427,Z3385⟩,⟨(R u65 Z830 65),Z1636,(R (R Z2696 u100 100) u114 114),Z3718⟩,⟨Z1045,(R u70 Z1951 70),Z2849,Z4027⟩⟩,⟨⟨(R u26 Z424 26),Z1344,(R Z2324 u105 105),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u70 Z677 70),Z1535,Z2477,Z3470⟩,⟨Z902,(R (R (R (R Z1743 u66 66) u100 100) u106 106) u114 114),(R (R Z2751 u113 113) u125 125),Z3786⟩,⟨(R u70 Z1097 70),(R u71 Z2000 71),Z2902,(R (R Z4065 u36 36) u100 100)⟩⟩,⟨⟨Z507,Z1381,Z2359,(R u124 Z3295 124)⟩,⟨(R u71 Z721 71),Z1563,(R u50 Z2547 50),Z3572⟩,⟨(R Z947 u67 67),Z1858,(R (R Z2800 u114 114) u126 126),Z3835⟩,⟨(R u71 Z1144 71),(R (R Z2062 u72 72) u100 100),(R u57 Z2927 57),Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4128,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1202,Z2194,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z590,Z1451,Z2412,Z3339⟩,⟨Z784,Z1587,(R (R Z2644 u113 113) u123 123),Z3661⟩,⟨Z1003,(R u6 Z1923 6),Z2835,Z3884⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4164,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u26 Z1271 26),(R u124 Z2268 124),Z3211⟩,⟨(R u6 Z648 6),(R u62 Z1490 62),Z2434,Z3410⟩,⟨(R u50 Z849 50),(R u1 Z1644 1),Z2712,Z3737⟩,⟨(R Z1054 u69 69),(R u7 Z1967 7),Z2855,Z4034⟩⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z1354,Z2329,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z691 7),Z1544,Z2484,Z3510⟩,⟨(R Z924 u3 3),Z1760,(R u62 Z2755 62),Z3801⟩,⟨(R u70 Z1103 70),Z2005,Z2908,Z4071⟩⟩,⟨⟨Z519,Z1392,Z2383,Z3300⟩,⟨(R u71 Z729 71),Z1567,(R (R u50 Z2563 50) u58 58),Z3579⟩,⟨Z952,(R Z1875 u5 5),Z2806,Z3841⟩,⟨(R u71 Z1152 71),(R u57 (R u42 Z2074 42) 57),(R u57 Z3011 57),Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4135,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R Z1212 u72 72),Z2214,(R u57 Z3117 57)⟩,⟨Z607,Z1468,Z2416,Z3372⟩,⟨Z792,Z1612,(R u50 Z2648 50),Z3690⟩,⟨Z1022,(R u70 Z1938 70),Z2839,Z4017⟩⟩,⟨⟨(R u1 Z379 1),(R (R u26 Z1292 26) u58 58),Z2297,Z3233⟩,⟨(R u70 Z661 70),(R u62 (R u26 Z1500 26) 62),Z2444,Z3433⟩,⟨(R u50 (R u26 Z860 26) 50),(R u1 Z1659 1),Z2722,Z3762⟩,⟨(R u6 Z1069 6),(R u7 Z1976 7),Z2865,Z4039⟩⟩,⟨⟨Z474,(R (R Z1372 u89 89) u123 123),(R u62 (R u42 Z2335 42) 62),(R u62 Z3268 62)⟩,⟨(R u7 Z700 7),Z1549,(R u57 (R u50 Z2490 50) 57),Z3524⟩,⟨Z929,Z1783,(R u62 (R u50 Z2764 50) 62),Z3823⟩,⟨(R u7 Z1118 7),(R (R Z2033 u8 8) u36 36),(R u57 Z2919 57),Z4077⟩⟩,⟨⟨Z527,(R u124 Z1408 124),Z2388,Z3310⟩,⟨Z739,Z1572,Z2594,Z3593⟩,⟨Z973,Z1889,Z2812,Z3868⟩,⟨Z1158,(R u42 Z2121 42),(R u57 Z3015 57),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4142,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 (R u26 Z1223 26) 57),(R (R Z2222 u105 105) u123 123),(R u57 Z3124 57)⟩,⟨Z619,(R (R Z1479 u89 89) u125 125),Z2421,Z3378⟩,⟨(R u1 Z806 1),Z1620,(R u124 Z2678 124),Z3710⟩,⟨Z1037,(R u70 Z1946 70),Z2844,Z4022⟩⟩,⟨⟨(R u65 Z399 65),Z1322,Z2306,Z3245⟩,⟨(R u70 Z670 70),(R (R Z1530 u90 90) u126 126),Z2461,Z3443⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R (R Z1687 u105 105) u113 113),Z2742,Z3778⟩,⟨(R u70 Z1089 70),(R u71 Z1993 71),Z2884,Z4044⟩⟩,⟨⟨(R Z496 u3 3),(R u26 Z1376 26),(R u62 Z2345 62),(R u62 Z3278 62)⟩,⟨(R u7 Z706 7),Z1555,(R u57 Z2499 57),Z3566⟩,⟨Z937,(R (R Z1794 u67 67) u100 100),(R u62 (R u50 Z2770 50) 62),Z3828⟩,⟨(R u7 Z1129 7),Z2051,(R u57 Z2923 57),Z4082⟩⟩,⟨⟨Z574,Z1418,Z2394,Z3319⟩,⟨Z755,Z1578,Z2616,Z3613⟩,⟨Z982,(R Z1901 u69 69),Z2817,Z3876⟩,⟨Z1181,(R u42 Z2132 42),(R u124 (R u122 Z3092 122) 124),(R (R Z4107 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4124,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1196,Z2170,(R u124 Z3097 124)⟩,⟨Z579,Z1430,Z2409,Z3333⟩,⟨Z775,Z1584,Z2639,Z3620⟩,⟨Z1000,(R u6 Z1918 6),Z2829,Z3881⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4157,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 Z1232 57),(R u124 Z2255 124),(R u62 Z3182 62)⟩,⟨Z633,(R u26 Z1486 26),Z2430,Z3386⟩,⟨(R (R Z840 u89 89) u113 113),Z1637,Z2700,Z3719⟩,⟨Z1048,Z1952,Z2850,Z4028⟩⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z1345,(R (R Z2325 u105 105) u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u70 Z679 70),Z1538,Z2479,Z3472⟩,⟨Z905,(R (R (R Z1744 u66 66) u106 106) u114 114),(R (R Z2752 u113 113) u125 125),Z3787⟩,⟨(R u70 Z1099 70),(R u71 Z2002 71),Z2904,Z4067⟩⟩,⟨⟨Z510,(R u26 Z1386 26),(R (R Z2380 u106 106) u126 126),(R u124 Z3296 124)⟩,⟨(R u71 Z723 71),Z1564,(R u50 Z2548 50),Z3574⟩,⟨(R Z948 u67 67),Z1860,(R (R Z2801 u114 114) u126 126),Z3837⟩,⟨(R u71 Z1146 71),(R u57 (R u42 Z2067 42) 57),(R u57 Z2928 57),(R (R Z4090 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z4131,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,Z1204,Z2195,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z599,Z1453,Z2413,Z3341⟩,⟨(R Z786 u72 72),Z1609,(R Z2645 u123 123),Z3663⟩,⟨Z1004,(R u6 Z1924 6),Z2836,Z3885⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u26 Z1274 26),(R (R Z2271 u100 100) u106 106),Z3219⟩,⟨(R u6 Z650 6),(R u26 Z1492 26),Z2435,Z3424⟩,⟨(R u50 (R u26 Z854 26) 50),(R u1 Z1647 1),Z2713,Z3756⟩,⟨(R Z1056 u69 69),(R u7 Z1968 7),Z2856,Z4035⟩⟩,⟨⟨Z448,Z1365,(R u42 Z2330 42),Z3264⟩,⟨(R u7 Z694 7),Z1545,Z2485,Z3512⟩,⟨Z925,Z1763,(R u62 (R u50 Z2758 50) 62),Z3803⟩,⟨Z1105,Z2011,Z2909,Z4072⟩⟩,⟨⟨(R Z521 u67 67),(R Z1400 u60 60),Z2384,(R u124 Z3307 124)⟩,⟨(R u71 Z730 71),Z1569,(R (R u50 Z2565 50) u58 58),Z3581⟩,⟨Z962,Z1880,Z2807,Z3854⟩,⟨(R u71 Z1153 71),(R u57 Z2076 57),(R u57 Z3012 57),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4136,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1213 u72 72),(R (R Z2217 u105 105) u123 123),(R u57 Z3118 57)⟩,⟨Z610,(R (R Z1476 u89 89) u125 125),Z2418,Z3373⟩,⟨(R u1 Z795 1),Z1615,(R u50 Z2651 50),Z3696⟩,⟨(R Z1027 u5 5),(R u70 Z1940 70),Z2840,Z4018⟩⟩,⟨⟨(R u1 Z383 1),(R (R u26 Z1293 26) u58 58),Z2299,Z3234⟩,⟨(R u70 Z664 70),Z1509,Z2456,Z3434⟩,⟨(R u50 (R u26 Z863 26) 50),(R u65 Z1670 65),Z2729,Z3763⟩,⟨(R u6 Z1073 6),(R u7 Z1978 7),Z2880,Z4040⟩⟩,⟨⟨Z484,(R Z1373 u123 123),(R u42 Z2340 42),Z3272⟩,⟨(R u7 Z701 7),Z1550,(R u57 (R u50 Z2493 50) 57),Z3546⟩,⟨Z931,Z1784,(R u50 Z2765 50),Z3824⟩,⟨(R u7 Z1120 7),(R (R Z2034 u8 8) u36 36),(R u57 Z2920 57),(R (R Z4078 u36 36) u100 100)⟩⟩,⟨⟨Z550,Z1409,Z2389,(R Z3314 u126 126)⟩,⟨Z746,Z1573,Z2600,Z3596⟩,⟨Z974,Z1892,Z2813,Z3873⟩,⟨Z1163,(R u42 Z2124 42),(R u124 (R u122 Z3089 122) 124),(R (R Z4103 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4143,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 (R u26 Z1225 26) 57),Z2223,(R u62 Z3174 62)⟩,⟨Z622,(R (R Z1480 u89 89) u125 125),Z2422,Z3380⟩,⟨(R u1 Z811 1),Z1621,Z2680,Z3713⟩,⟨Z1039,(R u70 Z1947 70),Z2845,Z4023⟩⟩,⟨⟨(R u65 Z405 65),Z1328,Z2311,Z3246⟩,⟨(R u70 Z673 70),(R (R Z1532 u90 90) u126 126),Z2464,Z3445⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z1693,(R (R Z2747 u113 113) u125 125),Z3780⟩,⟨(R u70 Z1091 70),(R u71 Z1994 71),Z2890,Z4047⟩⟩,⟨⟨Z503,(R u26 Z1377 26),(R u62 (R u42 Z2346 42) 62),(R u62 Z3279 62)⟩,⟨(R u71 Z714 71),Z1558,(R u57 Z2502 57),Z3568⟩,⟨Z939,(R (R Z1795 u67 67) u100 100),(R u62 (R u50 Z2771 50) 62),Z3829⟩,⟨(R u7 Z1130 7),(R (R Z2059 u72 72) u100 100),(R u57 Z2924 57),Z4084⟩⟩,⟨⟨Z575,(R u124 Z1419 124),Z2395,Z3320⟩,⟨Z758,Z1579,Z2618,Z3614⟩,⟨Z983,(R Z1904 u69 69),Z2820,Z3877⟩,⟨(R Z1184 u8 8),(R u42 Z2135 42),(R u124 (R u122 Z3093 122) 124),(R (R Z4108 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4126,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1198,Z2191,(R u124 (R Z3103 u123 123) 124)⟩,⟨Z580,Z1433,Z2410,Z3335⟩,⟨Z778,Z1585,(R (R Z2641 u113 113) u123 123),Z3644⟩,⟨Z1001,(R u6 Z1920 6),Z2833,Z3882⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4158,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1234 57),Z2256,(R u62 (R Z3183 u58 58) 62)⟩,⟨(R u6 Z638 6),(R u26 Z1487 26),Z2432,Z3388⟩,⟨Z845,Z1638,Z2704,Z3722⟩,⟨(R Z1051 u69 69),Z1958,Z2853,Z4031⟩⟩,⟨⟨(R u26 Z433 26),Z1346,(R (R Z2327 u105 105) u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨Z686,Z1541,Z2482,Z3501⟩,⟨Z907,(R (R (R (R Z1745 u66 66) u100 100) u106 106) u114 114),Z2753,Z3789⟩,⟨(R u70 Z1100 70),(R u71 Z2003 71),Z2906,Z4068⟩⟩,⟨⟨Z513,(R u26 Z1387 26),(R (R Z2381 u106 106) u126 126),(R u124 Z3297 124)⟩,⟨(R u71 Z726 71),Z1565,(R u50 Z2560 50),Z3575⟩,⟨(R Z949 u67 67),Z1869,(R (R Z2804 u114 114) u126 126),Z3839⟩,⟨(R u71 Z1148 71),(R u57 (R u42 Z2070 42) 57),(R (R u57 Z2929 57) u58 58),Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z4132,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,Z1207,Z2201,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R Z601 u5 5),Z1457,Z2414,Z3352⟩,⟨(R Z787 u72 72),Z1610,(R (R Z2646 u113 113) u123 123),Z3670⟩,⟨Z1009,(R u6 Z1925 6),Z2837,Z3886⟩⟩,⟨⟨(R u1 Z370 1),(R u26 Z1277 26),Z2276,Z3231⟩,⟨(R u6 Z651 6),(R u62 (R u26 Z1494 26) 62),Z2437,Z3425⟩,⟨(R u26 Z856 26),(R u1 Z1650 1),Z2719,Z3759⟩,⟨(R u6 Z1063 6),(R u7 Z1971 7),Z2857,(R (R Z4036 u36 36) u100 100)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),(R (R Z1370 u89 89) u123 123),(R u62 Z2332 62),(R u62 Z3266 62)⟩,⟨(R u7 Z695 7),Z1546,Z2486,Z3519⟩,⟨Z926,(R (R Z1768 u3 3) u36 36),(R u50 Z2759 50),Z3805⟩,⟨Z1110,Z2019,Z2910,Z4073⟩⟩,⟨⟨(R Z522 u67 67),Z1406,Z2385,(R u124 Z3308 124)⟩,⟨(R u71 Z732 71),Z1570,(R (R u50 Z2566 50) u58 58),Z3589⟩,⟨Z966,Z1883,Z2808,Z3861⟩,⟨(R u71 Z1155 71),(R u57 Z2078 57),(R u57 Z3013 57),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4139,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1214 u72 72),(R (R Z2219 u105 105) u123 123),(R u57 Z3122 57)⟩,⟨Z613,(R (R Z1477 u89 89) u125 125),Z2419,Z3375⟩,⟨(R u1 Z798 1),Z1618,Z2654,Z3707⟩,⟨Z1032,(R u70 Z1941 70),Z2841,Z4019⟩⟩,⟨⟨Z391,(R (R u26 Z1294 26) u58 58),Z2301,Z3236⟩,⟨(R u70 Z667 70),Z1510,Z2458,Z3437⟩,⟨Z872,(R u65 Z1673 65),Z2730,Z3775⟩,⟨(R u6 Z1074 6),(R u71 Z1988 71),Z2881,Z4042⟩⟩,⟨⟨Z493,(R (R Z1374 u89 89) u123 123),(R u62 (R u42 Z2341 42) 62),Z3273⟩,⟨(R u7 Z703 7),Z1552,(R u57 (R u50 Z2496 50) 57),Z3563⟩,⟨Z933,Z1786,(R u50 Z2766 50),Z3826⟩,⟨(R u7 Z1126 7),Z2040,(R u57 Z2921 57),Z4080⟩⟩,⟨⟨Z553,(R u124 Z1410 124),Z2390,Z3317⟩,⟨Z749,Z1575,Z2607,Z3606⟩,⟨Z978,Z1895,Z2814,Z3874⟩,⟨Z1172,(R u42 Z2126 42),(R u124 (R u122 Z3090 122) 124),(R (R Z4104 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4146,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 (R u26 Z1226 26) 57),(R u42 Z2224 42),(R u62 (R Z3179 u58 58) 62)⟩,⟨Z625,Z1481,Z2424,Z3382⟩,⟨(R u65 Z821 65),Z1634,(R u124 Z2682 124),Z3715⟩,⟨Z1041,(R u70 Z1949 70),Z2846,Z4024⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1334,Z2317,Z3247⟩,⟨(R u70 Z674 70),(R (R Z1533 u90 90) u126 126),Z2470,Z3446⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u50 (R u42 Z1701 42) 50),(R (R Z2748 u113 113) u125 125),Z3782⟩,⟨(R u70 Z1093 70),(R u71 Z1997 71),Z2894,Z4063⟩⟩,⟨⟨Z504,(R u26 Z1378 26),(R u62 (R u42 Z2348 42) 62),(R u62 Z3280 62)⟩,⟨(R u71 Z717 71),Z1561,(R u57 Z2503 57),Z3569⟩,⟨Z942,(R (R Z1797 u67 67) u100 100),Z2782,Z3830⟩,⟨(R u71 Z1139 71),(R (R Z2060 u72 72) u100 100),(R u57 Z2925 57),Z4085⟩⟩,⟨⟨Z576,(R u124 Z1420 124),Z2398,Z3321⟩,⟨(R Z760 u8 8),Z1581,Z2626,Z3615⟩,⟨Z988,Z1905,Z2821,Z3878⟩,⟨(R Z1187 u8 8),(R (R u42 Z2138 42) u58 58),(R u124 (R u122 Z3094 122) 124),(R (R Z4109 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4127,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1200,Z2193,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z587,Z1450,Z2411,Z3337⟩,⟨Z781,Z1586,(R (R Z2642 u113 113) u123 123),Z3651⟩,⟨Z1002,(R u6 Z1921 6),Z2834,Z3883⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4161,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1235 57),(R u124 Z2259 124),(R u62 (R Z3184 u58 58) 62)⟩,⟨(R u6 Z642 6),(R u62 (R u26 Z1488 26) 62),Z2433,Z3390⟩,⟨(R u26 Z847 26),Z1639,Z2707,Z3733⟩,⟨(R Z1053 u69 69),(R u7 Z1962 7),Z2854,Z4033⟩⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z1348,(R (R Z2328 u105 105) u125 125),(R Z3262 u123 123)⟩,⟨(R u7 Z688 7),Z1543,Z2483,Z3509⟩,⟨Z911,Z1746,(R u50 Z2754 50),Z3792⟩,⟨(R u70 Z1102 70),(R u71 Z2004 71),Z2907,Z4069⟩⟩,⟨⟨Z516,(R u26 Z1389 26),Z2382,Z3299⟩,⟨(R u71 Z727 71),Z1566,(R (R u50 Z2562 50) u58 58),Z3578⟩,⟨Z951,(R Z1874 u5 5),(R (R Z2805 u114 114) u126 126),Z3840⟩,⟨(R u71 Z1150 71),(R u57 (R u42 Z2072 42) 57),(R u57 Z3010 57),Z4093⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4134,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R Z1210 u72 72),Z2205,(R u57 Z3116 57)⟩,⟨(R Z602 u5 5),Z1462,Z2415,Z3353⟩,⟨(R Z789 u72 72),Z1611,Z2647,Z3689⟩,⟨Z1013,(R u70 Z1935 70),Z2838,Z4015⟩⟩,⟨⟨(R u1 Z373 1),(R (R u26 Z1291 26) u58 58),Z2287,Z3232⟩,⟨(R u6 Z653 6),(R u62 (R u26 Z1499 26) 62),Z2440,Z3427⟩,⟨(R u50 Z858 50),(R u1 Z1653 1),Z2721,Z3760⟩,⟨(R u6 Z1067 6),(R u7 Z1974 7),Z2859,Z4038⟩⟩,⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),(R (R Z1371 u89 89) u123 123),Z2333,(R u62 Z3267 62)⟩,⟨(R u7 Z697 7),Z1547,Z2487,Z3522⟩,⟨Z928,(R (R Z1769 u3 3) u36 36),(R u62 Z2761 62),Z3806⟩,⟨(R u7 Z1116 7),Z2025,Z2911,Z4076⟩⟩,⟨⟨(R Z526 u67 67),Z1407,Z2387,(R u124 Z3309 124)⟩,⟨Z735,Z1571,(R (R u50 Z2567 50) u58 58),Z3591⟩,⟨Z969,Z1886,Z2811,Z3866⟩,⟨(R u71 Z1156 71),(R u57 Z2080 57),(R u57 Z3014 57),Z4098⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4141,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 (R u26 Z1220 26) 57),(R (R Z2220 u105 105) u123 123),(R u57 Z3123 57)⟩,⟨Z616,(R Z1478 u125 125),Z2420,Z3376⟩,⟨(R u1 Z802 1),Z1619,(R u50 Z2660 50),Z3708⟩,⟨Z1035,(R u70 Z1944 70),Z2843,(R (R Z4020 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z396 65),(R (R u26 Z1295 26) u58 58),Z2302,Z3237⟩,⟨(R u70 Z668 70),(R (R Z1529 u90 90) u126 126),Z2459,Z3441⟩,⟨(R (R Z892 u66 66) u90 90),(R u65 Z1679 65),Z2736,Z3776⟩,⟨(R u70 Z1086 70),(R u71 Z1991 71),Z2883,Z4043⟩⟩,⟨⟨(R Z495 u3 3),Z1375,(R u42 Z2342 42),Z3274⟩,⟨(R u7 Z704 7),Z1553,(R u57 (R u50 Z2497 50) 57),Z3564⟩,⟨Z935,Z1789,(R u62 Z2768 62),Z3827⟩,⟨(R u7 Z1127 7),Z2045,(R u57 Z2922 57),Z4081⟩⟩,⟨⟨Z560,(R u124 Z1411 124),Z2392,Z3318⟩,⟨Z752,Z1576,Z2615,Z3610⟩,⟨Z979,(R Z1900 u69 69),Z2815,Z3875⟩,⟨Z1176,(R u42 Z2130 42),(R u124 (R u122 Z3091 122) 124),(R (R Z4105 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4153,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1229 57),(R u42 Z2227 42),(R u62 (R Z3180 u58 58) 62)⟩,⟨(R Z627 u69 69),(R u26 Z1482 26),Z2425,Z3384⟩,⟨(R u65 Z824 65),Z1635,(R u124 Z2691 124),Z3716⟩,⟨Z1043,(R u70 Z1950 70),Z2847,Z4026⟩⟩,⟨⟨Z421,Z1343,(R (R Z2323 u105 105) u125 125),Z3257⟩,⟨(R u70 Z676 70),Z1534,Z2472,Z3469⟩,⟨Z898,(R u50 (R u42 Z1710 42) 50),(R Z2750 u125 125),Z3784⟩,⟨(R u70 Z1095 70),(R u71 Z1999 71),Z2899,Z4064⟩⟩,⟨⟨Z506,Z1380,Z2357,Z3284⟩,⟨(R u71 Z720 71),Z1562,(R u57 Z2505 57),Z3570⟩,⟨(R Z945 u67 67),Z1852,Z2783,Z3833⟩,⟨(R u71 Z1142 71),(R Z2061 u72 72),(R u57 Z2926 57),Z4086⟩⟩,⟨⟨Z577,(R u124 Z1421 124),Z2399,Z3327⟩,⟨Z771,Z1582,Z2627,Z3616⟩,⟨Z996,(R u6 Z1909 6),Z2823,Z3879⟩,⟨Z1191,(R (R u42 Z2140 42) u58 58),(R u124 Z3095 124),(R (R Z4112 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1650216 ok1650216)
