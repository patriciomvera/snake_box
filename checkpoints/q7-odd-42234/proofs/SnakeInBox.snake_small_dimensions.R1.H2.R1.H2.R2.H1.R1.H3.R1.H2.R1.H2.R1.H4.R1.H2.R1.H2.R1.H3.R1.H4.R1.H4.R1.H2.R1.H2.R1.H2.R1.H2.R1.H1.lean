import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3457353) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129204227498147) (lf 123158724870216) (lf 129204227498147) (lf 129204227498147)) (lf 128107132035269) (lf 136905372803273)) (node (node (lf 1319057) (lf 11275378728) (lf 1319057) (lf 1319057)) (lf 103916265447573) (lf 114912858317001) (lf 111225898279995991999184976)) (node (node (lf 102814874558611) (lf 16644104312) (lf 102814874558611) (lf 102814874558611)) (lf 103366643761306) (lf 136903761928345) (lf 140754468700348)) (node (node (lf 8265006124671490523280) (lf 123156577386536) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 96718788228421268288176160) (lf 123710025195679) (lf 3449251))) (node (node (node (lf 1122437) (lf 3391835) (lf 1122437) (lf 1122437)) (node (lf 11611234469) (lf 138552693194836) (lf 11611234469) (lf 11611234469)) (lf 129207314784459) (lf 129758144315562)) (node (node (lf 117110136316053) (lf 15033171973) (lf 117110136316053) (lf 117110136316053)) (lf 855785096552431766) (lf 990910679573102740) (lf 9445818464107210014896)) (node (node (lf 10805813403) (lf 13422960712) (lf 10805813403) (lf 10805813403)) (lf 139100906021045) (lf 999920078253801626) (lf 2105473)) (node (node (lf 810742502202318980) (lf 12080414772) (lf 810742502202318980) (lf 810742502202318980)) (lf 9445602264933327044768) (lf 106390194929471083827036192) (lf 3244303))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449600047) (lf 136354072559706) (lf 7449600047) (lf 7449600047)) (lf 14027432133) (lf 1080994218401956012)) (node (node (lf 100615582834835) (lf 1105937) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023577) (lf 48934106603593) (lf 2040039)) (node (node (lf 4228112411) (lf 16107315312) (lf 4228112411) (lf 4228112411)) (lf 35738356244511) (lf 123709890977949) (lf 70926889394241)) (node (node (lf 8486285992611741450374) (lf 15704965174) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 117111747322053) (lf 1612349146718330950) (lf 3375401))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 62126769446957) (lf 15705358438) (lf 62126769446957) (lf 62126769446957)) (lf 13893198023) (lf 132507192090799)) (node (node (lf 101715631349909) (lf 14228185172) (lf 101715631349909) (lf 101715631349909)) (lf 136902151184537) (lf 66526426767385) (lf 17249018041)) (node (node (lf 53330676293663) (lf 123155503644696) (lf 53330676293663) (lf 53330676293663)) (lf 105015911309471) (lf 9298167940976811278492) (lf 141303956250849)) (node (node (lf 128104984289447) (lf 138550948364346) (lf 128104984289447) (lf 128104984289447)) (lf 127007083520195) (lf 57731273269289) (lf 3506491)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 129205167055019) (lf 131954818023496) (lf 129205167055019) (lf 129205167055019)) (lf 8560262142083443769540) (lf 1117024664621465800)) (node (node (lf 1812127763) (lf 12214902838) (lf 1812127763) (lf 1812127763)) (lf 103366442524820) (lf 132506252353741) (lf 111225898279994892218925104)) (node (node (lf 120407194820755) (lf 17046757502) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026797) (lf 52233044189259) (lf 69826438225983)) (node (node (lf 11476967587) (lf 131952670539816) (lf 11476967587) (lf 11476967587)) (lf 106115691389105) (lf 140202699612319) (lf 3383707))) (node (node (node (lf 73735) (lf 3408225) (lf 73735) (lf 73735)) (node (lf 12685025453) (lf 14362116182) (lf 12685025453) (lf 12685025453)) (lf 129207314768067) (lf 62129722662989)) (node (node (lf 7822230220957683957892) (lf 15435874309) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524279136309) (lf 990910679573102740) (lf 9445818463007429755056)) (node (node (lf 10805813397) (lf 14362484822) (lf 10805813397) (lf 10805813397)) (lf 106115557138589) (lf 122060489179290) (lf 70927023841345)) (node (node (lf 30239724216359) (lf 136351522422836) (lf 30239724216359) (lf 30239724216359)) (lf 5033746499) (lf 141302345490649) (lf 3162391))) (node (node (node (lf 7379454313395251101828) (lf 3441009) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040468655) (lf 126458870415456) (lf 16040468655) (lf 16040468655)) (lf 15906480325) (lf 69826572574823)) (node (node (lf 6715326495144419672198) (lf 11275395112) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974313) (lf 66526963769431) (lf 2089175)) (node (node (lf 12819112095) (lf 16912621692) (lf 12819112095) (lf 12819112095)) (lf 69823350956079) (lf 139103053766861) (lf 70926084087873)) (node (node (lf 1384489) (lf 139650191573046) (lf 1384489) (lf 1384489)) (lf 954875284410613892) (lf 15638257831) (lf 3522857))) (node (node (node (lf 1302663) (lf 3408255) (lf 1302663) (lf 1302663)) (node (lf 91882494649641645356941328) (lf 139653412798566) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 16040714439) (lf 131407411994831)) (node (node (lf 7969714099905612644488) (lf 14630838362) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9150449853405433495704) (lf 119311441764505) (lf 141303956185305)) (node (node (lf 53330676293657) (lf 131951596797976) (lf 53330676293657) (lf 53330676293657)) (lf 9371810785588751548574) (lf 69825498701915) (lf 9482770506747171700928)) (node (node (lf 6789194545579406164104) (lf 117660629778496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127008023044291) (lf 66527500738633) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 1053944579064430763) (lf 117661971955796) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8560262142083443769480) (lf 1117024664621220008)) (node (node (lf 84672462880915) (lf 12885991488) (lf 84672462880915) (lf 84672462880915)) (lf 1499191) (lf 8855446076609906966672) (lf 132507192074449)) (node (node (lf 981871590655615122) (lf 11275477032) (lf 981871590655615122) (lf 981871590655615122)) (lf 95509714816837451367415836) (lf 1558297154291458074) (lf 14093889002892771967038)) (node (node (lf 88253503491431971867082756) (lf 100067638165556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557171361) (lf 9371954918371161129118) (lf 3178765))) (node (node (node (lf 1122439) (lf 3391845) (lf 1122439) (lf 1122439)) (node (lf 15906349229) (lf 136353804124246) (lf 15906349229) (lf 15906349229)) (lf 5436448843) (lf 132507057873101)) (node (node (lf 30238650343447) (lf 16107044869) (lf 30238650343447) (lf 30238650343447)) (lf 31339772715033) (lf 1540279456911376406) (lf 991285)) (node (node (lf 14832345237) (lf 15033573472) (lf 14832345237) (lf 14832345237)) (lf 139100905971885) (lf 68725987057755) (lf 70927023743073)) (node (node (lf 56628540137507) (lf 105565330604086) (lf 56628540137507) (lf 56628540137507)) (lf 111063963566275) (lf 9445746397716005191840) (lf 3522841))) (node (node (node (lf 9887797121271134814212) (lf 3375481) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12819226791) (lf 138553498501216) (lf 12819226791) (lf 12819226791)) (lf 5436465223) (lf 69826572574767)) (node (node (lf 1253401) (lf 12214919222) (lf 1253401) (lf 1253401)) (lf 106115288703145) (lf 66526426882073) (lf 1761463)) (node (node (lf 14966579355) (lf 98966247473176) (lf 14966579355) (lf 14966579355)) (lf 69823216705567) (lf 123709890928797) (lf 141304359002305)) (node (node (lf 89464347826474012186542088) (lf 117660227125306) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 47834058006599) (lf 66527500755045) (lf 3359031))) (node (node (node (lf 1695903) (lf 3539327) (lf 1695903) (lf 1695903)) (node (lf 132503030833321) (lf 17047568510) (lf 132503030833321) (lf 132503030833321)) (lf 53331750412361) (lf 9372026984762366017710)) (node (node (lf 1269787) (lf 1106020) (lf 1269787) (lf 1269787)) (lf 11584834534455803985946) (lf 136904298930389) (lf 2072701)) (node (node (lf 123708011454623) (lf 98967321215016) (lf 123708011454623) (lf 123708011454623)) (lf 1581121) (lf 69825498701855) (lf 3162371)) (node (node (lf 8560118009301034123400) (lf 126456722931776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1646665) (lf 66528037642281) (lf 3473729)))) (node (node (node (node (lf 73733) (lf 3473751) (lf 73733) (lf 73733)) (node (lf 4094009387) (lf 126458065109076) (lf 4094009387) (lf 4094009387)) (lf 120410416455883) (lf 131407411765419)) (node (node (lf 99516339626131) (lf 14228168788) (lf 99516339626131) (lf 99516339626131)) (lf 1396146674501730326) (lf 121510599237781) (lf 141303419314353)) (node (node (lf 1286173) (lf 12482723857) (lf 1286173) (lf 1286173)) (lf 106115557187741) (lf 122610379350171) (lf 17249067231)) (node (node (lf 99517413531813) (lf 116560312827956) (lf 99517413531813) (lf 99517413531813)) (lf 7121298999747529801888) (lf 53332555735073) (lf 3293453))) (node (node (node (lf 1122313) (lf 3457383) (lf 1122313) (lf 1122313)) (node (lf 4228259887) (lf 14630551642) (lf 4228259887) (lf 4228259887)) (lf 14027432139) (lf 139104396091597)) (node (node (lf 47832446984211) (lf 16912449541) (lf 47832446984211) (lf 47832446984211)) (lf 35737953542169) (lf 14967054551) (lf 827477)) (node (node (lf 2214846491) (lf 15436226662) (lf 2214846491) (lf 2214846491)) (lf 9298023808193998979228) (lf 53332555767837) (lf 70926889590881)) (node (node (lf 127004935774371) (lf 119858981978166) (lf 127004935774371) (lf 127004935774371)) (lf 97926090784102505085681668) (lf 7315693605) (lf 3277083))) (node (node (node (lf 1679533) (lf 3473785) (lf 1679533) (lf 1679533)) (node (lf 1450033) (lf 16107044964) (lf 1450033) (lf 1450033)) (lf 7449862223) (lf 13503584176538181550126)) (node (node (lf 84628054252196339615170568) (lf 12886007872) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614280873) (lf 66526426865689) (lf 8120901689)) (node (node (lf 8191210140627843104918) (lf 109961363914776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405471) (lf 139103053717661) (lf 141304224751809)) (node (node (lf 101716168335525) (lf 126456320278586) (lf 101716168335525) (lf 101716168335525)) (lf 56630687948871) (lf 62129454243913) (lf 3522871))) (node (node (node (lf 270353) (lf 1187973) (lf 270353) (lf 270353)) (node (lf 8855234388183685070992) (lf 138555109113976) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 62128917192781) (lf 70926084202605)) (node (node (lf 10404224882845128286226) (lf 1917063) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399583387) (lf 136903762026649) (lf 141304224522429)) (node (node (lf 7084274890716363292816) (lf 109962437656616) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738221944865) (lf 69825364418591) (lf 3227907)) (node (node (lf 1342097980676988962) (lf 138551351017536) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 119310502125765) (lf 132506789404841) (lf 3178821))))) (node (node (node (node (node (lf 1204357) (lf 3490121) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 13422592072) (lf 129205167038635) (lf 129205167038635)) (lf 128107668906181) (lf 136905372803241)) (node (node (lf 1450129) (lf 12080021509) (lf 1450129) (lf 1450129)) (lf 101716973625493) (lf 123709085573321) (lf 111225898279995991999184944)) (node (node (lf 120407060603027) (lf 16912449543) (lf 120407060603027) (lf 120407060603027)) (lf 104466155389082) (lf 8265118743802991411352) (lf 139104060407996)) (node (node (lf 1335331) (lf 11275108392) (lf 1335331) (lf 1335331)) (lf 96718788228421268019740704) (lf 122610245099727) (lf 3482023))) (node (node (node (lf 1220741) (lf 3440987) (lf 1220741) (lf 1220741)) (node (lf 12684992683) (lf 139652204838996) (lf 12684992683) (lf 12684992683)) (lf 120410416439491) (lf 130857655943338)) (node (node (lf 117110136348821) (lf 15033475168) (lf 117110136348821) (lf 117110136348821)) (lf 1515577) (lf 120960776315028) (lf 8892402629997261095088)) (node (node (lf 10537361557) (lf 14227767313) (lf 10537361557) (lf 10537361557)) (lf 139100906021037) (lf 122060556427418) (lf 70927023841401)) (node (node (lf 1368103) (lf 126455917625396) (lf 1368103) (lf 1368103)) (lf 9445602263833815416992) (lf 106390194929469984315408416) (lf 3260687))) (node (node (node (lf 110512261243017) (lf 3309935) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702699) (lf 138553095848026) (lf 11879702699) (lf 11879702699)) (lf 14832771277) (lf 1135037413930401964)) (node (node (lf 118207768879251) (lf 1187975) (lf 118207768879251) (lf 118207768879251)) (lf 66524279021593) (lf 66526426882133) (lf 2040023)) (node (node (lf 86441664369572614550798358) (lf 16643981329) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823350956091) (lf 121510733455565) (lf 70926621089889)) (node (node (lf 8486322021408760414342) (lf 131953610063926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 7822338331541218279556) (lf 1612349146718330918) (lf 3408169))) (node (node (node (lf 9961593105864873607174) (lf 3416479) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 62126769446953) (lf 131956831289446) (lf 62126769446953) (lf 62126769446953)) (lf 14966972619) (lf 132507192058063)) (node (node (lf 101715094446217) (lf 14362001415) (lf 101715094446217) (lf 101715094446217)) (lf 136901614182553) (lf 123709622509781) (lf 16712016089)) (node (node (lf 35736342732825) (lf 10201366552) (lf 35736342732825) (lf 35736342732825)) (lf 140200551866543) (lf 9298167940976408625308) (lf 141303956250817)) (node (node (lf 128105521160357) (lf 139650460008506) (lf 128105521160357) (lf 128105521160357)) (lf 118211393167559) (lf 66528037642341) (lf 3522875)))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 129205167022243) (lf 136352864600136) (lf 129205167022243) (lf 129205167022243)) (lf 7969930299079227113608) (lf 1117024664621465768)) (node (node (lf 10134659219) (lf 12482723845) (lf 10134659219) (lf 10134659219)) (lf 101167217803412) (lf 132506252353737) (lf 141303419363565)) (node (node (lf 120409073901723) (lf 10200743953) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026781) (lf 51133398212635) (lf 1720445434923434078)) (node (node (lf 11476983971) (lf 136350717116456) (lf 11476983971) (lf 11476983971)) (lf 141300197744825) (lf 9371954918371161194702) (lf 3178761))) (node (node (node (lf 188423) (lf 3440993) (lf 188423) (lf 188423)) (node (lf 15906250925) (lf 126458199326806) (lf 15906250925) (lf 15906250925)) (lf 981897982156300482) (lf 62129722662957)) (node (node (lf 1237015) (lf 15436128358) (lf 1237015) (lf 1237015)) (lf 35737953558569) (lf 1761367) (lf 1024121)) (node (node (lf 12684894365) (lf 14630469649) (lf 12684894365) (lf 12684894365)) (lf 139101174472885) (lf 1810525) (lf 70927023808625)) (node (node (lf 56628003282983) (lf 138550545711156) (lf 56628003282983) (lf 56628003282983)) (lf 13356277955) (lf 141302345441441) (lf 3375385))) (node (node (node (lf 237585) (lf 3457393) (lf 237585) (lf 237585)) (node (lf 11745452199) (lf 15705309280) (lf 11745452199) (lf 11745452199)) (lf 15906611405) (lf 62129856897103)) (node (node (lf 7896026202252887867526) (lf 12080021511) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101717107974297) (lf 53332287348761) (lf 2089143)) (node (node (lf 14966595743) (lf 17046683665) (lf 14966595743) (lf 14966595743)) (lf 69823350956063) (lf 139103053766813) (lf 141304359002361)) (node (node (lf 22542605918217) (lf 105565599039546) (lf 22542605918217) (lf 22542605918217)) (lf 954875284611965060) (lf 1071984270166769830) (lf 3260715))) (node (node (node (lf 1433735) (lf 3441023) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 16108044400) (lf 106114751783085) (lf 106114751783085)) (lf 16040845519) (lf 140203773485263)) (node (node (lf 7969822186296669536392) (lf 15033171975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 123709622509769) (lf 141303956185273)) (node (node (lf 87045020344130017658339344) (lf 136349643374616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9371810785588751483038) (lf 69825498701911) (lf 9482770506747171569856)) (node (node (lf 8560118009301034123428) (lf 119859653066816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7896134315035445444742) (lf 66527500738601) (lf 3375425)))) (node (node (node (node (lf 1597603) (lf 3359063) (lf 1597603) (lf 1597603)) (node (lf 1053944578930204834) (lf 119860995244116) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8560262142083443753096) (lf 131407546245323)) (node (node (lf 1220629) (lf 13422362629) (lf 1220629) (lf 1220629)) (lf 34638441930775) (lf 1744981) (lf 132507192074417)) (node (node (lf 981886983952629915) (lf 12080783412) (lf 981886983952629915) (lf 981886983952629915)) (lf 95509714830349899516968988) (lf 12765570287955624935450) (lf 14093889002892771967038)) (node (node (lf 95119098552483) (lf 102266661453876) (lf 95119098552483) (lf 95119098552483)) (lf 106115557105825) (lf 9371954918370892693662) (lf 3195149))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 138552827412566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5167996997) (lf 132507057873069)) (node (node (lf 47830836387863) (lf 16107217008) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136297) (lf 12617996333166656798742) (lf 1024101)) (node (node (lf 14832607389) (lf 819217) (lf 14832607389) (lf 14832607389)) (lf 139100905971869) (lf 53332555816989) (lf 70927023743041)) (node (node (lf 56628540203047) (lf 109963377180726) (lf 56628540203047) (lf 56628540203047)) (lf 1613893) (lf 9445746397716005126304) (lf 3162395))) (node (node (node (lf 1286277) (lf 3408249) (lf 1286277) (lf 1286277)) (node (lf 16040452263) (lf 139653010145376) (lf 16040452263) (lf 16040452263)) (lf 5302214727) (lf 69826438291535)) (node (node (lf 31338296188951) (lf 12482723847) (lf 31338296188951) (lf 31338296188951)) (lf 106115288703129) (lf 53332287332425) (lf 1144050660230742198)) (node (node (lf 12819095703) (lf 100065759117336) (lf 12819095703) (lf 12819095703)) (lf 69823216672799) (lf 139103322218701) (lf 141304358969537)) (node (node (lf 89464347826477860678582280) (lf 119859250413626) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 56630151028807) (lf 57731273498697) (lf 3424567))) (node (node (node (lf 1695919) (lf 1105925) (lf 1695919) (lf 1695919)) (node (lf 132504104607917) (lf 136355548954736) (lf 132504104607917) (lf 132504104607917)) (lf 62128917192783) (lf 9372026984762097385646)) (node (node (lf 50031738724379) (lf 15435874311) (lf 50031738724379) (lf 50031738724379)) (lf 1414164371814563866) (lf 123709622493337) (lf 8389501021)) (node (node (lf 106113677893785) (lf 100066832859176) (lf 106113677893785) (lf 106113677893785)) (lf 35738356162593) (lf 69825364451415) (lf 3187075)) (node (node (lf 8560118009301034107016) (lf 15705047104) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 99135754527527676485877828) (lf 66527500509225) (lf 3506497)))) (node (node (node (node (lf 172037) (lf 3490135) (lf 172037) (lf 172037)) (node (lf 4094042157) (lf 15705210964) (lf 4094042157) (lf 4094042157)) (lf 129206509478091) (lf 130857723322570)) (node (node (lf 117110136283283) (lf 14362001413) (lf 117110136283283) (lf 117110136283283)) (lf 11437260579666835849238) (lf 119311307415701) (lf 132506789224625)) (node (node (lf 4093878299) (lf 12885426193) (lf 4093878299) (lf 4093878299)) (lf 139101174472891) (lf 121510733373595) (lf 141304358756543)) (node (node (lf 774711505958748292) (lf 117659824472116) (lf 774711505958748292) (lf 774711505958748292)) (lf 9445602264933595545776) (lf 106390194929471084095537232) (lf 3326221))) (node (node (node (lf 40134926082057) (lf 3506535) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449485359) (lf 126458467762266) (lf 7449485359) (lf 7449485359)) (lf 13758980293) (lf 139104396091565)) (node (node (lf 47832447049751) (lf 16912523388) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023605) (lf 999917878962077846) (lf 827445)) (node (node (lf 2214846487) (lf 1916945) (lf 2214846487) (lf 2214846487)) (lf 1564735) (lf 123709890978005) (lf 70926889590849)) (node (node (lf 100617059377319) (lf 123157516910646) (lf 100617059377319) (lf 100617059377319)) (lf 112713432342723) (lf 13134568226422339960868) (lf 3522847))) (node (node (node (lf 918828892453732484) (lf 3506553) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 62125695688749) (lf 16643981412) (lf 62125695688749) (lf 62125695688749)) (lf 14027448523) (lf 132507192090855)) (node (node (lf 84628054252200188107210760) (lf 13422362631) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614280857) (lf 66526963769417) (lf 13872528070709319761976)) (node (node (lf 1318945) (lf 116558433779736) (lf 1318945) (lf 1318945)) (lf 140200686117051) (lf 9298167940976811344076) (lf 141304224686305)) (node (node (lf 92919941079177) (lf 15704997946) (lf 92919941079177) (lf 92919941079177)) (lf 98531217785703672605851654) (lf 62129454243881) (lf 3178809))) (node (node (node (lf 401425) (lf 10200743941) (lf 401425) (lf 401425)) (node (lf 8855301943827497320592) (lf 139654620758136) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 62128917192777) (lf 62129856946225)) (node (node (lf 10404368998033204142098) (lf 16107044871) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911211163) (lf 136904298930377) (lf 139104127525053)) (node (node (lf 8264866511433774596240) (lf 116559507521576) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35737953509409) (lf 123710025195735) (lf 3285391)) (node (node (lf 102816082665643) (lf 139650862661696) (lf 102816082665643) (lf 102816082665643)) (lf 128106595147973) (lf 136904835915977) (lf 3227975))))) (node (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (node (lf 102816082649251) (lf 126457259802696) (lf 102816082649251) (lf 102816082649251)) (lf 128106595131529) (lf 132506789159081)) (node (node (lf 1712273) (lf 12080685108) (lf 1712273) (lf 1712273)) (lf 103915996881045) (lf 123709085556937) (lf 111225898279995991998988336)) (node (node (lf 120409073885339) (lf 16912539772) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 9150593986187843141784) (lf 1153060608667254972)) (node (node (lf 2886000675) (lf 126455112319016) (lf 2886000675) (lf 2886000675)) (lf 96718788228420168508112928) (lf 140202699612375) (lf 3514795))) (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (node (lf 15906218155) (lf 119861129461846) (lf 15906218155) (lf 15906218155)) (lf 129206509461699) (lf 1941613)) (node (node (lf 6641530511650192507012) (lf 819205) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737953558581) (lf 118761551593620) (lf 9445818464107209818288)) (node (node (lf 12684861595) (lf 14228267092) (lf 12684861595) (lf 12684861595)) (lf 139100906021021) (lf 999920078253801626) (lf 70927023841393)) (node (node (lf 30239321546787) (lf 15704948788) (lf 30239321546787) (lf 30239321546787)) (lf 1597507) (lf 141302345490653) (lf 3293455))) (node (node (node (lf 6198790635083801870468) (lf 3342703) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879702695) (lf 139652607492186) (lf 11879702695) (lf 11879702695)) (lf 15906513101) (lf 1135039063399170220)) (node (node (lf 100615985504407) (lf 10200743943) (lf 100615985504407) (lf 100615985504407)) (lf 94300641405253634983526424) (lf 48934106603545) (lf 2039991)) (node (node (lf 10805829787) (lf 16644186232) (lf 10805829787) (lf 10805829787)) (lf 35738356211743) (lf 139103053766869) (lf 70926621089857)) (node (node (lf 8486322024707362447494) (lf 136351656640566) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 918844288368394372) (lf 1612345848116068390) (lf 3424553))) (node (node (node (lf 1302673) (lf 3359103) (lf 1302673) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 136354877866086) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 16040714443) (lf 132507192058031)) (node (node (lf 101715631349897) (lf 14362402902) (lf 101715631349897) (lf 101715631349897)) (lf 7084382990303170461848) (lf 119311441764553) (lf 16712016057)) (node (node (lf 53328528777241) (lf 126454038577176) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866527) (lf 1826911) (lf 141303956119745)) (node (node (lf 101716705222793) (lf 109964048269376) (lf 101716705222793) (lf 101716705222793)) (lf 127007486189767) (lf 62129454227529) (lf 3277117)))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 837765199746654370) (lf 138551887888456) (lf 837765199746654370) (lf 837765199746654370)) (lf 8560226109437932765320) (lf 1080992019110232232)) (node (node (lf 10403094675) (lf 12483338298) (lf 10403094675) (lf 10403094675)) (lf 103366241058964) (lf 8265082710607389065360) (lf 132507192107185)) (node (node (lf 120409073868947) (lf 10201735192) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311931) (lf 52232909840411) (lf 1720445434923434046)) (node (node (lf 93469629776035) (lf 138549740404776) (lf 93469629776035) (lf 93469629776035)) (lf 106115691323553) (lf 8265145767599913156766) (lf 3211529))) (node (node (node (lf 319495) (lf 3490145) (lf 319495) (lf 319495)) (node (lf 12684992677) (lf 15705227350) (lf 12684992677) (lf 12684992677)) (lf 1053955576194228418) (lf 13429788191944442740780)) (node (node (lf 30238247673875) (lf 1916933) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558553) (lf 1540282755513507910) (lf 991333)) (node (node (lf 14832378013) (lf 14630920282) (lf 14832378013) (lf 14832378013)) (lf 139101174472877) (lf 53332555817045) (lf 70927023808609)) (node (node (lf 56628540153895) (lf 139650057355316) (lf 56628540153895) (lf 56628540153895)) (lf 13624713411) (lf 9445746397716005191888) (lf 3424537))) (node (node (node (lf 368657) (lf 3482023) (lf 368657) (lf 368657)) (node (lf 12819226795) (lf 131956428636256) (lf 12819226795) (lf 12819226795)) (lf 8707854109071898132676) (lf 62129856897071)) (node (node (lf 7896026205551489900678) (lf 12080701492) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136901614297269) (lf 66526426882121) (lf 1892567)) (node (node (lf 10671579287) (lf 17046839422) (lf 10671579287) (lf 10671579287)) (lf 69823216705591) (lf 123709890928845) (lf 141304359002353)) (node (node (lf 57727112241161) (lf 109963645616186) (lf 57727112241161) (lf 57727112241161)) (lf 1630279) (lf 1908841) (lf 3178801))) (node (node (node (lf 1695879) (lf 3473791) (lf 1695879) (lf 1695879)) (node (lf 106114751783081) (lf 16644915320) (lf 106114751783081) (lf 106114751783081)) (lf 8781650092566125297862) (lf 140203773485231)) (node (node (lf 7969822190145161576584) (lf 15033491552) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1414164371881812010) (lf 136903762043081) (lf 141303956054201)) (node (node (lf 106113677910169) (lf 138548666662936) (lf 106113677910169) (lf 106113677910169)) (lf 9371810785588483047582) (lf 53332690001951) (lf 9482770504547611443392)) (node (node (lf 8560081976655523119240) (lf 123158187999296) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8486466157489772093574) (lf 57731139051561) (lf 3408193)))) (node (node (node (node (lf 873787397950718084) (lf 3408215) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1417261) (lf 123159530176596) (lf 1417261) (lf 1417261)) (lf 1663051) (lf 131407546245291)) (node (node (lf 99516071190675) (lf 13422862408) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973103861798) (lf 12544200349672429617172) (lf 141303419347177)) (node (node (lf 981886983818403986) (lf 12214255633) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557187765) (lf 1558297154224209946) (lf 1720444884026638398)) (node (node (lf 99517145063587) (lf 105565196386356) (lf 99517145063587) (lf 99517145063587)) (lf 141300197728433) (lf 9371950412022486253726) (lf 3244301))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (node (lf 3288719403) (lf 139652339056726) (lf 3288719403) (lf 3288719403)) (lf 6241755211) (lf 139104127639757)) (node (node (lf 47832447000599) (lf 16643981317) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136281) (lf 1540282755446259734) (lf 1024085)) (node (node (lf 8117414157133615939732) (lf 1187940) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7084401006900703232156) (lf 53332555767885) (lf 70927023611969)) (node (node (lf 96218610196643) (lf 116560447045686) (lf 96218610196643) (lf 96218610196643)) (lf 55530505183301) (lf 9445746397715736690848) (lf 3195163))) (node (node (node (lf 1417373) (lf 3424633) (lf 1417373) (lf 1417373)) (node (lf 16040583343) (lf 15435874404) (lf 16040583343) (lf 16040583343)) (lf 7449731147) (lf 69826438291503)) (node (node (lf 48932092846103) (lf 12483354682) (lf 48932092846103) (lf 48932092846103)) (lf 136902151184565) (lf 66526963769429) (lf 2039929)) (node (node (lf 14966579351) (lf 102264782405656) (lf 14966579351) (lf 14966579351)) (lf 106115691405495) (lf 139103322218653) (lf 141304224751857)) (node (node (lf 89464347826477860678565896) (lf 123157785346106) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56630687899719) (lf 57731273498665) (lf 3473719))) (node (node (node (lf 927837191354318982) (lf 1187845) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132504104607913) (lf 138554572243056) (lf 132504104607913) (lf 132504104607913)) (lf 53331750395977) (lf 9372022478413690945710)) (node (node (lf 50031738740763) (lf 15436144742) (lf 50031738740763) (lf 50031738740763)) (lf 105016045559979) (lf 136903762026697) (lf 141304224653533)) (node (node (lf 123705863938201) (lf 102265856147496) (lf 123705863938201) (lf 123705863938201)) (lf 35738222010417) (lf 52232909938719) (lf 3195139)) (node (node (lf 1400875) (lf 131954281152576) (lf 1400875) (lf 1400875)) (lf 99135754527527676485877768) (lf 136905372803303) (lf 3522881)))) (node (node (node (node (lf 303109) (lf 3539287) (lf 303109) (lf 303109)) (node (lf 7315267629) (lf 131955623329876) (lf 7315267629) (lf 7315267629)) (lf 120410282221763) (lf 130857723322538)) (node (node (lf 99516339658901) (lf 14362386518) (lf 99516339658901) (lf 99516339658901)) (lf 1396149973036613654) (lf 121510330671253) (lf 141303419117745)) (node (node (lf 6241361947) (lf 12886089792) (lf 6241361947) (lf 6241361947)) (lf 103916399665325) (lf 122610245001371) (lf 17114587327)) (node (node (lf 810740302977712260) (lf 119858847760436) (lf 810740302977712260) (lf 810740302977712260)) (lf 9445602264933595545760) (lf 106390194929471084095537184) (lf 3162383))) (node (node (node (lf 79790579942186610048679940) (lf 3539303) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228243495) (lf 15705260122) (lf 4228243495) (lf 4228243495)) (lf 14832738507) (lf 1135039063399416012)) (node (node (lf 84022336846697872777953286) (lf 17046683653) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737953443865) (lf 1777753) (lf 696373)) (node (node (lf 4228128799) (lf 1917073) (lf 4228128799) (lf 4228128799)) (lf 35738356244535) (lf 123709890977997) (lf 70926889525345)) (node (node (lf 127005338443943) (lf 12214632502) (lf 127005338443943) (lf 127005338443943)) (lf 117111478853827) (lf 1892455) (lf 3277089))) (node (node (node (lf 253969) (lf 3539321) (lf 253969) (lf 253969)) (node (lf 35737416622121) (lf 16912449636) (lf 35737416622121) (lf 35737416622121)) (lf 14966989007) (lf 140203907735787)) (node (node (lf 84628054252200188107194376) (lf 13422878792) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115288604825) (lf 53332287234073) (lf 17249018089)) (node (node (lf 35736342749209) (lf 117657945423896) (lf 35736342749209) (lf 35736342749209)) (lf 106115691372719) (lf 8265136760400524181660) (lf 141304224686273)) (node (node (lf 128104447402149) (lf 131953878499386) (lf 128104447402149) (lf 128104447402149)) (lf 113812943986883) (lf 66527500755017) (lf 3391803))) (node (node (node (lf 663569) (lf 10201636888) (lf 663569) (lf 663569)) (node (lf 8855301943827497287824) (lf 139654889193596) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 101553310987325458780586000) (lf 62129856716849)) (node (node (lf 102815008792731) (lf 16107233392) (lf 102815008792731) (lf 102815008792731)) (lf 104466222637226) (lf 123709622395033) (lf 140754468831452)) (node (node (lf 8265006124671624773776) (lf 117659019165736) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 96718788228421268288241712) (lf 123710025195727) (lf 3350935)) (node (node (lf 129204361732267) (lf 116561655005256) (lf 129204361732267) (lf 129204361732267)) (lf 110514274869385) (lf 136904835915945) (lf 3375433))))) (node (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 129204361715875) (lf 15705112648) (lf 129204361715875) (lf 129204361715875)) (lf 128107668971721) (lf 136904835670185)) (node (node (lf 1204243) (lf 12214255621) (lf 1204243) (lf 1204243)) (lf 103366442524836) (lf 132505178579145) (lf 111225898279995991730552880)) (node (node (lf 102815008776339) (lf 17046683655) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026805) (lf 1794139) (lf 2089087)) (node (node (lf 11208532131) (lf 15704850472) (lf 11208532131) (lf 11208532131)) (lf 141300197744829) (lf 140202699612367) (lf 3547567))) (node (node (node (lf 1613957) (lf 3375457) (lf 1613957) (lf 1613957)) (node (lf 11879686309) (lf 123159664394326) (lf 11879686309) (lf 11879686309)) (lf 129207314800843) (lf 68727060930661)) (node (node (lf 7822122132367603810436) (lf 1089636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 31339772813337) (lf 120960574849172) (lf 9445818464106941382832)) (node (node (lf 14832345243) (lf 14362001425) (lf 14832345243) (lf 14832345243)) (lf 106115557138605) (lf 120960977551514) (lf 70927023841377)) (node (node (lf 56627600613411) (lf 131953475846196) (lf 56627600613411) (lf 56627600613411)) (lf 5033730115) (lf 123710025212065) (lf 3326223))) (node (node (node (lf 7379382255801213173892) (lf 3375473) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819243183) (lf 15033204832) (lf 12819243183) (lf 12819243183)) (lf 14832738501) (lf 1957999)) (node (node (lf 118208171548823) (lf 10201653272) (lf 118208171548823) (lf 118208171548823)) (lf 106115288719541) (lf 53332287348809) (lf 2089191)) (node (node (lf 10805829783) (lf 16912449553) (lf 10805829783) (lf 10805829783)) (lf 69823350956087) (lf 121510733455517) (lf 70926620958785)) (node (node (lf 8486322024707295297670) (lf 138550679928886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 954873085387358340) (lf 1612349146650951718) (lf 3457321))) (node (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (node (lf 91882494582086001678942224) (lf 138553901154406) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14966972615) (lf 140203773485287)) (node (node (lf 6789122479188201341064) (lf 14630469639) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9150449853405433594024) (lf 136903762043093) (lf 16711884985)) (node (node (lf 53330676293661) (lf 15704719384) (lf 53330676293661) (lf 53330676293661)) (lf 9371810785588751548590) (lf 53332690034775) (lf 141303419248833)) (node (node (lf 128105521225897) (lf 116561118134336) (lf 128105521225897) (lf 128105521225897)) (lf 127007486173379) (lf 62129454227497) (lf 3309885)))) (node (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 1053937981860438178) (lf 139651399532616) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262138234951729288) (lf 1117020816129196200)) (node (node (lf 10403111059) (lf 12885426181) (lf 10403111059) (lf 10403111059)) (lf 846777897163456660) (lf 8855378520966094717072) (lf 141303419363561)) (node (node (lf 837756402579759250) (lf 11274616849) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311925) (lf 1558297154291458122) (lf 1720445434923302974)) (node (node (lf 1351717) (lf 139649252048936) (lf 1351717) (lf 1351717)) (lf 141300197744801) (lf 9371954918371161194654) (lf 3227913))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 15906218149) (lf 131955757547606) (lf 15906218149) (lf 15906218149)) (lf 1679437) (lf 139104396091627)) (node (node (lf 47830433718291) (lf 1917061) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023607) (lf 1540282755513507862) (lf 991317)) (node (node (lf 12684861589) (lf 15033171985) (lf 12684861589) (lf 12684861589)) (lf 139101174472861) (lf 53332555817037) (lf 70927023808577)) (node (node (lf 56628003266595) (lf 102266795671606) (lf 56628003266595) (lf 56628003266595)) (lf 13624729795) (lf 8302034753247350751392) (lf 3490073))) (node (node (node (lf 630801) (lf 3252619) (lf 630801) (lf 630801)) (node (lf 16040452267) (lf 136354475212896) (lf 16040452267) (lf 16040452267)) (lf 5436465227) (lf 69826572574799)) (node (node (lf 7896026205551422750854) (lf 12214255623) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719529) (lf 48934106505241) (lf 1892535)) (node (node (lf 12819095707) (lf 92369177608216) (lf 12819095707) (lf 12819095707)) (lf 69823216705583) (lf 139103322218709) (lf 141304359002337)) (node (node (lf 89464347826477860678582308) (lf 116560715481146) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 47833655337027) (lf 62129454243941) (lf 3309873))) (node (node (node (lf 1433759) (lf 3506559) (lf 1433759) (lf 1433759)) (node (lf 106114751766697) (lf 16913350780) (lf 106114751766697) (lf 106114751766697)) (lf 1712209) (lf 9372026984762366017742)) (node (node (lf 7969822190145161560200) (lf 819207) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1414164371881811994) (lf 123709622493385) (lf 1153058409375531192)) (node (node (lf 123705863954585) (lf 139648178307096) (lf 123705863954585) (lf 123705863954585)) (lf 9371806279240076607646) (lf 69825498701903) (lf 9482761497348356702400)) (node (node (lf 8560118005452542083208) (lf 12885721152) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8486466157489704943750) (lf 66528037642313) (lf 3440961)))) (node (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 3288703019) (lf 14227898452) (lf 3288703019) (lf 3288703019)) (lf 1486230763086635074) (lf 130307900137643)) (node (node (lf 117108257235091) (lf 14227767301) (lf 117108257235091) (lf 117108257235091)) (lf 1396149973103861782) (lf 121510599237829) (lf 141303419314385)) (node (node (lf 981886983952621714) (lf 12215001142) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557187757) (lf 122610379350219) (lf 17249067247)) (node (node (lf 99517413499043) (lf 109963242962996) (lf 99517413499043) (lf 99517413499043)) (lf 141300197728417) (lf 1843297) (lf 3260685))) (node (node (node (lf 1630343) (lf 3424615) (lf 1630343) (lf 1630343)) (node (lf 3288719399) (lf 123159932829786) (lf 3288719399) (lf 3288719399)) (lf 6241787981) (lf 139104127639725)) (node (node (lf 47830836371475) (lf 16644087928) (lf 47830836371475) (lf 47830836371475)) (lf 35737953542185) (lf 122610110881991) (lf 1024053)) (node (node (lf 1302559) (lf 15435874321) (lf 1302559) (lf 1302559)) (lf 9298023808194401632412) (lf 68725987057749) (lf 70926889590897)) (node (node (lf 100616656707747) (lf 117659958689846) (lf 100616656707747) (lf 100616656707747)) (lf 55531042054213) (lf 9445746396616225063072) (lf 3244315))) (node (node (node (lf 1679517) (lf 3449251) (lf 1679517) (lf 1679517)) (node (lf 8781505959783715651750) (lf 1917028) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7449731143) (lf 13503521126143398363182)) (node (node (lf 84628054252200188107210772) (lf 12885426183) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101716973658265) (lf 53332287332377) (lf 8121032793)) (node (node (lf 14966841503) (lf 105563317338136) (lf 14966841503) (lf 14966841503)) (lf 106115691405487) (lf 139103053717709) (lf 141304224751841)) (node (node (lf 97318121824421) (lf 12483067962) (lf 97318121824421) (lf 97318121824421)) (lf 56630687883331) (lf 66528037642343) (lf 3506487))) (node (node (node (lf 139273) (lf 1089553) (lf 139273) (lf 139273)) (node (lf 7084346957107568115856) (lf 139654083887216) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 62127843418185) (lf 1974385)) (node (node (lf 50031738707987) (lf 1916935) (lf 50031738707987) (lf 50031738707987)) (lf 105016045559963) (lf 119311307448473) (lf 141304224653501)) (node (node (lf 123708011454617) (lf 105564391079976) (lf 123708011454617) (lf 123708011454617)) (lf 35738222010401) (lf 69825364418639) (lf 3219847)) (node (node (lf 32438613270563) (lf 136352327729216) (lf 32438613270563) (lf 32438613270563)) (lf 99135754527527676485861384) (lf 132506789404873) (lf 3547567)))) (node (node (node (node (lf 565253) (lf 3359067) (lf 565253) (lf 565253)) (node (lf 11879686315) (lf 136353669906516) (lf 11879686315) (lf 11879686315)) (lf 129206375243971) (lf 1071986469458493610)) (node (node (lf 117108525703317) (lf 14630821978) (lf 117108525703317) (lf 117108525703317)) (lf 105015642742935) (lf 120960776315076) (lf 9445818464107210014928)) (node (node (lf 6241624093) (lf 13422362641) (lf 6241624093) (lf 6241624093)) (lf 103916399665309) (lf 122060556427466) (lf 140203773386943)) (node (node (lf 810742502000967812) (lf 123157382692916) (lf 810742502000967812) (lf 810742502000967812)) (lf 9445602264933595480224) (lf 106390194929471084095471648) (lf 3211535))) (node (node (node (lf 79791760533807327459983364) (lf 3342701) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468967) (lf 131956025983066) (lf 7449468967) (lf 7449468967)) (lf 15906480331) (lf 1135039063399415980)) (node (node (lf 87421443301523) (lf 17046741118) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023593) (lf 53332287348821) (lf 2089209)) (node (node (lf 6375612447) (lf 16107044881) (lf 6375612447) (lf 6375612447)) (lf 35738356244527) (lf 139103322218715) (lf 70926889525313)) (node (node (lf 127005338427555) (lf 126456051843126) (lf 127005338427555) (lf 127005338427555)) (lf 117111747289283) (lf 61029942616103) (lf 3227941))) (node (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (node (lf 62126769446959) (lf 17046683748) (lf 62126769446959) (lf 62126769446959)) (lf 16040730831) (lf 132507192090831)) (node (node (lf 88520954929301) (lf 14227767303) (lf 88520954929301) (lf 88520954929301)) (lf 136902151184553) (lf 66526963769369) (lf 17249018073)) (node (node (lf 53328528793625) (lf 119856968712216) (lf 53328528793625) (lf 53328528793625)) (lf 105015911309487) (lf 9298167940976811344028) (lf 141304224555201)) (node (node (lf 101716705222823) (lf 136351925076026) (lf 101716705222823) (lf 101716705222823)) (lf 118210990497987) (lf 66527500754985) (lf 3440955))) (node (node (node (lf 1187977) (lf 11274616837) (lf 1187977) (lf 1187977)) (lf 1482805) (lf 101553901283135817486237712) (lf 62129454063665)) (node (node (lf 120407194837147) (lf 16643981319) (lf 120407194837147) (lf 120407194837147)) (lf 104466222637210) (lf 136904298930329) (lf 140754468831420)) (node (node (lf 8265006124671624741008) (lf 119858042454056) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 96718788228421268288241696) (lf 140202833862875) (lf 3416479)) (node (node (lf 102815948431523) (lf 117661166649416) (lf 102815948431523) (lf 102815948431523)) (lf 119311039013061) (lf 128108608430249) (lf 3408201))))))
set_option maxRecDepth 524288 in
private def p2223197 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20c04082d50ef51e863d08062927b191c49e86a496f30f545bbc4ad103220e642688390b812dd61d4841696e72c342ce4b71869a1c3c5a8829696df05a43a3859d16db1e0436d4b678d5a24d2416c82f10592d96040807f05b613e45b34b6382d22d0c5aac59d16831dfc413406580ca25245b286bf16c501965aa8b4100ce01942a2854f0b192d8e5aa8b4100ce01942c9853b0b292d565b18b5496d71a04423c86510ce211a5b4c6730c352d8e3648b630d5625225b3c0a101dd2d96355894496c72d0403380650a8a153c2c84b618e8611ec26d859a96bf026c14642e785ce02841744b5d810a020c3aa85f50d4d2d6e324870a96b305a42ce4b57835a170a5a4c47b0b352d065a08b4916ab1b0c4a24b538e660d1c58387c296a321ac5a7c8570fa52d364358b4b90ae20da5a4c6af124924f6317893c9683249403380651692249435f8b4090ab206c41787d68f031e0442a4b498b26165429f86b512912d1e35c8934968b1dfc4284b43816a12ba5a0c6af12892cfe1318682901f1cd44074b3d8a8a147a59dc53f0e012b961a18ae496731d3437f47f58e9a1bf23c3c7870fe92cde2b5870a966b11ec3404b338e9211ec3444b3185861b6a597c0b515530cf414b4aa595520a5a3e8c0db0f571f4443387aa8f271e4c031484390ce2a923c8c30706fd1dce3c880508ee31dcc3b8465780c6195c3d288251085201642f8804965b0eb421d83c895d31d745958ad50c722ba2595c7010dfe156458e4ad5865e2b521e1c44707852ca622383c8964b28a42e78a2a963f2b7431d86391172016c584c32f0e012b7637e86ff065a22e255aca3509ce288a45cc54b1569228616e817701d9226e27e85b491270cac1444883825a112c5844811836a07ba400c84d100114de1a68b10892b1c0437f828902622a8a0e8c8b515a221ec0e882a3117212544088b1e892b1afc45e86c111521b0c44d801f003612f427c850109fe225c44988a10d7a2c941ea856b1106223c2568537102a2b7424a47898f12204c25648b983a222d436288871652220c35b82a511721d644474b298dbe0a8c568881110f5074645a81d1163f220c35d88a490eb1894342480f8ad61f0e1a3870e83a32b4443d8b1f0f86203c43a850109fe074444988a1111e2c9636286c10d7e221c45488bd068e0f5439a8b1b8ad62c44566c7fb0959205e42b8816901f0b6c25e88108f871b7c4078ad10f8621ea43ac2db102321d4407cb25112d1f0e16d887483a32b4443d82db101e13e428084ff112e224c45081d10f85203e37786c10d7e13e428084ff115222f444b889311420f543e1856b101e12b23bfc86710250746408877f03a22c6a43ac875002e02845668289164f08b41454b258d722292585c63b06621bfa458c333066222c2579c3d50b812b8e1688ae2916318e402d47a7862a0a1a3bec0630efa1e9a43fc47b0b4120d641a88670ff91ffe2b385108a6f14ac29b8af111711f0e00f801b092a14ac29b88b90e020cac58541d18ffe1f0c00f801d0032173445881d107ee21fc23d8af29647194c3854b218aca1c3a3e4c7870f912c7e361889a8b8f19242e347c590ae1f1258ec63916112c6e3628886963319242e04b1787aa171258ac6490b9e170a589c3d509592c462b5870e961f1c2c586cad7104d2be612880748f031e0441548b1803e00642e68af907ee11ec4584b0b8d7a220a418c86310612c2631d805a8f5f20bc3d74b0790d61e043e98294960b1534581c3c1093d2c063e88aff90ce1faa57ec78110a91ece42f87b295f7215442b87ee95f317d430188a9035a21fa57bc15706d9116638784590e192bd61a382948f6b21843da4af38c0622c2578c32b0e012bbe25684570e152bb63c488650e1d1f1e19082fe8f071e0c3e34aeb877e127a574c5570df92b9e3968ae58ad21c3a571c27507452b861958ad385a20a1a568cad315a12b7e29d852295ab0cb402d4ad191362b4456a4add90c6204256dc72b0c921b6c3868ad990a22b5e433886483f307e407d4ad58d8622d2569c0b515a5200e3a886fc8f0b1e144014ad3910e1b1445a8ad18d5a22923fdc81710ae21aa3e5c84f0ff51dee19583a283f31ee43bd87cb03f12b3e19586fe959b128c25282890266111c02d4acb864e016a561c43d15852b261058622958f196c3114ac5887e149a3e0c1cf106a219c3e04ac3887e1bf2560c0bb01722a5a55fc84d10712af617f81570a452aee0868522957302d414b4ab7835a0a52407c8130f12203a55ac54900b52ace1928aa2956318743118231087e016a3cfc25103191e4e3cf877780a21ddc3c947718ee20002557c4290c412ab600080510ee2217c3c84aab852a2aa64288aa790ce1f42552c8350b812a8e31b863500b52a862138a9f8b0e147a54ec31505fd2a6e1a6870c9533108c1d84a97836206cc3bac00100c61dd4430879e952b1e7c0314a93875a186a548c09b09492a3e0ca828a951b02842524a8b8d5a27ba544c2af0d5a26f2543c9b1150b0afc4b94a839432175c50e42bb8576289c26d89fe857713242668a0085530a8c14382a913620aec4c842a985520abc4ca4a819502296c53285cf14e52a065408a550bae2962540c5d10bc6298a26aca290992291a261ca81098628442648a14898713542618a269503287c51884bf149d29fe35686af142d) (q (ReplayFast.packedGroup 6 0x232400a481f91aa005240dc8e90029201e46180148fef230400a406b80d60052034c069002900de01b8014806b00d400a4031806200523f4c873002901b60368014806700cc00a40518fd20142031c82500c51e5e42087968ef321043bc4001909e00023dfc84f0f7d1e3e427878e8fc7218440347a990be1ea23eec86310411eee43187dc8f63219c40f41438fee050a3d2c7f70fc51e8e3fb87b08f3720bc40d41438f76050a031c7a500c51e5e3d1806280a31e6c02847958f2a01423bcc79700a100063bc8000958300ac5604a97805a2a5a441c08111052c7e3ae8b1e80cf13d403343db85c62ff2134c2e317e5099e03d826684cb01ec134416b80f205aa0c8c07b04c9007600e8190817b00ac05e43b9805e0f6a00fc01f077111f603e847c807f006401f403d803200f223fc07d08fd010600c804097d31d645ff4bb985aa1e9a379c0830de52cb60428bb88787009c1e14b29804e2ca21f7c03707dd0fae01b83ea87db00dc1f643c7804e0f1a024c03100911236042848c89230214248448f810a123a052c0230149029e01180a68153008c0544279810609e213bc08304ed09f6041827c82f302040bc417f810205fa022c031008906060408180808f00c4023417b810205ea064c0330191033601980cc819700cc06541c5806a0712067c033019d09ee041827a834300940d0417d810205f20e1c0350385071e01a81c6838300d40e043c9804e0f221e2c02707890f2e01383ca833f00940cf419b804a066a0cec025033910b621d842c90cb009c5964753832a066410746f3843e09ea15cc16905720dfa24ac92511321bcc1aa835706b6288c24a872110ca09d43a98a2106361c0437f8c05163a0b7c2aa8a1f0e5a28523a9c2750e42238449288990e461c9c50f8a1505be1b0430187530ddd219624a87210de60d6c51189251132287439287311442285418d8bff10ca1c025f0c04301d9125624a8bd490cb2efc31b8a1a8fa7109c3104495924a226416f849504ea1d8c602884a8ea713fc27d804703e207cc0c381c6892b0b7c49288990fa628543b28753144212545d6899890af0c6c59d47d3909628745f486f306aa26d41ad8a2306761b0450c86490d8628442b5871310ca219c413886b10ae1f4c16f892511320c6c24a8701133214ac5a489fd17fa2f8224ac31b092a1bfc38087a71796112c0cc805a980b0c6c44183a297db1a8422f86a88cd3109c334861a97c3256c5edc2a715712a0e02180ee8de71bcc54189fd17b628643608a1f0bd2285a5edc6f30ba6285a541cbed17d21bcc5ed8275143a2a0c3608a1f0bc6285a541c6f30b9a24945418a1f05be2ff437784fb17c12f6e5f48bda9807185c293412182420e725edcbdb07352fb618a831b17da2662600c15105fd220e37f88830e012fe6318863300b52fd655186fe97bb080c17e479d8f3a018a5ecc225041d08fe120823f05291bce3798bd48f3301444128798909b15cc25646f3924a226416f86f317ba212e51087538d66285a379c6c314222f644fe87210ea61d8c3ac8765144628745108a15098e11ec2b58bf5166e21b4432884d10ce212c41386810de6166a5fac75314461d8c50e8be78c921b0450c4be5816a0a9c14c885509652f7618d86ff0e020e6c1ce822b089604b402d4bd997b22f6e16f82d117b6287a5eccbd51806285c5f48bd917ca238449288990d821afc30386ef1432288c27d8a1517ba096413a8a1d18021cc43248bf497c32f9c1ce4bdd87360e8418a8319062e2f740bd830300de2fe45f081ea98072fa45fe8bd4980318943138a2117ff0c6c37f4bfd8c0e2fee28086ee97f306240cf4bf788de0f342084bf5966e211c3414bf3808614040764bf1816a256a5f7c7fb16852fb635b8a2097d32fa450b4beb84420bf25f4c6ad0d66287c3ac8a20836306c42e14be797ba0bfa5f2cbdf17a92f8e18a839c97c3062c0e34bdf8d8628425ebc3cd17ad2f760a2812102f52f6e358899897b31b145eacbd5143d2f5e237840a906f21ac32485cf106d2f563568a168c7f0c0c17e8125156118f631e80590c7d20de42b88370b852f4e2f38b3e97a30d341774bcf95361c345e6c34313612f2e02b80550c812dee2a2870115ff148c28f8231024a2b0c02d4369816a2dec5e2436786d201bc1b34813855a05a45a1837f15fe204a5e4c5790e1d2f1e5b58a9a978b02d426784b0978720e43864bc18ab2155c02d4bbf8aa6155402d4bbd80ae016419a4bbb82ae0daa5dcc44509192ede1558bb5867a0a525d9c62f14ad2be601a8af89763008c01384a4975f08a419a4bad8d7a1aec50b4bab920201d25d4c6bf0d9228c25d3c1250a4d1e7642f879c885b0eb42164ba5804604bc58e48b1914e22c44d04ba38046009c253477b8eb21dec48940678c02019a5d0c2630d1120ce42b88328f5b215c3d64839907221b23ecc7f70fb12e7e35c8924973b1ab44a24b9b957e2062033c08500fe230c033841108260ef41f74b9995b21c2a49ec085010624f25cbc5cf16322d343874b49898e2d225cac93517271acc4a44b6596ca244a5c8c4e10db52d165a286da971f21344254b8d8bb2131c5c5c3d508f60fca5c4c6dd0dfd2e1e3608672970b2d845a084ac97070d0c386494d8d7e25325c0c64907aa2dfe566870a96fb02d41568b43068e2dee42a82968ef7) (ReplayFast.packedGroup 6 0x33260ad859c998f118c2934cc5816a0a5c3eb879b1685330e0a5817c99831ae44534cbf8e6a15ac4804cbd8e922d2265dc4e3094532e616d8b9b81420a22321c05700aa190a258c4b1106b2e6c2e2437387aa178401d85c5106a0fd214dc1ad016a0f542f0803b178a206440e87830f461f640e980db06e60a6a65bc601082532d6198833300b532ce35e8a2299630c8c1928bc100b6112437e4caf96f6151438086fd06460c94224805a995b04142934cab89161042654c3ab07dd329e24585b6994b1aec52f4ca38d6e29f2650c2ff0606088c19c4c9f85fe088c181430d861a22aa5ecc1450b5d0d1617f8301049a2f6211ec297047a0d143ce4433990a14ec60d85231182149a1c8c54f0dfa1c04118843300b611142d685b7072232760a58178886704bc63e401f8866007a64dc9310016002443140c9829a032211ec297047a0a62565cc09159532661e08c6a992f002c0068032992b13842678a30992718bc5364c918ae628a2244c4890b6d323e13986a496ff1d6c380464f8c9e0f445bf4c8d8bc6260a645c7a31039123e22d848e991308c419a4c8787f60eac1e24c858a76128a641cb4b15e53206385864914c10cb66098555065931fe03e807b0d0d31ee328870c80cb019463d40818046009c44c854f09510196040808500ca16da63ec54f09450cb66098bf5065a2efa63dc081010a16d262ec2bd18b931e615e8169070531de3158682834f069c2e14c75875a31ce21d83c498e3306c2534c578686315a637c78f0f2931b663383f2879f0f3c2564c6b89ca127a634c4e909452c8e2a284a2907310ec29343d38ca60f4c41c8b22981701f46054c678efe1ff2632c6c10d8a26fa611c7b1104d0c1e1838c2298c70d0c38747978f2e147a630c53318c10ae61a183070571318607985108f7b144421a85148f2f0544293416b82d61e5c3de44378b4210dc2ce4c1b824602340524029805e00a460d88da98bf00f41fa435186a20d3c54a447188e20f441fa4c5d8686316262dc439091931661868c5782d20dfa489c91300120034005882e98ab04b40774c538016206a628c00b10c10e8613983a0989f11c42d0401b8036006456880d8989b02242574aef8aee2bba625c577159a2c8a61cc5450dfa1c0461c8afe9893269c32489a2988f15ac2574b07960e1c32584cb0915462b72622c9fb067a2722621cafd0fbd310632489f09613152c5844c3f91222a8c4f94c3d8402187261dc00d001200d2314c62908f21a0261cc32f15aa2b0c22485271872129a57fc70115fe1bf25d3c46308592e8e3d282ee96f7151438086fd04622e8c5bd8ba7025e016c5618527187302344824ba7846215145d184a3094e13d422483c500b60eb45d347a58f4a21c261bca490c92293261ac47b09ba166a619c93711e61e4a2f9c5f3140530c60d581a70ee911d629784750b3530be131837c985b29ac23d8a06985720b42cd4c29985228542608a00985312fc26389fc984f1fec3854c258f0e21c2611c263056e0df2610c2e10ddd307e1a68296983b22dc4a28c1714d92ab607b8aac983711ec1fa4c1980fa01e42d04c17982615642ab8aa315aa1bfa60aca471452159c51c492d925a0034004800b0fed22ae13188aa8f6b1ed407c4c138dfa1c041978aa2982305ac3bc87bc8f6b1ed454a4a259822289451b8573144d28962b4856b144930465298a350ace2912607c45d08ce1042606c20b0c7d302e23c84730f250ffe1ff84030d45302605183290511301e05a84b2980b30144b982c312a5301615a82b3129d094e127825303192ffe5fc861a97fb01cc2318623115e08325b7c5eb16dd2fce233846307612f360b4859e92032b6c4804b1986860d344d84adb8e1e23f45e6490991fa2702482c151021d24064e587c3135d189e3138a6a91fb0d3438748f988d619cc47ac06f0b25163e01280230515162e2c780710b1523c603680690b2523b647688f109b613844b048f19402137c4ac48ed949e25ac26e8a0a91bb0ef420548d591ba2352474c5e70be2296a024c07f009123964728973055a253a472c2bd0556254a313c62714ad238652384df12c5237646e8a2709a22582464c0650a86232246ec4c909be257246cc3ad077e2332463c00f118d23565278a31099625aa468c057021d233630d88af0c89232628b8547115e016a463c09b11870a2c144822d0335230621484210a2e0f1424f48bb867a0aac1be48b388520ec2457c61b044a188a455c33d055606b414a8b0106f9175e2eb8ada913f1c9c59b48958b9e2c6200ac8b30029220644e88cc90f3226446448779122231a439c8891185219e45d88c090c7228c4394861916e219a42fc8bf10c5213e45788609083225442f482f910a213a412c87d10812086455882e903f229c412481b91022082403c88d103d1fde44f881a8fd321e440346f390ee1fda018c0210061005e00b87e880eb090c379404980420122022c0210089011e0108046807f01dc01f403d80ee00f2020c077008100fe014803e807b00a401e404180520102006c00d00e9002e00580748013002403a401591fa0052466c8e5002923264708014918f236400a48c391a20052460c905002921ce476801490cf240400a486392120052430c8f90029217e46e8014909f233400a4841918e0052417c8f50029209647880149043))) (q (q (ReplayFast.packedGroup 6 0x19ec381830506f93446086830096e705a45b94d0f821a149a686c6bb1225342e35b89129a1303bc076808b019d341e19d870e9a0b02842514413882232a42094d0386aa340c0918a9c9a070b1c1444d0186420bf267fc72b0e1531ce5498c72878704c41e18011014d33ee105862098f70a2c143812f18f533de1438cf5863a0c7c02d4c7b8462016a422c77d10891e7e309822f0f3e18fa11cc23918f533c617f83030266088c02d4cef85b20b6c0224ce3899e2de266ec44b0266016a3daccdb0aaa2efc58e83230dfd050628a850f028204743da4cdb8e021bf41928b1c99b32a8c19987008477245c0058009001a21ca011c70d08b2008c11d8a94999b026c0518110998f331c2914825921a002c00680091049331615282949983059c29c859c996b2adc5154caf84c21e4a001c003195d32c60018cb09597000c5654c97800632d2637c003192d2fd60018bf4982f000c60b439180060e4257fc00315fd2c260018b0895bb000c56e4c3b800630ea61cc0031871304e0018c12981b000c606406b800601aa478c00311e12ffe0018bfe9193000c4644069800601a2019c003006501b6001806c806f000c01b48838006220a5e0c00317812efe0018bbe8c7f000c31f4bf980062fe2595c00316552c760018b1c95d3000c5744ad580062b5258fc003163d22e600188b880b7000c02d4ab180062ac2551c00315452ace0018ab2976311241e248bf8ae61c2a453c4f701d1228e114827a9133049408748918eb61bf240dc22104191fa640d87590fd1206e195881b0dfd218e096817a90c3049c088481b909e00d601a87e9910a218201ac0030fd22a8c199881f006a1d2c380855911311fc6144828d05b2066a01ac003006a1b1443987e915460ccc31780150c6a18dc312806900d600c442f889106da21dc13d8733068e1fc414482870262048c0cd87010f8e07c43ab88070b9a17f4303886310422104324847b178d1fc60018333002a207c01b803100da0b6c16c88251036066c13185e7051a028c09883c90e021d5c37688630922102c63c88410fe22e3c599489d8ad612fc5be48998d7221e2448c333110a218416a87590e0222260988288910b1ab440f41438006050a43ec56b0b3515d63a786fc865b121422641438ebe0cb206bc2cf0541020605a80d68043180c377400581660012003c0f50682050a002c575095d000e0018007000a229c6668003000e001404088a700420b3466d458f8ae612ba1a9c5730e1d04fe2b384ae8103229c0028003000e163c66640278a3e0096235861a804704f409f870e8043229c00380050006336c0138021110a008c01286e70515014e190828c804f2ec444c4021804e22444448081114633bc45f8735068e0d4c029887d10e21e1c010487d911231bc44e8027112233bc45f8081101e228a029cc6f113a02044518cef117e009c448805311110d4e00380050006338c1a98cc510f9014e5a7886b101d0086444808106a621f40138891054a014c0118021052e02ac66080e899a70d8c17e4cc182b605f40a48145004e224444482a5000e0014001837f0f220c146604ccb89d21292637c35310fa001c00280030d7a332c43c403d98de00f2665c4e91761330617f880695f709541b648b784120d8c181488d95f60dfa2bbc57707a212b2040c08119951e46152833d0f2102061a9887d000e001400184930102334a0a3c147019d0d4e00380050006338c0018005000e334c0038005000633ec013889106a6228c4448007000a000c26586bd10f233dc3fb856716fa1afc45f4353800600140038cf519a5009e0038005000600944468353116e2ee44178cf110ce33d44468003000a001c678886706a622dc0128bb9105e336445f8889004e008c66084a51995330645180050006001c0128bb9105e330444084e71995330625e831b0eb21c0429580050006001c0128bb9105e337443e84f91133330444c4cdd8ad6001c0028003054e02d435e887919ee1fdc2578815103a1f6414b87dd19b933c60028003000e00944468353116e2ee46784cfd87aa2f9267cc7630c021bba1a9c88d004600943588885062a0a32058c35301620a5a67bc027004633ae2a284a699cf15a43878cdd8a220cec07882fe8fcb1de43f2488d800e00140018ce710ce223466e40818006001c002887909e60202446c003000a001c673886719b222fc4448ceb105e33dc4518cf9054e223467dc8810d7a21e42738bb099f3000c002800719ce219c675882f10fa33e4662c4f919952236446834d0ad6331267cc0230042000c17086c301de03ac0b680ce99ef0014001800719d620bc67ac6bd000e0014001887909e20202673c007000a000c6788007000a000c67386ab10c133ce3ec829899bb33744304cc58996331266ec0050006001c6758cdc99e31adc4174cd999de2214003800500061afc4308007000a000c6758cd899df001c00280030d7e338a676c3d51789339e011802519cd33ae011802519d30cac1464ce785aa0a2a672c5671691338e35888608c9f15dc327448f82ee16c42d984fd091d33862b38cbc99bf1d7c380435d83760d741504cdd8d6220ba66dc6ad10c13366355886699af1abc4304cd584c6073a645cc8b01b122ee13188ba99a71adc4334cd181de03ac0a3817c999f18bc30d4ccd8d7620ba665c6bd1131) (ReplayFast.packedGroup 6 0x305a6c5c26318f136260ca82869b0f1c0437e8d858c72325a6c1c6bb1451081e103800a9b03153c2ba4d7f8d2e16c26bec301029e04426bdc53119cd0c6618c831700b535e63818d77864a35d6191805a85cf0a1c173828c8f6b1d6c3da482f89ee127c1e084a30cde24741de882f1342027c08a810f120a2bfc038806f0a3e10b455182010c3a1ab44d487550e962e1a6b9c8690f762f426b8c11100b6053c1918d6f83fe0bf26b6c6b30d6e268266ec65f0cc2002248ec0971239177e66e89830bbe295266ec5d10bd62612032c06519b933be0328cee99e301946784c7b80ca31ea67bc06519ed33660328cd88f6b01943da4cdb80ca336a0a1c0650285000e0328002996301946584c9780ca325a5fac06517e9305e0328c16872301941c84aff80ca2bfa61fc065187d2dee0328b7a961301945844add80ca2b7261cc0651871304e0328c12981b01946064bff80ca2ffa005c065001500260328008801b01940064bc180ca2f025dfc065177d18fe032863e97f301945fc48b180ca22c25d2c06517492cae0328b2a963b019458e4ae980ca2ba256ac06515a92c7e0328b1e9173019445c404580ca0112023c065008d016e032805a956301945584aa380ca2a8a559c0651565218618082fd029e21826b5c62f0c3d35a603285470a86016a6b3c5671625359616084d10db52b2e0508aca9ac7019464b86ff1ac308bc1464c5180ca00346284bab80ca161c2c48baa9abf29dc1a389f4978719242ec8bc299eb019467a4acb80ca2e6c1458acb045a04cc19b4d5d846208bc1474d5b80ca2a8c30e4c5380ca00346294d599ab21cdc39c8a4c9ab3293c39e8a729803055c6004d578946129c27783c49aab01942a6855100b5354e35c8a209aa31c4c6a7cb4d0b8524463248911162935362a185269a971ccc1a387129a930194004800d0069351e310861b049e08326a2c0650a92152c64b8bf49a87019466c86fc9a83272c39789de9a7f01943ac8b089a770b7c36089a30d86266c69d89970c0e1bbc3ac8d2a9a7b1ad44cc4d3b8d7e26b401089a707aa19242ec85c100ca1afc4d689a10d6626ac69c899f0286269269cc83b0f36131c2b58b129a6f06b42f085c480430b7c3b180209a6b004c212820e9a3b053468e4d33825205e2698c157029e148a697c105060134b63028b6e9a57268435989aa88ef2c3458843b588ee0ed41f94d2982ae16ca486c90d00ca07940224d2785c62a0a62dc45b18b50a761a6829c9a4b0f345bb47b1837207ba3cfc06508521084082810d00b61e7c035465795ae1ec4387870b0a1e090422a86569a470194300848b09f633e42d682e105be011465b841107562ca2690c4bf0ace166a68fc2a5056e25ca68ec08f021d2ff6156833d17f934562e985cf141131be032800918dd331635e89a2997f17042ea85cf131131b622d84390921317643285290a3e049c223856298b3056c13443b7897e173c1ea83b708f631b45894c5780ca002c006800910cd313e1f78c47881e104422083c896df010c0f84b5d80ca2d7214dc4cf053519ee1b88cbe89bf0afc26f4671855a3452337c0650246016a2afc66f00e619c22adc55b00ae157a33cc6790cf5204e265881285370aac14d44df89be2dba618c02d18610dce267837298771cd462e4c338e6a315a5fec74118b105ae03c816a915322a461942b98e6a0ae2238c4c708e12e762358bfc86bb0b3c1ae43a789c631f200fc3a7003d2e4e35f8ca49037062440d40c9811e0322410c06500160024006882090ef01940058009001a21da5b2c61b14d92be60328af896bb002c61d494d86361c024a4cb0d10f925162638b12928315ac25987fb162124f6050893985ae0a2a49ac34719890196032893492631d8c6104929899204fa492c18903351f96190870286231f94188491d89ee128a48bc0a10519211616b84f701422a0a032c6ad128a01944a6477b8ea22bc232cc8450cb101965ce8065123a1acc35d877b129124465a68712921b32dc65484108f1b15bc627403f8f1a00fa042c5690e15019603286ad0d8a2512041c4bf188d019e0c3819a80cb245c033891100ca347403fc2ab0baa06b42e1883d0fb22bd2032cb93122e019c488834700ca24c439a864700fe21c43c386ad128a020c49c8b5d1282098c63c890d0d721aec5b28924810719244a08755127901fe03f8939122e0194498880f0d9a24a203fcb930c92250449e87551739019e04280831a3e250403386470d5a2514301807f0d4d2e7e39a85690f85019e5ce8917068e0194498873500ce1c32490c62f0df9019e68f894100ce21aa03fc7551725019e30186c30d8224e403f85d31242019c5cf407f8d8224e4361892916960214041807f15e617042e18921079a068c6904d1f922e0d1c03289310e6a0214041807f1a3e1ab44a286c30d8224a449c856b0b9e1c4c4358b4b15e6225458a8921079a068c3038d2188221b9c0f84d1f8c92347649c86c117392bb60b48aed104e16825cac56b09962ae442a8c0680cb01945ca4c83990621aa68dcaa7157134662b98b12995f097c657478987aa1e243fe4b678d8a0db22bcc0b30af212ba577c77f15ae2bba032c0650eae2d9c4a24d178852147a032c93500ca2e725a3c6bd1225019603284f1168e249268ac34715710dee1bd8b329a271d3c380467b8c4a)) (q (ReplayFast.packedGroup 6 0x2c7048723014a0684698800b1b960bdc3818105048e093412a87371c2a37f270dca7d14ea1ccc4fc4e158d82004c36e8e15091e18341e0805b032e08ca70ac6010d4a11041e247378e46372c17b870308b51c8e0528d311c2a002a25bc7230e6d0fae25b83ea9c2b382403781a1001e385420184a31902372a70cc26313dd385e35688e09c2b01bc009800f078a015c0878dca9c27309461d4e0f8d5a1ac44d0425184a208140c641a1834221947074e118e4a1472707ccfb1aa61f946ee4e0d94ae1acc537438d8e1e1c341c686491be9382e35e89ce9c130954126861c8343004c1e4886500ae06826f2c7571aa737946a98a5c83430684703c157029e14820d0c00f021e149a052c0a50342381c2018071001e331c64084a286d30da4051819700b53206091810e8edf1dbc64042bb8576282c51884c7149d1dbe35b876e9c0f01c40528013001e0f1402b810f198d38163568a569bff100c2514df7831a1b2c0e24525930a27644f88307134502a607580ed025202a21b4cd9b04ef0b1c14341a1814a01cc0388013001e0f244328057021e06841b786c5014a01cc0388865001e004c1e48057021e06841b5852508d6186c22d8703070e1bf20d0c5870a4902966fb8cc705ee1c0c0528013067637fc30086030bea0f1402c843b088233ec28f858304ee068465c86c51c062834519898d138e25b453383d505620da2701c6b314ad09de28f846b19f6331c17b870304ee2ee46fe42778c0601cc13b86a50dd60a1c6f84dff9bfe118c70145c98d561722701ccfb1bf538061698b9a9bff147c2138dfa9bfb35b43134dfb94ae1ab45364df7814a004c6fb8601078d37de4328cfb1bd729fc53647699bca1da20f0c5c303c1320653c86b113551da653c85c98d5a29721c4ca7b03cf1ab452f41e194ca1abc50c40a583ce37ac3608cc705ee1c0c08282fb03c2003c1d985cd014a15942c184630afa33ec3b48403080a181c1e084a300b60e240c781970b92189a3b4c60d14de35b4247c2d91b11106616c8286814b079c6f586c1198e0bdc381810505f6078403980710026003c1d985cd0a3e106421383c500b61b0c20184050c0e128c1c4818f032e029436286dd06da189c2478df70b931724535462794ba1aec4d545c98c4e17246f48769190137de6fb8df994fa28cc2b58a509bef37a43598ded9bda28a26faca490ad628aa1c6ca77145e15ac526438980e601c4119827d07120e341aa8bb91a1202926f9ca6307aa28226f5c8651bd537a652f8d338d7626b23b4c86b106637a239ec5c914ee1c9c52645c98e4a1cf4529451d94ee1ca44fa445b94de1aac53641e783c2004c66381e70832147422d83c5080617242d685af071e1da22e4ccc705f60bdc0f3851d002610641e2810500b6109c38185c90c1634cc6f845c98b9237c26f3ca310ad6293a0f3cde7198e0bdc381810505f633ec6f983c100b629bc6fa860b032608cc0f38cf71ad937d66b685c9832e17226f9c6090c2206e40c681951be335b45374de98b76295a6f3c1e110ca33ec6f4857d1bce37be38186fd06361db26f6c56b148d37ae67d852705ee1c0c6f34d79850e0a3416b80a68b9317240c641e18b0e35e435f81e09bd335e44328cfb1bcf29bc6f2c6b30d6a285a6f1cde31bca256c2658a149bcb12fc26289609bc7289c50884d712b9378652c8ddf8d7228726bccddf083235e26efc52505ee1c0a3b7c6ab135107860f082f7198d07862c3876f0d8e182c304840103c2100c2d68c5c83c3331c1e082fb020a016c0c9823303c206326accd5914ea29e43a18a509bbb2eb44d24d33832a317466383c105f6041467b805b03ce08ca3b7c5870a3e0d6c3b7858700e2004c20c842708b621941e284ef190a16bc69980a11bb729b435889a48ed3148c17b87030dba1da26ecc32500b5375e082812f0601375662b8dd38d66207a6e8c44b0c35373e02d842117fd373630e863117f234be67a8d2e829b053404780ce90bf1adc4d647678016217a244c7670911372e663842d0a4d37266638527085a129a21ccbff17f231ca206c3bb081a10e41d847b1832a1ec26e3c4471b35226e245889a9b8b159c26484ac9b8713a46824dc189d22ab405084a3088e2f0464b8ccb83320a3a01ec16702d200f2556c0a1199503ce0798aac985f1d1415f8c2e9b7f1d346c94dbd8d76207a6ddcafd172116962d485a5093d0fa61f480369b730034427430f861e0dfa6d9c16914a536c66d88db29b6f20b42d04db586aa0bfa39bc73714ed361612386a496ff1bf46c28b7e9b67055c235825510bf0024006885e9b6311ac0ab8255001536be4fd874514ed1a7e353869f045609da3dfc7bf0f2922060068009001622026d6c9e90e8e289a6d5c30b181536a63c5804084f707c40f7822704f5369e5d884a684f3089c13c4da589e635542514da3961e167a6d0c22505f9367e16f839b073a09bc096805a8df71bec144809d1639367634c86950465366e194832700b53666224805a9b2f148c28f81050842016a5eec32317b9344e2a78d129b2b36544ab82af12a5365616082b51361204e518896b148229cc4fb89df138a293c19e85670e92204a64ec5b7193a16b26c9cb2b1b0a364637f86fd0aae325a108c2230421363e19582870dfe2bc4117844b0c81362e3a48d8a9a9f353c3854d8d8eb2) (ReplayFast.packedGroup 6 0x39665a68714899b257426689589caf1c743874e039c061c3a0a3c9e1069a271a077c0ef118e051c0754e0393820d344ed4d9d880610042d64b898a3e09544324a7993ae0d0c4f7473b98ea0f14223851e8e3b276c1a189f28d371dac3fa86998a8a2ca21c3c009021d0bee29d8b2884ab147c71f80710859067634c825682af277c35689d6824f0cf44f740a5824e0bec39d80a5088e0e1c24e85451ad20ef40ab86c10c1a380c1b98dfc82af049c39d82fb014a0e1c3628d69093a14ec0ab871d0026180c35f869b06da0c5c12a819d08330b541444255814a0e1c6b481270e760bec36281570e3a0eb41d586bf0a761a6c1b683170d8615142a380130022106412a469b8dba29e21c3c1270e7602941c38d5306462e221c3c8b91aa50bee05284470e76049c1e4849d0a8a37f467a86e505110bde30083c484ab14a417d82f704661a6c12a4157875a18847048a9305f614a40ab83868e771cec1d68127014a1dac45c8dfb08db080c31042559b3a08cc12a869308da003272ac60507891c760ab871c94f301cc71182548e731ce45288a790e8e27e2729ca331356271c5ed896c8e7702946e98e528e731ce44fb8741149d1ce639c873b13d9394e59480a49ca33824101861d0c42393e21386729c9b01b43394d3d9a7a29b271ac9ad134e268c4cb8e35133533f64ea89af12ea278c4c989cd13b227444aa81ad0ad6131c67e4e4b8a2e186c23586729c93227c4e84e479c8e3924526873313d93926398873513e9391e5298a770e9227ea722ca231c871af44d64e4194e61cc45274e1b8e5e1cac4fa45418a82016a28ec51d1c3538d61ea8bc29c6304c4099828c9c5f0b241454e2793a202d44aa4d3d8d621abc4cc48d19a16315a3e9ca4f14e61d244fb471b943a28543a489e686df0b2c1454127814a1c6c09381570a2e38c41b78a93070f11ac006436f8e36029409385171c62055c1c38d690fa6151429d836f088e23442c9836b11e211ac30f881b1a7a37f2468c54502ae161c72043879652004c5ce800c824f1c6c0528387024e12742a28d69077a38d47218dd31c4e01c40378153029e234461e8e2e9c871b143b547d384021f4c0054e3d82a6053c7174e35814a321c0934e2f812201a2093c865165200440934c878a8a31ce35f876a870f111c1e58c75078a151c2948011070d0dbe364871b014a31cc0ab85171c621b441b74c738e3602942238c8718e6100c36884bb02a6389e704836e98e7111c1e58c750a8e125c6394d859b360a2212ac2551b091c6e052871b0a8a3832703ce0714a21cd44fc4e078e521c9c4f64dd38a8a1daa647c763191d31ce25d8d1d0a512b76006800918ae002c6e94839801a002c56e476b8b9238d2093c1270a511c76038814f085a14a238dc0a510ca2ca400881271aa614fc29481570e3a37ac361859300e61b141b74127824e0e1e0a7810e86e733d414640a5870e02943818323064a0bdc41c805a814b1c6c69883870ed638f47138373014a31cc1de8e1c98e731d429382fb0c411dae698838706e6029468b8abb0a4601ac40f806d05ee1c0c3598c568e370e1c1b980a510ca381c687851f0e36186c38f846b001a0f1c036876b11a318042fd86728e370954549806a870f0dcc05288d11a6238f463987030dfa38fc1c3871b06d531ce71e80a506e623446988e3f1c5e0024663846b0e4637fc6394e2f9c7a02941b988d11a62390c1b78e45077a01b43628e2e9c8b31d4293810f00aa351a721ce3d014a0dcc6988aa1001a39060048dd498e731cc30d4e3f8a3e148c63a87231bfd38f670483729c77383c71cca5b1c6f1aec4d44e3594b61acc53c4e33937a0ad44b148d190ca381c71888d1173a147a468c86511a2149a718c2550c3538b655d8e2b9c5a147a713c00908c6343a708ca610c9229aa69ecd9b16bd1cde39b86b71a7935b635b8c5699af002471744b7896e29f453c872b14e932d64ec864913b92a7e4db8cb512f91cfe6cd828c8a3b1474708873f13f528863558a6e90f70dfc4f9401b803621ea3b5ccd710f11cde51086bd13550dce05287371a6238ac6e5810d05ee04143818e2d0a3e0dcc1ab835b0ed6116c71984198b2623c4235845d077a0efc02d86c10dba323c537860d1ada066420c476b8b0636e21b9c7371c5602946e5810d1c5a147c2b282f70e06041417d8d31067638c454f836d15f601cc123806b077a0efc02d82330ed637ec36086dd06e61834701c1991bf90dce30186a5033a11bc65c8a711c06389c51989c7141a299c4c6896d035a0dca701c70f10d62d3c70189f91466271c338896c8ed715ec3668e230d861dac3528608953f0d8c54f8db89c6715f46dc4e318d8a116a717c5c918a138b621683ad00d938ae39b8d311c1a1c0c6e586fd0e460e1c591840318ea147c38d85a906d60d9c03986d10b2538a61438dfc9c4f1ca44f94e138d66275c4f78a5f1306291c4b18e1318c5389616b82889c471004220848c9c43002400a4e1f89a6289a70ecdd310cd1cde39b88650a4e0bdc3818e0c9c2b1cb45264c8194ee294c3a18a7a91a3003400488d107912b76004884e8e6f354c39b8add070e1c0a39bc8650a3e354c39b83670d8a37aa44cc8990e051cf635c86af14b51cde38d86fc896f12dc53d872514e51c8e0468c8083431cf453e8a750e622942052c0a51a62)))) (q (q (q (ReplayFast.packedGroup 6 0x12de25b857f1ab10be674f808f1d3a1a6417c4e9f8d321c0c3b742f985f210ec74f42f98a4e0be43104e9f9aee1dba74ec6991bb53a6e28f85230876041402d4e9986461c0a74bc1ff03193a5652b8e938d762692748ca69131e283c51a89c913f60a6c4b74e8f94c61c945344d5f9abe270a6b7c9f1068e26fa594c16912c90c0e10583028d33023c05286991652111c24e8d6917d733d45f5837296532ca437186990946023c3f280a51ade31d4251809b0fca3a3a6b7c09b014635ba747ce1d0fca33ec7064d6f878233d402d8d6f1c393a3618a8e009d1727041a389f29653023c3f2876a8d332ca404787e51aa5148608585810a411a3e30d8e610ce5023e047868f0d3239f2744ca1b0d72295a743ca5f130f1ae4511468f811e1b040478d53130e1a3a47ac07311e9261e3008c751d0e0bda0e1ca711c0e261c0e1468f811e354c3478c75078a3a1e22386e31d0b2244251468f9bfa023c6a9868f093a39fe4788d689cf3299c52e8a75131a27e44e38e6f8c9201fa478c6e51cf208b4144468f8806354c2518e771aa60f0404784030946028c02d809b1cfe39bc34786c311e223e461e430d861a29f273fc08f1aa613c464282fb1cfe31d44484e839a563a0c35d8a5c9d071c94740c6bb14b139fe6fe8d530782023c2788c85014a028c02d8e7f05aa366c3b2839b044e0a1a73fc08f1aa613c464280a305f6341420086dd19390c1e4e18973060e26c273ec6dd0df939ee4f18a6914ee263c4fd88ab139139e6372828a9cef22446e5842d1ceb01c43914e7392e226545db89909ce30d345cac2b117292da6730802716d10c364f18a6914ee263c4fd830d1391261e4c388709cdf1afc0474e6d85aa37f2735ca551cd31aec4d14e678d662952732c6b314b1398e35989d69c930cf44f94e2f93c21adc4c94e1f93ae1ae44e74c29985227fc70f8a109c330a3414382db014d11de52782bb146211dc43e4e0b949e282c53d82bb14622f6458887fb1625379e3248b828b072edc2c187d4976f06b45db4b8b94ce28cc53a8a511716283261dcc6312121c2a4c3c78713b629bc52589f3130e30ec4b344cd899a325426889fe9ae713cc6824ad39b362b4a622cc4513c531061a389ca97b3379c53d4bbd9caa1c2a5c4c6ab14cd2cde59b8b8313c239244ea4027884e009a54fc1fd04d608ca012c4270049242662089f4920b0b2414348c391f2147a417c4270afa147a3dfca2b1686259210ec687043a1a02334c0ff00b5048609281208b072afc69b455f93a226dc4f4833d153d0e1e50c8a11142a25144fe42579c16264a00ec7bf0039084e4fa833d1385081e10989b481af38644c1408f8ed61a6404780d700e21e5c216842118ea1c0c56a840308021bf4103876d0b022f6429142078ed61a6406b879710ca31d42018b2300e210b42108703192e16242918c1b105e1ac435d8a5a81af1dac34c80d7040e095c38186fd1c7e16a4642889108420e1a1cac1e70d5a29e212bc0d70ed61a641e4886500ae01642938bbd021d081e06b876b0d32023c103860904ae1c0c1e08387992e38ea045c08b0065095e34c8865120a147a109c33d13cd081e06b876b0d3219a41038e3f0d9a1b1c2c940d78ed61a645c480d71bd638bc2d486fc83c30ba446140d78ed61a645c48565011e02942e689090c12182c2018e2f0792219402b80590a4e043c68e800f042635cc12b86fd0e421db43698a7101ae384438581a310d62d2c0f042578abe03c42b285830da20e1c37e87030e421db4182839504ae29c40d18e1113821c2c435886916961eec2e18bd113b135ce38c86fc92131dac34c8b890aca1b1c3818dcb0dfa0c1407887210d9e29c44e089db1ae62422730c61b049e188272ec9d7153626f272accdd0c92270c47e89dc99bb276447e89be836b07f40da806a920b2ca41e4886500ae01642938905177b003c6a341b5836a063234dc19303191a3e28f8427094638fc34d860f80de19ca084c10900d10f1e61e805a840f19a459483c910ca01643108797040e351a178c199050d095635989bc83bb1acc523419d84aa372c46384a282af1194216408f814a06743b586990fea183c72a860500ae10ec1e3873b0a4e22443cb870315d215940788905011e24841828bbd19ba0774390861f03ea0e240ab8b1915b61e94178460f833a183c201876b0d32248458f87030d1e39741e08b23192e04bc19a82231ab5397e4e58347135d3976432861a9987080431044b981fe042425c805a966f27ec4f48b3713d9224628f88c70a4d183e63a860f0cb6186a34dc5231c7e19bc04684b9987a01a2202ca3314ce2c4c50641c3945a292c38e8b10833b1dac34c8891033907061a689b4833b1dac34c8b890972100c71783c900b221942938057120a003c10985f70d36181420280a50382070c36981510b060e1c37e868f0339070634c8e2f10ca149c1e48057120a023400781511a3a15941c486d10b2601cc0e082a105461bf458f87030e42330c1828a7f01d2277c52789f712d6318c72dcc25186538be6e58b23118f054439144b98ed61a645c485650d3602942e68c75078a0f1c29380570e062ba407889051a3a1bf41828bbd011a1c8459184bd03ba231c2fc84b90da5231e46382a307122404435886915fa1eec36d89df17a227120eec6cf0c1e0b2471781dd0541) (ReplayFast.packedGroup 6 0x3b7e52a8b131451372e4ec89d1162627326a2ca1914222bcc4fe4bd5811e1d343b54b3993e6292c4b389c1109f05a404044eb86c6303403544d98a461c8c25342f985f222e43fa40278852009a17cc0550cba356c1118b38833b01545ea40c9813a3892061c0c30065023e1c4876b05f2182439e84eb14b6383c0478d4514ad023e275873d05f218243b5854514b6383c76989631dba295452c860b09de321444c84d90ebe067404d808f08920ef46e589ef109e190406482c103fe28a468084d10676175a275c76b0e7a0be430486ad0d7626a42758d4514d93b762a287010dfa0c8464b8449087e37fe44884a69a8b15146a1876d06561c0c55186371bfd13ae356873d05f218243b586bb135213bc64280a309d629b227ec86b169e19c226cc4eb0286015427e8d4513de37fc4b18a790582136450b454b9546152c55987009d6b31b4248845f0c3534461018d108317092c0c581c69bb313dc24f4d2f88ca19ca601c105180634ba6a4c2d106560bc445c4d458a7e015c75b80551bb234bc6cb824d041615f42c08d4889d714fc55183cb09d61c0a27ec4fd05ae02740ba8a8289d714fc6a18c970dee121475a43fb9a8a350a064ce9f11320fec27586d101913b6e0cc805a9db322bc75e4ed19da602845468ed11ad133fe5568ed31b8e380256ccad919fd379e53a89f91bce278226cc4d90bad3b5e29e84850b593b563598a329da713dc6824ed19aba023a767c6311d893b360cd81891d813b2e38086950e053b2612682fe9d7f07ec17e4dc98a8a2cac49086fd163a2e940928dc89937003464d431986320d5c1cf469785a206640f442f985f229b470282f98ed60be452d8ebf1c6e18bc1e58eb71a861a5c75a4ebf8a8a1ae450f42f98ed618bc1e582f90dfa1a5c75a8ebe80ef01f403b892707aa0fd232ac3190ca92036319880c9d8f0c741784ec5884233ea761c13100b53b0669784210c4134be697805a901b0c741388203033208ca329cc970e0111fe406847e8b3f194c1ec85c088ff2a5423f81610b3d3afe75b8e0e9d7b35a46cb4dff9ad22f540518dfe9d7733d432a4c538012314a75cc4510b81121e243844c9bb319545ee8dd89d6f325c381465585fe0bf40828eb6835706ac32a85c29d6f080c02d4eb58842113244cc4ef11312496110892496ff14fc3ad8b7e9d671d6c3824eb1894e13dc60d4eaf89c6127a756c2bf0582253a752c09b094d25ce5358a4b185a1a022bdc9c312e630bc4d844eb8af613ac25d4a8d89ee2a32060c0c10065317e25e84c3151a23523c7c78f18bd2f560518bd49d3f14ec6b94d5f8e1e1c2c6af86491add388e36d885115ae384e5388da19c221c3218bc3171b4137c674f8a7a993f35a42914c8f864622e2628c4290762186c234868e97ab35a425345638a46147c082841d00b510f60868abb193e0bfc2948d690a8204cc21e8562880f16cc20385b09653002462845418a7a1502549c4270cbe186a44cc53b093d1a4e24f84a70142141228bc22d1ad10f2e04786c117a90f26006810b0a510be62a2873c811f226435f86931132145c04782f9088e0f241e588650a52152c0088a93021e01c43478e889527023c17c869310ca22e42368e889133023c39e4693811e354a28dcb191889125e7088a7085ef33d470c41c392f606b44da408f91321afc04740a583320a2a047c51705f2070c2a28547014a023c00883ad0a52043c038868f1c19029617c84470a8a35a424e80a517d6146c6f841c39132145c17c84470d860bdc00886010c06012463a853b0a8a35a424e8547092e0294294869315263474087807100de0514711867501d2323c0e14a9397d637f2349c8990c0231d428b852905f2111c361860300920bdc29d85451ad212742a384970a5602942e68a93155e398423686470cbe1a4c1118221001a34740a28ea501d235fc6fe86c5051e0a8c5948e130d6637b47484b299afe29445198a7d0ad62ca228dcd6908da146c64f4eab8d7a2652754c6bd133d0f2e30083ca8a2f2f5436185169d47399453a451797aa1afc28b45fb8d72296228bcea317aa0be422385170a7e151447a83cb0bf6392c7444ea7975a266435c89a08a2f354c5ea86c10a2d3a961cf86eb0731145e75382f91ad23a941de8ea30b9a23e428b8e9c9d4b0be428c80a51d49145e17c85171526187c101808e9d4f0be429d8d529d4b327c0474ea385f22f542238601079615146b4849d11e237f259bca7d0d66297a594cb3710d621bc5a78b4b105a157c7518b2903bb07745284ea3939a25e450289b3176e2792594c4c715e6167459489f09c2b1cac70a4e7d8e8627d25eac8990e7b1cf45ea48999ba60be644c8e7d05f13a8627c8d049a7b13c469e42f985f20eb40138e0c9c370c5416a82429c0f295c3598e7884870bf4121839a9aff381c53e8a530e8227ea69ecd7f0b5d226617c83ad002234f43b585270f2e2262093c12713ad36be6d78a7b14e61ccc4fb4daf9c3636ba397c72f14f627dc39a8a4e8e5f3a84397872d13d93a86529874713f535d638183bf1ae934f617c83ad0ed61f940138ea1077e34f2750c2f9075a149c082876b1aea1c0a74fc9c5068e27da543ca87055e0acc4bb469988ba11ac35240278f2e009c730800c85f30be473e86989d3b29845388a07145a292c7088d399a722bca34cc6991bf9)) (q (ReplayFast.packedGroup 6 0x39f44eb43af98522cbc531408f9d123c0c35f8d53011e3a9c1fd87bf05b60ebc45c86f90dea0a2414380950442065c557861d00d639323dfcd531d1231b435f8d3f1e061b546f18de10d8a14944ec89d513a2272c4aa89af0c9215ac5f78d4a8a4b378c723851b03a20e346fa89bf10d6205c3df41d18c92378c5e7886b169e39cc0e886b9145107463248bcf10de20b44358817169e07444ab8ee5136107465a78865102e2d2c5a786490ad6020c60c84ad03a20f6429283ef065131b635f8e86965f29344ee8a2f13ea2cbc50443af8a02147c63683ae9dcb0fbc05a808313d939ce50889e712b60fbc4da4d1f887e1902432c865137514964b2895312c6173c77985c284af095c28d8bcf10d621c45a787870a4a347c35e8e729a3f279c4cc8d1f1dc93c1635c8a5e96a71ae44f7898316a629625f6c6a917da1232781cd531e03381c7534eff8d7227ba3d9c7b301f52fc65f88a109dfb28543938a229deb271c5db898c972b19242ec8b949a4f14046934ee789fe3082771c4ff05b61bba610c2e30ddd2cbe1a182f891372e84130803c9037398440d862090cb0fbc4b0446196020fba17dc76109f61bbc17d890c88131d9427f8c2087df0ab4597430d8a3a0c321d7c86508120ebc23083ee85f71d84245889b0b5a039465b841107560bea486c761091616d42d6812d0a8205e4038806f121a2c6635486a70c6619d2444c08d0246029a194c6b9137902961948888811f023c0528b1916f6151437484a30a46127c09183cb154639da738c6b9103d2c6604786bf16323a9a6efca23142a1cd44f34b1b8d761ae44cc4b19814a023c2e68ee71ce2377c58c860716363bb46a4ce071dc235247714b1996323bb650c86b914a93b9e3ab853f16761bf464b843f1dd93b8e52b8e471dc535263ac8d4915e13b8677083fb1a7e1c843ab8c291dc6280c52f8ded170228a2771c9870c9235144e889cd1a7227526a2c6491a8a2f3a770ce071bc13b5e3ab83fa9d6b1d5c7704e7d8ad60eda6a2c86b16961ae46a24ddf811e02947038a59011e02947038dde9633023c0528e070c1a39f47388a6b1d3a3ad472386c316313ad63ab84fb16763b5c64b4e9d9c0e1d6473fc2d51b1d39f604780a51c0e2c6c1fd8d3f0e421d5c6f086c516332c644f189d712ea26bc73789ca963339f42e68b191cfe25ec35c89829cff2d4c35c8a231cde26d273eca4714a626044dd8e6f13d92d4e52f8ded137a06b41558b52963327ec4f489b112ee242458c856b1c9f06b46a84e078eaa2c2c45c8d8697ab31bc00480a8814b02946fe460f94ea192453e442394b2192452f423580e2183a0dac44b0c8902965ea808f1c0e181c6a982350b9a029431e83cb1c421b0c74e40a5811e0b643038235014a31d439d83cb0a3e0efc322849d1ab9029604786070d860b6411a819d0846029470e8195091e1b8c24f85431ad2366c63d81b51986393c19b40a59d4a026c0528d68884722cc21183ec9c0f023c35f8d53011e08d430684f51ce239f431e83cb033a3884546849f0a8635a470382d51b361b74143822707360e8c0a4817a9cbb397452f4e079c0e29c273ec2350c1a023c73e83cb0782191411786e518f539f611a8b1b011e183427a8e21151a127c25280450a8635a404d86e51cfa0a1c63d82231d6a3144310840b084e0fba73ec22f032e314470e4e718d8a023a710c53b1a7b13c424f4cf3801638825eac6bf011d03360668090972b2d2c5798a1096371b0c0474b0980123b8a11ac23515bf29543598a668ed320f415880b519e508d604786bf046a2cda203c6b314f908d604786030c021da45068d53046a1b0c5288a3307aa37f44c686c5080e271c0a38b9512d903be05082db09f203ba3b4c08f0c02354c36182350c061acc50189d71306291c51483d51bfa1b1420389bd1ce2258a22dc6bb1325101e05084f91cfe341217cc3d5163508d629d8adf09e234f477384a2838307044e7408f811e08d422d84071dea0be43b48a73149e1d2458489f68ed30be43058b090941101e11a872117aa35643b484070c11116e11a872108b61cf457fc54515fd182e3a287471499128673e89ec846b182c536876b0942023c11a8efc8213345c08485229dfb182c71c44a18c1629b43b584a10e793bee4ee8975167e272a77cc9f513862edc4c44eb1945a2ae44b3460b8ed6023c77a860a954b151426c460b97aa18243058eb10ed6023c2e6873d0d5a383c2a28ed313ae258c77c86c90d9623846ca89ef145226f436d80b5067a2a9277cc75105a2363a211c0710022108c08785289def049402d4eb18ed63ac40474ef58a7e1d3c57f4eb18e7a383c25082358e2e0fea0fcceb1093d04e61be837f046a04e40fc4e3f936a367635e899096131d44584490583322412250c5450a4638fc68b851f01fe108455184b8880f14ec56f8d9d080e051425048cd884e2332779c3d715810cde5588223066d3bc60a4815301d936161688d849ba310846e84eef84de0e6271fce3f09b1128629d8adf09de1c8c2504eed8896147a49bc93714c93bae1ea85829dd30d9421e80689dcf05143914ee583860a544da4ed9884e3b6217cc62f05f12a4e5fc8a92926f2edc4e24077926e01dc48f4ee38016003440f484f93de291c51489bd109e258a59ccb3914593b8629f8afe97ab2f543b58dc90e79) (ReplayFast.packedGroup 6 0x260a0a5c14b004a1ed46a942f785fe0bf4082810d124a3862135c22f05ed091e5c989ac840b091c35341fb957608140fd856300d5052e012826b011f2eb4047814b10c90c6635989e084d7009421e857d0b0214a43b289110b4e14f429f854104d209ac18c4911804a14a43b2894d1aa516ce1708177122114a601285290a7e354a294c43d0aca1b1449d8a71167614744d285b30a512cee49d80250eae1c041908ddc9277009445b8d528b6721ac40b85b2916f1d5c2a545b3943636c4530443d804a16cc6a943c98d66258a14dca3314ce28344b6898d0536271a181c3c9021610f41818068879301bc03883c88b671d5c29f8b3b116e25341928d77088a2b0c2d985ad0a4213fc0bc48ad94ce29f44c689c70c1e051c7274793915a23dc49d87929b97229447789330f2534c60dd81f0997f27544f689bb176e260262ec9e11dea27e2620cec906012dce5b9870e833f067c1ec4c038822103c2208490980327bc4de8bb7130501fe4e5897513ae01fc4d74adb852e307c62047139caa2b6c72f871297e71ae44b14b679dfe279a562cb5d04f5009636180248ea70d1c58346b59c2214a44358b4b0d690a9615282ab12e11ad665f8a608a533a2c294433984620ce22a5c54b116d07463a98924804b0744012426998ae1ad413448b98d7a09a2012c0251d1114a6708871285eb082c17a8dcd0cbe002c08583011d9e33d2012cea7004a381c6a942f58cc208246e6409993f605a44b740259d4e009404c8d52836b0b64303827a81331d2c1fd4083864222e46888bdd00d601a45b340258daa020c75380251aa6082c00783211a02123c1808105154638647288ecc804b1b540418ea70d8a300c17a8025050e0a3416d888906020bfc101820906da2fcc03880691a6219cc04c8dd100b5009667a831d08422fcc70e810d036a14a4012868e85eb1b5404182f503362494117822d1ca20bf217ac6d501060b640cc8bf31c3a04340da8ec105ea00942c9868f1802108467a41b58c8a06d456242f5821a365c21e852905ea1084761828897e710a462e8645036a112468b879717e6164a62ec42916d231447308e4b18b9300e19083fb180636a637082869807300c0cd822f1ca22f72601c199117322e43f2863518052fee1ea8d3690eb0b6c5fd47a18d7a266a2ccc52b06fa0e0c182859910ea1c0a3c7c8010f1e1e826a5c47b195e1a1a1ebc3d70b8135260d18c8f80de09ea5a9cda901b502de05b800082cb05942ce4b25805e00ac01684b0916f1bf464786fe8b13315c1b2858889d713ac08688b68b13042c181806f0b123ba41e4c429079113ae336820909d610a431149ab8e1e1c2c19d86471819269676a8a28932709544e3491189fe3422432c08f13421acc4d58d3f1349023e0478e1e90970aac57a47ab9cc627822fdc76109f6122c3778cef0825023e753808f0afe15946a98e070a7e1d5c3808d43060a325c5618a711c221b1428d871510d21eec17780f10a4d149635989ee87b307cc0f78245038d020e041873c810305a415683ef0f560202041c08303a33a9c0a5cd531a7e3a72041ceed175a07444c986c513a2273c4ea84bf13962464445808f0aca26bc29289dd0e921afc4f18649068e1c4c43588171696020c5a18dcb095a25541ec83d702962b044ba85db0b8514964e78e071a9507463628bad1096244435f8e47011e15946a981d1133628d44f48a2f136e357c4358b4f176e25f45928525029635220e8c1d11096244435f8b5284af1ae452341d1975a023c42589110d7e095c6a98e470bf607446a485d910ca283a0e8c14b03a23c1212bc51b1c8e15944d6899f132a31244d3899105f212fc5be899712a2052c12b4e1b92c626f45cacb4310aa0fba488c08f0d7e3c043628d7f0aca24445ca814b0d6a29f44fc89c7131a2b6c5a88bb6972b146c6bf86b51466294453e82f9141924466f186b5146629f44fc89c716fa25b2425c08f175a266435f884b1c0e285c36289e714460d0c50e85651bbe2444631886b172a27f4292814b038537d616f86070ddd370608181349843180c61042e58dde1b141724db1955e281a653c4fb194d35c627d848b0042359e02284129ac721545ed4b2d8d4e2cb43504d4b8d6a27826a2c2e10a0233e2134c009001a35120a5c5010086181c607859302aa052c13448418012003400588409a8b002c43c4d23888a124200cc74900310e36383838c8723003c69140798eae0e4201ec079007934d631b846c9a07174c5794b0b85ae370224bc677092d0c7e18f8d0291371d6c5858bbf1b0d006600c889a9807300c02d402380f6008a17cc4c705f1348e6b88114872313c41c84c4b87b2312a0fcc54503f1090e1ab8242807b006401e479f8c2e1e7a690c7631a45345602c8d6298db0d5c70d41ab8baa06aa5f5c05917d5306624e8e76876b17941da4b2f8a5a348233dc2eb0cf52abe2608b1289d719b4275469784de1a5a24bc5bd092d1efe2638d668a370bac28d460b8a8a127a250c60b09411dc61638892899b1b5426643eb88ce0faa38fc0731a690f0e24e83c28adb1c7c6d84065846201920d7c7770ee62a540d78770875f15b40b0859c835f19340d785c2811f354c75a86c31dda3c0c6a98e890d7e31b40478ea70d8a34fc72383af0f7e21942ec8ee090cb280c68a8d448f7f273c4ea89d1139a))) (q (q (ReplayFast.packedGroup 6 0x26ec19e89ec89d7178c68444d9855e2a1225cc3090eed0f1e6888a050bd22952040c0810e790e7e23d83d1166630e42d0427d96762752119c70117961bf20efca49142a28045578a2682130e7c070839a81031afc5fd827d03be0f1c35f8081078208cc25c84eb0ed6003c2a2810909b113ae35f83c7010212e411983c1077a077c3b583c70d7e15146448eb7192e3b4c551803501461b2c1468289032a0ba226cc09b078e15141f98eb7192e24740bf8dc1154512e611981df0d7e1dac38c83fa896f300452a44058bd6262217bc669193d0aa617b89a0821f016c2c3810e84671afc71d41fb80ca3582040cc87010107e658486ad165102060fc81df078e1afc5508d170a3e148c21081fb1da60674752849f18d6129c02d84bd01260aa420284d900d21b1c0cb82010d9637dc56982330d5a0202202c1df0d7e042c2c38cd6855301bc275810e83f707e40fd83c683f331cc2c281df078e1afc2a2860b19d612f427b81f911221084154819d15463ada154c09307e61b2c7078081949e277c4fb89c5146202044b541f98e32152a0efc3c70d7e077c39081f9096e356429d84ef0a3e16b4241842d1131077e0ef827d8afe19b20efc6bf14da1afc1e3840503be2ff41e0876b183215144a642338a7a27ba0ffc2dd17c107ee6ec84b883bf1afc5368bfd0e2e0f1c20283bd07820aa431e81df1ad2127418e8373021a065c44241df878e0f0467a8e2d1d3607ec0ff819705fa08cc67b835b03be09f2154cbfd078e10141e08cf50e2e1afc2a28c890fca3b4c74d822f0d961f4c15486c90d8e024c46a8a81109f1b6c42d87af0d5a213a202c4050b910d8e1b18ebe83bf077c34d41fb83f6334a202c6bf0e2e2ff43638a81078e2a342a28c8918d633ac3658d9518be101238bc6bf0e2e29b24a6ceb70fa619020afc15f181507e62a28edd0dfa1c040fc82310c811f4e75b8c971ac11c5e63987171c1d1dbe1f083b085ef26f409382f68e2f1c6476e440581262ce20fcc3c1087e07e429343c78d7e10141e38bac880b1afc6e986bf080a296c1e387d31a2e1b2439d86931c6d101620283c70cdb2e14639466b941a2c5c51945dd939a275c68189d08b130b9475e44058d9210141e387d30d7e17742e444058d56162435f84050edd16261e387d31d7a13ac33585870b1117762a28d170e761a4a25ccc710a4510161e387d30a8a2bfc2918d170a3e101421080ff15461c5c25c45878a8a18dc74c44058a8a2a9468b873a87e71d4460b43c78d7e2fec35f85850afe0aec363858707da15943e9840514162eac5278a65146229cc275866d07aa176423d878907e60ecc1e3876f11921a4a1e3c54519d6182c45988910a0a108404b809f00d62a8c1e344058d7e16142bf82bb0aca1b1c51084050a561aac4a644058d8e1afc2c2857f057628846b38b8916de17742b2869307661aac2028c671715359e35f8a210edd2dbe3558a0c94431f4c2a287190dfa1c045518125025e149c63a8cea8fa71afc5368b6f0fa62e1451047d38d7e29b43e9854514413486138819903e52ce659c86da9a2317442ee8a028fa71b243e94b3990b61ebc59c47d38d7e2dbc28f8c750fa532263a88afe98730584657428f81420a3a5b7c6bf14da30e45b785c8929b299c5198a0d07aa253261cc6bf1ba6344435f876b18721c6437e87011dba2f2e5e58c8898731d4461c4d118d7e374c35f85850afe1c6468887d38d26376a250c4a10fa534463b58cb199621c02684c5ef140533c62f28a5a97fb1afc6ed4bfb96de1daa5d6c76b170b1d3c57f4b6f8e9a372259dc9bb176a27b24a6ca7514a228cc5c28a0c9277026c18e490d8bd217ac4bc431d86e60c74110830090cb05a44b148578e6e34223b4cca9180519ae2c3866b1db11cde0be8129025a128a353c9970d76280a321c0970949149629289f888c311845fe4623833a37f22fdcc750c45160616c8ec6861f0a5c580830e8a831aec4cf453d948e258c4de89d7010228a2290c0030c15036604980d88a330f5469b81ad0ed10ce66a98ed71d4d0c0e360814a85f7268417bca29137a2f6c4b142e5840618cc30e426983fe0c020a5c6bf0295093e30382e316dd07963b086031dcd052e361808f804a023c012814b03ca093c6a286011ae215f4690424f804a07943b2814b09f637d41278bb9062a0b54636827907460a24492817711120c02127c02503ca1d9442b8736849b1d9427d8df50812359a102c3c912d90796012814b09f609343b0860109161bbc362820503ca17ec771857d121908161028581029216d20f2c2f7004a052c27d824d0c021d8437787b509160bec2be858108260b9430081e504d21a9c354824f0c860ce417e42f7804a052c12686010ec21b1424582f705f61604102cafb040a0db217bc025029613ec12686010ec21bbc3da848b06060bec2be841305ee0b9617280e5194e14f428c8cf085ef18040f282690cc21a9a126c0251d4e1b1417b824d1c1a1d5c29f826b86421c02126c025116e15041268cf50c8a0154688826a849b14f4210852115f60db4126862285ef219475382f70642354a488c5db167d15067048e5106da15042c08d9690cb3a9c012814b09f6181c16c8de50ddd169e4d887331385158e2428c9c860716041814529835a1924583414b804a052c047443d9452280c52a89bd17f6) (ReplayFast.packedGroup 6 0x164638b88410016003400480370062038463786cd09da052c25d86bf0b212b1644e86bf0ecd22e6005800d001200dc01887171082038464d8601036a21dc362823b00f213d435f86c308221d9c440846f068e1cd42b587e915da20923f4c6010d822ca238bcb090d862204362823b0e2e20942d88c530a321b0441045b18d7e1d9c2d881b510ee1b1411d8079001a002c00480b50fd2219c3aa8dc9125a15cc2c78b95102e201c43587b5173e326a3f4c6030d7e1d9c2d881b510ee1b1411d848319361d8427886ef05b2342a38bc5b1036a1b14006800b001200c427c86c30e2e1d543b08c570fd20b8c42b47e98012002c00685b10d861b1401880ef1a151c5e004800b001a16c427c86c30d8a00c461085b381de34322d8c00d001600247388878836b00340058009036a244c3f48dd4836b22e45748d6c81c313ec5c0407983f21b1407085b1104a01e438b8009001600340fc86c3110200c46a285b31082131c64d40e18012002c00681f90b62209407082db1b7a244a075c54f124103862d8882500f21c5c0da84bd001a002c004803118de03b407580e10252219c0be875b0a9e24846dc45b180f21c5c004800b001a12f40fc86c3110200dc01884cf099621045c08c9a81c306d425e800d001600240188c6f01d60284685407980f221040fc800d0016002401886c50d821afc361823b10421d9c44083d5098e133c64d88250b6621dc3998347178501e633b8ac5036a07e425e800b001a002401b80310dca1afc36186e118062b74290854f18fa01e42ca80e10b612b160fc81b5158a21dc56e8759182e20e2562c00d001600240fc881f0d82208433b8371158a314c36286bf168e08ea562c00d00160024018860715892d1e7378766836b07e425e800b001a002401b803118de2d7443c8b6f110212fc26084c5193621044128b81002a2d1c0768bd502b605dc36281b50d8221dc11d814b0d7e314c131892d0ece0aac2b98733068e1f0c6128382968f002c004800d03f221e45b78881098a2d1a5c0c60119552dbe36181f8968f209416d8b4682eb027c0ba80e896b7344c2a782310ae92cee43b8c9b10ce2ce60a18838965313e402183db05c6215c038806f08261a746968187830e07ca221ca331afe110a58bcac10b892bfe3f58ad70e1e0e2257dc33b17c52be66e384a495a71acc5214a83888e0a34718849d0ab9254e2098071181e16b42da812d02f122861688ec6912b24ac040894a902315ac2b389c9010226e23fecc2b10dd0216398864901091ec62248ad48c8715cc5c04593888e15822c6c4f1190912e618584b88887110c4b6457d93da26ec4b083ef13a9110e4fc89c714fa37e422144fd93a2120e27e880e8903203c5a883ee888713f43e1440b8d72279a1f2ca290d7228421f1c52d16c50f8618082fd029e2bea1efcc450a36397a1ecc9cb0e5227821ddc95d144e2d644f443978afa120c2d6412b825605140be438f93ba275c44a89d885730ae44dd435d979e397c38642b99322254c4d882b9135d0b76178805a853f02d4265813e84df13e4321426d8c6e2efa0ffc81719d905ce3fe877f0f7d05965ca89c882a714cc0b24109949a29245ad8a5281bf285c51c852d148d033e5cd8d05018f01946c840c59972028437c8c9701170f04254403395fe00cc02182dd01d602840458d52817f1634040859281170314019804305ba03ac04a80a1017e022c3f481ff02da0f74006826d0656031c57c838f049e2fd46f540c7806607fc02182dd01d6025405080bf01161fa40b683dd001a0d7413683df07c20cac08487510eb21b4a062c04305ba00cc0758095014202fc04587e906562284062805b033235e2062c3bb081e102c30284811a46110c38140bf85ba02740b98a8280672bfc01980a1094a3b4c2238d84806700cc303873c811706541958d78806702fc57f8043006601c4063816d108a022c0098c4e81172bfc16e803302da2a0c04e8845018e02fc062804300e2104c1ec8199050a016c22184450e06354a019c397017e2bfc16e80430142025404e80df0066022c0a9840f07ba0f7c63780cf04da34c2019c013032a2044005803307c6311a0a9c08b0776366c02d826f053d02fe57f82dd008617fc0de80bf18de0f9456980950d9e1b3406740bf8bfe0b7402187b115fe02fc0a9816d00d22a0c1f0809d0822103c2208d9b1dde016a0dec1bd04da07c257fc50109ee1cf214fcaff03e20e6414f81c695ff01cc037826d03e22be41cc4ad385ba010c5418411081e05cc2208d9b1996016a019c033019e06540db81ee872f2b4c16e8289072e224c1ed876a95a7349c422873c84bb097419f8c78954b117c23585b48007067405180570006325c376828895430b546044a858d821b0c74847c1855606b43e08b5694430cac3ac86fe94131d5c37f86fd0aa7154c64b494d851233dc051822f00b524762cb84ab148a28942988b628d172cac3458702827b3854640413b827a04ec14b48999da6258a442c08114e10fde01c83f681031afc04047d3855a25aa38cc6ad14b11c5e0068cf28cdb25dc16189568cd338c470c45eb997e29222e0c5c11431061e0c381c68bc7088410745858366170a093c127137915fe0b48958880b152c539840514b1152e4748c8d131513ae2758a7314b217a450444eb89d633c4505453d93aa)) (q (ReplayFast.packedGroup 6 0x1244066828705e208bc02286ff0dba104a066c5bd014e028c07c8059092233bc3728412801316f405380a301f2026c65c8003019a00242478045032e0a1c16a8e4703f2151424e8a25036a1b8437f41b58b7a189431b8a5714e21ad45eb81b483f3391c2de87010e06331c37586250c6e289452b8a710d6a2fdc0dac5bd0e263844435886d00fe2d3c5c78ef90b9e1a0207ccbc100b616cc38140cd8b7a029c0518cb9077a0f7424f8bc1019a0a1c178822f008a1bfc36e840e819b0ef400182d519de391c20788dd0b9a1bac23786ff17ea1894535849714e22dac1ae40a79972000c144828d1646128c2528cef178215641de8d15032e1bac004876900e2044c0664003864206d43ab87590e961d54053800f002203e42de83b90006026c36182890fe20b3467786eb0dda0164252893b078a041c3b4809580e60db2001c1b5000603e42de80830eaa1d2c3ab8721012a1b140fc40f98d8603e43608a2a81f306d43ab874b0106289405387550eb20254190800307720cec07c8a5312de297c4c384cb0e42026c14482cd0dda2724251852b16c5020e0538011001e06d43a58759060608ec55d8d0f1d4a020c5d343b9814e003c19087c7011a2fac3f840f9944a021c39082eb07721b146f180f9146e25844dd8bef06a503e607c895f142622744dc43b98022003c390809b16be0a243f882cd0dda01641178221063a128c1f081070a560db4039842b0c3e292c4b389c10497132c5b140f986a621ac434886f102e1f7441684ad095e03e45f88a190d9e26d207cccc10a5a2cbc1d785110a1e167422880f9075205a43db89690f9633841dc40a7836a1d543a58757012a029c00186c506061c8436081f98d860f940fc8a251bc6168c12589c9144629141f1896e8497092c20845a392c226ec5f781088823284c50e89b517e219242d8424b865222745f941f992ca29a45158a19137e227452440a783f2029c3f28411049606d43f287550b4619042d9c449093d168e55185758146128a294c0a31545092e0da87550eb201d404a83210dda1ba427a8287129a011c0c489250c6a083c12581f0882306d405387e506423404180814f0dc20a244a68ccd0892102e36f860a868b127c25184490cdd07e605387e5036a0c8402c86e11299029e0da8095064208ec43080a7178208846d440a78cd2062411080a702621b8414440a7814e1fc20dac3210e0207e40da823b8a8a0c0a0fcc3210dfe1c04225800f03f22fd402d8345011a34520fcc05502621fc20dac3210dfe1c042258861044a2f0402d8669026206243f8409586420b6c5cd828705120c0c04e80950282088402d81b50dfe112c38041b586420b6c144809d17360c0c04a8141050e062411087590e961b140da806f041e2a8c004805b00e21d5420f8b870c3506d60888c4106da0bfa004c06d00d601a40044141864206d2001c759064227bc00182db1736102a001c759000605044f541b59afa3402001c75916ce15143f281b5000630fa0dac5450fca1d6459180a3187d05063ac875713da1d2c4fd89570ad206d40a086c313d106d63ac874b13f61d54390870b0d8224220a0c86b102e0a7c36289b0821f20a441387dd15ae339a054c16909ba168a03ccb990db500d63a785750aa61bfa018c57302822dd42564017843e07b200ac00903f10036551870280171d0c43f4009801a002c004810f002a005c35f87670e621ccc3928b3a802f002c004800d002e326c018891300f2219c41c8035141101e63788adc8063005c64d80310eae35b2018c00b0012003420881b510ee00c462982b70d7e1d9c0da8877068e314c0058009001a043c00a86c10a52208201bc1ad160d00c613f86bf0ece1b0c440800b00120034087801500f200c463786c504761b0441080370c9216cc41283db05c62104054864315ba14843fb45b38d7e1d9c0da8877068e1b0c4408017193601e4006800b001202d45ed86b70fae2d3c433879b10d6163c54d87f7107222dc40345b18b1e15cc61341b5802e326c59c8adc806f1b0c440800b001a002400b8c9b09e213ec420810f002a01e4410814b0c8624b200bc6bf00160024006810f002a1d9c36088210c921b0c2cb87670012002c006810f036a21043608821110215ac03c80370062005c38585cd10d6300c40b85010d8a20945a1823a802f1b0c44087670ad61c2c4358b4b002d16462a285871b2d005e361888107ae15ac0058009001a01e437980170e16312c4358817095e170c56084118d8a21ca0dac6c31102002c004800d021e005436088210bb21afc3b386491a71043e361800b001a002401b80310e2e21040708c9b0c0206d443b86c50476220405f841109ea1afc207876706da0f042c887f70e6e16c40878e2a8b6300340058009006231bc24e88a709062092087c0090a46128c0918723021e3aec4684591801a002c00484110e2e21040188037103e038464d81b510ee1afc3b388810b221b1411d8b9f10d6205c14f85b310491046362823b1102002c0068009006e00c438b884101c206d443b8c9b10f210442808ac510491046005800d001221e401b80310e2e21040708c9b0c0206d443b86c5047601e420886c108de052c35f892d0ece14b439a8949173d164638b88410c02002c0068009006e00c45ae88b90b2222042d888250a020f6c127869d0821) (ReplayFast.packedGroup 6 0x3a9c64b86ff0c5e0fec6a18bf501f204c475380a50e360322052c2d5014903264f386c3142a14ac5098ea71422159c14482cd05b626d4225895a800f1d2c3aa8a23143a2f9c0878757142a1d644f38755143a1d2c5118721112e248c46f80c90c4a2a8c08c8a171d4e000c4e78b8310d621b44388b4b171e1b045e9814b143225ec5098b150b9e179c19481a30d0618a43618259195e28441278161000e02cc4ad40c981921d5450e86c1142e173c50c40c98eae28543ac89e70eaa28743a58a230e4200fc44b892311be032423984791d4e000c75b89cf0a562e0c435886910da2d2c3ee8b8f142e1b040a58a190b82284c1948c610a22070407b80f5075232bc63b81ae83830ca428740c98eb2279c3aa8a1d0e96288c3ab8721007e3a9c50a8003192e3adc4e7852b170621b44378b8f105a1a1c131897b0d86284443e8de30d8203240a5855c821f1b043aa89fd143a1d2c51187210296286450986490bb21c4c5ef403f8d82052c50c8a131aa600fc4fe86bf0d86288c508810f0e421d543ab8a1d1852190a087c1c30d7e288c360814b14261b0c50885730d8a00fc6a9863500b21bf456186ff177e043c3108305070e273c0e081f5102a1eec17641c3807e1b0439b8ea6807f354c31a86c11432052c50b8ea70006288450489cf13ce285401f86bf0d861b145118ddf07ca28944da820712021204435895b169e140416d8bb70dde25ec3aa8043143a2e5c1e6840d188d00fe31a8a09142a000c4e78a2107e2286421785cd0c0e180450e871b0d8a279c4bd8263112e248c4da81c3040e2edc15588ab0faa2d3c184830b0f061fbc3bb81d31b1600fa39bc04913fa25ec0a58a1314321afc36186c5144628444da81c307aa15cc28c8d3712b620ec41e82db0f361f6468c84b5070e12f405580ed02ee212c4f347178f7e2852389caf3169a22fa388c7410996247235ec65f0cc200522f3c5cf0c963ae4340409580e202522adc4470949154e04f81330945073e13185e7039d0db66bb87550aae336a1b5c07100e60daa1adc2470c0e0b641ad86ef09ea3a1a1adc6c30eae1d547828a230d821b1427a8a6900121be45818c9686531d5c3a58a150ad2288a181cd430aa603e2096ca0d0d66280a087c3030ab60ca437c874b0e4204b4001852b144a0d6c6f18e4506da1af44f38a151426043c4ad436d9bc625444cf899d132a043e0b4810f0b390d6e181855b06521d2c51287550e4204b4001852b06b626644d3899f133a26544cd89ad097e0db45cf88bf13221b3c624436d90d621bc40b882d095e32f42ce80ab18b2265a0a7c30105fa053c1b6435b8d8a0d6a24ac649117d0d6e17183030ab60ca43a58a250dea1d5409680030a561af44f38a15142628744da8a111446286c5cf886910de1f74416850f197a10544fe8cfb1a6a1b043038043033d0ca6181855b0006125475484950606156c001812d0d861b141948d9d0606156c0018eab0f420c0c2ad80030d7a254444e86bf13590ca624a83030ab6000c096835b0d861b141ed86c10d7e3bfc1948f050e221ae451c4711973e21ac40b86bd0e26268a24ac3030ab6000c096835b0d861b144cc89e7142a284c4da849507b61b0435f83871446205c276c86b173d12565088de312b62df45c9444b9bc62d8a1adc3030daa0d6c50a8a130ad2159c5d48a2286b71afc1ad40a98e9202a21adc3030ab6000c1ad8e42815311ec054435b8606156c001835b0ad23aa2096c3030ab6000c24a812d06b71af44ce412d8606156c00184951d520c0c2ad8003092a1d645f4844b0636367c1ad812d0ad2390a096c4950e2e0c0c295855b00061d643608be908960c6c6cf833b06b60d5416f855d025a0e8c13a8cc509da21ac7218b1b0e6d13b626b88170d7a38fc5a189ad134e312469d899b0e621c44276886f132e20b461a4717892a0c0c2ad80030e2e1af44a84717892a0c0c2ad80030eb21b045f4844b0636367c19d835b05be157409683a304ea33141ed86c3144a1c5c43586b914be1cde21187148e2f000c40b86bd0e27265c557899a8de70c6c17e46ed94d227ec4e4898f176e278a34dc9bb11fa275200bc193002e1a6a375c3c5152201a2266c4cd146225ac2678a0a8aa3028c2a884a28c832efc2d68d430dfa111432046e9845e066a35aca5f148e15a451c45fd837206321f4c35905f90f9e1ac801483a301bc0e842dd94f628c42d88a40837b1b0439e806b85a201b4224843f088a112c75282dd0c6a0cac1438b9b032a01a43b783b1093e011c1f383e900d606f400a85fd0d821a4a2fec75f02e234a41ce406b85a20cac5cd85fd0a0a1d7c52b86ad183901a6034806a85bb1b043b5406d85a230246cd82dc80d701b403580148ccb29ec4b58a41138a277c518857317de23f20f8c0a3094d061e30184f90d8a011c0c381f08cc719943318014898b029c4b184c514511a764ec89f1137e0fbc4b246698bce263230fc0a300b5168e05084f318f915561a987fb0b1d14b62b98acd06a5125e6b48ed2892327ec04089ea88a335a46ff44138a9e1c02208c70b04821c3a1f1c4c90b390f760a189c087731aec4c841f985aa1d9437741b59dc635cc05088f11aa903e6380855517e9033635d8a38814f28a44f78e1b13ad002635f85bd0006029c06680710e460022066c5bd014e028c07c80591972))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9e24187108ccf1cd4572400b89b6002a047c081011d04f6333861a822b1b5409e409b9a7e020a034c09b00d104060808068820f041c0344097812e01a2086c10d00d102360468068810f021c034401180220452088c0110221045e008811681970044065400f801e0452350c2bd19a9198e3bf8bc48c9f28fc52187251489190e26786428beb1c2c61d8cb48bcf299c521860f141a1c4c519426f84de25a214dc29b13f1057e265815e8b8323944ab8977056226c22ccc5db1741157655080de865f15a451d414794ce31745a8832e8283051c7294103820601a2098c1311782151404d82210281151e19581bd0dfd14e6050877b05a636446ae8bc084df09bc06f440b813e151c251426f8aba13e405084a50a721b142c1826f01420b6c27c893d1736102c0cc8069077e154c02d426f89f2003c008826f1a0a111c375458380921b0c077436f81420dba1d1cc7511b22ec430d4279862a1e9c6368279074514e673285388aff3b440a5453994ea14e42aece81134d14e62808539018a378229cc2db0a02033c6f043238a6a0c8c5598bc10df914d6380855917e9145e27c80830a8a2c8c04f800c8a07028466844d78c060b7c010876304ea13d40c380731659134e0b385a0898b0b6427c80a11a0a389428b828a8983020c70644bf8cc6172a206c995068e26b21cdc9bb102226da0a4c3a30736052443140838106037a205c2d9151d020e0418b7b081a102a240c12f045a0a1419a440d81062dec60c86df1645020e0418e9487f716845a08b4287cb19243a943778b7a26544b889ad189200de1a3803686db3a3c533432f9bce299a012c6c5004903361ea88351625009622583fb004a180c300804906ee1b0c077832f06da1d541f286bf1bd215cc06643fb889610341fd836d004a180430189fd142625ec4da89e717be0f5469b85831076273c3cd87b50e2d112e57480de881b0fec01285f51432180452a83770c06012436180ef1cd10dde1bb87551b26037a1bbc44b004a17d4734844b077200942258603081a0094300844b06ee1b0c24089510a32266a240c6bb0897009430085f50c06260c5018a55137a258c361851914510fee24980de87cb28a435d8d9313350cbe36180250c021a9c06f832f004a17d430183e51306275c51489bd13de3bac52a43e587ca00942fa8e6b07721d5401286030bea037c19783fb07aa34dc206c6bb12e10336066899c87f720f43ec883b0f3625142f5854f12423a4a1f2c6bb13350dde35d899686db00942fa87551b92052a197c75506da2caa0b2c9e312de05944fd419f9b06266a099c34d157100960cf8025163a1d541bb8701174a0cbc6c38cdb0c5e1afc36086c50d86037c6e484a309ea13c427c8a8519fa04cc4358b4f05520ca20cfc0250eaa0ddc3808ba51b0e18ec36280df0d82128c27a84a70dce13e40238bb10026067a048c09100d10e1e27a80de85730ae44e442a985521aec4cd899507de25421bbc0250c760ce65e080de82671b144e089f314962e7c51e40258eaa1bf4012855701bd00963aa86fd0dfe04cc02d8c9715aa35dc11480250a9e037a123cc91147100963aa86a10c8e1b1435f83df0d861b045f680250aba289427a86ef0546091c38a886b10e22d3c3c383390fd20aa415c86bb12a22654338899a867339ac1948ab712e21aec4c1432993220c2635d89bc804b1b043aa8dc900490b36190805306020234091814084db15cc63141f78a9e3aca0e1c33f06820c246d541c19a8e29b20afc5670385043e2ce815f0b3503ee3238b6481bf1cf46a98ea71d12037c07bc75701f1037e07b86b903ee27bc07d8a031d4e354c00189d7021e291c3a486c114aa052c51c80df0d7e297c35a8ae510d621bc5a78817105a07044b185010d8a300430386c300860f9425f884d17ee2cba0e0c6b909ae07020fbcea71aa63a24052c7590656304c0528bf481f703dc35c8ea71aa6043c33b80fb0e4207dc4f782d50d7e297c3988a470286363a0fbc0fb0e423a9c6a9810f01ee1ae43a48a4714123a241368d4281f703dc35c80fb0d7e297a07dc0f70d720ca451c80fb0672295a07dcd5301ee1ae41948ea700060b3453c89ef021e1b0c1f284c10c9e275c49988ef114a291c6f6847b1622093c435886910da21bc43885350a72205c3dd8b8f105a1e1c1e785a102c232bc000830906ee372c328859880030bbc1768c4d01f61edc3dc800103ee1de2194c0f70d72043c36183e509820ca2166c0f70d860f9426086b91aa6043c1668a390653190c3608a548617050c52b42cd9a7e295a07ccd4301f20194504424f8ffa318a103c0b505622d0c42a8c1e813b027462a41d38afe27920e1c74916c506be35f8a70821f03dc35c8a5901ee1ae43578a5b1aa63a9c7038755021e06bc30086c3182a070c43a896283871ae43578a5b0d8a000c06884c514ae18bc51041c193de29e439a8b72835f06bc07b86b91406043c5238d531d4e1abc52d800313ae1d5435f86c30d821b143738d8714be0f942818a55137a1bec1a682f914421cd44f741af81ee1ae40878a471406134c6a98ea70d5e296c00189d71c0e1b1436089bd14aa1afc3618a5f0d6a0f941a68edf05f2206439a8abf13de008421e410f9aa6226c75340f794fe001e50f80071435032623580be807f02a40b485090b41001e6a98007007e) (q (ReplayFast.packedGroup 6 0x3a142108469135a028c02d86c105b21b140c984c488c309c406384a3014a009453e86b7135a028c2c082f51d7a15b46e7432386462dea063c6c1018e037c5388d8d166d031e06f84f9018e26b4362859083ff294c5228a250f7e2d0428140c781be031c53886df016d031e52980df09f225bc4fd81690a4229a427a8a0f09262ad425e80a514fa031c522827109ce29c436289c908c207fc4f1882b0b02365c2b2850289cf29f436280a50c06037c27a84f9008e0b646908a53097a124c55a8a0f0a4225bc4fd816914d2031c522827109ce2724442846113c6365c17a88f515ed1646534896f139212f4529849309ce13d455a8a0f0cc6209c3f5877913f614840b486b70f2229f44f1802514e2140c2b2859114491de665986b714fa3634538466387aa198a3bac8ff116a1dd2153c2a716e11da6392830f8d7e252a175c75f182d09c6040876901bd064e0408025014a13d40108d7f13f6294c1388a7d0c0627243618a3505d625bc26580b5055a11840b489e30b0226b4187833b1942306c25283bd021a064c74b81f3034600e43e88298898b180c26280471a411da652f8545080d1ae6214876f0d711d9e195800d1c091d563cb80bf0a3d0d7e009835e8ea71514381474b8cc218740fe8dce8d4f2694123857315a51a7e27d81f88d1b28fc2b48a4c892f25a44fa89c307de28ba1fec3fd01d1029652f8d330d821b0c59b80a501bd0d860508b9b094a0f0467a40f985b6052c24b80a1164e2e6a052c36109ea1b140528a6901f200940018e4700120c1473d416592de28d44e489fb14a628943538165000629f2052ca71014a2cda1b0c68d12de283c361898f0d8229a42f086c506c11a3636280df0b0637a231ec4a3093e027c2cccaa31ae914866bf80251c8d140e5298a771c8e21fa234c02519450d8651a84cf146a272405a83d5035a12c207cc0f90eae2cda07cca71194a26b407c8b3684f313ec16a8bb918da0c5413c892508320c041f481771112333400a853b072d0d7e30e862108ca10aa129c2530ce50c36359898284a3140c34342258a42052a0a3c6250c7a19144d28055045e0894118828d028e0bf41f0814f06020944457806f011a1e7c0884147840a264c28e807f061a051c09985250faa1acc5c78ea314aa16644c140e585fa0d841af801481c7037c3a584fb0c021d84377848b01ca12940718cb681cb1d8430086c30d821d2c27d86ef09161afc1de83c108d2038407180e50b1a36942da868d00e601bc2ca468d8d3e2a942158b190cea1a3410f862088d332a403984690d3d1d2e24587610c0213ec02286c10d86254a119c54f0eae0f6c69e8cb10465104e2a787571a7a104c504873d8892325a39bc0b3015e1dd20b2c96f09960592125c56704951c5605580f1012115e638a87fb0af106be0d786c11c211cd61378a3f149a28bc4d389c31ac60a7a032cbc100ca08ac0a447179b6e1fca318c0b50c1f133c2aa44638c1e299a085c10b1882148c29384630029042e0858abc8923159c2b584908c5720dc24a462987aa133c60342f59d760bd421086310a86149c013810c854b265438389a70e660a921bbca5d0e4a2962152c9951346264415283768b5b016c6aa85ad0882127a2fac6b30c4d177659f8503908e22fa27ec76109e21bba239c2d70a05116e1658b9a881f0f2c71043d98d8a09ec3018582879b00946fe438f96a214da1aec6470b610c660cb828c81d71d6c075407f8d8201fa01bc6490e6600da13dc4f91261031e298856716aa1efa03fc6bf00fd02de29a80c71a8501fe4eb831913c627644ee8e630c92278405b89d30d8a387c5bd875713aa026c4e589d9135e01fc39a86c309fa255205bce6313c2387c13d89e31cc6278405b84bd06ba27544e583d913b217d4435881713ba192436286c3135e01fc4e8838f053e25521aece1f0a9e1d5c63e849f0e021bf409782311b3102de4f189d91cc627844ee8649016e27541e689cb07b20d7436286c3135e274471385b086bb2764362835d00fd0f364eb8143079a116a1edc7570a9e13c424f87010f621bf21e6c7571cfd02de73189e11c3e02dc13dc7590e2d02de4f1856913b2277432487310e1621ac5a789cb016e255436189d10ce21b144d740b793ae27744ec8e6313c2278c2b486490e621c2c4358b4b10da2e3c437882d079a14cc4e585cf0c52205c445891911a609ec4ba807f1df6098c0d581a70da218ac34389d118161e5409f83d7016d0f364e589d913c619242e787310c52222c48c88d30b3a166c0b4816702c211cc4aa8caf04f61a0c4ba862b0356302a18cc02506310e3e3d586bf04f727644e589e307b21cd44e9835d13aa00942fa886b1696277432489d7071e2c541e681a30d860d7417189d90bba010c2808607081e1da4039827a86bb272c4ec81e513ba1afc4f183d90c92398c4f086c50eae0d7436183db10d62d2c2ee473582960adc39a8e2f066b13e420582e30106145c2a2860b16463a145518481066a0f2c11481f3008631d239ac09b0f550ade262814a806f0adc01b45f58ad217d238dc12f15451c5e60b89da88fb1a0c34285ef08f91c561a58bc887b30dc41ec8d410e6600944ee4711898e1e2237dc7491a950bae6a28b2885530bac15446eb8e0e357a1fdc4cb07f50f9639983e4849f1cd412746b981023142357c08116d1) (ReplayFast.packedGroup 6 0x77436189a5014a04b4263808f01ee061c0a584f9040a120c05a852504ea1eac1a6894107aa2b7a13ac6c30d82023c35f827500b210846a68d970d5e1d5447c846708922b242538a99011909d635f86c30d8219541ab8359002a233421388c2830f1afc052856b0d861b0404780f70d8a14ac2a181870a6e01fc6af8d070ca9061e435886f102e20b45a48a630c5209ba0a5c0830d861b0404786bf093e0e8c63a88c281071b0c360808f004a020c2a283230dbe182c63a86af0a4e18dc1a240f78d7e029436186c50d8231940c389c7004a270c324827500fe03dc047809b0106041c2a2832302962f3c36f88710c163a143c383ad056e0a74460873a856f01fc04d851b029600944c882b9066a0c1a07bc6bf014a1b140c389c7004a270c07b85a70e620f744dd40f78d8a26f41dc86c5030e271c15b89bb01ee270215bc6c5030e271c01286c3136e1afc05289b90ae61b0413a8bbd10d6205c63285970f7e26cc184899101be0a763628187138e009463286c30013002427a8331192e2f04581400989ea002213ac6c5030e271c001832884770c9411d80c684ab161c02d41878d8a0952010c4d700420b7c13a866109ea061a128c4a7094613d463a424d80262ec2076c0ed0d7905be0f28d4501c503b602480ed0799055629d808e81db05bc3b084ff05b63b8c076869102aa16d2112c4bd0986341446a4173921a17cc4c1414f9aaa187c6ab414b937626c43a48741138600944e3414199ba29a2072ca8114e629944c58a7b138a19240d6834d1aa101f618a8242805f17bc59a402d8642116a014c029029d00ae3a88546805300a436088f28053053c01486c311c500a601489070d7e23fc0a5802c805300b4014814b11fd00a6017802911ce00ac2b984b510322afc07288fb004a0502016c02911ce00b4015802f00fa23fc0b98835096905ce2b986bf014900a6014814f80fa23fa0a5c5d111dd00a62de8029020e050648186b311dd041e0a584f10eae089204bc761029614ec2c684f10916329c1cb8129049a3272014c5bd02960204483802911d615ac04b8819103a205c55f87d910d623dc07288fb004a240c0838727118a2c44265833b02821b1446741418102241c016802b005e2f9414e88cb05ea01fa083c4f90d8a233c498880f11ad0396016802f0b8d025e040890711d615ac015802f096900a603e88ff11de00a447d80250d66240a014c02f005a173447785c510761e6c04b88cb00fa23fc015802911d61afc48386b3120603dc04180e4805300bc01685cd0b8a20ec3cd8785012e232c03e88ff0b7a00ac0148b25096a132c2b388c511ce0b6c2bf40fd8e621c2a072c8e70ae612d2014c8db098e00a204bc6bb11dd01f635688ee80f70d9417f82fd01fa2a8c10183390e0501de1058203020e03f420f805a80c301bc03880e5029d017e3ae805d982e037a027c07f009e21ac5a786b70281013e54d839b0e15013640484168097012c28189468097111c128894300ee243c06f804b1256026c04185450646013448582b70a2e13e419a8d770dee2c8c31e8ec5012d0136187892704a2250c025892b01be020c1918757125e026c48d889509061602025c2511286009449f805d00be0134030804b009e111c45484fb129601ec2e7893280f70c3c493817300ba017c02680610096013c22388a900f601f42c8430f84a21b0c4a1417380ba017c02680610096013c1288943061e251c012893f0aa6246c27d894b0e6205ca27dc2510d7e250a187c251128613ec4978727061d13ee128894300ee243c2b0891b0ed224fc30182df09fa037a244c54d091111a6080805a88c3028449e81991b49101e195827684a31ab44994077926601dc20341738b2624ba03bc0df00ba017c02680610096013c281894700ee24bc2c98503128e01dc4978757088e13c4112892b00ba017c02680610096013c4548025127e1afc4a586490bb601ec03e891b0aa6094423040778a06251c012893f00ee166444a407789f6247c23484fb123e017402f804d00c2012c02784471152140c4a38025127e176c361892702e601da27dc30f09f624bc2818947004a24fc2ccc73100ba017c02680610096013c22388a90a06251c012893f0c92176c63f884916962d5c2c044fb89f6118435f894b0a06251c3ab8447044a24ac02e805f009a0184025804f1152009449f86490bb601ec03e82510e66246c2c9c1430f25164632482508a070134027805d00be018402585028b031b1448a456d877a127a2b0c729061d154e399830e8a071acc6e544e78cb61872223c447126511a626384618d86249a223c6c1080f1ab44a14191847206421adc0c1012109c616887a683ff13bc582416580b6355458140c7820a042a052c0df14be34cc0528a71018e282459b40c7814a32944d68b370eae153c66c40a58d82297c3618a6901be05945388a77018e02940e485cf080e0d6c6c68a0f03fe09c43058c750a3e149c74288f9020a2b242cc810c83ff28d41ea8a7714a611ec26389fb120e252c5228a2503fe1efc5bb816102d22064326864b0f1d059606f816514e1064e25285530b2505960c981650326118401280a5018e29f417184a3094a111c2b085530d6e0a244d64461804a29f40b280a110bd05960128a7d10be029406380210d861b140b24193814a031c13884a308c2))) (q (q (ReplayFast.packedGroup 6 0x5dc750816c82ef011435f80e10a3a1b0405286c50d86009c3538d5f10d62d3c29289a501ee05b42a684f10d8a118416d858306c22b2a0b6c671040905566aa85b300b503862788c7d0eae104c2a786fd0e021c6c1194045808a0f6c736409f940a28ac51d8965016a133c2d8404589e21d943778045013e07242e683db0d7e0294360860d06ee1afc1ed80270d821b0c05286a701ee0db40d680e102aa1acc23141559cb2170a070c0f707b61afc0e48765014a0d3403f82790be9027e02284f10eca1bbc07086bf014a0f6c04f83db0d861afc07b81ad014a009c35385cd1a9d038636083db15bd01161ed8045011f0c344c6404589e21d9437785cd0d7e009c1ed80a50d861b046fa80450bce1a9c73386bf014a0f6c047809f8c923a8a047c6bf014a13c43b28df507b61bbc09686c3134a1734641870a808b1afc05286c1025a1b0c4d280270c9e0db42b98ea30e4a1924671896d08c237f2013c6bf014a1b0c360808f004e1c842608323013e13c4022851d01c205b46fa82df02aa1bba0b6c9890e4a26320aac0270e421b0c360808f09820c8c35f809f008a14740aa882f09e2388420786e5074631d422486450ce63a14118824281c3130404f80450d820724070860d0982027c02280270e421b0c360808f06461afc0e480e102aa14740b684f103f210ca070c6c10d86023c0138721013e130402283230d7e147405280e10d3e3a0a070c6bf0d821b0c04780270e42027c0aa84c1008a0c8c28e81c902da07fc2788e21081e191402a80e11bf905b62788e21081205dc30684010b6d027e01387210d861b0404784c106461afc05281a10a42008413a809f09f20b8413d8d45081601245498bf90e960f2c00a849f02da3bc41d08d6884eb26343938980813f1b04361808f004e1c8426083230d7e068429080a5013e1c9c4b08275140213d467c8a4705aa150213ac0f70d86289c36085191491027e35f80270e421b0c360808f09820c8c07b8a67146637e44b681ad013e28342f0862910322afc335409f8d82009c39086c3011e130419186bf03421b1427a809f0c4d012e025877484ab012c60840298052012c39b4251809612e20e1c0290385043e014810e800300a40258000849b012c01486588063012c0148030847b012c58b401d8096007211dc04b00520e7a00cc04b003108a6014804b0df5089e014804b195d0796014804b08fd03ce014804b01e50716014804b0cad06760258310804700a4011418b809600a411e416f8052012c1a8416b805205aa0a3c029181504ce014804b1529043602580290f39042e014804b0ef9018e014804b00c5041e025879880a3012c02840f980961dda076c04b0ee5025e0258c30809f012c54b4027804e1b0402781071c19009e360804f020e025c6fe86c30d82023c2788e210aa20b6401384491db631ea013c2d90d861b0404784f10aa201140aa882f0b1a041c35f840f004e1abc0fc8069084206542478cf704a60cda04bc04f008a1b043618155105e023c2788e210b1a041c35f80970aa23a7c07080270d5e01a4210805b032e094c61e40e18d7e1b0c36286c10892016c118822f050e0a8c37082d5028e11bc64e4097809e1b040838dfc808b1b0c360808f09e201140f2860309fa025c16c8432808b1b0c360808f09e23884022840b02de03b421c40458d861b040478e2102aa20bc65484f1008a03842198c750aa21e5c04dc6bd17fd013e07b86c10d861afc052808f009e026c08580f909ea1304086814b03ba149409989a48297151475b812f8a522c8a085c09b0d861b04047804f09ea043426080f70d7e0294362810b1bfa0094097807f07be0cd41c6886b169e0aa2099c4830409042e04d86c30d82023c02784f5021a130435f80a50d8a0f34085812f07be0e34152807f0d8a1b044358b4f1cd61aec600412f8d861b04047823b04a9042e69586b71cf1026e085809b1bf9042e36186c1011e013c27a810d00da042a086c5431605042e35f80a501361b04361808f009e13d416a8cf9134a07742b580f9040a1304362810d00fe042c4568a5d0cd229d2085c0f70d7e0294085886b169e04cc158830c821b1b0c360808f09ea0b5467c809b062a2ee413a8419124a35a424e8301045e065c35c810c82171afc052856b0d861b14360838d177a227c19d8bb90c8e249431f40ef93da12444f4409f81f2110c16a8cf8810725cc53085d9140d013e36186c1011e1b14041814b056e042c32f83ed009e0164319848d013e1d5423686211986206c0c58223043e04bc0248dfd01de0a341e188b300d104be30186a90dc207aa04fc2b70216186463a84290296197c0278059091a18cc33080830d861b04047809f094a37f436186c1011e1b140348197031a071416c84c4813f1b7c37186e70d52089c1148e28809f052c15b810b0d7a191c04186c30d82023c07b86bf014a1b146b48797084231d430c825100b60bdc0ce809f1bae159403f804f11fa266c4cb89a3030e21aa085c2b702961b0c360808f021604bc6b482b90eaa147c30d8451049a2e7215cc2b7029604bc6e786c30d82023c0418c750c4504be31988af0c3a316c10f86a50dba1a8a085c6c30d82023c2c482e51192373c0828527021604bc12842b78106383214ec9e5090625620c3cb4b102e18a468189628297130404186c10d7e) (ReplayFast.packedGroup 6 0xb0438b837e801f1ab470780df0e060cac4f78333060a1bf43908eb70fca275c36a80f1001e004403484a3094e12f41e080cf07121fd427586cb137a049c15780ed85de310c36d409f8d5a105406f85c9013e023c04085450ea6147c37e8527060a159439080f11c1e297c3f2832b019f275c4f78a7905de1e9463140c586862e8a04fc5c90d5a027c51c86ad17661ab4062863514ad03163568a5901be383c76e808114be229420a85450a4e03c428f85650d621aac36a80c5148e1db41b880cf045e016c1a2866f0232041425e877113ae26f41a688fd10d221bc3dd882d05e60bbc10c83130fce041c23c84350b35033e2a28767014633a2062c0df1dba151428f86d50b52052c6fd409f81be1c840478edd1c1d023e3568a38811b06bc536404d832a09c2022c96309a228a2013c0030ed500965278a3117b2159c0408a408013059c0b087b301d9000e00180df1bfa002427c8003008a009c02640098d8a011435f80090d86000c22180250d8a011435f80090d86000c1e48442804b009435f80f7008a002405286b300fb27bc2418a46809b32e405081931d410096361802480131b0c004802580062692010c649161e30d2004c003001209fc6fe40098012000c0138a430d6628e2004c003008a03dc35f80a50d820024010802508c6037c0268c37053e09bc03e864909f22592026c04500061afc0d080270d86289405286c50d82205440b87dd10d62ef408483151af5009602280030d7e00840d082d5004e1b0c51280f7014a1b04385886b102e00945338a51128a0a7c506896d0a02013406f40258d7e009c00180a5008a00840d086c3144a1c2c435881701ee009425e80df00fa0a7c0ee407d80060b541e4804d9a0a3a34050855b1595009635f802700060294022802103421b0c512870b10d6205c01280df1972028427c8af91d4100de028804c804b03dc35f86c3004e01145128b430791008616a8021070e33e2010c0250d7e1b0c0138045144a1b0400180a5006e1c9c5338a0d128a206455f80f714de008413a85e1035a19aa010c6c1008a008406f403780061afc3618027008a289407b80a50d822944500803710322afc525807d0042095c77e407d94920f5469b8274806f280403e8a48804b1afc01386c3008a289407b80a50d8200945248a01006e1c2c435881700fb18a40ef83d912c100de3b182d50d7e009c3618045144a03dc05286c50d82191c5258037102e21ac34d870f062a0b944d5833b08320bfc1ce81290cde023420f8bfe806f2804524862903be25840108582804b1d8c16a86bf004e000c3618045144a03dc05286c50d8200945338a050a62131c03e8037105221a42ce8b110282056c57d40378c8e1b040018a67006e298203ec07d013d009635f80270d86011451280f7014a0094385886b102e251414f895900fb0f6406f40258ec60b5435f802700061b0c0228a2501ee02943238025141a281c2988037102a20a4434829f0a6e2c444ac807f06763a3418a839d1852332201bc5310d7e009c3618045144a1f7428784150aba2ffa012c76305aa1afc01386c3008a289407b80a5128a0be440a833b069a1f7403f8a9d00fa1e9c18a80f102420bf428a81890442083c20a8bfe801334ac001c0df0d8a009404786bf0d86009c0228a25014a1b0429086eb10d62d3c01b8003019e031400480e38afa289a062c69d145500264358817018a00945a7800300fe1b1436180cf092e21c43c3886d171e2d2c35f80450a42009c51280f7014a002432480e30bb22cd40aa8af30c4a257438182ad060a30ca0b6c285050207ca0aac86f105a21ac2958187025b02a44ae40e3853a27fa067c4f905b63a8465c86f9019d002601280450d861b1400440c5804e03dc36186c113d227ac4f887bf053e27944ab84f5018a0b6c0674037811e1afc05280f7006e0d1c071840c806f011401b899f0d76291a01bc08f006e2654071c6bb13dd00de3608e6b0d7e029407b808f01c61b1401286c3004e011451286c10a421bac4358b4f0ce21cd440b8945025a13d401b82a5133a25444d082e30086181c3158d4910ad00de27a86c50d86009c022873501ee1afc05286c10d7624d401b82fb03460b8c0218607191e215a096ca030d7638d2071c6c3033d03865e08702811f037c6c68e950eb236340128e7e808b011406f403794aa27bc4c18037134101160228761004a009c07b86bf014a1b0c36286c101c206d40bb808f14ce28ac51d8965016a04b407189f11ade2814394860e825b1b0402280e102ee023c4c280f70ec206d44b282b10d8628ac05a8027147613c435f80a503f205543008419140a024c267803b1916163a047c04501c205dc01284f102da07e4300812d008a03840bb816d011e13c40fc85cd0ec206d401286c3040a26920aac4f10aa201143b080270d7e1b0c6cd8327091216b40aa817107261a642ca420581ee08141ea81ad016a133c258408f808a03840bb8025011d05de30182d909f905b6022876101c206d4012802701ee1afc05286c301c605b44bb897d12fe26344bc894f068e1ca4318416d808a038c3b080e1036a03dc361816d1452258c28c8a0282db1b0402280e30d8a1d8407081b5004a1b0c359829a81c30f34022c0e11bfa011435f80e10a3a1b0405286c50d86009c3538d5f10d62d3c07b8525134a)) (q (ReplayFast.packedGroup 6 0x2f0410a85570a56383c04f85070daa010452c8141029605d452f8177014233fc5858771140613ac4c189bd056604a20bbc6ad148e29643a188a51c1e1b5406f896311c2043e087806d1306152c598410f90a2216c56b882d0822054c087417581be05c635683f314ad052e2a7814a8283010406f80050a9e05020a5c6c90d69050636a81070d920e22094c74316c2136c5b641078d5a383c36a80df0e0e1db40b840418d5a037c002854f148e383c2ab8c97178214ac04f8507082a36fc52f86b50e5a112c4f78a57005e275c631886b10de2d3c416800f01be02844eb86d11c4a0a346008221158e2952007c00f148d00be3568a470e5a00bc6838bdc805f1ab45238e0f01be21a443787dd105a1444078831d0142003e4b188e116b1001604f850701be003c002804115d21ab4707877b0656037c6e18107005e0c2c470410799be1ad2017c6ad06161ab470780df005e26f40a08770805f1ab4707877b14be296439580df1b86258c36a82b5005e1c3c2eb886b14aa2bf40a5402f8d5a383c06f8dc312c60ad4523877b14be296439586250daa0cec1a689d70f8e0c5c1a284e5140613ac36d8859171e00bc21186cd14a9033e3668a808153086c0ce404180821ab4002800f1766383c35689ef019e02a406f86d50ca61db42718551025102a670780df1b7e1ab470780df1b86258c16086d514b21d140678c971a26291c0b480a909ca280c2758b910f02002a067c6ad14b21d1406f8e0f08923abc0674041800a1b4402040a98d5a383c08380de8083027c28686ad13de001400780411c1e027c28386ad0e0202a43a6889b0d6902a638087210d5a027c2848e0f01be001400780a909ca041e0a084a281531ab452c8e0f01be370c4b182c10daa280c2758b9110b620b40548a47028232ea020c6ad1c1e037c6e1896313de0b0435886d5060a22c41908c9714b2275c0938c990e8a0bbc50184eb1b761f7a002ce0f013e141c35686d501be00141238c1507121d3c0b840058d5a28a40078e0f013e141c36a80df000a0c84380872100821d7c574877b1c02291c26a8a5914be258c08389bd056a02d414f85b10f36108c42d8a5502971b6c085c1bd0a95041e190831f0ee236d41aa8277154633340e88d008083001470783210e021c843568a29001e189404f86d501be27bc0858a59020e0e246898a4709aa052c0ba896300821b2c4de404182d20abc05a829f07f620743cd847b0f461f6442d80db03160a646b2878b039a01020bac32101d9041e08586ad13de383c19087010e4203b43568a290daa258c0228b7d137a05d4385886b15fa041c6b241758e0e108c3678a5482171ab45d940059c1e1ab436a80df02160e243bd89ef000a1c843a28d9314b100163568e0f01be00140b8c0b714ad00163568e0f0daa042c1c4877b001e189406f86f70e9e1d3452384d502e2050400241718d5a27bc5148e0f01be205c57e81711da6258c05382c1021105c636a8a0309d62c4c36d8a55055e1b3c4de40058d5a28a452c814b13de275c4528e0f013e1b5406f87ef104620ac4248c6102ea10c423d8a0302ee05c4428877f113200141608169044e061a0bbc6ad08f6280c4f788a51c1e19f40bb8963058205a40c3c38303860e120bbced301bd05d652c88a50b361684297815b02d205844b182270d1213ac422854a82e31ab44eb809f10463184424882b0fbe28a452c814b13de229470786d502e210c40ba86831502152c3678e25014d05d633f82270db60d0407a837505dd05c62cd85a10d0a14bc0b7c161044d052e35689ef1c1e037c22a8453089e12b440c8817171e20ac01786850b42280c06b815b02d221144b1410b8d5a275c514800f0c4a2294707814b14ae350c3178aa30e421bdc52c815510d621b43e28817171e05bc0b8810b08aa114c22784ad0dae1a020b8c6ad1452383c06f83a9095a12d41468289097a1b6436b84d5008a02ac0c782d702ea050c4c180d7007207520b7c6ad1c1e003c0a58a571a861c840aa886f105a21a43ee86f7154628a404f80df086a1ef4078813502b60f8c52385ab0aa105564eb870f11fa29e43b889bc8217046404f8417101220143f18051101605bc1a9886910da21bc3dd8b8f105a042c179821905dd042e07880f50a1604d4085815b0ca2096c1f1847c82971ab470780df0283028c094caa314ad03b606f80a11da6129c1468e25176208bc009819a801f383c3f2809f0a0e1ab436a80df0dfa1c0c75b8721060a0cac4f7800f0a1214340948dc31932258c50184e1058203b452386b50fea29642758b6d015103b635689d71c1e1b5406f8d811136297c2758a7901d904a606f8247182a36041c4400f8d5a383c381832b0fca1b54007812714f21b2c1c4412189ee12a2084c6d515fa1b6c083c6cf1501033e52c8a470daa370c4b188e102d20b0464c8a0309d62db4005400f8d5a383c381832b13de0c1437e87210fca275c20a800f14be318c43487bb05da07d43108a56801f027c283800f0d5a383c381832b13de0c1437e87211d6e1f944eb874f0fea291c3568a591c1e1b5420a80df019e0efc1e08a0309d6136c07b89630142041c36d82a3057e0abc1458983137a06541ad4107813e214c42d87bb105a0bbc2858b6081ef05a4160888d1721033e70786ad01be127c253844d097a0284237896302d2) (ReplayFast.packedGroup 6 0x4bc3388a0b099a2ec43eb803b094e1ebc06c414f8656337a0a4c00512d628c420a80df149e043c46a87311686081c40b89df10d626ac5364017800600143b581b90026000c36789c50d9a28c43638a7b01be38e40ca893d12d6005c0238ae1025f000c06f8a7b138a38e44fb8483149e153c0ff8eb70153053c31b8a6c80eb226c5748a4f090627da00bc0df032a24f44b5818d03de07b400b82d1178227dc03a8d8709061d6c527405f800629b2000c0050002000c71c4001804e001406f800314b602a4518800114f602046df8a4114e613ac54088e90a961794015805f0d9e271476981071a2613bc3a78c970666158a083c005146225ac05a89f7055a293c01284a111aa05a414f83fb103a113c3d187d903162d4a02fc9f701be14ac2ab854f192e293c25086cf021a2714125896a8003009c0018005015228c452d88b5082a037c383805f13ee00044c5854b0baa17b45398a6514160474097852b0a8a2f042a78a41042a293c3978025029205544ef8c6310d221bc43887dd105a1e1c6308107151a25aa083c25d020d05560028a41192e10540aa80f10a221f74434880f02eb1b3c4e2415581be09a418e876f00d1052600280270006037c097854f0002152c5398559163a151420a8a5b131617b4505811d192e17545328a83124a139c536412f804e037c20a8005000600042a58a7314b6262c2f68a0b023a325c2ea8a650b9a04bc38180df0c762c74051828d00ce1a2c06f85cb07f2128a097c0030a9629cc06f870303e22c7208ec5570c720f042434001800a009c001805f0152105406f812f060a0c8464b833313be10bc2ab81470002047427583c109de121464e86f70899047644d8026800300144b589f706861c1c51888b5149e1cbc01288d502d22c442bc886b10d221bc40b87bb105a12b4177859d0752142c08e8000828f037c05089f70686155c3838a310b4608942538a4f0e5e00941df8b1110d621a449e88170f760654257871505dd04be00280270006017c4fb80a91462296c06f812f02160014518802712d6038450584cd0ba6299436789c509062df4527857316fe2902070c005082a037c07084ef149e120c4e282c905e20a245e080a309362c74243805a81c3037c0a081f7149e120c4e282c905e203820a0c0df0c762c745e08574825f000c4fb870701be13ac5408daf0d9e27146f8810d12d6120c3388a4f169e153c277886b0e060d4c536812f1481043606f810b8142389202fc027000600140548a31082a037c19580bb02162904086805f0a6a050c5398a810e42152c3678033037a27144b588d50c3602d41ae410b8656000c06f8753163e29cc0858a80821b037c0018507021a152c5748a72823f2c743828bc104e60522086c0df000602ec3838a31006625ac08687210eba1d7c540808d11aa1b3c16e80b51389043600180df0a8e2ba454040bb95d213aa054c005004e000c52d80df017629cc6df8389021a282c2f685d31316299408d802701be2c2c002896b141636fc45a827f0de21054390875b0eba293c08788ed13ee05a436789c51be20ab43e1886b10de21c45a7882d0f0e02c414a859d0f1a10dc1c1837f046e047c099825101510436013800301be001405d8a731b7e0e2452d810d131617543668a64821b037c2728027000a29cc6df841503922c2c4b586cd14ca226c527810f0da2364c57489c51be21c8406789f7055a1f0c051816910d621c458e8b4f0f0e02c414a838306fe16fc0d9821b060a099c38187cd0a5604342278da2823702dc536410f949e15942b48b3d14810426083811b06fd033e06f84a317821be40cc828c8177000c33b80ce80fb01f44de404b852a0a5c0d281a9017202ec025410782d22f342ce8431089e137407c81e4813f2e7c5a88af4800b1aac356800514b9014611f8584808311ec2f7886d10de2e3c4168681043a2d8423a862d0a66014441f40378ad2395a017c0df0ea2200c37f855715a9003e22a845316ed001604f85070d5a1b5406f8e0f114a001429585571782153c64b8215148e01045148c1509aa043c4f78747001e02840178a59006e208c4158511197a0f8c1d7859b01e2280c0ad8167028e211422d89830a96136418e89bd03521b6c0938aaa806f1ab40178a59001e037c002854f148e043c4f787470082135404f8507182a28a47078557192e14ac36a8afd006e1f744148cbd07c6280c0ad884508b6152c26c86da806f00dc356804101be00142a7809f0a0e30545a78e0f001e02840878bc10aae325c2ac852b082a1444078831d13ae295c551813d1c4a116c25b40378d5a037c002854f005e043c0838a5e805f383c06f800f01421ab4002854f148e043c4f787470082135404f8507182a28a45e082150aae14ac4528dbf14be295c01789d702aa093c43588690862113c40b87dd095a31841d48036801f1ab406f80050a9e291c08789ef0e8e010426a809f0a0e30545148e0f0aae325c2958963001e0b04125882b1052209c4de87dd15ae04246df8a5f19ce199c4eb410f81be00142a786ad0082135404f8507182a28a45238bc1042a383c2ab8c970a56229436a844b14b21d0c0a0896302ea043c52f417592c6291c3a186d50ea22b3c115822f0292101c15182d1137a152c5a2829e8283037c0028e0f0aae325c70040418d5a037c002854f148e)))) (q (q (q (ReplayFast.packedGroup 6 0x1dac44d800514f6005c532841501be3adc3f2811d13be0d0c705401f800a262c3b5801d1482005c53280df138a06b403a8bc1003e29cc6df889b15d229ec527804b13ee170404f401f81be1dac03a8bc1000a005c532898b138a06b420a808514f61dec4fb808d0c8e29b405b861b0e9e1bdc551804b0146007a046c263000a271452d876b002e29940008b570f8220f45a585b90fb2212448889370e4209ac4ef4085800a005c53281ad14b6192458a883d157e1f644368085109627da042c76b000a105406f814f15e2043c0d24075800a27144c58a5b0ed60074520801714ca037c0468a4f018a03b44fb8ae914e601d455f886d01fa021453d40fd800a03ee0da80de81db001400b8a650ed6296c4e2808d149e06b400e8a4101be0aac04f8a7b1b7e29cc03a883d0f921f640e78937031e014c4ef4075800a005c5328001082a01d2062c005002e29943b58a5b131627140468a4f00b2000420a80df014225ac15880c514f636fc53980ed13ee0ba407d883d00e903ee53289c5035a1f243ec86a1126e063c67b89de81db037c3b5800503690316002801714ca06b400e8a410002105406f856900ea027c55f89f710da2ba4539864901f9023606f854f1136053c5ad8a7313ee39bc53d407596ae191c4578a6c8097000400280df1da6341450584bd09d228c401280cc805703ec5bc401f85d20a2200ec76b000a037c20a85451c7200743f28cad0325007606f80051c723b7439084150a8a147c2b2852701e2020453d89df003a1c0c182832b13ee0314631401d81be151420a8891094e0ecc0028e391dba147c0d485a9149e277c3908a5b0d76159429380f1010229ec00b8a65116a000431286f7033e18bc0068a730eda046432487710e162714072886b10d221b41a681a1039220cc5a587bb171e0bbc21885bb03621a0c10d801c802f00140018e3900061b3406f801f002e12643b580051462012c4b586c70d9e023453d89c500ea29cc0c3832b029e1c0c0a481bd1315005e367876b000a28c4025896b003e005c06f802b0bfe17e4282854f029e03b42538187192e11246c0402b8ed6012c00f8017025e00ac282889b0c2100ae0028a31009625ac4e2876b003e12f400b80df0bee100c2778a73094e33ac527852b178200ac37c8a4102be2fac144838b13ed04be3b5801f002e037c6c98d910c22100c09784a68097007c06f84f90ed6007c06f84f3000a13e4274802509ee12f400b804b02aa051c0bac32b037a1c0a0a3c017000a007c25e80df09f213a427b84f3004a012c0aa85f90d8e29ec3b686530e020c14190814713bd05565058a3101be262c3088dbf1b261a5436781548097037c05080050a56155c5e08c9701b6262c3088dbf15d229ec39789f70096116c4e2404b868e012a06dc2d71995007e01380df003e34145e080a11a2a05dc046401f8006001400f86cd1461007e002800312d6009c00b80df0956007c46a84cd0a9e226c0a785ff14e627dc4c582bd04c61b3c4e280db13be0cf41f78b4f0fde05d41828c9706660df42428721193905d600180ed004d036e19080ec803f1b3c01381b9064212ac002800312d6037c4e2801f0a5615145e0854f1482293c012829f102a1f7428880f104d2023200fc0050006271401381b9064205d4255896b14b6005c3f28ecb0c4a007c0a781bd004a262c5a182b1103a1f6455c833b14da340454e83170c6a2494337873e803f1c043908005138a25ac0c3800512d627dc1568a730956000406f84930102344c5208a4f004a0a7c0b48815103a0fec41887a30fb2113c23d80db03160a6408381cb0ff2007c2dd41b989560014001896b082a009c06f89df0352290436789c5005606e44fb8b950aca00942b9889b14f62d6c3a7864083732bc43bd81c0805700144e289df095625ac06f854f004a2e544fb81b91316151c01581c18e4219920dcc4ab000a037c2a78025172a27dc1038a7b036b0fcc53641af80d2128a0d4c0df0a8a3a120bac005000625ac05a8174834b1c8438541a18e622f1a0cfc00514d903b600280df0a9e226c6b98d13029e061c4b540d98c6a29b200bc003002e1daa025c2ab000a282c5188a4f004a11dc407844f10d62d3c40b804a802f005c046c00500061b3c4e286cd14621b1c53d841501be38e406c85570a8a2f042a78c97149e02344fb848312d60284712812f051a24943108a6c811b293c52089c5146229ec06f8ae91c0229cc4b588d50e6202d4332855505ba0cec5ee808c81b300140018e390d9e27143668a310d8e29ec06f80d901da25ac03a8187037a1ba4674819d8146064e5518a6c830f00144e28a7b082a27dc6f88671169e21ac6d787c306a6159428f8a4081db037c05080ed0e7a129a06cc0051c72105475b87e500b2070200bc00500061b3c4e286cd14621b1c53d80df002e262c0138e3901b23644390818712d602d403a82b114e605242a7875f0e061f944fb830513be2b6c58088ba830f037c6c88005146229ec20a80a10b46043c0bb8ed3044a0554505417781be2f0437c831882ab037c6c88721138a29ec38187e5065624044fb8df110d60aac5a788170aee012e1e7804a81b300140018e390026037c06c80a1025e3b4c6d3412f81be07ec5e040d9800a000c71c8013138a28c453d80df12d602d403a82b114e605242a7814f13ee) (ReplayFast.packedGroup 6 0x5260018a64828f000c30441418006296a097c003150104b600188d5003a0aea08dc4a3094e13945d84119882a144a08ac0031b2a27143e989f6821b000c54589f6819b174c06640818102023a084c86513dd041e586870e81fb059c0b740f987aa14b2076c1890bc5039643487dd017503864f4829f12ad03662cd859d08f6074a067c61507c1031e235845f0b5d031620a850e8177000428740a599ea253203fc07f13bd02260528a7a80470d0c011837901f2085c1764009867a214c428885d0f762a9c3c38aa905da0bbc1bf837d042e022400440b38be20752056c2fd04062f02021c5590085023e001808f148102a62b681ae813f1dfc1e783d5108612cc325823c809f307c05880ad009d01de104820300ee005420d871f08d102761ab83e6812f2bac0d7401d806613dc00e8ed2810b26f400186ad138900be390873909421cbc06f802f010a248453640859782088c2ac8a6d0cba356a03ac7211b25018e756866c80bb018c3e74051871e307a025c12d13fd01064fa82af1385008660b804b00421bd455186350146010425383c5002601b4374404181461cfa010c04b00a60cac60b872100ba0fcc1758d8d15d21d4c381803f1782010411081fd080e071c03a88ed008e1a5c1c48021177a21ac57e8073180a1b6a010ca2500a2008203ac2d3051d01ce07289de80a330dc028868c8083012c57482eb07e60cac38185591782380403980750ee21d4c0298c170e42363430e86d30c8e0e24010c021003e293a010c8ed0a5601045398a0b14ca25ac52085690041010637886ad14b2052c51c88a51406010472e40758c3a188411a846502f6005454f824905060e62039c3f315d218743108e091a5d014e19583f305d6305c6c68ae900e6014c6f78bc104062f74166838b0262224a029cc17154618d460480a300da0e2c02989251a0101ce2a280c7001901766c680ba80a31924197404b9b1a38ea021c557178215146bb839104d100fe2ab8bc10a8a08041af402f8e422cac39c402b8032132400fc6ad148d007602182d7013a11ca00cc6ad1451005e039806f017d003e3a8805c800b320408a8e408003000c0028e39000a0074520801714ca22d420a80df0ed6003c00c8a731b7e226c6c98ae914f6293c39089f70ad2000408e8c97021a25ac07081691462139436880cf028227146f880a30e062e7c156805b0a5621a4438809f042a02143ee8787036604242884001800a007452080df0ed600645398dbf14f6226c527856915d227dc6c98721001e000418283210df21bdc4ef804b0686318c585886910de25ac47687bb105a05a4177850b0b39000606f800f02160004002801d1482037c3b5801914e636fc53d889b149e15a46c98721002e299450583d315d227dc007896b11da00ac4e2801f09d900ae06f82c9120a0a245e080a3163a1c0a00fcb4b169e00144fb816914f615a445a8001138a37c45cf82ad00a221bc43880b1105a1e1c099843702a60dfc1c1821b01f10066007876b000a007452080df00ea007c52780191b2200bc4fb802b12d600fc2958bc10df224144e2808d82be2ea201fc0050ed601d400c802f003e00ac33b801d01be1c0c75b87e5060a00fc5058c990d96204a01fc00500ea0074520801f149e005c532808d0ed6006401789f7005625ac26e803e8057037c3b580191b22001400f800f002e29940008415161628c401280651da6282c15d802a80cb02845e086f901b5006600f8075001e1dac06f801905a21dec3a8806480331894002801f149e02340078a5b0ed60074520801714ca000406f89f7012e028416b8b0b1aba28c40128bc11da6282c15d847b07aa1efc40c88170e222e3c41583f5076a2ccc00c85a0812f00143b580df012e15640c94097800a27dc04b83f1003e003c3b5801d1482037c05983c1192e02a4272819d094502a600286770392041c4e282c901520a22059c0df094e02a606f80a31546067a04bc00512d6007c5278075011a0074520801714ca282c476803f807e20ac40b87bf175100fe23d803e803f01d43b58005003e037a03ac08d0cee003c3b58005003a290400b8a650002037c53d8649012e153c03a89f701520fc4389860914620e9c2718b0b093e15444b5804701661c0c140828502da07bc12288a28167112464b805b0332241411589c503da0ab40d183e4815300143b5809701be153c20a8a0b09de02cc06c80c5077a02a2062c49f01bd02ce2a78eb707820cb204bc0050cee1dac06f80970eda046a04bc76b0656001400780df012e1c0c06c806c812f037c2ab806c80cb14e4032408d800a037c3b58721023501d606f854f029d007e3a7811a801f00144c5876b003a290406f801f0d9629ec3688a310ae6003c29585570a9e325c527845b12d6235403a89f70e5e05a42ce80859052209c3ee8ad719ce318c4ef40758da2037c3b5854f0aae325c22d88d5000a1b2c53d801d148228c42b9801714ca000420a8ae90ee20da4539849d00d2192469283b0801f001453d801d148228c42b98a5b0ed6005c53288b50002037c03a8ae90656053c5788e0114e60894390896b0c92003c16e8b770c5602cc05783a9012d01d60028a3114f61dac00e8a41002e299400080df13ee01d45398daf0c921c4c2ee8a0b0c4a364475b81ff0ed901d600289f70ed6226c3978c930097)) (q (ReplayFast.packedGroup 6 0x16e35689628083007400182a3192e116c14482870146016c0cc8062803b007439080b700bd007600182a3011602ac020836f0142116c1168c97178231a40af801d00ce0a8436786cb067635cc10581490112064c17c816e803b0104050800308b60dbc1168bc118d2057c1998c97005a034404580ab052209fc0e48ed3032a0b1425387db077e1ea40438091017a04dc089801c8083062400182a3029e0af40ce812d0082325c02d80a30511010615180030312053c15e819d025a2f040208289036a129c2518321089201fc07c8d810435010602b80d3000606240a782bd033a04b45e0804081a7000c0a7832100fe035406983c10d9603e206ac0571546017a069c32100fe120418280570546000c0c4814f057a067404586cf025a2f0406980d50d96022407c834303c2057c0aa8193004a2c444378871105a1e1c2d0838108de096422686fd030e18140f486a3037606dc2328069083e19d207cc18901120d0c07c813d02bd03e6044816f0006022c367814901aa03e400e408b8312000c0918115033a0af40a7836f0142116c27b822d192e2f0404541158246062400182a3025a2f0476986cb01121b440da815f0146055402d81a1022a07040c3811d014e017a0e0c70115860c8410741b58512129c1e08c968247000c365800302460646368815e827b1b44001412d86622412091c08903120a8c255801d022a06bc2d181ca822b155419d834300fe0c8417f8289050e048c0988041801a017a00ec4ab03120a8c0fc801d014602840a782bd033a010408a820f00be00340538c96822b028c0fc83211d8e07c4380819100b610fc1df85a503fd010605081f902da06d463a820f011e3b1c1a287e4803b07e425582a30512128c2538c9718ea112404781ff0dfa05442d480c90c36017a001c2a3022a02841038b0b003a168c118812d01b62f042538c7500ea08f40c4817b02be01fc001833d0082022411c8555029a023a020c23d000604541038b0b003a05bc0af85a30326062403a80a101b62f0425383b3025a08ec6df84af0082073440c8817171e20044158b8d027a052203ac0750381000e08a82070142036c5e084a70486325c1df80ab05460a2c0ca809101e20c1458585a3025a08ec118801d02f6064c0af816f00fe000c1498239011202046df8041039a0bbc12087e0848704541518b9a81b70cc406d413d82de11ec0408ce50b4214ac1bd84a70c4a017c63a813c848311ec3c2882d19ca1684295815b094e039c1d983f6847b2a24086423b804a03bc157839a84731c1c15181150462081c2d18b0b01420434544817b004a1f0c43487bb00fe08cc06d8bc10e021c0c0c3862f00bd08ce1828c9717a2155c07884a7077e0a2c0ca809084630c845cd422f803a028432d80b7199e01940814207840e2a1c0c4422783f2168c7698187036a3644224865280d70774195806b0e05058e0b182268457128c25385a9087607fa114c1dd03d70cac70040ff9c2a2b9c0fc81eb01fe2b54387870d162215940ff80a70452384207fce1501fe1c3a0dfc3bd0edd03fe57381f90aca15ac0ff81fb01fe08ac0fc800d0246040e63a84a681ff07e438181fb03fe3854115800d0c6e07bc0f2861301fe048c0818345002a129c08d83f908060e340df85ca845738546d082298d9a28b20f5c1f91c2a1c1c0c38b210dfa1c0411881ff03f62b0c77b41078a5607e42b48107186907a60f481eb0c0a011a0c8cd8900d101ae151806b17360674158814e80bb15c42b787090d0e087411c805d0321089605381fe820b041404741f183e21f92111c50f184616720c5c34d00fd03ce0b781930316057c0d783cf08ea03ca10dc6d102d903b61808c4101d9086603780ed00c108560a88112841f07fc463808e82af2e9c2168e7503f504965d3843b18ea055c0fd8eb707fe04945d7420b89ee2c0a07ac2ed05e6094407a81328413381402f418d84220632094c4db0e8e17bc36d885b105a002c0b081290a5611ec269808108ea21743c388510efe21645c787071b8a0f4411d8229049a090433c420789b205ec155819c8323064413241df8342077a00ec4610039004628380108223141c08841178a0e045a102c5070855044e28381128403141c2c5408f8a4e023a0ffc51f011d07ee291808e8207040c04740ff81fe023a082c105011d07e62a2808e83ef107404741f38a92023a0f8c53f011d07be213808e83cb10a404740a78842023a041c6770105011602280a683bf077c1dd40f78e8e03da0b2c57b02f505562778164825317bc094406187d20182014cad10051016602c831c825b04b40aa4077841601da022c04502810106020817683c3155c64c41df9b5a057a017c8e10281000e001802e83bb000c71d41d580061012012c0030049043e001810e81f7000c07d41d380060782039c00300e507460018224839f000c6d741cd800613aa0e5c0030999070e0018afe8383000c25041bd800624da0dcc0031be106d60018692800b000c00241b380060e220d8c00305cd06be00182ba835b000c6f741a9800632520d2c00311d9068600188d4833f000c174419d8006262a0c9c003149d062e00188b48313000c4fb418780061db20bdc003138905de0018a7282df000c505416d800614120afc0031461055600184c282a7000c4d4414f800625aa0a5c0030da5) (ReplayFast.packedGroup 6 0x1f4365807d1a2602a4381862f0002000c02d86c903a20214363812f0d5a1b6c4b18a29024e346c428407d8152003405187030c5e02dc008818709de31f2038c33b1a020f7a030c8bf0e1615a45134059811e2e9c0fd404f90d21f7435680bb0ad2291a025c5df1c2e1b6a023ca5313f6297c4b7898f00aa137a021ca2700aa077a01fc6ad0366258c03e8a288027083c0ab849e8023004c5e0803f00221b1c00080031b7e07342a786c9035e1b6c42c8abf0142036c22d80d4807f00443658043007e004a021c0110d961b24021401180262f041048637016e155c2ac81f90a9e000400181870022028422d80db02e600540238aad18ea206c48b404787be06bc36d801d90a22b5c05f81b2802b2f74101805900c202540888205003900461048013002200543688013002200fe0318bc0802b2f0431b854f02da129463a846d10360a32008c209002600443688013041200445e08637007e01a41d2854f034a02dc0c381f90a56000400180410d9a0f7c016885110b62b5c55387af105a006c00a808b15ce02642ce401587be294c4b089bb13aa09f45248459009d00465e08559016e153c0c38637007e01a400a80710786069433b81f90a560004001804700aa0044367802d07da214c1d887dd018900462a781f904022f042ac80b7030e00540c0804101960d9c0088158802b1af45ff8d5b084a07f400a4047834a294c50089ed144e258452385e91aca15cc2bc88510efe34640e240438002000c0098dbf039a153c0d286db10b620b44288aa7008e07e42958043018e038c06c8567009603ba021cdbf0ab22f040fc804306c604c403486c70362051c0e381ed043e0c0468083650221018e146819700c5022e2b481e680c70a340cc81d280ab159c2b48a34802702a4009805501521c0c31781cd0002000c0098d131b8606bc36d88510efe0204363801f0d5a015e5018a290f7e295202acd1300c5004e05487030c5e00340518057016e061c02a828d05120b2400986e880ab02a438180b70c5e061c2d1800d01460e9c02a80570002000c04584a3094e355c2d585a918ea0eac09a81ff019e02940a540cf839a072c36d885115ae045c037820d0bf6191c3568e5c814b02941b981d303b2078c06785ca81ab1ab421e40b193b603544358afd0161035663189f281a71b6c4288ad714e228b438e8352818f125c4ee40c190a22b5c53880bf95ce0d4c51340b18db61ab44b184e1140502a6702800080770f7c573856910d621a443781c30f5a2d3c3ee882d00361ab405d8963140626f408489d70a5e1e345da80b106fe0e0c1288237026500b61e386da8003000c0c4802d00be02dc0008321192e1be437b803b0d96325c05b86f900ce053c0f0815f064201fc1998331060a022404381550325021e1a18e5b1621019e050808680771b2c05b8089007603ac368806706de028427984a918ea206a033c15f02ee05bc0a786cf0292190c053820f045500ee03f80890686064c368815f02de1b3c17c81488003017c01d80010a9e13bc2a8800c800300b4365802d08b6053c0c4819302d2017c05b8089030e18bc381852b03f215a436881a10002088a01dc02d00be0624001803b00ce153c381800d0c6e18d4051828d05120b240cd80138026355a033c0b70d96061a01dc16f08b6053c0758dbf0c5e064c0d280890e0605a429581f9178215a4482859d033a20ac413803b0f5a2b5c06e86670e1e024c03f833b17d500b603385a300be019c2a7802d09de02a404580bd86620ccc0aa408b801a028c1468289032a067a016c14f00be02dc033874f037202242a7802d02f605bc04580a3001a2a8c1908c97090202340af81a9016a155405cc0a7041d0236271849f012e31d430d86cd04a608d40bc80c6811705bc3a780890a9e0e9c0af81a9016a155463e84a70b5231d40ff4067805a05dc02f80b702f606240c3806701162f042ac86f900ca06740ea8263122e1b1c0c7822102921f043238d5a811702840c9817718d2057c0458c97010e05bc04084a70d8e0ecc0a487bf18ce2e32045ced30e06003402a80a10216245c0cd80131b4d019e016805f016e061c040819302ee05ec0c4814f00ce14ac0464067805a017c05b818702f6062402d807f0d92053c0af81a1004a2e52031c00d0146128c364816c80b70c843f2807b001a18dc31a80a502fe028c0cf813506e606540808345094e1b241de816c805b017c05b817b0312000c0758dbf0c5e064c04481b9005a028402d852b03f22f042ac86f900ca2e7c2b4819d10d621a45a787dd00c601fc0de865b1ab608840d84063840601641f080f1023235aa02dc0a1032605ec3f28eb70e0631a403f8087060a057c012867b00a221ac434886f10e202e45a788170f7620b43c3829517a20bb41bf837d030a059c10b80f3027100b66df81b90112017c07581930c5e05ec0c48003029e00b429581f9173e15a407240418c5e00fc05b86f9178220340d8813103a500b60bd87e51d6e1c0c03f830518661fb43f587bb15ae0bbc5cf80f1014e023a00ec6bd1ad5000e00e800300ce016a001c0410aae018c02b800305460dbc050802d08b6370c0458195094e10ec1df80c1012204ac07381db05421b2c71e836b022602fc0ff408b803a043415f86ad1305021e1e0812080c7168c00e806300cf0b045454063803a))) (q (q (ReplayFast.packedGroup 6 0x1d145354003800201d444d81ce8003002436580010006004464b8557002a019c0048dbf039a370c2d181af0db6216c41688510efe2a9c42c8b8f10a61f7404080d1085e0c84009888f139627a44f289f513da03bc4d88dc508f63184005813b07a205ac12a823f0439004e00080030022325c2ab801500ce00246df81cd1b86168c0d786db10b22afc4288321002e14f401c8013136e0cf44e840138efe02042b38013067a221c4d987bf0251005e0008011192e155c00a8dc30032000c00883050002325c2ab801500ce00246df81cd1b86168c0d786db10ba1e1c1bf837d10a21dfc040842f003e059c0b08dc5002e097c13086ad1b960f4450140178d8e37ca009c0810ace222c4ee89af139a027c0944009821a004464b8557002a019c050832100120dbc00986350206206a009c0030002004464b8557002a019c6e1801b035e002401a88510efe2b5c16583210026030419d801700aa007451a8c6313a1007602a813f01560a8436781a3006e015c53480cd141d005e529834313a9004e00a800905960dbc00d8011192e155c6e1806701420ccc19082270026129c31c812500b207fc0958d1d002e2eec07382a103b60122004c011192e155c00a80670002370c00d81af0642000c1ef8009016e061c011801d005a1b6c1178172804718d42ab80a703fe023c0a886bd0c350026008832107be325c2ab801500ce00046e1801b035e0284001800914e202fc4358869102e2bf43dd86db02e61ab416b8a47145226f44eb813f015608ca004c011192e155c00a80670002370c00d81af014210bc19083050006089c00984a70c72049402c83bf088207fc0a8856507d60324004802d0db617340b986a3097e075c49c400990a22b5c5258901117a272400489e28037168c00ac0150d96043400d8011192e008c0f08321060a000400186ad0366258c5238a29010e275a011c0150da2006c0d280150022325c2ab842f06420c14000800302da025c0c18013006a214456b877f004627944fd895713da272c4f480ef017e0d3c4948aef079e00a2011c8510efe2b5c42987dd034a008c018803b00c20d0c0158457109a274201dc9e3141e28d4529833f0ace371449483cf07a200a201ac6cf0059008e428885d15ae1e1c01880bf1b660dfa009c557002602e4251401b80220ccc198815511360044190800100460e5400d403192ba2554136896e80570d2c1a48343026627443f1858f015e00c2011c6d10029006e0088c97039a005421783050002000c0e586db10a2216c42e8ad70f5e1e1c00d8023005600ec01e803513f60d4c4f4403586fa00d41bf403d8db6214456b8459036500ee4ae835312dd00d60ae8162805729dc1a98a2e8047008c3678e12802b004464b832100020054040802b006a078401d801e806b004464b802b002a36fc19083050002000c01f81cd010210bc36481a50db6216c3d7801b10ba1e1c428877f154e216440080e3018e00d4617837d06fe09840b480fd007a2564238895c807f1ab4093403b8d5a28a42b380448073084c4ee403581c226c2015c0151b7e004464b855706660c8400080030e9e00d405b8445017a276c64e8085039a12f427186db10a22a9c7248eb0802b004464b800100560104015801106420004001801503660694086803b003d00560158015016e061c0088c970aae0ccc05381ff011e054404d402b80220ccc19881550022005401180eb192e18d42ab842f06660c840008003039a00ac1d38481011900ae1ef81cb0db6214c428885b0f762b5c55387af018e006c01c89fb12de00ac4e440398e1a11641a986470ca227a44e88ab103ea03d2011cc970aae0c84053820f007100560088c97000200540208003000200441908c97002a00fc21783050d9a0f1c0d2802d10b61ebc00d885d0f0e214456b88530f760f7c5258023141e27ec07b896e804727cc4ed837d06fe059c01140138026128a020c1e1007d005600880bd11360052015c9e307de28d200ac01106420f7c64b8557060a000400181cd002a00ac271849f088229c40588da10aca21c42d7878702b621ea015c1cd0396388a00ac6cd0022325c2ab81cd06420f7c18280010006072c36d885110ba2a9c3c380150072004c10781c1090200ac2d481f702ca07ec03482950e46068c037818c8073155c253822b08923642015cc970aae0c842408013041e07042d481f703f601a439185fd00de084200ac1cb039a034a008c0010006004405480410142116c27b828d0216063c49280151b7e344c021852b178215640cb84a50d8e0ef436481d5010200ac36d885310a21f74553877f007217ac2af89290156024407887fe8073075401586db10b21e0c03d830102fa053407486ad007229644c180d7016500560208011021602a4050828d124a13dc22d80b70002000c03880430a9e07e45e085590aae1bd40c38197094a00541de84e70bbe011c0618091042a044c25d814507f9011e01586db10a22b5c55380bf0dd9010e0088ed30083010436580030002016c2a780a900821b3c5e089050096216c416885115ae214c3ee80b703f214ac0c386d10086011c2b980610a1e191c20a8cce8083016c5e0806300b6153c0008003012601046df86c70d9204bc0d0884e808302a402d80b703f2153c2958001030e01041ef86ad148e297c0278ae680b7) (ReplayFast.packedGroup 5 0x17c001808903ba001c0008771000a05040ea81770d9e0524324819100020cac0c98007033a12ac2b5870b10d6205c5a581ab034e0f5c2cf80df1c02007c0d0814f0052163a003c0df000e2ba400040078006003c00386cb0111001e001805f01be000c00a8707028200640008007001a002431a806d03b900260fc80010e062b5405380090782113422e868e801b0064001800101be0bac0128c170e4200540bb8149001e0b3c0af849510d21f740ee80bb06563024006400f8006003c02f4013800603ec000400f80060004009800f0111004e00c800302820054003814902ee000432480df002600cc0ee4013803200041758025182e1c84383817b02be06840a780b50b6207e4009801b00fe0a9c0a94007800605240af8177000205bc01080070046064c01283b6802b1b3c001805f002a000c0bd802b00021b1c044800501be08a40c9801902be00040d0814f016a005c0fc801300d6014403f40178032057c2d885550c8e0cec1a6801700fd0056001805f005a037c00a81dc805b00ac3638005000602240b7817b0326053c06f81dd000605dc000817500a6062c083402b8056077200cc01903ba00043ae832b11062b8a00cc00300be077400080df0d9a0064010402b80021d7c2a3400381be00040b880028047050c0004003800606ca006c52b0019000e38c8e0500060774008800500461ab40178963005607544c186cf0da20b0c52a8ded0db6192456c402b83ba000c00087710656241406f80a317820032011c0010656000c22d8a7e803f000419580a303f20032001c00303ba037c00ec1eb000100560008c17004201940ba40038e3200540018c0503aa004400286ad137a00bc4eb86db069a21442eb8ad714aa23f43668dec802b381406f800100a60772009c1f90025000e0018a7e8027000418d8703001a04140f78617013a1bca001c0111c2e000c0fc801300360772001c003002607740088015003614ac027401b800200640ba814a802b000400c8011000a018405f8709002a2ef200cc00103c201b2001c011000a000418d81dd05a2014c4508271009a224c5e0800301da08640348c0902ea04440978e1103fe1ab42b289bd12c60ad403c401780020c6c60680ad001a1bcc17f8077037e0402009c1dd0002004c010801586560b440ba82f11781004e0ee81cd0022001438c80130d5a38cc36d4013839a0724008800500020dc442c8851171e2b5c0098e03149603fc616805c802721645c78001000a22845e081ad02ea189470880828023037c00082eb1c09000600080de80171594004c1f30449000e68f81ac800307740008721016e000c6df805f13e6)) (q (ReplayFast.packedGroup 2 0x77406f800d04122ba40018193011200740a78005004a15a4005810f003e07e475b81e5023500160ee80df001a00041048ae900060224002805300fe00240bd88fd10d62d3c0038073069a06741588ab90d9a057a006c00115d2004a004c00903ba000416380df00020cac3ae8e011812047a004c0130006) (ReplayFast.packedGroup 0 0x270002000c3af81dd0606017c00880038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223197 : (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) p2223197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h53 h58 h114 h123
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3656,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1037,Z4105,Z1037,Z1037⟩,Z1837,Z2690⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3906,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1307,Z2038,Z2880⟩,⟨⟨Z612,Z3974,Z612,Z612⟩,(R (R Z1479 u89 89) u125 125),Z2269,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z791,Z4040,Z791,Z791⟩,Z1611,Z2412,Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3735,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1089 70),Z4121,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1886,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z463,Z3923,Z463,Z463⟩,(R Z1369 u89 89),(R Z2165 u105 105),Z2907⟩,⟨⟨(R u70 Z661 70),Z3992,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1514,(R Z2324 u105 105),Z3264⟩,⟨⟨(R Z897 u114 114),(R Z4056 u114 114),(R Z897 u114 114),(R Z897 u114 114)⟩,Z1638,Z2460,Z3385⟩⟩,⟨⟨⟨Z164,Z3823,Z164,Z164⟩,⟨(R u7 Z1130 7),Z4137,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1944 70),(R Z2802 u114 114)⟩,⟨⟨Z503,Z3941,Z503,Z503⟩,Z1394,Z2225,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u7 Z700 7),Z4008,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1537,Z2359,Z3280⟩,⟨⟨Z947,(R Z4072 u53 53),Z947,Z947⟩,Z1730,(R (R Z2615 u49 49) u59 59),Z3508⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3868,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1178,(R Z4153 u53 53),Z1178,Z1178⟩,(R u71 Z1997 71),Z2836⟩,⟨⟨Z565,Z3958,Z565,Z565⟩,Z1420,Z2243,(R u123 Z3085 123)⟩,⟨⟨Z749,Z4024,Z749,Z749⟩,Z1572,Z2379,Z3307⟩,⟨⟨Z984,Z4088,Z984,Z984⟩,Z1775,Z2657,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1045,Z4109,Z1045,Z1045⟩,Z1846,(R Z2694 u114 114)⟩,⟨⟨(R u1 Z379 1),Z3910,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1318 u89 89) u122 122),Z2051,Z2885⟩,⟨⟨Z619,Z3978,Z619,Z619⟩,Z1483,Z2278,Z3231⟩,⟨⟨(R u65 Z824 65),Z4044,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1618,Z2424,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1097 70),(R Z4125 u114 114),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1895,Z2765⟩,⟨⟨Z472,Z3927,Z472,Z472⟩,Z1379,(R Z2169 u122 122),Z2911⟩,⟨⟨(R u70 Z670 70),Z3996,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1519,(R (R Z2328 u105 105) u125 125),Z3268⟩,⟨⟨Z903,Z4060,Z903,Z903⟩,(R u1 Z1653 1),Z2467,Z3422⟩⟩,⟨⟨⟨Z190,Z3828,Z190,Z190⟩,⟨(R u71 Z1146 71),Z4141,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1950 70),Z2811⟩,⟨⟨Z521,Z3946,Z521,Z521⟩,Z1403,Z2229,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u71 Z720 71),Z4012,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1543,Z2363,Z3284⟩,⟨⟨Z951,Z4076,Z951,Z951⟩,(R Z1744 u114 114),(R u123 Z2629 123),Z3515⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3882,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1189,Z4157,Z1189,Z1189⟩,(R u71 Z2003 71),Z2844⟩,⟨⟨Z575,Z3962,Z575,Z575⟩,Z1426,Z2253,Z3095⟩,⟨⟨Z758,Z4028,Z758,Z758⟩,Z1583,Z2385,Z3312⟩,⟨⟨Z998,Z4092,Z998,Z998⟩,Z1786,Z2661,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1054 u69 69),Z4113,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1850,(R Z2699 u114 114)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3914,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1322,Z2061,Z2891⟩,⟨⟨(R Z628 u69 69),Z3982,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1506,(R (R Z2299 u41 41) u61 61),(R Z3235 u61 61)⟩,⟨⟨Z866,Z4048,Z866,Z866⟩,Z1625,Z2432,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1103 70),Z4129,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1909 6),Z2782⟩,⟨⟨Z480,Z3931,Z480,Z480⟩,Z1383,(R (R Z2194 u41 41) u59 59),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u70 Z677 70),Z4000,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1525,Z2332,Z3272⟩,⟨⟨Z913,Z4064,Z913,Z913⟩,(R (R Z1687 u105 105) u113 113),Z2484,Z3439⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3858,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1153 71),Z4145,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1965 7),Z2815⟩,⟨⟨Z527,Z3950,Z527,Z527⟩,Z1412,Z2233,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u71 Z727 71),Z4016,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1550,Z2368,Z3294⟩,⟨⟨Z975,Z4080,Z975,Z975⟩,Z1751,Z2649,Z3572⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3886,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1202,(R Z4161 u53 53),Z1202,Z1202⟩,Z2016,Z2854⟩,⟨⟨Z580,(R Z3966 u114 114),Z580,Z580⟩,(R Z1452 u61 61),Z2261,Z3158⟩,⟨⟨Z775,Z4032,Z775,Z775⟩,Z1587,Z2392,Z3317⟩,⟨⟨Z1002,Z4096,Z1002,Z1002⟩,Z1799,Z2665,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3721,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1065 6),Z4117,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1880,Z2742⟩,⟨⟨Z453,Z3918,Z453,Z453⟩,(R (R Z1346 u25 25) u59 59),Z2156,Z2903⟩,⟨⟨Z633,Z3987,Z633,Z633⟩,Z1510,Z2306,(R u123 Z3243 123)⟩,⟨⟨Z882,Z4052,Z882,Z882⟩,Z1634,Z2450,Z3378⟩⟩,⟨⟨⟨Z141,Z3789,Z141,Z141⟩,⟨(R u7 Z1118 7),(R Z4133 u114 114),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1935 70),Z2793⟩,⟨⟨Z490,Z3935,Z490,Z490⟩,Z1387,(R u123 Z2202 123),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u7 Z688 7),Z4004,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1533,Z2342,Z3276⟩,⟨⟨Z928,Z4068,Z928,Z928⟩,Z1715,(R u58 Z2559 58),Z3446⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3862,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1163,(R Z4149 u114 114),Z1163,Z1163⟩,(R u7 Z1978 7),(R Z2832 u53 53)⟩,⟨⟨Z551,Z3954,Z551,Z551⟩,Z1416,Z2239,(R u58 Z3068 58)⟩,⟨⟨Z735,Z4020,Z735,Z735⟩,Z1563,Z2374,Z3303⟩,⟨⟨Z979,Z4084,Z979,Z979⟩,Z1763,Z2653,Z3579⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3902,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1212,Z4165,Z1212,Z1212⟩,Z2025,Z2861⟩,⟨⟨(R Z601 u5 5),(R Z3970 u53 53),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1462,Z2265,Z3200⟩,⟨⟨Z786,Z4036,Z786,Z786⟩,Z1601,Z2401,Z3321⟩,⟨⟨(R (R Z1027 u5 5) u53 53),Z4100,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1827,Z2680,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1039,(R Z4106 u114 114),Z1039,Z1039⟩,Z1839,Z2691⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3907,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1309,Z2042,Z2881⟩,⟨⟨Z613,Z3975,Z613,Z613⟩,(R (R Z1480 u89 89) u125 125),Z2271,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z792,(R Z4041 u114 114),Z792,Z792⟩,Z1612,Z2419,Z3335⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3737,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1091 70),Z4122,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1889,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z466,Z3924,Z466,Z466⟩,Z1375,(R (R Z2166 u105 105) u122 122),Z2908⟩,⟨⟨(R u70 Z664 70),Z3993,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1516,(R (R Z2325 u105 105) u125 125),Z3265⟩,⟨⟨Z898,Z4057,Z898,Z898⟩,Z1639,Z2461,Z3386⟩⟩,⟨⟨⟨Z187,Z3824,Z187,Z187⟩,⟨(R u71 Z1139 71),Z4138,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1946 70),(R Z2804 u114 114)⟩,⟨⟨Z504,Z3942,Z504,Z504⟩,Z1395,Z2226,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z709,Z4009,Z709,Z709⟩,Z1538,Z2360,Z3281⟩,⟨⟨Z948,Z4073,Z948,Z948⟩,Z1741,(R (R Z2616 u49 49) u59 59),Z3509⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3875,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1181,Z4154,Z1181,Z1181⟩,(R u71 Z1999 71),Z2838⟩,⟨⟨Z567,Z3959,Z567,Z567⟩,Z1421,Z2250,(R u123 Z3086 123)⟩,⟨⟨Z751,(R Z4025 u114 114),Z751,Z751⟩,Z1575,Z2381,Z3308⟩,⟨⟨Z992,Z4089,Z992,Z992⟩,Z1777,Z2658,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1048,Z4110,Z1048,Z1048⟩,Z1847,(R Z2695 u114 114)⟩,⟨⟨(R u65 Z396 65),Z3911,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1319 u89 89) u122 122),Z2054,Z2887⟩,⟨⟨Z622,Z3979,Z622,Z622⟩,Z1484,Z2285,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R u65 Z830 65),Z4045,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1620,Z2429,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3760,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1099 70),Z4126,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1900 u69 69),Z2766⟩,⟨⟨Z474,Z3928,Z474,Z474⟩,Z1380,Z2170,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u70 Z673 70),Z3997,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1520,Z2329,Z3269⟩,⟨⟨Z905,Z4061,Z905,Z905⟩,(R u65 Z1670 65),Z2480,Z3432⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3829,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u71 Z1148 71),(R Z4142 u53 53),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1951 70),Z2812⟩,⟨⟨Z524,Z3947,Z524,Z524⟩,Z1404,Z2230,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u71 Z721 71),Z4013,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1544,Z2365,Z3291⟩,⟨⟨Z954,Z4077,Z954,Z954⟩,(R Z1745 u114 114),(R Z2643 u113 113),Z3522⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3883,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1191,(R Z4158 u53 53),Z1191,Z1191⟩,(R u71 Z2004 71),Z2846⟩,⟨⟨Z577,Z3963,Z577,Z577⟩,Z1428,Z2254,Z3096⟩,⟨⟨Z760,Z4029,Z760,Z760⟩,Z1584,Z2388,Z3313⟩,⟨⟨Z999,Z4093,Z999,Z999⟩,Z1794,Z2662,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1055 u69 69),Z4114,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1851,Z2729⟩,⟨⟨Z421,Z3915,Z421,Z421⟩,Z1328,Z2117,Z2892⟩,⟨⟨(R Z630 u69 69),Z3984,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1507,(R Z2300 u61 61),(R Z3236 u59 59)⟩,⟨⟨Z872,Z4049,Z872,Z872⟩,Z1627,Z2433,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z4130,Z1105,Z1105⟩,(R u6 Z1912 6),Z2783⟩,⟨⟨Z481,Z3932,Z481,Z481⟩,Z1384,(R Z2195 u59 59),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u70 Z679 70),(R Z4001 u114 114),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1526,Z2333,Z3273⟩,⟨⟨Z916,Z4065,Z916,Z916⟩,Z1693,Z2485,Z3441⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3859,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1155 71),Z4146,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1971 7),Z2823⟩,⟨⟨Z533,Z3951,Z533,Z533⟩,Z1413,Z2234,(R u123 Z3050 123)⟩,⟨⟨(R u71 Z729 71),Z4017,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1553,Z2369,Z3297⟩,⟨⟨Z976,Z4081,Z976,Z976⟩,Z1752,Z2650,Z3575⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3896,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1204,Z4162,Z1204,Z1204⟩,Z2019,Z2857⟩,⟨⟨Z590,Z3967,Z590,Z590⟩,(R (R Z1454 u25 25) u61 61),Z2262,(R u58 Z3175 58)⟩,⟨⟨Z777,Z4033,Z777,Z777⟩,Z1595,Z2394,Z3318⟩,⟨⟨Z1003,(R Z4097 u53 53),Z1003,Z1003⟩,Z1820,Z2667,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3722,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1071 6),(R Z4118 u53 53),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1881,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z457,Z3919,Z457,Z457⟩,(R Z1347 u59 59),Z2158,Z2904⟩,⟨⟨(R u6 Z641 6),Z3989,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1511,Z2311,Z3247⟩,⟨⟨(R Z894 u114 114),Z4053,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1635,Z2456,Z3380⟩⟩,⟨⟨⟨Z161,Z3791,Z161,Z161⟩,⟨(R u7 Z1120 7),Z4134,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1938 70),Z2794⟩,⟨⟨Z493,Z3936,Z493,Z493⟩,Z1388,(R Z2218 u105 105),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u7 Z691 7),(R Z4005 u53 53),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1534,Z2356,Z3277⟩,⟨⟨Z929,Z4069,Z929,Z929⟩,Z1720,(R Z2564 u49 49),Z3467⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3863,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1167,(R Z4150 u114 114),Z1167,Z1167⟩,(R u71 Z1988 71),Z2833⟩,⟨⟨Z552,Z3955,Z552,Z552⟩,Z1417,Z2240,(R Z3077 u59 59)⟩,⟨⟨Z739,Z4021,Z739,Z739⟩,Z1564,Z2376,Z3304⟩,⟨⟨Z980,(R Z4085 u53 53),Z980,Z980⟩,Z1769,Z2654,Z3581⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3903,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1213,Z4166,Z1213,Z1213⟩,Z2028,Z2863⟩,⟨⟨(R Z602 u5 5),Z3971,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1468,Z2266,Z3204⟩,⟨⟨Z787,Z4037,Z787,Z787⟩,Z1604,Z2409,Z3324⟩,⟨⟨Z1032,Z4101,Z1032,Z1032⟩,Z1828,Z2681,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1041,Z4107,Z1041,Z1041⟩,Z1841,Z2692⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3908,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1312,Z2048,Z2883⟩,⟨⟨Z616,Z3976,Z616,Z616⟩,Z1481,Z2274,(R Z3210 u122 122)⟩,⟨⟨(R u1 Z804 1),Z4042,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1613,Z2420,Z3337⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3756,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1093 70),Z4123,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1890,Z2753⟩,⟨⟨Z468,(R Z3925 u114 114),Z468,Z468⟩,Z1376,(R (R Z2167 u105 105) u122 122),Z2909⟩,⟨⟨(R u70 Z667 70),Z3994,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1517,(R Z2326 u125 125),Z3266⟩,⟨⟨Z900,(R Z4058 u53 53),Z900,Z900⟩,Z1640,Z2464,Z3388⟩⟩,⟨⟨⟨Z188,Z3825,Z188,Z188⟩,⟨(R u71 Z1142 71),Z4139,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1947 70),(R Z2805 u114 114)⟩,⟨⟨Z506,Z3943,Z506,Z506⟩,Z1399,Z2227,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u71 Z714 71),Z4010,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1540,Z2361,Z3282⟩,⟨⟨Z949,Z4074,Z949,Z949⟩,(R Z1742 u114 114),(R (R Z2618 u49 49) u59 59),Z3510⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3880,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1184,Z4155,Z1184,Z1184⟩,(R u71 Z2000 71),Z2839⟩,⟨⟨Z570,Z3960,Z570,Z570⟩,Z1422,Z2251,(R u123 Z3087 123)⟩,⟨⟨Z752,Z4026,Z752,Z752⟩,Z1576,Z2382,Z3309⟩,⟨⟨Z994,Z4090,Z994,Z994⟩,Z1778,Z2659,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1051 u69 69),Z4111,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1848,(R Z2696 u114 114)⟩,⟨⟨(R u65 Z399 65),Z3912,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1320 u89 89) u122 122),Z2059,Z2889⟩,⟨⟨Z625,Z3980,Z625,Z625⟩,Z1485,Z2291,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4046,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1621,Z2430,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3762,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1100 70),(R Z4127 u53 53),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1901 u69 69),(R Z2778 u53 53)⟩,⟨⟨Z477,(R Z3929 u53 53),Z477,Z477⟩,Z1381,(R (R Z2191 u41 41) u59 59),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u70 Z674 70),Z3998,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1522,Z2330,Z3270⟩,⟨⟨Z907,Z4062,Z907,Z907⟩,(R u65 Z1673 65),Z2482,Z3434⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3830,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1150 71),Z4143,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1952,Z2813⟩,⟨⟨Z525,Z3948,Z525,Z525⟩,Z1405,Z2231,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u71 Z723 71),Z4014,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1547,Z2366,Z3292⟩,⟨⟨Z961,Z4078,Z961,Z961⟩,Z1746,Z2647,Z3545⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3884,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1194,(R Z4159 u53 53),Z1194,Z1194⟩,Z2005,Z2847⟩,⟨⟨Z578,Z3964,Z578,Z578⟩,(R (R Z1450 u25 25) u61 61),Z2257,Z3097⟩,⟨⟨Z771,Z4030,Z771,Z771⟩,Z1585,Z2389,Z3315⟩,⟨⟨Z1000,Z4094,Z1000,Z1000⟩,Z1797,Z2663,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3718,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1057,Z4115,Z1057,Z1057⟩,Z1852,Z2730⟩,⟨⟨Z450,Z3916,Z450,Z450⟩,(R (R Z1344 u25 25) u59 59),(R Z2139 u41 41),Z2896⟩,⟨⟨(R Z631 u69 69),Z3985,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1508,(R (R Z2302 u41 41) u61 61),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z873,Z4050,Z873,Z873⟩,Z1628,Z2434,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3784,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1113 7),Z4131,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1914 6),Z2787⟩,⟨⟨Z484,Z3933,Z484,Z484⟩,Z1385,(R (R Z2196 u41 41) u59 59),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z682,(R Z4002 u114 114),Z682,Z682⟩,Z1528,Z2340,Z3274⟩,⟨⟨Z925,Z4066,Z925,Z925⟩,Z1705,Z2486,Z3443⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3860,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1156 71),(R Z4147 u114 114),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1974 7),Z2824⟩,⟨⟨Z537,Z3952,Z537,Z537⟩,Z1414,Z2235,Z3052⟩,⟨⟨(R u71 Z730 71),Z4018,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1561,Z2371,Z3301⟩,⟨⟨Z977,Z4082,Z977,Z977⟩,Z1754,Z2651,Z3577⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3900,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1207,Z4163,Z1207,Z1207⟩,Z2022,Z2858⟩,⟨⟨Z596,Z3968,Z596,Z596⟩,Z1456,Z2263,Z3198⟩,⟨⟨Z778,Z4034,Z778,Z778⟩,Z1598,Z2395,Z3319⟩,⟨⟨Z1004,Z4098,Z1004,Z1004⟩,Z1824,Z2678,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3724,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1073 6),Z4119,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1883,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z459,Z3920,Z459,Z459⟩,(R (R Z1348 u25 25) u59 59),Z2161,Z2905⟩,⟨⟨(R u6 Z642 6),Z3990,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1512,Z2317,(R u123 Z3256 123)⟩,⟨⟨(R Z895 u114 114),Z4054,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1636,Z2458,Z3382⟩⟩,⟨⟨⟨Z162,Z3792,Z162,Z162⟩,⟨(R u7 Z1127 7),(R Z4135 u53 53),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1940 70),(R Z2800 u114 114)⟩,⟨⟨Z495,Z3937,Z495,Z495⟩,Z1392,Z2223,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u7 Z694 7),(R Z4006 u53 53),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1535,Z2357,Z3278⟩,⟨⟨Z931,(R Z4070 u114 114),Z931,Z931⟩,Z1721,Z2594,Z3472⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3864,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1168,(R Z4151 u114 114),Z1168,Z1168⟩,(R u71 Z1993 71),Z2834⟩,⟨⟨Z553,Z3956,Z553,Z553⟩,Z1418,Z2241,(R u123 Z3083 123)⟩,⟨⟨Z745,Z4022,Z745,Z745⟩,Z1565,Z2377,Z3305⟩,⟨⟨Z981,Z4086,Z981,Z981⟩,Z1773,Z2655,Z3591⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3904,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1214,Z4167,Z1214,Z1214⟩,Z2033,Z2869⟩,⟨⟨Z609,Z3972,Z609,Z609⟩,(R (R Z1476 u89 89) u125 125),Z2267,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z789,Z4038,Z789,Z789⟩,Z1609,Z2410,Z3328⟩,⟨⟨Z1034,Z4102,Z1034,Z1034⟩,Z1829,Z2682,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1043,(R Z4108 u53 53),Z1043,Z1043⟩,Z1842,Z2693⟩,⟨⟨Z368,Z3909,Z368,Z368⟩,(R (R Z1317 u89 89) u122 122),Z2049,Z2884⟩,⟨⟨Z618,Z3977,Z618,Z618⟩,Z1482,Z2276,Z3211⟩,⟨⟨(R u65 Z821 65),(R Z4043 u53 53),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1617,Z2422,Z3339⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3758,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1095 70),Z4124,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1892,Z2764⟩,⟨⟨Z469,(R Z3926 u114 114),Z469,Z469⟩,Z1378,(R (R Z2168 u105 105) u122 122),Z2910⟩,⟨⟨(R u70 Z668 70),Z3995,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1518,(R (R Z2327 u105 105) u125 125),Z3267⟩,⟨⟨Z902,Z4059,Z902,Z902⟩,(R u1 Z1647 1),Z2465,Z3390⟩⟩,⟨⟨⟨Z189,Z3826,Z189,Z189⟩,⟨(R u71 Z1144 71),(R Z4140 u114 114),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1949 70),Z2806⟩,⟨⟨Z507,Z3944,Z507,Z507⟩,Z1402,Z2228,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u71 Z717 71),Z4011,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1541,Z2362,Z3283⟩,⟨⟨Z950,Z4075,Z950,Z950⟩,(R Z1743 u114 114),(R (R Z2620 u49 49) u59 59),Z3512⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3881,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1186,Z4156,Z1186,Z1186⟩,(R u71 Z2002 71),Z2843⟩,⟨⟨Z574,Z3961,Z574,Z574⟩,Z1423,Z2252,(R u123 Z3088 123)⟩,⟨⟨Z755,(R Z4027 u53 53),Z755,Z755⟩,Z1582,Z2383,Z3310⟩,⟨⟨Z995,Z4091,Z995,Z995⟩,Z1784,Z2660,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1053 u69 69),Z4112,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1849,(R Z2697 u114 114)⟩,⟨⟨(R u65 Z405 65),Z3913,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1321 u122 122),Z2060,Z2890⟩,⟨⟨(R Z627 u69 69),Z3981,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1494,(R (R Z2297 u41 41) u61 61),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z845,Z4047,Z845,Z845⟩,Z1623,Z2431,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1102 70),Z4128,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1905,Z2781⟩,⟨⟨Z478,(R Z3930 u53 53),Z478,Z478⟩,Z1382,(R (R Z2193 u41 41) u59 59),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u70 Z676 70),Z3999,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1523,Z2331,Z3271⟩,⟨⟨Z911,Z4063,Z911,Z911⟩,(R u65 Z1679 65),Z2483,Z3437⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3854,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1152 71),Z4144,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1962 7),Z2814⟩,⟨⟨Z526,Z3949,Z526,Z526⟩,Z1406,Z2232,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u71 Z726 71),Z4015,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1549,Z2367,Z3293⟩,⟨⟨Z973,Z4079,Z973,Z973⟩,Z1748,Z2648,Z3550⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3885,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1200,(R Z4160 u53 53),Z1200,Z1200⟩,Z2011,Z2853⟩,⟨⟨Z579,(R Z3965 u114 114),Z579,Z579⟩,(R (R Z1451 u25 25) u61 61),Z2260,(R Z3104 u122 122)⟩,⟨⟨Z772,Z4031,Z772,Z772⟩,Z1586,Z2390,Z3316⟩,⟨⟨Z1001,(R Z4095 u114 114),Z1001,Z1001⟩,Z1798,Z2664,Z3616⟩⟩⟩,⟨⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨(R u6 Z1060 6),(R Z4116 u114 114),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1875 u5 5) u53 53),Z2736⟩,⟨⟨Z451,Z3917,Z451,Z451⟩,(R (R Z1345 u25 25) u59 59),Z2154,Z2902⟩,⟨⟨(R Z632 u69 69),Z3986,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1509,Z2304,(R u123 Z3242 123)⟩,⟨⟨Z876,Z4051,Z876,Z876⟩,Z1629,Z2435,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3787,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1116 7),Z4132,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1920 6),Z2788⟩,⟨⟨Z487,Z3934,Z487,Z487⟩,Z1386,Z2201,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z686,Z4003,Z686,Z686⟩,Z1531,Z2341,Z3275⟩,⟨⟨Z926,Z4067,Z926,Z926⟩,Z1707,Z2487,Z3445⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3861,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1158,(R (R Z4148 u53 53) u114 114),Z1158,Z1158⟩,(R u7 Z1977 7),(R Z2829 u53 53)⟩,⟨⟨Z550,Z3953,Z550,Z550⟩,Z1415,Z2236,(R u58 Z3066 58)⟩,⟨⟨(R u71 Z732 71),Z4019,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1562,Z2372,Z3302⟩,⟨⟨Z978,(R Z4083 u114 114),Z978,Z978⟩,Z1760,Z2652,Z3578⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3901,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1210,Z4164,Z1210,Z1210⟩,Z2023,Z2859⟩,⟨⟨Z599,(R Z3969 u53 53),Z599,Z599⟩,Z1457,Z2264,Z3199⟩,⟨⟨Z784,Z4035,Z784,Z784⟩,Z1599,Z2399,Z3320⟩,⟨⟨Z1009,Z4099,Z1009,Z1009⟩,Z1825,Z2679,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3733,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1086 70),Z4120,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1884,(R Z2750 u125 125)⟩,⟨⟨Z460,Z3922,Z460,Z460⟩,Z1365,(R (R Z2164 u105 105) u122 122),Z2906⟩,⟨⟨(R u6 Z653 6),Z3991,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1513,(R (R Z2323 u105 105) u125 125),Z3257⟩,⟨⟨(R Z896 u114 114),Z4055,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1637,Z2459,Z3384⟩⟩,⟨⟨⟨Z163,Z3817,Z163,Z163⟩,⟨(R u7 Z1129 7),Z4136,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1941 70),(R Z2801 u114 114)⟩,⟨⟨Z501,Z3938,Z501,Z501⟩,Z1393,Z2224,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u7 Z695 7),Z4007,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1536,Z2358,Z3279⟩,⟨⟨Z937,Z4071,Z937,Z937⟩,Z1724,Z2601,Z3491⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3866,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1172,(R Z4152 u114 114),Z1172,Z1172⟩,(R u71 Z1994 71),Z2835⟩,⟨⟨Z554,Z3957,Z554,Z554⟩,Z1419,Z2242,(R u123 Z3084 123)⟩,⟨⟨Z746,Z4023,Z746,Z746⟩,Z1571,Z2378,Z3306⟩,⟨⟨Z982,Z4087,Z982,Z982⟩,Z1774,Z2656,Z3593⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3905,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1269,Z2034,Z2878⟩,⟨⟨Z610,Z3973,Z610,Z610⟩,(R (R Z1477 u89 89) u125 125),Z2268,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z790,Z4039,Z790,Z790⟩,Z1610,Z2411,Z3331⟩,⟨⟨Z1035,Z4103,Z1035,Z1035⟩,Z1836,Z2683,Z3653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223197 ok2223197)
