import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2223158 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 70926889394241) (lf 155653) (lf 155653)) (node (lf 8486322024707362447494) (lf 14228185172) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9445602263833815416992) (lf 123710025162959)) (node (node (lf 1695903) (lf 3195163) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 117657945423896) (lf 4228243495) (lf 4228243495)) (lf 119311039013061) (lf 130857454854310)) (node (node (lf 48932092846103) (lf 3490121) (lf 48932092846103) (lf 48932092846103)) (node (lf 66524816023607) (lf 131953878499386) (lf 66524816023607) (lf 66524816023607)) (lf 132506252353741) (lf 13429788190295175299116)) (node (node (lf 53328528793625) (lf 3473791) (lf 53328528793625) (lf 53328528793625)) (node (lf 1135012671898730652) (lf 136354743648356) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 136903762026697) (lf 13724936103171109584948))) (node (node (node (lf 172037) (lf 141304224555201) (lf 172037) (lf 172037)) (node (lf 128104447402121) (lf 16644104312) (lf 128104447402121) (lf 128104447402121)) (lf 125908377182403) (lf 1843297)) (node (node (lf 10134659219) (lf 3424553) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688745) (lf 117659019165736) (lf 62125695688745) (lf 62125695688745)) (lf 1053955576194228418) (lf 62129454227529)) (node (node (lf 7969822190145161560200) (lf 3391835) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 136902151184567) (lf 116561655005256) (lf 136902151184567) (lf 136902151184567)) (lf 120960574849172) (lf 69826438291535)) (node (node (lf 8264866511433774596240) (lf 12214255621) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 69823216705567) (lf 139654620758136) (lf 69823216705567) (lf 69823216705567)) (lf 14832853147) (lf 2072811))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994520702001000833058) (lf 12886089792) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 47834057990211) (lf 141302345490641)) (node (node (lf 954848892909928580) (lf 3473719) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8855234388183685070992) (lf 14630469684) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832738501) (lf 136904835915977)) (node (node (lf 1286173) (lf 3424615) (lf 1286173) (lf 1286173)) (node (lf 11584834534455803985946) (lf 128657088397396) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1777753) (lf 9372026984762097385646)) (node (node (lf 88255274378863047984037892) (lf 15301640197) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9371810785588751483038) (lf 123709890978005) (lf 140754468700348))) (node (node (node (lf 1417373) (lf 3260687) (lf 1417373) (lf 1417373)) (node (lf 3288703013) (lf 15704662122) (lf 3288703013) (lf 3288703013)) (lf 7896134315035445444742) (lf 15571132580)) (node (node (lf 118207768879251) (lf 3506497) (lf 118207768879251) (lf 118207768879251)) (node (lf 1396149973036613654) (lf 125356540198966) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 13893198023) (lf 7449960523)) (node (node (lf 2080595991) (lf 3309941) (lf 2080595991) (lf 2080595991)) (node (lf 35738221977629) (lf 126458467762266) (lf 35738221977629) (lf 35738221977629)) (lf 53332287234073) (lf 1153054011731804368)) (node (node (lf 56628540203047) (lf 1187975) (lf 56628540203047) (lf 56628540203047)) (lf 96718788228420168508112928) (lf 69825498701915) (lf 2105473)))) (node (node (node (node (lf 1204357) (lf 70926084087873) (lf 1204357) (lf 1204357)) (node (lf 57727649128487) (lf 14630838362) (lf 57727649128487) (lf 57727649128487)) (lf 1450199766641705027) (lf 140202833862815)) (node (node (lf 139273) (lf 3178785) (lf 139273) (lf 139273)) (node (lf 11879702695) (lf 126454038577176) (lf 11879702695) (lf 11879702695)) (lf 8560226109437932765320) (lf 1908841)) (node (node (lf 84628054252200188107210760) (lf 3178833) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35737953542185) (lf 109964048269376) (lf 35737953542185) (lf 35737953542185)) (lf 8855446076609906966672) (lf 69826572574827)) (node (node (lf 53330676293661) (lf 1105925) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356244535) (lf 131956831289446) (lf 35738356244535) (lf 35738356244535)) (lf 136904298930329) (lf 8121032761))) (node (node (node (lf 1220741) (lf 141303419248833) (lf 1220741) (lf 1220741)) (node (lf 128105521160357) (lf 17046757502) (lf 128105521160357) (lf 128105521160357)) (lf 125908377247941) (lf 53332555800609)) (node (node (lf 1220629) (lf 3195179) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 126455112319016) (lf 62126769446957) (lf 62126769446957)) (lf 6241755211) (lf 57731139051561)) (node (node (lf 50029859659795) (lf 3178845) (lf 50029859659795) (lf 50029859659795)) (node (lf 106115288604825) (lf 125357748158536) (lf 106115288604825) (lf 106115288604825)) (lf 1540282755513507862) (lf 140203907735783)) (node (node (lf 2617548835) (lf 12885426181) (lf 2617548835) (lf 2617548835)) (lf 106115691405487) (lf 1810525) (lf 2089179))) (node (node (node (lf 7379382255801213173892) (lf 3547567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204361732267) (lf 14228267092) (lf 129204361732267) (lf 129204361732267)) (lf 98530627489893313900199942) (lf 123709622460577)) (node (node (lf 30238247673875) (lf 3391803) (lf 30238247673875) (lf 30238247673875)) (node (lf 33538661720085) (lf 15704342580) (lf 33538661720085) (lf 33538661720085)) (lf 5436465223) (lf 132506789388489)) (node (node (lf 85837127663781805736280084) (lf 3391851) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1414164371814563866) (lf 139652204838996) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 53332287348809) (lf 7584211025)) (node (node (lf 774711505958748292) (lf 15704342533) (lf 774711505958748292) (lf 774711505958748292)) (lf 35738356260913) (lf 121510733455517) (lf 1720445434923434078))) (node (node (node (lf 253969) (lf 3522835) (lf 253969) (lf 253969)) (node (lf 499757) (lf 16644186232) (lf 499757) (lf 499757)) (lf 8486466157489704943750) (lf 1892455)) (node (node (lf 100615985488019) (lf 3178821) (lf 100615985488019) (lf 100615985488019)) (node (lf 104465954168998) (lf 136351656640566) (lf 104465954168998) (lf 104465954168998)) (lf 16040845519) (lf 1630363545428901930)) (node (node (lf 10805829783) (lf 3424633) (lf 10805829783) (lf 10805829783)) (node (lf 95509714830349899919622172) (lf 138553095848026) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 119311441764553) (lf 9445818464106941382832)) (node (node (lf 96218610196643) (lf 11275395112) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744817) (lf 69825498701903) (lf 70927023841345)))) (node (node (node (node (lf 1335431) (lf 141304358969585) (lf 1335431) (lf 1335431)) (node (lf 89464347826474012186542088) (lf 15301927012) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 111063963566275) (lf 140202699579599)) (node (node (lf 1187977) (lf 3178789) (lf 1187977) (lf 1187977)) (node (lf 12819226795) (lf 138548666662936) (lf 12819226795) (lf 12819226795)) (lf 1663051) (lf 57731273498665)) (node (node (lf 101715094462613) (lf 3490133) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524279119913) (lf 123158187999296) (lf 66524279119913) (lf 66524279119913)) (lf 6241820693) (lf 62129856897071)) (node (node (lf 87046201075363972919820304) (lf 1089553) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356211743) (lf 131957099724906) (lf 35738356211743) (lf 35738356211743)) (lf 52233044189259) (lf 141303956054201))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 8560118005452542083208) (lf 11275477032) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8412670172895966150788) (lf 106390194929471084095471648)) (node (node (lf 46731190542357) (lf 3375413) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783085) (lf 138549740404776) (lf 106114751783085) (lf 106114751783085)) (lf 663629) (lf 66527500509225)) (node (node (lf 10404368998033204142098) (lf 3408225) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 864792845495894168) (lf 136352864600136) (lf 864792845495894168) (lf 864792845495894168)) (lf 122610110881991) (lf 131407411994831)) (node (node (lf 11476967587) (lf 14227767301) (lf 11476967587) (lf 11476967587)) (lf 105015911309487) (lf 53332555816989) (lf 1794235))) (node (node (node (lf 630801) (lf 3195149) (lf 630801) (lf 630801)) (node (lf 129204361715875) (lf 14630920282) (lf 129204361715875) (lf 129204361715875)) (lf 127007083520195) (lf 9445746397716005126304)) (node (node (lf 47832447000599) (lf 3178813) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638441930775) (lf 17046683700) (lf 34638441930775) (lf 34638441930775)) (lf 6375989319) (lf 128108474212521)) (node (node (lf 12684894365) (lf 3375473) (lf 12684894365) (lf 12684894365)) (node (lf 35738222026805) (lf 126458199326806) (lf 35738222026805) (lf 35738222026805)) (lf 48934106505241) (lf 8657969201)) (node (node (lf 25841275035683) (lf 16643981317) (lf 25841275035683) (lf 25841275035683)) (lf 35738221944865) (lf 139103322218701) (lf 14093889002892771967038))) (node (node (node (lf 9961593105864873607174) (lf 3277079) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 17046839422) (lf 12685025453) (lf 12685025453)) (lf 99135164195684672269221896) (lf 1612349146718330918)) (node (node (lf 6715326495144419672198) (lf 3162439) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 104465886920854) (lf 109963645616186) (lf 104465886920854) (lf 104465886920854)) (lf 62128917192783) (lf 7584178253)) (node (node (lf 12819095707) (lf 3539321) (lf 12819095707) (lf 12819095707)) (node (lf 106115557187741) (lf 128657893703776) (lf 106115557187741) (lf 106115557187741)) (lf 136904298930391) (lf 991317)) (node (node (lf 127005338443943) (lf 12214919222) (lf 127005338443943) (lf 127005338443943)) (lf 106115557105825) (lf 52232909938719) (lf 70927023743073)))) (node (node (node (node (lf 1597603) (lf 141304224751841) (lf 1597603) (lf 1597603)) (node (lf 101716168335525) (lf 15704580202) (lf 101716168335525) (lf 101716168335525)) (lf 97926681115943859833552900) (lf 9371954918371161194654)) (node (node (lf 1204243) (lf 3260711) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 102265856147496) (lf 16040583343) (lf 16040583343)) (lf 12175328513094859710530) (lf 66527500755017)) (node (node (lf 6789122479188201341064) (lf 3473751) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524816023577) (lf 131954281152576) (lf 66524816023577) (lf 66524816023577)) (lf 121510330671253) (lf 61030076833871)) (node (node (lf 123705863938201) (lf 11274616837) (lf 123705863938201) (lf 123705863938201)) (node (lf 34638576148527) (lf 136355548954736) (lf 34638576148527) (lf 34638576148527)) (lf 1558297154291458074) (lf 140754200232120))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (node (lf 32438747504683) (lf 12215001142) (lf 32438747504683) (lf 32438747504683)) (lf 56629748359235) (lf 141302345490653)) (node (node (lf 117108525670547) (lf 3506485) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833321) (lf 12885426228) (lf 132503030833321) (lf 132503030833321)) (lf 13758980293) (lf 128108608659625)) (node (node (lf 102815008776339) (lf 3514795) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 119860995244116) (lf 1531963) (lf 1531963)) (lf 122060287959190) (lf 9372026984762366017742)) (node (node (lf 29139809902627) (lf 14630469637) (lf 29139809902627) (lf 29139809902627)) (lf 140200551833759) (lf 68725987057749) (lf 8389369917))) (node (node (node (lf 9887797121271134814212) (lf 3326221) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053944579064422562) (lf 15302008932) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 118211393151171) (lf 6778560549)) (node (node (lf 84022336846697872777953286) (lf 3375425) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1396149973103861798) (lf 116560447045686) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14027448523) (lf 136904835670185)) (node (node (lf 14832607389) (lf 3506545) (lf 14832607389) (lf 14832607389)) (node (lf 33539064504365) (lf 138552827412566) (lf 33539064504365) (lf 33539064504365)) (lf 53332287332377) (lf 132507192074449)) (node (node (lf 56628003282983) (lf 17046683653) (lf 56628003282983) (lf 56628003282983)) (lf 96716463925156082222497824) (lf 8265136760400524181660) (lf 141304358887647))) (node (node (node (lf 1302663) (lf 3473689) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 102264782405656) (lf 3288719399) (lf 3288719399)) (lf 99135754527527676485861384) (lf 131407277777095)) (node (node (lf 18143619768341) (lf 3375433) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339772813337) (lf 123157785346106) (lf 31339772813337) (lf 31339772813337)) (lf 101553901283135817486237712) (lf 8389533797)) (node (node (lf 14966841503) (lf 3359103) (lf 14966841503) (lf 14966841503)) (node (lf 139101174472877) (lf 139653010145376) (lf 139101174472877) (lf 139101174472877)) (lf 136903762043033) (lf 1024053)) (node (node (lf 127005875298467) (lf 12886007872) (lf 127005875298467) (lf 127005875298467)) (lf 9445602264933595545776) (lf 69825364418591) (lf 70926889590881))))) (node (node (node (node (node (lf 286725) (lf 70926621089889) (lf 286725) (lf 286725)) (node (lf 8486322024707295297670) (lf 14362001415) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4765294659) (lf 140202833862871)) (node (node (lf 1695919) (lf 3277083) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 119856968712216) (lf 7449468967) (lf 7449468967)) (lf 128107132035269) (lf 127558852591782)) (node (node (lf 84626873552489231146975240) (lf 3539273) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339772715033) (lf 136351925076026) (lf 31339772715033) (lf 31339772715033)) (lf 132506252353737) (lf 13429788193593710182444)) (node (node (lf 53330676293663) (lf 3506559) (lf 53330676293663) (lf 53330676293663)) (node (lf 1135011022429847708) (lf 138553766936676) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 119311307448473) (lf 2039929))) (node (node (node (lf 303109) (lf 141303956250849) (lf 303109) (lf 303109)) (node (lf 101716705222821) (lf 16912449543) (lf 101716705222821) (lf 101716705222821)) (lf 117111747322053) (lf 70925010329693)) (node (node (lf 10403094675) (lf 3457321) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446959) (lf 119858042454056) (lf 62126769446959) (lf 62126769446959)) (lf 1053962173398221003) (lf 62129454227497)) (node (node (lf 1269787) (lf 3440987) (lf 1269787) (lf 1269787)) (node (lf 101717107875993) (lf 117661166649416) (lf 101717107875993) (lf 101717107875993)) (lf 1761367) (lf 69826438291503)) (node (node (lf 8265006124671624773776) (lf 12214902838) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 69823216672815) (lf 139654889193596) (lf 69823216672815) (lf 69823216672815)) (lf 14967070923) (lf 2072795))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736874783114616866) (lf 13422362641) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630151012419) (lf 141302345490593)) (node (node (lf 954848893111279748) (lf 3506487) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 8855301943827497320592) (lf 15033172020) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 990906280989769924) (lf 136904835915945)) (node (node (lf 4093911069) (lf 3457383) (lf 4093911069) (lf 4093911069)) (node (lf 1414164371881812010) (lf 131955623329876) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 53332287348821) (lf 9372022478413690945710)) (node (node (lf 125905424130211) (lf 15301910628) (lf 125905424130211) (lf 125905424130211)) (lf 9371810785588483047582) (lf 139103322218715) (lf 2089087))) (node (node (node (lf 1679517) (lf 3293455) (lf 1679517) (lf 1679517)) (node (lf 4094042157) (lf 16107044881) (lf 4094042157) (lf 4094042157)) (lf 8486430125394151096454) (lf 127558718357668)) (node (node (lf 100615985504407) (lf 3522881) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091735) (lf 126456051843126) (lf 105015777091735) (lf 105015777091735)) (lf 16040714443) (lf 7449960491)) (node (node (lf 4228112407) (lf 3342709) (lf 4228112407) (lf 4228112407)) (node (lf 68723839311925) (lf 128657491050586) (lf 68723839311925) (lf 68723839311925)) (lf 66526963769369) (lf 1153054011731804336)) (node (node (lf 88858040197222780681601030) (lf 10200743943) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691421857) (lf 53332690001999) (lf 70927023841401)))) (node (node (node (node (lf 1335429) (lf 141304359002361) (lf 1335429) (lf 1335429)) (node (lf 89462576903014139050622984) (lf 15033171975) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13356277955) (lf 122610245099727)) (node (node (lf 270353) (lf 3211553) (lf 270353) (lf 270353)) (node (lf 12819243183) (lf 128653061865496) (lf 12819243183) (lf 12819243183)) (lf 8560262138234951729288) (lf 62129454243941)) (node (node (lf 84628054252200188107194376) (lf 3211601) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35737953542169) (lf 116561118134336) (lf 35737953542169) (lf 35737953542169)) (lf 8855446076609906933904) (lf 62129856929871)) (node (node (lf 53330676293657) (lf 1089543) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356244527) (lf 136354877866086) (lf 35738356244527) (lf 35738356244527)) (lf 136903761928345) (lf 8120901689))) (node (node (node (lf 1351813) (lf 9482770506746634698944) (lf 1351813) (lf 1351813)) (node (lf 101716705222793) (lf 10200743953) (lf 101716705222793) (lf 101716705222793)) (lf 7822338331541218279556) (lf 70925010313297)) (node (node (lf 29138736029715) (lf 3260715) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446953) (lf 128654135607336) (lf 62126769446953) (lf 62126769446953)) (lf 630859) (lf 66528037642313)) (node (node (lf 50031738740763) (lf 3277149) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184553) (lf 126457259802696) (lf 136902151184553) (lf 136902151184553)) (lf 1540279456911376406) (lf 132507192058063)) (node (node (lf 2886000675) (lf 12885991488) (lf 2886000675) (lf 2886000675)) (lf 106115691372719) (lf 53332555817045) (lf 2089147))) (node (node (node (lf 7379454313395251101828) (lf 3383707) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102815948431523) (lf 14362001425) (lf 102815948431523) (lf 102815948431523)) (lf 98531217785703672605851654) (lf 9445746397716005191888)) (node (node (lf 47830433718291) (lf 3440955) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557072917) (lf 16107044916) (lf 3557072917) (lf 3557072917)) (lf 6376005711) (lf 132506789388457)) (node (node (lf 10537361557) (lf 3309933) (lf 10537361557) (lf 10537361557)) (node (lf 12685107371) (lf 119861129461846) (lf 12685107371) (lf 12685107371)) (lf 66526963769431) (lf 7584210993)) (node (node (lf 1026915284114751620) (lf 15704563818) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 35738356260897) (lf 123709890928845) (lf 1720445434923434046))) (node (node (node (lf 385041) (lf 3162391) (lf 385041) (lf 385041)) (node (lf 11611234469) (lf 16912449553) (lf 11611234469) (lf 11611234469)) (lf 1646665) (lf 61029942616103)) (node (node (lf 118208171532435) (lf 3227973) (lf 118208171532435) (lf 118208171532435)) (node (lf 104465954168982) (lf 138550679928886) (lf 104465954168982) (lf 104465954168982)) (lf 8781650092566125297862) (lf 130857655943338)) (node (node (lf 12819112095) (lf 3449251) (lf 12819112095) (lf 12819112095)) (node (lf 95509714816837451367415836) (lf 139652607492186) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 136903762043093) (lf 1153054011328954544)) (node (node (lf 100616656707747) (lf 425991) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744801) (lf 69825498701855) (lf 70927023808625)))) (node (node (node (node (lf 1597575) (lf 141304358969569) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860678582280) (lf 15435874311) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1613893) (lf 140202699579551)) (node (node (lf 1319057) (lf 3162407) (lf 1319057) (lf 1319057)) (node (lf 16040452267) (lf 139648178307096) (lf 16040452267) (lf 16040452267)) (lf 58829979623499) (lf 66528037642343)) (node (node (lf 101715631349911) (lf 3359063) (lf 101715631349911) (lf 101715631349911)) (node (lf 66524279119897) (lf 125357211287616) (lf 66524279119897) (lf 66524279119897)) (lf 12544200349672429617172) (lf 69826572574799)) (node (node (lf 106113677910169) (lf 1187973) (lf 106113677910169) (lf 106113677910169)) (node (lf 69823350956087) (lf 136355146301546) (lf 69823350956087) (lf 69823350956087)) (lf 51133398212635) (lf 136904835801273))) (node (node (node (lf 188423) (lf 3195139) (lf 188423) (lf 188423)) (node (lf 8560118009301034123400) (lf 426001) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1630279) (lf 106390194929471083827036192)) (node (node (lf 46732801155093) (lf 3391797) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783081) (lf 139649252048936) (lf 106114751783081) (lf 106114751783081)) (lf 6241755205) (lf 132506789404901)) (node (node (lf 87421711769747) (lf 3440993) (lf 87421711769747) (lf 87421711769747)) (node (lf 1116998273120780440) (lf 138551887888456) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 122610110881943) (lf 131407411994799)) (node (node (lf 11476983971) (lf 14228168788) (lf 11476983971) (lf 11476983971)) (lf 105015911309471) (lf 68725718605909) (lf 1144052859522465978))) (node (node (node (lf 237573) (lf 3244301) (lf 237573) (lf 237573)) (node (lf 837765199746654370) (lf 15033171985) (lf 837765199746654370) (lf 837765199746654370)) (lf 118211393167559) (lf 9445746397715736690848)) (node (node (lf 47830836371475) (lf 3277117) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772698647) (lf 102266795671606) (lf 31339772698647) (lf 31339772698647)) (lf 7449731143) (lf 136905372803273)) (node (node (lf 14832378013) (lf 3441009) (lf 14832378013) (lf 14832378013)) (node (lf 35738222026797) (lf 128657222615126) (lf 35738222026797) (lf 35738222026797)) (lf 66526426882073) (lf 7583965233)) (node (node (lf 30239321546787) (lf 16644087928) (lf 30239321546787) (lf 30239321546787)) (lf 70922862567457) (lf 139103322218653) (lf 1720444884026638398))) (node (node (node (lf 1302673) (lf 3375385) (lf 1302673) (lf 1302673)) (node (lf 12684992677) (lf 92369177608216) (lf 12684992677) (lf 12684992677)) (lf 99135754491495030974873608) (lf 1612345848116068390)) (node (node (lf 7895918115861830975622) (lf 3227975) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 116560715481146) (lf 1515577) (lf 1515577)) (lf 53331750395977) (lf 7584178221)) (node (node (lf 14966579355) (lf 3187075) (lf 14966579355) (lf 14966579355)) (node (lf 139101174472891) (lf 131956428636256) (lf 139101174472891) (lf 139101174472891)) (lf 123709622509721) (lf 991285)) (node (node (lf 127005875314855) (lf 12482723847) (lf 127005875314855) (lf 127005875314855)) (lf 141300197728417) (lf 69825364451407) (lf 70927023743041)))) (node (node (node (node (lf 873787397950718084) (lf 141304224751809) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716705222823) (lf 16107044871) (lf 101716705222823) (lf 101716705222823)) (lf 117111478853827) (lf 9371954918371161129118)) (node (node (lf 1543675923) (lf 3309863) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 105564391079976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416455883) (lf 66527500754985)) (node (node (lf 7969714099905612644488) (lf 3490135) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524279021593) (lf 136352327729216) (lf 66524279021593) (lf 66524279021593)) (lf 120960776315076) (lf 61030076833839)) (node (node (lf 123708011454621) (lf 11275378728) (lf 123708011454621) (lf 123708011454621)) (node (lf 34638576148511) (lf 138554572243056) (lf 34638576148511) (lf 34638576148511)) (lf 1558296054712582170) (lf 136904768684216))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 12482723857) (lf 58827831877675) (lf 58827831877675)) (lf 47834058006599) (lf 123710025212065)) (node (node (lf 117108525703317) (lf 3359031) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607917) (lf 13422362676) (lf 132504104607917) (lf 132504104607917)) (lf 14832738507) (lf 136905372803303)) (node (node (lf 837756402579759250) (lf 3539297) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638710399003) (lf 123159530176596) (lf 34638710399003) (lf 34638710399003)) (lf 118761685827734) (lf 9372026984762366017710)) (node (node (lf 29140078370853) (lf 14630821978) (lf 29140078370853) (lf 29140078370853)) (lf 7084410014100092207262) (lf 68725987057741) (lf 17249050845))) (node (node (node (lf 1286289) (lf 3162383) (lf 1286289) (lf 1286289)) (node (lf 1417261) (lf 15435874321) (lf 1417261) (lf 1417261)) (lf 127007486173379) (lf 6778560549)) (node (node (lf 84023517546408279781031942) (lf 3408193) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1396149973103861782) (lf 117659958689846) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14027448519) (lf 8855486620552901755048)) (node (node (lf 1302559) (lf 3539313) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 139652339056726) (lf 33539064504349) (lf 33539064504349)) (lf 48933972287513) (lf 132507192074417)) (node (node (lf 56628540153895) (lf 17046741118) (lf 56628540153895) (lf 56628540153895)) (lf 96718788228421268288241712) (lf 9298167940976811278492) (lf 141304358887615))) (node (node (node (lf 1433735) (lf 3490073) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 105563317338136) (lf 4228259887) (lf 4228259887)) (lf 114912455614661) (lf 131407277777063)) (node (node (lf 18143619768329) (lf 3408201) (lf 18143619768329) (lf 18143619768329)) (node (lf 66524279136309) (lf 125356808634426) (lf 66524279136309) (lf 66524279136309)) (lf 101553901350691461298487312) (lf 7584129101)) (node (node (lf 8191210140627843104918) (lf 3383707) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472861) (lf 126459138850916) (lf 139101174472861) (lf 139101174472861)) (lf 123709622493385) (lf 827477)) (node (node (lf 127005875364007) (lf 13422362631) (lf 127005875364007) (lf 127005875364007)) (lf 9445602264933595545760) (lf 123710025195735) (lf 70926889590849))))) (node (node (node (node (node (lf 548869) (lf 70926621089857) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 14362402902) (lf 1384489) (lf 1384489)) (lf 5033730115) (lf 123710025162911)) (node (node (lf 927837191354318982) (lf 3522845) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449600047) (lf 123155503644696) (lf 7449600047) (lf 7449600047)) (lf 128107668906181) (lf 1071984270166769830)) (node (node (lf 84628054252200188107210772) (lf 3162443) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524279136297) (lf 138550948364346) (lf 66524279136297) (lf 66524279136297)) (lf 8265082710607389065360) (lf 1957999)) (node (node (lf 35736342732825) (lf 3539327) (lf 35736342732825) (lf 35736342732825)) (node (lf 1135012671898615964) (lf 139653278580836) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 136903762026649) (lf 8658034777))) (node (node (node (lf 565253) (lf 141303956250817) (lf 565253) (lf 565253)) (node (lf 128104984289445) (lf 16912539772) (lf 128104984289445) (lf 128104984289445)) (lf 125907840344261) (lf 53332690051105)) (node (node (lf 10403111059) (lf 3506473) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 123156577386536) (lf 35737416605737) (lf 35737416605737)) (lf 5436448843) (lf 66527500738633)) (node (node (lf 32437539397651) (lf 3490139) (lf 32437539397651) (lf 32437539397651)) (node (lf 136901614297257) (lf 119860189937736) (lf 136901614297257) (lf 136901614297257)) (lf 1540282755513507910) (lf 132507192090855)) (node (node (lf 8265006124671624741008) (lf 12482723845) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823216672799) (lf 14967070875) (lf 2072763))) (node (node (node (lf 110512261243017) (lf 3482023) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218878664867) (lf 13422960712) (lf 96218878664867) (lf 96218878664867)) (lf 56630687883331) (lf 123709890961617)) (node (node (lf 1237015) (lf 3522871) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497287824) (lf 15301640244) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1695823) (lf 128108608430249)) (node (node (lf 6241394717) (lf 3506535) (lf 6241394717) (lf 6241394717)) (node (lf 1414164371881811994) (lf 136353669906516) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 48934106603593) (lf 1974385)) (node (node (lf 125905692565667) (lf 15435874309) (lf 125905692565667) (lf 125905692565667)) (lf 9371806279240076607646) (lf 121510733455565) (lf 70927023726655))) (node (node (node (lf 1679533) (lf 3326223) (lf 1679533) (lf 1679533)) (node (lf 401453) (lf 16107315312) (lf 401453) (lf 401453)) (lf 8486466154191170060422) (lf 15369535652)) (node (node (lf 118208171548823) (lf 3547567) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107859607) (lf 128655075131446) (lf 101717107859607) (lf 101717107859607)) (lf 14966972615) (lf 7181262891)) (node (node (lf 86441664369572614550798358) (lf 3252619) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311917) (lf 131956025983066) (lf 68723839311917) (lf 68723839311917)) (lf 66526426767385) (lf 1085498367650955440)) (node (node (lf 88859811084653856798556166) (lf 10201653272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691389089) (lf 69825498701911) (lf 70927023841393)))) (node (node (node (node (lf 1597573) (lf 141304359002337) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678582308) (lf 15033491552) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13624713411) (lf 140202699612375)) (node (node (lf 401425) (lf 3277089) (lf 401425) (lf 401425)) (node (lf 16040468655) (lf 131951596797976) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443769480) (lf 66527500755045)) (node (node (lf 88520954929301) (lf 3391829) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524816023605) (lf 117660629778496) (lf 66524816023605) (lf 66524816023605)) (lf 8855446076609772716176) (lf 62129856929839)) (node (node (lf 87045020344130017658339344) (lf 139269) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356244511) (lf 138553901154406) (lf 35738356244511) (lf 35738356244511)) (lf 8265118743802991411352) (lf 13872528070709319761976))) (node (node (node (lf 1613957) (lf 9482770504547611443392) (lf 1613957) (lf 1613957)) (node (lf 6789194545579406164104) (lf 10201735192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412634141899923931268) (lf 106390194929471084095537232)) (node (node (lf 46731190509587) (lf 3178801) (lf 46731190509587) (lf 46731190509587)) (node (lf 91882494582086001678942224) (lf 131952670539816) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5436448837) (lf 66528037642281)) (node (node (lf 50031738707987) (lf 3318163) (lf 50031738707987) (lf 50031738707987)) (node (lf 136902151184537) (lf 128656283091016) (lf 136902151184537) (lf 136902151184537)) (lf 12617996333166656798742) (lf 132507192058031)) (node (node (lf 1306066984232058915) (lf 13422362629) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115691372703) (lf 53332555817037) (lf 1925339))) (node (node (node (lf 237585) (lf 3227913) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 14362484822) (lf 129204227498147) (lf 129204227498147)) (lf 98531217821735768159698950) (lf 8302034753247350751392)) (node (node (lf 30238650343447) (lf 3506491) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363464596172608667668) (lf 16643981364) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449747535) (lf 136904835899593)) (node (node (lf 14832345243) (lf 3342701) (lf 14832345243) (lf 14832345243)) (node (lf 855787295844155546) (lf 123159664394326) (lf 855787295844155546) (lf 855787295844155546)) (lf 53332287348761) (lf 62129856913457)) (node (node (lf 1026915284316102788) (lf 16107044869) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 35738356162593) (lf 139103322218709) (lf 1720445434923302974))) (node (node (node (lf 647185) (lf 3211543) (lf 647185) (lf 647185)) (node (lf 12684992683) (lf 16912621692) (lf 12684992683) (lf 12684992683)) (lf 57729796874311) (lf 61029808136231)) (node (node (lf 118209782145171) (lf 3260741) (lf 118209782145171) (lf 118209782145171)) (node (lf 101167352037526) (lf 139650191573046) (lf 101167352037526) (lf 101167352037526)) (lf 1712209) (lf 7584178277)) (node (node (lf 14966595743) (lf 3473785) (lf 14966595743) (lf 14966595743)) (node (lf 95509714830349899516968988) (lf 125359358771296) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 119311441764505) (lf 1024121)) (node (node (lf 127004935774371) (lf 1105972) (lf 127004935774371) (lf 127004935774371)) (lf 106115557171377) (lf 52232909938767) (lf 70927023808609)))) (node (node (node (node (lf 1335443) (lf 141304358969537) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678565896) (lf 15436144742) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55530505183301) (lf 9371954918371161194702)) (node (node (lf 1450129) (lf 3211559) (lf 1450129) (lf 1450129)) (node (lf 12819226791) (lf 11274715176) (lf 12819226791) (lf 12819226791)) (lf 58829979639883) (lf 62129454243913)) (node (node (lf 119307280507017) (lf 3408215) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953443865) (lf 126456722931776) (lf 35737953443865) (lf 35737953443865)) (lf 121510599237829) (lf 69826572574767)) (node (node (lf 123705863954585) (lf 10200743941) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823350956079) (lf 138554169589866) (lf 69823350956079) (lf 69823350956079)) (lf 52232909840411) (lf 140754200363224))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 8560118009301034107016) (lf 1187892) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 43435608825923) (lf 106390194929469984315408416)) (node (node (lf 86321931657363) (lf 3424565) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607919) (lf 12214255668) (lf 132504104607919) (lf 132504104607919)) (lf 630853) (lf 136904835916005)) (node (node (lf 102814874558611) (lf 3473761) (lf 102814874558611) (lf 102814874558611)) (node (lf 1116994424628641944) (lf 139651399532616) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 122609976533143) (lf 140203773452495)) (node (node (lf 93469629776035) (lf 14362001413) (lf 93469629776035) (lf 93469629776035)) (lf 140200551866551) (lf 51133398294557) (lf 2072701))) (node (node (node (lf 368645) (lf 3260685) (lf 368645) (lf 368645)) (node (lf 1053937981860438178) (lf 15033573472) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007486189767) (lf 9445746396616225063072)) (node (node (lf 47832446984211) (lf 3309885) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307581975) (lf 105565330604086) (lf 34638307581975) (lf 34638307581975)) (lf 7449862223) (lf 136905372803241)) (node (node (lf 12684861589) (lf 3457393) (lf 12684861589) (lf 12684861589)) (node (lf 35738222026781) (lf 131955757547606) (lf 35738222026781) (lf 35738222026781)) (lf 53332287332425) (lf 62129454063665)) (node (node (lf 56627600613411) (lf 16912449541) (lf 56627600613411) (lf 56627600613411)) (lf 35737953509409) (lf 139103053717709) (lf 17249067247))) (node (node (node (lf 1433745) (lf 3408153) (lf 1433745) (lf 1433745)) (node (lf 846773498580123812) (lf 10200973336) (lf 846773498580123812) (lf 846773498580123812)) (lf 99135754527523827993837576) (lf 13208364209916567142438)) (node (node (lf 7896026205551422750854) (lf 3260743) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 117660227125306) (lf 35737953558581) (lf 35737953558581)) (lf 62128917192781) (lf 8389484645)) (node (node (lf 12819095703) (lf 3219847) (lf 12819095703) (lf 12819095703)) (node (lf 139100906021037) (lf 136354475212896) (lf 139100906021037) (lf 139100906021037)) (lf 136903762043081) (lf 1024101)) (node (node (lf 100617059360931) (lf 12483354682) (lf 100617059360931) (lf 100617059360931)) (lf 141300197630113) (lf 69825364451359) (lf 70927023611969)))) (node (node (node (node (lf 1089541) (lf 141304224686305) (lf 1089541) (lf 1089541)) (node (lf 128104984289447) (lf 16107233392) (lf 128104984289447) (lf 128104984289447)) (lf 125907571876035) (lf 9371954918370892693662)) (node (node (lf 1812127763) (lf 3375401) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 109962437656616) (lf 1450033) (lf 1450033)) (lf 129207314800843) (lf 57731273269289)) (node (node (lf 7969822186296669536392) (lf 3539287) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719529) (lf 138551351017536) (lf 106115288719529) (lf 106115288719529)) (lf 120960776315028) (lf 69826438324303)) (node (node (lf 123708011454617) (lf 425989) (lf 123708011454617) (lf 123708011454617)) (node (lf 69823216705591) (lf 139654083887216) (lf 69823216705591) (lf 69823216705591)) (lf 1558297154224209946) (lf 1153058409375531192))) (node (node (node (lf 1368199) (lf 3326211) (lf 1368199) (lf 1368199)) (node (lf 58827831894059) (lf 12483436602) (lf 58827831894059) (lf 58827831894059)) (lf 56630151028807) (lf 123710025179345)) (node (node (lf 702645114753925252) (lf 3408183) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 132504104607913) (lf 14227767348) (lf 132504104607913) (lf 132504104607913)) (lf 14027432133) (lf 132506789404873)) (node (node (lf 981871590655615122) (lf 3359079) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33539064422427) (lf 125358553464916) (lf 33539064422427) (lf 33539064422427)) (lf 999917878962077846) (lf 8855513644349823500462)) (node (node (lf 55528357437477) (lf 15033171973) (lf 55528357437477) (lf 55528357437477)) (lf 9371810785588751548590) (lf 68725987057693) (lf 17249050813))) (node (node (node (lf 1417361) (lf 3211535) (lf 1417361) (lf 1417361)) (node (lf 3020251173) (lf 15436226662) (lf 3020251173) (lf 3020251173)) (lf 127008023044291) (lf 128108474179749)) (node (node (lf 87421443301523) (lf 3440961) (lf 87421443301523) (lf 87421443301523)) (node (lf 1396146674501730326) (lf 119858981978166) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14966989007) (lf 9150666052579047833768)) (node (node (lf 2214846487) (lf 3195253) (lf 2214846487) (lf 2214846487)) (node (lf 68723570860085) (lf 123159932829786) (lf 68723570860085) (lf 68723570860085)) (lf 66526426865689) (lf 141303419363505)) (node (node (lf 56628003266595) (lf 1187847) (lf 56628003266595) (lf 56628003266595)) (lf 96718788228421268288241696) (lf 1826911) (lf 141304358756543))) (node (node (node (lf 1695879) (lf 3522841) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 109961363914776) (lf 7449485359) (lf 7449485359)) (lf 119310502125765) (lf 131407143297191)) (node (node (lf 31338296188951) (lf 3424585) (lf 31338296188951) (lf 31338296188951)) (node (lf 35737953558569) (lf 126456320278586) (lf 35737953558569) (lf 35737953558569)) (lf 132506252353743) (lf 7584129069)) (node (node (lf 1318945) (lf 3408255) (lf 1318945) (lf 1318945)) (node (lf 864795044787617948) (lf 128658162139236) (lf 864795044787617948) (lf 864795044787617948)) (lf 136904298930389) (lf 827445)) (node (node (lf 6715398561535624495238) (lf 13422878792) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9445602264933595480224) (lf 123710025195727) (lf 70926889525345))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 70926620958785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663433) (lf 14630469639) (lf 26940786663433) (lf 26940786663433)) (lf 5033746499) (lf 140202833862863)) (node (node (lf 1187857) (lf 3408159) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 125354526933016) (lf 11879702699) (lf 11879702699)) (lf 7969930299079227113608) (lf 130857387475110)) (node (node (lf 84628054252196339615170568) (lf 3490127) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279136281) (lf 139650460008506) (lf 66524279136281) (lf 66524279136281)) (lf 8855378520966094717072) (lf 62129856929895)) (node (node (lf 53328528777241) (lf 57349) (lf 53328528777241) (lf 53328528777241)) (node (lf 1564735) (lf 128658296356966) (lf 1564735) (lf 1564735)) (lf 136904298930377) (lf 8121032793))) (node (node (node (lf 1122437) (lf 141303956119745) (lf 1122437) (lf 1122437)) (node (lf 101716168319113) (lf 17046683655) (lf 101716168319113) (lf 101716168319113)) (lf 125908377215173) (lf 70925010329633)) (node (node (lf 84672462880915) (lf 3522857) (lf 84672462880915) (lf 84672462880915)) (node (lf 62125695672361) (lf 125355600674856) (lf 62125695672361) (lf 62125695672361)) (lf 5167996997) (lf 66527500738601)) (node (node (lf 50031738724379) (lf 3539291) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614297241) (lf 123158724870216) (lf 136901614297241) (lf 136901614297241)) (lf 12617996333166656798742) (lf 132507192090799)) (node (node (lf 1335331) (lf 12483338298) (lf 1335331) (lf 1335331)) (lf 106115691405495) (lf 999920078253801626) (lf 2089195))) (node (node (node (lf 6198790635083801870468) (lf 3514795) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102816082665643) (lf 14227767313) (lf 102816082665643) (lf 102816082665643)) (lf 56630687948871) (lf 123709890896033)) (node (node (lf 17044108140563) (lf 3359035) (lf 17044108140563) (lf 17044108140563)) (node (lf 8855301943827363070096) (lf 15435874356) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 5436465227) (lf 136905372803301)) (node (node (lf 6241361941) (lf 3539303) (lf 6241361941) (lf 6241361941)) (node (lf 1414163272302936090) (lf 138552693194836) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 48934106603545) (lf 7584211049)) (node (node (lf 125905692598437) (lf 15436128358) (lf 125905692598437) (lf 125905692598437)) (lf 1581121) (lf 139103053766869) (lf 69826438225983))) (node (node (node (lf 918828892453732484) (lf 3358995) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 368677) (lf 16643981329) (lf 368677) (lf 368677)) (lf 8486466157489772093574) (lf 127558718357668)) (node (node (lf 118209782161559) (lf 3424579) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 131953610063926) (lf 105015642742935) (lf 105015642742935)) (lf 16040714439) (lf 61030076604459)) (node (node (lf 10805829787) (lf 3375481) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311901) (lf 136354072559706) (lf 68723839311901) (lf 68723839311901)) (lf 123709622509781) (lf 1153054011731607728)) (node (node (lf 88859811120685952352403462) (lf 11274616839) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 141300197744825) (lf 53332690001951) (lf 70927023841377)))) (node (node (node (node (lf 1204359) (lf 141304359002305) (lf 1204359) (lf 1204359)) (node (lf 89464347790445215167578120) (lf 15301640199) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 13624729795) (lf 122610245099679)) (node (node (lf 663569) (lf 3391779) (lf 663569) (lf 663569)) (node (lf 11745452199) (lf 136349643374616) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443753096) (lf 57731273498697)) (node (node (lf 84122774184073) (lf 3424597) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638497305) (lf 119859653066816) (lf 31339638497305) (lf 31339638497305)) (lf 1744981) (lf 69826572574823)) (node (node (lf 87046200935750735069642768) (lf 1187845) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823350956091) (lf 139653412798566) (lf 69823350956091) (lf 69823350956091)) (lf 1794139) (lf 141303956185273))) (node (node (node (lf 1105927) (lf 3162371) (lf 1105927) (lf 1105927)) (node (lf 8560081976655523119240) (lf 11274616849) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8412670170696942895236) (lf 106390194929471084095537184)) (node (node (lf 29139004497941) (lf 3309873) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494649641645491191824) (lf 136350717116456) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6241787981) (lf 62129453998121)) (node (node (lf 10404224882845128286226) (lf 3375457) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 136901614182553) (lf 131954818023496) (lf 136901614182553) (lf 136901614182553)) (lf 1540282755446259734) (lf 140203773485287)) (node (node (lf 11208532131) (lf 13422862408) (lf 11208532131) (lf 11208532131)) (lf 140200686117047) (lf 68725987057755) (lf 1925307))) (node (node (node (lf 368657) (lf 3178765) (lf 368657) (lf 368657)) (node (lf 102816082649251) (lf 14630469649) (lf 102816082649251) (lf 102816082649251)) (lf 118210990497987) (lf 9445746397716005191840)) (node (node (lf 47830836387863) (lf 3522875) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 16912449588) (lf 1499191) (lf 1499191)) (lf 5302214727) (lf 136904835899561)) (node (node (lf 10805813397) (lf 3285391) (lf 10805813397) (lf 10805813397)) (node (lf 1548349) (lf 125358687682646) (lf 1548349) (lf 1548349)) (lf 66526426882121) (lf 7584161873)) (node (node (lf 1368103) (lf 16107217008) (lf 1368103) (lf 1368103)) (lf 35738222010401) (lf 123709890928797) (lf 14093889002892771967038))) (node (node (node (lf 647215) (lf 3227927) (lf 647215) (lf 647215)) (node (lf 11879686309) (lf 17046683665) (lf 11879686309) (lf 11879686309)) (lf 99135754527527676485877828) (lf 1612349146718330950)) (node (node (lf 118209782210711) (lf 3342661) (lf 118209782210711) (lf 118209782210711)) (node (lf 855785096552431766) (lf 105565599039546) (lf 855785096552431766) (lf 855785096552431766)) (lf 53331750412361) (lf 8389533803)) (node (node (lf 10671579287) (lf 3506553) (lf 10671579287) (lf 10671579287)) (node (lf 106115557187757) (lf 126458870415456) (lf 106115557187757) (lf 106115557187757)) (lf 123709622509769) (lf 991333)) (node (node (lf 100617059377319) (lf 12214255623) (lf 100617059377319) (lf 100617059377319)) (lf 106115557171361) (lf 69825364451415) (lf 70927023808577)))) (node (node (node (node (lf 1597587) (lf 141304224751857) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 15704342535) (lf 97318121824421) (lf 97318121824421)) (lf 55531042054213) (lf 8265145767599913156766)) (node (node (lf 1712273) (lf 3227943) (lf 1712273) (lf 1712273)) (node (lf 16040452263) (lf 100066832859176) (lf 16040452263) (lf 16040452263)) (lf 58829979607107) (lf 62129454243881)) (node (node (lf 101715631349909) (lf 3424599) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524816023593) (lf 128655746220096) (lf 66524816023593) (lf 66524816023593)) (lf 119311307415701) (lf 69826438324327)) (node (node (lf 123708011454623) (lf 10201636888) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823350956063) (lf 139653681234026) (lf 69823350956063) (lf 69823350956063)) (lf 1558297154291458122) (lf 140754200363192))) (node (node (node (lf 581639) (lf 3227907) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 12214255633) (lf 1400875) (lf 1400875)) (lf 47833655337027) (lf 123710025212121)) (node (node (lf 117108257235091) (lf 3473717) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766697) (lf 12482723892) (lf 106114751766697) (lf 106114751766697)) (lf 761933) (lf 128108608659657)) (node (node (lf 120407060603027) (lf 3490145) (lf 120407060603027) (lf 120407060603027)) (node (lf 1116998273120665752) (lf 117661971955796) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 122060287959238) (lf 140203773452463)) (node (node (lf 1351717) (lf 14362386518) (lf 1351717) (lf 1351717)) (lf 140200551833775) (lf 53332555767885) (lf 8389369917))) (node (node (node (lf 630789) (lf 3293453) (lf 630789) (lf 630789)) (node (lf 1053944579064430763) (lf 15301640209) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127008023060679) (lf 1876069)) (node (node (lf 47832447049751) (lf 3350935) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437260579666835849238) (lf 109963377180726) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 100949364644900102929465414) (lf 132506789159081)) (node (node (lf 14832345237) (lf 3482023) (lf 14832345237) (lf 14832345237)) (node (lf 68723839311931) (lf 136353804124246) (lf 68723839311931) (lf 68723839311931)) (lf 66526963769429) (lf 111225898279995991730552880)) (node (node (lf 30239724216359) (lf 16912523388) (lf 30239724216359) (lf 30239724216359)) (lf 70922862469153) (lf 139103053717661) (lf 17249067231))) (node (node (node (lf 1695889) (lf 3424537) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 100065759117336) (lf 3288719403) (lf 3288719403)) (lf 99135754527527676485877768) (lf 1612349146650951718)) (node (node (lf 1253401) (lf 3342663) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 119859250413626) (lf 31339772813353) (lf 31339772813353)) (lf 62128917192777) (lf 8389484589)) (node (node (lf 14966579351) (lf 3416479) (lf 14966579351) (lf 14966579351)) (node (lf 139100906021021) (lf 138553498501216) (lf 139100906021021) (lf 139100906021021)) (lf 119311441666201) (lf 1024085)) (node (node (lf 127005338427555) (lf 12885426183) (lf 127005338427555) (lf 127005338427555)) (lf 7121298999747529801888) (lf 69825364418639) (lf 70926889590897)))) (node (node (node (node (lf 73733) (lf 141304224686273) (lf 73733) (lf 73733)) (node (lf 101716168335497) (lf 16643981319) (lf 101716168335497) (lf 101716168335497)) (lf 125907840311491) (lf 9371950412022486253726)) (node (node (lf 1234000593027235859) (lf 3408169) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 35737416622121) (lf 116559507521576) (lf 35737416622121) (lf 35737416622121)) (lf 981897982156300482) (lf 66528037642341)) (node (node (lf 7969822190145161576584) (lf 3359067) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115288719513) (lf 139650862661696) (lf 106115288719513) (lf 106115288719513)) (lf 118761551593620) (lf 69826438324271)) (node (node (lf 7084274890716363292816) (lf 1089588) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 69823216705583) (lf 138555109113976) (lf 69823216705583) (lf 69823216705583)) (lf 14967087323) (lf 2089213))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (node (lf 58827831861283) (lf 12885426193) (lf 58827831861283) (lf 58827831861283)) (lf 56630687899719) (lf 141302345490649)) (node (node (lf 7822122132367603810436) (lf 3424567) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7084346957107568115856) (lf 14362001460) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14832771277) (lf 132506789404841)) (node (node (lf 981886983952629915) (lf 3408231) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638576050203) (lf 126458065109076) (lf 34638576050203) (lf 34638576050203)) (lf 122060220711062) (lf 9372026984762365821102)) (node (node (lf 55528894308389) (lf 15033475168) (lf 55528894308389) (lf 55528894308389)) (lf 9371810785588751548574) (lf 105181121517887267174711324) (lf 16980353213))) (node (node (node (lf 1679505) (lf 3244303) (lf 1679505) (lf 1679505)) (node (lf 368683) (lf 15704342545) (lf 368683) (lf 368683)) (lf 127008023109831) (lf 15571132612)) (node (node (lf 100615582834835) (lf 3473729) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437260579666835849238) (lf 123157516910646) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040730831) (lf 1925227)) (node (node (lf 4228128799) (lf 3277173) (lf 4228128799) (lf 4228128799)) (node (lf 35738221977645) (lf 125358956118106) (lf 35738221977645) (lf 35738221977645)) (lf 66526963769417) (lf 132506789224625)) (node (node (lf 56628540137507) (lf 1105937) (lf 56628540137507) (lf 56628540137507)) (lf 96718788228421268019740704) (lf 53332690034775) (lf 1153061708313116862))) (node (node (node (lf 1433759) (lf 3162395) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 116558433779736) (lf 3154468903) (lf 3154468903)) (lf 128106595147973) (lf 130857454854342)) (node (node (lf 48930482233367) (lf 3457353) (lf 48930482233367) (lf 48930482233367)) (node (lf 35737953558553) (lf 128655343566906) (lf 35737953558553) (lf 35737953558553)) (lf 132505178579145) (lf 8389533741)) (node (node (lf 35736342749209) (lf 3441023) (lf 35736342749209) (lf 35736342749209)) (node (lf 1135012671898730668) (lf 131956697071716) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 123709622493337) (lf 696373)) (node (node (lf 8486285992611741450374) (lf 14227767303) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933327044768) (lf 123710025195679) (lf 70926889525313))))))
set_option maxRecDepth 524288 in
private def p2223158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc26281e718961a5c34e89a9139a26b40c5857517e626f202bc1cf07a6274434480ff02fa263c4c48057131a009400f898705aa076c0eb89c517d626b435789cd0d061a04219845f0e0a1ca439689d9010a189c4bc884b11f211c460e807110b620c448484fb031626a44128c3b8f2a30362b588f3981626721e9c69b181a27121e8c883039e03f40b080c500a626340118021003e00044c388f301a2268460289d1133a0f4410a889d113e212c42089791166305c4d2812f185a220417682f1098a20d41908387076a21744d489d900e20a0c16683d30f95305e4ce802300420b341a889a906420bb21e8c1cf134230f413c899d00a62634000898707a201c442e8835110204bc61d8c3f182d0f462628c2d07a22692616cc4705e10f462628c4b13520f441e68c1712f630b2625c98f13120c8417783ad07560212624c7b11371311e4c7898907660ec40424c3f9096231c1a148f3910603f40b080c500a6008c00f8001130e26d447989a101b621b443788351072220442f812f180a27444ce8c451166210444f8c3f042931160118021059a1dfc3bc8351136227544d4856b1887206c620c3210f3130fe0e7899d131a261c13c80711876305c4258c2d187b0e1c1e682ef064226a261dc29d02fa0d3c1e8835d13522754190881b080130b614e817d118e25e41a1834f07a226a41908c2d080130e64d88c37935a30d622b8bfc9867109c2474c3188ea2fbe60888a491e726d444181cf01fe03f40b080c505aa076c0eb89c517de30144e88beb135a26d44e28053131a009400f80050002261c619807110ba217c41a8839110223cc097844d08ea23e442588c706860f444d4899d06ba27543bf877d103630c2619c023004222ac47c88fb109621044bc88b317d20f444d48c2d133a1dfc3be8c31936227042b58c2f8d6a1e52616c7e1102a20944ec89cd0e261f2a610c4751823211c480488384fe220c6088c210d121a5c34e869b139a26b44e8899d0efe1de44d889d50b02205c3ca4c2b8b021e52610c16104820cf407e8c209823220c0b0827f04820cf419f81cf01fe03f4029898d004600840018001130e271460881e7112a225c44c8835107220ec440885f10e204c403880db0bda3084344899d059a22c44258913182930a64d4818b1379309e34486ad139a1a0434187050e5210cc4ec8525184b1f4c611c91712d625fa610c0230042007c10a8bed113d30464e281cf01fe03f40628023004203444da8bef0d1230344e88beb135a1abc4e686810e0a1ca44ec862712f2212c60846278f961f4c3f086270f2a15c44de4c1d89da13bc4de8571104618143294c0d8d121ac44d68c0388ae1a0a5f7c9b5138a26340128023003e00144c38215114a211c4808bef135a22ac23a8071089a217c5fdc96511e52fbe22b8beb17fa300c4e8488382c209fc120833d067e03dc4c4898f003a081402380ff01fa031402980250046008400f80010412220c0988bfb181a26d45f78c171096244c60289d1133a0b343bf877d0ef222cc4d889c113aa210447d8c1d183f26b421f8474983b109c2c086cd09161e5421988190a4a177c4de4c1b8e2e1f2a60cc5ed088e149260bc023004230464588be897df268413f81cf131a008c0108003130e27140f38893112e20c441c885f00e213142f68bef13a2267416688b11166212c420891311f630443608c158a4a304e219868298131df44e04bef931e26245f7878d12ce0bc442589790f9a3022606c27f018a01544c680230042000c00089870a46036c436886f10e220d441c883b1152217c44c824300e2079c38c899d059a22c4459884b108224f447d8c0d182322ac4d64c0d981a303e219866e981b2ff4605c77f136130264ec83b9076e02125fdc16104fe08240e780ff01fa03440ed8bfb180f2744602c7731339300e3b889b097fb15a429d4bfb936a2714120833d131a00940118021003e00144c38beb135a2ff4038885f107223cc2268bfb08e9300601280210bba18945f18bff8a2626c25fec023004222ac5fdc8fb17db21044598be9859a2672455c025003e2fb2441c20904fe01544c68003130e22044418835107621744368895115601c41218be913392fe60c582ab137a27345fbc57117eb1aec5f9c8230f292fc63cf89d497df22b4444805500a626341eb819110060aba5f4c1cf01fe03f401280230042007c16688b11166212c420893d11f62fa406881db136a27143b989d117d626b45f6c475099211e25f5c4570d821a0a5f4c0030002261c06d81e7088e1c64337424180aa014c0018001025e0904441894f11552f9e4bd893c97cb204c2c4879897c715ac29c4bdd89ce2f725f0c73709ce02125efc1ed0d861a0a5eec29901092f6e49e8bd992f622725ebc0d701aa077a5eac67117a723045e8c95712852f2e4278bca979f034416d4bcd83b60b625e5c6fd00b12f26332865f0d9e07225e3c85d10a3016441a8850978b1c1c3384bc38dda2dc2417c82f000d2f060038059105e25cc4274bbf92f622ea5dec39d0f952eee22b853683bf077c0f08bb9800e01c4419897510b92ede42e8070976b039c29d4bb383e61a0a5d8c1b70cc92ebe213865e975b2b1c3498aca97570c3456a4ba997522d342af8b229753152c2a78b26974f0c0456a830d15690c0617d830115712e963b787711679) (q (ReplayFast.packedGroup 6 0x26f460289d118ba0c840128023003e206c3cb87990d1226743bf877d136227042c086cf0d8e26b44cc89cd09ee08445f78478843b08746564cb59352268460289d10642209c4ce8c0b0f3132ce3b689d49963212c4bc87cc995f0c94656c20b133132ae10889988e97008c0108363059a22c43a588b29953228c1ed8ca7908a237a3a5c84b108225e446d87cb0e960f6a652cbd10ce1328e0c589bd02fa263c60289d1133a1df43bc877f138227544d888190afa17343ca864f0caa1b3436384dd0a0e326e214851a991f10a40334c71908a228a3a4c76d17e100164da8005180a27443a489a9191e276464d89a5073a2684190899d0ef21dfc6384c9b933a1de46274c8f933a1de45f84c898d863186195879697f31f8441287c90e2627323a4c9b5018a062c4de862719062762313c16100a600044c3838f072604bc06d888112ea21b2002c9b500ae03f40b080530002261c60289d1000a27143a489990c4e0b644d080db10da20d4440812f17f226a4190899d0efa1dfc6474c298d6a19fa5fcc023003e2fe4105889f11eb267442088b31889189e3a489990046007c45d88bf1096210c44e897f0416084414e8bf90d1226a447a89d90c4e1c143a689cd104a1d8a47ac7491332008c00f820b17f226a41088689102a30ea438c5711077209c3ca47498d8631844de818b13520cac3cb879b103615ac4ea81918eee26c2002cc0513a226d402b80ff01fa058406280530002261c3a489a101b6326c435886d10de21c44ec8831106a20e441d88891102217c47a812f026206444cc8c29137a062c2f089a906420012633cc27116130a6011801f0ae226746228779116627544208819113e1e543448210832326d464d89d900a626341928c29135206442f08005800a1c843e98979109622c4224cc45133900164c68005130e01c439187d312fe210c4a086710cee1a2422487970d2a3222614c325031626f42b88c730f3522e63678c088e93008c00f82d91176212c44e8749133230a4108474985b2230442289431176212c47c8025003e22e43388ca313520cac63386d90daa26b44e6874908f1328e6398c62994315ac3cd4c9f864a325a64ec56b0f312f665ec89789937320c4de818b1352326619083af05d5325e0f982ec992b1f8441187cb19271c3c4e64c918c0a14e2647c9b1138232362b58c8b8d6a1e6a644c825139930a634486970d3a27344d685750f2a208c4128c28990f1a2434b869d139a26b44088c858aea1e52641c57118f132063f68c7f8bc21f3263ec5dd0a7131ee2b38c798c0614e263bc0670852199263ac211113a311e42588bb05b105ee382868080af031402b817b01a2311a635c3510685311e4d08999039e30144e881e3864a0bb20bdc1e3136a015c4cc8123018a30144e88689039e22e40bd89c498030cac15e8232922315c45f9417b81ee26244c7801d17d601240be8c6313520cac0bd48b98d12318c4d4832b0f2e1e6c4128575139a1a544d6489986f2019a0f1c9b500ae26640e780ff01fa05840628053131a000c000898718d6268406d886b10da21c44188835107622244408899025e078c140827f133a1dcc4e88325188a0bbc45888b91096211c463897912220d0c1a889a90322311c1d78c010daa27644e687f10f9931ae4da80571332073c07f8123018a0b5460289d118d631ce3678c6d98da2702638c9b113aa15ac637c81b0f3131b63be899c98d705f407b898f1312007463189a90656319c4e28beb009205ee11982b302f531a63bd89b082f7263c4c4879b0f2e1a0c1f4845f0a6205ec0424c67804a007c3cd87970ae215d440a8825137a26b44ec89cd09ee1c3c23c862718cb309c47c4c63831626f4630c5710f2a317e40c8c5d933a316e3bc89d498b3108428d4c57884e173428d4c55886614fa629c7eb0e1e1e343e58c4d92ce309e4bd8978983b1be44e04883884e198a1e8c43d0cdd01be3b789c080af073c07f80fd02c2031444183d10d12015c06889a100de274461384c5039e26740be8053131a008c0108001130e30744d2812f11020bb4178883506420e1c1da885d13522764038818b050626f46268979109622c41668c5186c6313e3d289d4989b1f4c3e585dd0bde1f843f987e9137227344ea85c309fa194260ec99d182e22c442588c7188e26a40c58351183a26f2623c99d06420bbc1c387970686206c1ae89d4984f26746258c2d135226940c58351182e26f4458884b118e30761a1899d071e27644098795181715f4605406f9342082434481cf02fa263c4c486ad0d361ac44e689c5135a1a0c34084550e0a1ca43968c2d010a27644d2806f112e0a0417883ad1352062c3f789bd0f96140c4bc884b11b20f6c1ab877113aa26c440e85cd0af6195244bc98d0006261c03881e710be0f4e4b2889680df1a6c4e286ad139a268434481cf0d021ca44ec86b1135a1a0c22a8c2d134a263c4c4872d010a148c0be812300a626340018001130e01bc2fb81e711262254418883511122204098858f184e0e1c1c7817b0322188430a405787a21a2444181cf01fa05840628053131a00044c389b507a6274402b89a101b621b44378871133a20d441c883b1102217c44c812f188a22c442588c7183a01c4140834306ba0d444ea89a9187f206c61ec3210f2d30764d081cf07a627443448003130e) (ReplayFast.packedGroup 6 0xe8c1b489d110fe1d244ec487f873a26943b68c4e899b13343e44369935200940118021003e0da40858879108a228c47f8c3b0d12203c10889ad133211e419586d50f3227342b884f713790da64d4802300422674623889f108222cc1668779067601540298001025e21fc41888d106d1311e2a08023003e311c4d68561137a21c43cc8689065632aa623c795101f008c00f86890db232aa335c7950d9a31b21d1c3a313a21db44ea880f0f4a27641ce89a48c4725dc45943a38fc2014c4c68001130e209c40d8815104a26f44ea89d9139a0e8c1ce89a5025e220441a885d00e217a42788bf912f2212c49786310b5e3122169c00502c20314010801f1966311c1698cc3021621cc43a8879109621044228979121a23fc31189d90cd61d244e8466b804a007c66389ad18761a243358475137a10cc30185710a7919ae012801f0d1231cc23c84f71399188e3118c068c5717ec29c4623839e0094010801f198e26b46678cbb0ae215ac4de89b10fe2144c4e6862b0c4631cc23c84710fa619ac21987050d0a2712667c025003e33843e689bd0bba15c4438853d0d1210cc23a4cc78aea331a661ccc300df01bc4e84cc38a8232ee3cc8795065626744cc81db138a1ad46044ca78a82329c2a08c7b0a7626f422b8cc2988f32cc0028cbb188e0bcc181830713322744634c7970f321b3c2b58c69138132ee65980c50a82040463a89d1199e32ec4ec4ccf8a8231d44e88785199d31d6011801f0f321e54195868918ea266266acbbf113932ce0028161018a008400f87e119aa0b4c659810b10e6212c4bc8cd7137a338c670c053131a00044c387cd0f9617a42f082831971335e410882719c132ce12089b108f626b42a08cb319832ff422b89c503b62664660832b0f3533560028cd519ad338e4ec880f102a33864ea876d13a121ee49c887a99af311c17c899c98431f344d68c211305311e010801f0216311c4394cd5818a040466a89d9102a32ec4e84cd58a821f8466742418aba15641204cb393a2158c4de88211965333e66a853888f715842b28241937a209c4e84057934226d400280c500ae090423d8627071232f665e89d888f726844da8ccf08f5329e4d885590ab626f44d6860319ad31e63ca86d30d82334c4e689c50e1e1f2a23dc54105fe11ec4ec8c931362156463c89bc992732ec4e885410046007c63d8795137a1a242b089ad0da61b644e689991012084415588a3194e0f7a23dc3c7192611ec4e84c938a820bfc66e89b10ab626b464987f3139a337e36987949927334c3e687cb0bba14f422b8795138a1b4c6494cdd93122f8c3ca85dd0a76139466987cd19b31fa43f987f513aa27344de86d30d761734231840b0a35333e4d08ccf136930e62b085591871333e17f806f13a233644ea8ccf0321335e22b853c999f333c4ec82ff0fc201bc66b89d099b71c5c33b4ccf85fe01bc4e88cd913aa1f8465f8cce99b31f84406881913b226f42ac89b119af2f8c66ac5dd0f9a334e4bf8843117e0b62668c4230a35333e16c83dd199b22ec4bd88d8848326d402b89a1000a058406282d504812fb65f187950bba32c45f64cb58a8232d2663ccc10f29330e2b089ac996b1e5466089ad0ac2156c65a4cc1839e2fac663447b88f632ca4b4c84312d125be4b9887e8483150417f8cc112de2764661824113a9332e4b48cc992d62372120c7e9048214e446c85dd1961330e0e7854105fe0f1c23d89d10f2a2fb4425897918e627343f987cd0f9617743878be3138a26c45f5855b135931ce35d86d5198627125f6c89d18e511ee2a080f7131e15742b18565136226f44d685cd0a3614745fe853908f6181432a814f033d25be17f802300421e7c4ea8cbf12de2fb2663c9c50db2330e0ed89989983150417f87e11982276403789d11986275412088d9109625e43e685dd17c60642120c053131a00044c383dd07be0d5c13c89a5025e090444088350f621ebc42e85391372272403885dd0e3a12543e6897d198b21044a486e8998733044ec87e105fe20644de855913622f8c2ee87cd12f2212c46c899d07ba0d443d289a480df15042ae85630aca26c44de89ad1966173428d842700dd33063f082ff0046008440689d5197e2fb61ee8bed11b532ee2ae8563196b26c463d89bc901b203440589bd0ac6274202bc9a105fe0014010801f00ae042a26ac7cd09aa1f2a02bc873109622ec06280571976275465a88771086237465f8cc112df1fec400896f13a133061ee8389197932fe1ab8cbd8f56269265dc79f196b27643a6c39305b1015e0b080c505aa015c4ea874d0ff61fa440089d113b225be64189bc8e9b21dc42188dd10e6212c4bc8053131a00044c383dd07be0d5c13c89a5025e220441a87ab0f5e21744ec89c900e21c743e5405790f6211c4b7887710862374439884b12f2014c4c68001130e015c3cf89d90e9a274465a8571137a1fd41ef87cd0f9609e426a85e1197301c4098885d196f25d44404cb590f22114451879518e7328c639899899471a24011801f03b608544e282ab0d7627323a6c7ef07be1f2c3c6829d0e0a1a243a687631399015e3f083df04f2015c4ec880b180d015e3f08053131a00044c387cd0f961354038885d106a220409885e1137a206440e89d1139a1d343c6400581fa03fc02b800501a2328c4d489a1196a))) (q (ReplayFast.packedGroup 6 0x11ee2a080c5020209046618c74848315043f08827102a209423d8241137a27644e689ad136230e45fe845317c6271421985dd06771c3c3e4897912fe212c421889d128208244d08cc10cea203c34b879b06562662104c32118961e6c0e7880e81ff330416c4003936a040407f8541018a2634000898710da26840018209137a22844ec8881070e058c1ca80db10de20e4178885f00e2131419d880d931e26240fd880c9143329c19d48818a8222043f989cd0f2a1aec19d48818a821e641928999067615043ca8023003e1a2435d89cd05560f7c440821490bb25ac450433b841226f42a080f71312007433589ad0ab626c45f1853b0c02118c00b840b0a3e146c2e780bc841315042b080538cd626b2001c86d134226d408080ff00060314000898700a6058c06d899d10de20e442f8209070e26743f08541131a261c1ca838f00e226942628c2d05d6073c19289990416212c4bc8c7d06761f22406cc9101090cee3908713138a273461c88231379082e0118021003e2274458820b07920b32029c80d133a1f845f6899900a6271461c885c80a726743f08053067626f25f6c7e10a820c943cd86d90daa26b44e68561137a1d2c40c89d491a3212c4bc8c7d0f9921b64da886d11a20e241c98cbc91a3040407f8541018a2fb44ec8cb5194e324c4e289b10ab2156c4de89ad0f2a180c36986d90a7a27344cc843311a12fb60808541018a1e545f687f3139a31cc3698c0497db04042a080c5181e331c5f68bf0981f150463c8c0599ba2fc64d6855b136121b64da810100060314436839310192346011801f190e0aac1078bdb0ce521b6436880d93b2203462e488199922282436c7e1133a0cec42ec9bd1032208c4ea874b13990cee2a085610ab226b44d88be30bba1f344be884112421de43be89d51382109c28d85a90b8e16644dc40538fc232544118979139a212c15588d907bd00162f487d08007301c00280030e9203444d080c500a60e1c4ce888113520c8439182ef134a231c19d879705a20c3c42e8999109624f443648c79036316a440c30b05a20cec1b18835989e2692029c00301a22684002874902c2031402982f3106a2764440824313520ebc42e82ef1096267449e830f0f2e21b44cc488180a6205413b4835818a0584002800301a226843a4805305e620d412189a910ba212c49e899d061e26643cb8c890d121b6436a89c5135a273421f887f8e1e19ba436c689039e07cc36c89c5135a10fc339485d85e623e44ce830f13321e5c3448025003e322436c8c1f138920d602982f30fc220d44d48827103620944de89d5139a17943e68979109624bc319862f09ee16e44d689b10b021e6c3668c1c906b090c029421d887e1492029c0230042007c085887310ee21e44258843108a25e446e88a310fe2674168834f00a6276446889a906420ebc1fc82ef053a073c10e879680a7007c010810b10f221144518873109625e443b884311ba21fc4ce88c713520c8402987970f321dfc3be89b1138215f436389bd0fe22732391c3a705d5014e029898d0046007c00089870f9a21b43e585f70bde1c140988881106a217403882830e461c5410589c5139a266435d88f583e61a02468c7ab134a0d5c5f848c7803e00840858873109625e443b884311ba231c3f489d50f4a26944ce835105a1231e43683de90ff1f8443f89a9104e20544de89d9115317943e6487f8fc20f741ef886d13b2202c65f89d490db014c4c68001130e1f343e585f70bde09f465c47498a82154c2a6855113a226f44d68c5f0cd5015e1ee83631339000e602800280ab115c33f400380a60584000898700ae0b3c06d886d106a2204098812f136a001406289d100060cec4ce805505a20bcc187830b133226a464f89c518d21f84413881b102a20944de89d513b227342f085af0e1e18bc313c7c90893309c49742d18046008400f810b059a188c43a4055818a015c4e88003070e2674000805302c2261c16780db10da20d4440812f067626d40118021003e150408082cd1166210444f80550f320c9419089991352189c4ec8ca7138a321c10881cf05e10156000805302c2261c02b82cf01b621b441a8881000603144e8899d0262163c4da80551352189c104c9d9101a316a001c9d100a60584000898700ae0b3c06d886d106a2204098812f10de20e442f89b5000a000c10482f305a230343cc43d9852a02121d1c90f0c6a0da6421893285a308244c689870fc209dc413881b102a20944de89d513b227342f085af0c5e24bc42589790f9e1c4c38a807084ef26a4121c30b13390826010801f021623d443a400393a2014c0b08001130e015c16780db10da20d444081310b1e04bc437883910be22a44358831115a26d400280c50a82040400183210f3201561908827102a11ec12089ad13622ff45f184e50c360eb4175400393a226d402a898d0006261c4d482d1133a31141a888b11166212c42088c7127a25e446d834307ba0f6413b80710412090a169c6bb0f2908262a08055131a0b4c4ec8ca7138a1c643a882ad0efe26c4649853b0412303a169c5f30e3a1f4a168c9a905a627643f082d085a71f8440689d506ae26741ee8c450c46236a168c9a9089226344c388b11166212c420897911b61f2c3e683df0be609f40384057936a00140b089a100ae26a416982d105aa) (q (ReplayFast.packedGroup 6 0x1a2419d40ff93a2267400089950fc21dfc3be8779136227044ea8585102e202c40c881b139a27644de89a901fe26d42f284cd0f361b3436786b5135a26644e28549087e09dc2928369113913363f08023003e0c9c197878f1342266426582ab12f2212c44e82150d5e2ebc4d640ff935200044ca8585018a263c4c4801d17c603fc3cd86cd0d9e012c08f811d029e05b40d140ff818a2f8c2ee8001132a008c00f8327065e26844cc847b055625e4425889d042a09dc35780fe8997179423dc3930f990f2e2f288a90793308c29243b592d6245a1d1c5410f310da64bd89128677328c10842778046007c34b824385560852120c43f0cdd00060008c06841721ac4b988888413132c26641918b9a1f0207fcc371389014e038883f10c9000600082f300a62674187899911721e5a02bc4f70c65014e4ce830b118e26a2001c93d12f623e2000c003018a000406889a1019e014c07f8057135226740c88c0b1379064619087970d121c8c4d28025003e1dfc3be89b11382160436386b5135a27344e284f7087e11e447c88fb1096210449e88b30ce6073c60b405780ae062c4de857d11e5015e4ce82d100ae0d4441a40ff934203fc0c8818b137a05f44ce80250046008400f87990f2a19ac1928689135a26641048215113e229442088471166243448082cd08f20d8c27689d50caa16a42e68bfe84130aac4e686c7181103fe4d080ff032331044d440ff803e00840858879108a23fc45189a1004a008c3cc87950cd60c9434489ad133222ac23a8211042a0a7c21f889680a726843f08053137a209c40c8823102626a44ea89cd13b203fc4ce80230042007c1b182cd0e9622cc1c383cd1082227c17582f1064a073c65640ff9032275441389a9133a015e1b182d080a72684029879101fe015c00f8021021621dc42188dd10e6212c4bc82eb0fc20e1c1ee88a913b2202c1da89d506ae2692029c05301ff062c02bc9a910363172029c01f0042042c43c8845114621dc421893310e6212c4bc87e11342014c4d48815104a0c844ec89cd0f361c8c2f289a50f9a18cc3e48bf9073e13dc3878897101e26b2029c01f0042042c43c8845114621dc421893310e6212c4bc87e11342008c4ce82d106c6275440b880b139a27642f287cd0c661f241c38395079213c438782eb112e32ba000c9b50006031400080fd00a63034179879880a7014c2b8856b0aea26f44d889ad04ee1f840128021103620944ea89cd0b7213dc1d1851280a71f840128021048626a4413881b104a26f44ea89cd00a626c42dc8513121a21044988c7d0c5d014e1798025003e2f8c29d85dd0f3610cc3448053135a13dc23a863306d223f2029c6d913320c3c4ce4001936a303400089b50006031402989a91882268402b82d5004a008c00f866b0a761e643ca89ad08660cac34489991862084202bcc41134232ec63a4053818a000c4da800111e6008c010801f17c614ec2ee84e500a6211443c88b70216062c4de8c7b13b2015c1e58be880a71e54344853b0866009400f88ff08ea014a02bc4330f2a262466c805680df102c23140578f2a1a24012801f0cd63082000c9b5000603140128021003e1f8402b80010ae215ac2ba8791137a26c44d680ff1352206c41289d500de273207fc387004a008400f818b021621d4420890d0a2616e44ea880b13b20e4c17589a08003015c4da8003018a00044d4881b13aa064441289cd102a276440d89d5104e26f43f0898f1312009400f8be30a76177421984e501fe26b427b847111fa210c499862d0b5216bc28d89b90816183c2318085041226840fd8c4a84130e743d889a481ff2f8c29d84e50866177422b833b138900063f089b5000603140128021003e00044ec8813101626f44ea818b021621d443b88411086243449980ff17c626c42dc851281ff1774306862f0b5e26e2000c05702c60e1c3f089b5000603144c68001130e0e3c1c98395134a268406d82eb10de0bc44ce83251072073c4cc885f041601c442584c518fa25e407f89c5101a26f40c58c5105a103fe39087c880af1f844da8003018a0094010801f00ae26a4413881b102a20944de89d513b2273407f856b0aea26c44d6806f8b7213dc289890d108223ec498847100de18b207fc0250042007c07f89ad09ee08244d885b90a26243442088fb126211c431684330bba14f2104c4f7004a007c5f1853b0bba10cc2388cb111f103fe0c88be317fa177427287cd12f225fc4258843113a22fc10480ff1341015e3f089b5000603140128021003e015c2b8856b0aea26f44d889ad0316042c43a887710f221044218845121a24cc47f85130b72275440b89cd09ee18cc238806f8bba315202bc7e10006008400f806f13b2204c40589bd13aa062c08588771086237402b406f936a000c062806f13621f8412089bd10321ddc4ea42418042007c0c5810b11a221ca037c7e1136a000c0628021003e2f8c29d85dd086601bc4d682410216009400f87cd12f2212c47c84750d12318a120ccb110e501be2ee87e10042007c3e68979109621cc085818b137a2064411863913aa273428d84271839000e3a4800300dd040642488a6800726d40808541018a000c4d48241133a31044d0847b05aa311c44e884b127a30ec3bc877d13aa270435a86c70f3e14ec4e289cd13b210cc33bc70f0ced) (ReplayFast.packedGroup 6 0x29fa6a0c1cf05b934fe27f876a9a7b1c5c3e44d3b8dda2d0269cc6d50f2d34de3678796922f25ac48b8528995f0af43b1493d995e24f269ac6d918e934ce36c879a9a63109432f4d2f80e2216c45648f192e623c2696c1f305d134ae5de87cb1a530e3c56a4d2783f20bc2671c0d119c634921dfc17502f22f8a1dec3bf00fe0ef2692c0d10aa214aa4a1c9430f95348e23084db09ce1d92690c5d70baa019a2e9c5d10ba6019a113c229044e123a68fc06300ca0df268ec1790781038e1d680e305d5346e17e8d1987120b6268bc77b1579211634e81db108a19ba1ecc03d07b134562ba8cde9a2709c41be4d118efe1df459e4d0f8ad6147242dc97310b5343620684a09a172d9c2c08b249a1324dc2924d0790221e5263dca59012e025463d4c338b0230ca487c96b121d34163778a6c9a070ed42924d01994e1e8c4184cff92fe21de4b588769287250c4c04cd9902a1e62649c82505a523f64b588fc985b15a45dd4bf18e2e31b2462c8e5118925060208a309063250452c883117e124de5e889189063324c4188cd8920333dc46f483199fe324c4a08a59126e1f0c3d08a611062025c04a807500ee0b4c4804c0b812a024c1c38c0b185a0ffa605c0950126302a67fc7bb192533f6345887f18b61f32631c54918c5324e5368941192533ee4b4878c99eb1ebc12986ea99e71ad43404c738aca1e324a0c941194d30ce3668c32928325046644c33812e02446194c45886614924a0c93714a2183404b809319d629943d08a6119e61a2436686b50d9e291452e8a310e0e33d452a84f719f61e643cf8a650d9a291427b86cf14621ad452e868914e2225c2f087c912fe26044b5895712822554639875714720aac6224cfb8fc2202c40d8a71148217843e482ab19f326043ab8cf792ae255267ac8190ca533ce49b87bb0f2933c634a824098e71a243678c7299df1adc5d74ced8d922eba675c097012a205c63d4c7f871e1f2a49bcc7f14d224dc2be8c3899d31c3c21f8ce787921f22672c0d105fe30ec1c98ce3989e0b6a63fcc7f126d217e42f8070999f1acc32f4c7f8eda1dc453685cd149124de528805b00be17642ed8a550a82025c04a85a9197a29a42c0856b148a29342ef879f126e205c63f88170a82025c04a8a5d087e149448d893913061d9c40b8a71012e025404987050f921f4c3fa83870ed629043c983fe926f29c42ef8a65112e13dc31689371272260c6674ce1887e337629289191287255c4a1866e99b31e7c5384cd78d621e32667cc310f422982664ccbd14d1331e224862e99870e743e68cc198ba0b6a65fc939126d32f63b98a349977197c33c84109973062c61d8cb5996218ba659c6b50cc132c61b4892e8c2f076c16e460d994e183461c807700e6171c2e6861692f325e4657c97b12a132b63b68a6c99571bbc5304c938eea2962306c60d1926329e5368ca38ef228d264fc79b064220aa64ac327023d324e61c807700e6171c2e6861a99231c1c3374c87900613dc2af862c8c1b016c02f86030c1a1e7c2ed484181ce2102422c943108a230416c4c7f8d761daa63dc6c70ed5210e4a0884312fe1f2263cc4570d8215d42464c758aea1e6a639ca3118db076c3384c698aaa318e27b862c987330e45244c5f8fe60e4c669847a98bb25fc45fc96b117d316e4bf8c5592d62502628c7711491313e48d89391185312e3bb8a6c98930aac1094c478efe2922622c321148130ee068852898731dfc51a4c37864a22da618c7090f91132e3fa84ca985b0c8451c4c2183f21a1a60fc1f90d0530760c58056947b1e943d18a3d14a22f1e1c78c7e921b2fc4530890d0dda2f1c53248e3930a0f74424c84911c5305e21f8c0f8e2e19ba606c5e50f91302e1c3839d07fa0dcc51e4c078e2e19c2602c0d117ff0e2416d4bf98f46187a486c90d14c12fc63b78a6897db16a4209852097d31aec40b8796917722ec4bd8872978f025c04a807700ea205c3b587670f3e1aec3a1483392ea20ca4ccc18b07c126365e38070930f034416e491383060e441ef490d8dea29b2482c35107b9213e427805892031d0c3b348318dda2992417c831105d23fe377876b14c923ce11d823f0b32165c093812d092e124c5e048d18fe60e3c3e7438192e624121bfc38100c20dfa463c5010ed522e618e88b783e608ca44cc37b113122ce25e865e91631cb40fb868091570c74174480f88be203a453c4c10855228e00c845d0cfe1a0c39681fc90df21bc4508a9d0d462ca2450c6af0d422a9a437c86f16fd225e53287f114e122261878041021522065ad856b169121be59786a9155921b63cf87a3174217845b3486582d205d41fe484b8ffa1fc45cf879f1741211e394867e908315b429d483f8386198241cc1eb05d920d64ab88fe901f1cac33f480d8c86047a3a5c4210cbd19ae0e782d884ef0e7445440ff87261f2a000c9d101fe19ac1798001132a09dc3cc4749839e0bb2335c0ff13a219ac4ce877d0ef227044ea86cf1036266418489a88cd70bcc00089950f3609de2c288f281ff27440008995133a03fc3bf877d136227042c282770f3113365ed867084ef00044ca8585018a0c9c196832f134226a44cc866b136a1e5434486cd0d6a09dc4d689c5113a10fc266466b8f2a14ec34486b504ee10cc4e2889d099b076c19dc84b127a19ca13bc023003e)))) (q (q (ReplayFast.packedGroup 6 0x36b621084109b572edc37988509b53136c2824da785421d5a6d2c3a1073e26326d1c6bb0f2d36862c28d9f864e1e626cec12d1781366e2c28d8e9b3313dc23b4d978d821e526cac08f011618ca6c9cb6d169e177c5af4a5194a2004c007801111ad36461558988800f001c4774d8f865a1e626c6c6ed1735362e193879684170574093812d031a082c06c4d89831a361e41e888c883300dc267841911ef001c47b4ca583b632926c2cac10bbe2afa65bccb7176d0c5e6c28317061a2a526c2ca9b06222ae26c1cd83060a0c4455a4d83952a0bec54b4d7f9afe36045ae85ef169936062f085e5169535fe5bc8b5b0bbe2daa436c86d16e935f63088613002535ee26e84e5091934a61c4835707b5314e54d86a3163128f627a84f1131928a6068852c944b289454b831b14ed2896183830514e528861498297036928760fb8686943300fc01d853a942b13742854a118aa230ea506c18b0c6127e650289f894130e3c1ce8ad4940b1f344f88d28940327c45738c3115c924364868a5893fb2e5c37a8b8493f32bbc23d8ad293cb27945c886f516fd27d603f861a93e30e743e6461989ee010423b46158c32020430a49ed82ee03ca4e7cc4f05b926fe4df89cf0abe159454249cf964e158c53e49bf96ea2a3c2b08b308123273c4df404b8122012a4f4c9e9152e0bfc53949e9862a0bf453b49e58dde1be45be49e18ef22ad24efca8301a22b724e7c9cf169a154c54249db93ae176c28d49d78a3e055c28d49d381da0baa4e7c54b0ac62a024e5c8d70b5e25724e3c7790df22b124dfcb7516ae153454749bb95862afc2a58acc936f00fc01e8686931706c44c549af94ea0c9c55a49ab8d162aa24d3cae1064e2a1a4d1c581133f1b043cd499b87120bf41ed49978b02264e366879a9323062c18a83e0931709ac0e4498987120bf40ed82d912f733341ed49778fea28f24bac69318a525ce3f38c0c90ff1a2c43f401b939e006a4b5c9b712ed25964d9897492c726ac4b94961934625aa4afc9d712c925764df8962929f274c4b0493993b6257a496c9cb12b924964d7894e9243267c49c491f932e24b248dc9c71249241e4e1892091db266c48f48e7934e246a46bc9bb120d02164c988ec807326444734027804e00e2017c98b005d007600e88d68097009c0254047804e011a024c0270091010e04480310085004e009808480230044042400f801e021200dca1d003525de502801a92eb280400d497393f2006a4b5c9f100352596512801a92c7283400d49619442006a4afca290035257650c801a929f27f400d493993da006a496c9e50035249650a801a9243284400d491f93d2006a48dc9f50035241e504801a91db278400d48e793be006a03dc07b003501e603c801a807f00fc00d403d807a006a01cc039003500be017801a91af262400d407d80fa006a01dc03b0035016646b8058800f235c0034071925a01c242ac94f10a920f64a7883c91cb253c476483792ca20da426c9651099219e4ba8866912725cc449486b92e621aa204c96b081106b64bb81ac919f25dc49048c992ee232242cc97b10b1223e4bd891e829323940a4409f91ca027a443c8e5119d21f6472887c89af24e426b488592722492434c93912351e064af878090cf25743c0486392c61e02430c9610f01135e48384d68813239c20441ad911e06b20b2c88702c905264428148813f21a404f485990ce027a038c86300e12156430807080b3216402c485390a6016241ec85500b1001e41e8006906f20dc00348a38026228a5ebc03317ad077e01a81de9a4700fc6914d51865e35426a2c6cf18c12f861978d4481c70c7c071444d807e2f82157c08d055d0ab604682ac831b022c0c6418f8116063a0e0c0230381036e01980da81b300cc06c41e5806a07920f3c03503cd112e01b844c883300dc2254025804a1062021c01f008513ee04784fa89f3023c27c48a78d9a31d2037c03f00dd212e01688a68a1b200c425450b812e142a234c03f08d1118601f846088cb00fc2324467807e119a231c03f08c510be016842e809700e40254509812e1432282c0970a09141e04b8508817b025c2834029805202f205fc029017d030601480c08583025416042bf812a0afa162c09505890b1e04a82c6833f024c0cf41a581260692023c039008d012601c80488343024c0d04bdd807e2f72078c03b01e103ce01d80f2840300f410041fd807a07f207ac03b01e910ae016842a818700a406142c3812a0b0a0e6c02b0399068e04981a2840700f410141ff807a07fa218c02d086110b6016842c839700ac0e541c9805607226a5c0291a95343625c8d0c9af31b3c3cd4d7783160c2c1ee4d7588be1a1a6b9c76309be1daa6b8c2f9179d35be20586829adb11243194d6b984e1f22609c1cf182522d64b588b49ad3071c330494992ee25226b3c5e51ab53596280865090b7216c038428588ee11e4201841885070a1414182d89ac717ac3e6485780b224b442b4d618bde14926afc5af16711926324876a9abb197c4abc41308dd25564aa89571269356e06882f905ba313c2964d599682355e3778b469aab0af436b8762906720cc00348eb92ca23aa6a9c27b04f20b626a8c6d91a9f162c3ce4d4d9a222af26a5c0a30296030208cc045023135263bc8abc9a8f10cc33f4d45808a162c08f4d4381a2) (q (ReplayFast.packedGroup 6 0xe4617a839101ae0b6a5e0c1bb178117de2fb843b0a49241617a838912093d8e38487ca9ec31b0c3cd4f5f90f623827aec7990f2a1b3c1984f5b8f4a257a45dc10711760b727acc1db087e356a7abc8250da61e7238ec71d10b50e961d280cd05b5234e41e88d29eab1e8c46b4f53839e273a7a8c8c505b93d3e1968be49e9b035c2944f4b977e0b727a4c43f1a4938861c68e20800b1c4c0024f478bbe318a7a2c3df02860f6a673c5f719cd3d0e2ef8f269e8330444704f3f8cfe1a0c39681fc9e7b15e479dc32f0f313ce6155820c9e6f3b94083499b8556266a79ac43f19213cce2a38ce49e6317bc6724f2f843a32c46344f2d8dda006a490c77d12413cae37c801a9d633ac41ee4f2982da068a793c80918c53c962b3851c9e4714ac790c9370ce53c7e00184769e3b076c068843f0d3a01046928919123a31c443e88c5042604241e682de9e3711142238bb89e33140c2464f17881611a278ac77917453c4e0b6819e92bb2954008800f12b93c462b585369e1f0b6c14082dc9e1b10dc2954f0b83e60c941184e61904a3982647c51d0a3e05646474f09808a122a211c4231d553c1e2e6864a9e0b0044009803a9e071c943404f018a7613940374eff8aca15445ab4efd8afa310277dc6c70cbd3be613786609def10a46674ef5811e022423c8a42936717342e885c3106226cc44c8b0a9de717bc5a74ef18a021952777c0a100513bb615d87669dd720740c84ce78e2610ec6734ee9904e366a773c1091dcb21f448e4ee3904e3102160c27105813b863778b929dbf1bb45534ebb871e3aea76ecd0f0a3e172c76dc47f081610b276cc5c10a39381e7038e1a9daf1bb45a94ed58c9e195426e80bc9d7b0c2475e4ed398aa0902768c7c918621c3c5c34e29904e161c7144ecf8c0a180470f4ecd8dda2aaa765c4ed0ca53b260188035141e06fc1084ec7811e02343ab439f873e1c543e54ec58f421e8c5b14ec3829e1952306cec30126025c3068654805b173428e402b805600b43324ec38126025c3294ec189da195275fc6ed17013af61c78ebb1b8e1f3275dc3511bc93ae635d879a9cdb0c547364dfd8ac237f22ddc4f70ac238042dd86330b7a3a4a475c02511d6214a75bc31503160f7a0eac1d50ce13ad637e88509d671b34441484d909a214a758c84912753abe21b85249d5b109c755c5690a353aa62b6851c9d4f09ec10948558b8e14720c7c855031d3a962c589929d471be45b64ea18cc21994366842a9d3f109c28f44a197c6343c05084a0947b023c51e4e9d8a5a0da447c4e9b8d8201524cfc58b133d3256073857919292eee2ba8bba911f223c4974e99871e37061a88dc09d2f0e3c3e64e958c6637b4749c18113193a4627b8e1a9297160472944a18ad6343c28d8e7b0052102c2d380630f5a1384250470192961c02747c43310813a162d88e849b0f18bc316815d031a13d46c34e8d871e3a2e1a88d769d131524743c4f718c605143194e85824e1662741c59909521672740c04108e922360c6885590aa2232257c633095e18ba73fc1fb0d0d39f60fa82e89cf7052c05180289cf30d1473bc8c911b537f602084771bfa11e26ccc037006236644fd4e758d6e0152739c877126539c638a8da687430e841cf8bb69cdf13bc21d84769cdb0e3c7344e6b8b06394a353c6890d4e1ac45628baf157539a61ab818b07b928d651a800f002600444904d5f8b72357a681c43f1a05399e18f8de29ccb058c0af81089cc700444764e59906a11ba4a7c011129d37ae5748e59151d16ee2dd8dea9cc31b1c61e4e5f8e2e2e2a72ec88b176e063472dc4ef0c6539662ee85e51bea2d5a72bc56b0b0a2a0272ac9f713fe366c4f14e53884e146a5e0c1b91781394604e85289c9f15e46f942098bd20822726cacb0e1e2b1a725cac90e122b2a058c0b1021539262f285289c8f2dcc3848b7081b7027406d4e4583b6390e66987ca98fb22f44be82db0f9a031463e4e4182fa100271fc58b1c5138f658f838915d938ee2bc8d9e9c7315dc22b853a9c6f07e422f8e1e9c6b022404682149c670c7c1fc4209841218b2718c5751b2d38be3878b149c5b2dfc3848b7c9c572c5c3848b189c531b343ca4e27950e2d3c706c32d1c1938962c58d969c471b1c3cb4e2186a2060c1ee4e1f8026003c01e4e1d89561ba270dc04108f1386635986609c2f383c1a24e158e4a19fa709c6b50cbd38463848bbc9c1f221c4c24e0d8af21e62705cb6f0e1e2dca5d8c413176138263878bbc9c0f20d443c4e058b6e37aa701cb130d6a2c52700c4f70ac218b26ffc5dd018a2f8a6fec403089537ee2b587949bf3296c509898c9bef062c0844df58ada37ce07385389be307640ea8bb89bdf15b428d4ded8b5a37ae279862c9abb20d46ae4de98826197a6f3c8b30a09379615583da9bc7039c1754de1842a084c0d481e69bbf0aac4c84db59bba13dc6da8ae69bbb2c241908ad69bb72e4427b8b2c9bb31ad43638dbf09ee2e226ebccbf0c59375620981b70cc5374e0fe8dd1835e19826e7ccb118c537366e68b3b0a8a2c9a6e6c5430a922c826e5cc230f9137264548d771b8f21244c24dc58d8e19826e1c39d17993706155830907b536fe35a86cd165536f6196879c9b770e7416d4db992fa1f226dbc4e708c136d61908b189b671e845964db18d662b1a6d7c6b70cbd) (ReplayFast.packedGroup 6 0x81c04b873f0f420e12103c7bd1055025e4868a5900ee1ad46148dfb08c1017e4c78a710126295404a8a4114ca202427b808708d6017c524842b0aaa024c52a807500e601dc1038a6d0dde29844a087ad0e0a025c52842078126295403a807300ee1e843d18a6114a21c2404bc5e10b56189c31640959992243452c8097012a081c36388250ed5081e043805f08d611bc21588ff14e23324209890d14b2024c52a807500e601dc532889709ee081c53087090dde29b440d8c0b0f4635146cd8a51146228b42f086af0ac21f3c129cc651c35081e04388ff08d601dc03a820714e22974532870f0d2a01bc0498a5509ee225c03987ad0f42294453685e10f9225fc4c18c55197e090425a8a4d0a824012103c08700be11ac237842b121a2964664807500ba01dc35a8661040e00543d789dd04a61eb4382849f0dd527764ee87a114d9081e4868a590d6a340402d8085040e15ac687879b065a00a24eec09314aa299427b88ff112e021c02f846b08de10ac5388cc91a0201d403980770f5a294430d85af202a29342a489730e8311247cf446f921a2964043842114923324237881b189511be00c88ff121a2964664808700ea017403b89dd08de25043a086b50cc232240e44941881a006403a805d19e911be0498a551992277453284f7121a296404384211492155420588ff082601d403b873f185229745d9869508de11e421f8a4d1c1a35144a08a2c976723fc530809314aa225c53288f9184e2ecc68249dd921a31ea47fccc9102a025c04a89dd0f3e1e9c53688ff14c12776664890d14b21b1c4c7c79f1956299225ac5e10b5e18b2153c041062a0852103c077003206bc2308682810f021c486865f14b1021e65e8a69187229340498a550a92243452c86b514ba10fc34486c714ca1b3c518808714e201dc03a8073040e251443485250bbe1ea45284207810e29c479a87a714c1021e21f809314aa13dc2a489dd010e263c3f885e50e1e3f4c497895111f23a1c319875708ee11bc15082ab054e12d4020820710a219d472e8bd102be26043e8501b8bca30c280cc5490439405e00a80289873340465e8a691f9630e2655c7a7195629b25d9c79f14e2024c52a807500e601dc5308c310bc22eca80acd0f01422f8a809c3931f6d05ee0e7817aa02319d4807cf51128d40364128dbc91a720546cd436b91a60daa805c015018124363ba890d14d94026389875699ab0b7466a8210a00f005c0145005812601cc03b85370f5a186a32cc6a900820c540c582ab09ee18cc499885d11fa085432c8e1a83cf22540f3500384ca09a41f04e5b8bd2396a800c5e10f9139262a18e48921b195c3d0890c9fff1bec42d8f4517953ff617e869103b619c47fdc947118a1d3248bc91712fd3fe63fa85e108f53fde20784629feb24bc3194ff39da625fa049c093194d3fc63bc8a349fdf17bc10e42a9864e1e6a151c2a305513fb635a87968bf3033c2fc85289fd70c746964c518d5e090e020831504852fe63848c7e8127024c40c8cc897671e8c528460d8d722eca2e1c2ab07c1024e04b80930b861944306807300ee314453485710f3e2fe2628c79f0b86025c04986510c1a01cc03b87a318a2187a418c393179d170e2e1883098a3159c6284fe984ca0f6a7f3c54f19c13f963be8a349fc71a547e74fe18bde29427efc7731469074615081d104253f761b485f69fb7073c34140f58242047c05080f49e2f123478b848e9fb30d5c5694fd78daa0c943cb4fd595a62c1c5f88afe85030bb414082ea817f055c4258017017d34a63ff8d289cef39dc1a14fd397ce19ba7e8c77f15693f3e2a88ce09f9b1be45704fcb8ad6146a7e4c72b0c0213aa7e3c5030af6192a7e2c6bf1f8707c43404fc195ca1bbc5734fbf902a322251cca390022003c00989609f7b30b461a817701e13eee40f82bd0ed5346658e8b051a322baa7dcc9951456215a48fca2d0022004c007891e9f6f0bd416c45b789ea16dc7cf4fb582aa00a27d9cabb15962afc34a843f19ba3ec63838ac89f5f2a545638ab515962ae455b8ac313130aac40489889f5b2f345a84ecf890a212a154c2a9131900260048ece9e0b00247824c8f8012323a71bc0091c6d387e0048e1e98ef002463b407b801201ea03cc00900f100ee004803a80fb002403e403d801200f250cc009143100fe004803e9a43002469045d38012174a44cc00911312f260048bc880cf00240334fab8bde1f227d4c4b9093d3e9e1358252936f00244db4fa58f4a239a7d1c77b120d3e860a981a08e5f1cbc34349b78e0a1c3c4db891a9f3f179431644d18a5613442944f9d81a204127cdc6d31f33161c3ca4f978b0e365a7cac4dd0a093e4e36a879c9dfb209c77e4f9182de03ca7c7c5ef18613e3635f88f49f1710fc4e1c5df0a49248607781bd8c1e14e2015c0c505e1003606785f10a51002e15281bd04190026004800d001600ac49089c29f1303bc1784f8782d20ffa3a4c0c50e913e162f785289f0703141c382ea9f0317bc3e64f7f8bbe14a27bec8150f2d3dee40d87969e171b0c7854f79863e039c3914281852a07fa13cc28104f20f6a7bbcbbf17993dd6627852a89f7132427d4f7390023dc63cf895e9edf205c1694f6d917e25fc2654f6b85563da627b87569ecf15b428f484d8d7e1a02021c84d00853d961b187e907b5))) (q (ReplayFast.packedGroup 6 0x612778c8291de1429625e84c10ca9428e15e86bf046542863b98ba0a13f07b483f509d8a6e14e422f80e5188d010e0c4818b0085426e3768ae6a1332b9c37c8aeaa12f1ae43404d9d824e3672342c4570d0942565488b9b0c322dda849caff21231bbc580425d83f60bc412e85351439423e3be8906a11b1ac4639508b81ce15cc29c508981ce0c7c17750878dde2e32229c56908a5421628f89d7005135f66be81ef05dd18fe31f86390a35420e76b8b4e88ab1cd422a484d8e52213283dc45d007d097684082f11e3a097483d803aa1030ee47c4507f8d721a0a83ec6ef174541ee22e8686a0f3195430080bca0ef02f432a5075885241ce44c87c0a0e341c45ce49398c7e18f43b34185801e004c49c40b1830a02c2838d06d172d41be15b8256a0db1bb45c247318e661cc4623506b963e20145ce506998e220d41098477053a13b43b450678c2603bc33e853ea0cb117422f800f007d35d60fc80110e6a35d24b5c013001e00444b5506383f638dc29f41c18ac61ab40e0904c89f711d427d8478a0c308cc118826f0585326e64d8066a0a7018c0a780bd0c991a1636286849997136c230427fa0a62d4a12ec7350e6e311a0e0cccb0f1906a60d4827f04ba070282fc6270c611c7638f871ca0bb1c5c522505b858a09d2448c0bb00cd07060f28891038141662f0854d19c9415e36c8581064a1e6a789c6551e26192a82ac5810da6341a829c6ef16a941460fd82e8a09b2024826504f9fce1f22421c7171086301a826c2ab1d6d412e3be8b4e9b6f1a046db8682a0931de455f50478afa41164138798a087094400850418d0e1a0435b846083d707e40f586dc86ef1bbc5a9437186e20dbc033437586ee0dd4033503f892626327f4c3a705d109a61348fe8a07b0bf40e9874c80b71dd43bc8ac48013016c0044c8f80b6323a71bc05b1c6d31de02d8c768023016c008400f80b6003a009c05b002535f602d8d7c9a43016c69045d380b6174a44cc05b1131113602d844c808f016c023404980b601225eec05b17b9019e02d806688ab1154342503b96d23e045d1503980b601dc0078013002200fc34245c580b617242e28066a06f0c642a9878ca06b1e7c3d18b6aa06709cc0e550318646378a4a7c05b0026253a817c4e509d23082816cb9d07262c62815cadf03b62dba814c39305b5250e38786951285409e3278653097e02f2731c05b0026398a538c05b05da1a0c5388680a04b1bbc5c347f7a04a1fdc3fc8b72a04b2dd43fe8b98a0471fdc3fd8b18a0430284078501f887a13bc23b501d852e07f280dc05b0b96173c03350058ef62d1a7fbc7d11fcf316c3384fc98fe63f161c987d09f632bbc3f78b029f5f1ddc55e4893865624dc56587991af2206c4494fa7928a21a42a485e504393e4e2f28ce89f23076c34e8672926f0cac4128f92824b10fc2a88941126e14b2056c4e1081e127a04fc851106602b4092809e98071b146014f1d81da0bc278dc1c314413c1603f808308c23bb600b80f2989705bc6254e8d88be13f47e44e87829e067a737c6b30d0139b60a7864c88a7114c29b4e6991262b2a72ec717159129a636b8a68912732f45624307860e2ad2448c8931121387e3768ac49c0b2aec2a78abe9bf31bbc5644df18c02181451a4d8780b63bb42e94d5f80b61d8c3b082bb0a02174c44c87c09a0b03ac03c42e1873a0b82680c0bd0c9533d61c78ab8915707bc4554ceb8ae214da664c1fb0d0132f637c8ace995b150c2ef862c99570bd45ff4ca795f606fc54c4ca395722adc1ab8fae98f72c04632c6f915f5312e052813a945b2ae455a8a75156e0bfc1c48a2c988f016c0078f0498732b2c7d88ac68b67357c59d85b316b930ce0728538981705f45f041a5834606940a7804502392ece02d80110026003c4af44318916123425e843094e305d45ee43d587aa2b82536c045046929a6022823294cb0a5c03b4a6181de14e203bc05b00ed025e04b8b8294ab154452a483185fe20c252ec7f120351cee02d814b00cd1ce639c80830e7529666ca8d8694ab0bf478e4a4d806e3c6a524c0351be1291634c8fe694831c1c7f14a318fea39b2516c8011cd12236045888c93bb27146fc40058fe200124c7c7f51d1925de2aa8e0492c715247374419880e10624a0c6951e69246e3968fc4921b159c01640db82c2036a47fc4e11fed225e0d88fa688df2e1c3778b8887b3016c008800f0026246a1eac6f915cd081e02d8011001e004c4b140979b1a2e5204ac0a51f21024e55781f31715021e02d83d880ef004470f407583921992039c3271d49016e03b807500e628d44868a5900b6291465e8a691866311a042c39d05b1016e02d8ca680bf35bc215405d8726076c7db405b921a296402d8ceb1991016e04a8a41010e11ac0498a5500e601dc532898f14e2017c02e8a6900b6297403786950e1e328c53687a312ee186c4bf8c5504823c44526405d931e29c40498a5514ca13dc04a8a410abe1aac656809314aa202403a807300ee1e843d1897714c229444bf898113061c242f0896919ee32fc3c6875707aa18ca02dc90d14b2021c02f8421131e0254235809300ea01cc03b8d010d6a198402d882b0f421e8c39f861b18521a0423081af202a021202dc05b1a021f04653405b921a296402f80870842263c04a846b012601d402e805b00ee) (q (ReplayFast.packedGroup 6 0x2b7c5d58aa4826f1e8c09b428b868a2c0a09bc13722361ea41e08083021e0a2c148829505320ef4866865d229a1084213842900f644a428e85310b4a029c171853301be1a1c30e8049127208b42be86dca25302e48a950d3a1a644a43ff8b1e826f446c3d483c101063434087828b0522433432e85a70f464534210842900f604dc8a9c06706fe09d28a8cb0d16122c544a08b18a2370204686911aa29b4534866514f86a20d128a6cc2121771b1c85d514b968e1dfc56751498ef237e28a3cb970dde2e721ddc0830775451638b87d2994f329c55b425784ae169a72ece5d158d450e6b8914198ba1f4a12bc2570a3944fe4128c40a27b182c009800f1431116629c8537188e03b422c803ea27744c474b51398816118289bcb950e2e2e32861d0c3163220045b95135801e006a899c55516994496795895e9757076c5e2430186022ba417a8b1a86030c045d551238fda2dca88ccb9d16f2200c5d050ff87ce43fa12bc0a304ad440e5cd8b1d10122dda880d0cf173d43fe1f28654845343545d18b9b0fe22dda087c7b1021d04ee5d18b9b0fe62c72087c10f0452004414880870276430632e81b4824b2ccc5ca8b8d16b22e6c548812515d528765c48aad165e2b9c5468f5916a90496068812493fb1de456645318a621182114c17902e2448c2d3413b8f5a04ec87f86d321f907361558b12827728740878d0d0f520a2c14c807f224a006400a842d00c6019425e813b0b4e446487f81cd0fc21d9c36d82290f3215ac2be861c839b43fc2ee87a3070e1a244fe81cd0f9a25fc62a9103220107363d185fb0ad6073436a82290f3220ac449877d218144c66e38a3093fb1e8c4fe50ff8f4643fa896c76f0ee62b1250ec299225a11fc50e512d821e343400c842d00ca44643d1912d012d44be3b98ad0a25b1afc0e6512b849e06d2894c7e521a5449e62d8bf0a1af435c5c45125821e447c32e911922471eb468650f59b061e32873c7cd0f96439438790e6a17343d485c51218ef2328a88ecba3223a2e1288fc7a32009447637c8b9ca1832df45c186ef16fd401686090051705446688c911b82f205c42d351198022021c14881b4885f0ee41db8010821f10bc08784272199445e37a8afea22b1e8c6104257829604ea087c0810f62020c3d483c5085e433432e87a304ae043c30585fd0f5a3084879c6c721c1043e3d6808101060f1412b83c121e640bc0878efd21c34384889c77920df2b1c55f8ac315a22b2c55d8fa70935043e36e81eb20de0c741768049021e045428e4ba997522cc45ab854916e943ce0408083078a095c1e08df5009240bc83784a189423c42837c6dd03d60c740da906f045940be3638c21a1e627963bc89e484af020c04080150f5a07e40da902f04ae018409d85a709c2138c61050cd8f4643ea3f1cac30fce2b4224ecba3172a210c5c6449b958e2afc5648941157510be00c842f0cba1f8c24d849d1d4210ac36490cca2231bbc58b510f9682355c5a1510d86ee2d62885cb9322131bbc5cf5105823a047c0a780c0a1db2dbc57e8b15158e3a2c544502b8efe2b2a797c6ef16e12e968158aa48fc710bc32e87b10106020400c87a9078a0f045d287e30d8e3a84190806521da177430585fd0f5a095c0da81cf05ce1e8c03186cd0d9e012c36380150d12438486a90db0182441408e85411e5d441685f8f2f9e5e1ddc5a08843167d3cbe7978b5a8fc71f8c3d690cd8f464332876c081003200543d685a70e7204ec031842b08fe120c2754ba58cba020c00c87ad0d6e07e421581b500ca095a3f1c7b10f5210bc32e80190d121b24359842b01020054031813b00ca020c3d187ad0b4e095c2ee85fd036a073c5d28ba3172a2e343f18842974b2e943f18ba10ff22de25d2c7ad174a43b44218b930ee22d025d2c76d174110be00c842f174a1b4c88251079036025a882c7ad21fb1e8c04b4ba58f5a1e8c5d290fca20731543ba90eea2032ccc5ac8b95182e2e32877cb7d169e2dec60b8b288fc71f8c8778b9e8fc71f8c3f68b76a1ff43f4878c05b21e143f65c98b810dea2e7a87dc05b21d5397e72f8b92a1f32df438b8b7aa1ef0c5c3c650f58eda1ddc5a250f3973e1dcc56749fd93fa2e8a878c76f170543be3f38b74a1db2e2c3b88b3ea1c32ccc8708b9aa1d72e0c3be8acea1d32e8c5ac85e516ed431e8638b4ea1cf2dbc2f28b50a1cb2e745aa85e516e5438e6e3904ca1c32e8c5ac8b9516ee2e347d38940a1bf2d545ce8b891722436486ec71719b93cbe5bc8b3516922e3c2dc8f2ea1b72e745c48843172143665c4843f165d435e3768b86a1ab43545ce87e716e543563f287fd16f1434e5ce87e9163142ee85d877921a31dfc5a350cf9dc22e62866d0b9219a1db477050cd96861dc45cc50cb96ae17945ba50c9856e09d2863c5e516d943163768a86a1871ffc3fe8b10a1831dd43bb8b3ca17f42fc8608a7f0a9a2cea860c5430a8e2a1285fcb4d166e156454050bd8ee22af285dcacf1bf337e456550b9973e1dc45a349e58eda2b323fbc7f717362e7c4018b76812f279404b50b79596387e70f8ac8a16b2e045cc86f9173d42ce24084bd085542c6743864ca15f077c16c50ad8efe2592795cf2b120d211e35d88468707018c0328382a1571de456850a9837e0c24108439987320e6c5db50a783b21c6c33841858022) (ReplayFast.packedGroup 6 0x19bc27b8561128a304470d43bd8ef22c121aec5c10d8e08a436686b50f5a167c8798f11086639f41ae8b8d16662e6c8ba894286bb424c8a3877919e9043e7d68429222a1b3436786b50d8e1ea4087868906ba1eb4275851d1da611942d191e909b208a439c80bb077a177473e85fd1b2245ea39cce7b23d6169a26cc5fb02cd1196275851d01521b3436786b50d8e1a2487988271dd239ec23284d90bba287439c87e502491ce623285fd0e7245ea26cc5a70c9613646864ed38d9a1ad477e832121e60bac4e98de30b4603bc73d85a70c16461275dd0490ef22aec5658ac71f262b0a73ed0ab174528765978b5515962a342a88a1c88cb11945ad4d91a1561f244bf8c550ef22b1c47fca9518da2ad239cd04908ca1f244bf877915763b4c5634465971e2acc59a8ad115da2a4c0ed804105ee03442a888ba86bb3eb488a86cf0d6a1b1c3d4868902761eb4275846506ba17fe8bd8ba286bb424c3bc835d15962b1c54a8ab91b222ad2275c6cd0d6a15ac7ea4465a22a1ea436386b50d9e3eb409d865d0d9a10a43d6837f021e14742ff8e7b08ca13ac415879905e6168c2d385dd0e722c145cd8ab117462c745678ed11b8e3aea39cd0930ef22b4454a8ab9158629d461c91310f91168e47f85a31e2113ae8bc80ef2381119636386b50e721b34879846509d517fe05d80b7064e3bfc033803d1cfa06cc82d44eb8a3a10a436686c71cf642c48f485a709d617fc74386550f1e0bac0509184a16334342d1808109b242c28f5c60f0c164084231853aa3d302f404084dd04ad479e3c783271e250ef61de8538a3cb2dfc3be8acaa3c72dec8f0c77d158d477e3ba8b7e99471de465151dd962a0e2457151db960a47663bc8ab6a3af1de45634ea39d462dca881d0c3220544ce6e68b2322662cda4c4c98916393f9e0ed8fe7177927f64fe8b9ea3ab1eb45ca51d38e1e31fa8cecd1b233a230268dc1db1a35467e1ae919f156d47466e38c7ea39f1dcc55b51cd9d2e38bc3e451cb92ce309c3b991c995a2471e55b8e97157145ee7d78c5b22f5471617b8acca30303446dd4eff85d204441784553a3023bfc2a98b22a387139423151c18bf6159c12b8d0d09c214da8d9ca0123662bfa8afcb9b171a2d64599917d22bd33ee67d897ea37f3a1c32740a5814a00ea8decc1112b138f671e8b06a3772bf41c78b14a37320d470d51b787262bba865d0cb174146d683e8b96a36730c458051b1856209d28d7caf90bca2bd2717ce2f163146b63b98acaa3572dbc1208b26a3532d4461d8a88a34f2d4c61d8a8aa34b1dcc56151a384ca1d5a8d0ca7f153e377c58545c3962a170c554519f86c62bba8cecbd11f210b8e57a8adb161a0e24171519b95ae08745715199967e2b6430b8a9e9b2b3654529519796320e2457341cd839a2a9a526c1e101aa29328cac0a1007534ee69d8b3ca1372b8484d8ae4a1334264570519385f60c4c53b5191a3221c3c57389f11601464657e89f115c507a60f481b49e570044795518f95de0e4c569518d8a76028450c518b9ffa28e28c4cb59171a0874599518796a62dc48b988a8a30b0bac174803b03ea311a8c1c39d15b14606540854f14f945fe5ba8a8f0ab22d128becb05073a2baa242c4850906192a8bdcb05171a2e5457587171779059e2d3864d02ce095a8bcc5670c5545de57d838f162545d6582838f163945ce57f838f162d45c61c48b12a2df28b456145fd8bfa1c3c3848b868bfb2e2438b8b9089d717f4275516d8d8e1b4c216516b8d961b5c21647f98ff22ddc5cf8807163945a65ac8acf15d635c454847f98ff22c6c4008b748ff31fe43fd8b10821f1eb40874ecf95a22b2c5638abb22be2afa750c5151d9d328e6518ace821f043c2cf8ea0a2cb45948b38b730fe62c428b3c7f10fea2c628b2cb79173a202458f5163969245863bf8ad0a23f1fbc3f58b189d43447c750842121a71e8c7d6413ba1a604ea8afc43f128540be5a0902f169145760438686a05f306c59f4ea1a23e043c75085c10a2a171c3d4902f22ba1ad41148427070e43cc29b8433228e2ccc5c68b9b12862e8a8a3d1470ef22b2c56389431575424657f909116090f1604083c4a2bb171c610502f821e3a842e3902f223d456e57a80d114f1456624d8acaa2af2e545998b59171a25045cd4ea1a23e197408784c11d421e8c85c50bd8ee642f2811cb431676202458541c186320702402c80520462e643ff8b1a900b2c745cf88051735455663d8b0482e305d40b880a700f1454e008915293130d444c4435d86ba0d5c55c51539766003c795511f821e447c2e390faa29b45345bb87f5163945363f487e716213a8e7518b76878b020c1e24989960a2ddc5758b1d171a2e6c4c48ab0a1e343c45c08775173d44a640d8e0ca1af435c5bd410f8f5a043a88dc9c721ff1de4565461da25a11665c0877d1599043e3d8810e826f316c60d410f8f4604dc88d90cd021e1ea47d68421084e10a461086c70d6a11641e2808300f6343405e84632252453430e857d104e43fc3cc514d9a1e15ac050853aa2531ad412b8f111fab15f487944598d6a0eac77e90f30ad644f422c4faf972a2bac5c68bf115613eb68a587791f5d392e8a38ba298972bf47ea8a9892731de45d945a59c962b42298cafd0e1e2c021decc4b0b4d0b8e56d8fad15410a565b98b6f16e2))))) (q (q (q (ReplayFast.packedGroup 6 0x872935c66924d53e2e2a48f8a9c6f07ec71b4a0986722822943c3c7250d4ab640f92269f53171c28d48ab875622aa2a9c7830aa502fe28c80be881b10347d4471190a2213c5db8711105d29b61948a6c8e231c440eec1dd0ce14aae0f08670a553179469e52a7964e2c2455d898f14f94a961c78c7f1c1e453a8f8cb8f23e21a5c55951a9a3522b8a951cb37161629fc6028ad8a54315e43cd5217973a2e242fe9216a53f1dac6b98504a53b2c343fa8b4c9e671794799527595862ae43fa8ad092df49d4565413192de04c26a1cd43166d4a6e7e08aeaa53331746dd52978316158a94ad2950d3a1a545565295965e1a5c54e529395d6346c558529195be346c552528f9e5e2dca946c58925114a2e34b8c6c855316241545289865e1e72943d27b05fe29d2942c32f0f2d4a0e59d8b3716162d2455e8a7f071e4a064c78dc7115149fe3bb8af2a4fb29ec1c48a76a0670cbc7524dbd904e16246de4c0585fe3012324c2bd046608d40d790330c92100293dc2f505f229ea93cc32f0f3549de5b78809162949d655c8809158517fe3d185fe850303b41404fd39fa625443ab527396421dfc55d52719b8e263a6cfc58b1b3d49be5a48b3b0fea2c2a68bc77d1a2d496617e8c5ea3d347a40b345ff8f5217fa7a0c2f7061e29da4bdc97b1f6d393e5cd82ab16ee2a4484a8f41132117fe88a90fb0d9e043c92c868924de3eb4934856b17c608a428f87ad0142421472791490bfd49be88a90fb0d9a043c7d692690f5a43ca8ded1bd08ed05861c4816093132624582526d97361c3c5d1526b8bfa1c1c5cb52698b8215f428d5135802244d290bcb91155a2b9c89392169e3f3c7c33752678dde2cb2919c00f246549964a383031ea303447a842df98ba0b7a914cd2501a20c0c914891ca4c716246cf52618a8a154453f525f835e00f21e5c43f0795497621f925b8a92337292cd0ab2229495e2e0857d021e146a92ac01701e1460e8c18af2a4a7397456850f9a1f22e12928cb410e2e2d2291bcb0516662ac458e923715d5493e137827307f94936068830305b9492e0e28664a4932e2458c8ae71a362ab2923cb87162e2b9468d8aaaa48b2d4c5e78a8aa4872dc40c58a8a877702041dd5241863229d291fcb1906a22b2a39ec08100fe1cf291ec16b02ea047a91dc2b707ed3cae009800f1e5548e6339894510d2087291bc43f233948d68fd82d915b1296e59f91fb130d242e52d890b148548ce0088013120d48c6070803a91c725fc45f88308ac7238c60d455d8ac6157459d522f9586158c53a4313956e0c4c53c522d98b621fa915c6ed15fd0e561ca8a3c861b2c541868ac6a3a72e6c58e91d3160948a646282dea44f0de43e0495d802625721d4c37107520ff2485c08f0112292c21f847689f3242c27c522583b6403a911c721088e19ba27ccbb709f2060c3185221811602341ef4e63801e398a90fc0c50209487601b80350ce5486e8888b1ca4331dcc1888a9482c3453c6558161013a077a90bcb01177a2b9a06fc0df0075485655d82fb15ad484e0558a4886230c4418d8a749d4f076475352118f9a1f2473e870f1b21483e2fe87caa26344c45d0520d966610fc5ac520b87660ec40084ffb83b63fec5f85209870e1f2a903cb9519222e6a7f9c6ef2059253e007894e915b3fcc4b942af90b622b41575205954a2dc45f88adea4071de45ca52018d6a025a504ca091c7947fe5508b5118da2b6a8fecb3b09ee2c82323c64707f947ee54f81db15b147e63bc8ac8a3ef00fc01d853ca3eb1dfc55c51f38efe2b0a8f8cb8f15662e5c58f8aed160e2eac5e98d1aa1b72ab45c48ae703b6436a8f7d0ff173547ae7d98ac6a247344455e877b158943c61fe878f07ed11962328b7697872db45e18b72a1771fac891410f821e43c43d687a32156025c8f590baa3db13a439f5151a2a22c5a8f5c421012d091e1b8824700cd47068a68ba316f2200458f51b18a8a151c53e51858f921c5c8a350f18f4643c28b8c6ed1631261e56c898714fd447e8b88afaa0d741ac5d08b990fe62c6a835d11f20d545ee8bd8ba116361fd45ba517ba2f61fbc3f68b10a2f72de44038b1ea2f310fc2a28cdca2bf1f348a38c311cf9091e12391b0a2632ba41c98b1aa1e3043c89890f0a2af13742748766a28f2c5c23d8ae4a263108485c512b95961dfc5a14cf999f21f22858cfa7048142ae36390fa86770cec47c5093857e1d9a82dc5fd0f9140b65728393162d3ff60fb80108497092c0da4fd58efa2b227c9cb851da71df45684ebb97121f945c74ea1a10e2e2273ed02d15cd364658a839315c5043e3d8810e9a1b2c4c3768b168e7300440fa873899a725fc62a91568e7344ac008410f8f46043a2cfc77d15f513663768afa821f043c87d44658eea2db21fac70f1ff90fce3be8b7e821f1e8c087435d952e370456a410fa22a1b34367804b0d6a1b1c32e87a908263eb40878ea10a3217142e0822906ba119473e84d90b46167c1968e0d024204741f983f501c209d450c824d2291168e5828b8d17362ac45678aeb22fa076c3878bbd05ee334a2cfd1d909d71de45658ac7152a29d455a81db0e1e0c0c1ce8cd3177913661148e7d22be41243bc8ebb1576152456144658d8e170436686cf0d6a1a243d6859f21e6393c78884331cfa17f48a48b77171a2ccc5cd8ab11522) (q (ReplayFast.packedGroup 6 0x40e4796539d8d6a2f7a9cdc6c31f85314e6298b12a6af47f45a15193a272197a79acb3716862c8479a8b3ea23f3e841fe4f09857209d222ac1f308a931962c18f0893333194582489795f229e44cc8aee8967225c562430186022e9c5664307a3260c1c53a44ad896612b4316445188a2104244bcae1223e4d5a143c287112d4ac65788afb25622bd2124c2490dd54e660e28660a72f2ddc5828b1d1d162b3a9cad0650cfd4e4e3558b28a7231a845c043f7856e0fdc10c8274a71f2c2456b899b15394e360f89096a71706241ee538983162a1a9c3c8111b454e160f99060a7070c2453953818b0a4c7a981c1a3029e054c28e52efa6062994977537f8ef22ae29beccb10c653f4e21f84f71fa54dee932891ea6f3161479d493d927a3daa96dc55125b54dde2c086d90f294dd65759373a4ca2a429b8d26515cd30ae3668c2a8c33153434b8618a4cb10fc93250398d7640e2932cf9103b649927e1c7331f854dbe2308bdea6db198432f81c900ca10aa9b5c1f3064a29c4696536990321e529b3caf116021abc54c53658cbe025a81cc72920714d8e89e8b169c9f2c745588e4f16654d864128c3ca6bf22fc97a52e9a5d21e5a458c8b100214d7658e839315d54d6e27284e90cfd190614682890d0118f631e86410f294d6614782930d0118de31b86390f294d5e5a78ae11ae22a1a99ed33d1685261e4c38b368c8b19143ca5355965e1c2459653539c5a2e129a8c67d0ec94d3e5bb934d8ef22b0a9a5c32d133d379658f8de51565021e5ef808717ba1a029a4c2990e7d00f601e803f0d054d1e40d8c889b1b36345c1534596462c9c5978a5d16594d0e94392fca6830aac4bd533f8d0619fc14b873ea67b1c245a04e479c8e2de27e2c5e51f894ce61928d2c9f8b0f247e24bdf8d06299433f44e38d8611845ef933889c3138c270867ea6771a042738682a673118401e8682a66f136c329533590461b549465333808a0cbc882533184561daa07fc13b171a2e8c5cd8b1d15622bac5ca80ff18b62eaa652c10d0c9901765c68ba317362bac02e8ab124da230434b8ca4a65f2b543f98ae6a65b076c3878e42a657247c4b5892507b228d451c8e6301a2151c05982f90082076c45d4fd59faa2df2324c8230daa19249468048a5bb28d4731820700260f6496e8a38a6533f94919532784e21daa96ecffb12590ea6009800f002225ac49283d91cc64b7449642b185620ea207ac32d033a03d2992c06517914c8e37791f8a6431a5409b40ff8bfa03fa52acb59171a2ccc5488ab114aa2baa98fc32f1af1054615a83ab02a14c765c68ab115d6076c24e531b9392285c52f898ca63327045078a57131934e619588251a714bb6073832725da378a98bc1db15354a4657c929116214a4e582929316394c5636a924280bb2e345678b1d1562017457553138ed61d8414682bea40b2dbc552869d24094c460778c46a61f205c7eb5185a30a36443e6530d8166042a2aac5551642156453e45558aaa158453f530b94ea1de4548530993c22baa283c48d091612f42835249a4922c028dbc2db1b7646da8c8d191140a463c3e853078db2490e19792a092ef490c58b401f88f225dc37e801ea3e747cc59d530595e23dac54c530380ee4182980c3251a654bfe19392a0a52b4a545c48aa90d5e2caa97ec3931c854b9e9738b72a437486c58c40c382ae030a97dc3251a6d490e5b892431bb618ca97ccb1510862c5a89ecb7117222cb454586591555182e305860f002244f209bc137181d4bde17a82fd15294bd617a82da8ccf071c33352f38c66112469e52f1808202cc45d52e1a5c236449708d3d20594bbe14682329073039c41c52ed810e0bb2975c03b007a0bb20a8c3ff07f205440d052e9865a1632973cf2f16ed4b9651a92b58efe4ad2971c32d1d494b862fe87d0a5bf16e465c52dd8e2e4b6e34e8ce09a9f1b346a752d98eee2b627b4c6951ed14b5e3bc8b9a8eab13dc3aa4fc58bca3f123aac2a30ead1d4e222866e8c3310fc30c43e190120c2c0c586330eaa0f841ef835f06c20e561cb839482bf09ec3a98bb702be18ca0c3c1870c5d0f364bf895312660f3431952d5830618ca1e6c7d1079a1d5a969c58b24f31b6493c4a4d85ea22fc1da83911f6e0b6c5268524a5a3161c366879c81eb162407a52cf81a2273a966c7a310554b2e424904d14e94b263d18ba29c9325fc1da8e48a58f2a6c5d58ad4a58b2a1c57092c39876313c6024e599232104c72c52c186561b643ce52bf98464aba95ecb5b0fca2d52324c32b0c9224da95dcc4f1ae13d5e196858b1ead4ae65498c3b15d94ad600780132569249600780130022249295bc32f1a6d4ad60088964a5671c1c5a0529da53a2d6a942c8170daa4a12879c6b521e5439e3e190e6a2a71e4c8a946598ac21962140c015050144f6307913c803f022c00f41c19006070212ec3b704b916de3f885b69d331fcc74c52b18d1e09025d5c697175549ae39b8cc8a3cf1d1493550af85b6035c06a90ae8b771ff42dd50f38d9a43ca324c8290c91457e3e1915e92f70bd44bd43cb8a920f2a89dc7e72275454e19091e68cb3202432c42af811a0aba7fdc3091ff5059e2e081668087004c8a9401f803e010a12ec73704b9414e0ab90529b0f20a46c345b78a8616da25ac7e7096932b62d58cac9abf20a46af52af8a8a) (ReplayFast.packedGroup 6 0x3b9e5488ab116ee2c745758b6916662d640c5821f00820344773503d90fa042247bc041031621dc45f88fd021240f423b8e1b1bfa032420188f6a74f00646db535f88163cfa8e1ca91163a2bac5a38ba316d2062c2ac85e1198f331c7fc518f8b56331a7eccad51fb22baa71ec4611996470a504ce3d1412463a970caef0fd22c128dbc7cb0fa617bc8db49df93be2d2a91ecadd07262c3a8e1c72b0ec146de5ac87e91619464650482d8a1db4ec4395939ca1772e8c93687c889a723a4477885b00b2134c8d150158f4e2e527fbc47b072635be9af897e999b2b7c2f08adc8d0b2e8c5bb8a9115d62b3c58e8b0501d6263a333d0fb005348f43dd8028858729d4116c77d150d03ae46c8c2711ba22fc4fc8dff236d00a63338105248648f4405856b0f360c9440c822d01d60124179881b0fc21a147e58d0f0f4635bc42a840b08be10b40318065005240542ee861b00fe0b0c11781cf0f4a1e84838915f12fe261445f8849199a1d3416c839d15dd215629d853702ee21526b7c2191fee35bc2164ff780c6019401480150395199e082856b0cce10a42108ff71a1e19840e381c300ce02e450c4ff79ad23482116c56b020a1e6c1929243247a08b433384271e021eec6878cfd9f7a4082333c1051f96199c690422d820a490c2b5879b064a088491e880b1032206c3f0868521762ff45f184330bba1e843d29071232225fc4c28c5510923fdc50490ed045a2b1467e8aca9fef2c0457d887f15f908b67fb9191130a212450490ed045a2c4c67e8b18999b333456f50bb818a0414921856b0f360c9411082f3247a206440d880b0fc21a143d087a5195617f485d8d2b9a56463c3e550bb92fe261445f88491acf4eec8db8ccd956a29dc56a898f15a532ae5ce8b1f16f22b445768b071c7a32ac6668d66844315ac8e14105a47a206440d880b0d0a15ac36786d90f1e1b0c08290bb01ce37d44208f0109ca275c7d48f290c3632541df822105dd42ee344881b10161f8485d8d211f963c0406287a120e24e9c2fe88c1117e2f444bf92e10bba3c44219866f1b221f2a85dc80b10361f842b590bb0a7614dc06285dd0f4241c4970897f117e4e9e9dc93a716262b149db8ae0a7772b0c58893b715bd4ee673e8b1915964bd457353b787264bd29d3d0b70dda426c81692f5162d4be60878fa8a177019476d90ba820b48f408290bb8f763f2a7fbca9315122a1c5468a79141233f23e7c7a50781041636c86c31e021b3c85d80ed020a3c4476d80630baa00a468741058ad61b3c36c87a30d863c0485d80ef247a1e3c34488191036202c3f086850bba186c04181050f761472116c98f0efa2db2082c0ed018a0124054802900c6018421682c300321e940e5822d039e1e8408285fd25f23fdc3e78a889fef210c8b98ff68f9f46ec5b78ac715fa1f3c9a8cdc71d1504165ce8b1f16f22cd45498ad10ac213dc185818b02093c062b58f00a47b15ac9bb8dfb0f324de436786c3064a470e05090bb1e033c045f150bb8ad621547dec08102ee3d260378f1090ab4084078851d002e175421646858daa205c6fd40a18a3e4214050801717c6470c29d421f81a215347bf40eb9f7a30d461680a101d6215430d8d7b09d2087c3424bcb8df62f2a6f1c3b51e910fae64a83eb1bc5185e5768617171d42e647c83691f15428e2be93689d6b205c220929f0f821e5c137822307da0afa739c0191bcb06bc6db4d7d83e6300a6b3cb1f06a23a2c6f292d31525337e2198c28992f10e421e8bb89117209466f41878b62061a0c6c4f71d1218cc0ae818d1d6a222a2d9c5b316d22ddc2d58b468fbb1f746be4a6d8d861e5a212c6c326d50fde0628c9684d71e945804231960e2bd45698af9156e359c53c4193846608c415b81ca81bb23d430683ad17b902d60228329042e3d5c15e90a314da01dc0c980b504d609cc1fb8401247a207c73940b5808a0af419490a314da07b42128067039602d492f841d1b5d02d619480b501b9109603284ff039610949a884889ce7160c85c4d2d865201149d3823294e342ec5cc850d16e90ace3d38096842f07c415982328233085c34140dd81ba064c08c489b9a5a07cc538489589be13a432944418bc6197c041828d08821d822f1c65f1ae61dac220c4811bcd04160828e730c6507960f28895113620cc03885e3088214929dac7a915ed446640e8fc6a17742ec88c48eb99de2aea256c4ad11d513265d78b32831f3d143ab84c9031d1ffe5828b010ffe2bba89ac013226924b6009800f002224b20c7c2ab03ae063c1ef4f75966e2bcc56c8d431eea4a8a9d9c8c9229d24f649e8c6ca7631acc33f53af962a2cac7b58aa88a27104c2895221a3ae2e322aec55d14fe155c54251dda4422eda876d1dd21d94a469488b6ea75b01bc32f53ab96762c2c55e8e8b14fd4ea60ed8212a74f29b4101c1af0405214e57382fb15951346429884f106e134406a8f0ea74b003c9754e778dde2c721c5c351071608f473b8dc0a4433d149104da78e1a369a9d1c1f3212d14ae01b80330a56280a268c85b105e035426853918d561ab454e46a58dda2cb234fc69f17322dfc3528b2e8d3f1a7c9c88b30a7272be456f838916211a7e34f93929e9b19840e380668bcf179c7a653a197a62eaa9cfc6f10ea9488691082a310a20d4c1ed4f2da73a48cc03b872f125a))) (q (ReplayFast.packedGroup 6 0xcb43cb494f80ee004c008800f004e222c731823514721f3c81c83d903b61ea452880430d121b4c492894f12d610fc3398f23128a0344434891f1f1603d44ae494f8f9e004c008800f0d8e1e7c08f90048f9f01dc0098011001e009c44587cf1469222e36a8c008f9f061495a8e63046a28e441280130022003c08f8d9b12d6247c24289250f9e25742be82d324ca0f623e7c485124a20946cd891f001e0044009811f12d6398c11a8a39008600fc2f28f5907b21aec79f44858b02222a11ac0130022003c51a82351cc2423a11ac00f0022004c51a823506c71de47b84235801e00440098c4700ee28d43bc895f0f9e0bc208fc56b143104762c3894e8087004c008800f08620d8c48f8043064e4baa021c043226a003c00880130a8210c408f811d030a341c36381a3a11e28d208fc363123e010c89a800f0022004c2a08431143225ac0138f5701ea24942a4895c823b003c00880130a8210c49728a1912d6010c89a803f004e28d408e895d0a922494369848b084e423a08ec431023a0d8c48f8a35065e003c00880130a82010c89a823510460b4c96e87790f42257a08ec363123e010c89a8431046a15040098011001e009c6238eb9023e04747f8814f12be068c99a87a125b90d8e0219135001e00440098541086228644b5803f004e15442a68925129e2572021c00f0022004c2a08431143225ac021892506c615244ae88191fe22eca1d1c01300224e921b1c363074610c21b1c363008624943a292e50a82004c008800f143225ac2a4855112ba247c7f8895f0b9a00b428d8117214a41da1b1c043124a15040098011001e28644b585490aa2257448f8431102606143c780110026003c01e83d9104e081c40c8bb30fc20aa41978a39146a398c0ed839306c64d02021c74525ca10c42a080110026003c01f8027266612143c7848b0a0e4da42138042890b1d1421892e5002600440078c2b224a1e7c2a092e508621e8c6cb83d926ee398c0098011001e30ac4838795188e00fc5fe896b030a187c387848512ba153448f8d9b1b3e462c10344858b9a121428d53338e8a10c497280130022003c4cb8907008647de3d08fdf8dda24b278cc5ef18bd253e3698f1888633f7c4a742358a820044009800f007e009c34493f107b208d44a7868d0d321a4c9f74235a7e20f6434485410022004c007803f004e311c11a801b0d161a5434b9233124a23b4283848b091a109c4b29333123e151c4b5863d23ed08d634485410022004c007803f004e311c9f9892527ea10c45fe93f3124a15040088013001e00fc013868927ea10c49f883d9120e1a44476848d0a0625744b582350a9a247a9fad3f3124a15040088013001e00fc3448027091a140c4ae848b188e109c68390d312ca186c2a1853d12d54fce9f883d900260044007869d0d1e23b4919854127be24dc98f8f5d123e208c2b0895ca7e3003c03b8011002600fc3448682a7df44d4919892509161234213850312ca155c4ae51c38f4224b262bc57b18ad331e62692a88d0b331c3cc415b82b6434c8e08b770b66470a0add0fb16ee4fbc58e8a9115d60bfc5d1839323822b3c3428f5d10561b1c3cd833102b64fc445f92f5018a1b1c77d8baf1e014fc65c68aeb072625fc60d8d778f5e2e5243fc43f1f4e21fa663c79b0daa20aa131c51f0982343a0adc6bb05e62a445758d39163a2b3c131856b122237ec0ad8d0716ee1f8428e8ba30d0a062c2d48d77166615843d88cc69aef30d461680c50bba3fda663cba316d24f0c663426395d634e458e8a9116b2098c2a0857d16ee4fbc3d48b690bbe4b0c697c7ab1609098e35d93f282b72bac35d93f1159e34e458e891b040a0bcc548874514d6288c2b58911101e341c5bb91c117662e8c0c5815b07261a143d88b6927863fe47fb897f1306261406288bf197e212461a8d7707be2ccc1318d53055a158472d8d2e8d0b470434253f39a0e0b4c9f7882316ed4fc65488aeb27e21ea4683872916d215042b5857d0cfe1a045ac8b770866073c2ef8d5b159d4fc60548aeb15620bcc5488331104a37ec3ca8b590a8216042be80d1166643a40208107117621cc0e783690d0610cc51442358b0a49e2101c20304694fbe31093b796b247049db53ed8afe31622dccb490b722e8a282c7630a0a1d829f5c0e501c222c401d53e98a6a05dc5ef53e7a6b62f7c0bb853a8f8f13dc35186591c36240c47e884912a641343e38f6aa7cb1be45b4501d985240743415311808e123a78ec60d08ba07cc35c933b27463c7401e8d271e364c4278bcf17010235ec9f1c64b0ca64f860a9819e9f6b17344868fb50f814f7e1928d78a583209c2c392c0a7bb293c3d48a6ea7b717942ef8aed0f522b729eccd0f0a3e10a42ed4e838cde19c421e843914922edc0968e8310a1375e6eb8982a7af2b8c57687f10e1e40029ead0b90c3119b6155869509ee01040c58635126624d442e88fd19ee312423b866d1ed14f4e387869511594f462f78ce8a79f1dd457053cd9852117473a86b5196606bc10c936ca79715f476c45058a0a019415f514793f21ebc8a353c9843e2a1a9e3c18b15dd4f1611e8342a7872e8c2f08b68a7831b842cb53b7a76e2a429dfcb1115be2a146028af8a76f2c749db8aeaa77b2d345ac85af16954ede5d190e9276d4eee57a93b991c6132a9dbc8e308f5) (q (ReplayFast.packedGroup 6 0x18345ee817505d91a96367936a8c8b00cc01a82dd13dd18d63678f7c8be31b445d744e38bde45e2246c8191f3110c63d08ae4882b17bc86e43d98efa2ad21d4caed1f562b6a1d1c6af18e220d46248c1308e90d8e413879c860b17bc7c79146854f204c3ca405f8cc2197c10c85150982017a11ac57126d1081e1dc801283471df45af418f90321d643224185a5662d0a08fcb4f16264b1457d411da3e22e7207ac0830785015e2a68cb880872ce45a18ad91a861c3c0c6403f95122e245b78c1d165500f62b584570d8230b46bd850680730a9c5d88e1a805f062c2b08634804f1a94594401d860a370a00dc80300ad004e0078430802320843e0400f8086004c008800f023a006c08f896b003a00bc1ec81a3030a1fc43f987e50e1e2574103895f004e4b044928695048225144348fef1ea9009e0088013001e047400d801d034606143f2895f0fe225743f982070f4200bc3f0811f12d6010c731802712c23bf462090d30b0e3f841d440278022003c009811d003600bc1ec8697003a068c0c287e512be1fc44ae87f3040e1e844968a35023e25ac01382cf17e2076c17b80f5128e3d4448f402f805e1d040c2402f8022004c007803f273a007408e801b0fca257c0098011001e241c08e91f70035007651a801d12ba00bc40c8938805f068c0c2803d040e00440078013023a006c6238077046a398c0178961136e00e490482f080732584184801b055626144248e9911ce0bc41c38f651eb500be01e8207046a398c1848011001e004c08e801b0556047c4b581a3030a00744ae8043007200bc1c989b706c6247c2c487950d120e8c52885ef1f023c640c6897f1302261406b83b519ee21240c785248747003c0088013023a00744ae81a3030a006c4db8363123e16243ca9257215908d611a8a390346061400e895d0022003c009811d0036009c62389b706c6247c19793790b1244121b1c1a3030a00f41038393023e25ac02180130022003c0688d71118622fc434897f1f0a2ef446b87b111cd08d619283a283470044007801306c628d20b2c12b02fe0e342f880cf276605920c9cd090ce9057e0be8eca807b00744ae803d02be1d0441d811f12d60f640c986cd0d9e3b8c7a789251cc64dec51c41938022003c009811d0036241c37c86ed2386257a0afc03d003a25744138795023e25ac0c2803d003a25744138011001e004c08e801b007e26dc82282f306560c841968e631472247c068815f124a49941ec939d265106367c285ef1b95057e3448d9707b2076c8078670807b00744ae80110026003c01f857d12ca00f40c2848d031900f601e8793023e25ac0088013001e00744ae857d12ca161c4928589123e047400d8c4700ee068c51c874107b210fc692891917a2250449687a1111500f60088013001e00744ae857d12ca161c2c48827188e01dc01e823502bd00f60098011001e061401e818d823e25ac0088013001e00744ae857d0b0e249408e801b00860f6486993d114a1057e08f80130022003c01380770e824cac6a2832b0325007600e89250022003c0098a35211e28d4310811d0022004c007803f004e1b3428385812159007608f896b0022003c009811d003600741ec869502be061438790b082bf00440078013023a006c00e83d9023e25ac3d48a511f1624645e889410f4e24b200ec011001e004c235811f003a138c476401d8022003c009811d003600fc9ce890700ee00743978184803b06340208011001e004c08e801b007e4e7448386a109ee047c4b580430072007401785e5136e1f3c0af8e1b082a30344c0898319ee32fc8d187571d1218cc1508e9282bf179435084f711f220d447e8c27126a254c3e88e8923461bec3ab885102bd1f3e7ee88f912c506363a08185023e25ac2f2818c8e83004c008800f007e3cb2397c72f1fbd06360088013001e1d0401f939d023a006c4db87c90022003c009811d0036241c35084f7023e25ac0218039003a25fc4c08983076a33dc65f8f6b23461bec744862d031a3cac41e8f85125616fa3a0c011001e004c01f848da73a3e8a245c5e10c4e12d211ac32103470ebc177411f8022004c007811f25c904760098011001e047408f89ca823b004c008800f023a253c49286d3004e00fc2c0848b084e068a08ec235147225ac0088013001e00fc013894f124a04743e7820712ba010c4b2848d0b16247c79981850f5229442d585df1ee632e2246c0110026003c4b2803f004e253c492811d12ba1b4c3e78207046a28e4021848d09da434c6838a51030a16ac3fa87411ff1272e4a789250da60044009800f007e009c08e8c470aea434c29e8d070c35253e0098011001e4b947f292331396247c4a7938111d9253e972800f0022004c08f896b007e3f9491990ed07b210fc11a8a390f9e081c4a781850726076c7c88947118a3edc51a49cb8022004c00792e5023e25ac4a781850f9e081c11a8a390086004c008800f1fe2257c3d18a510bde4b0c7d2494f802600440078f710f522944007801100264b9408f896b0f9e081c11a8a3900861dd491986c71a0e15f42c2895d1396247c40085df1971222e3bb8bb28f9f20943e7894f111625ac6fd8a198f3e3eb2445c7cf146a0044009800f1116249482a90ac91171f3c4a78235147240e41ec80770026004400780271116398c4129265123e) (ReplayFast.packedGroup 6 0x448c3d28e29164209ec3cc8ee305e62b648c18bab17a648d213dcb3f0a820abc2b88945166e21a47f741e1968a026c5a18f3f1682355c5a2879f169209ec0f042af8b0e15c479a427b81362d0c58587f300862cfc79f8185157a09ec46c8c2718fe13d213dcb4316162a7c74c84f483c33d3c04dc1e1013509863f48e4282c717bc3e9409b81361e5436391228137434c59c8b3f181a15c459d81631f5a1e7c5a485e101362f444c0827a813730342b88b3b21a62ce40b18fad0f3e2d242f08043153e1644590857914fe010459f869d0a823cfc5a089b1148e303c603843d087209ec4bf898510ee21241308b0b24de0c540c581090216026c52487a5157a3884579427b9e7e2d245a08d3d24de0986730912282c7010c54f8b3f0b222c8434e8f3f16822b640b18bf1130d058e0218a9f181a15e453f8ad906062cfc8fd8591164201042b88b3b0d3a15043a289ff128a251c6088101118a407c1098211179a0b7413d826102c60abc1c4874d15e61eac5a44c0d9e7e2d048698b390a822cdc0218a9f167e1644590869d087e10544c3ca191691164602190d316722cfc2c3858b0aea1b4c59d84f3187a3eb47ac8b3b16163eb43e187f5250613d2279ca7f130e2a7a021c04322450f86017818b0b2218ca115cb4303c73cfc69d4043a1a62ce459f8f3f1682010c97d93df04562d0c1f081e309df206c6ab43e18a821f842c388130ae22c845a493d1166d078e5858f3f167e08ac0c28b4300864f7c2a092fb0fc20c948698b3916822cec277880b19362d246188983130a32fc42483e11086073c2798b37031a03140f144f396761b3c8698b39167e229c921935714fe062c27943e1957a26c44ff869507c249cc0398a7e89df08ac7a7448d9e7e3562115c04325f6078640b8fac8087010c69c84ef1f5a010c40b8d511a2a2b6436790d316722c2c0f085870a064b443b5822b1e2d078653f8b371a6a2cea021c4ef25a63eb42778b43008612340f090231e7e2cfc0c290bf181a202c8b18f2d09eb1e94579448d8d9e12320f0cfad09de010c5858abd15b2434c59c902303c20cbc6a79307008a202c64d80c51fee2d220f0cfad09de010c8118b3b15b22af458582f51686434c59c8b3f1e7e2d044d88a4713fe29fc0c58d35166e30344058c9b22c6317c7fb839325e60784066856309e213d47ab4d35a0b23d62021cb43167e434c195881b1c5218d469a8d4f167642fc5a48b370fe2010a277cfad0d9e2cfc79f8b4116423d447aa8b3709de08d459d85551eb63dc640d8d449eb72c2c59f8a7f21a62ce459d93572046062c2798f598f3e2d22279c5e125e513be59f8b211ea23eb456c8abd14fe0be47aa8b370d9e434c59c8f3f168226c452389ff102e244469c879f1eba2cec9378b0b169249442a085e103164d0c1c98ff725e607842b180cd09de13cc7abc35f06c226327aaca7f16423eb456c8f3f1682148c21f92611a4a24645e88941168634e43d28f749ea33eb456c86cf167e0cbc9508b37087e1b3c19792a1166e3cfc6bc8d371ef64a142a085890fc2202c585818516763f145a44f4fa21e3cfe3d08fac91c7238c3e54ca98fca1abc18a82ab06ae0e3c6548242930f47ec56c830315b229fc59b89871e6f313c10f4f2d957a2c2c1c78c7f130a212474c93ab20662a7a795cf6b12f231fa758c6c32485316e758802e8c13182400948cd8482316c7d54885868a167444288cc9e471de43d08ba2881b1e6c3cc86d310550a1e3b0876309fa103414386ea9d974cec8c986828cf7006400a925f0cf61982761c81924c53a4e35a92e9185d03d604080f49d1b2f4c6364e63839e31226e7c0bb02b214726e5c45f26b63c426bdc32d18dd34263a28621163e45947b54cab85561abc01c4be18b562daa283cdcf1f1511a636c9161169216043cd8ad122c22d2482b8aed0db216043ca881b163e0bd440b87e100522d6c246832f152603443d28caa834b1e8c6bf40458b16011436c910517c2005c0d2808108d2141a64dc81910162cec2f08b48981725fc4c183b5197e14a4793862f018a302c55d4c858e1e3eaa623c97f1ff1184e3098012805f20240174c13959629d4561896f15722aec017c4f7005d303636c8c8498032aec9578abe97bf05340334bdd8afa272c28e8c59017302e403c4bb38a8e3cdc2944bb1a1762e3252cc7ad015a1baa528d06100fe4bba14dc01303ee410c399829a9473117451ac5370c02288629d93e90a6d154e2a98b57151e154459849cba036326a4dbc6050a7205a4326496b944247b439f84e70a6d25965498709151515762ae917e8d6f1adc9ad8bde844b2a4c541818d15010466112811884672e845ab818d16cd01f6340933b0e7d01ee3848b9880f301e403e807b0025080e36a85851fae0124101823292c316245fa495f8e5a1cac009495d8bde2da24a7c815187924e68248b58925b3e3c4c18cbf0bde25f44678e8512922324384839d069224b42c986e8925b1bcc52c47f98ff21e7c8bd492b986a30b435e8e8d27d1038640785370a72038407288b120f52496231806f123f005c84249079d863c4a476c0d1179e239e6278f8491af4f84325488b835e07f23e7c57f00591e4e7c08c231f090f262f783c91f011d664348f84803b2fc45e9801c8e832c7c3d48b0e88ab0edc1dc845500251cbe9d18f1d03e6)))) (q (q (ReplayFast.packedGroup 6 0xd0621f8414855f1fcc63f405f80861dfc02f8aca83c31e8c5b2405fa246017c7d6418581a2273c10f411987962d6202fc0430ee21dfc56688170d8e017c33087950f2e4a142c485e308820cb41a0405f80861dc43bf8acd0f461b1c40b8a7500be345408c8185261e2ad415792d10a064cc40f042af80861dfc53a8abf0a8e1dc45668ac31b0a1e7c630916119ca2ae20c2c0430ee21dfc566881714ea017c08c8d150d8e011c0f081850cbd078636388171c52140c2c38f16830b017c021877f0ee22b3440b8d15157e151c3d186c71586361433086c7102e1e54240876b0f2e0bcc54a8119158e345455f826f26261e7c3d28c3d15a22adc55a839d1876313c5e641198d8e38646d782d31f2e120423e85e30ec21a0c08c826f0cf6072202fc0430efe1dc456687a315821b1c40b9273055e198432f87950f2e078421584c11096017c00c8185039201842ec442b83c2205c36387970f2a197c33087a50f82347c75a842b030a102c10c907e83c3205c36387970f2a197c61e81e118c23a4c2f188a307da212c3e042af8efe2b1c2ad8771159a205c36387a10f3e1e9433087950f2e494c5688ab7055e2ae42468a95261e088c55a85e312223cc455f448d8ee21dfc56686c7102e1e5433082050d3a138c55f82350bc60db6220834184de0afa157c79705e630f469c8ab5152a0e740ed8bcd0d3a2f5213dcbd3179902c618a80410162429c13d8a491d0604b41a9823b068109ee0bf812b021614442cc422b909e215c6d2885b11aa08f41b6834283c7253438141818bc230c2021d0bd000f3eb45a2800700862d0c35d88171ede2fa40c08d39187a448c32f866103c2178c22082bb07da222c0e487c10d060064260847d0855078635d8661102e30f469c8d5f12223e5c396888b1d9506065a2800700862d0c3d28f6f0a822fa435d8181122225848918661030a4c3c10c8f75031f10cc83f41858d76198432f8961102e3e5c4888be906623b2c0fc936d0392102c139826f27621f040c7876a8303001c0218b43168a2fa47b788170d76448c2f184410cc209bc11182be8253181c30440438086261a04dc65f0f2e0cc4712901d26da116c89c4053839e3b2a021c007168a3cfc02186b51a75010e5a2848d000e026c11a8b3b00a6260c65f804316161fcc79f8b410e1204a47588a7f03022c846018d7d039e4d0c56c418183161fcc2b084f70c6617843d18b3882532d142468007013608d459d8053130a21244c08cf700862c2c3f98f3f16821c2454f812915b20e4c17e8e43039e2fac59081638d5e3daa094d2ff153e08d459d8b0b14fe41341c784f4813712340298985109225fc45f804316162d148918abd013620649b487a50b122bcc9518e9925f62a7a04dc0431616448c04d8b451e7e2d0438487f31e5a2bcc3d2848c818f10cc306409b966e2cec2f2800722462af40298983197e260467b897f076a22fc0218b0b0fe63cfc5a087091362291c4ff8b21226647f46738e890a4a18cc21981830d064e7c0e786af153e18348098ad880a7010c58587f31e7e2d043848c7f15e61e947d64043968a001c79f8b4114322d243848043166e078c35a805314ba2cec4138c3d1f5a1e8c3d28b392306058a029cb45000e078c35a8f3f1682026c1968052813725fc1da8b45000e078c35a8043166e28645a48fad10361e8c6178c3d1672150456c8d431f09014e7bd8d5680873cfc69d8f3f1682355c50c8b49168a001c35a887116761fc432b8f3f168226c452389ff10361e8c7bd8c891c62383461e8b3905e62a7c59091fd14fe155456c85e10d5e30c44bf8981130622fc47e8cf71aba32fc1d28e1b0de2369c0c384d308060092003cb4521a62cfc59c804303c209ec59d800700a62d2404d85750b1613cc4a786cd0f3e401204dc8150f2a1b34891405384f62cec59f8043153e026c5a1869721a62ce479f8b410fe2178442191fb0642014c453822a80a73cfc59f809b030a2d040218a9f168609ec59d87f10d2e434c59c85e10de6210c8fd8b3700a6206c7d640ab818a0632029cf3f16821fc42f08c3112fe315491187530de2260c65f83b51362291c4ff8c411b3e150453f818d030e17e40658710800f2d140f0809b1e7e001c5a184ef1681001e5a28b3f21a62ce4021809b16863cfc0c281e104f62cec8fe800716422a7c34b8b411362291c4ff87970f321b6c2a0865700a632445e290a703aa3cd421e8439039e47ec7068a7f157a010418780ab11d2031c06d80c505d9036e1878109020e060490940c790f220d437882848157216c4178181018e02ac094810910b221ca029cb450136010c59f90d316722d0c79f818503c209ec59d91fd000e1e5c36d86570f3215045908a9f0d2e2d044d88a4713fe24fc4a28947119221ec6088869020223143788f8b0dde2cdc7068a7f0082386c78f901f050a100c47488ef11ca21ac3c0830f055e014c06d8107021202ac16581811492084206dc2cf1362291c06280db0e462bcc1a2835b06b20162029cea71cca014a157ca9f167e291c4ff8ad923322f340668ea710b5001e5908a9f0d2e3cfc5a089b113fe0bcc196832114fe155468b8abd15b247ec0208f1f175610e44a289471822040446286f104220b7414281b90192001a13dcb3f00862a7c04d8b430d2e3cfc8698b391682209c50c8b491f5a) (q (ReplayFast.packedGroup 6 0x2a7460b8aa0814f029c03c49878b3e2ada259cabf1586361455c92c314e903a6259877d157e2ae46028a74807703a401d496195ca2c5c5b88ff916c525561ce914492633bcc5af490f952a23963be8aa691ab2ad42f1c77d15c1088e36388170f2a23542f186c70cc2197c40b879704460db41f687c10a2a010a46ac5e30d8e1984137865f102e15f42e987c10f2e088c1f681c92626006485945e38d8e205c3ca85e3114715f4021488795a229d455c8ac1156e2afc55a88598bde4b0a1b6c5e306da1982303c5750d82115c5dd84e9144116d68528eda8b23409c03181531a01054603f81508a7b1b246984513973a2c045b28b550bde3a5a288cd1d0782193404080bc89130e3c5e38dc71d6d0bfe0c582ff18b510ae2ef842a83b33d0c4aa8162816324c446793c0808b0e2445f88dd12261bc48ee404380861dc4022877f159901160229122813f1e845be405f9bae3a5a022cfad0f3e01147d680430efe02c4462809f14ea15e498f8a9522522ae402f8ac310321e947618c2f156e2ad468d8ac680bf017c021877f15a21fc40ec898119ee144402280b1013e29d42bc931f152a23140b1927300e63a9455a82f30726390c5e681cf17d62b1a0ecc511008a010c3bf80b1013e29d42bc8ad100be122456187f103b21f2c645832d135e0e4c55c44898a22010c3bf80b1013e29d456880451f5a017c40c87a51c1a1222288c0430efe3eb402f8745045502c6021877f1f5a017c3a280b104571e842d240b180be010c3bf8ad101622b0c3f889851f5a08ac3e44489956e0abc55c41d980be1fc43a280430efe434c7269001158102c64c28947008a3eb402f874500861dfc40c87a5046a15c455b86890d6a1b3c3cc8ac71c9a23fc15783211571027e021877f15a201147d6805f118a027c3f087f30fe22ae45618d450f4a08d42b88a95156e1ad43cc8c41158e0bcc6e18ab4813f0764021877f15a23eb4058809f158608ae2f08590813f177402280430efe267451989eb1f5a017c3a288190f4a08d42b88c2f156e1a2436686cf0bfe2b1c7269273152a1e845608ac90bea17cc04f82af177a2ae46208ab4813f017c021897f18aa075464890a70de61bc42198439176e14f4062809e83b301147d680430efe15642ad8ac324e61b3411a40b180861dfc7d6859110fa010c3bf8ad1008a267451989eb1f5a017c3a280b10a2216ac2da8ac310321e9411a8571156e1a2435a86cd0d9e1e645638e4d24e62a543d082f30f920104564897f12fa042c083884318aa233c0ae81d90de63a0a058c88700861dfc5688fad00be02c41e387a1159230c44be88cf0b2e166424a822b0f4a2ada115c05f0de2010c3bf899d146627ac3bb86f30256049c11540b1910e21f4021877f15a201144ce8a3313d63eb402f8745157212243d28235156e471c34486b50d9a1b3c1c7897f12fa2b1c7269273152a1e844a18c55119e19c421e843901622b22244c0430efe2ae45688fad1586062c317892f0883309c07cc7a5238d01167d687a11432010c3bf88591586229c4518ac9008a11040238abf14ea151c7d6805f15a21fc452e860712fe260c48783b5197e149421987a3158216ac6568e010c5e13b493980f90a261222453cabf1b0a17943d48ad090b33eb43cf88589147010c3bf8abf008a29d42a3805f0e8a229a42ccfad0f42010c3bf8abf15a22164021877f157e011453a854708822a547d687a5156e2b442798ab500be1d142d288a3114f1ad436691ea9147010c3bf8ad11f5a20643d28ab708822a540228a7500be1d1461e87970f2a2ae417985870fe60abc1c792731d9e25fc35780411d96217473144f381a20c0c61d8c4f1b751106021877f157e011453a85471f5a017c3a284f325f61e8455a87a5156e286456885a5073a110442cc5ef0b21181e7248a5c89e7010c3bf8abf008a29d42a38fad00be1d143f0881b1032202c55c8ac315a2062c79985e5156a1a948698e4d1582463c3e440459f5a010c3bf84f3152a1b3c3048ac3256e202c56886070089182640c928c808b010c3bf8abf21a62b042f7805f0e8a3934563832f1f5a18842a187f1031a33a40629273008a206c6a8460780861dfc56884f3152a0cbc3678abf1f5a017c5368f611ef61f8440c854115722b0c2f286a5156a132c60585ab0b231e8c56044f381ee010c3bf8abf1f5a017c10284f3156a26bc7618073158644cc93984f70d5e164456887f10bca33a456386b51d963dec0fc8ab926da197c155840b0cfe1c1467c459180861dfc2798ab500e63eb476191331586017c3a287a9101636146c586b5158e1e847d944f380861dfc7d684f309eb1e7c56844f380be010c3bf8abf09e649cc357874509ea2b1c8698e4d09c62b0227ac0430efe2afc2798fad00be1ad476581cf09ea162456185e524b22ae41968f7a89eb1ad47d6805f00861dfc645936905e60cb45618ab90bca317a279cfad00be010c3bf86cd0b1613d456884f32696267c9b48ab905e62b0c2a184cb0bca25fc62f83b5039e3052279c20500be010c3bf8ac70d2e13ca27ac80b1c7d13ce021877f21a62b0456382cf00be1d1472685ef11fe2f444c087c91f921fc455c8dbd158511f6219847c89df25fc47e8e1b08264d92246c6af1e550a569488bd30529120633893ae88fb1c146144441984a30ea215c8091971) (ReplayFast.packedGroup 6 0x2d945c48f351e7e2d546d087e1059e2cbc40d8d4f10162c647c583b512fe1e942894f3f81ce3c0231fc63f1be53cd6565912b0efa2dfc73ec6cd175d2f365ce8b8915ce39f49088c5d17993cae5658f3f1e56206c96b4f2b8efa2dfc02186b516323cd45ce8f2b0b0a322c1938ae71eb22dcc9b492d69eb3322c1798b551eb2073c7b6874c9eb31ad47abcbaf1d953cfe79f8f2b1eae026c8f24f579b36010a79acf511e563cd48f28f558d6a362c04d4f5191a6010a04dcc2f256e1ad471f8585013637466e88eca9e9f16143cc4f3f9b42010a79bc58500853cd640591ee9e573cac35a91e49e573cac2bc91ef1e67202c3ca4f318d820152795c5791e560cb46378c8b21f53cae56585791e56322c1f94f2b93a62b2c2bc8f2b185e0fca795cacb0f1e3cac5b287790f462e6a796c45d14413cae58c8b9d0b1e1f845738acb05ea44ac6e58779173620643d08b730bc23fe4724897f018a22fc29c874d0c36073c03f807c9e17006422e901c93a70c9c2bc8df3176a3cac4e98f0a9e5715e45da845f1be605e49764f17810e4cec9ad82e720c53c2e83d85351a4d3bce0bc80869d4300a475245ff8f361e8c3d486c71c96434c3cd810f0f461ea43cc92570d8e20ac4cb8d790fc21a2475087b10bfe43cc2ee860b01420eac84481cf22921272750c6c70f464b9c3d18ea11d7747e45ca4ea18f463aec3638ea09d771b1c3448ebb17a2260482d85dd1da71ec42ff4ebb8f5217f486987a31f5e303c2198ebb0dde436a75dc5dd0bca3c448ff4eb78b021032753c6d51d4d3ad67c188a89d4f20946574e839a7a3a0c60745bb887616ea752c56b1bf61e6c745c32b10553a0e2ee84331e21072e36183250395326e64d8a77156a0c2c56a4e6595720e4c568476995be4f6c56d46078b0a0cbc7b041bd8af203940de40558c0e01520e5cf0b116e09bc0e5421b8d02086c3b44e6388020fe40b58fa09c932e745738ff7159538ee29c8f29023538a657f8af916022bbc54c8af10e123d8c4bc81629c4b3d8c8c34dd7864a3d826e1c641045d36be22e867e9b4f0554139837c9b3f0cbc5364d8596a62a2c79b92449afb18cc6588c3a927b202449e4d598dde2d8a6abc6c71a0d353e08f8b731d862b9a6a6c70f25f9350e3348ab9152a2b447268d3b87263912399c733012d34d604081970c0a409a46bcebb171922568e98b8c89bf067c44a84df11ad34c60cf816b204d16462c88a7b270629d22c8c591061e0c2c54d459195720c5454a419fa04e16440cf4d1d88c6136c04093e29a2f3a2c6e08a7296832e6c58e8a9116ee00bc5994b37966e2d025f0cbe11691340683c864e807313dc155816312a6217447e803899374a1c93d8ab8982b178469e4b378efe2b2240bc02900850b0e2b580428447125481f42218f422e443f88b70823f088c08f86bb23c61e8c110881705863104021856b0afa1e7c6bf811f0f42088c6cd86d3131a1aec34483d90efa2a1c5a790f91f9d0f6653a8abf24a63f3a161c11f0da6088c4c6811f0d76088c8f187a5102e08841ec8e3b0f3e305c08f86d30d761b541118d4d0ad61e6405082f31e02031407687a1182a3c447da8b370bba0b0a59bcb7d158a2bec5438b1316da2e141a8838f0fea4a5a161cb370586326a67cca790ac22be2161c2c30ac232e264dced30f320bcc1618041193632e63be8ac299371df455c9275238e062c4bf887702110f6602187a30446068c08f86bb0446478c3cf8223023e1aec1ec8bd5102e08846d086891f2617bc3d082c31f9e43e43be925298b71df453a48ff887e48e21ecc11f0da6088c4c6429f954617bc559422191fe088402188171b35088662d811f0d7647840218c5b07b2047c62d86d5166e047c3698c5b053e047c36986bb0446088464d8a75195b499455f4c9b8efa316e60b811f0da61aec36a8223154e2ca45bd8b3d15c22a1c1109265169d305e287804293db0bac17489ed002a07fa60ac9251db6020c27384db00ca424a606cb5110862d4a42ac5370a7621540bb90210a3d23fe08f86bb0daa1a24111879f11fe2b145538ae116262dec5c28ffb013d23fe08f86bb23c21e7c47f877d023e1b545688a95156a2ae41c98c0ba5ee2f3247fc11f0d761e7c36a868911822f443be8ad111fe300e3d08e5c966f1df454a41a383462b024c6cb29053f1df455d411f8446205c3cf87a30f4a1e5c3ca82f30a82010c2b5857d0b0a35fc14f8c611fae047c4c68b3707b12d163be8ab8966f35fc504811f166e1df45a24b3792fe261445f88491ace03a48ad49cf94122bd45a68a81253a2afc5868adb26a211ea14fc7a30f3e205c3ca80430ad615f46bf85850a821e5c3d28223053e0c844c689cf0efa2a9c57d8b4f15c213cc54349cf952a2afc55a8ab709e629d24c6c79f1f250a7e40b8795008616142be85810ad615043cb87a50f461e7c111829f18062e1214fc331059e0a7c5629177139e371c59b429f9afe1df454a8a3313d626745608abf15862adc55c927514ea2aec8e3848900821aa44bf897d13060a7c15288fd076a233c65f89630bf23a146f6898c98071e7c7694be98efe2ce25ead04b157d2f4e5728aff155613cc5454bbb810201fc3a14b3796da2d3c59b8b12968b1f0c5608abf24ea3e0259bc7f51151286654c86a915e1273e5b68afb134e263c58949b19556))) (q (ReplayFast.packedGroup 6 0x32ee08f8b00925b0aac4898ffe8d3f216c5e544518176197c2148421083b24b4033440f8d723f0c41f8f2c81f72e6407d8ba10f3e2e7c3d38ee087331074228413f906e20cc42f8399278903ee0218689173241dc598869f0d2a1abc5c58aaf01f604fc47a809320c2139c6db9139081e32ea262c07d26923c14178413f9662418c19c8b9915d20e7409f8433098a13845c987090f9625fc1da90790f862d5c5988b670f6617bc6928525151e2ea4500c02d0b9a02ec62c89fd939624b69cc80b689c31e8461044c5a0c60e745ab8541098a1eb41e48b66898b1504831839d0f862d5c5cc8b930e121f2c566897f117e0ed46b88a8f0afe432c292413fa0c60e743e18b5713a2287c5cc86830cfe427c0e78705177a25fc4c188bf197e2b341708d711f6e031406b8a8f13fa2e4c99f9101027e13143d185410afe2d9c5ba90cb09ee3a244968633047a223209fd06306724cfc880808109c21e8c6d680b70a3a029c2eb813e81f72e6483b8b310d5e2abc34a8b8b0d3e1f0c34489fd210a2ba407d8a0127ce14da500cb9917261c248318bbd12fe22fc1ce87c308be11745009097271a073c0f6801305b2341429c8173159a029c17c80b7151d280639f8f1b00fe2b3488087a3140214e430d890d017235a44e54a01818a48c416d82f9151d03ee8318ae9073a2e645c98709166215042b3856d16ea2a3c27b8acd220221b450082f912fe260c72188bf11fa32fc0e78dbb0c6641fc07d84331bd211c2842cb9916621abc557869517161a7c34488f520c23c74273934893fb1e844fe4f2d9e5a1cc49ca4f2d81023cb468250778d122ebc83b507b807604ce09980a6a0ef41dc5c987a1216941de5cc868920ed41e63d19100a0ef1bb45d78b80a0c72e6458187a50f5e442a830cb8b0d121abc0498682a0b302f426d86010a6d41166488c310866177429b42b18b96406c31c863b0561410e5bb84f717351c4690e87109dcf20249cf475590121d521ecc3d9158d03ae16780ea9c9f440c727428193a60a024e7c7c3139d1fd64f48ee6879b1fd41e64d4f9a9e2e8a074c33901d11f1e3f887c69acf326c6b34fc58fea3f1281fc80926093dce2918f729afb15346be4d4d8fe6353268bc8091a2d12263fa848880bf1fd402f42ff90120bfa0ecc80903b119b6404866ca073200496f4fe5859e46425e3c01926bd1a6e7f287f6803b1a6c00e41638fea2f1a00dc55f003504e64048162826b173488c4079826a01e2099c13300f103b609c8078818303b403c40b7816e01e2051c0a300f1026604c8078802f005c060413d802e04f200ac015027903c600a80f081e7005407942439736090c5584f39862a3ce2336c3150cd9403e5cd8ab1163a090e1218b32a00b2a3453d8a731b8229e2680c5cf1e4a053c680500196ca2da43f28b6a9fe32da45bb85df16b12ec69e18bb09fcb1f846a291029f0b177c7b983b512663f847c28b329fc3177c27b8f470c6616bc7cc4fdf96ca2dac5b08b2527a62d2a7dac55127a13ece3678bae8a631f248e685309f5323345ac4fa7820a2a327d2caa3265a2d823accb6915d62d1c8b48a9116b2230c06885470eb13e8e9ae8ba29ccb399455a4f9996ee2c740c58a909f2720546204a5594aa2c727c2cb27164a29f456b8b090b5e10ae2a6842a9eeb02ec2c2811a9ee746a48cd8529043a034453e4f6f8b9e2f724f4c9e914f62a6c1818ad49eb72be456f8b11150a4b0c5a64f358bde2b6c1c98b0c9e5719343c886509e472e2457e8b6115522a2458a8b6f05561222783c55125853a2e55285e1154522565c6929318ba2252724cf611d1630ba528d33b14a133e667c8af09a9f1c3c5bb8b5916663e9c6784cd9960e2bc457c93d315e907a60e181e8979b1de453a463f9e462b42289c5230c42177c28990e4820b0414021428181ce0c9c0258281220907862f792bf1f01041656592d703c22b2c0828ae71eb62c6417a863f1e56161479a8f0719b22dcc1538b9d1a9e2d542f78e49179a2ab430492d69c9316143f087949a9f37ec3f08e4899b33c1c565810515ce3d6c58c82f50b0a3cd45978f2b1712353c7c58b55248637ec5568cd925ad353e1da897f1ff22e746a787949edb1e7c5cd4f079e0e3dae5ce8acb0f3e4b5a783cf5b163218fc565810515ce161479a8f2b0f863c1c3f0813b1e761a245c48aad1ff61e845c84f0796322b9c3e18acb05ea39245aa85ef179a2ab436783f29c931f0c5658f01018a39243bc85dd0bc22e6c29b8b7300de136c40c8f069eb72b2c3ee92d69eb302ec2e4851c8fbb0cb42c28c6e8c7f161487f8b9b1af6161487f8b9b1f522d94565810515ce18fc55682f71e561f743cc8cd98fc220644058b73173a17845e647dda1fe2e6c31f8aad020a2b9c2c28f35165e3cac5c487dd11822f447c8843321b22d547b381110a751f763d292488c7f2b2c9c083f28a271ea45b241059596144c6d083270b0a3cd47958f5916aa039c6f98bb50c7e275c2728463020a33643ee8f2900963252082c5130b0a3d645aa89d71b4218fc6f983270f363cd47ad8f2910563254082804a9eb716141938f5a9eb316141938f591eb731bc96b4f599eb23cd47958585064e1e6c3448da11eb63b0c96b4f5b8a462cbc5b9882b21ca15243d090de9eb336846a7c80b25ad144e56592d71e561614193879b021e) (q (ReplayFast.packedGroup 6 0x27cc10282ab008e00f457a854d0bca2adc164836b09da18cc26989330e0a0e561da8d470a490dae1628ab70b021b0424784270b3d0b26155818b0fe225644ad8cbf109218cc4c8904d06be0e52002c2c5182e2bcc4d182f3078e1fc43e18607064e2a6455b8ad314120aac164836b09e21c4c002898119ee134e3ab86a319de2bea1b5c2c5182e2bcc3038a9905561ed43f889a5147627cc1b583df07b618941af8851176e075c62f436b91ba236445f8c270e9a3fe40eb85be85930b1448988dd117e1d341c881cf17d62bd2151c3c715f21fc460b8af3058a13dc2f482a30592181c1b584d30bd615243aa8af513a62b4c97b80ea89a70b14235874526ce40fc38a8705134a28ec4f9869f176e2bec42886b519e6198412d84a1835e07221b5c46b15f21d141628c1715e60b243039367054640fc3848aff0fe22a6415583c70f8624ec42488971b421e8441542c98546305c57985e915f213dc23583c70fe21f0c3a282c514f2012467c818b05921b0c7508af50bca4ee43198ad3125e0c94613938514ba4e6c57f42c989ee11ac3f88745134a28ec4f98a9926ce40fc0208715059224ec48185eb08ee1a7c269828485930c5402082ab031621f40808849021631444c8900305921ee41b542a3982e2bcc2f48af909ee1fc43a285a9134a28ec4f9895912b632fc42487550bd60a8c57e8a79031618cc2ee85e10bca2bdc2508af495fb11ac60b8af3058a161444b8929864e322c4c34897858a305c579860715320f1c3e18ad314120bf455b8e291eca1e84582475588d60f1c57c87f10f86305c57982c519f218a42a4860715ea2a644e982ab15a6282497b83de8bd311ac3a28af9058a17a43898755112e4d9c81f8afb12a225646138cbf1f922b4c494854119f20c9c64549298e2617a46138fc915a61fc41628fdd1cb62bd40c589d314f1225e54c87130bd211ac16286a1207e19644a88a79184e3f2456989d315ea15247ee475595f217a427b846b0fe21f0c3a282c50d86181c7508a7919f22bd40c58fdd1fe917ae2f592d48d3f1a843aa87150d3d182618a804118e20e8c6ea8c508917209c7cb42c5858a010a140c57905010b1663d8afd0c122a6484782c51dfa0c847308af9132e2c045f28af114f233e427b88970ad63e4c6208c6f160e1f84582870f20c2122c57b48979ffe2bc2162c89712520a2640c91da84eb093413a81b505120b12494cc7b112e15f485a89291f0a2c1a494c89718f6423c2be879524ae2bdc6158af11b4229e43cc8afd0c1242d45808aef0fe624a48488fb515ea028421484210cba3c046808067213e0b9412681b4a16b1b1c5f950b38f3e2c1a44bc89723b242c63cf8b04a12f108484f4cbb82fa325244bcaef0c122a6466c8b0105562adc1848afd212e2bc434e8af91976423c63d8b070e1e24a481f8b051056256c8cf8da11092225a84fc0c11e01425e73e8c7a9fff2bd47ff93d52769423e63d8e7d213e2be457e860915322b4c66c8b01156e423c5838d3b15de425c53c82f70d2e076c5788fff19f213dc2b580a108263c04856ce1b018a3d2c47c509f95fa182454c8ad319b22c0455b908f160e34ec577909714f231ec2be882718562bc49328af5014234d47809021121a0ef284bcc7b17ca3ba457c4d3b8e1e1fcc69d508f99b23e163d3879f2121378e2138efa99b334ac55b48e38b0a4032304cab70c122bd401483bc8c1333643048ab7065e29e41958aef15fa2b4c63d86cf1a562c046f18af90afa0a9c5838a090fe61c3c4714de399764ee40c58b070f522bdc2ef80571afa16bc27b8b0515e2202c6154d2b823e0ef2304ccd918f61b3c57e899715e2423c3f08ca115ea1824408882510462c1c50483cb15f1182663d86cf19422bd484787e1132e2bc457e8cd915a62c047c28af91026209c3048b0714f21c3c6958de312fd3e163108b01211e1f8463d899715e233642918549212e1ea431a880b15ee4e047c250978a462c047ff8afca11f34dc63d4cd998f64f7c192905725f64e042be856b15e21f8453c8af5211e15f457c856b15ea2c1c2f28afd15e210fc2a08c7b21262bfc3d08b050f5a336457b8b01196a39849e350939a7a25fc1da8c550a5a1d2466d4cb58b5e32d2847caf918f64bec3f093df0a820c9457e87a90c6a42144058af716023f84844ccb11f1542164088fd6a0f3042408580c5015241de780851e996b177c65a8f8a997720044048cbaa0c7104c0504d7b864a1a1263dcafb18f6047c3ba8b0498f731ec5828b0115f61e84915458b8b1635ea65dccbb16092f965f2811f0d8e2c14806858524fd2f965f28b01065a2bf446989971ffe44a48ed50618f5a17fa7ffcb070fe22bc43108af519b2152458293d11fd71e8c57b4fc38b0a1e6a6a8d38100852f9660b8af28c132bbc57e933516022f945838de90e1e3f0c5828ec3103218246958f3d1aa21b3c4bf8c5525613f0e3da8043266a2c149c08c7a97cb0cbc5f24929878e1e8c4948af910321734931857d0f321e54615851b005a10a47d8c7c102aa454c796c0bd010213748df492995ee2bf45808a990d2e0aac3878de9078e24a44c08cf70eae40fc27686cd00e6160421393109a770c2469d49298bc214c22dfc85b125216fa78dd3b5160d3c1646388991c321f040e385d29dc31ae406e8fea9bd30f1c9708fb10fe6) (ReplayFast.packedGroup 6 0x231417141299026228c57790b5054e1b341bb83b902523e4c3d3879f0d9e30bc0cf43b98c0614dc99b902686ef04a43d388a315de3e4c3cf82a70d9e1b344098799185e42d41f2819706ee1f7c0cf85370a72139c57e419f833e2ccc5ac8ab126ea2e320cfc27f033e3e9c5568b2f26e22e220cfc19f20490dde40988a315de1e64094817d1f261e9c3cf82f3054e1b3c3668c2f216a1774301863b024a2874021851d01520ddc0cf8b2b15122b8c2a88f9d1dca30ea0cfc77915e504a63d38aef11460a9c3668813185e42d409486030f56067c1dd873d09bd067e3018aef11460a9c3668813216a2664675819f09b64f8a094c81311462bbc6178129170e2bbc4518813185e42d45c4815f8f3e421a094caef11460a9c36786cd0d12204c61790b502be2c645848b0d22a22c5c53d8a9b0e0e10fc4a280410aa233744348f1f0bba34942768ad527c601fc39e83b90251057e57788a3054e1b3c85a815f155a2aac3778af682bf2bbc45190b502be2d4c5aa86ef0f3e2d620afcaef11460a9c36690b5160e057c59786ef0f3e2cca121c7ab0009057e5838aef114642d459b815f0f3e2b3a0afcb07087e204c4518aef216a0a9c34486cd0d9e2cdc59c8941128e04044a2887b0e0e1e7c5488243148201042a882cb0bba3c7c0af88889673228c57790b51ed92cde3bc86ef15952c1e564879f2405192e033901b0c9612f428d4aff8f4a025a57ed25508c52bee5998f0715212bde3cf8ab095e72ad4578cabb14ea32b454a43bb8fbe0eec6984aef8f3e43ea54cc6ed16c521360cb80128cc71ad4394884d1852086489c866294f322cc05e4a619e8229d41818ab493db2944041807f13d929466e98eca94331bbc59b49f3839e33ca4f6d1932739269654180b316711d6e2b88ee2875f1b0c47a415192f23eaa0a4c6bb104a0c840a883af19320ba44f681ff0fbe03cc3ad8f86815f02bc0a4499fa46238ea1cbc3971ac5114e300845293331814530498780c614042608f1292531ec400248b98ad622e247bc56b0f3622e619380a08c934b0432446139c1a34546fd856b021e0282308c6110c25225e2c282d290770cc46d147ff9bf6010a0a2c14502150b9e173868681db03b41a647b98ec635cc3a14755823e43ea390cc5d04ed1bfe2e58d0e8c4b117422f93ea8bd31bdc37a9318875b20946d1416f87560eb4009412982521f7a09ec13d02de005209ec0a502de04f22dfc56708be14da2decab7000a1dcc58145738ae62ed22ddc72107a1167e40c8f9689e30c9c4cf44d98d82327c6cb43bd864a1cba1b1c32106c50dae4128e92858b4f34679400580862adc6958004846315f45fa4005858a261c35a800515f2428c8ed400596020ef41b58a99058a261c35a823115de29e4002862109a62bc467c848f805e10ae304893486d70b144c386b504622bbc1de8a79000a476c08f881721462c0457a8af908562b4c82b81f327460c940248a50846308c408f87a116022bfc26c83bd14f22adc16282311036322454c830f0f462bdc1f486b5095a30f46fd8af915a62bd4765915b1ea6087a118c3bd000a0b14582848f0d6a336458084ad15f21ff41b5832b1af23efc4d18ca10a822c1c5788af5046213dc7cf93a3125e1c14613897286d72c1466c8b01058a123c35a84ad15f21ff41de8a79000a2a642698af126ce0dac67c804109ee0c844a78ca1160e2bd47cf89330cbe23f4209847889a71ad45d744ad8afa20ea1b5caf115a6336458082c5091e1ad458283bd14f2001457c87fd06d62c1c3d4881515ee37ec57a8f471962087a1b5caf116022be427b83bd19f229e454c804126ce0b1435a82310ad6372c510843308ee20d449a9149096a0daa247cb05077a29e41628afb13322c0435d8825090a34e43cb93611bf62bc450c8a99194e0bcc569804122b633540e78f03222d0ef6162858512520b141de8cef130d0ef62c282c5077a1f841698d9b15de1ffc6f490b2877b0b142c283bd1b360cb4412881b191645521decab7077a42cc08f848f15de2b4c162860707261e84714448f858a161455b8779160a2064617859e88574ee42158f1a854723dc46e417582ea03ca144ce3705e1001600282890545100e7038106859312f482c42a3982e2bcc002857d058a30bc4c34005800a3364580400595f20a8c58382c9096e0012164c5bd0b623fac58242a395f21ea457b85af2161001660b8af3058a001457782c9160a206c15183e98b02365a151c00515de305c57982c9160a206c6cd8a7915f21e8c57b85e10b521e8457f82a315321fc43a289a514762bc49b38cf909ee01041f48e1b08ee104c2018fcb15ea297437686f3130632fc25643e98e122bdc2f087f11ad623e21b5c7ad15ed0b2657c85af15ee1bbc16442a3800a2bbc57c8c1715e60b1419586c31912181c4d18f7b00922c142d78af7054622e40f983e905d10a8e16286c30656268c3038f7b160a1f0c3a28ea115ea33e457c8ad322b60a8c38482c98f5a2bfa151c5e5122e25ca118cad322b62bd457c85e514f2269451d89f3156e0be4118897312fe260c45f83b5197e3c3c29686ff0b7508c63e182c50e0a19fc3408433039e08c2002c7c30e8a2be460b8af3058a0f1c1518af10d8216043ca882b000a29e41648a9920ae3a849dd8ad285932be453c818b0e8a0b1436087f1134a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d945b98afd16a92ce63769362966f3e9c5b28b7316aa2b2c57ecae72576087a57bc027165d27f62c29303016e046a4b8cac114ea2ad44a0c21f189e2f3a406c9410f3e20324a0cb9d172e204c35a86ed26a52036900880c91d715842ef8e891d29212e58785af1639204e8f38b8e901b1fec402c77918711fee5c68b9b0e0e2e523b8c57d24ae1e6a3a0d26d17191cf635a8f0a8be72b7c5bc8e471779166e3158804825f088c2cd8597025e17cc65b47338aa23fba37fc56b0d6a1b3405046b78ef2098233cccbf1825194e3b98ab88c87177c2f287408c571ed409d81292185180e70d8477082610cc4eb82b10a3d16d61798f2518b22e9c41c80b68aef10fc2a88a2885c303442198fdb05c1127e58c87a72221107654b8ad702722b5203ac06500e90fd671c857701ca1adc29b43e58af230bc3eb8538877315e45fa801685bf186c0b6811b00861ad477b8f750839098616f8acf09ea0b7c56782d504c22b3455a8ab925ee2a5460183b885bf09844f242d584c230843cf8ab904c22b3416a8a95156a4bdc568822b07710b5616a8261159a2ad455c92f7152a1e7c56883b9156a1c148968e6f0f4a073c7f28ab685ab09845668ab905aa1fec567879f0fde2b4216acab514ea098456688c512e22ae497b8a950ede1dc45628abd0d4e31cc475426186622ad455c92f7152a0b7c1fa8abf05aa098456842d594ea2ae41f28abb00821ea4094938715822b0c565818b0ac21abc24f856b157a16ac6098933127621dc42e88490212312416a904c893f4e1c5658c8b0f32127c56243f5956a2ae453a83e51576305c55e83f50f5204a49c38ac115862b2c4b785df0316137e27b8d7c87eb29d455a8ab907ca2aec2a880d115a239949dc83f515861e4c2be82311582322c56587ad1c3d0fd63f087f31b462b2a1f2c6c113461e6c3cb8abd0a8215d42c38abf15864ee44538ad12072202c56742df80862a5455a8ac706622ae497b83e505be1604562879b0f321b4c56583f515a2127e4058cbc85bf2ad454a8ab925ee0cc41f28ac703b629d455d9265157e15ac0508f010f361e6406286db104620440878ac315a2399456082df1ff10f9656381db14ea265c55d869d0082499455f856b0142328478086c7018a2b2c151cc491e962272130c3310086098456383bb023e43ec4cb86c719422bca130c043066229d455a8ab925ee1f0c7328a95133a27ac33489a315760d7456193b90ac22afc130856b19163ae44378acb0e26413427b82a286bb010c2be8c8b06ba1e621dcca750f86399455c8ab50fde391456387cb12fe22fc4b48771157a40a45e780c5157e30d48468aba84c30cc453a87c31cca2ae454a826107722b2c3f987cb130a21248268ac30ae2322c3cc8ac5103232f2130cab515724bdc3e18e65152a2b1c1308acf023e0eea130cab503b609821ddcab90f862b2c3f982a687730cc41618eb8833f0dfc0cf40bf817e0d7640c90fa817f044c2b880bf19d614ec30283b906ba408437f43b9817e33ac3028601002615c46fd87990eb60c9436d82490b9a1ccc73f42b1a00e405c8c64249822615c47e58f251d0e19548529058817f15c46fd8113049202fc3ad89991d0e0ac42da8fca8563173487d42498ae23b7205fc5710f3237ec0898249017e3b6c03190a5097a3c4c1f787c121f509262b887991bf6044c09480a124d2146c4eb86c308be19e422e85cb2036173480b8331093e465469a8be300260ac412487b286bb15c4675853b0c0a0b268109255085a147a0cfc2750f65055e7e08ff30bfa483c4bf86ef18aa2e1c9458aaa822715c408988190f32010c40c8571121a173408b865505923f2a089d0fb002f15c498f80170f2a0aa40ab8a390226067c31c901b0a724e64918419f8ae228e468780bb13f9044e00b85710f364c7c1548157147228d422f8a7906ba1e5411a8871009604a49b6866113160714163819f136e021c14d87b30226190c29a811b2016352c0aa834c822715c429c81131e550d762b885fb0c56044c0888f2b1db2067e425865e82af15c43cd82f3046a21c4094819e802f15c498f804b002e1f8440c88270f1e055c07386b5025201743bc82a795722b1c55a92f71a85057e55c8ac7152a2ad497b81db1a99055e4068538802f1ad42b8931f009604a43cc8e0d24c60bcc0af85390a761804037846300320a9c00b863b0cca2f2413987c1033d005e93186b50252046c32a8157002e17340cf42a7a64a02f20afc5710f32044c0af85dd204e194c26d8cea82bf15c43cc80c505e6498c70686b5263e041409482a70f4a04ec0af81291c1a04142b8931f0d6a498c0628799054e1e9417982e31e2a04ec908897f117e0b7416d8393262e3642171c77915d50a9e09485710f320bcc0028a09033e1e848f885fd0fa625fc4c288bf109236ec55a932f06b9067e09d805d0ef2057e5638d43156904a640988a315de42d415387990d9a04a40af8c8302260ee20afcaef102604a493188a3216a04143cc832d054e1b343678c2f033e0b8c3d5815f0f3e1bbc91b4377a6fe2c72171c19f15de204c0949263114630bc3d38799065a0a9c36786cd15562e1c56482e30f4a480a171cae5165a10fc58b919d0009067e3d38b5315de204c094926315b6228c15386cf154230bc5a88799065a42d408282f30dde2eac5ac89470f4a) (q (ReplayFast.packedGroup 6 0x2c7c5bc8b9d037611a47508607166a01245ad8d7f152613dc0c58d7d15da0c941d788b7051a4e120ddcb79173a2acc0dd89c915261c2c59a8cef20d91c2e58f86af1a120e46409895883772e741c881ba89a3204c4704391994215ac19886ed1e622e14025873d1b960e4491881110a3a4e6469043918ad62f8c30d816d08a2046a0ddcaed16d62de46bf86ed170a33bc5688b5b163e2acc17e82ab14de27645138b351d961abc684854903b2073c4a985b10b5a217445f83b5041a0e4475781b903761342269c7a3103630f44028c8907d237ec3ca8a9315662d6c6bf8541257241c448e88c51d96073c386426b84d6134c0228129172e1bbc22ac26b008a04a44068ba321462d243bf85a4872b115499c40e58f524b22022c3950f3e039402287fb04d633bc3cf9162872b1fec0228097016333bc021404589a60114058879f221a1c1440684d30ff60114058879f0f520e545bb8b9516663fc482185491b1a30a42198525123220d43a3895726c90e562698f2f09a6499c38284d30ff61c2c05887a9101a1e7c881884b1ab215242ef85af1e860e54499484b962e2c3c5888b09163a212c32185491e8e24cc1da85250dea10cc6148b1289bf2ddc5998aeb1fe22a447cc84de943315247f0496599722db2409c31500821abc0c5856109ee21ec6088cbf0216386c017867f81522fb22dcc6af0cfe204c34040b18e1609ac4068b1f166a391c0588965156616e44e48a9300820c54269826b166a2acc357804516b6152427b8b970ff6203438286ed170a30a476588138866073c40949c9864e3f0a2dcc4d304d62cd44b28ab30d5e02c4723804516b6152427b870b22ca2c7c5cb87fb101a1c1457685b9152616143ca882b0dda1e8c5c28d7f185210cc32f8e590a4916e62698e47008a09ac27b818b0b721e8c7254965816209ac59a8e47008a134c27b870b22ca2c7c3fd87050c0e2a4c0c583af15da16e43d189648b732d6c6bf8d7c816309ac59a8e47008a2d6c2a484d30e1645943fd8705169202c43d18b6b1afe2f847a3877b12662e141da8c45185102c6058870b008a1fec135911d1c9220ac7aa858c8163391c1358b350e1645945cb80450ff6134c4068ab301621e8c2dc911c81632cd45ad8b6b1afe2f840588f468b732d6c2a48b1f0b7220ac2478f5515251c2e3fd826b101a1c2c7df832b1ef6392a4b2c26b1c951c2e40687fb008a1c2c4b283210e0a1a04614865f2272020c6e94965901a09ac7bd8f7d1c9520161968fc28e1b2d6c9268aec8e1709ac04b879f20e1011640680450e161c348838dfa8e1b1c2c269826b20e21e7c50c914a8e171c1440687fb008a1c2c135870d1bf62054725470d8e0a20343fd80450e161a04269826b279a3df48da470b8d02206c7bd8dfb27990116406804512c10b5e58b8b2d16e200bc54540e584d641c2022c0450ff6203438280e5279a1a02072c965012d01164068dfb139201143eb8be2808b27243fd880d0e0a36bc3d580050d02073c74d89650252440c3d480e509a62014385870d05e603141728b07232a07b40228e7705ae2ac45518a9d154a2a5c1ab85af07120bfa16bd29b05560e2416b88bf11ba34a48268b76808b2a145158a7b132a278c53b8a7324fa0aac02282d6960f15ac4e487fb101a1c146d78e9b0d02259409480e5100a134c687851f0b521304216866104322c1c3778a90960f0ddc3778b7716662ac42b0848e939309ac4b284d320fa20124b2c0e505e61fec269826b101a1c1411a879f163e2a4c7239071102e39d46148ab30d022cd421981cf0ac21abc02084f7102711dc5f78c4881cb20143fd880d0e0a36bc269826b13a60cbc2bc80e50f4608d479986ed170a30a4340845f279a204c03f8dd29027186c0098be3077307dc91840e58af21c143fd8e9b04d6039488e83b9105630ba072c7050ff620144068daf09a6204c3768b8318521a0422f83e501ca3ff4918481392ca20161358b07172d1fee269826b102620143cf87fa92cb1bbc269c26b1ed510ae2ef805684d720343e1842b1f4e134c5cd87a3174e259457389c917a62d5406885ef0a5224744628be5267a428c72393b91c563dec1798dbb04d52f96215902a97a710ac5e9902b26792f4e21584d317361f0c406823512ca04146fd8ca11d42297e40d8330939310ac2698b9b1f4e04142fe87c3101a15049b48e470ab215842a6933d165e2d5475080470079259621584d317363e9c3e187a3174e203461f8e2b12ca428c72385a504d625de938816292cb1f0c5e985a488571c242158b9509a71f0c26949619942010a269c7790b4910ae38485fd0f86203438287a314be38ac02190a31c8e27244b28961075e20343d18a5f008617f485187c31c8e27245d385e108561694269877d26a510ae3848aab0f8625947238e2b0fe617f49aa913d0ac238b4215897692c31f0c4b08ae5205a26149dc884916a641347508aaa93931e8c5d387c30bfa203402190a31c8e178452f8e2b0e261c5438487051f86181c179832715562b942d289c91c5a27cc62f4a5f8e121f0c2d28a5f17a71dfc99e4a5f901a206c61e87c30bfa1e542a08f7b065a32243d190a31bf635fc5a987a517a5203640685fd0f861ad49a9877d0b49272618486210fe6297c4e48a17078e2584572902d130a21244964ba796ca1c245b14afd9f4e) (ReplayFast.packedGroup 6 0x28aa2f4ccd90117330c5338111145e2e5c5d38a3f14c60cac36a808b14a61f9c7be8a6e8117330c53381110c9228ba044ccc314ce04445178089011617a45358649972e2e9c51f8a63037619222f4c0890fc217a46618a67022228bc08f8c8914c61fcc51f408b811217a43e18111145e330c53386c314a6255c3f3832b1ef629aa044ca33196e17a40888a2f1986299c361808918f63dec7b08a53147e15043d28a3b071e022c40b8a4a8117022c04786f51ada22a2044c5e9022228bc6618a670d860234044808b05e60cbc1958325146628ac51f8a3707260f7c46e8877117e20c47db8a4b039e08d40148beb14a6291c2aa930c8bd304445178cc314ce1b0c045808f14de04a452985e9097229ac4058d9f0f2e28ac1928043146e37ec52586f51af917a66618a670252294c0888a2f0bd23efc51f45e99986299c66888010bd132e63688cad975e010a1fac45707e9327e44c8eea94d3172c7784a018afe2802194c2bd065229a264aca530bbe365237ac5df0bca4f72266cdf50085083e36588c6822328cc64f804300d201ac027806d009a014410789dd097229ac08f8a630d2e044452981290afa29bc3878c951dc628dc51981db099a1bd264ac4b914d604445298819041e15f43d18a4f00d201ac027806d009a01444ee811f14c604a4537870f0b9a32e434b808d011e28fc6688151195a292c52b81131f9609247ae80ef1e01044625c8a6b0222242e3d18a4e914b1e84135411194660444515830f1149044631082051972012c521806900d6013c036804d00a2083c4ee84b914d6047c53181110a92292c8948a3f02da28dc69d8cbc82db16146fa8c9502da4c0a088ccb9148601a4035804f00da0134028820f13ba12e4535811f14c61a5c0888a4b2172242a088c5851972290c034806b009e01b40268051041e277425c8a6b023e298c34b8089011e44a451f8cd11a123bd423b841308663d9c29d8841022228dc3cc8d3b101629ba684c08b011e240c41a8101126a1bd43198a3719f317746fa48a59972290c034806b009e01b40268051041e277425c8a6b023e298c34b8089011628ac2b093d5149615ac05088a51e02240c062903c997332b430b8a56995f178482d44838906010a653c70f02a1229677a906312151bd6034806b009e01b40268051041e2774046808905ee4ea2107c04f00a201a4035806d009a083c98c8ca7195e013c028806900d601b4026820f2632013c036805100d60134034931b0dea29ac08f86ed14c517a6535811f14c5083e2f481b7195e0234044808f0162290c6618a670d6a33e4531826b0d5e229471a820f05e6073c7f6879b0d061f842a08433237a3b1a452c6b5011a023c452885d1822254c3ab87e1185e197c2a08cb899f3330c5338a33023e32da675c5cd20e533663cf8a6a99871dcc5194cb3a49e07222f4ca33193e013c036805100d601340348caf263617a4535811f198517a6027806d00a201ac0268069195e17a498d4b9790021fa45cb45e980da01ac0348051009a32cc2f44cd18fe620245cb4cc394c61bb46598a56997b1e7c5374cb988263bd265bc77914d532be3d08a6b09731de451940ad8cbe1c943d686eb097202b470a4cad8efa28ca653c76f14cd327e3b98a6699332da46b08b589907019c80d8cd098f720643cb4c398cbe198421481c3038e3dbc0334c358386071c5ee4b8f8d3a2e3a609c4fd09d21d82601c6cb195d2fd6214929e97db4d6c7794be5865635e25f0ca61152e0be45394bd3961e398456e4bb985f2330a5d3c7fd0fca2e5e537812914a52e3e21f87171e3d2e163d48a0696f32b443fd90a096d7010c610912d0afe173462c4b5b8f923eac5de85dd157e422c55a4b49855e2f646284b3589d6168a58fc27302aa019a583c7c90f963cd491e4ab395362b5458a8e2f1c892a4e34b897f18aa429c6d549d9955a2a3457384f316a904ce68281329027204c452495792ae47024acc7e1110238344abc11f22c922de0888f0091031f8470691c08213062c18a81089097322c6498330901b15ac64980a0859315ac788853b02ee0b22385c5010e151fee568811d173a047c78a463f8e0a33ca08ec7450c7e04723a3c41324d11c2e2e58f128c2f39f402144d38ef2168a241c5870b9a1f04016851b02aa120c78981170ca905460a8875688d31de41dd41bb904e351208ecb97173a41b460b8b490376392c40c8c2b0b9a15f408e8ec3188600b428d84290f8205547968f12823b305c5a481bb0afa392c40c87950d9e2acc3d28c2f171e30ac59a8b97173a2bb408e8ee91526499426941bb982e2e5c5ce907d16f22d245ce826b0f4606ec5c786170e162acc2348029166a2d6c6bf870d8d2a4972385cb97171e1e8c5bc8b9d04d61a5c3858b5b1afe1d1c92e8b348e172e74894870b0e1a2e72385cb1f171e1a5c102858516f22cd4025893d15da3cfc6fa8c9513ae3ca230bcb9703762e3c3d18b7916922e741358a930c2e2acc3fd880d166a134c385480d8e8e2d223fdc26b173a1e8c549861715662dac5bc93d5166a1d1e5ce8b970e1b39f4836461788d200a459a8b5b1afe3f8a269ca9315a20c3c40d8b8f16922d6c4408dfb18862bb45d589470efa23145c2861718561bfc0628f0083772d245cb8b9d03761ad4836428d819e032c5dc41bb8f462e5c13584d322ca))) (q (ReplayFast.packedGroup 6 0xcc76187a50f4628243c98a0688e30ef4513804300aa280c0188033006e11c42f785e5140e282c93493cb082602a42938475120621f408382f30ee1149e02188a90d121a843578a0f1872279a238c9eb006e015450180330a5a246463888a90086023c50980350062356c4f7847114163bf42be89f71bae0c2c4f386af189111c601b8055140600cc2968919106a22a4235808f142600c427b8d9908e21a842098e13141d0ef6454804308d60154501808f142600c401980370f5204a45038a0b0ce615242938919123a20d443e8d990d421abc50789e727023efc4f589e313ee0c2c6fb42d3970a289a02ac08f142600d40188033006e015450783bd1c6227ec32489e30cb227dc2c589e70d520c5416989ff0ab6105c23a890310fa04040848c4914162fdc50d42d38cb227dc32489e30b16279c18a808f14260ef471889fb00aa283c3548035006215ac1698a1b017e31244098a0a8cb3023c50983bd1912279c1de89eb0cb227bc1908c9d0a55196602a808f14260ef471889fb141e1aa432489e3061e3b2444e8bbf006a00cc16e4649811e284c1de8e3113f601545078035006200cc4e9857913de27ac32c89e705ee192232cc6c32511192635481bf19a90ef632483bd0f46281a1dec08f14260ef479889fa877b192440d89f71016289c08f8a1b077a282c02a8a0f011e284c01a80310d4219644f189d31d6227bc4f382fd1ff22f6462446598c92202c51383bd1416178440d89f7023e286c02a8a0f0cb21dec4f3802913fd192602a8693141d0ef602a8a0f104620643474055811e284c35a8a1f0c9228ac3c880551416208c40c8999146a286c5118f171c6e1a041788731142d015650f8649064227dc4f5808f1426274c4f183bd13ce1ad402a89fb006200cc2b0810910f218244a28a1a945727ac0478a130d6a37ec2954649943e0bcc0478a130d6a00d401886491446047c40b82351436279c5058a2b1c6230bc4fd85410cc21abc0db8d9917de0842515c08f14261ad43248a23046a282c5158a0713de00cc3f0880b1036289c4fb85e11fee27aa50bc6ef142d28ae3d186f4943f023c50985e98d6a2582088c98b0dd5023e04785e90222280c01a80310066010c6fd8c9d0d120bcc90e89470202231416e89ef06420c944fb89eb13ce312476486c71435023e0478a1e93bb18048454839864620e22f4c9eb0bd225763b98a1e928b047c32246938eea288a347ca230df2286a2f4c9eb0bd2289c345c80b0c8917a64f5864513d617a44f38035006200dc08f881b143627dc3878697061219d433bcbdb189119163bc8a228bd30444501858b902e1bd2088c58b144e17a4088880b0de904462f4858b144e19dc0888a0f0d161a3c349452b8efe27fa088c52b140e00cc01b85e90ce614bc48e88c50b16289c33b81110c8a279c34b869d0d27286c4fd905513fe1dfc4f546458f2e0bcc97d86448bd3287c2f4858b0f3e289a346c883038e34822c5c6770b16287c34986990d1a286c4fd8a0f121733b4021458b8a56281c01980370bde14bc48c8bd10b1622a650d811f0deb1924511428790463bec6e287af050d19de2958a07006a00cc01b808f143e19cc790852e8ce717bc2ef87fb0252282a2f4c76d144514ae29587a3144514ae295876d143d14ae3d48a27022200d4018803721a614ac2be92690b82104c2f48a1b0e1e19cc4f186770cea251460887a314461be45078e5313f6154423a46778d161a545078e5313f519ce0888035139236f44f589ef13ee0bd46a646498ef227aa2f4d0d30afa2fca295c7a9144e00d401b852b12322f4466d87ad142d162e01a80370ced14ae3d48a271416138e2f284b9806600dc297411d8df2283a088c11d022227aa19dc7f10f9104760478a1f0d1200d401b86c70d9a286c08e8a0b067614aa08ec08f143e1b344fd86c714361a2401a8033006e04a408e870f0cea251443484e313fe495c2c54111811e287c3448035006600dc5078673128a251c60888690202044450d84b90db214ac5058129144e1be451187a30b17281c2f7852e8a5727ec2a48d9889c7148c2a2852a8973044450d8a0f0d1219a401a803113ce1b6c8548ec9061e27dc37c89e30b16288a088ca0f0d1200d401886d513ce42a4764830f13ee1dec4128e54811f1dcc4f5408d914e2b0a045cb65023e2d9a044c95d16b101b65de87690f9101ae303804280d315346ad40518c224272027cb111a722dca026ca33196e242c02184b91496022c034806b009e01b40268051011227746618a67022228bc0478a2b011a29bc094880b14a64ddc2a68a4321123252046c08f1456010c6618a67023e298c25c8a4b011601a4035804f00da0134028808913ba04445178fb50bde0234521868b0b02415c52b8a3717ca034451f8ff71465023e0218cc314ce047c5318111145e0cbc2c2808f14de0234344879a811f330c53380430b0a0444517880b1e75023625c8a4b011601a4035804f00da0134028808913ba02340478ca68973330c5338111145e12e440b8a6a8117330c5338111145e022c535811f14c6334451f832b0bd229bc3f88a5309c6292c2b88c6e89c701a4035804f00da0134028808913ba330c533808b14d6047c5318cd1147e17a453787f114a61e8498d8111145e4b0452186950e1e1e8c52787e10bde138c5208a4726f2) (q (ReplayFast.packedGroup 6 0xe3c82e8ac70d664ec410486830e0a1e2435381cf152a390c3068ab489ff010c21485d509863bdc27f892d158d283e1a7877315722b444ce863106ea2adc8e4838f12fa232446783450686164c2978a0690072324467852f06850dce401852508661dcc021837319de0824505c6ab15750dce3b98ab910061d14292843300862b1c5d6901921ee40dc1b98aba9247164c0694373884e1b446328a7484131e0c87b878d0c1a0c0207cc491225a18c42ef897f008603e4329893311961dcc104834f06e6226455b84290baa130c3cf84ed15a21fb47cf87c90b261c141a382370dce1bac56442098c62177c4bf80f90ca624cc4918a0b0ee626743188043103e1e7c3d087a50f822b445648ab70b5234843f687cd0412124c742825b0d51282e2ef87731596200c3cf87a115a216943e44a078f422b2207cc631100e177c3b983c712fe1e7c07c8ad0940710a426141e380b2078a146c23d047e0a32069c5470d520d2411e823f0c86034c32c49ff868a27ee1a185930a5d18c631887a313dd27de1c78e1693df1dcc56046318f063082012c4a7004917f62e091e880f709ac03d44dd8e0a4e8c2fe448797262b2417d8ae480f701ec5c941778f3e2e843d28b030c4221b45b3874501f62744464894902ee38743748b310de612543e48981130633dc65f84870b62164c3548348890f13dc7008631028604ac0938233902601320a1c3470692050c35441778dda2e04310879f10da2e8404880b11715024675f874516ea143407d8d3d12fe3154648884302ee024465c8aae81232dd42868d3d12fe3154384874501f62d5c3a9922316ce1f0c0ea90a70de60244021850d1a7a25f446789d10b06394c2d485990b2e124c38e8b030f4a4422048cb5713a22a3c048828d046505de21987c30086109c5d7856917fa1b4429b8177155e186c0ed84dd15d2121c420804687a70f4c32249eb9b062abc8e28ae893cf319c16641318312060c098854693c71de4560498796264ee45b6495d8e1e189e3138e008f3b1f8411486c70f3925162c080428ce719cc322493796c20874592492da0322aea1b0c361271523ce55f8abb24ca29d20c9c20510b61fec94a819310a3081494a8a1d0e1e2142475cb35000922a65bf811f170522365bd8b13154e34ec562485f971a2d647d18b69166607845a3442fa26e10ba2bbcaa1053e2a545398a9d1ae2313c2bb485b909e2ac2399cabf158229d43998aba90af0eec3bc805c909f2d649b98b328f8b2cac5a88b61151203442a8818c83271fec80088d70326213a092c0890249064e0ed87fb257a1f942f78fa7165e43642a892290f8a064a428c1db209d213e55687e5156101360268d88806300c40268a92825f0134018812e851b00c4026828c908b00c402688ea827f00c4026813e8447013401882228d3f00c4026869e907b0134018892c81b7013406d4837809a2f2a419c04d00622f02417c031009a325a0f2c031009a0792409c031009a3b9a3b8c04d215d1c9e0268a4c8e2301343884161809a058227cc031009a13e238ec031009a367237ac031009a1c721d0c031009a0e82354c04d00623692349c03111191a3e0188a3c8d1700c44194673806220da32cc031105d1926018804d176d1916018804d10bd190e026803110b501c6018804d00e1174e026883c8b17013442b4059809a01622adc04d10a1151e026884e8a870134524452f80620134479452d809a2f5a0efc04d03bd14ae137929e8a4f4ee453a44e38ef239a226ccb110c862c32101c8251d4e24dc19582bd0e4e160410144b98d3a090223ac779157511c63bc8a94885f2ac45758b8d1666483442243bd95761de4599417585da05d417442d385a6146a1b1d01b1e490b4e4c3842c85472b7c56a880910022b9c08f8aea823b10bc174408f82f230ca02ac6010c0a004a01bd29f0f820aec690403193d600c44ae4035857a1afc78240338576174a018c03106d201545018033006e00d451387a9140e19cc2974035877a282c018836900aa138c5014031811e284c08e89fb0d8201545018031006621cc15189f7006a4b042c384ad1b7a279c4f5836313fe278c7a080b30a8e041a01ac2a313ee023c509811d13f600d440a89eb07d214aa01ac9eb054627dc02180551406282c51385e5011e284c08e89fb0d8200d401b83e9090a1604402881b09b2278c03489ee854704744fd80551406023c509803500660a8c4f783bd141627ac17a82dd118622fc434897f05a6150c4ff83e90d16132c51342d3806600dc2968f7f0bca0b4a1dec08f142604744fd86c10b0e4da437a42a3808621cc0478a13023a27ec3608055140600c401990571392279c4f189eb0546282c2a68108854704744fd808f1426167c322411d80aa280c0478a13006a00c402188a9023a15242a88a0b13c63ba4293860713ee279c151889d18920c244f542a380aa280c08e855113c6010c2a48a0b1dd227dc1de8a27006a2efc15185ef140e27ac80989ef064e1dc2151c36900aa12e4501411d80aa280c1de8a271152010c235808f142600cc01b847113c6181c4f386af023a282c2f28e9d1b3104764548043011e284c23889e30c0e279c3578585006a00c40198ee913ee047435a8c8b05520bcc15189ee823b11d4511811d115111d645483bd144e11c44f180431dd227dc3f980551406) (ReplayFast.packedGroup 6 0x124c3d58b0506a20edc482440780864e0454885410b0215f42b58b59080e2e6c34d936b15d611843d48fbf09bd11865ac80d105f22e8c8748c3b123a0ed4462897f05ba1f240e7863e880f012469c821b276e30dc1d7875d1fad086e9c388110e52198c9d884db043507f60f693a681cb2b3c34480431562101c2c0857d0ad62ccc76586af0cbe2e6c210851701ca30a433d8171a1da40740b8803b1cc20bac3c8836c81cb2ac402185811666161454880410ad62d642be8b770a8210cc230808301ca07f47308b1d1c7a1f843c88811174643a4292891d076a21f44bf8eb5021103960e78b5916ee07e45758d5b0bca03947f84407959e1a240218c2f19161f8420390b51926341c77b8cef16ee2c745d1804b0cbe1084220844f27621a040e78da90952130c03381f915d60cc48098f59117e311c5b444c397462c7485a8b77159e010c28e81c918ee17140a68153278612e457583311fee03147ba44b985ca029a254cef90ec9113e021865f084233bc77b8d07216a322c396895f0e4a38642278db7035e222c0e482e50a3a018405385a10bb5113e4c580431a1e0efc22781c91a0a01845f1860f0bb5113e021939900ce323c2e2814d069a1eca220c043185e197c2108cef16663bdc6838c93216a1f846458ab1159e3864211895f08823b2c1df844f2732019c7c480bb0661113e0219195016e0bc442544418e0a02a45d18b77008606bc33e9195016e14ec5488f9921d215844448cff0f91108e70c93b10d0206bc0e4919504de1d946918f950a71101e558868900862e6c35784c8879f32b459940f98f0603e461043b795d62c74582838913aa237446d88bf119234641a18345047606ac38e428385064aaa1b9c4cf098e11da103c3b7040d08ae5998b59241a12e40018e8082871c741a440f98ee6010c89680f90286315c5614143828603e43b9804315762b0c2e6822b14ea0dcc3d0879f15a21f0477587a50fc2208456585a5156e2ae43558c7f063233ea1b9c77304562aec021877301f22b0c2e6912d0c621e7c56887a10f4a0dcc2038ab90fde0f3a203c0430f3e173444c837b08520c6c32f85210ace1a2480b83d90d7201d21e7c79f1a3e283a1b9c0430bba17bc55f8f250ace14e40aa8eee8637010c15bc06500c6272a115c77301f22b0c3c18b6b008615fc2e6899d028644b431887cf0a3602ec3cf80b70852019c56881a704b60adc3d08ac90f4a125c24991cf0e3a08aa15bc7e10fde1f0444c86528457473c3b9804314021e7c2038ad10b9a15fc28d84290d122d6c4bf897d18aa25a4464878d04561f0441090f70b6a1ae4775915884570d3c44c8cf50689050e89680430a821dcc55d80f91586173428d84290aca29d428e80bb00ce096c3cf8ad118b202dc0d38a01133a1e1431887a102861e9456484071dd6327c8e7849709262d6c1a78ab90e3a27da0a1d12d008615043b98abb0a9e03e456185cd0a3610a42b28a750a3a02ec033825b0f3e2b4462c80b7034e280432e8abf133a1e1c3c587850c621e0c3d087a51592101c8e7849709262d6c38e897f12fa22fc62a88c9028608ac55a8df503f237c412281b484570e7472183490413073c11b81b482872b2c56386dd192220e42198ab50a7603146dd40f9a25a1dcc248862101f2152c2af8abb008615043b984271ca6147c690924b245e2afc11580b681f344b43b9804301f22afc10481430f763ab2115c44f1b59050e3b986310286178427a41438ee6281c3b9863101f22aec10487e1157e2674310849509261e7c568822b103e2b2c61886f30dca25f44c188c9197e321c00d85930f4a050c55b422b8ee62b4455d87e1225a1e0c416822b056e2b1c18d8a9519ae11044b3431ba25a010c77b8e190d96203c32f81c70386019c48d8421017204cc00942b78d3233ec69e422b8ee62ae43c1804305e60c6418083170e5e29d442086cb1bea13949d642098c6244b43b980430f422b24249899d04121f042d485d51a421e943cf825b156e2b443f685e104560f1c1b983cf080e1f244bf8983063625a465f8a950f1a18bc15b82f31c81101e56885a50d66397218dc97f12fa260c4b488cf197e1e3474285990c5e0c6c095804c879f1fb4310877300862ebc3308abb04de4a7c5658c310892321a1b9c77300861a243538661038e2a52115c5e10fda1dcc55b899d0ede1db455c91c7071e017c4bf897d130625a446488cf197e3a14297862f00b20d0c4a683cf0f1a1d3c38142098ee603e42488631225a2afc02182090852226455c88070f3e2b442f08a0e841318840ae889906ea1efc02185211b4e19920aec04300c6175421184c30a42146c2b6865f202e3bbc03a86cb0a16285426d853e81fb203c4af8cc9002503e6021912d0c62177c07c83b50a4a101c267852912d231543b9899d0f3e2b443f6820915960dcc1e3852d19de13fc55d84a90b621aac3c6822b09ee1aac3f687c91302260c67b8cbf2346006c0ae80fd009914b63b9899d018a2b1c5d68e4d0f1a19c417981cf0a5a0bb455a44ff8bbe010c6778abb1e8e24bc6138c31140d08263b9912d0c62177c07c83b50f3e2b443108491008613fc1048899103e1e843e08ac919da348455d82bb20ba36c494f42098ee644b431885df01f20ed44b4879f15a21fb429284330ee62ae402187a10f4a2b246768ab71576)))) (q (q (ReplayFast.packedGroup 6 0xcc40e5856b1d96197c0fc82e50842145c3d2879f014e00143fd895702464a920e5c04321463ccc3ca87fb12ae1e943dd80050cc214740db80a918fe0d444f3415f89fe2a6a097c043005e1a24851811f013e16144e481051f863ccc17987fb12ae04bc2918617252a133c3d085e51d9609ac8af81cf130233dc20e8c5f04fa2a6a097c02f013e057c02186892146047c0e582ad025e39f426742ad820a2a6c73e827d8d5e2c220afc6890086161479987fb023e04144e483cf19de057a0e5c1050d12272454b86af1cfa2b5a097c043005e1a2485185851e66255c3fd8fc305e6047c0828393025e11ac357929515421e843d18dcb04d63a2c7218ff7039e031403e89f517c504be021809f1cfa2a74017811f020a0aac34480430b0a3ccc3fd83931f860bcc04f8e7d0f421e8c4d6826b165a2c943e58e43130a075c424836112260f6c1af8222813f00bc3da868901f2010c22c811f214609f44548b6d158a072c4378aa71142160434b8f330f2a1e6c5bd87fb0fc2206c1798c53039a0ab407b89a7013e3cc45a7409f87261ed445489c10bca132c7fb8c5f12fe25f44c280d501ae074c0eb83b5119e212420c8e9906c20f7c1ed852506be18a43d18b5f025e027a156c11f03961a24021886f0b021e5440d8c531e661fec13e8ac521462db454387a316be25dc0fec7a50009072e0218689214609f45b687b5115200a45ea82ad16521a5427b8b7b0c0e07f4543804903962b849a38b6d1626261c404818b0ff635f43d48d92855b010c851858126024b4c9bb8f3315c22a1c40d89870ff509f602186892146047c3be8acb15861a843518abb152a160498092d300523ccc4498ab514ea2f543fd93b91571039607286a3135503965568691171100be87d80e5005e2792113c45d1b5905c621f8ce2805f03940b8822700864e043bc8689157229d4017840f158620040c580710a8216042b58abb157e229c02b8ab5210a1fec13e862f0c6616bc2368ac10a4a0ed44bf89730e0a1eb49d18e5c80af20049dc805715a216bc3d48ac084fb24cc49783b5184e40644b98ac70e0a4e8a038c04327021de453a8ab9081e2b0c0c588010e8a2674102879b27be341c1798ab51cca1fec9dc8abf00e222fc81480c517c6177423d8983130a32fc42483df07ba354c1b283670f6e062c506862f094a131c2b0855b09f101c640088dd12fe0f7c1ee83970f96135413e836500e222bc156440f8afa42d2017c04302e24e04072877914ea089c55c868901f2166c565802f025215f43fd879b27be0bcc55a8e6508562afc2a5901b0c6e071c29c80c505b63acc45f8abb12fe1a543e58ac7081e01ea2a5c57d15964e043448e53186a343c0248abb0d2a2b1c6e5852f1be207c46e1452f8a72414c777442b81f220c445f897f1f021f2c56087ad00f500be2cd804327021de453a8ab90d122b0c2978ad10f522b042d7802f157e1534063402f8ef2010c344852f15a22b2c9c0856b27be00bc73e8aba805f1de456187a9158216bc53a8ab9005e24ec42487ab22dd031e021938114ea062c55f88a7085618bc55a893320ae0ed455d8f8b0a4a031c563452f95864e0453a8ab90f863a944158abf25f64ee455a422780864e043bc8689065634e40dd8be5132e328431a85410ff62aec5658a750d2a2b1c1138ab50a5b2b0c55f8acb114e13dc61d83b5126625fc25a897315821eb402242278656226a0b8c0e50ef21a2402182270a8216042be856b0b0a05c41e7850ba6c22a545618abf14ea2ad45308af3114e034461d8ac7123a3b2c25cc8c51a8105c602182270afa03943bc81711572200456141718086089c2c080e50ef205c43fd83cf008615ac2c087790d12204454a8abb0d3a2b1c394865f2762108471e4171844e03943bc84b91572010c3bc85410b0215f42b58585152a1a245618abb157e29d413088a70d3a062c89d8ac7000a3b2c3d8865f03f22b04210851702e216bc219862f1962358225fc4bf164d12e60218581097113fe58486af1631089e3448cad044e42d407284b98ef20f3a113c0e50ef2089c25c83ce899f2c9c55286af16e512e607282270ef212e225fc69d16dd12e602186891a0e1fec3ca8825097e1084214879b152a2b0c55d8ab90d3a2b1c261844f27621a046d484a900ce073c17980430a3a17240a68ac109922ad40fc84b889933fe462e874c89871e544128ab915762b0c54a80431a0e1fec21084290f360bcc3f08e1908461c144af84c3035e07147658067077e02ec7c4884a898702a402180b7232a29d40c585610082042c4398c270f92177429c88a6897f1a2432f43cf952a2aec3578aca844f1a2465640e58d1203e45cf80e5171a43ec261822715621a741e742278d121e6c5c690fb00864e049ef8be502b62e6c34a8b33084e146c4eb822700ce071c4414227884e12fc113888282b71e54411815a898703e45cf80e5171a010c2a085810afa15ac2c28b3316b24834548869d0d2a2ac45cd8d39163a2b3c185840715d64edc67182438712090a203cd3916b22ddc19290851746470487483cb22ea1ebc8498b9481cb43ec07c8b9f0d12010c56780e52702101c6eb8be5076e42d40adcd0702b50ede02180f9173e2b3c2038be519160bcc61787e127020edc61c882a876f2c7407c8b9f1bae2bac3d481290f4e2da47cc8b95092e) (q (ReplayFast.packedGroup 6 0xdfe2b5824f80260ec473d828901720554127834c85130ac4777828908c509d63b682850492010c207856b1dc604a408993df005e406c2e786390b822f8c13a87b3098e47bc2c88eef0a3e108406081c50496073c0fc8ebb22922ccc5488b8d00822f144a3810118922c7213ac0430ad64f7c3d780431dde0dfc28f84210182071413a4249808615ac4cc8ee3081e044c0948c2f1bf6327412480a124ae406c210865d1e02427c172824b036a09343d94285808615ac08f8c43050a173440c899904910a163cf87fb0f4a001408f87a104d6010c2b58c430f461ed43b693df0096195c0b69165054a01645398a9d08922a9202cc02f0086143c1ee89a914f62c2458b8b0f162201042b085e1092613dc618897f12fa23f446782851d0a1bcc02c88ee87bb00bc07c80430a1e0abc1558981130a33dc42487571d32218c43083dd1bb62dc21eec4ab055e25f4464838f05561bcc372834306aa01647dc89bd091226e2152c11f0f3e45943fd87a5000a1e8c3d087b501f2010c28789cd1f4e022c5568b1917222dcc244849303160c541c78977054a0f743c2c05910c51db6021856b21f61ed408f87a10f4a1e7c0148c43017e09ac00287fb22ca1d72224ce8b15562a8c54d856118621124141475d921e25944c68683091a11ea3a7c0430ad62a445998b77163a3e640208561062a41e4017804310f221cc5e88c271d062e543d787ad000a058c5b4472f92a6254462a8c271d051cb699191ee8e4b2a445c68b3316b23fc47e7471ba69e1fec38d877915222e345998b59226e43a47e7471b9576229c1ec440780864f7c2be8541171a2ccc9068406818f1de42d780c715711c0e7de8f008e03130476d82c88dcf343c7e580a9243e3c0202bc779157229d455f88a700ad1b464798ac68d5720940218485101a37ec87d8429084245b2130c04321f60cc413086c7132e32843bc8a548d4f215c3fd46919f522e32346c8d507761df44464683968a2c4a33dc00522ee0e3c5a243658ac20d92338c54d1ee5162e2c587008cc7478c31fc27b175518de5bd8b4f1b263384594418389ee3c9c82f8b5116a626d42dd81828c633e9c597856121bd183e8d58b4c8b8b186c7a445b59c42088a0c1c1890306204a0eec493092e00bc095871d024e088c38d81dc8b431b4434643e18da21a3475643dd86aa049c73c83dc850713dc1f041ad83b61322066c04103b60c0c0178cd504220334064889f113a2f9c5df8f9118da0a0c37381ad105d166e1c791d11b81152e5a28e0288db2ca458988091336240409c41cba1f61e84135805b08f643ec3d180431036366c23683b512fe068c2ef833b039514ae09d81292205149e4f18b688a2f1de409745139eae010a27fc08300fe4dba227d0fb0882113a27cc04319de012c31087790b5e13e455d8ab9114e2afc2a488010a4a14a421980c518521c1439487fb0f92260c65f862f02fa062c53a85850986046a038c07102b513e602188e3104a324c6fd85410a15135602193810c421de45168a7515762ad45f28d45102a34e42b0856b0a5a1fea263c471156112ce2f084a58ff608a43e4447b95961df4454446d8346235410e821f18b510666fd802914be32821b3c51316a90d965408b0d183a2c8a1b0ca87259e08765af93c915c104be20c8ab8813f0cc4650406d8852226201fcb1b17322e4c4e88ba120d601ec95286f30e3900be07c802f013e00fc09783610d12010c5d786610cbe10a40368d210b9a14aa036c03f01f200bc344809f025e197c3cf8ba10f4a2c0c021842108522ebc59886610f422e4c3d18b670f820d3c1398b1f1132147458d854100da0e3c5ba8a01121a2a3c5ab85ef19ca2ba41b28b8b0e2e309410e43659ce636dc0f981c886c31a24021865f08521e7c07d8a7119d641aa097c02f0f4a00bc3d080f9007e04bc5c9406d81f200fc58189d1071e058c2f0806c825f03e401f8b030fc22b344e8802f00861e8c3cf87bd01f62d9c5d0881f1dd62c6c5ba886d071e0d440b1806d92fa232446789fb051500fe04f802f0d12010c036803f0b021a34729403f88da00141b38043005e1a24851809f00da3dc41b089570ff604bc9c08029023e1e843d187bb0cc2197c1358d7f038e070c21484210f92019c4bf897d1306261405c88bf076a232465f88490a3a4a9c2a0879106ca11ec44d803e88f71a5410e8b5488db1e940174419956a149c55f4367808600bc34490a3013e01b47b8836112ae1fec09793810052047c3ca87a30f424bec2a08d7f22be25fc4be8983130a22fc4648cbf10921e941b2cd7f12ae1fec0028a09139e221c7ad8d67055a4a9c8a789df0b263d1a1b0c79f005d0d7e2598ab4855b2b2c8cb8afc825f3dc4021938100521a24851811f14f62c4458c8b0d09b22c242b08695162a04bc0e5c79f0ff505ee0688f53187504be021938114f6459c3528c9b15aa034461d891d076a23144bf82dd02f61f22036c043005e1a24851811f013e04bc1e387a3187e206c6cd87a11ef630ac6fd879504d60bcc94a84cf0a823b2c0e787a5000a1e7c3fd8d7f13b21fc4036897f117e02146ee86af152d04be021802f0d12428c08f809f025e39f494a84cf079e1e8413587a302be072c7f68ca10fc2202c3fd8d7f0f92261442487a504fb00141c7898f2009072e08f87a104d6010c8518e7d0b22) (ReplayFast.packedGroup 6 0x399410a8ab8819b010c87d840f269e0ef401c802f2616017438d8561098e1eb41018527276e255c0634071877a43ec3e18039008647bc038938126160334002839d024a2b3c3f28ece824b1de417c8b8d02e22d62066c04321f64e048f787c30f621ebc09290e10ef21f940dd8e651d9d01c63e18039005e010c26386a700ba3ba411490e10f5e094202ec6d10ef2213c5c64039805e010c2b5803900e201740f68143098e47bc98590fb077a2984984822101423c0438184130842031481080f10132098400282c70fc237ec08780cd0ff6235c6dd87e524da3a32066c52721f6010c2b581290f4e4d3c9ec8ebb0ffa0504249849713aa2b3c5c6883301990b1e98484c7008247bc01782510ff604a43d3934f04d6158427b847911f22f9c636922084c34c24263802f0f561ec43d787fb0a4e3aec24a849704c223045e88faf17e2475a130c3a51e1e0b7432481db03a627143454221a612131c985804114c243ec8f780430ad600bc35a8c8d185e372c19887e1144221c440a8433269e1fec2b084f708ee23e46138bbf03e200143d887af0a4e09ac259414383da01740388039008615ac3da87a10f461e943cf841904d600143fd82210d6a243c05f896511aa11ec7ea81a314c20e743f88493092e390c63e86ed0de61b940e988c91382050a110c79f0ff61e9400281ed00ba01c401c80430ad602847808703018a4084687890d0f763274179826104420b1c4e68fa7155a2b9c5b98b2f17122b2c2b080cd0082076c16588ba858f1fc456f8aa5054e2dba130c0430072017420c81ed00e21b6c2b580a11e021c0c8108d0f0f763d743df890d1f421e943cf87a30b8a0f14878829d078e327406287fb000a1e841358523005e485c16f82c715122b8c554826116550b1e1798043058e254c39788bf1b762b92163c26b058e1d5a16fc043007201742b580a11e021c0c810890d03da01c420c86db0f3e1fec3d280050f4209ac2918adf150a2c9c1308aa4858f0bcc1358f691b6a376c54e82a7873a18fa14accf717a21202142ccfd1e0109861ce8041060600bc7218bbd174a076c0eb897f1bb2158445f88fd074a0dcc6fe8bfb0c8907c64f88dff1b7507b6021802921f61b3c61c82608013372c0f681f10012004c141cd0517c509860388043005215ac87d8be50a561b3c6fd83bd00ba4c2c8f78039005e4d3c752856109ee1ea43d587d70a4e3c442198d5d11be24d426a828316390176021805d00524e0487d405d80e20414089805d21f6243c4b2898d0f421e943cf912904d600143fd8959091a1a0a02ec043007201c40828113005e017489488d3065a4d3c3fd8229191a09443d887af0a4e3aec2f086ef26390946263800509a62ad47268fe7158d0176021803900e20414089856b00ba1e843d2879f04d6001450487fb12b21f2c4bf897d130222fc62a88c919ee038461786b50f76114468740e1941200bc1538295248e4ebc3728c6b258d017607086a700ba1eac89040e1808615ac2488227185e20ac3ea805107ca0ee4679405d959e01743d5898880e300e4021856b005e047c0389315009643ec263840f0d8e355c9a792a1100a1fec179825115d62c7456780e1171a046e0d68ffb23aa149a070c043023e43ec3638805081e4c542b580e1101e11049f48d0f0236054c71d425180e2047c0218039262a43ec36392a105e615ac6ab87fb100a103c440934f098e012c2488779156a2ae47328215044e197c070880f09864fa416f8f591c75085656381db035a390c29387ad24a501c608f8039008615ac35582150daa01c487d4215823e43ec01c811f0d56010c2b5884b04c100e6021856b0eda4f7c025828504a20b1c01c8e611aae255c2638591269e0ef498580410ac23bec209837f1e02031410a810906ed085602080430ad6355c3fd86c7005e21e44398c71106a309c7408479086613b429b85dd0f921c143b28661053a06dc10a437f80861b1c77d8421085215ac9ef80fd101e03bc1df8f89144214e4693867d02e6108c05342c7808605b4706832707d500e61288285008615ac3b693df005e00e47c983210ff61e746468ca1269e131c1de930b0142104c087852704ea13dc8f742758ac2386c47c8835184e24d425a8bb080730944142934f050a09d401c91ee84eb0944142876d008615ac3d387af0f5a1fec4158c2f0a4e178413a40398eda0a1412880390b520b1c021802f077a4c2c75d856106fe1ad4247837686ff158427b856b0142104c70d8835126a1bbc5a042c7808615ac9ef84c68073010c7e584131a1e02a412882850ad61db49ef802f098e47bc2c8934f00722f8c06283bd09ee4c2c0208561080500e61428251269e010c2b5876d27be47bc263852b005e177416387a704d6452490d8b331522158401c42c7850a09449a791ef008615ac3b693df098e3f2c295802f0ff620ac6178dfb021e09d43d7826b1d76416c4c08cf7275e1bbc3a74275850a149c128934f008615ac3b693df098e14ac79185310e9e260c3bc85af0cf1094614280430ad61db49ef84910252103c0898ee313321fec29582751a1e3f2c62c8e870852416432685dd0c0217ec009837f000a1ecc128829105321baa128d1ef098e004c01780430512018405c82c703ea094414d81b50a6206dc4bf885d07621de45e68ab919522aea1d8d00f1521))) (q (ReplayFast.packedGroup 6 0x4463348005023e09ac3da80430afa3b8c40c90a31bae30bc2a5847b121e42dc070c2af1b8e3a62066c071004a00e4017849100864c2c1de90fb019a1ad49b584c71d96073c32f841301c21c146148433227202049ad81170ef22afc2a88e8111f20da42928d610bca149c088934e822f1f0c017849100862d642a88e8111f20da42928c9921d204463d885c10afa095a070c41321f61ad49b584c7261600bc02180e116b22b3c2a881110afa3b8c2078b1d173614ac30488df13023a643e480050f620222088cb590aa21f0c87481111cc2410c12984a482230c3c02087c31f32255c3e4897f10ee217444482cb0421038620990fb0d6a4dac263930b005e1de455f855101c24d3c4b9897f130a23f41da88491c3613dc8f78e6109f22ae42938a3112510386985855121f61ad49b584c70082010c2be8ee3081e2ae42c8852b15960e8c4c082af1f5600143d88526819b43ec1de8071261600943e18039005e010c06680e10fc24bec26381110ef21fa43f18efd157104463e1804316b22e342a88fcf045602243a390e881c303341de807126161f0c01c802f0922010c0708b59171a1a447e785270bba43a49e585c11cf6169a070c0cd21f60ef4038930b007200bc24880430ef22afc56388ad119a3f3c9a785270bba15f420787b1063617f2066d0fb077a01c498580250f8600e4248804301c21de47269253081e1eb43f180cd0a4d038638290fb0f861d0489b8dc5080e0442066c70521f61f0c0218779157e39349298551081e371473086eb269e031c4c54071804a1f0c01c802f008636844e487e100e20ef487d86c70d6a03343d6852701c239343bc874081c31a443bc9049119a2b1a066c043004a272403890fb0d6a1b1c2c283bd1b421f841938039005e09ac2ff872d0d22149a038c043004a36843f085850f8600e401787b5023e1e843d187a518862064082826b1afe00143e4897f1302261462a8cf7109201c43ae81710936183c8a893af1d3226c2038c043004a36843f087a1023e09ac01c87c310321e8c6bf87c912fe3154082802f022d00963e18039008600940668071023e1e843d1826b0fba4594583898119ee25f4464897f18aa22fc038811f0f86033402180250fba45943d280050f4209ac082811901c204940b8c0430b0a30bc35a81678f76050e228851c824b01c43d280050f42047c1358025020a1ed4066803912ca2f540e587f10eb904660128071023e04143d08039005e010c08bd3810c0e43bc3be849a819b0094064807180e24c22064c0430b0a047c2e68819005a146c7a78117214a3b52012c039019a2b6c0a18043004a00e40668b4d0afa2b6c540802f16960464092811f0f421e9440c80c916aa09ac002879911820abc5e88b0d06562f5461791fe824b00e4066807115b504660128039019a2d3456d8a8112fe22fc03880c9808615f44da811f0f421e9440c8b5516a600143cc8495092e0e7417982d905b60e9406481df16a230bc84140cd804a00e402180cd024a059c0b8811f0f421e9408c826b000a2c9c592839d0afa20642f787990fa60bcc4bf88bf230105c603880cc82cf03340a1c7a300e104960668025007229f403881198086047c3d087a30f4a09ac002839d023226545428a8b150615f440c90a3092a125c2f787990fa60bcc4bf88bf1b760b643b880d701aa2a243618a7303a6075c33941198f4a001408f87a104d61e8c07c8551024a339408c85ef011504963d28005073a047c3d0826b0f46010c092857d005a02a408388191eba1a0a083c55101a21f0c63782f306564604461887b10d2041c61d8041053d04963e18ac31afe450a08cc83118ba0aba066c025005e010c53b8ad715be4c2408f87a10f46428c1358add0bde3f3c57186b52135009601280cd14ee2b5c2a693091342179408f87a10f461e945738ae504d62b7400287f119ce124c24b8a5d031a25f44c188c9119e32fc74286f31246318a066c0250bca188401c80cd14fa153461d83b512fe01c408f87a126890336012803900e215242f2802f023e1e843d187a504d600141ce87d312fe26044c183b519ee32fc61d85f70bce469c4ca8fa71506124c27b87f10de63a241198632804b18843e1803915022b6c591856100e22f5408f87a10f461e9432b8b5516a635fc27b87f11862273c4bf8f7115420104181802f0086143c45f88fd18aa0e9470d847706e61014253802511d223c41c086430896429c24c409b8ce23dcc2a48a7c80e31f0c01c804321f601c435a809b261603343f08c2f1fda15042be82f3269e1f9c5ac90e902f63b2a066c09b261643ec03886b5077a1f0c01c8043019a2b3c5ac855108c2103c1ae84ad076e0cc2066c09b261643ec03886b5077a00e43bc8abf0aa203349a7852d00ae34e428540cd8f86010c20784ad1cca10ac55c409ba1f601c435a87c3007212440218585100a3f0c04d8ecb05e61f840e7865f084204643bc8abf1cca2ae472182d90e0a22fc614897f199644e42658f8126b64d3c0668526823343ec02180710d6a161401c8ecb0cbe10840e7880501361f847e182f30f8612447d18b59163a390c16c8705117e30a44bf8ccb2272132c81d935b16ee03363d8816680e30ef487d87c30072010c038840f0d8e4d3c0668585263e20147e184c712ae0bcc09287791f4604645c641258f86) (q (ReplayFast.packedGroup 6 0x29c40a8c10d1861045e07c80250f4a2c0c3da849300e21c240a88b8b0d722abc0218491044e195c4e8850f0b9a146c214816b1396096c0088b1b071e0abc4be89851192212408b8e9906aa1e12008c8990021054632b80f9004a02440388745008619a436e911516ce040c3cf81510ace173428d8c59085219740b589cb02ba1f84839906a82bb096c01280f90f3e2e843d28b030f6a124c24b80710e8a1b7c4e880430a1e05c40ae8237047e05d458d803f071e1e0408b83550ba505d644c90c882d7010c486856701f200943d28b030f3e124c24b809100e21d1436f8d0101722b3441081a7007d0576249849502d605720b8c071005e232c4648c5512fa41120b5c66900e21b7c2ca859302d63b420aec0f9004a2744021850f06920d1c1d086a906b6219a0a8c79f17422d9c383874516ea29c460a810d92fa1b940bb410381f200948848070812301c401280f9008602bc6779115171630843cf8c57174221b404840af80e2009407c8ebe80e3009407c8043173201c4676810c80e303e4012845902321e8c07c808b09261254012879f17421e945818b9900e22c6c40f810313a200bc021803717162b3438b81511132327c3e08b7510da16a4690825b05764a7c3658aaf02ba2ba40b587d3070e1aa41fc835b1d0a049c18f83fd124e2a3c0be80ae82d703e401289d112fe25f462a88cf03ba16620aed12712a9054624880430baa280c214850102b904660128c208207009461080f9004a01c458d8103021a2cc45ab8b99005e010c3d1879f01162e8401b8b8b068215042a98ba9033a327c2e68ef0806f207c77b86b31132327c01b410d804a03e422c4103804a03e422c80f9004a242c5cc407181f200940388b03004a03a63d28c2080e3009407c8071071e03a2038c0f9004a01c4074cba10f3e3082038c025222a01c43e18339078e03e40128b990dbe010c5b387b3103a03a408b88cb119221dc42e88bf11fa0ed44be810d1d2e1f4c38b8b8b02061f3c22c86b308a1040e07c802517321b7c3e183390f660464557871717161c7c382881d16ce124c24a8621005e2a3c18a810316ae05445988553008217e46b086f5086624249d8868709f62e040e7865b0421054635e85030ec1040e07c8025151e2e2c02185cd103a0f1c01784910ace2434495851b01522cc420980410206031429c853b0c0a10cc7438ec108e5040e18a8dbb02060f5c0bf83d31bc104362e685dd0bde2d5c2b3890d0a72193c08681691d0d046601280f90e0a1c5c5c586bf1f1a1a0457481cf20262b3208bc0f9004a27441a28343024e04ac11e823b044503a6021834f1dd501c607c802516ea01c45b385e102c625f446488cf01d20d4456640e981f200944e889fe80e34454012c043004a39f403887a10f4a1e7c3fd8005018e047c13587b500861a0c23d82af12fe261445f8849022e243c82b80e8822f3a6485b40e991aa010c2c0802924f203a2063c11f0f6a010c2c08c43103631bc6cb937711aa11ec7ea82f3121e0e7433140718086009402ece7d21f500e636980431cfa0aca012c043007200943fd81290f3e1e9c9a783bd21f601c406388d32616158402e87791bf20446363850a80bb00943fd879f00e2131c1de8043018e234c985804102524d3c2b0881521f61ea42938039005e2d64567830f02223984363930900ba087c42387291d96246421981cf20d1044601287fb0f3e01c42638043018e234c9858acf061e00e45ac90fb02524d3c3d485270f4e00bc13587250d6a144c4a781cf030a4c22063c0250ff61e7c03884c70f4e3aec1de8129269e1ea429387ab000a00e406391ef04d614ac8a489d516b22b3c58e8309071604e40ec895b0b62212437985b4818f01c401287fb0f3e43ec0948d5710221b1c1b64071804a1fec3cf90fb02524d3c3d580050f5200e40219381019a01c4842930900ae2d647f88afb163901c601287fb0f3e43ec0668129269e0ef402193812616158436787a90a4e1e9c01c826b0d36031c03840cd865618d2038d0fb005e0edc39240599d0e05ac0b482ea804b00943e18039005e01c4066811f0f421e8c3d2826b00b204440928d7f20de046408b8a7d16462c9c5968b25165e2cac190854d0fe2210c3a4818c824b047c021857d1dc620642e6802d0f320c9436d831b1f6104660888059019a047c3d0826b0f4a1e8c03880250f8600e40178d7f20de1df408b8c430a8218dc86f8119150a2d347e78b6e8233310c2a0881b0642047c3d0826b005e010c19d87f109ee26044c18cf7197e1d5c319829d02fa100444c837908522f2433281af02e9045e3be800504d61f0c4ab91cd12fe261462a88490c1e454487786cf04f9044602c80cd0f4a001408f87a104d61e8c03880250f8600e40178043214630fc6bf906f12ae47344bf89811306261462a8cf7197e21243079151254e18c40c1898f254a164c5414059819a1e9400287a30f4201c40128111084a016453e8b27164a2aec4c689770d6a30fc5844059804a03343d087a30f4a0444002807100b229cc4878a95154a2a8c35a8977187e2a6a02cc025019a1e843d187a50222001408f826b0f6a01c43e18039022e195c35a8c3f054a255c02c41178f8635fc135802f01f2259423d8bd51faa068c2a4833b0fe213dc24a818d130605443768265000232fc1508845150d) (ReplayFast.packedGroup 6 0x7440e9d189123a0ed4462893303a64bec575824322d1074e0948b770f52022c3f0881114322e6a0e8c7a916b203343678129043636dc5cd869b03e6137a0e5c1c30d9e1e6c3ca82191b6e33cc83f87d9050611320d7c6b51da5068e1b38b72822b1b0c408832524d607cc6eb8395270a012408a83af0fb60bba0c3c7790119015e3da8057269d060e5b7817516a105ee5528aa102eb17942ef87fb0f52022a0b8c6ef0f4e2dc20b5c7a7251d03e63cf8a7081db1e0c3b989ba8127073c1908fe88117024c5af878301da022c07c40ed81262d7c9f2809301da2d7a0aec3971b8e244a0a8c559082e1f1a0a3c7a704d504367e582851a1d040e1978fc281f31dd45b440ed8f422a62056ce7112f20e7a049c093015a2c3c40d8526815b024c05687fb10222d944058b690dde1e9c5b140e980e615e49ef804b02da0a02058c421005f1b1c6778e19131600bc3d980b1007e07e46e580fd24163e22058ce1913160724139826f01620ecc07640b18d8e43b407e8d22815b149c049881916ba1e0c0458ac1015a205c55180b10c2e2c9409c895b10923a640fe40b1823e2292056c11f114a02b45b087c3012620646bf8b4b15822d743c1808b016203a498f85410d4a0f1c56e923d05ea3f247e2897f086622fc335907e81d31ad4049881916ba2a0c9dc936b15b902c60568b610f86024c40c8d7f16ba1e0c04587e115461f244c08cf7027202c459240ad812620645a58ac116ba1e0c04587e10e1e02b455182ab0d2e3f4c30b8b24815b1e0c045870f16961f0c04988191afe2d740568add27be03a44bf833a81d3034c6858be881a7315467840ad8f06022c38786690f86024c40c8d7f16962d749dc8fc9150625fc98f9033076a150449b40938f06024c58780ad0ff603a4167839301a6040c5b08527011603e43f9870f102e1f2c4ef8d6f1581040e0698a8301d202b43fd8093161e30bc0818b4b2772228c5ae41038d6a1ffa069c0930206034c5b04103a56e024c05687fb01d2149c07cc669161e2a8c17e878301161fcc07c81fc81d32b044f18b69023e2b7497d80ad0f4209ac3fd8093161e1e0c04587f3154603a42cd800481d3278c3d28b68815b02b408f852681a730bc2bc8f54815b2d943d38b630f3e1bbc5b440938a4e1e7c56080d3015a2d943638797065a2a0c1e38bd301262d846a28aa3164a010c9328dfb169502b60218d9b015a2b046a28745021a010c6cd809316c21fec55180af15ba0bdc0818005073a03a407c410d9856010a081cac11a8a2a8c541830f01262d840578add03b62c9402192650afa2d2c0508f01018a1ebc16e93a116c502be77e8042815b1d1404987fb0f062d740568b69015e2b746208c3d05861b347ef40af8f0635143fd874516ba02b45b48ac115462a0c187809316c21a5c0ed80d31fbe2c940218dfb0dfe3c0427b8561082642b2056cb5d015a2b02049c7fb1a8a1e0c35a8fed185e30f4179832d0a822b040578b5d0a4e022c3d087f1012503e61ce8fa481d318fc762900081a730ac5f440af95822b7454186b51546122c2568871164a26944ef8ecb0082073c45d40ad81161fc45b387a5000a047c3d0826b16c63dc455180430fba30ac5418b250ac21abc27b80ad16c21ad461f8092815b30ac5928a83008219a45c78f1f169610cc6fd86ff193a3c047888321018a17745dc8adc81272a8c56e82f7206a2d9c3d2800515ba047c1358b6301162ef44bf86ed117e2d7c0218dbb0d6a1f746fd89de812313dc038d37d203100de6768036807f3794330402f8d6602b2012c0f9004a00bc2708b92805f0434021802f0afe01c43a286df004a03e46108459159a1e8c3d2879f0b9a1f3c62c8b671606146c05b8497092610a401f402f81d2009407c80af16ae01c43a286df005e2a3c08187a30f4a1e7c5b38b03174217bc38480d3155e024459883411716116456686b9028e2ba49d180930c1a139c262414785f20572069c071004a03e40818043021a034c0b58b3081a70814038802501f2040c3cf8043021a17343a2845901a641ac008814580860466031842900ea405c29040d381f200945478acd061e010403881030f3e2e8438480af16ae1e8c5b385ef0926125c24a87a5160603a44e8802f1f1e06344bf897d019e21dc42e88c9119e1bcc08c859901a6051c0a241198926125c093871d03a2088a074c02501f204640748b02823303e401281511716150408680af16ae01c43a2804302321e7c2e68ba10a36116421384291662004421f8b1b20d60e3c4a1416b98ae3afa0a8c02501f201c40a88ebe82bb0e748a0918082a303e401281030f462d9c24984970a82010c08685cd0a361e94581802d0f3e02bc03887450dbe33bc62c84290aa602dc566803f834e004401f41179d0a223c0c3410d80e203e4012810c815f01c401280f9015e04365ba850d02061e8c3cf886d174230c4370810c815f009461080430ace02bc08b80f9004a024459880710f461e943cf8a010b9a2d9c5818ba1151e146c62c8709085205ac0338661002206dc0e38b1b16922aba08bc0f9004a01c475f80f9004a01c408b879f2211045e07c802500e21d140218ba10e12045c2b38b7514e21bbc5cf87a310da054208bc071004a03e408b8b670f46442208bc02501f201c4884858f00e2009407c8ba10e121d1408b8b7510da))))) (q (q (q (ReplayFast.packedGroup 6 0x40656790d1001202640cf86c7101e0404001856b02b6288422e802e833f002404c861702021b1c4888b7700062e8c2bc89d32542324c57582f3163a046c04584c9039e113c737411b93a61cf42bc8c930d8e203c0258911037a2884458862513fa4db204cc10115620024363891116ee185c599800317462e3434e80990af24a848068acf05e60c9c58e811b15d5042e3d68b68813300243638099104a37ec8a5409995222e340808ab100121b1c488800317462c748e08f9901320c540858acf0f5a1ec45ca800522ea0d442b1410b80121b1c4888b770c2e2ccc2b0810115622e3434e80031746022c8a588f71e022b3c062897702122c1443c88730f5e2f446138e831729040600486c7262a34e404c832512c102660ad80938ad6452a02ccb77168e16cc9e18c688013010c5cd86171666000c5d189d50ad600245f28ab10d5e01642568efd0226209c56786ff0d6a495c5758a61152234d42108f01171a1d0404581db008203140788cd505ba02640dc88c1117e31c45e8897f04263ebc33a82a10f5e20bc8be85f50fa501665cd8617166615ac0048be515621abc025800317462ddc114904302022e3402c809302162a440cf8fcb0b5225749e185dd035d067e209810f04ea022a085c00304522e8c706832d07d6168a049c0030f5e1ec49e1931d0126127202cc101000608a45bb8b9b0c2e2ccc2b5800917ca2ac43578ca1100a0c8402c87af0f624f0c98e41018c2e2ccc821800304522ddc5cd856b00122f9455886af17461ad46468dcb144220141908433152201643d785610f6209ac9e180ff9aba26043e4405996ee2a442b08aeb19420bcc001822917362ac4357856b174600144758dcb144210cc84a803991f2309c5df81f0801315ac5cd86171666000c5d18b1d0a5600245bb882b0f2a30bc34486cf171a1d04558848d02722c143978d76801314ac0018ba300121ad43678039112a1ebc07f403980121ad430b81130072425c37f4039807215ac4cc80090d9e2ac40018617022614ac58e8b9b17462b3c37f84290cba41640808d0f00b219342ee86011d7a1ce458241018012185c08986ff0cba15ac01c8799163a2a443678ab1062a2ccc02092570d6a1a24001863920363c44219819f15622e3458e8b9b0f5e092c90381cf0ced00e600486170f1e0922004c617022614ac58e856b1736000c5d18ca11bf6002400c803913320c945588acf0202177431c86011a1e093c75e8004820332842b5899902262f8c78882e5020222e4492842909b64e6480d80671cda0d8a080c5bf0d0214bc398896b038a0d8a01cc0090c2e044c650803917c603c4040816914f23cac9cc901a807337ec65086390c021814086801326b207a419840098c2e044c6fd8ca1009215ac01c86390c0218146878c5917ba004c8c680b908c619045f682890662071c004822e80732f8c01c874b018100e67888be3018a2e6c2958ca105e62c742b5800317462bac7d18039147234148ca90651e4a4d642e5810112fe22fc97a8ace82033d8c3e58b950e0a296201cc00317461d0466087ca8007000c0808039195904063d38003020216048a541018072341c04b40398072000e001810103ba2ac40948b77166607445ac85490f52022c7f8800310221e543cb82f303b2362c4a78a910b1a3e6402081df171a4624906869d122a246448e88cf106a21f40128e81021619fc2cb41df929e20440948729108e3324282845b1c79076600188110f2a3cdc0e88b5915d6000c408879705e607740948b77166615243d4808b15221fd410f80d103b2247439484b90d0107763d580050f5207445ac81291fe2000c40886d518c242143cb8b1d15d60cbc57d41d983a2000c4088b8d0f2e4d8419681d390b62baa084c0410211074600188110ffe000c080c6c721d5000e08080030565072e16083fa820304047a88b1c82032ccc5cd8101171a1a540948b770f521e9c13581cb1fe22d64906925a839704045c687a704d62ccc5cd8695078e04a45bb8097039603a4558893d15d504065cd804302022e0c376901480072e6c0e58ab1166604a45bb87a9152215840018b1d1f32074435a81010b66123a0e8c31502522ddc599856117361abc82187a901162e3433693d50b5216cc5ac86e71f9621e420991b880072b3c40a812916ee2ccc548856103962ac45cd86af20861ea404581d1171a4f545ac87a7172a010c6fd8c9d0dfe0c842098aeb1c36000c5d541d1a1a204060e58ab116662e6c357812920862b3c35a8b770f52022c0e88b591d9615240e7865f0826074c5488041061e386c47c890306d2040410f8c4915d6253c58e41d38d6a07440e58ecb0cbe108427f89c91ba5074656786b5039604a46fd856b1b9620545108b1d086611743d5800506a207441f28051246207dc39b8cf283a32ac45998b9b0d5e2ddc54885611c9d072e02181cb1c261ea40e88b5902523fc45bb8b330d9e040c5488561019a074c58e41d182521b3c08180cd1bf620440e88b410b52072c7e541d182521b3c6fd8ca1159e0c9457587e1019a040c7cc8b1d127621244828d2e83971b3c0818a91085210840668b1d0252198456781c3038e0c2c03380b903a232846fd856b1a1e0c9440881cb0b522bac7808b41018a24cc45f87ab17fe00120e8c12916ee2ccc5488561019a2c743d48ff116b2) (q (ReplayFast.packedGroup 6 0x206405980c900da0f1c02185cd0afa146c28e8907097a3cb2036c0030f4a000c059811f021601b405780bf008502be3ad82350d6a010c06485cd021901b600180b3000a042c08381290f46022c06487fb015e01b45628a8716522d3c57082f9230203442a888e680db04a43d1808b023e1e8413587fb019206ec09d815b0bde2874092839d0fa625fc62a806d17c2126a092cae514ee2b5c5208ae280db04a43fd87a3011617bc0dd80c9117e0ed47b985412362296c2e6812500da146a0adcabf16a62d5456d8aa116a22f84153413b83761ad44f640af800602cc057810a820f195c09487a30f421fec00280c9023e010c05f85cd0afa3bf428e80a915ee1df453a8abf020e2ad2085c7a102162c5a092c8190321042e064881902162c4c8fa8b0b214615f435a81251eb9042e08f91708167161c00180b318864da440c84830f3102ce2c393690d9a04a43fd811f0f4202cc3d28005073a426a059c11f0b3e161c09493690d9a1b6440c879905e61e8486b86890ff602cc5c88aad15ce09ec5f840b3823e167c2c3812926d21b3436c88190f320bcc3d090d704d61a243fd80b315562b945be8ac91eee076c0df889d1c861d4410640b38b0e4da436686d91dbe047c2cf858726d21b3440c879905e61e8486b86ed0c7e2b82044c71503ae390a01ec03d185a31e4360863c80d31c846dd40598b0234ca004cdf3176a1774219922d0f91000e87d80031746185c0048b5900b22c7403480890d6a010c207857d173614ac64582f301660aa49c08acf1d962bac7d18ab1039e0aac78c897b16d20d440de40b3811201a40218059081e14ac5cd86b5163a00245ac86171666000c5d18a910aa202cc558860911be26045678e99160a1ec43d7808b04d63eaa080c331191502ce0448069008602ae35a8c38811301a402c8003174600245c680891f4602ac5ca80b3216a103c2c490d30eb102ae001805901123e8c5c68069174600245ac8617166602ac5a390d30a8a022c42f81011fdd02ae001805901123e8c30b8009171a48340348b3302162e8a044c61700122e34906806900b2000c5d18b33015645d4044810b881e2e6c2958942811302240018ba300b202ac8ba861700122e34906806916b22ccc5a390d30a8a022c64c81e102030ed409d897f0d8e0a1c38291b68113000c5d18059015645d45c6806900122d6430b8b33172a44dc05986c71046103c15492fb21a62a44558808925b502ce30b8009241a0164599800317462e6c295932081572e34034805900122d6430b800317461ec404580ab0a8242d45cd852b190a1ebc66940ab8012000c03487b11746022402c80ab0276103c7d640ab971a000c5d180ab12fe34f46bb40ab971a00245ac86171a062cca034c0ab00b201a40018009152247048748b1d17461ec400291751d2e261442493968157000c045914b00b201a400493b716b2185c5998b770a9247040808ba3015603749b58a190cbe02c45cd40ab8006022c5d1800916b2016458e8b7700d22a445678977160a185c5998549238243a45c69189076a25fc9548d7680d304040348aeb1392010a034c10100d22ac4081804280d3016410282cf0202002430b800300d22e347aa882b0cbe2f1c049c4ff14a101a602c8b1d05fa08140018ba307260b3c5bb80090c2e19a40d6810b085d01660048617000601645c680690202056c7308d39104a2bac5588797065a213a034c059171a000c5d1800900d2022430b81bb1562024c36380ab168e3bf4774819315d502ae02c800301261b1c3a0861716662e340dd8ab10d3a209c004920d00d22e8c0448b59255e24641da8bd112fe1f4c33a8387039e076c575832124c60bbc5488acf008202cc18780c51765024e0dd8ab1104e01645c680090c2e36f461e884f15d501660048b590c2e2ccc35a80ab15d6067c5588059095a36f45a38acf1d9629845489261012501660cf8ab101562bac35a8069011600245ac861716ee01641b588e31d96298454881cf030901660048b590c2e2ccc5bb8549033e2ac40558aeb0d6a000c034808b17462e6c11486af01ba01644028a91043e034448c818d106a1c1466f9094833f02ac57586b5000601a40458ba300122d6430b8b331a722f940dd8b9b045215045bb80dd00b220145488acf043e0be4068891d031a231438289f305b90376499892f076a309c6b0847d1f5502ae35a800300d2022c0048b5917460c8461e8e610f361f844138541033e037447a81f30e0a02ac177419f8d6a1e6c0458f371736185c5998ab10d5e2ddc35a879b0a82410c0018ba300122d6454880411c26104c23c88f9184e0da47c08f831efd01a60048b590c2e2ccc0018ba3008602645bb8101100a2a440cf8b8d00d2410c0d7936b15621eb45cd86af0a922e542778a5c837b1ec458241af95d601a40cf8b8d0086026408088051522000c114800916b2185c5998b770a9211845674069833e2e34021809902022014548800916b2185c5bb800321d22e8c73083ad15d62b3c76582f301a2073c03482dd086622fc614897f0e0a1ec48be87d2833f010c04c8101100a002430b800302b6398469c81d282b7353c5cd41018012185c00186c70d6a2e6c6a78b8c8133495c2564093839e03449784009801202640808093192504060048099033e2b3c363810121a215ac0ad892101f9) (ReplayFast.packedGroup 6 0x2546068eed069a06348ca836f033d068686a89970f6a022c3fd93811af215042b58225031a061c5a68b5116aa4ef44ae8b2282d30a3c1a5825503fe018491d938102d20682059c0b300b507f6012859681671ebc3da80230162010c0598e7d10564bec23787fb01164a3c2f085af0f6a20ac6d0914d20b6260c65f81fd05ae2e420fec7b50ff645340459295251e178482d897f18aa20ac6d08c0f086607f42b5853b018a08420fec7b50ff645340459295251e178482d897f18aa303c30a86ef03f902ce01180431bc64d343fd808b0bc21b1c3da8023229a02c402180b3064a328410140b380861b1c4e480b1041a024478080c5016608464bf820f90ee1de455c8a9514ea2aec084c561021102ce3fd808b0bc21ed4011914d01621de4059420d81621fec04585e10f6a008c8a682038ef2010c36389c9158e02cc611873281631ed4021805b0d6a4dac3d791490162197a011c0430afa1de402d90b50f5e37e2010c02100460b320fec43321b23c445aa41f9800a2c0a0fbc7fb174107a6365865e83c315a474f4189905e3242098c6fb0dfa06240988837069206ac32c41dd8d1e0134319408b811627bc5b341d98de2151a0e9c025198907464148d650021059e15e820e82a320a40a888990ba2140432883f10ecd05460a885011052357c008875f0c8d05464148d870f8104963ab82670962156a080c777000502ae03185671a01027e3b98ab48103027c575811f15ce02040f0409fa79e020655a808105c502462b580a08103010c73e879f0f6a01b456f816714ee2b5c2b0811f15ce2bb43f8804301022b8c048810d15b61da467440918f6a01b456f811f15ce2bb43f8808100862b8c0b38a770b52171c666895c8103024454b816714ee020456a80ab15ae027c57381250d6a2b840808ad90eee01b40a88ade8203049435a80ab013e020408080bf03d1049604881670102040455a83311942049204fc081020202440b3811f0d762bac3bb809f15b102ae04081010122059c360833118e90206040881b261102060808081023e1aec5758dfb25b1020608080ab00fe02040e88ae10d6a3fb46fd82c515b21ddc57587a10f3e1cfa0e8cab50efe2b6457386f903b10406080806d0eee2b641188ae703f2074c245813b1f9904060e8874513c2010c08081d903b904064f08aeb03c20742055c0ab15ce04040fb81f98fca1ff4576812915bd07de575806d0f3e2b7c3f88aec8203040402141ed87d2206c02e4101815604044f081d995ce2bac40d87a115ca1bb457086b5185e197c28a9074820302ac048816703b201b43bb8ad90afa07b40e98101017d074e0f68ad700da2b9c0e9816714ee2b6c2a8812900da2bb40488a9715aa07dc56e8305130218247e641f782ce0244036877715b22a5c53b80410f6a04a456a82ab13d249a420987b107463f6450488df07b507b6036877715b2059c0488331134507a60f481f715d507660f680ab03d207e457541518dda05440ec8ae483f302ac0fbc7a1213507b6055804303bb07a457587a104d62b9c6778ad502ce29dc56f8091152e077456b41e995be02440b389e915aa2b9c54b8a770eee2b641ea86b5175e2b5c020856109ee16e438281dd87221072055c95f01561d520ecc7a715d902ae08f8aeb0eee2b6411886bb012233bc77b8c291cde36a425484a11c3102460e8816714ee02ac56f81f915b6076404889e115d64d1c0ee8ad700864ddc4058ab50f4a2bb456a8ad314124a020eec16701222784575934703f202ac3b48a7715be2b6c2a681d909ee2b540c58633125e309c3a287a30f422b74135879f0751076605580910fc2322415141d195ce047c98441258efe2b62055c06d01221ddc56c823115ce3f34048806d0eee02ac56c40918122076456f409183d22b8c31081ed01220cac69c81dd00b22b9c3b48adb15ae07440928aea83a316bc9e981f7011502460f681e901222ad42d4894b0bc502460b38a7703f22b6c2a686210ed22b540c581d115c62b5c984811f01222b9a0fcc1e900524c220f6c1ed261107de3d48aec83bb0cac0f4856b03ba32820f6c1e9005218843b481ed024b07a40148adb023e2b9c0b3832b0f42016409241ed956a059c53b81e900522b6c2a686210ed22b540e8818b0c5e24cc1da8f731f66178a0f4cfd115b1077636a86cf065631bc84c416780862ad40f48ad503ba059c3c7858518de0b8a0f4c1dd02ce1e3c021858503d21b3c36a80591ec22b845738ad715c606ec56f86f915d6202c0148aed10fe2b6a0f4c3c703ba059c3c780430b0a178c4cb86c719162b9c57181bb15be0b8c4058aed0e1e10744a88c2703d1059e0b3804283d34f5c97c808a83bb077456b8e3f11a907760ec8adf0086366c2c293790f2a2784575811f0f462b9c56e81dd0d6a078657086ed0861077608f8ae708d61e84135841d12a2309c3cf93d683b306ec55a41d38d6a3f320e8cad5054601b409487e915d9059e98488d50b0a059c3ca41bf8daa040a0dec56f08ae1af460f8a39018214ea0ddc77900d906be3cf9220833f1504647419d833a17342bf8a69255a224428e41938d9e30e20c8c5891b1d04ee35a88710276209c61e4185843a2d3a0adc25d0c21042e39a87370026419c8404107840e117c173853e819301cc58440b38f921ebc72e40af904a388a036c003023e))) (q (ReplayFast.packedGroup 6 0x15244008cb482d32cbc08f83bc82b31ea404585df10121e7c00185af0a0e0ef20abc7a9011600fc5888a9b162a2c2455c8b0d0ef23e2c0018919023e202c41a8b191b42186453d415381221e9c3cf80a282971de400b413d92ae1e7c295412186ae005a078c09100962e240788121158e00fc93b8aa916de2c54007800506a20c246ef85c319762a22090c03f01222e2493b8b6f252a237c67b93af04d62b1c011c779004503c63c180f1022706bc0fb40f58df2005a078caa9162a020417e800f000a02445c4803f24ee2dbc0728e99158d039600788d901d6309c8698ff90115024608f800323ae047c01f80e501224d3a072c11f26fe000a048c755023e000c021856b1aae1fec3638dfb0fc23284179800f000a00fc1c78091139202040728779098e494c7224091823e000c238811f0006010c3aa80911e0203142b58d570ff64c2c00780051462083c46e403f80da03c401f937e81e3010c0368121027a064c2be806d0f6a052c078815301ea1de48f784710dde2b243d682ab02521fec291800f000a01b41ab838f01163e044c2884907b60bcc6458ece81eb01b40a58779157e044c2c880f482a74dfc036414b8c2e03c209ed11b00d903d607a80bf0226003c00281290ff601b43bc919f152a2aec55c8bcd15960f3c02082ab071e0f6c46e88d910ba309c62482af039e1c146798e4c82431ed420790fa81eb103c078c05b00d9039608f80e505e642ac65040e5823e000c3fd8779152a2ae456181ad0f5a022a058c56b193a37ec79e80a50d9e1c0405040a58ad614747e588b70219028e8a4800280f3047c6ab80e480af061c00b40238f42000a00ac7a7002a005e3cf8002802b41242b5805b1aae4522007c00f0f4a080a007c0171572028c03c806d0eee04a43fd8015001e1ebc0118081157e2b245638abd0afa12b44498689152a076c42185ef00ad028e03c81290ff601b40078023002a1f843f280a303222b1c5658f9b1a722bca03cc079023e000c3bb800f0046005404080a31a7220945638abd152a12146cd88f28147005c55c40798f4a1eac0018777002a003c3d78e69157a39f48374061823e080a00bc017078e00fc3d58956807f04a403687e90ff5005e00b86570eaa005c32b87af15fd005e3c180170f5607da00bc0b1004602041c983c7002e25fc45f80430ef21ebc02d802301020e4c1e38015001e2b1c6fc840f158604bc9c08c0b1529005e3bb87c3001e008c00a87af241e1f2c817918521f2103c0c340158162016c021856b002a00642108c5913ae00fc32f86cd0d8e005c99287a52702003c3d780030bb61ea43fd85ff065a018201fc56b002a108448f4015807e39f42b5800f004600540508f010e0603c200ac03f002a071412587b11cfa1eac2b5800f00464e04100808300fe118c29b86610c361b1c00b4015802a1e9400187af00ce10a432f86c722910186007802308d1005601f87b10f4a000c00780230f561fec73e80150ad61ebc03089d71e021c0c07893811b9e02ec025851d06c6054c2e2895902420cb407a834d036219843638157020900fe00a856b001e1ebc011803f018a48c48ca8d0503c2147c28e807900c217242eb81590b9e000c3d585c5010609541a6838707862f940518dfb07ce3282051c0230ff61ebc04086c704d643543e5897f117e37e45f082da80f300fc8ca81690f6215ac28f9231018a008c03c80a30d121b1c32e87a50f56000c9ec86b7001e008c3fd80030f5e09ac0408827048e327402a82f31e2210cc05286ef170e2aac0ed9010814b2e445c48aad244a303a051c56b1942106419884ad27b101e62b587af00521b3c00193d90ef224446fc403f8ad6003c5f1853b09ca39f423140158ad6003c00a80a3014a078483b401582961ec409e801502e62f8a007c0230086003c01f821119de1ad47098661085210844c580930ad6021c1a6807927321cec5ef851c80f300fc007821100861ad4330898b004633bc70984210126021c1a687a51bf61ec403c8218810f372c1df8086843315ac09e80a317c64f6431c851c842b25f4059c8cf03f900fe108800f008633bc35a8e130cc210a42108b1f04e607241b88375007e02cc68741ff912e20ea099c931169e284454340578f62022a007c6c30086181c007934719120cac69c8fbf0fc232847b087fb0f621ebc001826b011609fc2a0802303fe0202007c7a500ae1eac79880430d86003c1188c39017d003e02186c31bf615ac41586671dee203c3d8891b13b6003c2108f4d107e02e409942138ad605a428f842d08160b2202bc0430d86015c61c82118f4a039202bc0430c0e008c04087a500ae000a0c8c8270321083655f82038ef2000a0ffc18d01a22f320d9c7a121f504e655c8abb02722a520d0c4e30005067e55f8507157505a62b5826280471ec401140e580b6000a011c7ab004502ce0ac83848047008c058c7a500050256001811f01ca22a45bd8697154d008e0218023016202cc19083a71fd21c8c02d80af132e1ebc04a81b302d2444c2b580ef014210a41b8834d002a052e0a5814d1a1d05a63da8f7921c1025605983210086016c4cb80b1015e008c39180c51fd21ebc02281a1252a43540e783a70f6a05a40ff808300fe02542c28f7901be119c2108c59082212ec4ed40958ff6022c04a856b0b8a028204ac0c5030e) (q (ReplayFast.packedGroup 6 0x1de465f91e31832270c04a84af088a14a406588330a863ce209cc12d005e003c002878316a22afc5868aa116aa064c0fb80571cfa412a096c02f002e00fc00780610ff6255c09681390d6a272432f841302d62afc5408b23161a2a845aa84d104f905ae00b811b001e1fec01f8957005e05ac55c8a7b16122a6c0af8b190ef213dc70d800311f21e843d18c27230e3e3c045416b802e05d4017803f001e001474b897f130a23f4424827d254e2a541e78a751d222b2a09cc12d001e001403087fb007e255c334802f002e43ec3da8125139204145ea8175121e19ec3ae854b131a3af43e6871309ee15244ce8ac51302260c67b8cbf1d1217ac37d869e824b049487d412d80c200bc01f84f107d233bc41581258f6a2f5400780050ff600fc4ab802f002e05d4487867b08f61a0c75e87cd21c629d204bc7a70f3e025a08dc0eb025a2a0204bc02f012d03ae2a4812480c31e9c3cf8060814720246ef4079952a2aec53a8acb072204e2030c0a3005f047c00187771a92018401788110d7641546fd8079210a05fa03cc11f0006018435d802f102237ec82a81ff0436016a017c0610d76047c001800f000a005c01f87fb12ae01e487d8043004a1de42638cef15720e3c017808105aa0bf42c2865f0842130c075811b18fa3aa404588cf02b316a42f0859681d733bc049402f823e000c01f800f000a01e43bc8ab9098e010c87d87fb00c21aec00b802f1392061c89d930a805f15ac35d811f0cbe03f4210807f01de2f8c305802e80f3047c00187771a92018421280610c0e00fc4ab87fb001e047c00180eb002d0186007811f0006005c01f804300c21fec4ab8079037e0244075c0811936056407587791459056628b8016812300fc4ab87fb001e000c00280171af6415c2b5877915722b1c55d8abf071e0f2a03cc079007e0184021811f000643ec3bc84c7158e05640c38baf0121056655c803f12ae1fec00b800f000a472489d897f14ea22fc7e18d1b135d01e608f90aa80c3010c08f8003007e003c00287a920aa204403c85410ad616140ac8fd700c20d7a0acc6b7002e055c6d08158825b158459141258a9a29f208ad389162501ae387853112fe260c0698cbf06ca2a02018c0170b5e141c65a8b1903163e9a013c86f004e13dc3ab8b390399005e01f8031022a2dcc00b8aa51622003c0028ac3025a1fec4ab934f034a3af2018c00f000a1e0c01f8b111586005c552811516e600c45b7819303ee01ac0b5800280d700c400b803f022a2dcc5888aa50f06003c00281b1158500c6018801700d603dc19882cf007e2b0c5528b11022a2dcc1558315137a003c002866903be1fec4ab838f1d32237446d88df10ba23243bc8cf70efa47cc8a7800316da39f43d18b27099e1e84045804118a22dc41358127189206e4092838b03cd077e018801700d603dc1988115007e056c08581070fbe1e9c3c8853917860b94679417f8d76077a08ac03f022905c60c381a5000500c610081710ff600fc1088b4d001e0014588838f12ae01ac00b8aa5062a26f432b821916de08745b98e0b21ce0aac34b897f1302261462a8cf710921d5c1ed83df1e8a09a4258835702fe162c9118030843b00fc10c8b6f02e21fec1088b4d12ae2c440078005023e1b1c001879b0eee061c2a08b3b1d2e3adc4bf8d03164d086601f8219022a2dca10ccc8b0a823fb435a81710ff600fc108800f000a2c441c78957002e2a940358745105625143d08b271c4a18244c04211840217a401f8017154a05c43fd8b11001e00145b7821116e6064c5614211807e047c04885750819080601f896482e3010c0b88c9d1016000c01f881102d505c601f8201270e2dcc1088fed101605c4001421181ea2db2100c03f0086005c03580f7162208044cb8056840300fc3cf846483c31be4001413f807e00a42b58684802f078401f8017022b047c0b94017807e005c09f8325007e0454751882b1a6d045608a81698f46022a08ac1150ff600fc4ab813f16e62dbc5a6806b1f6a2c9c82b91f2827f045401f8b4d00d603dc0079393277e22fc4bf812d0ff6255c873412d807e005e9a68016822b00fc5a6806b01ee2c444de800f000a1b0c0b487a901161e9c5b8820110163ccc08a854101024e4c9df8ac31eb6034445e88c306a205943bf85ed119221a459d8343068a4ddc11f812d164e3c3409f4201807e05a4361806b01ee003c00181870402421468385411eb5080601f800302d605a208ac325022a29b20b4c03f02d205ce9a6800282d300fc5a687fb001e0014588838f12ae01ac07b811f16e61e843d18e25011625fc45f93bf064a375c2a083f70f2501ae01f8a8502e601ac01f8201169a05a4542817325a62c9c08f8fa71622003c0028b6f0f3e1a5421f87fb12ae0e3c09b820f8f422dc2100c17303c3205c0b44173808600fc5528169023e3e9c588800f000a1e0c561817303632dbc0c981ad8f3e07da0c9ce990e1e371c1574173801e001401f8b1115860d445428585154a05a408f8fa702e602044b286b5185e1e8479987e10be6371c4cd41738b0a0c9c645896482d3000c01f934c80af00fc0ac8b4d16de2c9c5618a8500c22dcc02b8a4100462dc20acc1af02b21e7c49c415982b205a40b98fa700c229d20b9c7a901163e2c48c8bd1031605cc001811f252a1e84135824082e7) (ReplayFast.packedGroup 6 0x255c0018e2f1c1200a44c08a9b03b60a52006c00b0a460024017803f001a19a400a8021005220ac0584021801e00140048081001a002c2918669002a1fec01f8957071215ac017801725ee0eec0728c7d06a209f431188c9020a00847048d4d271e25fc4a188bf087a10e40b0400d807a009c006856b0016002401f86b51b96288422e8779000600a420c865f0286012c28c8d210bae4e644cf4047805e00fc3d492cc804f00342b5800b005e00fc4b78acb15762b1c61786b5004e2a54023802f002e003c00287a1101609ac24687fa808f1ad4013800905aa15ac6e58a2108ba021c617802f007e000c415805107ca01fc3209231053637e2013c00b157600bc56580090102003c0028389002e00fc0148eb11d42000c53a87a90116467c2d782fe801b0034562802f15961be400187a1005e42da006c00d0cce2392006c02f07e6002404082f5001e00141a88389001600bc00b87831012370446e88d9117e309c3be81f108da051c0fb400b8086002c2ba800d1e660172006c00b0d9a2bba005c009005e1fec005800d0d821b3402d868d08f5003600487fb0016010c0178ca10662185c0828f310d19002e021802f007e1b647504009982e002c0178017007e003c0028009001a009c55e902316162cfc1a889d3084a3cc453f855523422a7c590935711ba217447e8cab1a21009e0058027008e056c0858f1117c6041c3ef845f08ba03bc0608d751c6e04743c7926a808f009c00481ae804f0034004800b004e00f65638779000600a40788e7d23c5009e01f800b0ad600bc0138003105630bc4e34027801600bc4e98425008e00f401f89570ff615ac1678017001e00143d187a104d6009c35a8c8b1b964cfc219806b00f22ae2035c0170ff6022c2f0803f12ae00bc0358a7b1612057c6da856101fd01ae01f89570ff600bc00b800f000a09f46e388d0804f022c2f0802712a2309c4688d0c801b00bc00b800f000a2c647d38acb001a1fec8f7897702d10036017879f21fe000a004c00b005e01ac004800d00e22d0a006c00900d602540068abc812b002c01780718ad600a49ef82b2801b0024006806b00124bec07a8b3c801301ac192800b005e005c01f800f000a1fec4ab813f16862af458590d30e1e022c4bb8a7f01d215e40048b3c80d7002c035846b0cd200bc00b803f001e001494a804b00e21fec4ab80430ad605b405084131e02031404a870f09ee028c55c8a7b0ef22a6c2b08e1b00061e8447c87a3162e309c60a808a81470e3c03c8c7f1b8e345a04ac02f002e003c0028b191f4e2b2c556898f1ebe0422038c06b08d619a40a9800a80d7010c03590fb1cfa0ef2035c669001600bc0078005005201ac73e815315762c245978a9d03261fea035c00b00521ed42b5879f001600bc00b803f001e00143fd895708f61a0c487867b0e1e064c3e58ac5130a0024965400b808600bc00b803f0016415c212809500d62ae455f8acb011a2aec2a4869509ee00c43fd8e4d01a60f32018c017005e2b2c27b8abf0a9200fc046896f15721ea4045803100e2000c0c5880b26f229d2035c00b005e005c03587e10c564bec05188090d05028e017847a80d702540059057005e005c01f800f000a1e0c035810516323e9c91f8b2f16aa068c08d809103ee1ea404591ef0062202c97d847a81230e3c6e4406b801e001404a800b084a415c0178017007e01ac9bc810327021a2404887fb10561e8c0458d81239a25fc4c083b518aa33dc60480a31f162632051c70f161a2c8c5a792a50b761bec09581270d3d0246005806b001a4de2035c0950016415c00b811b00d6003497d809117aa263427b80710efa0452048c00b25f61ea400b803f02ea364c3d38ed680d70254005842520ae02440b4800f000a1fec01780170bc201ac53e8977161102560058425005e00fc5c48ac724ee002c82b878300e61094089800f000a005c58a8b51151246ec9404073805e005c01f800f000a4de43039381162a27140c18b5116562dec27b8549001a1fec415838f239a017c3d189811306022c67b8cbf079216b42d885eb08761a7a006c80b0405002e096800b1b421f8400687a90116202c0d78017000616bc01f8187005e041487d877900e6067a006c12d0016368400687e1005e04144e48585002e00fc00780050ff620ac1c790e7130a212404a80731d9e37045548a9d154205ec387870c812b003c002802f007e0e3c873897d119e25fc62a80250d12005c5ea890f23c605d475e870f133a2b1437d875303aa1bf402b92f90115015e38e859c801b00bc0828017007e2c5455c8b0d09b21de4001880b0ff61c3c38680c90d05002e0968139001600340ab8e7d0d0500360178b19162a005c0ba87fb024a1c3c73e870d1611002e096802f007e003c002809512de002c3fd8125071e39f4767400b8272005c04a8a750a9a062c0178acb152a04b45638697007e25bc4ce81750b22003c00287a90116015c08b8e7d158a028c46e88e110ba0ed462a8cbf183200344e18529095e111406587110a86002a051c2ab002e003c00281211321025600b813902ea04b40518057012a39f448740a3805e005c01f800f000a1fec4ab91cd1b8e09f204ac1390b2204b401787a90116015c73e822d07e6005c404800f000a0d440ba818b0a9a028c0b282d1022e2374470885d076a)))) (q (q (ReplayFast.packedGroup 6 0x15c40008827001211ac0078005193a366c6fd8efd014a0cac05085cb0e0210848b68b350fca43fa005cc1701160024000800b001a04a43fd81bb157e2af40c885ef095a1a241ec400d811600340058c17001200043c18b3b16de2d345b88d9b087e2a142a88017082a07dc3cf934e802f2dbc004846b00020f1c25f8695009e2a92006c0011036209c0b9400b982e022c004846b0002003c002800b02521fec0dd8abf157a2b1c0c885ef1dfa15f453a8081112615441ce84f30aed002e0118ac28013010c004800b001a185c87d400d80021fec00780050f4239f4063400b80022054615848523ca000440a8c2b0041002600480150ff62aec000800b1036080a005c00f000a2aec0048b230ad600046208dfb193a0204179832b073a2a743bc8003023e36cc597863f1b7e2632004c00900162c9c23a806c801700040f68e7d001604a44b2400b800212142c0800b0642003c040832d06560bcc00287fb001a01b427587e523bd003600780050ff60e745b98b6f154a3a8c31f820e801700044c9879918de209c75140098012002c000858118860c844c990fa80170004004832102ea1884291800f000a26b4005811f0f461e843ee8db3187e0114597808b01d629f4344800d16561e7c66e87fb088e11143f89345031a25f414681d2801b000408f881b1fda2bda005c4750005002600080090fba000c3bc8abb00021f7400192e300b500260408001001e00143c18009090a160402e87a30f4239f463782f300160e740d6400b811602043108523166e36144a090c480130204004800f000a05d43c18a9d01d629f44d680d10606002c0458f7f09e6245448e81f7119e23147428bcf1e1e0e6c3d38b2d0f3e000c2d785970dee088a005c00f000a1ea43d187fb00061f9c0344009801e00140ba8621000234e4195805901d629f4068800901161ea43d187fb04520e7448b87cc8013000469c832b00b22cbc00780051efe0ed44bf80090ff61fc413b4009800234e41958059165e033407a8b28800300fc017813d0002002c586800d14f6002404080d1007e136455c800f000a1e0c5dc806103ed00360058001161a00bc58c8ab9001a005c01f80610ff6255c3bc800325a62c242a4801f16161e8c03993d10115007e0048081002e002c0008b0d001e001401f806112ae1fec13b8983197e00bc58c800d157225f49698b0909ee13642a486331d1223244bf83b5141203dc4d485b70bce339c026869306b208e41a140018f0600040fb814b003d000600f877d000200240408017005e459c00f82f5001e00141a88389001a0814005803f169e2dfc86389c1130e09dc0348c5f150e25fc4be898501ae03541da88c910920d0c13c81ab25a62ca42a481e50e1e034a000c00100161f0c01f8170800300240078001001a002c01f8d51139d00060048081002e00bc8b3801f05ea003c002835107120034102800b007e1e0c0ba809104ee01a47d3897f12fa261400080d701aa317c4648779109209e41a1800303563544018803d0a8203ac023c5a11ca500f61da803c806309dc4c2884905ea0d4413c897f076a01a406a80d7071242fc01e401f801a002c0048081005e005c01f800f000a2afc565808d00620bcc943801f25a62b1455d8d37270213dc2a48abd0eee000c40587fb0f46017c2d5808a80630024040800b157e00fc046802f159625bc00780050712003400b8047158a00c43fd91c9025e317c4bf938125a6073c1da8abd1b9a3004292818f158d00c60058abf001a002400b87a912e24e0495b8abd1016040200fc0090102002c55f803f011a00bc565896f001a081400b800f250e4b4c55d84f70d42152401887fb239221fc4bf8983158e23f465f86070c662af420b801e806300349698abb001600c2023c00b157e0024040800f000a0e2400680170f06011c0fb87a912e24b4c55d80318ef62af43038031158d011e004808100162afc01f808d005e2b2c4b7899d001e00141c4800d002e04bc8e38c5f00d24b4c4bf897d1306035455d83b5119232fc27b887f1e4e15247578633158e181c55e85ab02610036005800f001202040178017007e001400687fb12ae2824023812517aa243c341810502ea09dc17e82ab01123af44c0898502ba26745628cf710921a8c4cd8f4506a61a3c804883c808f003c002800d0ff600240058a09007e255c040802f002e011c55c8b0d153609dc17b897f156622fc35a8085039e144a023c00d0ff6010c0058009010200bc01f92f7008e2b2c04683bb18be33bc35a8052808f002c004802f007e003c002877900061e8c04582ad001e00141a8800901024bdc00680250ff6002c504803f12ae005c3c185e102c613247fb8ebd110a25fc4be898500020274550812b076a232446788490686165c4828279035618a401ec72703c90036021800b0012003404b8cef0d6a009e32f8421012500860a580f5158900360d7802f001e002401f86690f3e328c001400b8086003455c800b0052080a005c00d005e0084005849f0005002e010800d00162c540178b190ad6202c61787a71a1900860048081001a2ae454d82f700162c54007856b002e00fc3fd895714121de463e8003004a1a0c2a588cf185e011c20c814302b2022a005c00b001a2c240178b191572148c0048081002e00fc00780050cd21a5400a87790ff6) (q (ReplayFast.packedGroup 6 0xc5c55c831914ea011e021912d001a160c02340bf957a02c66768aba815f039c19182ec814b1de401040018002397a051c0010ff102860008486813700041804099800227aa04bc0010c39025600080f8812700040bb4091800241aa044c00101f5021e0008552810b00042ae4081800244c203cc00122f501ce000828a80e30004538406d80022792035c0010fed01a60008ba880c300040f5405f800237aa02ec001137d016e000886c80b30004286405380020cda028c001155d013e0008b74809700044e8404580022c6a01fc001172500f600083328073000419a403180022ba2017c001173100a60008b9e804f0004598402380022d5a010c0011599005e0008a8e802b00045c5400f80022e02006c0011841002e00090ce801300043298b1a800b070c06f40038ee6490455c400180860004006878321f6016c08f806d08f625943f881ac8003005c0058001000a181c3618fbf084a4d1c25687fb010200540014005800a00343aa4005801a4794000802105e6411c006896500420bcc004846b002e002c00084f7004e1e8c3d0881b0fba31bc045811b004629843cf87fb1afe00bc319817d000a0e1c8288030800b005c004846b00021f7408d84f70f420bcc63787a301161fec0178633001a09ac01485a914c20b3c40d83c7001e00143e8897d119242dc3e0830f069e0d1410582248063072c1ff402f84d600344978c271f5642dc1878e56805311ac08d84f70c5a24bc85b8c27061e3eac5404027801a0682010c00d0342008401185850afa1504006800908d621bc00b800f000a1e8c3d0808b04d625945ea8fd509ee05d470f877d150e045c37986f10f3e1fec0c68ce7015a033c98c4023801a2a9c01187a11d99008e00690fa80430084006890e8043008401187a10efa003470f402383c20086006802103662df2010c00d001211ac43786df04d61bbc00689c1002e2d3c0048001000601b43d187dd18862db40458a87010213dc0c2804112320ed41b08cf7106a24cc0eb91a312c6211200bc00d001600242358001001e0014291856b192602fc01080030f4200a440d87dd188609ac43780810f3e1fec1ce80230f9625fc4b2847b121e3f5447e86ed09ee005c7134023800215ac010800300161e7c3fd800908d6003464987a1017e2f0c3f891e48043003402d40178ac215ac00480410c050036005800908d6000400780050d6a04ec402800d0fc2206c412881500061fec00b8c8d0ad63a846e582f3064247bc510808108661de49a78bcd152a0f3c27b8561008200e423b40178002003440d800b001211ac09d934f0002003440d80032092002c00086b5001211ac09d8805001a1f8440d8003102a1fec00a80810642322c2a088250ef247bc37784f715921eb404580dd096900560c3800b0012003c00289f112fe22fc1da8779157e2b0c53a854905c228a2006c00100161ad4004846b1a8a37ec61e802680170024235800100161e8c8698003001a209469c8d9b002e005420786c70f2a15043bc8110802f434c00088250c25003600587ad00190056866800a801b002c00690d301320002006c00b001a1e8c0b9400d80161e8c00187a9001211ac31091130016434c004846b000215ac00690fd0bfe043c19680a0801b002c3d487fb00021e8c00187e70c42434c007880519423a8419088ea8017010c3c1801703ee1e7c00191d7001a002c3108783002e07dc00088d3000600540118021010234e4004846b0ef22bc2011c00b0ffa43fa00ac08b0016000c2d7800d0c42061c00480010f06005c0fb88d3002a00848eb90ff0a0e4122010c001129e42140a440158f06005c0fb8015001a0204045800b000616bc310818700021e0c00b81f711a60024235809b076a1de449992211e8e23cc87f8d391529005e006800b0012003c002801701020e7401080030ef21f9c55f83cb158d00860078005002e02041ce800d0116002c2f087c30c42002423580010f6a047c3d087dd166e115408d87f106761f14428897f27a215dc1da8b531ee21bb409940178116002c2f087c3001a002423580010042047c3d08c3f0d12005c3f88630802f00040108c3f0d120024235800b0c421f0c08f800d0f4241bc04585e120b625fc62a80171ee21df48774017800200843d0811f0116002c2f0905b12fa233c61f881b002e1614004846b0db600942cb85a90f82051444c402180020c840068003004202bc87d4021801600248eb90ff27a6412200bc08b0016178400680090002310c620913f00061f842d791d7041a141c87f400d800215ac00b8c430006475c045800b000215ac00b8c43000616bc62087e1227e00343fd85e100120084985895d23dd00860008321003f039c4208df509ca05bc17540178016188400687fb0ad6000400780170fba20146cd895900061a2441287791126094200bc00f001600343fd8081011617842b5800908d6000400280a1021a3c0438184c1018a49542168be5002e000c3f386ab09d5005e0078005073a000408f87a118de09ac17992990fa5003629180148017305c3c1800b0a46003459d8017002a07da00bc56b0002007c00b8c43269d007e00087dd269d005e007800501020e742b58ac3001211ac0008a850142043417c8f010a32031410982db17ca23043bc8bd100061e84902400d808601b43da81290ff6) (ReplayFast.packedGroup 6 0x1f04280807500fa14cc17483ef1de1028e31d87bf07f900ce41485030d9214f43b58033002102764148169004601ac3cf85dd010e023c6af8c130cbe19840b780df01aa44e40cb8bbb183e32ca047c6890d661b2400a8ce1004d022641487c1008101d6280882905d60bc41f683ef00fa01d432840818f4a003203ec2b5052e1d9a03ac501118e1d9c8ab86b30e85003e007804280e70be400b406b8f3e07dc38280010d66357a007c03f005600c404b806b001e0034034c0450f3e173477587a503ee05a40fc80690a3600b42148da702aa02d470c86610042014400a86891ff5003e04b806b001600a4015803f0f3e07dc017808101223d8c4bf88b50062011445f8073130a21244be88c918aa195c00780270096008404d901325ea00b405487a502d202240fc8351229e3a641a18279059a03ac04e823f031206a2039c5670afe008c00b8c0501f501ae04b800f004e00ac01f806b001600a43cf85cd104200443e0816906f607dc214865f0a36148434485410ace15fc0119017068201d435c801480d7025c015806b056e01cc015406b812e003c0138031005615fc00b8567004620a40358ef7002a49940b3805080e7327c006406b993e0102034c5410ace15fc0118859002d003e03480ff001d01a60158ced0016315c014405b99da1b2c15e8bf50cbd00ae015809303ed00ee35c883f274607cc306865f0e6a102c226820700760bc202cc41f00e9013e0f9807c8057010c0158041814a00a2015c7a500b600fc3e180f9001e013c0fc8041002a00dc017807100f605a42f0802b1b721bc437980590dca01a2015c0f9001e00fc02d802b0082005401b807b005e1bcc378806b0852104c3e1807103f205a4044804f0bc233bc013804b092e01cc0288ee100da46cc033897f12fa050420488cf00b2040421a859d047a04ac3214073809e33bc013804b092e178427b87c9015a25fc4be8409119e10d42ce8e850256190c080406b801e1f0c01b8071009e05a42f081f9011200bc677802709ee0f1c025865f0cca148428d86b9036e02a42a0805100421f24056802512fe25f44c188b5119e016465f859d1d0a0cf409582cd061e0772034c04b119e034c02c405f80461a241a04041807e1c5c0fc87b500b61f0c07c800f009e012c02081690bc200e402b891512fa01c43e9895519da0e1c01880271cce40640114041807e00ac0fc87b500b603e400787c3009e012c020816900af00e44be8c1480831f8403887c1113210a40f480dc807317840128717119e25240fe859d1d0a1ba425b812b047a097c11f833f03c6156c34780570fa619244c1844309ad00ae0fc805b01f2003c01f87c3009e012c2d48d21011600841bc85e100be005c0348015000201ac3f0807101ca0aec0288e6319da00e4013805d01661a74020887511f624fc4be901f0cde301c3e98439039e036c1c3802a80d7013c04585e10b52085469e4069809e022c2f085a9006e33bc017806b00f6189c013405f809e022c2f085a900be005401b806880db1ae46b44069805e01ac10a8c3080bf34841bc808b0f7601a402f897c80d31c5c02785e10f8630543e9895500e20e1c01882bb1c65017e027808b0bc216a4059405b81f2003c01f804f008a028c03680290206005c03480150002017c4bf897d117e0ed462a88c9119e016c0b487a503f201cc2d481fc80e701cc735802680e7012c7c580230ada050c34480210cde301c074843308720584420803080d3040c00b806d005203e4007803f0f4a0084022804f009607e41a880690b52022c2f080f480d301140fc802106a20e3c677802701461f0c027804b00b605a4039808f004601a47c083c912fa260c21b88c9119e32fc1a18ded0dca097c069c23f00ad023e2b68ea9108237d40738c59016e117c693808f01a501ce0b4805b008a07e40108351071e33bc051804f0062026c50284c912fe25f44c18985039e0ed44648cbf10920d0c0398269046e08fc082856d1d52316428d8143218202da082c027009e012c01180691d5e37b438e4103804201b401480fb007e01b40148045009e028c4c7838f06a2236c46c88c9184e0d0c371805b0fa1017e60d8d3d0726017a080c6f303b102162a080851ca6017207fc77d004103ee3d281f881f3195c04b40f5871e200c4be816281e34e4455686b1165d03be01f802f0dda003a075c38d02560d12074c71907a1039636582b927321d8c07281c71e1103961498258817f2b0c01085570abe02fa06fc31d057a22ac42683fe81271e7c006405980b2024a06ec145012d035e30085be81ab163c30f40d38b1e186a068c58f0bb1033e2c784a28117171c04540938f46024a066c7f31d79032e03885f280c7018c38540c9a0b21422063c57b190502d63658f4c812b1b1405a406b812a01aa060c31303f102be90a802680ef2eb401040058ee60c5c55c831914ea00140238aba800b01dc55f80c1011a03b45618043225a003427a8ab9063229d4403831701360bcc057870527460c3472683cb0d960e1c32f866105de108400240af948a1f24563897f0c1a0ed46224077862e026c0578ab9063229d48188317013607bc55c831914ea031c266817909ca01da063c0c7013502be04d831715720c640578a74818f210402140c18a46023407683170136073c0f9830d01822aec34c88fe8183))) (q (q (ReplayFast.packedGroup 6 0x5e0fd804b00a60bb4174853500b50056031806b004207dc022801d0b9a1e940fc8351071e025c00a857f27da1f3c0a1851b016e02ec030865d139606d411b824d068605a47078072802b07e41c78023004200bc0138087002e05a42f78fb50792033400a84330c1a0142035c097003a17343d2806b0afe4fb43e781430a3602dc05d865d085201844e581b5048a3bfc1e081950a2101ae3d28169225e021c0018967184e1e8403940038006026201ec77300772afc5688ac91f1e2b2a00ec79f0b9a00f42bf801d00d620743d281350a0619540cc81951dd600ec1be8d1304da09cc20d87cf22ae1d9c05b8a65036901ae00e806b008a00c40fb802f0042025c67785f1002a34ec028406ba25e007404b8cef0be21dcc1dd401d80d61e8400e8031007e01a404b401d80d600f489787a50f4215fc2e6809727da3bac28d8d1f028645ac35987730b7a2a545638ac9003a2ad2035c0390f4244bc01e857f0b9a1e94504806b1bde3aa4014809727da00b421480b7038a026c4bf897d117e2524012877300122b242d28ab500da1d3204dc57f13f2483c2ee80d7017a329429c406b8f4201aa04acc4d013101ae897802902d201ac4bf896901321dcc702407b8a063c4c32a814f0a3900f601e806398ae025a01ec03d0f4a018c043809b008a02540b44063903a1734486856700c601ec3e08155163e3c4c1588e1909fa249203dc5670b9a146c40e807b05a5026e043877300122b4455a8a75157e33942f78168807b00e43d085cd02d2025c04d85670a362434024803d0f4a01d44db8e872042193429d85dd00aa1804492809f2396027204fc68901e24bbc9c6409d80521dcc55d8c7314e9026e01480870132259c613806b16f102663b9878d14162b2a04ac03103ee005c0fc8859004502367d587c90bc22d32036c2090dd101ae036806b161901fe0208b7880f7102c42a4075897a0322039c073162e2c347c78b1880e701cc5a98b5517f22bd2039c5ef1f023a5c8b98f8f160101b62f7915e80d72d4c56d8b5507263d8a02dd34922b9010664081688077160c28d4029801a00a401cc7a1000d00a604b8039013200a417d809315a200ec36586b91c9900ee01c802905f6024c01d85a50f42003201dc09900721c1404d82bd0ec6207c00640398f12010c00680990076026c01c819d103e016c04b402b8056355201cc02905f600ec04c809b10a601043d080a101262b443f5876f012e01ac563809700ca2b0c3da899d15a21e9455b8e1112fa00e40b4406b8ada01b435c8d210285010602080af00520bec0498ad110a61fac4ce803b01ee026c1e38abf0a9e025c0328ac3011a13dc3e4897f1302260c3d083b519ee32fc05085e7234618cc74486f1009901962e6857f00b3146c023c4290021010604c8047007700a41838073004100b64e580bb06c500ae19486d7057a0a5c696872b012900a604f803080331dcc003400f80e201dc5638ac915a22afc5618cc70f19002e3b981fd0bc22b0a003c03f0056003c02080ef001600bc01486f30de2305c003879f03ee173401787a502d207e4016806b004617bc00c80830076014403a80510f3e07dc2e6857f004203340228119002100663cf806b18ae07dc2e6802f00b2014401080cd008a004403284290032199203ac51b0852004402280cd004101ae3cf81f700f6173401780d70ace146c2148011008a008402580e100a1012e9d193491e3900b662b80270f4a07e40b4879f03ee01ec01f85cd005e012c00a869500d6146c0168c59085200440228091071e04dc0518433087246340d3871d254a0082035c5410ace01d202cc60d0d72464a00cc16f003212840e4904105d20bc439f831f00fe03ca01dc03b0d72013a00cc01900b20042020c02b001e00cc020806b012e0034000c79f103a1f040fb800102d20274021879f03ee011440e87a503f20e3c00a8ced0146159c040908b18b23472051c027004617bc3e9897f076a31547f78241010e1a24500409d8f3e07dc02287a503f20e3c0b480150bba1f4c4bf83b518aa010c6768027011e008c1208fef0d1215040a18086811f180403740898a061d9c3b082710dae0afa037c81d0f82159c486851b02aa020403780c70a0611fc9934081921a05542b3853b0ae63bba035c06b0019019e3598ced1dee1d2c70c8273163e019c1b18e731b6e13fc83d81f3057e004c4af84fd0ec901ae0158c17000e003c0198041103a1f0403587a500fa025c3598e1919da023c667407d8ace146c4cc801312be017c07e8e7f1a3e3b6a035c08309fa1cac3b3876104e21afc15f4041808600ac2e6804080bf1acc07e4033982e001c01580330b9a0032019c02b00d600cc1f18088806700ac0358197033620a460b800700663f1c013803f00821e7c00892ad0f8205440fb81690a020fc44af864b0ed600542a0856700bd01d61a0802280d700cc01588290ca213f40448c17000e00ac010806b0b9a01d2035c021010200ac007803300d601f40088074811f374489c82730c1a072203ec16f105214041c1865102a201f40cb895e80fb05bc41483c702a222644d987430a02074403e83ef05d101d63bc802880d71e7c0204033812e17740158829001e00343cf806b02d200cc0138075004602740ce80e3000e03542a2808f182501d63cf882900aa0eac15a80a30022) (ReplayFast.packedGroup 5 0x2b1a009c31d0d72085c0274009a35a010c00e8a25012e001c03887a1001203b40078099189a004a007c0ed19de0064007401380121e8400940098f4200745128097000e01c4011802d0116021475680f1013225b44b38bd1184e00843d28c4b0ee60022016c7a1003a289404b800700e2005c4bf897d12d2233c0138ead0b52002a013c05d0131008e0b4800700e20074512809719de017404c8967184e1e8400b401d80861e84003801d01da00a404b80710be202644b38c2700271e94009402180322b2200ec043012e1e84014800700e20f8402e809912ce309c0b480178ee6000a00ac0072349004e00380712366004c3b491af073a0102009c0cb15f1001e0038541012e010c00085cd00b100267088ab4800f010c00088210b9a025c62b80070ace02ac91389ca800f000404b8c57000e05a43d080091dc20052004c097000a315c0b487a101e246b489787eb0ee62a5401d831119f5001e2e68001000e159c28d8047012d001e0b487a10f4a025c62b8029000a001c00487eb225d0026014809912ce309c01e4007973a2b9c5808b55151a0e74476400580ca0006000804280072b240c08ac280031e843cf8003012201e42e680971dd6001401f80690062019c00040058012000c3f7912e80071e84003809300121dcc04b8013002e000c0028ad115862b1c05f87a5156e05a40b1897f12d21e3434c80b08027005c001809716f2004c3d087a50be21dcc0028ac3159601dc56383bb15922adc54a838f038225d409b8a751d1e03b200bc773012e33bc00986b30e963bdc001800515a22aec56180bf0f4a2adc1c781690bc232044bf897d117e25a44678cd7004a2a542ce883f016a048c05c80171f1a41ec4af40178d6620fc3a58ef7016a02e455b8ad1156a36ec06280a680272de43d291cf071e1dcc001800515762b0c2af809500fd000e3cf801d0b9a000c40e8013121a159c4cc80230042005c743805f011e193a011c5cd037a114c03740178026007400180170043159c2e6851b0f4a2ed44ee840b08c601f477540178b9a004c2b3851b0006007440e82d308160204775401380061e8400e85cd002605a401080971dd6019c00b402182d215fc40e85cd026a140c32a819501aa3bac04184e90111004e00187a1003a173400980971dd6019c0b4801780020056897877315922aec55f8ac70bde4172009c81d0b9a15ec03d4003803a173400a890d0ace266428d8003176a27742058013016e07d477f8291012e00b40e281b48007005448685cd0ace146c00e89991d0e025c62b80750c9a1e842ee80550c021e9400b8007225e14c44bf89690ee6000c55d856514e9)) (q (ReplayFast.packedGroup 4 0x3eec41f881f0f420af46b98c0302d2002c69f800f1132033c3cf87c10012168406880c312be0e640a68865014d004e0008003012e1b2c7dd881f057a35cc18e816f07f222cc44c400f8002207c015400b8002207c6b98de6800f000440f86cb0f42300c01a80068013000415e86d7103e34fc44c8d550f721f045dd8299223d001e00082bd103e1ee47dd82990a0222643238010800700e43cf912f02d2010c8d6800901ee001c0388001001e0b3c18f87a1234a17840128773133a2b242d2800312fe25f41da88cf001616742d88101003e1e9443580ed157e2adc0c68e5102560362007c00f0012025c00380710f4200543b98ab5152a169400186ad12fe31544b48c6d21ea2b1c076855f07ea2aea007c00901ee025c003807100020f1c3d085f1001e1374009897d1306233c65f91a50bc21e940128773001616744ce8ac915762adc2d885ad0de604ac026801a80271f2467c808c801f00a404b87a10be2001c03880150ee6000c55d897f0abe25a404c4009a35a010c0b487a1012e001c0388015001248640098cef084e003c7558caf0b5225f4467800a8027002490c87a1000e01c402e809912ce309c00b4009802a17843d08009012e195c003807100021ed42f884dd00921f244bf8969004e1e9406080130ee62674564801980ae) (ReplayFast.packedGroup 2 0x680010006010c2e680110006025c02180050b9a001c08c40038002000c00487a1006500260008003012e1e943d081690cae1ed43cf91a50ee62b444ce8ac9156e1fb402180370031001e001809700121e7c00340098026000400180970d96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223158 : (runProg 6 (evenMask 217) (s2223158,get4 s2223158 0) p2223158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h54 h58 h59 h90 h123 h125
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223158 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3280,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z949,Z3958,Z949,Z949⟩,Z1639,Z2413⟩,⟨⟨(R u71 Z312 71),Z3443,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1127 7),Z4022,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1836,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z537,Z3658,Z537,Z537⟩,⟨Z1382,Z4086,Z1382,Z1382⟩,Z2051,(R u54 Z2778 54)⟩,⟨⟨Z746,Z3884,Z746,Z746⟩,⟨(R Z1530 u90 90),Z4150,(R Z1530 u90 90),(R Z1530 u90 90)⟩,Z2263,(R u58 Z2972 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3306,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z987,Z3974,Z987,Z987⟩,Z1727,Z2435⟩,⟨⟨(R u65 Z396 65),Z3510,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1170,Z4038,Z1170,Z1170⟩,(R Z1901 u69 69),Z2659⟩,⟨⟨Z579,Z3735,Z579,Z579⟩,⟨Z1408,Z4102,Z1408,Z1408⟩,(R (R Z2168 u105 105) u122 122),Z2823⟩,⟨⟨Z787,Z3909,Z787,Z787⟩,⟨Z1550,Z4166,Z1550,Z1550⟩,(R u125 Z2312 125),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨Z161,Z3331,Z161,Z161⟩,⟨(R Z1025 u5 5),Z3990,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1757,Z2469⟩,⟨⟨(R Z472 u90 90),Z3577,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨Z1212,(R Z4054 u90 90),Z1212,Z1212⟩,(R u70 Z1949 70),Z2681⟩,⟨⟨Z633,Z3787,Z633,Z633⟩,⟨(R Z1449 u25 25),Z4118,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2223,Z2857⟩,⟨⟨Z868,Z3925,Z868,Z868⟩,Z1584,Z2356,(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3386,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1069 6),Z4006,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1794,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z504,Z3618,Z504,Z504⟩,⟨(R (R Z1348 u25 25) u59 59),Z4070,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u71 Z1997 71),(R u54 Z2703 54)⟩,⟨⟨(R u7 Z697 7),Z3848,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1493,Z4134,Z1493,Z1493⟩,Z2241,(R Z2906 u118 118)⟩,⟨⟨Z916,Z3942,Z916,Z916⟩,Z1613,Z2385,Z3264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3284,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,Z3962,Z958,Z958⟩,(R (R Z1661 u41 41) u49 49),Z2418⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3469,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1142 71),Z4026,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1848,Z2647⟩,⟨⟨Z552,Z3689,Z552,Z552⟩,⟨Z1386,Z4090,Z1386,Z1386⟩,Z2061,Z2808⟩,⟨⟨Z755,Z3896,Z755,Z755⟩,⟨Z1535,Z4154,Z1535,Z1535⟩,Z2268,(R u58 Z3067 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3310,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z992,Z3978,Z992,Z992⟩,Z1736,Z2448⟩,⟨⟨Z421,Z3519,Z421,Z421⟩,⟨Z1178,Z4042,Z1178,Z1178⟩,(R u6 Z1914 6),Z2663⟩,⟨⟨Z593,Z3742,Z593,Z593⟩,⟨Z1418,Z4106,Z1418,Z1418⟩,(R (R Z2193 u41 41) u59 59),Z2837⟩,⟨⟨(R u1 Z795 1),Z3913,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1562,Z2329,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨Z189,Z3339,Z189,Z189⟩,⟨Z1034,Z3994,Z1034,Z1034⟩,Z1768,Z2479⟩,⟨⟨Z477,Z3591,Z477,Z477⟩,⟨Z1286,(R Z4058 u90 90),Z1286,Z1286⟩,(R u7 Z1965 7),Z2685⟩,⟨⟨Z656,Z3803,Z656,Z656⟩,⟨(R (R Z1454 u25 25) u61 61),Z4122,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2228,(R u54 Z2862 54)⟩,⟨⟨(R Z892 u90 90),Z3929,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1589,Z2362,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3410,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4010,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1798,Z2594⟩,⟨⟨Z512,Z3632,Z512,Z512⟩,⟨(R (R Z1370 u89 89) u123 123),Z4074,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z2004 71),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u71 Z717 71),Z3860,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1505,Z4138,Z1505,Z1505⟩,Z2251,Z2910⟩,⟨⟨Z925,Z3946,Z925,Z925⟩,Z1622,Z2390,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3295,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z975,Z3966,Z975,Z975⟩,(R (R Z1687 u105 105) u113 113),Z2425⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3488,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1150 71),Z4030,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1852,Z2651⟩,⟨⟨Z556,Z3713,Z556,Z556⟩,⟨Z1390,Z4094,Z1390,Z1390⟩,(R u58 Z2136 58),Z2813⟩,⟨⟨Z763,Z3901,Z763,Z763⟩,⟨Z1540,Z4158,Z1540,Z1540⟩,Z2278,Z3097⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3318,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1001,Z3982,Z1001,Z1001⟩,Z1744,Z2459⟩,⟨⟨Z434,Z3563,Z434,Z434⟩,⟨Z1191,Z4046,Z1191,Z1191⟩,(R u54 (R u6 Z1921 6) 54),Z2667⟩,⟨⟨(R Z602 u5 5),Z3759,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1422 u90 90),Z4110,(R Z1422 u90 90),(R Z1422 u90 90)⟩,Z2201,Z2844⟩,⟨⟨(R u65 Z824 65),Z3917,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1571,Z2333,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3373,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1043,Z3998,Z1043,Z1043⟩,Z1775,Z2485⟩,⟨⟨Z484,Z3598,Z484,Z484⟩,⟨Z1328,(R Z4062 u90 90),Z1328,Z1328⟩,(R u7 Z1976 7),Z2689⟩,⟨⟨(R u70 Z673 70),Z3826,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1482,Z4126,Z1482,Z1482⟩,Z2232,(R u54 Z2874 54)⟩,⟨⟨Z899,Z3933,Z899,Z899⟩,Z1601,Z2369,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3427,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),Z4014,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1821,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z521,Z3642,Z521,Z521⟩,⟨(R (R Z1374 u89 89) u123 123),Z4078,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2019,(R u54 Z2756 54)⟩,⟨⟨(R u71 Z726 71),Z3864,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1510,Z4142,Z1510,Z1510⟩,Z2255,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z931,Z3950,Z931,Z931⟩,Z1627,Z2395,Z3272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3302,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z979,Z3970,Z979,Z979⟩,Z1718,Z2431⟩,⟨⟨Z368,Z3503,Z368,Z368⟩,⟨(R u71 Z1156 71),Z4034,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1875 u5 5),Z2655⟩,⟨⟨Z574,Z3721,Z574,Z574⟩,⟨Z1394,Z4098,Z1394,Z1394⟩,Z2161,Z2818⟩,⟨⟨Z778,Z3905,Z778,Z778⟩,⟨Z1545,Z4162,Z1545,Z1545⟩,(R (R Z2299 u41 41) u61 61),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3322,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1006,Z3986,Z1006,Z1006⟩,Z1749,Z2464⟩,⟨⟨Z454,Z3569,Z454,Z454⟩,⟨Z1202,(R Z4050 u90 90),Z1202,Z1202⟩,(R u70 Z1938 70),Z2677⟩,⟨⟨Z618,Z3763,Z618,Z618⟩,⟨Z1428,Z4114,Z1428,Z1428⟩,(R (R Z2219 u105 105) u123 123),Z2853⟩,⟨⟨Z847,Z3921,Z847,Z847⟩,Z1579,Z2341,(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3380,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1056 u69 69),Z4002,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1783,(R u54 Z2560 54)⟩,⟨⟨Z495,Z3614,Z495,Z495⟩,⟨(R (R Z1344 u25 25) u59 59),Z4066,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u71 Z1988 71),Z2693⟩,⟨⟨(R u70 Z679 70),Z3831,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1486,Z4130,Z1486,Z1486⟩,Z2236,Z2891⟩,⟨⟨Z905,Z3937,Z905,Z905⟩,Z1608,Z2377,Z3245⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3436,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1116 7),Z4018,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1825,Z2626⟩,⟨⟨Z528,Z3652,Z528,Z528⟩,⟨Z1378,Z4082,Z1378,Z1378⟩,Z2034,(R u54 Z2764 54)⟩,⟨⟨(R u71 Z732 71),Z3880,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1522,Z4146,Z1522,Z1522⟩,Z2259,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z939,Z3954,Z939,Z939⟩,Z1635,Z2401,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3281,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z950,Z3959,Z950,Z950⟩,(R u1 Z1644 1),Z2414⟩,⟨⟨(R u71 Z313 71),Z3446,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1129 7),Z4023,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1837,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z548,Z3660,Z548,Z548⟩,⟨Z1383,Z4087,Z1383,Z1383⟩,Z2054,(R u54 Z2779 54)⟩,⟨⟨Z749,Z3885,Z749,Z749⟩,⟨(R Z1532 u90 90),Z4151,(R Z1532 u90 90),(R Z1532 u90 90)⟩,Z2264,Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3307,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z988,Z3975,Z988,Z988⟩,Z1730,Z2438⟩,⟨⟨(R u65 Z399 65),Z3512,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1172,Z4039,Z1172,Z1172⟩,(R Z1902 u69 69),Z2660⟩,⟨⟨Z580,Z3737,Z580,Z580⟩,⟨Z1409,Z4103,Z1409,Z1409⟩,Z2170,Z2824⟩,⟨⟨Z789,Z3910,Z789,Z789⟩,⟨Z1552,Z4167,Z1552,Z1552⟩,(R u125 Z2316 125),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨Z162,Z3333,Z162,Z162⟩,⟨(R Z1027 u5 5),Z3991,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1758,Z2471⟩,⟨⟨(R Z473 u90 90),Z3578,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨Z1213,(R Z4055 u90 90),Z1213,Z1213⟩,(R Z1952 u118 118),Z2682⟩,⟨⟨(R u6 Z647 6),Z3789,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4119,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2224,Z2858⟩,⟨⟨Z875,Z3926,Z875,Z875⟩,Z1585,Z2358,Z3211⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3388,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1071 6),Z4007,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1795,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z506,Z3619,Z506,Z506⟩,⟨Z1354,Z4071,Z1354,Z1354⟩,(R u71 Z2000 71),(R u54 Z2704 54)⟩,⟨⟨(R u7 Z703 7),Z3849,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1494,Z4135,Z1494,Z1494⟩,Z2242,(R Z2907 u118 118)⟩,⟨⟨Z919,Z3943,Z919,Z919⟩,Z1616,Z2387,Z3265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3291,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,Z3963,Z972,Z972⟩,(R u65 Z1670 65),Z2419⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3470,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1144 71),Z4027,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1849,Z2648⟩,⟨⟨Z553,Z3690,Z553,Z553⟩,⟨Z1387,Z4091,Z1387,Z1387⟩,Z2062,Z2809⟩,⟨⟨Z758,Z3897,Z758,Z758⟩,⟨Z1536,Z4155,Z1536,Z1536⟩,Z2269,(R u58 Z3068 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3314,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z994,Z3979,Z994,Z994⟩,Z1741,Z2449⟩,⟨⟨Z424,Z3522,Z424,Z424⟩,⟨Z1181,Z4043,Z1181,Z1181⟩,(R u54 (R u6 Z1915 6) 54),Z2664⟩,⟨⟨Z596,Z3746,Z596,Z596⟩,⟨Z1419,Z4107,Z1419,Z1419⟩,(R (R Z2194 u41 41) u59 59),Z2838⟩,⟨⟨(R u1 Z804 1),Z3914,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1565,Z2330,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨Z190,Z3341,Z190,Z190⟩,⟨Z1035,Z3995,Z1035,Z1035⟩,Z1769,Z2482⟩,⟨⟨Z478,Z3593,Z478,Z478⟩,⟨(R u58 Z1289 58),(R Z4059 u90 90),(R u58 Z1289 58),(R u58 Z1289 58)⟩,(R u7 Z1967 7),Z2686⟩,⟨⟨(R u70 Z664 70),Z3816,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u125 Z1463 125),Z4123,(R u125 Z1463 125),(R u125 Z1463 125)⟩,Z2229,(R u54 Z2863 54)⟩,⟨⟨(R Z896 u90 90),Z3930,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1590,Z2366,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3422,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1089 70),Z4011,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1799,Z2601⟩,⟨⟨Z513,Z3635,Z513,Z513⟩,⟨(R (R Z1371 u89 89) u123 123),Z4075,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2005,(R (R Z2749 u113 113) u118 118)⟩,⟨⟨(R u71 Z720 71),Z3861,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1506,Z4139,Z1506,Z1506⟩,Z2252,(R Z2911 u118 118)⟩,⟨⟨Z926,(R Z3947 u90 90),Z926,Z926⟩,Z1623,Z2392,Z3269⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3296,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,Z3967,Z976,Z976⟩,Z1693,Z2427⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3498,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1152 71),Z4031,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1860,Z2652⟩,⟨⟨Z559,Z3716,Z559,Z559⟩,⟨Z1391,Z4095,Z1391,Z1391⟩,(R Z2139 u41 41),Z2814⟩,⟨⟨Z771,Z3902,Z771,Z771⟩,⟨Z1541,Z4159,Z1541,Z1541⟩,Z2285,Z3098⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3319,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1002,(R Z3983 u90 90),Z1002,Z1002⟩,Z1746,Z2460⟩,⟨⟨Z437,Z3564,Z437,Z437⟩,⟨Z1194,Z4047,Z1194,Z1194⟩,(R u6 Z1923 6),Z2674⟩,⟨⟨Z607,Z3760,Z607,Z607⟩,⟨(R Z1424 u90 90),Z4111,(R Z1424 u90 90),(R Z1424 u90 90)⟩,Z2203,Z2845⟩,⟨⟨(R u65 Z830 65),Z3918,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1572,Z2335,(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3375,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1051 u69 69),Z3999,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1777,Z2486⟩,⟨⟨Z487,Z3602,Z487,Z487⟩,⟨Z1330,Z4063,Z1330,Z1330⟩,(R u7 Z1977 7),Z2690⟩,⟨⟨(R u70 Z674 70),Z3828,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1483,Z4127,Z1483,Z1483⟩,Z2233,(R u54 Z2875 54)⟩,⟨⟨Z900,Z3934,Z900,Z900⟩,Z1603,Z2371,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3432,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1100 70),Z4015,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1822,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z522,Z3645,Z522,Z522⟩,⟨Z1375,Z4079,Z1375,Z1375⟩,Z2022,(R u54 Z2757 54)⟩,⟨⟨(R u71 Z727 71),Z3866,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1511,Z4143,Z1511,Z1511⟩,Z2256,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z933,Z3951,Z933,Z933⟩,Z1629,Z2396,Z3273⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3303,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z982,Z3971,Z982,Z982⟩,Z1721,Z2432⟩,⟨⟨(R u1 Z370 1),Z3505,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1158,Z4035,Z1158,Z1158⟩,Z1880,Z2656⟩,⟨⟨Z575,Z3722,Z575,Z575⟩,⟨Z1395,Z4099,Z1395,Z1395⟩,(R (R Z2164 u105 105) u122 122),Z2819⟩,⟨⟨Z781,Z3906,Z781,Z781⟩,⟨Z1546,Z4163,Z1546,Z1546⟩,(R (R Z2301 u41 41) u61 61),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3324,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1013,Z3987,Z1013,Z1013⟩,Z1751,Z2465⟩,⟨⟨Z460,Z3572,Z460,Z460⟩,⟨Z1204,(R Z4051 u90 90),Z1204,Z1204⟩,(R u70 Z1940 70),Z2678⟩,⟨⟨(R Z627 u69 69),Z3764,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1431,Z4115,Z1431,Z1431⟩,(R (R Z2220 u105 105) u123 123),Z2854⟩,⟨⟨Z856,Z3922,Z856,Z856⟩,Z1581,Z2343,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3382,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1057,Z4003,Z1057,Z1057⟩,Z1784,(R u58 Z2561 58)⟩,⟨⟨Z500,Z3615,Z500,Z500⟩,⟨(R (R Z1345 u25 25) u59 59),Z4067,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u71 Z1991 71),Z2696⟩,⟨⟨Z686,Z3832,Z686,Z686⟩,⟨Z1487,Z4131,Z1487,Z1487⟩,Z2238,Z2892⟩,⟨⟨Z907,Z3938,Z907,Z907⟩,Z1609,Z2379,Z3246⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3437,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1118 7),Z4019,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1826,Z2627⟩,⟨⟨Z532,Z3653,Z532,Z532⟩,⟨Z1379,Z4083,Z1379,Z1379⟩,Z2035,(R u54 Z2765 54)⟩,⟨⟨Z735,Z3881,Z735,Z735⟩,⟨Z1523,Z4147,Z1523,Z1523⟩,Z2260,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z942,Z3955,Z942,Z942⟩,Z1636,Z2409,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3282,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z951,Z3960,Z951,Z951⟩,(R u1 Z1647 1),Z2415⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3458,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1130 7),Z4024,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1839,(R Z2645 u123 123)⟩,⟨⟨Z550,Z3661,Z550,Z550⟩,⟨Z1384,Z4088,Z1384,Z1384⟩,Z2059,Z2806⟩,⟨⟨Z751,Z3886,Z751,Z751⟩,⟨(R Z1533 u90 90),Z4152,(R Z1533 u90 90),(R Z1533 u90 90)⟩,Z2265,(R u58 Z3064 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3308,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z990,Z3976,Z990,Z990⟩,Z1731,Z2439⟩,⟨⟨(R u65 Z405 65),Z3514,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1174,Z4040,Z1174,Z1174⟩,(R u6 Z1909 6),Z2661⟩,⟨⟨Z586,Z3739,Z586,Z586⟩,⟨Z1410,Z4104,Z1410,Z1410⟩,(R (R Z2191 u41 41) u59 59),Z2833⟩,⟨⟨Z790,Z3911,Z790,Z790⟩,Z1553,(R u125 Z2318 125),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨Z187,Z3335,Z187,Z187⟩,⟨Z1031,Z3992,Z1031,Z1031⟩,Z1760,Z2472⟩,⟨⟨Z474,Z3579,Z474,Z474⟩,⟨Z1214,(R Z4056 u90 90),Z1214,Z1214⟩,Z1958,Z2683⟩,⟨⟨(R u6 Z648 6),Z3791,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4120,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2225,Z2859⟩,⟨⟨Z878,Z3927,Z878,Z878⟩,Z1586,Z2360,Z3220⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3390,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4008,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1796,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z507,Z3620,Z507,Z507⟩,⟨Z1356,Z4072,Z1356,Z1356⟩,(R u71 Z2002 71),(R u54 Z2710 54)⟩,⟨⟨Z709,Z3854,Z709,Z709⟩,⟨Z1496,Z4136,Z1496,Z1496⟩,Z2243,(R Z2908 u118 118)⟩,⟨⟨Z921,Z3944,Z921,Z921⟩,Z1619,Z2388,Z3266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3293,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,Z3964,Z973,Z973⟩,(R u65 Z1673 65),Z2420⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3472,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1146 71),Z4028,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1850,Z2649⟩,⟨⟨Z554,Z3708,Z554,Z554⟩,⟨Z1388,Z4092,Z1388,Z1388⟩,Z2063,Z2810⟩,⟨⟨Z760,Z3899,Z760,Z760⟩,⟨Z1537,Z4156,Z1537,Z1537⟩,Z2271,(R Z3077 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3315,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z998,Z3980,Z998,Z998⟩,Z1742,Z2456⟩,⟨⟨Z428,Z3545,Z428,Z428⟩,⟨Z1186,Z4044,Z1186,Z1186⟩,(R u6 Z1918 6),Z2665⟩,⟨⟨Z599,Z3756,Z599,Z599⟩,⟨Z1420,Z4108,Z1420,Z1420⟩,(R Z2195 u59 59),Z2839⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3915,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1566,Z2331,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3353,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,Z3996,Z1037,Z1037⟩,Z1772,Z2483⟩,⟨⟨Z480,Z3595,Z480,Z480⟩,⟨(R Z1290 u25 25),(R Z4060 u90 90),(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u7 Z1968 7),Z2687⟩,⟨⟨(R u70 Z668 70),Z3817,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1475 u89 89),Z4124,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2230,Z2866⟩,⟨⟨(R Z897 u90 90),Z3931,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1595,Z2367,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3424,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1091 70),Z4012,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1805,Z2613⟩,⟨⟨Z516,Z3637,Z516,Z516⟩,⟨(R (R Z1372 u89 89) u123 123),Z4076,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2011,(R u54 Z2754 54)⟩,⟨⟨(R u71 Z721 71),Z3862,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1507,Z4140,Z1507,Z1507⟩,Z2253,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z928,(R Z3948 u90 90),Z928,Z928⟩,Z1624,Z2393,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3297,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z977,Z3968,Z977,Z977⟩,Z1705,Z2429⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3500,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1153 71),(R Z4032 u90 90),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1866,Z2653⟩,⟨⟨Z562,Z3718,Z562,Z562⟩,⟨Z1392,Z4096,Z1392,Z1392⟩,Z2154,Z2815⟩,⟨⟨Z772,Z3903,Z772,Z772⟩,⟨Z1543,Z4160,Z1543,Z1543⟩,Z2291,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3320,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1003,(R Z3984 u90 90),Z1003,Z1003⟩,Z1747,Z2461⟩,⟨⟨Z448,Z3566,Z448,Z448⟩,⟨Z1198,(R Z4048 u90 90),Z1198,Z1198⟩,(R u54 (R u6 Z1924 6) 54),Z2675⟩,⟨⟨Z612,Z3761,Z612,Z612⟩,⟨(R Z1425 u90 90),Z4112,(R Z1425 u90 90),(R Z1425 u90 90)⟩,Z2214,Z2849⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3919,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1573,Z2336,Z3158⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3376,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1053 u69 69),Z4000,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1778,Z2487⟩,⟨⟨Z490,Z3603,Z490,Z490⟩,⟨Z1339,Z4064,Z1339,Z1339⟩,(R u7 Z1978 7),Z2691⟩,⟨⟨(R u70 Z676 70),Z3829,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1484,Z4128,Z1484,Z1484⟩,Z2234,Z2878⟩,⟨⟨Z902,Z3935,Z902,Z902⟩,Z1604,Z2372,(R u125 Z3239 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3433,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1105 u118 118),(R Z4016 u90 90),(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1823,(R Z2619 u59 59)⟩,⟨⟨Z526,Z3647,Z526,Z526⟩,⟨Z1376,Z4080,Z1376,Z1376⟩,Z2025,(R u54 Z2758 54)⟩,⟨⟨(R u71 Z729 71),Z3868,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1516,Z4144,Z1516,Z1516⟩,Z2257,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z935,Z3952,Z935,Z935⟩,Z1633,Z2398,Z3274⟩⟩⟩,⟨⟨⟨⟨Z35,Z3304,Z35,Z35⟩,⟨Z984,Z3972,Z984,Z984⟩,Z1722,Z2433⟩,⟨⟨(R u1 Z379 1),Z3508,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1163,Z4036,Z1163,Z1163⟩,Z1892,Z2657⟩,⟨⟨Z577,Z3724,Z577,Z577⟩,⟨Z1406,Z4100,Z1406,Z1406⟩,(R (R Z2166 u105 105) u122 122),Z2820⟩,⟨⟨Z784,(R Z3907 u90 90),Z784,Z784⟩,⟨Z1547,Z4164,Z1547,Z1547⟩,(R (R Z2302 u41 41) u61 61),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3327,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1019,Z3988,Z1019,Z1019⟩,Z1752,Z2466⟩,⟨⟨(R Z468 u90 90),Z3574,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨Z1207,(R Z4052 u90 90),Z1207,Z1207⟩,(R u70 Z1944 70),Z2679⟩,⟨⟨(R Z628 u69 69),Z3784,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1436,Z4116,Z1436,Z1436⟩,(R Z2221 u123 123),Z2855⟩,⟨⟨Z858,Z3923,Z858,Z858⟩,Z1582,Z2345,(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3384,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1063 6),Z4004,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1786,Z2583⟩,⟨⟨Z501,Z3616,Z501,Z501⟩,⟨(R (R Z1346 u25 25) u59 59),Z4068,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u71 Z1993 71),Z2698⟩,⟨⟨(R u7 Z691 7),Z3843,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1488,Z4132,Z1488,Z1488⟩,Z2239,Z2894⟩,⟨⟨Z911,Z3940,Z911,Z911⟩,Z1610,Z2382,Z3247⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3439,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1120 7),Z4020,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1827,Z2639⟩,⟨⟨Z533,Z3654,Z533,Z533⟩,⟨Z1380,Z4084,Z1380,Z1380⟩,Z2045,(R u54 Z2766 54)⟩,⟨⟨Z739,Z3882,Z739,Z739⟩,⟨(R Z1528 u90 90),Z4148,(R Z1528 u90 90),(R Z1528 u90 90)⟩,Z2261,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z945,Z3956,Z945,Z945⟩,Z1637,Z2410,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3283,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z957,Z3961,Z957,Z957⟩,(R u1 Z1653 1),Z2416⟩,⟨⟨Z315,Z3462,Z315,Z315⟩,⟨(R u71 Z1139 71),Z4025,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1847,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z551,Z3686,Z551,Z551⟩,⟨Z1385,Z4089,Z1385,Z1385⟩,Z2060,Z2807⟩,⟨⟨Z752,Z3895,Z752,Z752⟩,⟨Z1534,Z4153,Z1534,Z1534⟩,Z2266,(R u58 Z3066 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3309,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z991,Z3977,Z991,Z991⟩,Z1733,Z2445⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3515,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1176,Z4041,Z1176,Z1176⟩,(R u6 Z1912 6),Z2662⟩,⟨⟨Z590,Z3741,Z590,Z590⟩,⟨Z1411,Z4105,Z1411,Z1411⟩,(R Z2192 u41 41),Z2836⟩,⟨⟨Z792,Z3912,Z792,Z792⟩,Z1561,(R Z2324 u105 105),(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨Z188,Z3337,Z188,Z188⟩,⟨Z1032,Z3993,Z1032,Z1032⟩,Z1763,Z2476⟩,⟨⟨Z475,Z3589,Z475,Z475⟩,⟨Z1215,(R Z4057 u90 90),Z1215,Z1215⟩,(R u7 Z1962 7),Z2684⟩,⟨⟨(R u6 Z651 6),Z3792,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4121,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2227,(R u54 Z2860 54)⟩,⟨⟨Z884,Z3928,Z884,Z884⟩,Z1587,Z2361,Z3231⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3401,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4009,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1797,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z510,Z3625,Z510,Z510⟩,⟨Z1365,Z4073,Z1365,Z1365⟩,(R u71 Z2003 71),Z2716⟩,⟨⟨(R u71 Z714 71),Z3858,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1497,Z4137,Z1497,Z1497⟩,Z2250,(R Z2909 u118 118)⟩,⟨⟨Z924,Z3945,Z924,Z924⟩,Z1620,Z2389,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3294,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z974,Z3965,Z974,Z974⟩,(R u65 Z1679 65),Z2421⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3479,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1148 71),Z4029,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1851,Z2650⟩,⟨⟨Z555,Z3710,Z555,Z555⟩,⟨Z1389,Z4093,Z1389,Z1389⟩,Z2117,Z2811⟩,⟨⟨Z761,Z3900,Z761,Z761⟩,⟨Z1538,Z4157,Z1538,Z1538⟩,Z2276,Z3096⟩⟩,⟨⟨⟨Z88,Z3317,Z88,Z88⟩,⟨Z1000,Z3981,Z1000,Z1000⟩,Z1743,Z2458⟩,⟨⟨Z433,Z3550,Z433,Z433⟩,⟨Z1187,Z4045,Z1187,Z1187⟩,(R u6 Z1920 6),Z2666⟩,⟨⟨(R Z601 u5 5),Z3758,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1421,Z4109,Z1421,Z1421⟩,(R (R Z2196 u41 41) u59 59),Z2843⟩,⟨⟨(R u65 Z821 65),Z3916,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1567,Z2332,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3372,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1041,Z3997,Z1041,Z1041⟩,Z1774,Z2484⟩,⟨⟨Z481,Z3596,Z481,Z481⟩,⟨Z1322,(R Z4061 u90 90),Z1322,Z1322⟩,(R u7 Z1971 7),Z2688⟩,⟨⟨(R u70 Z670 70),Z3823,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1481,Z4125,Z1481,Z1481⟩,Z2231,(R u54 Z2871 54)⟩,⟨⟨Z898,Z3932,Z898,Z898⟩,Z1599,Z2368,(R Z3235 u61 61)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3425,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1095 70),Z4013,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1820,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z519,Z3641,Z519,Z519⟩,⟨(R Z1373 u123 123),Z4077,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2016,(R u54 Z2755 54)⟩,⟨⟨(R u71 Z723 71),Z3863,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1509,Z4141,Z1509,Z1509⟩,Z2254,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z929,Z3949,Z929,Z929⟩,Z1625,Z2394,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3301,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z978,Z3969,Z978,Z978⟩,Z1707,Z2430⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3501,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1155 71),Z4033,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1869,Z2654⟩,⟨⟨Z565,Z3719,Z565,Z565⟩,⟨Z1393,Z4097,Z1393,Z1393⟩,Z2158,Z2817⟩,⟨⟨Z775,Z3904,Z775,Z775⟩,⟨Z1544,Z4161,Z1544,Z1544⟩,(R (R Z2297 u41 41) u61 61),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3321,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1004,Z3985,Z1004,Z1004⟩,Z1748,Z2462⟩,⟨⟨Z451,Z3568,Z451,Z451⟩,⟨Z1200,(R Z4049 u90 90),Z1200,Z1200⟩,(R u54 (R u6 Z1925 6) 54),Z2676⟩,⟨⟨Z613,Z3762,Z613,Z613⟩,⟨(R Z1427 u90 90),Z4113,(R Z1427 u90 90),(R Z1427 u90 90)⟩,(R (R Z2217 u105 105) u123 123),Z2850⟩,⟨⟨Z845,Z3920,Z845,Z845⟩,Z1578,Z2340,(R u58 Z3177 58)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3378,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1054 u69 69),Z4001,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1780,Z2541⟩,⟨⟨Z493,Z3613,Z493,Z493⟩,⟨(R Z1343 u25 25),Z4065,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1979,Z2692⟩,⟨⟨(R u70 Z677 70),Z3830,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1485,Z4129,Z1485,Z1485⟩,Z2235,Z2884⟩,⟨⟨Z903,Z3936,Z903,Z903⟩,Z1607,Z2374,(R u125 Z3240 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3434,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1113 7),Z4017,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1824,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z527,Z3651,Z527,Z527⟩,⟨Z1377,Z4081,Z1377,Z1377⟩,Z2028,(R u54 Z2762 54)⟩,⟨⟨(R u71 Z730 71),Z3875,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1517,Z4145,Z1517,Z1517⟩,Z2258,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z937,Z3953,Z937,Z937⟩,Z1634,Z2399,Z3275⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3305,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z985,Z3973,Z985,Z985⟩,Z1725,Z2434⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3509,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1168,Z4037,Z1168,Z1168⟩,(R Z1900 u69 69),Z2658⟩,⟨⟨Z578,Z3733,Z578,Z578⟩,⟨Z1407,Z4101,Z1407,Z1407⟩,(R (R Z2167 u105 105) u122 122),Z2821⟩,⟨⟨Z786,(R Z3908 u90 90),Z786,Z786⟩,⟨Z1549,Z4165,Z1549,Z1549⟩,(R u125 Z2305 125),(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3328,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1022,Z3989,Z1022,Z1022⟩,Z1754,Z2467⟩,⟨⟨Z469,Z3575,Z469,Z469⟩,⟨Z1210,(R Z4053 u90 90),Z1210,Z1210⟩,(R u70 Z1946 70),Z2680⟩,⟨⟨(R Z630 u69 69),Z3786,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1442,Z4117,Z1442,Z1442⟩,(R (R Z2222 u105 105) u123 123),Z2856⟩,⟨⟨Z860,Z3924,Z860,Z860⟩,Z1583,Z2354,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3385,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4005,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1789,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z503,Z3617,Z503,Z503⟩,⟨(R Z1347 u59 59),Z4069,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1994 71),Z2700⟩,⟨⟨(R u7 Z694 7),Z3847,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1492,Z4133,Z1492,Z1492⟩,Z2240,Z2904⟩,⟨⟨Z913,Z3941,Z913,Z913⟩,Z1612,Z2383,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3441,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1122 7),Z4021,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1828,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z534,Z3656,Z534,Z534⟩,⟨Z1381,Z4085,Z1381,Z1381⟩,Z2049,(R u54 Z2768 54)⟩,⟨⟨Z745,Z3883,Z745,Z745⟩,⟨(R Z1529 u90 90),Z4149,(R Z1529 u90 90),(R Z1529 u90 90)⟩,Z2262,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z947,Z3957,Z947,Z947⟩,Z1638,Z2412,Z3279⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223158 ok2223158)
