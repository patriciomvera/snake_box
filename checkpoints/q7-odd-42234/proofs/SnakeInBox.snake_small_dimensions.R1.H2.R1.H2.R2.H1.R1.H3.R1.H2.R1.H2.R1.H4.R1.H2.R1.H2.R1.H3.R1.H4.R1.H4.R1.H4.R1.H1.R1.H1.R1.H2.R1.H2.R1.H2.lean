import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2476684 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3178801) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104984289447) (lf 139654083887216) (lf 128104984289447) (lf 128104984289447)) (lf 46734143692867) (lf 1062977070777794724)) (node (node (lf 927837191354318982) (lf 12482723847) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849705) (lf 129207314768067) (lf 1071986469458493610)) (node (node (lf 101715094462613) (lf 105563317338136) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023593) (lf 52232775721031) (lf 9372026984762366017710)) (node (node (lf 10805813401) (lf 138550948364346) (lf 10805813401) (lf 10805813401)) (lf 106115557138589) (lf 16980353229) (lf 572024230805094494))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (lf 129205167038635) (lf 56629748359235) (lf 62129454243941)) (node (node (lf 1220629) (lf 15704342535) (lf 1220629) (lf 1220629)) (lf 31339638579237) (lf 1695823) (lf 132507057873125)) (node (node (lf 120407194820755) (lf 109962437656616) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184565) (lf 1777753) (lf 8892402629997261095088)) (node (node (lf 29140078370853) (lf 125357748158536) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705567) (lf 14967038111) (lf 2089209))) (node (node (node (lf 110512261243017) (lf 12885426181) (lf 110512261243017) (lf 110512261243017)) (lf 12685025453) (lf 7896134315035445444742) (lf 66528037642313)) (node (node (lf 1237015) (lf 12214255633) (lf 1237015) (lf 1237015)) (lf 846777897163456660) (lf 62127843434569) (lf 9298240007368016167084)) (node (node (lf 12684861595) (lf 117659824472116) (lf 12684861595) (lf 12684861595)) (lf 103916399583387) (lf 119311441666201) (lf 7986798647)) (node (node (lf 8412490009117514285188) (lf 119861129461846) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551866527) (lf 1810649) (lf 3162371))) (node (node (node (lf 1679517) (lf 16643981317) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 128107132035269) (lf 136904835899593)) (node (node (lf 118208171532435) (lf 15435874321) (lf 118208171532435) (lf 118208171532435)) (lf 31339772813353) (lf 6107619411) (lf 69826438291535)) (node (node (lf 10805829783) (lf 126456051843126) (lf 10805829783) (lf 10805829783)) (lf 68723839311925) (lf 120960977551514) (lf 8523833451)) (node (node (lf 127005875314855) (lf 128658162139236) (lf 127005875314855) (lf 127005875314855)) (lf 106115691421881) (lf 1053968771944300706) (lf 3244303)))) (node (node (node (node (lf 1204359) (lf 3277119) (lf 1204359) (lf 1204359)) (lf 128105521225897) (lf 55531042054213) (lf 531485236149411878)) (node (node (lf 401425) (lf 13422362631) (lf 401425) (lf 401425)) (lf 8855234388183685070992) (lf 5436448837) (lf 62129722712141)) (node (node (lf 6789122479188201341064) (lf 119856968712216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288719541) (lf 4353854988144777773078) (lf 9372022478413690945710)) (node (node (lf 2617548835) (lf 117660629778496) (lf 2617548835) (lf 2617548835)) (lf 7084401006900703232156) (lf 69825364451415) (lf 572022031244836926))) (node (node (node (lf 73735) (lf 1106053) (lf 73735) (lf 73735)) (lf 837765199746654370) (lf 56630687948871) (lf 66528037642343)) (node (node (lf 29139004497941) (lf 16643981319) (lf 29139004497941) (lf 29139004497941)) (lf 31339638464533) (lf 6375989319) (lf 139104127639781)) (node (node (lf 981871590655615122) (lf 125355600674856) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288604825) (lf 66526426882121) (lf 1007699)) (node (node (lf 88253503491431971867082756) (lf 136352864600136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691405495) (lf 140202699612375) (lf 2089153))) (node (node (node (lf 237585) (lf 1089620) (lf 237585) (lf 237585)) (lf 8707709976289488486564) (lf 44535120453701) (lf 136904835916005)) (node (node (lf 47832446984211) (lf 12885426193) (lf 47832446984211) (lf 47832446984211)) (lf 4353683833214512447510) (lf 114912858317001) (lf 9298240007367613317292)) (node (node (lf 12684861589) (lf 128654940913716) (lf 12684861589) (lf 12684861589)) (lf 103366643761306) (lf 16711884953) (lf 66528373178424)) (node (node (lf 56628003282983) (lf 131955757547606) (lf 56628003282983) (lf 56628003282983)) (lf 9371810785588751548590) (lf 1777825) (lf 3227907))) (node (node (node (lf 385041) (lf 17046683653) (lf 385041) (lf 385041)) (lf 16040583343) (lf 8560262142083443769540) (lf 136905372803241)) (node (node (lf 7895918115861830975622) (lf 16107044881) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953558553) (lf 51132995624981) (lf 132507192090831)) (node (node (lf 14966579355) (lf 138550679928886) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 68725718605909) (lf 8255266875)) (node (node (lf 8486285992611741450374) (lf 139653278580836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12953575585) (lf 57731139018789) (lf 3211543)))) (node (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (lf 8560118005452542083208) (lf 125907840344261) (lf 15638257863)) (node (node (lf 1450129) (lf 14362001415) (lf 1450129) (lf 1450129)) (lf 3959857203) (lf 13758980293) (lf 68726792478765)) (node (node (lf 7969822190145161576584) (lf 131951596797976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719529) (lf 122610110881943) (lf 508967238280806448)) (node (node (lf 1351843) (lf 128655746220096) (lf 1351843) (lf 1351843)) (lf 35738356244535) (lf 69825364418591) (lf 17114587327))) (node (node (node (lf 1122439) (lf 10200743941) (lf 1122439) (lf 1122439)) (lf 7315267629) (lf 118210990497987) (lf 66527500754985)) (node (node (lf 86321931657363) (lf 17046683655) (lf 86321931657363) (lf 86321931657363)) (lf 270245118056103956) (lf 13893198023) (lf 139104127639725)) (node (node (lf 2214830101) (lf 136350717116456) (lf 2214830101) (lf 2214830101)) (lf 9150449853405433594008) (lf 48933972287513) (lf 8523817079)) (node (node (lf 125905424130211) (lf 14630469716) (lf 125905424130211) (lf 125905424130211)) (lf 106115691372719) (lf 140202699579599) (lf 2072817))) (node (node (node (lf 9887797121271134814212) (lf 15301640197) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449485359) (lf 3837319124235667931144) (lf 132506789404873)) (node (node (lf 84023517546408279781031942) (lf 688145) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015642742935) (lf 132505178579145) (lf 69826572574823)) (node (node (lf 4228128799) (lf 139650057355316) (lf 4228128799) (lf 4228128799)) (lf 68723839311931) (lf 52233044189211) (lf 16712016089)) (node (node (lf 88858040197222780681601030) (lf 125358956118106) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371806279240076607646) (lf 1925349) (lf 3178765))) (node (node (node (lf 1433745) (lf 10200743943) (lf 1433745) (lf 1433745)) (lf 62125695672361) (lf 8560262142083443769480) (lf 9150666052579048063144)) (node (node (lf 1253401) (lf 16912449553) (lf 1253401) (lf 1253401)) (lf 66524279136281) (lf 51132995510293) (lf 132507192058031)) (node (node (lf 8191210140627843104918) (lf 12482936890) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187741) (lf 68725718556749) (lf 68727664902204)) (node (node (lf 26940786663461) (lf 138553901154406) (lf 26940786663461) (lf 26940786663461)) (lf 7121298999747529801888) (lf 57181383196708) (lf 3277089)))) (node (node (node (node (lf 73733) (lf 3277149) (lf 73733) (lf 73733)) (lf 102816082665643) (lf 1026932878448541828) (lf 15503777959)) (node (node (lf 10134659219) (lf 15301640199) (lf 10134659219) (lf 10134659219)) (lf 3691405347) (lf 14832738501) (lf 68727060930637)) (node (node (lf 10404368998033204142098) (lf 98967321215016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297257) (lf 122060287959190) (lf 16175177961)) (node (node (lf 1351717) (lf 139650862661696) (lf 1351717) (lf 1351717)) (lf 69823350956079) (lf 17114587355) (lf 17114833137))) (node (node (node (lf 1122313) (lf 12080685108) (lf 1122313) (lf 1122313)) (lf 11611234469) (lf 127008023060679) (lf 62129454227497)) (node (node (lf 702645114753925252) (lf 11274616849) (lf 702645114753925252) (lf 702645114753925252)) (lf 103366442524836) (lf 16040714439) (lf 139104396091597)) (node (node (lf 6241361941) (lf 102266661453876) (lf 6241361941) (lf 6241361941)) (lf 4501284810151336230938) (lf 14564384969) (lf 8523800679)) (node (node (lf 125905692598437) (lf 16107044948) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309487) (lf 1827033) (lf 16712081601))) (node (node (node (lf 1286277) (lf 15704342533) (lf 1286277) (lf 1286277)) (lf 11879702699) (lf 128107132035271) (lf 128108608430249)) (node (node (lf 100615985504407) (lf 14630469649) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552431766) (lf 5839167571) (lf 69826438324327)) (node (node (lf 4228112407) (lf 12214501430) (lf 4228112407) (lf 4228112407)) (lf 68723570860077) (lf 122060556427466) (lf 8523849851)) (node (node (lf 100616656707747) (lf 136354072559706) (lf 100616656707747) (lf 100616656707747)) (lf 292768064666533936) (lf 1892547) (lf 3293453))) (node (node (node (lf 1695879) (lf 12080021511) (lf 1695879) (lf 1695879)) (lf 91882494582086001678942224) (lf 120410282221763) (lf 9150666052578913616040)) (node (node (lf 2066179465188917542920) (lf 92369177608216) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 31339638497305) (lf 414377900465750036) (lf 140203773485231)) (node (node (lf 10625473221738958618640) (lf 126456320278586) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139100906021045) (lf 16980353243) (lf 16980484285)) (node (node (lf 3837174995301750325256) (lf 138554169589866) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 13624729795) (lf 15638241445) (lf 3227943))))) (node (node (node (node (node (lf 1204357) (lf 3211569) (lf 1204357) (lf 1204357)) (node (lf 101716168335497) (lf 138555109113976) (lf 101716168335497) (lf 101716168335497)) (lf 55530236715075) (lf 1892455)) (node (node (lf 1187857) (lf 12483354682) (lf 1187857) (lf 1187857)) (lf 106114751766697) (lf 981897982156300482) (lf 1941613)) (node (node (lf 101715094462601) (lf 109961363914776) (lf 101715094462601) (lf 101715094462601)) (lf 66524816023577) (lf 52232775720983) (lf 8855513644349823500462)) (node (node (lf 12953329817) (lf 139650460008506) (lf 12953329817) (lf 12953329817)) (lf 139101174472885) (lf 16980353181) (lf 572024230805094462))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (lf 102816082649251) (lf 56630151028807) (lf 66527500755045)) (node (node (lf 29138736029715) (lf 15704580202) (lf 29138736029715) (lf 29138736029715)) (lf 31339638579221) (lf 5436465223) (lf 139104396091627)) (node (node (lf 120409073901723) (lf 11274977320) (lf 120409073901723) (lf 120409073901723)) (lf 101716973658265) (lf 48934106603593) (lf 1007735)) (node (node (lf 55528357437477) (lf 126457259802696) (lf 55528357437477) (lf 55528357437477)) (lf 69823216672815) (lf 17114587343) (lf 17114800321))) (node (node (node (lf 6198790635083801870468) (lf 12885991488) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992677) (lf 8486430125394151096454) (lf 66528037642281)) (node (node (lf 30238650343447) (lf 12215001142) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 62127843418185) (lf 8855504637150434525356)) (node (node (lf 14832345243) (lf 119858847760436) (lf 14832345243) (lf 14832345243)) (lf 105015911211163) (lf 136903762043033) (lf 7986667575)) (node (node (lf 8412526040113556504708) (lf 125358687682646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551833775) (lf 1810641) (lf 3187075))) (node (node (node (lf 1679533) (lf 16644087928) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 128107668906181) (lf 136904835899561)) (node (node (lf 118209782145171) (lf 15436226662) (lf 118209782145171) (lf 118209782145171)) (lf 31339772813337) (lf 6107586627) (lf 69826438291503)) (node (node (lf 12819112095) (lf 128655075131446) (lf 12819112095) (lf 12819112095)) (lf 68723839311917) (lf 122060489179290) (lf 8523833435)) (node (node (lf 100617059360931) (lf 131956697071716) (lf 100617059360931) (lf 100617059360931)) (lf 106115691421873) (lf 1876069) (lf 3260687)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (lf 6789194545579406164104) (lf 55531042086981) (lf 531481937547149350)) (node (node (lf 663569) (lf 13422878792) (lf 663569) (lf 663569)) (lf 8855301943827497320592) (lf 6241787981) (lf 62129722712109)) (node (node (lf 7969714099905612644488) (lf 125354526933016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107974313) (lf 4353827965996922093590) (lf 1974385)) (node (node (lf 3422871587) (lf 119859653066816) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401632412) (lf 69825364451407) (lf 4686022498755334094910))) (node (node (node (lf 188423) (lf 1187845) (lf 188423) (lf 188423)) (lf 1053937981860438178) (lf 98530627489893313900199942) (lf 62129454243913)) (node (node (lf 46731190542357) (lf 16644104312) (lf 46731190542357) (lf 46731190542357)) (lf 270246767524986916) (lf 7449862223) (lf 130307900350669)) (node (node (lf 981886983952629915) (lf 126455112319016) (lf 981886983952629915) (lf 981886983952629915)) (lf 136902151184553) (lf 48934106505241) (lf 1007667)) (node (node (lf 88255274378863047984037892) (lf 138551887888456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405487) (lf 122610245099679) (lf 16980582641))) (node (node (node (lf 368657) (lf 14362386518) (lf 368657) (lf 368657)) (lf 1433647) (lf 57729259987013) (lf 128108608659657)) (node (node (lf 47832447049751) (lf 12886089792) (lf 47832447049751) (lf 47832447049751)) (lf 4353710855362368028694) (lf 14027448521) (lf 1957999)) (node (node (lf 14832345237) (lf 131953475846196) (lf 14832345237) (lf 14832345237)) (lf 104466155389082) (lf 136903761928345) (lf 66528373047352)) (node (node (lf 56628540153895) (lf 136353804124246) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751548574) (lf 1712289) (lf 3350935))) (node (node (node (lf 647185) (lf 17046741118) (lf 647185) (lf 647185)) (lf 8781505959783715651750) (lf 7969930299079227113608) (lf 132506789159081)) (node (node (lf 7896026202252887867526) (lf 16107315312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524816023607) (lf 51133264076869) (lf 132507192090799)) (node (node (lf 12819095703) (lf 139650191573046) (lf 12819095703) (lf 12819095703)) (lf 95507501207548606221221916) (lf 51133398294557) (lf 8255135803)) (node (node (lf 8486322021408760414342) (lf 128658296356966) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12953559225) (lf 59930162274341) (lf 3277079)))) (node (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (lf 8560118009301034123400) (lf 918844288368394372) (lf 15638257831)) (node (node (lf 1712273) (lf 14362402902) (lf 1712273) (lf 1712273)) (lf 3557187619) (lf 14832738507) (lf 68727060930661)) (node (node (lf 7969822190145161560200) (lf 136349643374616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719513) (lf 119311441649815) (lf 508967238012370992)) (node (node (lf 11476983971) (lf 131954281152576) (lf 11476983971) (lf 11476983971)) (lf 69823350956091) (lf 12913148743045081579550) (lf 140203773386943))) (node (node (node (lf 1237127) (lf 10201636888) (lf 1237127) (lf 1237127)) (lf 4094009381) (lf 127007083520195) (lf 57731273269289)) (node (node (lf 99516071190675) (lf 17046757502) (lf 99516071190675) (lf 99516071190675)) (lf 270246767524872212) (lf 14966972619) (lf 139104396091621)) (node (node (lf 4093911069) (lf 138549740404776) (lf 4093911069) (lf 4093911069)) (lf 9150449853405433495704) (lf 66526426865689) (lf 8121147495)) (node (node (lf 99517413499043) (lf 15301640276) (lf 99517413499043) (lf 99517413499043)) (lf 106115691372703) (lf 140202699579551) (lf 16980517057))) (node (node (node (lf 1286289) (lf 15301910628) (lf 1286289) (lf 1286289)) (lf 4228243495) (lf 3837319128084159954952) (lf 132506789404841)) (node (node (lf 87421443301523) (lf 1187924) (lf 87421443301523) (lf 87421443301523)) (lf 104465954168998) (lf 16174948557) (lf 62129856897103)) (node (node (lf 6375612447) (lf 102266795671606) (lf 6375612447) (lf 6375612447)) (lf 33539064504365) (lf 4501428942933745877066) (lf 16712016057)) (node (node (lf 88859811084653856798556166) (lf 126458467762266) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1581121) (lf 1876163) (lf 3195149))) (node (node (node (lf 1695889) (lf 10201653272) (lf 1695889) (lf 1695889)) (lf 62126769446957) (lf 8560262142083443753096) (lf 8855486620552901755048)) (node (node (lf 18143619768341) (lf 16912621692) (lf 18143619768341) (lf 18143619768341)) (lf 35737953542185) (lf 414379549934633028) (lf 140203907735759)) (node (node (lf 1318945) (lf 117660227125306) (lf 1318945) (lf 1318945)) (lf 139101174472891) (lf 68725718556701) (lf 68727664771132)) (node (node (lf 57727649128487) (lf 139653412798566) (lf 57727649128487) (lf 57727649128487)) (lf 13356277955) (lf 59380406452260) (lf 3178789)))) (node (node (node (node (lf 172037) (lf 3318163) (lf 172037) (lf 172037)) (lf 129204361732267) (lf 1026932878649892996) (lf 131407143297191)) (node (node (lf 10403094675) (lf 15301927012) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 15906480325) (lf 68727060930605)) (node (node (lf 120407060603027) (lf 100066832859176) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297241) (lf 118761685827734) (lf 132507057660081)) (node (node (lf 29139809902627) (lf 13422461000) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956063) (lf 14967070879) (lf 2089213))) (node (node (node (lf 40134926082057) (lf 12214902838) (lf 40134926082057) (lf 40134926082057)) (lf 12684992683) (lf 118211393151171) (lf 66527500738633)) (node (node (lf 810731505810817156) (lf 11275477032) (lf 810731505810817156) (lf 810731505810817156)) (lf 103366442524820) (lf 16040845519) (lf 139104127590605)) (node (node (lf 6241624093) (lf 105565196386356) (lf 6241624093) (lf 6241624093)) (lf 4501275802401721630746) (lf 16711885015) (lf 8523800663)) (node (node (lf 125906229469349) (lf 16643981396) (lf 125906229469349) (lf 125906229469349)) (lf 105015911309471) (lf 1827025) (lf 2040001))) (node (node (node (lf 1417349) (lf 15704563818) (lf 1417349) (lf 1417349)) (lf 11879702695) (lf 114912455614601) (lf 136905372803301)) (node (node (lf 118208171548823) (lf 14630920282) (lf 118208171548823) (lf 118208171548823)) (lf 104465886920854) (lf 6107603027) (lf 61030076833839)) (node (node (lf 6375596055) (lf 117659958689846) (lf 6375596055) (lf 6375596055)) (lf 68723570860061) (lf 999920078253801626) (lf 8389615723)) (node (node (lf 127004935774371) (lf 138553095848026) (lf 127004935774371) (lf 127004935774371)) (lf 292768064666533920) (lf 1892515) (lf 3326221))) (node (node (node (lf 1433759) (lf 12080701492) (lf 1433759) (lf 1433759)) (lf 91882494649641645491191824) (lf 129207314784459) (lf 16040943819)) (node (node (lf 3246879172297385738248) (lf 98966247473176) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 66524279119913) (lf 414379549934518292) (lf 140203773452495)) (node (node (lf 106113677910169) (lf 128655343566906) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021037) (lf 14832853149) (lf 16980353213)) (node (node (lf 3837174995301750308872) (lf 139653681234026) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1630403) (lf 15906676933) (lf 3309863))))) (node (node (node (node (node (lf 1335429) (lf 3211577) (lf 1335429) (lf 1335429)) (node (lf 128105521160359) (lf 139654620758136) (lf 128105521160359) (lf 128105521160359)) (lf 55531042021443) (lf 61029942616103)) (node (node (lf 139273) (lf 12885426183) (lf 139273) (lf 139273)) (lf 132503030833321) (lf 1053955576194228418) (lf 62129722712165)) (node (node (lf 119307280507017) (lf 10201235480) (lf 119307280507017) (lf 119307280507017)) (lf 66524279021593) (lf 65426780905495) (lf 9372026984762365821102)) (node (node (lf 7084274890716363292816) (lf 109964048269376) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100905971885) (lf 1135028616763637916) (lf 572024230804963390))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (lf 129205167055019) (lf 56630687899719) (lf 57731273498697)) (node (node (lf 46730922074131) (lf 16107044871) (lf 46730922074131) (lf 46730922074131)) (lf 33538661834789) (lf 6376005711) (lf 132507057873101)) (node (node (lf 120409073868947) (lf 117659019165736) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280873) (lf 66526426882133) (lf 974931)) (node (node (lf 55528894308389) (lf 128656283091016) (lf 55528894308389) (lf 55528894308389)) (lf 69823216672799) (lf 17114587295) (lf 2089201))) (node (node (node (lf 7379382255801213173892) (lf 13422862408) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218149) (lf 8486466157489704943750) (lf 62129453998121)) (node (node (lf 47830836387863) (lf 12482723857) (lf 47830836387863) (lf 47830836387863)) (lf 4353710855362368127014) (lf 12396576851988690042896) (lf 9298240007368015970476)) (node (node (lf 10805813397) (lf 125356405981236) (lf 10805813397) (lf 10805813397)) (lf 104466222637226) (lf 16711885001) (lf 2039929)) (node (node (lf 1368103) (lf 126458199326806) (lf 1368103) (lf 1368103)) (lf 140200551833759) (lf 1810593) (lf 3195139))) (node (node (node (lf 918828892453732484) (lf 16912449541) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226791) (lf 128106595131529) (lf 128108474212521)) (node (node (lf 118209782210711) (lf 15704342545) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136309) (lf 6107586579) (lf 132507192090855)) (node (node (lf 10671579287) (lf 131953610063926) (lf 10671579287) (lf 10671579287)) (lf 68723839311901) (lf 1810525) (lf 8523833403)) (node (node (lf 127005875298467) (lf 136354743648356) (lf 127005875298467) (lf 127005875298467)) (lf 12953575613) (lf 59930430971973) (lf 3293455)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (lf 8560118009301034123428) (lf 112713432342723) (lf 4353927054535982366758)) (node (node (lf 1187977) (lf 688135) (lf 1187977) (lf 1187977)) (lf 8855301943827363070096) (lf 7315529805) (lf 68726792478821)) (node (node (lf 7969822190145161576596) (lf 126454038577176) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107974297) (lf 4353854987594686316566) (lf 508967238281003088)) (node (node (lf 11208532131) (lf 125357211287616) (lf 11208532131) (lf 11208532131)) (lf 9298023808193998979228) (lf 69825364451359) (lf 17114718431))) (node (node (node (lf 319495) (lf 1089553) (lf 319495) (lf 319495)) (lf 1053944578930204834) (lf 98531217785703672605851654) (lf 62129454243881)) (node (node (lf 46732801155093) (lf 16912449543) (lf 46732801155093) (lf 46732801155093)) (lf 270246767524986900) (lf 14027448519) (lf 130307900350637)) (node (node (lf 1286173) (lf 128654135607336) (lf 1286173) (lf 1286173)) (lf 136902151184537) (lf 66526426882073) (lf 679987)) (node (node (lf 95119098552483) (lf 139651399532616) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405471) (lf 140202699612367) (lf 2072825))) (node (node (node (lf 630801) (lf 14630469637) (lf 630801) (lf 630801)) (lf 3288719399) (lf 48933703852103) (lf 128108608659625)) (node (node (lf 84022336846697872777953286) (lf 13422362641) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015777091751) (lf 132505178595529) (lf 62129856929895)) (node (node (lf 14832607389) (lf 136351522422836) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 1117012018962432152) (lf 545000433077911608)) (node (node (lf 56628540137507) (lf 138552827412566) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588751483038) (lf 999920078052524192) (lf 3178761))) (node (node (node (lf 9961593105864873607174) (lf 1187847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 8560226109437932765320) (lf 136904835670185)) (node (node (lf 7896026205551489900678) (lf 16643981329) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 31339772715033) (lf 51133264076821) (lf 140203907735783)) (node (node (lf 14966579351) (lf 105565599039546) (lf 14966579351) (lf 14966579351)) (lf 106115557187765) (lf 68725718605901) (lf 2072701)) (node (node (lf 8486322024707295297670) (lf 131956831289446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12953559217) (lf 59380608049220) (lf 3195163)))) (node (node (node (node (lf 873787397950718084) (lf 3178841) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034107016) (lf 8412634141899923931268) (lf 16040911047)) (node (node (lf 1812111379) (lf 14630469639) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 15906480331) (lf 62129722662989)) (node (node (lf 1269787) (lf 138548666662936) (lf 1269787) (lf 1269787)) (lf 136902151184567) (lf 122609976533143) (lf 508966138500743216)) (node (node (lf 1368227) (lf 136352327729216) (lf 1368227) (lf 1368227)) (lf 35738356211743) (lf 14967070935) (lf 140203706269886))) (node (node (node (lf 1368199) (lf 11274616837) (lf 1368199) (lf 1368199)) (lf 7315234853) (lf 118211393167559) (lf 66528037642341)) (node (node (lf 99516339626131) (lf 10200743953) (lf 99516339626131) (lf 99516339626131)) (lf 103916265447573) (lf 16040714443) (lf 132507057823949)) (node (node (lf 6241394717) (lf 139649252048936) (lf 6241394717) (lf 6241394717)) (lf 9150449853405299277976) (lf 66526426767385) (lf 8121147479)) (node (node (lf 125906229436579) (lf 15435874388) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117047) (lf 9371950412022486253726) (lf 2072769))) (node (node (node (lf 1417361) (lf 15435874309) (lf 1417361) (lf 1417361)) (lf 7449468967) (lf 128106595147973) (lf 136904835915977)) (node (node (lf 100615582834835) (lf 14362001425) (lf 100615582834835) (lf 100615582834835)) (lf 104465954168982) (lf 16174948553) (lf 69826572574799)) (node (node (lf 4228112411) (lf 105565330604086) (lf 4228112411) (lf 4228112411)) (lf 33539064504349) (lf 4501419935184131276826) (lf 16711884985)) (node (node (lf 88859811120685952352403462) (lf 128657491050586) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356260921) (lf 1876131) (lf 3244301))) (node (node (node (lf 1302663) (lf 11274616839) (lf 1302663) (lf 1302663)) (lf 62126769446953) (lf 58829979607107) (lf 9150634525732254580904)) (node (node (lf 48930482233367) (lf 17046683665) (lf 48930482233367) (lf 48930482233367)) (lf 35737953542169) (lf 414379549934632980) (lf 140203773485287)) (node (node (lf 35736342749209) (lf 119859250413626) (lf 35736342749209) (lf 35736342749209)) (lf 103916399665325) (lf 12839352759550854397980) (lf 563017030879117372)) (node (node (lf 3837174995301750325284) (lf 131957099724906) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 13624713411) (lf 15906709733) (lf 3227941)))) (node (node (node (node (lf 303109) (lf 3342687) (lf 303109) (lf 303109)) (lf 102815948431523) (lf 1630279) (lf 1071984270166769830)) (node (node (lf 10403111059) (lf 15435874311) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 15906611405) (lf 68726792429645)) (node (node (lf 120409073885339) (lf 102265856147496) (lf 120409073885339) (lf 120409073885339)) (lf 106115288703145) (lf 999917878962077846) (lf 16175145169)) (node (node (lf 55528088969251) (lf 117661166649416) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705591) (lf 14967038159) (lf 17114833089))) (node (node (node (lf 79791760533807327459983364) (lf 12482723845) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906218155) (lf 127008023044291) (lf 66527500738601)) (node (node (lf 810733704834072708) (lf 12080021521) (lf 810733704834072708) (lf 810733704834072708)) (lf 101167217803412) (lf 8781650092566125297862) (lf 139104127590573)) (node (node (lf 10805813403) (lf 109963242962996) (lf 10805813403) (lf 10805813403)) (lf 105016045559979) (lf 14564384921) (lf 8523800631)) (node (node (lf 125906229502117) (lf 16912449620) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866551) (lf 14966988961) (lf 1974465))) (node (node (node (lf 1679493) (lf 16107044869) (lf 1679493) (lf 1679493)) (lf 12819243183) (lf 128107668906183) (lf 132506789388489)) (node (node (lf 118209782161559) (lf 15301640209) (lf 118209782161559) (lf 118209782161559)) (lf 1515577) (lf 5704933443) (lf 69826438324303)) (node (node (lf 6375858207) (lf 119858981978166) (lf 6375858207) (lf 6375858207)) (lf 35738221977645) (lf 122060556427418) (lf 8389615707)) (node (node (lf 100617059377319) (lf 139652607492186) (lf 100617059377319) (lf 100617059377319)) (lf 292768064398032928) (lf 1925315) (lf 3162383))) (node (node (node (lf 1695903) (lf 12214255623) (lf 1695903) (lf 1695903)) (lf 91882494649641645356941328) (lf 120410416439491) (lf 16040943787)) (node (node (lf 3246879176145877762056) (lf 100065759117336) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 66524279119897) (lf 1761367) (lf 140203773452463)) (node (node (lf 10805829785) (lf 131953878499386) (lf 10805829785) (lf 10805829785)) (lf 139100906021021) (lf 139103053766861) (lf 139104060407996)) (node (node (lf 92919941079177) (lf 136355548954736) (lf 92919941079177) (lf 92919941079177)) (lf 1663171) (lf 130307766132901) (lf 3195179))))) (node (node (node (node (node (lf 1597573) (lf 3277117) (lf 1597573) (lf 1597573)) (node (lf 128104984289445) (lf 139654889193596) (lf 128104984289445) (lf 128104984289445)) (lf 46734412161093) (lf 531485236149411910)) (node (node (lf 270353) (lf 12886007872) (lf 270353) (lf 270353)) (lf 132504104607913) (lf 1679437) (lf 68727060930667)) (node (node (lf 119307280490633) (lf 117657945423896) (lf 119307280490633) (lf 119307280490633)) (lf 94300641436780481776779288) (lf 4353854988144777773126) (lf 9372026984762097385646)) (node (node (lf 1335331) (lf 12885590080) (lf 1335331) (lf 1335331)) (lf 139100905971869) (lf 1826911) (lf 572024230268092478))) (node (node (node (lf 1613957) (lf 1089543) (lf 1613957) (lf 1613957)) (lf 129205167022243) (lf 56630687883331) (lf 57731273498665)) (node (node (lf 46732801122323) (lf 16107233392) (lf 46732801122323) (lf 46732801122323)) (lf 29140480991253) (lf 7449747535) (lf 132507057873069)) (node (node (lf 837756402579759250) (lf 119858042454056) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280857) (lf 48934106603545) (lf 974899)) (node (node (lf 55528894341157) (lf 131954818023496) (lf 55528894341157) (lf 55528894341157)) (lf 96111964126363120197550110) (lf 122610245099727) (lf 17114734785))) (node (node (node (lf 7379454313395251101828) (lf 688133) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906349229) (lf 1646665) (lf 66527500509225)) (node (node (lf 47832447000599) (lf 12483436602) (lf 47832447000599) (lf 47832447000599)) (lf 4353710855362368126998) (lf 12396716465226540220432) (lf 9298226494919463764140)) (node (node (lf 12684894365) (lf 126455917625396) (lf 12684894365) (lf 12684894365)) (lf 104466222637210) (lf 14564270233) (lf 66528373178456)) (node (node (lf 56627600613411) (lf 128657222615126) (lf 56627600613411) (lf 56627600613411)) (lf 7084410014100092207262) (lf 1777873) (lf 3219847))) (node (node (node (lf 253969) (lf 16912523388) (lf 253969) (lf 253969)) (lf 16040452263) (lf 128107132035209) (lf 136905372803273)) (node (node (lf 6715326495144419672198) (lf 15704662122) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558569) (lf 48933972369429) (lf 140203907735787)) (node (node (lf 12819095707) (lf 136351656640566) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 51133398294605) (lf 8255266907)) (node (node (lf 127005875364007) (lf 138553766936676) (lf 127005875364007) (lf 127005875364007)) (lf 12953575609) (lf 59930430971941) (lf 3326223)))) (node (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (lf 8560081976655523119240) (lf 125907571876035) (lf 531485236082032678)) (node (node (lf 1319057) (lf 1106004) (lf 1319057) (lf 1319057)) (lf 3691421747) (lf 7315628109) (lf 68726792478797)) (node (node (lf 7969822186296669536392) (lf 128653061865496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297269) (lf 122610110881991) (lf 508967238281003056)) (node (node (lf 11476967587) (lf 126456722931776) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 69825364418639) (lf 17114718399))) (node (node (node (lf 581639) (lf 1187973) (lf 581639) (lf 581639)) (lf 3288703013) (lf 113812943986883) (lf 66527500755017)) (node (node (lf 46732801187861) (lf 16912539772) (lf 46732801187861) (lf 46732801187861)) (lf 252230719546621972) (lf 14966989007) (lf 139104127639757)) (node (node (lf 6241361947) (lf 131952670539816) (lf 6241361947) (lf 6241361947)) (lf 136901614182553) (lf 66526426865737) (lf 67078128812082)) (node (node (lf 99517145063587) (lf 14362001492) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117051) (lf 140202699612319) (lf 16980582593))) (node (node (node (lf 630813) (lf 14630821978) (lf 630813) (lf 630813)) (lf 4228259887) (lf 3837319128084159971396) (lf 136905372803303)) (node (node (lf 84023517438318590189256710) (lf 13422960712) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015777091735) (lf 14027432137) (lf 69826572574827)) (node (node (lf 1302559) (lf 138550545711156) (lf 1302559) (lf 1302559)) (lf 35738222026805) (lf 1794139) (lf 66527433523256)) (node (node (lf 56628540203047) (lf 139652339056726) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588483047582) (lf 1892581) (lf 3211529))) (node (node (node (lf 1302673) (lf 1187975) (lf 1302673) (lf 1302673)) (lf 62126769446959) (lf 8560262138234951729288) (lf 9150666052579048063176)) (node (node (lf 7896026205551422750854) (lf 16644186232) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279136297) (lf 48933972254741) (lf 132507192058063)) (node (node (lf 14966841503) (lf 109963645616186) (lf 14966841503) (lf 14966841503)) (lf 106115557187757) (lf 68725718605853) (lf 68727664902236)) (node (node (lf 1384489) (lf 136354877866086) (lf 1384489) (lf 1384489)) (lf 12953559201) (lf 59380608049188) (lf 3277083)))) (node (node (node (node (lf 1089541) (lf 3277145) (lf 1089541) (lf 1089541)) (lf 10994736874783114616866) (lf 1026930679425286276) (lf 16040911015)) (node (node (lf 3422773267) (lf 14630838362) (lf 3422773267) (lf 3422773267)) (lf 3959873587) (lf 14027432133) (lf 62129722662957)) (node (node (lf 10404224882845128286226) (lf 139648178307096) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107875993) (lf 122060287959238) (lf 16175194345)) (node (node (lf 1400995) (lf 138551351017536) (lf 1400995) (lf 1400995)) (lf 69823350956087) (lf 14967070927) (lf 17114833145))) (node (node (node (lf 1630343) (lf 11275378728) (lf 1630343) (lf 1630343)) (lf 11879686315) (lf 127007486189767) (lf 62129454227529)) (node (node (lf 99516339658901) (lf 10201735192) (lf 99516339658901) (lf 99516339658901)) (lf 103915996881045) (lf 14966972615) (lf 132507057823917)) (node (node (lf 4093878293) (lf 100067638165556) (lf 4093878293) (lf 4093878293)) (lf 1531963) (lf 12691760790363645214744) (lf 8121147447)) (node (node (lf 99517413531813) (lf 15704342612) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117039) (lf 1827037) (lf 2040049))) (node (node (node (lf 1679505) (lf 15436128358) (lf 1679505) (lf 1679505)) (lf 7449600047) (lf 110514274869385) (lf 136904835915945)) (node (node (lf 118207768879251) (lf 14362484822) (lf 118207768879251) (lf 118207768879251)) (lf 101167352037526) (lf 8855378520966094717072) (lf 69826572574767)) (node (node (lf 6375596059) (lf 109963377180726) (lf 6375596059) (lf 6375596059)) (lf 68723570860085) (lf 122610245001371) (lf 136904768684216)) (node (node (lf 96218610196643) (lf 131956025983066) (lf 96218610196643) (lf 96218610196643)) (lf 35738356162593) (lf 1925351) (lf 3260685))) (node (node (node (lf 1433735) (lf 11275395112) (lf 1433735) (lf 1433735)) (lf 91880723694654925561987088) (lf 120410416455883) (lf 9150666052579047833768)) (node (node (lf 48930482233365) (lf 17046839422) (lf 48930482233365) (lf 48930482233365)) (lf 66524816023605) (lf 396363501956268052) (lf 140203773485263)) (node (node (lf 35736342732825) (lf 125356808634426) (lf 35736342732825) (lf 35736342732825)) (lf 103916399665309) (lf 14832853197) (lf 68726725247036)) (node (node (lf 3837138962656239321096) (lf 136355146301546) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 1614019) (lf 15638241477) (lf 3162407)))) (node (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (lf 129204227498147) (lf 47833655337027) (lf 1908841)) (node (node (lf 84672462880915) (lf 15436144742) (lf 84672462880915) (lf 84672462880915)) (lf 1482805) (lf 8707854109071898132676) (lf 68726792429613)) (node (node (lf 102815008776339) (lf 105564391079976) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703129) (lf 122060220711062) (lf 16175145137)) (node (node (lf 55528894275619) (lf 119860189937736) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705583) (lf 17114587351) (lf 17114800369))) (node (node (node (lf 79791760605864921497911300) (lf 12483338298) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879686309) (lf 127008023109831) (lf 57731139051561)) (node (node (lf 810733705035423876) (lf 12080783412) (lf 810733705035423876) (lf 810733705035423876)) (lf 103366241058964) (lf 1712209) (lf 9298240007368016167116)) (node (node (lf 10537361557) (lf 12080283700) (lf 10537361557) (lf 10537361557)) (lf 105016045559963) (lf 136903762043081) (lf 7986798679)) (node (node (lf 6641602578041397330052) (lf 17046683732) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866543) (lf 1826977) (lf 1144052860462170304))) (node (node (node (lf 1417373) (lf 16107217008) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 128106595147913) (lf 132506789388457)) (node (node (lf 100615985488019) (lf 15302008932) (lf 100615985488019) (lf 100615985488019)) (lf 35737953558581) (lf 5704933395) (lf 69826438324271)) (node (node (lf 10805829787) (lf 125356540198966) (lf 10805829787) (lf 10805829787)) (lf 35738221977629) (lf 999920078253801626) (lf 8389615675)) (node (node (lf 127005338443943) (lf 126459138850916) (lf 127005338443943) (lf 127005338443943)) (lf 292766964886405152) (lf 1925283) (lf 3211535))) (node (node (node (lf 1695919) (lf 12214919222) (lf 1695919) (lf 1695919)) (lf 106114751783081) (lf 129207314800843) (lf 15772246187)) (node (node (lf 88520954929301) (lf 102264782405656) (lf 88520954929301) (lf 88520954929301)) (lf 35737953443865) (lf 52232775721043) (lf 9372026984762366017742)) (node (node (lf 106113677893785) (lf 136351925076026) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138605) (lf 139103053766813) (lf 2089087)) (node (node (lf 128104447402149) (lf 138554572243056) (lf 128104447402149) (lf 128104447402149)) (lf 1613893) (lf 128108474179749) (lf 3309867))))))
set_option maxRecDepth 524288 in
private def p2476684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2db60cc82bc96cb21b43aa88ee96c3148407d803b169120ae43687bb11dd114e14b82c6883f0244046820b042a071430f86690cae23ac52988e2810721b4477819911ce0244046882b0106232c20f88bf034a22ec19587510429107e190841f11ae2d8415c8383166623ca20fc73b0f4623da041c82b10da23bc0cc88e716ca23ac342841f08a622ec0418b498a8a233a282c30f0571114e5a488c30e86235c5b085ec883f107c46780831176195c471873f16d9020e0d1819d0105107e29f865511ae1cfc47140838a4214ec2a488d711a622dc204803b08a2114c20f85050986020c17f80fa96cb21b447785e316ca2db629d88d6969302440468319042920ae43688ef0332178c048808d0c3e20ac4758b6511ae14fc467863f0c4a22ec471821516b60c6447b873d118520ae30f8091011a18e431b88bb119e085429f83191056235a57cc7330c461d1a436c5211692232c0cc8091011a21b45b688e30c461d3416e8303060222dc45d820b0a7a151c0e288d715f2233a5b6cb6d0e9a0b74175830116e6230a5b6c091011a187c31e8b6d117521b62f187310e6623dc4718b750e9e187c31a886c96eb1cdc461873311c60b741808b7391762dbe048808d03c2082a5b5c6d90c112d260cc8b4911ae2dbc45d81a50c7a2dac45f87310e6e23dc4618a9301ba22dc5b8c3050e9d2dbe048808d16de1ccc39b88e311860784188820a96df024404687470c3e2db610a82dd0e952d26048808d0e6a2dac45d87470c3e2d2410a4b6b8c7a1d1a5b3c75b16cd107e201841f08a12da61c882c696cf1a343b8486d96b623aa415c7431185020e436882b010602940558a4e96cb1cec39f88f711c6193c5ad4b63869a0ae25b0c53f119e10244694b5f8d0a18d42f647c5904a1f123efc7df00d92d7620e850a96b7024c048805700aa1bb43cc86c70e412d6614782c696af1d8436c839714f12d561a783da96a71ccc3a64b51838a18223e8c7d100a12d3e39088ea969b0d343b94b4b86ae1dca5a4c2dd154d2d1e10981e111852d1626c80ad09e92d0e31d8b3696831e9447547c386061d2a3e0c7c30f812cfe2128506967b0d843b94b3b815a0ab259cc75b0d0e1dba531ca63119d2cde20485ec966b1c9c05681a505f20aba599c68d0bd92cc61fa849108312cbe1888b2d83c2084a595c31105a52ca64f2870b0c6e282c21c89a8964f12642094b258932106252bca57164a248431c89a0964b191431b892894af295c4f14b23908a18cc31f8b2190ae173c4294a57934e18fc497457f8afe295a58fc3290306044258ec3010e912c6e2948ace963314a45534b1783ae084258ac1d905ad2c4e317874696231d943c24b0f8b3a10d428e4b0d8a421d3a585c5bf02212c2639a8748960f191c3a74b058c7a1d22581c3970f052c06321874895ff1b445784afd8a861d5a57dc39705892bde39e8af695f310943054af7872e1e12404c17302210e9e03683a70fc6207c4044af587261e12579c7350c522bc6212860695df0bf43a54aed8e621d2a253c4a5094d20761b682b88fcf20743e5c06d0f961f9a575c29115152ba61c7878495cf04942b14ad98e722b62572c30f0ead2b8e1bc877c95c304941a54adf8d6a019256ec6310e912b6e398878495b31b843c04ad78e621d22420c7bb10812b56368878095a709941e64ad186c20f6a567c7350e8d2a4e1da8a92959b1b443034acb87520b52564c3bd068d2b1e13a81fa958b1b8c3c14ac384ca0202560c41d0c0d129e2538780957f161c3c04abd8a72146255dc5950a312ae636887828c1f1b643074ab7852e0b1255ac66d15112ace39b874a956305bc1e74aaf8f0a12ac3c14aad8b6202023f6c8250fd92aae36a878095530de41a34aa78e6a1d2a552c5890f092a8e00f801b1543136427b4a9f861e0b5254ec3510ee52a6e2d3847f0ac51af635e8064953310f428f4a97875e28f254ac5870a312a4e18482d4952306ec15c4a8f850e084a3c5c5870f152a3618582d69517007400d82ae95130c943ab4a878b52147a211c4230c0d1fe641087f8950b1bb430e480f9042203a541c4db09ed2a0618782d694ff0a441ab82aa94fb10242f84a7b89b61cba53ac4b914e929e6398878294ef1a3451b4a7584d20202539c5db002929c624a823d00c929be0e5860894db07340e78a3194620002535c3c10b661e52534c0a1055d299e1a3816f0ab92996092855c94c71024530c6370bd9297e06382c694bb072c1624a5b818e142252cc2eb1445293600081a71499295e2be806494ab0df452147df8fbe1f4e02887c78f8e1f4a529c6cd0c111f063e0800094a317742ef8014949f0004526c0510f82208c3e84a4b8c6a17ba523ca470fb929261758a1e948f208c4084a458a421d1a521c6b10d5e0192520c47f147f16b42ac4a3d86da0d1a51dc73d073a1e0a51cc693146f0d843b84a358872145a519c73f0c0d28c603687c5104a1f7a517c7df00d928ae08a8a2a945b0bac3a44a2b8142027a514c2970e5d289e39b87470e9618a41758992944b037428d4a238c5228863998748943f18d43a44a1d8c521d1a50dc9470c52252a50cc2f712a9285e4aa8a158602246a509c9b50c5226e2508c2dd0572283e506895505ee24da506c2e505d624ea505ca0913ca27bc31089fc941328244ef862913c52826311863513d9) (q (ReplayFast.packedGroup 6 0xdb41f846c18d6e2b7a35fc6bf00c61b0262dc7390da2182262cc1e105a5315e31c8b8a98ab0a5c1ce833898a728ec3c18c5187262552627cc4f0e7a1d0c4e74c4f92b61cec4b54c4d8e6a1cdc4ad4c4b93e61cec4e24c4983ca0b6a1e5c06100be1b0a1e4c3cb00f60f22623c3a5188b16443c24c43818e14ac2854c418e561e0a61fc441095a12e43904a75877629d261ec263045516062c0858300c930ee0308063071130e60b783cc976f1ccc5db4c37857a0ae40a480b8986b0ecc619c0d905a930c64bd8351132130be14b8391058930b63a08a5c9857102401d8450958700d45614c298e821cba613c65b0c013096148828f12a5308e0b5851e8fbb208c3ee4c2187ea12125adcb5b156623bc3bd8c1f8e6a30764698bf18a4a1d1a5adc8e317e223dc46f8ab311de187c31a88eb0bae2d6a5f8c8e317ea23cc55988ef11be1dec39a85650eb2234c29287470c3e18d45f888ea819b01b406687e3103e1faa60dc29105553066060850a982f0ef416d4c158e7e141a559c0530af22aca609c28f14bd30163ad8c0498231d643b74bcf8126023420e8425179d303e31085ec956723cc3bd8c0f09fa024c046886f00e615942e087a10f6e23dc47587591822233c559866108e611c420784449823303c47188f711d61dec39f84250c562b32607c5d70f6e239c5fa88f311d63036343875b181715943b74c098eca28ea3bdc0530af21dea602c68d0edd2e6633f85628ef71dec4778b99118623cc3db87a10f7623dc46587590e7a0e5c3c18ba111d52e6646b877b11de16dc2b2853b0a32145c3d087bb01c62e6447b88cb11e620bc4378c03117e0c3c15e875714e629441fd85f903221782601c75916792ece3138bb095672efc46f477b91ae2fd455988d3180623dc398877b11d616dc2e087bd0a32232c06e8c049567230c2db8c091766234c2e085170872233c2978ab29767230c6048c0311ee1dec4758bb3072e2f8a604c77b11d60bac5f1c7bd11952ece5d980c1118616dc28c852115652ece60188f711e61dec47585b700e201bc2b28c0911960f3c2e085190a2e1cc446182eb153a231c3ac8773167a0d3445f8be30596238c048808d10de01cc0e281cb11760c8c109866b176530263bd87bd11d5301e57c88e2980b2e6c45b4c038ef62d02436c011013a21b2600c7610f052ffe33f834897fb19fc1a54bfb8376082a3bdc5c10ef52fe6008843d01ce147a5c8c7330e8d2dbe3498b368ef716dc3bd8b910a32037445b8b6f11c61ccc4698b9d8a661d1a5b7cb910b6e146406e88b701c6145c3bd882f10de10e421e88cf002a14d43a782dd173a0c1445f88bb035e2dba5c8c77b0b6e230c39b8b9111c6145c21c8be5119d2fde29788d29723230c5c887370ef616dc28b8bf711ee1d2417587a911952fde46186d1083a1cdc048808d105e21bc3a3874905ba0bbc17882e511a622ec45b88bf0a5e035c4678431002a06bc10581c50c192e4639b877b011e02343a482dd05e22e425fac57900a52f8e037886f175f039c5a3c09d068d1dee3208baf119d014e2db805300ae236c2e088d30b0a1ec43cd87ad0f6a1dec47588f711de232c3b18731168e235c5f18ba10f052fce310873915992fc63b7809301221a0c34687210dca239a5f7c6cb0f052fb61c782d297d714d43a74be98f4223da5f3c7b111d52ebe049808d0c3e18a45d78470968f024404685250e8e1d2c30f86290c860b7417588e3168e22ea5f2cbdd11a52f8e1c7806f00a60e4c46383470252027428c4be18e722dfa5efc64117bb14bc3a34bdb87261e0a3f0c7e100d92f66320874697af1b643c04bd5873a1e125e9c38f058d2db61828b6d11752f365e688e297a30044092886c979f11ac4674bcd8b9e237a5e5c1990bdd2f2634988de978f1d743b94bc58d261dda5a5c75f16952f0e1758ab2953b1d7c54e4bc18a5a2a9a5dfc6930edd2ef618d811097771b343034bb9851e0aaa0fac1cb03e92ede3118748976b06942f74bb387f6110a5d8c1a50be119f633e834a96ff1d845bf4baf8872238a5d6c093011a10e432a853f08e12eae29f875697530a3c3974ba7834a0aaa5d2c27507b12e8e06e831302212e76047808d05ba0bf45ce4ba18da21b3c47185d711cd2e7e299874c973b22dc06e8110973714cc3e14b9980a620bc06e80e301712cfe39f8b3e972f003c00885e0972b1cfc26c8b3e94e721bc41785d914e52e4e047808d05ba0c0c5c8c111116d2e3e57c88de94b71d0c52d4b8d84ea07e25a2c52716892e2e13a870e971310242794b878d961c825c2c68d0bdd2de604188e70bde1a145bc88ea970713642794b8186322cb25bac54516e92dfe367878096eb14845ba4b7d8d0a17ba5bcc0830bde2de44734b7b86320b5a5bcc68d0f5623ca5b9c4d909e92db6048808d05ba0bc45a34b658c6a1d3a5b0c4d90e5d21b624285629057109420fc6d90c0d020e473819910da23bc041882b11962d9420f88bb034a22fc5b682bd057202841bc853b11e6235c3ad8b73116e0bfc5b080c1018e230c16a838f077a23dc3c186cf16ef1edc4754b738a422dda5b6c199083e22ec0d288bf0a422db4050853b11ae2dcc45b8b778a962dd646988cf09b2102427b4b73919622ec5b680a10a76235c0cc807100de015402982ff16c2030406382b911860e2c16a87970799) (ReplayFast.packedGroup 6 0xc6018801480f301e400a403380660052028c80b00a101b640d806c8faf207c3eb47c9903e1f22000c82100011f9641087f48fc720943fe47db90461fda036c7e500d91f5e3f1806c80a31f6c02847d58faa01423e4c7d700a100063e48000997b1d043064cbb8c4a2cda536c02d14d930fe01b8c3e98831c9c6204cb98c562dba5cfc2fd173d2fe60068bf894ef1d6c53b4c478e7a311a621c74318852bce3668af298b7188462d4a75806e29d261ac313186913163138bb4819f00ac067427b811209ea13cc08904f109f6044827c82f3021c0bc4277811209da0d4c01d035106ae00e81aa81a300ac06841d3805a074a0e8c02d03a1075601681d4885700bc215442d805e10b201ec08b0989006600c803c898f022c263403f803200fa65bc759146d2b7e11c8ade996b0c8440e4cb1812232c262ec31d18b92c9e0138b26964b009c5924445806e1112220c0370881110e01b8442882f009c20b40478062011a26bc09309ad02ee01180ba8173008c05c40bd804602f2144c09105110a36048828c830b023c0c240438062010a022c0310089039e01980e681d300cc07440ed806603b2075c03301d503be01980ee8827009c20940bf804602fa145c091051507ae01a81ea83db00d40f641e9806a07a220cc0270831105601384148837009c20d41c3804a070a0e0c025038106fe01281be975f008c5d74c2189223082598c027166132ce331875696bb0b2c16381c50e5a2d7430e4cb1846e0a2a657c063071932b60208110995718d43a34ca9899211aa653c38f0f053276212858909c23052556c38f193508063de89b904021eec4dd83af137e0e3c3da89bd0eb229e410083af137e2ab43de8c9c994b01042384ca388fe12f264ec9b5193a26ec10083af137e0e3c4dc86d10f6a327c4de4ca1871e327e3ac8a78993b26d410083a912b20ebc4df873d071e1ee43d789b9137a1b4464dc7590f05326621c853908d1325e29c8516992b01040894c918b121e02100c7bd19221eec4dd8201137218d42e789b2992716244d84c918f7626ec10087bd1425321e2088600990305a41a34c7989c226ba634c6a50d4e0192566c22106891f763ee806c847b08f41154201840231a2528c25704aa0b12100c20112b21eec4dd873714a2266c5668329063a241449f853515dd02a60548c7386d20ab2566c20112b21eec4dd873714a2266c5668c90827304e41564acd99261eec4dd820112b21cdc566869318f226ca566c7a9137e31cc1008c870eb2223c6408acc99271ed44de47d980a2206c3ec4c9198da26ba63ccc5d18f1323e0a585cc959b0fc42df85c903062b3428c4c738da21b3c63989b4991b1d6c645c6870ee1322620e8516990f09b43874c858d261c32641c7590ee11f163e2800094a308044ac8a51065626ec39b8c7185ba1d223e3c27700a21f1c4014c6b8d0a26da5d7c09b027e02f256fc18f0385294656f820112b229443a184fd0f762eba633c19306892ebe63889ba968f01042394adf8402256456f8c5d127e29443a187bb175d2b7e56f83ed111e294427e8201168e03bc0b28a3d127e03ac63389590e8631ac5d74c81869a1dc2635c54b0ead2b7e63489b30402256452887430f7626ec635820112b229443a1818315bd319e100895914a21d0c32c866d0cd626d44dc8c670f5226fa633c9bb09fa319a63fc25f06952ab63678c7294a326bc52889b5087219641008959155a2eac4dd8737148a146a639c5d7136d2ab6556827f135e29444da8659087208044ac8c8313761cdc640888f11a6150402080db08e202042578516955b26bc52889b50cb208044ac888f11a62ab44df873d18fe24145d58c72990719645d54c7f8cb210e42a08041042611c40ef851b0a2e036c2578080955b26bc52889b50402256444788d30f4626ec39b8c810cb210e42a080410426077c556878d0a2d31ee3a081cd0c1131d6341860094a32944482820112b21d0463a8c7398fe26ea523ca4700d92ab65358aad0f2929465288c7298ef19b43ab4a51840225643a089af14a2199462e893f17562ebe63b89ba94a308044ac8c7513761d045288c80959b05841f78bae94a326cc4d7888f1092150402080d714a226e4143866b042a084c0cc818d002a10c423783ff0be129464d98c7b137e26bc06b8a51040225643a085411599294644788490ec229444db4c7b98ea31ec4dd4c81920a31fe178874898f7080463d895898fb16a43ca4c7b8f4e26e43ce89bd0d261d042f78199103a31e649f8c7785ca1d2256fcadf143d31d65c889ae959b1b443c085870a2e10745664c738082060c2a3811098e31d1c4dd89af0a4214b44828c6f80822c7a589c529162531b6294874698d72414296874698d31ef44dc4c678e8e1b444d787b5137a1d6456685010f01080610087bb13753196349877098c71a4c3874b918cda2eaa100c31105a607640ee8acb111e234c4248b910a42318c4d785290a5a266c48280d5008230d40c180150226020421784cb08e208041f8836d06e202f2631c521111e234c42480e501c6020400a843b0b3a145a630c43b0a2d317e27089b097230c4416981e1136a1ccc0ec81dd1596223c46988491722187c50986230c5e26cc4cd8c5f127e2bbc48280d5008230d400a8081085e103c266846c98bf0c4462ec1bb10392b7e16e82e5127e))) (q (ReplayFast.packedGroup 6 0x1e0436a8a7f8eca2d2c1ac87e38ae615c4683419b8eca1e140cd8b011ac226ea0cdc7e31b2a066a3f1cb011151066e3b287810daa2dfc1cf83a114fe066c1a9829106ae0ab46b28b01137634bc3f14d95960223b268ec9fd1b2a27244dc82fb06ae1d9414882ad1ae6028448881831a3a2f544b24d1d862634726d5c2fb1b47191c56b4d299a52368c3d689329b530bd459d4da7922235cc4dc4d9b8eca366a3f3c39d1571164e3f385929b4734a46d187ad13fe342c4cb4da587f212c42204da38f7634a26cfc1a516f934a63b28d29125e367c48f83931b431e0c36786d1125a175c4954d9f9a521ed44994d9d8b4216743f64d9b945e35946c14d998116022438946bd8eca0e7c6c146bb8d761af26cbcb7f13ed2e8e0c1853d174536564dc852519ed364e02888129b1f344c4aa4d8d8ace13ca57acd911b1e2bd26c3c3931b192bd63b28af5132534a66c38d291b230bec17989949a5334a46c7cd8f0eca1e0c36786d1160227dc2eb89ee9b1f0e4c6b489949b1b0d3c5d24d2993fa0bec3a489fd05f6264c1a78d2913c618c42e789ec9b1714944dc4d89815a13da51ac5391469361e3da8a031ad227fa6c2c64f0ead360e36b878286b30d6434dc69b0ee13606406893a9aff15046894d7d87ea124420a4d7b99f61d226bcc425089d35de26d84f29aeb2d2c2a8c2910aa20ce23ffc357052235ca3ecc54b113d05563ec87ff06ae0a440aa4d7385f22cea10bcaab1a0d055653f8155042d0cee00d801d0561085e19d819b042d20361c98b108857203421548ab8a9622aa5dec0dd0a862ef2404c0c11011342e1c9834f1a1535c666985609adf12c42424d6b9ad615626b6c0c1058d1a2626186890e1935ae0b485609ad30bec580435583c60b4a09cc29106aa04e26b3cd13122535961d0839f145d224e34f88929a130a5c6844d63917e0024006800b104535862b48b4a9abf0c4c0fc4d5d936a1b444dc448f8c4e17c20aac155012904be148835716961dc424783531ab604bc19c40a985220d5c5a58771091e0d4c0548d5b8aea1f2440c4d598016202a6abc00b10dd355636c89ee98370374087411998360d4c0cd8a4e812b0a441a982ad0f9202543f781189aa7055c19c4d51955e1f745a585710ae60d4c3e84d4f8a86344a138c2710e1d35362c78ad89a97252c36889469a932524367894a81fb02ac07e4d47881211426a2c19304512a56163878501822a526a1c4d9139d35064cc839112d534fe06e8d3a9a7b07ec0f2851f0b4e1fb269dc5410872146a0fdc1e5087e1fb2042c085011207ea69cc6d1131d34de4f186cf13c134d64c886cf132534ce0e28b6a86a70d4c0d08c1a9a6313743974d2f85220d54696c0af05591fb6006800900691f8e3f687e3042e0cec04a81189a572dfc4754d29834a306a693c4b3184134963678c089a471b446044d2189ba137c3e04d1f931a19244c74d1d81ba043268dccf90e913466470889d0fbd345e32389a09a2b0bec3a44d1381ba14620fcc0dd05a907560fd81f903120752688c1cb16d5343e4b5889b1331343626c85069a1709d417983d89a130e741634d0787420e7c3ef4d0581820b5246dc8db001a002400587f69a0726fc39d89ae9a0327a439d89c299ff1d943b589dc99fb102c27946f5938e1bd44e24cfb99f60c0417b891899f7247c17d893a99f333e417782fb126d33e648c82e5123533de17d874a914f0d3c4534ccf8eca1d8c4ba4c5198a2333a67ac21b0d0133ce2d885b3001933c625784b708e133be67083fb0a3533b61c8835107b133ae675891b060a23f2675c2f105de23e2674c9630d1a257a673c7470e621cdc4b54ce593d218f449a4ce38ebe1d6c4bd4ce1806e00cc28d4cdf82da03b266ec4b70889336e3ae875b13a92dae39c8b6a99b30e4c1ce895498a31e145ea8c5099a3334466bc9fb0d1a27a266acbd512ca2dfc4b14cd382d2049a668c5ed13d1333e4b68af712a533362f6881a997f32fc4fa868d13c52f5639e8bd49997009401182bc99931d7c3ac8982998f18e432189e4998b064415c4047811a011a661ccc112360ba447c4cc185fe0b9c47e4cbf8d0e1a4c4f04cb18bba177c00a4b1381c60b52584c75d0ebe25d256fc061024d29763218b089167069453f48af857a0aec12181c0915719543ab48a785220bcc5d348a387220b9c1ec489f8cc21d5a44dc741112f0a5c1c882e714b9224e0d185ee91171ccc58948878c521d3a441c5231729183e39c860e802b217c00a487f9096222a43dc849110d21de421888290e720ec43f486790ce21ea437c86310ed213e4358872905f216c4374825908a2092411c839104520864198820903f215c40f481b90a6206a405c83710151ff641f87fc8fef213c3fb4081905e02023fac82f0fe900c60108030911f009456f482984b232c2023c021008d010e0108042808b00840224019810a006201fc085007d00660148018807f00a401f408190520202006c00d0101002e0058080801300240404015914e0052445c8930029221e44780149107221c00a487f90fe005243dc8af002921de455801490e722cc00a486f91460052412c88b0029208e43d8014904321cc00a481f913e005240dc89b0029202e43b80148ffb220c00a47f7912e00523fac86f002901de03b801480eb01d400a4037806e005201ac0350029) (q (ReplayFast.packedGroup 6 0x1d2a3ffc02300421ffa703c02300420b7417182e51066218c702c5490ffd0f861f082be9c071f2400a4807900e20ea700c7a110c5201e0028003000e1e8c3d3886f002a1cdc6fa87c996421d221b5c7c9100e0daa590c6350c522c826ffc5cf10ad37f6292887a9b3f18e46cf4d1d815a34726f8c023004a37c26fdc533104137e63a082ef160137de011802507060afa6fac2dd05ca37ce66588389be30c8415e4def8e1a1d1c6f6c44d0c0d37ae3ad872e96e71e8c431448986da0d1209dc0230042060c2a3810a82670f7409983d8826f12242458b82826b04dc1ed813502622dca09bc13b026e2dca6f4c5410a312aae2c78aaa9bcf14cc43d4de583ba0ec416c4a518746294453c40f582e6030401180210a4203d408588329bc71d945ed4de188e6212429788449bb300840128dd89bbf13542394ddd9b9621fa6edc17307b5376614382149baf1cf454a4dd58f5a219a6e9c05b00420094108821504b60a2a6e8c759177d373e003800500061eec3d087b7108621ac00a8dcd8eb228e26e5c0230042306a6e0cdc1002937261b082ac974f0d845d34dc78f6e217a6e2c7510b99228e13a88a29b87214c6e0c449103d36fe17a87bb10ed36be2128dae9b7b13642938a5a9b771d8c57b4db98f4621da519c425146536de34980149b6b102c2028a4e9b670ba46d8c74314bd36be3668a329b5b1cfc2854dab8cce11ca621c4251885369e213842914610e161c2838700c9368626c85271b1135d66ba82ac9b3713542384d9587e611126c7c3610555361e1a3823b069535d605689be9ad3057c2e64d67868e0d24130823c9acb18e42f64d5b86ca05dc1ef4d53877a0d126a8c2930e5d29360cf8a4c9a631ce462d878317db07145f64d2f86ce1a7c3b844498c421ce436884490c0d34a618782d288931d6436887390f0212a4224802f0f0634a40ae86210d26366438687dd102217b425484890079112636886210d261c3422485ec9a53094c62d4d1d86ae0ab2636c31f10392bae2d886fb0f292a2e0b280e694ff17642ed882e90830574517483583c20c6410840a381460a5415648318cca010423745fd8bfa17fc24f48198016003401947ff8306044a2a8c58b15b10cee29a899a823315441c980a902320cec3f1c7bd13290cee1c980a9067636ac2bac7bd13090cee1c9833b19b2240417d8ad70e9618c4292898f1a7e262208cc5510ffe04622a8c393130e0cee3de80a8842f14d43a5419b8b161e02097c5891385046605483930f621ef44cb40a99a52025449780a90eca3682054c393123e1eec1c9891f073a246c4978931023202a42c3839d123624bc43a8835117204bc17e88f91a2624942c78a7f1245055631a8928825f04bc2c3839d123621d441a88b914fe163c4928d1311f204e62998aee825f21d441a88b9027102a6290874b05fa23e42a380a8823324bc4918875117220d469740a9808e24845d1864118da249204acd290522066c0aa8119103202542a4853b015220c417c8a8a81530a441ab821701520be44388905120e21042c887e281530a441ab821701520d5c1488d7310e2241c2c88574812b0d5c148809505e60cec68e809505e60b8457a82f91a3e161c3b28b4b06b215c42b987d3025e16442c78d9a825f15443dd8d8f13110256698812f169615cc3b28aeb0ae20d5c2b482911aa2025419c4d518eca354a097caeb025e34c63dd8d871191341e31686d11b3121062c78d73120d02a61488357042e1d9448289af0b1202a240cc11906ae1d943b8869306ae1d943b886870f760e4c4c683538ba2264209cc3570eca2d2c3b883590d3204e41a945518f7624021a9cd5b0b16341a08cc8e910ba22944dc811905e60d4a08cc357169615c42b98765052234c415680a7023104be1ab87651696154409741558eca20642a488410f0a0a441ab821702aa0be443888311a5e24120aac29106ae085c54581549a3f1eec4c34217916a35cc46841558eca0d5c3b8869906b22d2c09c8217169615a40aa42178eca2234423821690830d5c1488da690331d943c288190eca0d5c3b886931082342c3b28ad505ba1d5c3dd8d1e9083342c4208d1d8f762322420c76506ae1dc434c8b4b06b2342c4208af50272085a57ac7bb110905561ab8b4b0eca1dc41ac868702721a641cf815490331d943c2839306a71eec4c9419b9a52066c57a8d6910c222a447683531032354417c89130a7a272c4dd85910b1e1f8e3b28b4b06b215cc2b887e2903335a468e88189aa335a468e88ed115221841ab8765052204bc6b985751226164429e89ca9a3b23b4454886106ae0a444dd8a7f0b1e36521a9c35315ea35a4170896705f2244c2c38d13139616442c788ed115221841ab876516961dc41ac8699137615cc3f1c7d31b350d4e1a987e310330d5c3b28d748fc72bd46b488ed115221841ab8765052204bc6a985758eca1af46a8435395ea35a41a982f912261d945a58359073a259c47688a910c2161c4dd87e30b1e344c4e5435395ea35a41a9839d12ce23b445488610b0e0d5c3b2829116961dc409c86990f92341c40c858b0b1e15d44e58d731acd2bd64fe89b916960bec1488357055a13b467b419b9a521d9457a8d1d0a42066c6b24d959ae6272c29e89129acb33dc4fe4d1d9a5234743b2819b8f0a066c17d88ed115221844dd8d2f8eca) (ReplayFast.packedGroup 6 0x1d1c419873501ba21fa716c0f50e661cc442b886b076a3162715c4d90a15054e37b85ad0f2905460a881530f09388e38d884a9c1f09741454dff86ae1dc2613c2f70e912d7618980dd1595216e06e853d15751c6e2928aa681030f0c1e2808080bb1c6c43187ad00b91b1613281e8812b09d4316870e80bb001400180070e36218c362882301ea219c42d886b184e005402e8b5d0c3e198c324880b103e1ce4368809517161ff443b831507522d441694c2790b621ac0018005000e219c38d88630d8a208c01380250f72309c4218683196d216e38d886310b61e7c42f485b800e000c002871b10c61c2c02e8649103e187c6ff880b10ce2d742e8885b1b731b345c58db88d8b03d40118025061e0af202ec05b004e017401286010ba21b126ffc0f50632198c63ac7a31ba51c6e38d8dfe96430c4c0c183f08e37001c00280030e36202c5908c751441379e3af87709bb307a416d4b2185ba0bec6f9471b800e001400185cf103e1ccc38d88771bce376400a8b210e8d376607a83110cbe37626fdc3b510d5379e07a8311000e001400185211bc2372c6fd4de18a42212c2968e0f10651c6e0028003000e388c41185cf103e1ccc07a82f70e961c6c18b87c99bce208238dc0050006001c71188230b9e207c39982f70e9614840138021004a38ac3e4865f042a1c6c6f04e2b800a000c0038e231046173c40f82f714460052711c0f50046009470cc30b05792f1e1298bc69adb062c0c482aa978f09341ec44018802293a5aec007000a000c715483b8e862d7207ac0f510761cdc431873d1c4503d60018005000e35b441c883b01ea0a5c3fe8e2d10ce1cac0118025057e0d345e380151c561dc25e3cbc70f6e218a5e3ce19178d38b6011802502770de415f40f581ea000c00380051c3204ec5e3886e9c571a1c349882f0ba2214a09dc83b0276210c1cb8e2281eb03d470ccd6d10720b746654bc7804600946b68839057a04ec4218007000a000c3a48e19106e0c8c5e388209c3318f463a8852978f2e6c43d41f38ad22f1a07ac0f51c32218a07ac83b058e0b146b688390276210c0118025057e0d341ed83d901ea07cc3a74e2989b615a427a4e199ada20e409d88430046001c0028003004a0af415f8325069a202c1ec82751b8d06861ae81a10555384e1df83449c070d74155822f845e0f62700c28f05be2da26fbc2250695376e25486069adb016c02c829f0276380c1c68e2910d6000c00380051c2621fc2cf8df71066376c70c883b1ada1cdc7004e198276210c41d805b000e0014001838f07221ff41a28e190f29376e29e8023004205f406d810a9adb20ec147813b10860b7c0018005000e380c4338df71066384c43f8d6d06c214f401180211bb538a609d8843000600140038e0310ce0d846fb88331c2621fc29e883b051e0b7c01180210e7a0e5c16380c11bb5380e09d884310761e6c435873d0006001c00282df0f5a1ec4701886e9c4f14bc3a54e25851e0b7c6b64e1584d20f3a709ce131c2a388e3d0886a9c3f08941df834a9c2b001c00280031bee20cc709854902760a7c02d80591c3e219c1c68df7106620ec09d8843072e0d8416f8023004238546edcddb021538862b48c029c3f1eb47094e1d86c20f6270dc35f1a5907ce13681c50042009430f81f3041e20da709c007000a000c709886e96ab0b7c1c88b549c33098c04086f70455385e3678c009c2b20ec3a184fd051e04ec42182df000e001400180c101de0594163816b07220d1c3fe4e139092149441d813b10860b7c5534ddf804e00843358dde9c23195c3ab4e0d8f0a2abc2c94df780060014003813b108620ec6fb886f0e6e2e6c4244e0786c22cea6fbc8490276210c0018005000e1eb4433836110760a3c16f8b3a9be3199c6fb48078a92381a09dc13b0f671eec43142178cd2376209dc13b0046009410b883906da0afa10bc83b100e21ac00380050006085c40587b31be2214a36ec6dd0fb937c61728ad718eb18c46ff47b38c7a0b9439e874882b71cf41d282c702b61e1210bc80710d61ecc41d82e50e7a382463a884505ca1cf400380050006383c10b88209b87097c115469b86ce1a6a061c73d074a030c1634c758e7a001c00280031be200547068e0f104231d432c86651b8531d6172873d004e0084003800500060094239846f097e384443f8439103e1124368862910a631d43864e118a5a1d2a707c3290ffd38361728e098a421d2a6f8c2e50cd637c26fbc0270042135429c84729be3009c010874b0a42377a591c63b15ad1f2601380250cbe18023d9c83b100e21ac00380050006219c3e487b310bd1d3627b82af0bd21d323e4c2e50e7a1f2209dc83b100e20fc6f88e091c1a20cc4358007000a000c43788670306001400180071bee208c172839d052e1cf40118021058e0304084813b02160ca4290880b16461d32706c007000a000c43d8003000a001c4338df7000e0014001886f104621ac299873d15dd38260018005000e37c43d788669b630e7414b8db09c0f0cb43ff4df5800e0014001887a9be320fc403883b1c0e20e46fa8df110c537d641d88071c0e20e44358df50e7a38243a54e0b8ae21dba704c023000e00140018025057a0c7c6fdcdfb1091381e4358297000e001400183571c0e1eec4378e09055a2d2c0038005000613b443d4e098e7a)))) (q (q (ReplayFast.packedGroup 6 0x202c0dd881a810302e415f405d863a2fea02dc4a51081016600187ad10de1fd452183870d4600543da887700b2288c2eb881e80b30b7418182bb016e2082013c59107361e22012c40b080a2932011c1a3033a293a010c3110752316200bc19f05260aba003c3b5000b0c4416c400381ea001c0028003002e008441c8023061e0c343e4886e804737cc010c0170a42001c0028003004a0b740108863004620cc4248059104a1ffc42182f3106e377c3368dd28047008c4258007000a000c293887a8047008443182dd000e0014001805b1b7e2082010c2dd0a4203d40118021000e001400182f705f60bf443b88371066306c6f04025802e148407a8027004600840038005000637d4012886f0a5e14cc2928825106621fc06e810b00ba215c21c851d0b7a11aa02ec05d10a6001c0028003004a21bc00b8df50a6620cc07a85210a4a21fc6e58317101618f451040598a4203d40038005000614c42918ddd1065009602e8853000e001400187ad1a61005e02e885301ea001c0028003004a020400b883306360c5c02c401781ea0204012805d10a6001c0028003002e20e4187830b00b1005e0018007000a005c43d482d82ca03a23d9c58916fd0c5631c8bb4802f01744298081004a03d400380050006005c43b831506220166437880b0c7a1d3a00bc0ad00ba214c01287f7004a02b402c87b3002e13da413c63f16c91ece02e8853034a1cb41574017804a02b402e885300b206941e98081053e03c40f7833508161014157882d000e001400b80030e5a209c27a87d10ae6375202cc837000e001400180f501020c64437805910ae0784012805d10a61d3c38d874b0c3e18d431d887f0e62217c4128439150a21aa02cc08100ba214c07a8007000a000c02c83190f651fde1ae81a705651c56221851e80b301744298007000a000c04080f5109220fc02e8853000e0014001808101ea37640038003000a208402c884b101622cc040805d10a60cd43fb88250a8a1c523fbc627084a30aa38ac8b31086001c00280031016020419a80591096017442986270fee005413a8845097e1c4c38a86d10d2621ac3cb8866908b009c010875308e51fde0138021108a36aa02cc05d10a6001c0028003010203d401288b300b21fdc435859510b637640038003000a2084405805d10a6208c19a853b1092146428b80ad0182107407d8bf30076217c6f88824907f0c6c3d947f780ba214c003800500061e843d9479d8b82157202cc007000a000c4058059107e22cc421879d0fed2bb601d8dce8fef37ec41c479d80ba229c42940598006001c00287f701ea01641c783bd10d61d8c39c8aed0f061b446e3405980060164301879d0252001c0028dfb1b82208a6fdc003000e0014040805d10a603d46ecc30f0f65370600380050006202c040802500ba214c07a81a515da0c6c4108849015a0acc1a6834695db01744298007000a000c3d948b380ba214c04080f5000e001400183150f672be4437479d81ea001403d80e51bb1085e07282da8103020407a8007000a000c10b886b076a1e8c71b42178f3a02040128007000a000c3d98aed00ba214c0038005000638b410b8dc0900f112400a47b381021ecc00380050006202c02e8853100e005431c8dfa900f001c002800310161e74012805d10a6201c41f88b31be5201e04080f50752201c3dc88628f3b02040128007000a000c433879d10d61ebc576caed10dd37ee012874e9997138471a4b65834a29f2413c827002e0a5414987c08103009402e8853000e00140018ccb10de02045b28014810300140018007199621bc71888251bf6201c0028003000e332c43780251c66020407a4dfb9bf6001c0028003199621bc4248025004e0084266846d086a388a71bc80710dd211602e8853097e135442284091af138d62c485089c672bb44354e31800e00140018ccb10de0174429802516e538be25384c69bf7001c0028003199621bc012861f0e9d373e21084509997001c00280031baa001400180071996208c42187a110d61edc00a875900ba28e44294d319b9e219a63ac39b0fbd2a963b18aa496e718ec3a74807804a017442980f50e9e2be431e885718b220da012c007000a000c012887a80b731d407a402585ba017442980f5000e00140018dfb10c6332c411805b10d6009441082f905ea20dc43b8e2d042e207c00a8c5b0da2071469882d30eca0ea43fe402580b621ac6fd886316e6201c0124c758a86372a012c0050006001c16e8ccb104603d4011802110860bcc012883696e70014001800705ba332c41180f500ba214c16a82d3018203740e2884b100e210c17988371c5a207c7178c5b0cd2217a02dc0050006001c16e8dfb10c6332c4118b7310860bcc17a8837106638b440f805b18ea38cc336882480b703d40118021004b38c402d8021004a082c10886691c1d38ce07a82d50182037442584d9084a36b25b9cdfb16e538c61688549021d38be26c8739004e008400380050006142c20e8425104a15142374c7585ba1e7c63a4e2d81ea008401288358cae20d26fdc2dd00ba214c07a805b0042009457c88571c5e37ec41b81e10416084412e861f0ca60a2c71687469bf738bc02e885301ea001c00280030c7a0c043a388770e6237ea717c0f500ba214c57c885705ba001c002800318b20b54405863d060a) (q (ReplayFast.packedGroup 6 0x10243d88b5f11d5015e041808f11c6015c02a8daf01260234239861108d5020e04788e30bae015446f80830f5e23bc02988f30bf617bc31a8be68bf7023c47185d711ce014c479805511be1a145f340918c761d1a047c05511be1ebc47787330c4629142fd80910f5e23bc399805311e62fd4047859f0f6223dc5d088ea8d670af404c8842811f014c4798bf50126023c2e645fb80a623cc5fa8093011e161c2fd85210b9917ee02a88df0f5e2be4477454d87f6110a048c05511be1ebc47786230e66234c5f888d680e70fec222407185fa1d2202ec2db040a0b5202ac7af11de173c47187330ba2239c049808d00aa187c2fb87470a422d0432e846b11d610745dd40558f5e23bc2e788e30e66174447380930122023402a87470a422d0423984710bf6107430386cb0d9a2d3a02ac5cf11c6174402988f30f5e23bc049809100e201cc31488eb0f321acc531405380ba17542e987f500aa16dc029805700e617445e888c711ce159459c8a9d17c623aa02ec0550a9a238c3d788ef00ba2e3a2a6c6030b9e2d6a037c125069101766ce877a80ab024c04787770b9a1ddc038806f00e6015c29080550ba2174c242855911b6153446988b70ba617543fa87af11de173c47187330e2a1d2c048808f011a01c416e810901aa230c0f682ef05d60b9445d88cb00ba22fa38ac0a11c51153638a80550f5e23bc048808d01e22b3c16e82fd060a22fc45d81bb042a19942a64acf80aa1ebc47785cf11c61ccc704471580e61ddc02a85d30f5e23bc2e788e30e6617543fa85210e2a22dc3a585d30baa1fd42e787af11de0244046807305ba0bc417e8305118622fc45d80e30376147c10a86650885015629087af11de237c02a85d7180d1c562a080d70e2901563b6805511be239c0418b8480ab237c3d788ef0126024404680570c3e18d431d862311d6233c47180550e4218546d7846c8eef16e43bb4a7386220b523bbc7af11de29cc46787770c5e18ec5e6477794e6233c3bb8acf11ed2d0646787af17ee23ba567c7af11de1cc45f24a7396821ddc47b858711ce1ebc477873114e61ef46954a738f5e23bc39888e711a61d644658b9b116e2b3c5398b48959f239c3d788ef159e235c3ac873101ae34ec5a4cbd711c52d063d788ef0eee23dc56788d70126023402b85d70ba2238c46f84490c4623ac3de88cb1b5e11ac28a8b9315ad015602a80570bae173c36347779682234c3bb807100de01cc2b4859911b51dde59c88e70ba22f242ee85df0fea01c403780730ede1ddc3ae875f069a236c463812517fe1582559c529167d1ebe3d78b4916ea237c2e788e30ba2015c03985d3090a1ebc2908ab300e201bc29d88d311ae13642128c150b721e842ac8b6d11ed2dde2b4876e96eb2dd45bb4b798d0632ea5bac5e30f5e024c048808d00ae2de430f86210c6e18e447188cf11762eb42a588d7116e234c6d7846d16ea18640568213064a22fa5bccb7917d2238a5bcc7af0bae2de26e0c7391bc52f860e2860a8f5f1ebc4694bcf8d2617b2531c7090e411ebe5bb8be111be1ebc5e78a6297d31eb43d088f3089223da5e7c05717c236bc46f8bcf17d136be1fb8418979f024c046847308d6184420e8bf311c5290e31b8a4297432e845bf878111ce1d946d788c68f5f2f8446f80570d261a1447988e70f5e1e5c2eb85df0bba232c47b88e30fea10645d08bcf17e536be2eb88e30e72177c2ee87f500e201bc03987810f121d8c1c788db024a2ff42b04bcf8e7210745e788d70a2e146c2c380e31186307e1cb878897c32ddc2e888e70b9e238c5598093011e17343d0858717c223da60ec1250ac12db62c488da959f367460e88cf183e238c39a84fd0122023c046806f159e234c3a3871b0c8e0b745b688bb116e084c089811103c236ba6dfc113022236be04c80ee9b571a0c3904acf8c3e2b3a60ec7351b56187c60e4dab9b56024c046805708e211cc1f984189b57307c4718093011a192c238847311a610741ff84d90e6a024c04785070b0e17342b284f2983f13f460f860301260234039861f0c5e36544674d9d8a4a234a6cac4711b2a11ca69ec3a91a6204fc51e4d3186120aea677c379068933864a989831a2225ea648c2d70d8a0b52634c739180130de0a58b271857004405c4b65857a0ae40a48b6498370ae45fdc37506ee01925b2c24700c92a1631a8ce694e30efc37c8794849f093c6c14a558cae2a221adc76f0ee61a641ad87d0949f0c9419380428a5714ac59f4a438d0a2cda24ec49d029a0192510c4d50ca210e429c8c990b9e28841fb84191662126c5218a4f116616842e681610a39293e3778a4d8b3a12f2521c6f10c3a096c3904a218b9e194426a8c9907ee2c92459c8c300160024006887290d7174c2ea8872904322dc005800d00122082431c28f05be0b1242fc6cd12910e1613987de8007000c1c248578006367240cc00310311aee00186ba83f7000c0fd47ed80061fb2429c0031a7901de001807680eb000c03a4033800600ca03cc00300f100d600180349097000c6704037800600da424c00319dd1b0600186c08b03000c2c04845800631a2421c003186d15fe001857e9083000c53840658006019241fc003148520e60018a54906f10945f948338c5636ba3ffc76319211f26120828a8b7b0504093419d8f26147a07ac6430c6a) (ReplayFast.packedGroup 6 0x344a2e4c30d001e035405982d71db632442e48edd83fa0af276dc0b301aa0c3416b81e1001e173c45745c9821e17240844ed59daa0c3439987310e6a273c4f981f9172603740f381e103ca3b5c01a80b31a7e027c02381670212214c1e6812b82fe04aa76bc7310e6627cc39a89cf01ba10f476b4ed5861a1ccc39887351daa273c4f981f917260eec0f381fb1db3037476bc53d0a353b5618683bd17420b540fc80d9138a079c3f686fb0b463b4e1de87949da31bac767c2810e413b3612d82888dbb1b7c36e4ecb86262b2a764c0b705751f6e0f082d686ff151c5c980dd03f230d45878ac283e30e041bf806483a715742ac811d08f601920d5c361178e0f641558e0303e2074c3ed81aa959b0dec5664ec78e661cdc4b04b6586162d92762cec512020bac47e4ec586060bc44aa4ec3921e0c0c4c84ec18ed21d9c4ba4ebf878639ca75ec9c90da2271275dca2313893ae635d877c9d6f0dc41b780649d6b1df4759c37d06f60192758c7630f053abe492863d13853ab61b08c8a9d570ea41694ea9924a0c044c447c3884a16244cf42338e621f0a117c233045d3a9e10e83449d4b0b7415e8cf89d471ba43758008893b1274494863113bd1276311863d1255014e029849c949f014c5274b6580a62d9260dc0531835000e029800290af014c42b481980a6206235dc0530d7507ee02981fa90a7014c429400b80a6002a004c05300110036029800c99e7014c67946c180a61b0253ac05314e916060298580908b014c422457f80a615fa420c0531081010e0298042808b014c022406580a6019241fc053107d20e6029883895bb1ccc56e4ea18ca21bbc74fc4370c393a7602987ed0012003400580370c393a6e31185ec9d330af40d780329d2f0bdc5114e95862e07e2051c2f501453a4e2e985d510dd355e029800d1aad06863e287d305260682748ca01072e264a5fdc05317f53a3e123824505813a3628b851f0a82039a6acc053001a3562553c521143a263c74689c5154e1cd41818747121a19042a389a29d1b148450e898f1d17148429c853d1346243432083030e9d3a2634385fa9d0f12d4742c563150e15640a18e30943b1ccc50e4e83877e0d141318794990305bc6404e81801e2a041878099115d39fe73e8a070eba277273ec7590ec6276a73dc9ff0eb2280202cc0530012003402c4e7980a6002c004800d0ff908a634085df04c208a273bc0e305b539d6220801101d139ce37e87949c6305947184e718d0e2522737c16f1cdb059c2ae4e6b823a0d22734c623128d399e12e87209ccb14cc49f4e638db22522730c2f1126d397e26a85cc8fe731a44a447db8fb61fca72ec7371459396e1b1827307b1396638d89409caf01042354e5581a601d2729c4491295045e0ee8b2a812f025c08b4e5183b60842727c53b0a2d39362c8878502b21432725c75915d139262fd89389c8f1b644714e458ad23042721c58716fd39063ac87809c7f18943034e3d9672252271dc939052e24da71cc493090938de4bb81a5123938d62b185590286049a719c97d0d2625da718c09d024d38b63128621134d389e02980091031217e4a5885f128d388e30386270c4224ba704c0d7017a044a703c223068937fe0ee82d29bf705241c64df5898a24ca6f9c2690e0537c6029800b001a00244334de5888a37862378471092e10626efc25d042537761ff846e9bb3010410a4dd384ce1fb26e7c0e50a311fb602987ec9b971a4c2624d658d0a35925ebc73917ad0236174808c9b8f1cc47134c1385c6304a380c739083d1bfe029813f00c9046637f807f0e01008e0f78118803b00740114025803a00926d3c02f1b4d2f5e3b08bd699ab1d9466a40918a5e0242046c73b011934761488d1c9b3b0bec5824d1990aa3462629c76518a535163988780818b1cec0624afb8e7a2bea609c743182534ae17a8e0683430bcc0d043598ebe0d62449c627112531a636c8c68954b1cec5524ccb8e76332a02dc08b00b515463b1855097ab1d945ea4c558eca315260ac3111bc9301e12f8d4491af12c446b4a8b813a2a2a53fc5d714fd2ffe029800b0012003440f4bf78d2617ea5fac053001600240068876905b02744164be9926207844f74ac380a62b0a3f6c00b0fd92f9e18d87d88f330d8417a879897cb329c1694ab7873a2ada5f1c00f036a210a5ecc36117730b7c5dc4bcd872e2f260e58862975b0d840f94ba1877a0b4a5c9c0dd061a0b5a5c7c8430d66003c6484b7d8a8211ca5bac75f1bfd228e1a888a296db0c8c15e4b5b872e218a5a7c6490ead2d260c781c0968307641694acf801e02f2229c39108a52b1e31185ee94c719b42394a5f801e06344214a45883211ca164c28f059123de1818bea91e718d45be48ef831a0702475c3011609239e34b87d091c71cf43138a6e91bf1b3c62b48d787f2110a469c645119f1a1c5c548cb86c20a3c15648c78f0a056428448c386ca22fe2b98772880f15c420384f291771d643c248b786361d5a165c2eb05950e1613783848feb0ba4147808c8f5f1b5c1d18c9e8f3302b415940c5818a1644284477b862231623bbc6450e2b00ec17f8ac68bf71d7c1a8877081271294255870c811f1b3c6f1408d872e297a041c4810ab1015e3988bd880ab19045f540538f5e23bc02988f300aa237c469808f11c6175c4738057119e))) (q (ReplayFast.packedGroup 6 0x1cd44e7812b0a1e144c2e489510176266417b872703c21f6c16d8317122e18644c1834f1ae9186621f8a7507720eec779412b8e621ccc4f98735139e3bb42e4873112a21ccc4f98735139e147c09589e910a626b42a08917137e186459a89348c33196430c48538e6204ac4f485210b92254405d899905ee2dca37acf0f1e4118660f085db0c3a3c8416d412b8e621ccc2e789f28213215c28f40bb8b921cc44a8873313e602ec0f0893505f607940848735139e17642e7884f19ca038c30c40bb825602ea30ccb0d0a3504ae398873313e61cd44e7812b0bb6186478f83b11e463b9c16d46198e621ccc4f981090e6a273c5b88313122e0b743778ea10c321872095c0e507660b6a084c7310b92254439989f30e6a273c21c89ad0dea1dec49a82fb0c8e04ac5b8831302111bd621f83b307623c4a095c7310e6627cc39a89cf087226b432385c912a20bec0f381fb186a04265f5891681771cc450089bf017604240954619935a187c5f5412b8e621ccc4f98ee70e621ccc4f98f1d126a190c0958619122d04ae2e4873112a20bec78541098e6217244a8873313e61cd44e780e31e3a24d417d864302123c2c48b410981c63c74791809f0022003c69f83131d9630d402386f50212214c09540bb8e62280439989f30e6a273c2e48f0d0176037476b4f0d937e25440718f111e3a245c49a82fd1e193c8e0f383b11ced3c7618887da9e2f0ea41a34f1181c63b5e69f831317461f6c0234b719dda0b5a37ac2d701c6213a30cc31305ae3b5c78845c98e661cc439a85c90dea245c4e789f30c323c5c28a84391dfa2dc44d64f178e621bd439a89cf1e3a186439989f31e2e3c9c4278f231ced2dc649a864716e13c9e39887330dea17644f94f258d0a315a791c1e710ad3c5e39886f50e6a273c30c816f1e2e16745614f178e621bd430c8f1d1e421ccc4f98735139e172448b861d0bb2173c30f884f01c63bf428d82d705ba3c5c500865117d626b2790c16f097609a478fc009001a213a787c4bb02de09a400546198e621ccc37a89f30bb61cc42e486f5122e186439a89cf0e6627cc787843f1e2a26641818439135a14d421e884f01c63bf4583cb07126903f60bb80fc9e2f1d143858f169e3b1cc439986f50bb627ca787c6f50e621cd44e787331e1e27ca78dc0e30a3d3c667768efc9e2f14e433c4f1587662b0c18483b11c4e0b5a789c00b1e093c460f2884e8c331cc439986f513e61cd44e786191e1f3bb428f46199dda186416d48f78dde1bc471346f591ee0f1437a80e505aa0c2c16e82db0b66172439987a50f2a3c24486892b13da26d4786c6431e1714cc3a747e58fca1f52784c5b301ca186c28f4ebf8d821c8237ac7350dea1e6c4e646f58e6a3b8439a88f7078a1ccc4e28e8b124a1bd42d28ebe8deb1cd439989c50d961bb437a89c90c86233a75fc8f7078a1e52745c30b18b123de2e487330e6a23dc5498ebf071e0ef47458907138a26244b98efd060624943cd89cd06a20f6413a87a513913a2e75f83c311ee2a4c2cf8e8b0bb63c1e28f8f05887a10fc00480369d171ccc745898e9e071e6c4f84147828e0612780c35103e53a2e2cf85190e663a2c3d289ec9dff0034004800b10fd3bf618587da9de73a74308851e9d7f23dc16a830b05ba0b6c54985c90e6a3afc0f387ed0df6168c7698ef71dde25cc3cd87a5138e26244e68e899d12272275fc733121a24ac4da85330f4a3afa777c1e703f6147a75fc9ed0c861d3a630c643125523de3d285c90e663bbc4868ebf13da318429085391346190477987331dde27b475f85c901c6318429c88f70f3627c44da859f0e460c2c77882d31032076401988430376277c5df85650ad2274c741c47d0ab123de4d189ed121a0ed44c7864111ed318675f859f18c23a0c77dc4350a2d3be62b48b389d071ccc77789ed1d7e167c71383c30f3627c43d4898f0f2a1be44f586871d053bd671383c31ba61e52741c7230ee217ec1a68e8312f131863998eef13da17244868ebf134614d43208ef50e6627b42cf80e31df63be4495830b05a6076463080329df71ccc4f686410b9224341da88f7131d0a2e1098211047e0a2a77cc5c90e6624343208b718a6a2dc277bc6f70f293bd671383c31de23bce5b8892a9de30c2c6ff4eef9d7e3bb60718ee689af135c0a580b889af02e4030814509ad3ba61c58061028e053426bc4d70b993b9e2ed85d900653b5645788430172017c0e04ebf8e6a3afc39989c50e461e6c4e68ed50b9e1e944e18bbf13913b562cc89c10ad226ba75fc5c901d2026400787350e66271475f8ed51dc31ea44c44ebf9dce267475f8ee1086e389a773c63b0b9e270a76ac5c901d2004476a8ee909623b9c2204ee98e6a1ccc4e285c9120e0c0c0748099001e3b845f5899c9dc33b942e78795059e0b444578edf8cb2187276ac7350e6627147728ed5133a3b7c77384bd1dc13b9e39a8733138a10dc770cebf1c4d3b7e39a8ed5133a1ccc4e28ebf0996389a76ac7350b9223dc48344ad895a11022e4c30d1daa172476f8ee101b23b9c40c8ee90bb601e2775c52f0e9d3ba62ec8ede9dcf079c1e182d29dcb1bec37e8e268bfb0af415d88af0bfa07c2771c5690ee53b8676f85c9061a0b5c0f285d9006933ce679851e9dbf1ccc39a89c51daa0c340fc83c507862ffc2d88edb8a7a) (q (ReplayFast.packedGroup 6 0xf141e1800a9e9304fc0934f479296251c4a08949106624f21f4c5d507d13d1613a86cd1e871a1c3874145821e04440a280bc9e833a5c4a0455f800e157c4e54f3f937213644e44f3d83e23cee18482b89e7325cc26c89708abf001c39f89ee87d30fa403e8b31001e004c20c8061024e165c2af4f239766334479189e11386277c4d084250e013c8e2f88b33129206944964cd199a2281a625cf231896273a79bc7590ec227e26ceca05126a27a46ce89509e6b27dc63489ee9e671e0c3a38d559aaa27da782c9e10db2277a38bc6670cb6105a1f4c5d50b2e004c1f48b310e2e3c12798c0070e8d3cae4d58f2b13fd3cbe19282b8883f28044f689f513923c2c625841e9767279c4f889331766253a796c93513d227cc6e5cdcb12a10fa62ea83e88a5714ac4e74f2b939a27e441989f09e4327b45b589f49e1727b421289a68a5726b44f9852b122d0fa61f48f0b002610645988417092e115432a85971e41312e39c8c4a9e5311244a24f278eb21d6c4fd43e98baa0fa2791c73f18953c862ef811909793ad60038d9c87d3165c7858013082e106423184971d6a17341f487be9e3f27e447989e69e3b165c2ac4f1385720afc19180b89e2327fc50189f916be279a787cf0f0e861d044e24f0f92b61cfc4b04eb59e1a11dc75a4f0d8abe0cfc3be4f0b8baa3c2a781cf0312993c2e2d680130f1e2cc4782c419082e125c22a84bc9e07001c49b894b128a283450f4c638d9a318a779c37d00c93b7e36886cf14fe207a536ca6d0589201e403881a9cd72fec7354ec782d605941a54e9f82ca02740774d7593e215a44e94c4d8a4a16544e7474f83921b6c304473780163c7a02ac2870ca6084a003c0070e6e0152398c06503e23b222d9c1af1ca102ee0208547022501566ba8c4d0e6225ac05d805512b102ee2d885b311650156398896b0f523a7c62680550a7a146202ac0bb12ca3b1c62680550872255c29786410e9d3a7e398896b1d3e35d46268ec700aa10fc4598165017625943918edf177e173c4af4ee18142044a76fc5650ad215744ae47358f5225aa02ac73112d61ea47638735000e3134398873712d6167c05d89650a3e145c06b853911fa3b1402a89568e9f3b143a74ed7836e0b026bac737000e35d4398896b1d8e1bf4626859f0f2935d600387370e6225ac76383b7077e254c2e7895f1aea3a7e3cd89689aeb1cdc00380bb12ca2fdc4aa4cf386022e92595c4391dbd28ae29e80e68b9316cc2e447358bb6176443945c98b621fb205dc0070e621cdc3d2896a800f02ec3d28006833b035419a40078e6a06744e480bb000e17244a087230f361ea44e68989146e1a1c2eb89c68e670f142d28794847705a41a58c81047608aa0cec0bb000e167c0ce800f1e361ccc1e183c51e091cce78d87950c3639da0cec19d0f2a28ac6248a750a3d186601a82da833b0f0c1e2878f0bb606742ec8078833b206477940078e66001c4f687a50175001e39980bb000e1ea44c740078b921ccc4a38cf313e20d84003892b0c86067417d8727055a1d3c27689b4833b1ccc05d8f030b921ccc4a380bb0e461ea459e898e800f067439980071369144e1e183c50019143e0ee82d8833b001c05d8735033a26bc2ed81e1042e143c1e183b51e0a1864289861d0bb23b9c30f851b10ee148417b874e8a270f0c78286190df6003443d419d8b9224fc003c0bb0b921ccc39a80071282251c0f085130a1d001e05d8735000e0b7417b82fd033a3b840f08b2b1202037416b4b2b83c20ed4595419d800e0bf417b80bb0e661cd44e2898f121a0ed474a40078e6602ec0ce8735138a001c06e890d19e627c405687270f5237244c74d1d84fe082a679c79b01752af678d85b30c31001e399819d01761cd44e28abd000e00442cf8f1b0a32110c29e84b9121a1e6c76989f11a3a25e2003c733033a1cd44e280bb0e4e001c1e282d51d2a0c44486898f015a1e6c6e489f0800f1ccc0ce80bb0e4e001c39a8733033a271405d8b3517d70f0c59dc1dd05b52cd6006843b19e52af6399819d01761c9c59a8abd000f207c0ec800705b60b5c4c783bd062e25e4486834f16752af639a8733033a271405d8beb1aea16cc55e4d75801210d430c4beb8786077473b4b358e6a1ccc4e2843110a714e428d419d81761cd40f088530cb206745b88beb0dfa3bfc1e282db01761cd4429819d03c219645b88beb0dfa2cd477f4d3f8e463ab25f5c0bb03c2214c32c8b710e6a0674391861d0866176c2eb887f138e2fac77f83c3165626243d2879b13923ab44e64beb878a037c16d4b718df63a7a0cec65903c210e430e850f14560672289c3c50786176c2894b3581be3b9a429c8530e6a267439a852f0b9e2dcc4e14b0d81b20b62583c68716e9214e2ed885294eb10f401b4a2b81ca3b92429c1e10176085c28783c30a273c1428986199e3616c4004451383c2085c28783c31e0a3b9c2cf851e8a1f0b6c73b8ee6867314cc2978902842f0f1410b412b8a6626fa05dc7310e6a273c39989f31dda1cd439889cf0256146439989f30a3610f428782db02de10fc2e489510176266417b85db109e0e3c393872300120ee44c1834f055a28ac19c450f8e621ccc4f98735139e04ac28c81e703ca215a095c5c90e62254405d899905ee1ccc4f98735139e14840958439135a2c1c398873313e6) (ReplayFast.packedGroup 6 0x20643f682da941b283450c8936a03b1b64604501b964a3e2a116c22d04d540664bb8393131910566be84150932156280bc9810726265a80ac97b07262642809c56520251e4e501893312d20bbc3c950138e0e1dcc6028c30988727b44d389c912ca3cfc6218910a0231e0c807d00f0da21b3c4f5500f93da1b644fa44bd8b2e12f2806c76f140d402e32d866708294026130825d0491401e4d989c317e22792802c7492007257c172894484530fdc11450018cbe19ac20a4fff8b5a1bdc6514ffd8b52145a114c2290bee2c927fdc9630d0e25927fcc6cd17153fde7f38fbd17e23ee67dc89ce9feb0bbc56e4143802212040a14d73926a25446b989169fe715ec0324fed936e3fb44df4ff1969638f671e894a9fdf0afc15c830d01713fb663489b49fd72ce44bd4fe992e6031c47f4fe792e226fc054893e9fcb14cc29289069fc70c3415c4ea59d4a1d227f0c30d05793d660b58167013e01d27a6c35706a224ea3c9c9f114062b74499470792ee2a744c646f592563d644ef41438286158a1f4cf650edd050e0a18167024d08a62fb822887c32fec15f43439e5a2802114c22907c20fa41c78b311e9a30742ac8fe106861e4c37a84bb001a3d84365841700f2219c3838c9f1aad1c1e33386550e0d0d0e34083430ac13f861fb8076845317dc11483e09eff27945028a031efe27ba56fc95f05e2242a114cb311e9a3f8456f8559097636bc031822895bf2cc456f4fe184d233d41144fdf8db2233a7eec7411ee93f6e437887b17e221fa7ecca6507ea15627ebc009096630727e5c87b10fe20947e5881e835735b40d54b0792fe27dc5838a029fab3f245028f9d0e9120ae4fb89a913de20ac4e54fb59e7e13647da4fd393f225a44f88d1112653f4628f85170a862a2a7e7c983140e25447e6cfaf16e93f2e26c8ab299c3338448e4fc9800e3da45024dfd9bfa3bfa7e3c5bd1f8b266c29489ae9f7f3efc4c04fc38a5214944cd4fb79f6e26fa7e0c981140e3efe054894e9a9335244a84f998a323e6428b4b0793fa2c1c4a64fbd92fe2814054894c87c317dc1f04fbb8b7a261a7dcc973015225027dbc9ad0a46273a7dac687138d3ece00387489f631acc16b4faf93f61a1c5004fad931226144c7883313253eae4de871b13993ea617b871a9f4f281c39c89f09f4b2644634898e9f4726fc4a88917027228127d0c07f078d0fd661083f500f138de71b89389cc7398c4a34f9f929e273460989149f3b25ac17289509f37001c3a54f9981c610ec01b4f97813a03a27cac7471f2717ec4ca4f9192fe2dd44a64f8f93f21b644f84f679066270a799c97712fe287c4be4f0d86460aea1f0cf670f5a0f845988f671e660fa41ff8f911e1a3d342cb8f8e9f231ec47b3cf3307d23d9a7c6c00900293d9e7b383f7082e19542f04f899f1a21ba7b3cf8916623d341c78f669f1f00340048d571f1b20bc40d8b5f00293d9e1ff861f1f16161c2cb80091aae001c7b34f8b966215627c4cb311e9a0ffc30f8a3f001a00246f8882f10361a346664f758396294a799c3e116620e3c1df83b90ac2156419f877d1e653d463a48f4e943328644b382df132928665068a189e670ffc7994d9d8b0e16546278f371b393cce2c3861f0b2a313c7b345bd97e214bc4ce43e187c22cc47a68f331e3a16f2799cb310ac12b7e2b085bd801a002456f841887c32cc42b083e100f63dd47998655172e16f43be4f3380f62cc42b083e10ab21e443b48f750b0e0e3c1ff87b11e660f9c6ce4f49828238c2799c3ff0ed2118c7b68f8d1e651da63b487650ec225ea3b4c9830ed227ea799c7251b3b1e144f489fb14022d7c5024725800e3e2450243e7800e27bc39c8a0487c301ec59883e90ac23dd42ac8587071e0ffc30f8f510b323e2c1d883e10caa1c921f0c3b11ebe01ec7ba84650b0e0974132838f07fe187c2ca8c4f07ce0f843388f330332082a1f0c07b1eea19647af83e08bfb026c7a443e19ee62cc41c785d91b5e01dc031809b038236741f085fc9b3b1e146ce4f8d8a3602747734f8b966215842ac859900f63dd42c3838f07fe187c3df865519a216546258f5f0f093e2639d89ca9ebf338c4c0876913f13d4603d8f750ca219ac33387bd071e1e447a780071ea23d7a7c3c9bf1f0b26b44f98883139d3e0e65f87709f0331c41054f7f889227f27bec9bd17e227327bdc9a51ef314bc4db4f77800e35ea7bac4170836004456f4f7388c2125c20d4f7197e226da7b7c06100c60e2a7b6c45507e6105a7b5c98d06c22512393c72712d61d044f94cc58ea633127b2ccbf1eca279a7b4c0070e7a259a1f4c5d507d135c61df83c100150fa66b883e9071e0ffc30f8b310bbe15640b7800b077e0ee42ed8f610b0e1c967b38f370e493d9e79b878519a13d964fc868513fd36f64b38dbd12253d8e76287489ec31df419f85609493001c4f48999140229244b54f5f8b0e1e147aec0071eaa27a27adc9df18d227827acc9ed1aca27aa79bcf271e6d3d5e49288eb13113d5649a88eb133135c6009800f0bee106459880611ae215627a9ccc90eca2602631c935140e27a44f989fb1332280413a8c629ea3332479bcf37140d1c9639287278e721cf44b047258e4e1c944f98c2912d5313662689be9e9f3cd45024f338be2312c4d989c313d23ccc2928f349e9b05bc0b3855a9e97))))) (q (q (q (ReplayFast.packedGroup 6 0x12f44038223068a0db4857828d201e1bd45a8826a810317dc20b84610832018c030812715c608a41fa8c1d0bae40b46ce836d068a020403b822a81030db41a28c1d031e02026cec6510f7d2c764f28929163a2632230c5f708320184093841704520fd460e83ff0c3e411c82484610cd61e946ce8fdb0bc202042ac8195200e3d742cb8e4720560b6c186904a9fb706642f890069e6b27dc4c888eb1259391e2af8f351fb62fc44e28925138e391c4ad4fdb936a248c4db8e4712b13cd64ca8f35072e259a7aecf5d140936762af85df1fb51186093822907ea41242fb841900c22b8c7b68f73183a0ffc30f8671205242a42ef81af1eca046425e88070446075c135808108c215641368cd11b3a403c5af870f1d2141260919048a16726d429289c4a00f157c80350b1884a32f2857ca0713e6280449a899913f63ebc7fc50ad934614a44e250ab92ce26541cb8f4e81030db46368080a12f403c79b87808bff17fc332841117f60f841a28347023a1bfc7f7821d10de202c40f80151bf221ca1fac49116622fec2ff8345068e0f8409286ff044208741fa4127824e1eb484b504ba09603a2854c07700f201d440350a793e2279c4ff893312d21b4447150a5889225da20fc449083d42661c48c909b97372c49a5097a132049c2fb84170caa19b4333841900c22cc4592909704520ffc30f90a70e4e30948528fe71ea6411c5b08fb8a14f1d4c16a8e310ac1426609385f7082e19b420c806316622c943dd8f6f213206440e050a593d2281c5e78a00a14726044f889ff1a4625a2850c6d10c19427e4a9909d8da22c0a84dc91914de24da7efc91d12f2260c4be896d1fbe25ea44dc99112c627ac44d892c9a1f260c4f98d0f1269426681782bea12f1e840935095925e264c44b8964a12724a44c6889b12bd424618782bd032222ba847c2bf05720c9c05c508d912e259a845ccc90ee542262ca8516a10f33243b98f4d130624e4601896ca10b25c45f88972a1071d241809072a103261c5f88988a0ff3d346b48938a0fb2a744ca507b81b2389a83ccfe50e8d41de3b9876f18621a1c4be8a9d132541d648e897912fa37e44a95073924a2fc4491507192de25c45ef897ca0df378c4ca506d932a41ae3688de2a07f0f9c81f50698eca203469c8780a0cf02a4832cde31275418e50289f3126a26b44b589cf05de14a45a950619fea25aa82fc9f7126227bc68889669453260c4b58d431451345650289351a2a254282dc96f07262612011c97f12623d3c011894c9f97002c0048fcaa02b1e1482d9014a0bb1fb471382d8a0b71b648274a3b9476259a823c5950ab1335666a904712f541665008a0513e624d46fc896aa0a70774829505792fa02a44a5505592f602a44a4505398e20b4a828c09d006539c6738894a9fef1c947fb4d419a82260a827c9790726263a825c16d209541364c18a0713323ebc2fd504b82ca156a6a1cd43137d41262cd855aa08f2dfc4be503192fe30244b34005806600d4002502592a20bdc4cc4d399a72264a80dc30b05713d262ca855d1e92147278ec47f1e39296e4e28a5b121908c638982310e19049e2fb81269fcb3e2c4e589bb0a4e244a7c5cfe5135e14b44824d6986c225b23f2cbf51cba22ca0d0c1a1145d1e4e4ab8b3f12c106a63f281a888c30c2c8154455852e259a093cb25024e35ac6be846308c2166c6b4855c824f049c8188455164a1e4c114861f0832105c59885d700c2118c23285590ac240bc33883e71c62161c2cb85950f6a20642df810b1ec636f64e58dbd13750e2604c8032824f115459282291f16165c6108561205e10641c48061172e049a1c4c419082e0184031846308ca19640938e31001e1df481287b50b7e0e240858333115d2d7e4af896312ce2d7c4b24ea5863a0af222ac79320622c9430f901b0b2a1c9422a866f1efe118c2328419166201842b0902f1c621d1c3a48c4d05ba043c7f289b31d4a26f222ac5d708a9411617282fd11f9410e4bb8c0912bd41065ea8964a07f28343a44807801237c45ff800b100e1cda74dc0091be22ffc005881b002a1a4c74d503d92fa2d2c4a5503b824201d27cbc69316e9206640c8cd383ba0b4c16d83171f2d19e63ca86790ab1115622a8b2519a540e60db82b8a06f257c2248964a06b11244c94f0394323c0a669c419082e2cc403086590ab215845cb8cd2a03f403c3c04ea5937211244da44558f2608a481884548cf312d461044558cf21154231867107fe187c59284191662018403185590ac240bc2c38cd31c62003c28d902503821c946688ea5203d40ce2cb800aa0632c94816cb31205316642ac47938f621e4a810c96d072e254a603c96717aa28123c9c7bd164a1e4c3358416833b0b6c169819d00651e4e810902d0ca21e94603861f0f2633241f38b310ab2161c6289028980f40841148c06a05f15648138560a05b175c33a4c0788322cc403080630ab215840b48cd31c623a8c3408c0705b538ee2fe82be984b309471d502b85aa0b4c01981e31c4d40863d89020873b0e744ac5029940a27cc49a896b189a0bbc5a9502782d217f2812c61305b540863d2861f2036105c33583ff20422794811c9f71666280a810cb250b36165c2ca8725184210642b0806300c2334c2fe800f03821ef47b7874905ba0b0467d501f92fe2f544b348198012) (q (ReplayFast.packedGroup 6 0x42fe65383e70e96281450390bf12a2187c2e985d50bf2213c6fc874900c60b7460d50bf93f627cc50086cd1f5e187c303870d0e921d1c22682fb135a199449a4fbb883a408a6fcc1251f762992653cf370e960f9c6fc8665216e403c79b83e7217e329c74950bfa01e3cdc85c8ca7994e42d285cc5d50ba640a403c881f105e00dc03a8077104a005428f90b8a07f3fcc532855d0ab2047409180650a4211e423b8dbd00ee40fa85ec85b120142ee2ae8559023a11e40324c0b9816156285ccaf31dfd41f64fc8bbb13fd37e63a58f3707ce41f46fc90b5216f161c80f4df99bf23a4a85ac12514ca361c7f94df98baa174c8148015103e00d440582db1bf221aa83ed00f1e6e0f9c653506d838a294a1f7c3ef0b991d2e2e8874aa0c70c7c3984d578012355a81fc00b001a002477f852910493fce2bb8ff29567187c3a3482b91ae147a3a5c65d0e96161c4158a050b2a350c4f989ad1566273a415c65d07ce187c81f882b07ce3f1e7e38746a07f16543a54e479e36391a819c47d00f140b623e800c9f77158c2498bfb1ea30d1c1a4826104551d2e3de874b14ca197432f83e70c3e3d44749874721063eea7a8c74b0cba411c46b8a651c8f40a428f4ae793e224cc501899710cf0c0456e474b8f7a187c32f865d0aee15ec0328ae71c8e0f9c5fd81bd18360afc16e85d30baa0e24433874b071e3d423a5c3e7068e0b6c0929063215621fc43d85250e95391e1f38e4707ce40b46bd89ef084a26a2573c65d0aee15ec032903317f606f415f85d30baa0e2428f88d715ce00da819c61f0cbe3eb420e902d87ce35ec8118a04a053174c2ea8032a04727bc38089f6a02b0c844574daf801a048c2b14bf98a2e14f45fc45f7936a2fc44e24081810212642fb8daea01726541b0894c90cf219c0f45001a0da25fa66cccd91a813f664bd898312f225b45ab89529f5b170428b4f89924a2714537895a9f0341f44bf4f75a1064202791c00713de1d044b34f118b823ff2781cbfb211d3a9e49181cb12b13a6e4fd894918062642723c9cb19f61d244e5482387c208e44114e078d1a26326dec037006614726dcc72713e624d44fd8f7512d5219e12f88669afb268c29789b481030fdc0404d6b89761c12666cfad13212ff6625901e97632ec44ce8531120d2ec6291852712051c7638e85cc963b26ec26c89ca94ef0bbc4ac4a71a02a1e0250bd03f21562812433c25b0491208e5fd834484131e141048b7f1fb520664dc8bf1139119e64b383971329196e4c68af712bd16b60d28b84892316f43a34415942e0dce17582ef123d08a629489888413264457b8962824f2fc44df40818412049c040822907fe0dcc2d6834d0cb615647ec90b50922176c1bd900b0bee10543368bb30cf21c5e79b8f828cb708243d681270b5a0dcc6938561023a0824040865b0bee106403187a30719196e093820906e6196c2ed858707fe187c38b85f71e6e334480787811f4e1ce44f58b3313bd196e40c88228b5b0dcc1048127010208a43be85ad1fb23a9c85a45ad87fe349c60e8d6b0cb616b44338e070015219e30f882f10ce1e7c00a8687199a20bc00a86870c3e1924331881f1b72202a32dcd271ad6196c81988239a4e30741ff861f105e219c00a86870bee333232dcd271ad60ffc30f865b0cce19a43278819068a088c00585a71e452066327865b0bc10dce10487ad0e2e08243d081270bbe17dc1b985f716611c5e38b820886e730742eb90a8841308a4093820906e6177c040861f2052155e2ab8bfc88cb208c7c4874886e708245d8812707fe15642ae8d7d092211fc2fb83732002299423286e78bbe42a2232c12314e23a6c6ab43738bee0204104812703a608845d882290c3e19c423283e7068a29941b785df06e51196373879486e735ec437420984121ec41b9446392561b644964373824e0dcc6938d6b205a08a4819820908c640040318081024e0dcc6938561023a391a231cf030bee02041048bb10c3e0f9c1ff87bd163a35ec811437384122ec478183e7024e40b42fb80810452187c20a90b50cd608741a2837b06de35ec4a689f71406265453b89e484132ec42fb8f03024e40b41148f811a4e35ac788877d024e08a40408bb10bee40b47818f811a4e158408e866f1ad63c441b9834108ca118c08c867107ce003c05e85870c3e165c2ca800b1032075c74f826b041205140c28dbc9e230ffc79b8f111f060d34819c345044640ca7c0d0b5043a0d141bd82411efe19c40d6866f08ca0f9c30f81951f013c0e11485990cf136f674f8f0302161d246de50b58ab21574248811d00c9412e4b18397132141264fb89fd191a280a816c127010208a430f8fd91a4e40a660e886f10463ecc7c4c033006a0b7417282d910e535f6093902903a52ec62eb85f7024e3e243288d7d0c3e02043298c1d0bb60ffc411881b1762202a7c4c5f7024e0ffc5988c1d0bb63e22814c37b0ef9401e0038bde9fb73a444b24f5d931e0e5c4b04f5b934626145ab89569c8f1ef41c64d9d95e6266a37ac9bd13e227fc4e685ff8a4a2872230c2270695105e4af898d072e3d6a1fac98d0d1a2642040c1270452020424c8b25164e2fec32586610cba0d1c09285fe8103049c11483f507fe187c2fb8419082e3dcc7b680630102199c3368655183a2b8c3d09047209242a462585df0232) (ReplayFast.packedGroup 6 0xd2c2d582250011067644b83e7004619d41b989ef03421ef40118373126227944a681a514060f9c4ca900b114e2ee44bf85dd0bbe392c437819d024a31fc0f441a1926227943de89bb129a069450188ed1152218430f8995201636445dc90c31396163c2c884d9205e06943ac85f10e5e0acc0e48405052a02bc0d04c75873231d25dcc9951772259a214c6e10852181a44bc373004627944f7867507ce1ef44988995112e4374406897ea187165486150dd89aa43745fd90e30b36165c6ab822521c1225e44b84d121b9225e50189bb0b0e224c476886121c625fc87285730ae21f4c1c985870eb223b44548aaf0f061b8c5178591112e272c8618966a1cb25fc1a8908aa1c72fec8718a650106437a871cff3044243862ee806f21bf177c4375059810e02241ee4d5980123562251c4a30c0d3bce85b8acd1de53d5e001877c86e7008c1f38373136624a430f905917e216544e1437387ce3d5c30f83730f7a247a1b9c3d30e920dcc181891b11f2216c84150b7868e0d1408e90b6a1bb1a940409070a1b740bc3e950d98d3e0d8c64150c38a72430a86bc309086a10c478a8b132055430e28b85190862038c2ef8dbca17b0d943b94f5787ce187c475874905de0c143de8987217a2fc47ab41c983921b8c30450bda17a255285bc22100c941c6352847b20df15dc24f50658afe074a82cc7470e922fc4290853305de270c4858d1312bd40ce23d849e917f0da445f4b4984722d2263ac8c318e940be205869d0bd93f666f189769e8f126c040415f82be04f40c24b65871e29e219dc0e3086200da19cc3390676241250bc96f0a5e25c2226cb651ede406a1bdc301060623e2011c44d0f6a17441bd8023140228141f38f470cca285c4d64f4786f6008c500861f1e8e36e41bd907114093d1e1bd8999004628045028d1b93e631c674b89508afb1b443da906f12fd0dee2e8844d0f6a15f41bd897f0046403c1f3906e8afb346c1bd844d1e8e31c418581bb057a406c001857d0ba61754817838908ee01745468e6f158531c61f38f4718e2346a7e7c9711bc6261a7a3c44d0f6a3f3c332802306f6187c1f3874707ce42dc666d0ad1e8e333474b88189fa7419449c4fcfa186113268dc023201e0dec68d903099e7259448d8cf312a9346e011900f06f611343da8d1a9b3b25f460489649a370f9c673cc531fb116f62cd855c889b0dec01185bd1306281c500875f089a339c68d81bb203617441a68c8b13f5346e1bd80230b7a17447e74ce7889a16f41bd80230ba224d45038a0113e6187c4fd8faf1f9e1b345c58d9d1331113601185bd140a0f9c68d85d10cca26b430f8a07140227cc4fd8faf0d9a2eec673844d0e19346e2de802320b1329e2b985710fa116f62e88d1b0b7a27bc01189fd0da20f9c30f89f7206619944d48ca710663f4c4e55033804616f45018d1b06f60f9c4bf80a9129a24c44fe89f70d0e27bc368861f171626546cec3092065346e2de89ef004627f4368837b206116f61bd802307ce187c68d86650ba21d1c85b90ad0b7a26e44db8d9d135d435606a8032a1a7235444885929ee33dc44e35099857a174c2ea90989fa72b047234d1b9fa6346c838c3e718e13f4e1bd8f5300460f9c30f90710cca17447e95075925e3fd44f64fd38a9e3f4c83a8747201e407c2fa8c09073e0e8443e88c112ca3fec4ac80930a4a164a838c37b0046187c2e89070a1a326ac4ff8bdf97be26f2838c3e720e2403c3a38c091f95346e2e88d1aa19f147c22e8518a16f16548674d1b87ce0dec0118d1b0c3e19947e383e706f6008c7a98d1b0c3e19943a390b7219f1484866c5170a32235c865c5590ac615ec71850c990b623fa863c7470e9243042978ff6a18324f417289569fef24fc17289589a370f9c30f90571a364304054894712323fdc42d8f611445430682b8979123a24e417d8a2280471744011506197e2273a82fc07510ee01dc184905ca0a7046c2ae4f6185f60c1447d40238046197c1f38f61140a414c32f8c718c3e31c4819505393e624d48308a049ec3008c1bd865d0cbe0f9c30f8f6120a625fc4f789f70db240cc184906ea0a7197c30f8ad705ba40ce2e985d50bf2426415e4f61a0be339c56b8fcb05de3d827e5c9571a2b14bc4ac40238c3e0dec32f865d07ce34541f3802307ce346c7e5893d12322b5c3a383050a5223ec42d89409f97346c1f38ad70e8e0bec17e892111f214a442d89249a370f9c68d4f61924214bc4914e439d6e3c5a6e1cd971cf61d644f88969132e1b4460f4d978f0a1e047ed86d11eb917d68078a7886f717d41bd4ca78b0e0f9c4fe8d97140928fe1c790108cf319e4502474b823a0e32232d033147d0dee2e8874b08ca0dec33289ad140228141f38a1797be26fa1bdc5d508ca174c42781250e96329c2bc8ae30efa29943da837b0b2e166c82c90c11b8511963a58ca707ce11944fe89f7142e3a4a6bdc38f1801285e2bc8e4314c911966bd86650ba6329c30f857915c61df43da837d06f60194232833f1ec239bc2ae84770b0e16547e583b9142d11962ea83e70c3e1194092834b0456414c50b44658baa174c2324d7b994e187c1f3857915c635ea862c3bb0772002a861c3e70c3e35ee3da8d7a9b870d2c6e1819ca1830ee439b50bf869609ac091800a994f174465390bf07ce281430f8c4d0e8d))) (q (ReplayFast.packedGroup 6 0x3d1c00184cf0082151c2bc846b16f21de424f4b7988ee11e42224b638af21df43418bcb057121062bc883f010221043be48438a8e0c8c05b8181192921062bc80030ef21ebe26790328e631df478680b7107d046e0938023033a19bc33883e7023504ae18187488237187c29c85950256046c2fbcf630616145c5cb83fb0bc20644421411b8a7216542bc855d208e177423d80031eae1ac441f86ff02360afc0d78dbc825716542bc855d208e0c8c42d812b0bee1da41bc8ae3023a0ae424a81b700c917de807878319ce0e3c6778ae3023a2102095c5390b2a15e42ae904708f6000c5f686ff1e19049e2fb819d00463dfc1f3861f0e9204ac4a88fd505fa245c42d8127139d04ae1f3819d00463dfc2fb861f0e8e1cc409589168e630f9c0ce80230cde3dfc2fb861f0e8e2d8c3a48a070ce231343988cc916f231b2398c2dd0a4228044f48a070d26060c3b787af0aca06dc2e684cf0e612d8e30f8749133228b4181896b122e26fc42d8525139d1ebe5b187708bef17dc01183e7033a19c43378f7f1c961ebc4e1861f1a411ebe4f3875913be278c36887af1a892f765ee89b28f5f187c3d789451f8e01c44854fc790b640125eec53312151ebe18e85390b2a277c4f186d113ce0f4c64f838f0f5e2f748218517162610d42188b4120bd2f7618e859506da2de41a390b517ba0b023d7cc9f02ba0e3c18e853909fa226446e854f0306010442d811112be410c06d87af06da0d1c2c9903f0942389a2fbcfc707ce008c0ce86710cde3dfc725907120a6187c2fb50538c3e414c4a390b70e91414e4f887590c3e0c744da87470a6624348298d44a18712fc38650718c3e17dc30f87470e920b748388947216f0bf4172890d10b62582838c53909fa27c44f689b50a6624340c1804110b604444b080db20a62274470854f0f5e327c604838f02ba25e42c9836d094228f481f8bfea0a7403c29c81830082044c08885dd0bbe0e2281fc27f0306010408983f1075617f27e3ce4b033a008c7bf866f0ce20f9c30f8fc70e8e1d247be8521207e245429989bca07f165416e89ff0da2060c020885b022604444b4809901b60b944a78c09192e260421a8431006e2de47138d1d83ae34727e3c7590892392c0ce80231efe19bc33883e70c3e2ccc81f87470e922064290853305ba24440c1804102223f1c3c0503f833a2ccc2248e4b00463dfc337867107ce187c3a3874917e22064290853305ba24440c1804110b62c7c4b280db05ca252c81f89650b0e2294474854f193e36741c7815d07460db41f88593050609fc2508ff32176201a81fc4491666187c3a38533122214840208819163e3f1e06b8cb1201d3eee74b89449e9f264c613894a9d470bdc47d4e4b833a1efa6c0c9ff132e41ac4c04bed836e17742ef8bec9a432fc44d948878a66221a5eec11d01712de60db81af1fe642ec53290a8966726e422489bc912f272422489cc833b1ef4011819d13d228141f3861f1eaa1d1c33589ad0a5e26fa3f1cb6113951c7613083468e3308641a246a7833229f233ac00f017115d618e81b70415134e6f1898c833b1ec40ce400586222d045898004835b0d3c17b83d8833b0f9c0d6819d1c9619d450144c59b0224e210dceb7216d06760d6819d0cd60f9c10d89ef14061d643c284c512fe20343f144c5871e26ec4d484c5172a272c0d08896898b14c429189131396216c3de867886e70c8c489421b833a0f9c10d866b0c3e3f1c2ca8bdc8437008c0ce83e706e619ac10d4373898a0dcc0d683e70f7a02444b8880d130d13161b981ad033a19ac1f3896f101a15d210dc61f04350dce0ce866b07ce0dcc30f85951f8d0dce0ce83730e3906b6011819d0cd6187c72589a9035a26ec4fb89e5140608162048b32835b392c5018759004627940ce866b13520f9c30f89bb035a08144a68d2f0eb225fc1ab8409211615c42f888ed117e21843e882911152067c690872e840b1c647258587040a17740408ff309a5081672581ad140606742c3897f1d46020c3de820521bd06b67258a030b0e1a9c38c81ad09891c7e371860904a61e0a0d6c5dd129a06743ac8285035a0dbc4ca8b3d0bba159453290de8d4f392c4dd819d0cd626a401189e513de2de438f819c86e71a9c1b941ad844201bc0d6886e89a7134c03285df20a621ba38fc5870e3d3a8e2b28a9d0fc539ae4a4835712f535b66b681d08437086c4d04e4b833a19ac1f3861f0e8e3f1c19c87bd10b63f2c5168c7f930a14bc4c3471d8cd60f9c30f87470e923f1c29083390f7a3fcc823871d10b640fc46b8a0d035e147407f8b6c97bb1d1c7e385210672344c863421f80f2121210dcbdd136506b60d6821f049108160db82850aba3c7404d812100123a8c10d82bd1c3208141e4826a97db36f40598b6c977325e454e898e914f052c032471f8102134c38f88a6953739ac03244d389a641c21b9c375050a0dca453cbfb06e613167f981d286e708840db8248833b1ec41b983e714060674262867593de27dc36c8e40898b26ec01189e5140627dc346893113de19d430f88a7132a2a6c262894c953727bc4fb8d1112ce0c245b58bed18d1229e01185870c3e2a6c45389ca953727bc4f289f71406224c47688a910c2163c2c88f4f073228bc5b3836521b5229e29c8fbb0a2d225e2ef85dd10dd068609290b51536) (q (ReplayFast.packedGroup 6 0x1ea402c812708ce199433890b91032187c3a3481988be11742a6851e8ce3016433281270ce227fc4d5800717bd1ebe00390c68ce3016433280230f2a1ea4338805908ce049c30f85d32172153422e851f0e8e1ebc0b38e6d0ac615dc24247af8ba63d7c0938081090a15dc7b785f68ce3008c3d4807d00fe0f1c01187a900b2199423381270c3e17542fc90b90ce21d1c70c80b31fca1eba3a4c97912fa25bc4b98af312f51d1e0038ccd0e8d19c603f8abd1f32235c2e085588cdf170455d44678ba2016222fc4b91d0d117604e886d0ac6124c2ae40818bf2158c2ac85fd0aca1dcc1a682bf0101061621a8ffc81033fc47f5903c80b3001c011861f0f5201644de89970e8e3df45cd8a2d0a422454689896880b3117409380070c3e016435f8f6501021d1c30f80070046049c338866f0f521d2416e85211a4206143ca86cb0e0601ec22f8ffd16c620646738fe508ce172c7788dbe88bf187c56041858c3e148401187a9030a2fb42fd8db6830b187c003874905ba008c0c28ffd0a32325c561845f08b209741e18c27041628340db8ff29a4327b44ef898f17ee25e202cc0230f5211740938671000e187c02c86f90f1e1d1c3a4852105ba325c7f28d211b6e28b44ac8bf112b536de00390809a43417406c805c992f001c28c8e2701ca036c7b14c71931a39744af405980461ea422e81270ce219bc003861f0f2a01643a387490a423f9416e804118e217142e580830ab211145988b6298e3058c0888dbf0786389a0b1c16302d604425f6c00721090166093866f0ce2001c011861f0a7217740c290cf1ffa2b0c713845f04ba0f0c3a48f6305ba283402c81af04151c1e5f68706984f15742e68e3103022a2a5f6c76f0ee638cc349835113252e76004800b1b6e206a5cac7030f292ace14183f088bb008c093866f1536132c3d4845d0d7e020433880070c3e2e645598b950ab12e660038f7c972b12c43a38b638a42395c7f24ab39ebe404a54dc435192d117601181270cde187c2658fff08ba117c21a807d08fe001c52085630af6171471885fd021641e2443c9ef1e464232420c3c1216a01d2415c14107151ebe0038ab28bef17e471d855c8afb0f0c6ab4273937a14944e6424d8016003440d41d3800e3dc20cec9df13662e544e141858b5205ac0b38563219e20aa09ac5df00ed04ae7a68de6824f1e94011406f824a2e64037407181ae00ca02cc5a90a8236f406b90ce8047049c3da802300b227a44f9819d14022814093866f0ce20f9c30f899900e204ac6388a0507ce06142ca8539026a17da0c2c9bf140a0f9c8304135864615e48238b63092a000a095c9990c3e31c44df89fb0af22b8c3be8bbb15f22fc420e85211e92273a038c059133227cc0ce8a01140a31c409383e7004606743378059140a26643388a9b122e2e6c4df4059824e008c0ce866f0ce20f9c02c89e513be278c30f807113c204d448587b50256263209ac7b5131a3eec3da861f0646294c0e2898d18d22d5c1c782d312bd028e267846a80e3278c4ef8071128a1ed474b898c80e321043da8843131a242c1818887136501660ce807113fa09cc0e98059129a049c011866f07ce187c3da89ef0da226545f689950af227dc4f786d1014616540c2811d0ab9028e48989bb13ee1a144f788ed115221844e58fe5049a2dfc1af84d905ea27dc3b089ef11da21842c88d51026a028c8118c2718b5061634285950a721574091818521861732012c5ef004a17b2139c07113de06744fe81d3024e0f9c3d786b10afa272c41f812d0d06244c47688a910c2187c4dd8fe5049a1ed44ca424d89b217b420586d1018a316c387824d04e61f4421487dc8afb1654832857c8f5f049c2bc807113de06744fe80230cde0f9c04087af0efa1ed4759900080e3074c02c83e70c3e01c430f83e7033a049c02c81d3173a34843a48e9705fa1ed44804d219a4226e25cec93f173a23ea690c139122101c64a380711219309e1298da696f3088403741d3824e1ed40e94a3b84be064c0f6457f824a01e20e9c19d0afe074c4fb899513de403c011866f0ce2010402c812707ce187c2bc85471bc631a44bf838f0cf2216c18b8a3b068a3acc26787790102127c5bc846a947720a44478d33041520e674b894883a7049c011819d0ce219bc1f3857f13de27f44ca81d30da201042a38c27107e20e40c0814912fe044c3b283171475309e2bc86d101021ebc7598bec83a715fc4ca819d13fa27bc368812707ce15e4613883f0d622fb408e81d30b2e166c6ab82250691309e09385790ef915fe2bf805907ce187c6908c268aff01640ce83e70afd309e4c78c27128d34863a48ce710b62832673cce71d2e4202673c93f17e22502626c83f0ef915fe30f8f4e8237263c17b894680b3049c011819d0ce2187c08d89ef13fa1b4402c8383063a15fc3be8ce7103a406c8184059833a046c4fe80592156049c4ca89ef0da20f9c6268023033a19c480d819d13fa27dc342861f1795016608d899513de06744fe86d1024e008c33783e7108201645f64ce78d062f2a626c37917db378c4bf4b63a08e125481c86c29537210c420411b824e1ed408d457f863a0e0c81c857e8237049c08d8023033a19bc33883e70c3e2d8c83c40598af201847ab805f1de62a6c0e98261044e165c2cd805896c7187c1918b630006) (ReplayFast.packedGroup 6 0x1643d080808f47262446789c68837389c00481448103020402c841b0cc22f7a040cc4b00b2106c3318081199a3f040408c4b00b2106c3318661199a187c3d187bb1a1e309c7dc86d1188202a448e895312de072c85847a3999a020402c841b0f7619843318c4b0c3e3f9c6138fb918822bfc3d185d11fbd1e8e26c8c4b0cc61984023835701521e8c4d689351f6e26642a4831b084a0bcc13a83df1012142a57fc29113062bfc4b74c41927233144a847a386ae02a46b944d798820e3c6828dac8837393426b80590f4619b462185770835135e02c87a30cda0204666861f09ae3d946688e4f083a1eec67089e713563e9c5238e3e99c304ac71d4cd19136312c631900f19a227844f18f671341334644b8449134e3c2c71f44d780b21e8c3368cd11de6106e20d84d69887020466680590c3e338444d861f1a66310c2694d339e0a27a451490429887187c4e489b913c6269c2918409188635e40c184bf1b8933862ae855911ae3f42668c0590cda0204666861f19a21eec44d84d39896338465c84d313d133866648c4b1392280442e88e91372278c4d38523081217b48438d790d3e12342b98d931c5d3346041855911ae2fb62ef851f1e3600ca3d1cccd010219fe33f87390f463e9a33fcc271f8238ec5f6867e998b1b448334c27a0ae280226bc4d7184d318e66889e8984f15946668f651ebe020402c861f184e19b45ef876f1135309e30f87bb18c61ce482b8fbf1c762fb62248b6381522512537c26503d9291e4ff86d1140d28a64f186d113d1135e02c84d70cda15940408ccd0c3e3d1c5ef9087113727fc4d58a07139a1b4451944d780b21d4c26b47a3940219fe6e589e889af333404080590cfe1eec3938d0f20ae428c22484d68cff333433980590a8a170c2ee85df192242a406a90cb008611fc23580e30889135e8498976883f410c4f4428da01e1b344fd40e180163e32040ce4d083e038402c80810cc6333430f828d09ae36e450044d78e4e403c3dd8e4f083a36745dd889b12f50a3602c841f0102198c3308ccd061e353c1468be3037a32440718d4f061e1eec29d8f991dd2135c15d441f81c201640408661199a3cac62580e11ebe016404086630cc2333430f854f083e28a45b18c4b19c2403c5378f8910661eec44d441f883e28044e789ad106627ea20fcc4b1ebe403c20f89a50f060e3c6998d28883f3d7c625867f201e0c3c3d1841f12e61e043c186bd01260e84869441f884a107c5dd897a883f10946f1841f018220cc4db85231c5626da20fc41f0f7626423d1c687213226dc4e381b51f6a10942918c19192119fe80789c915e2269a20fd06d150103862e88081999a016420f808101c2281c7d389ff13ce1b4433f866d135638fc20e8e4e8cff03844f38ccd13fe107c0408a070da23e9c02c86730a7e145c20e8e22851b0c3c5f640e1883e020402c8ccd1c7603844f189e90e721b4472b408180b2020433687512199020602c8ccd0ce614fc8678517219610d421887a30ea609ac2ef8081198909ae1c488ae81c30164070866d17be107a0f5c4091359038620f8ccd00b2187c07087bb184e318c22489f5140224bc688896481c319cc02c853f0a2e10c421a90cf1a42177c86580e103d60e2433d867f202a0f24135828d047e090415f441f80b2107c4e687a10e7e333450380590f76360220fcccd00b2291c7268c4b1c76107c4f48af31caf378c3dd898c9c9b1e8402c441f948e333402c861f1c9a19b420f8cd1937e26b42048cd09c9b333471d8c4b148e016430f8c270f76395c6314c2780b2333430f87bb184e318a523c059148e1e844e1873f199a278c02c89e90f76134e36884d312ed291e02c87a100b23a1c3368ccd0c3e312c6648cb91392280445288e913723cfc4d38f0b0812148c6a685ed1af22bc4726869d098e1b8c5234cb9889226fc65c89ac9e8f1eec02c4f058d2611244df8b37135938ce4b282971c653bce23d85770ab13a1e02c87a100b233343dd8e871c7738ec4c14e8798963484736cd0f1caf112484a4e4b8bf62662537c92f14de2592126c009049938ee852897c984f112461389f49c671d943974df3984a1cba353c6a70571379e78a902a9a430c3c2ef9091192217741c44ccd8f6e016264bc41d0e01309e5b58c69038a0e3c6944bed9a9e2e3a1cec39d12e12f7e29d90cc96c724844d28d1112ad2d86731895095e73c144f44a9b936e1b644df47338aee11dc2ac4677852e2d82093c2e112990166011812700b22a6c33b89fd13ee280c343873312fd19be82390cb0cdd09260dc82489537174433b8a9a957b25fc7c98a02953701644f2812713fa280c349897f00461cce2fd87a9132915f6399857d0f291f8e2af87e2945b06ec70c4a0d93220bac4b1486d930e1c6c4c4481980fa3e823d7ce59127d1d1e121814100c9016602c86778f36008a338c61f1f650386867867101c2389a338c5dd0066433a2fcc9710e3625ca233c30d01d102067b7848480b3008c3d4812700b2119c0408677000e187c7ba8a9b219e1174814408180b2049c332800721a2049c2338671010217de03e807b0e050206093846700b2199401186710ba63d7c30f85f90f5e020425a848500c2018c2bb87a9071617da2fcc059024e119c33290b90bf219c43a38e19061602642fe82d50ac612d46f947478046)))) (q (q (ReplayFast.packedGroup 6 0x13143d68c41040a166462585870f6e41a2620c2050b321edc6204f058a8a227a620c5d120991316262898f18821eb44f84c4193be17ec34987b713d9131626287ad040a16646208cb98ebe1d945034c41840a166462585870f6e31048348cb89deb1c4c34a803c9cdb40d44c64cb9840a166450389e9140232e43108545156a34848574c419cda31045ea89690892257a620c999140e31044f44ef38f6e309a262c2050b32312c102859912a2161c2624ee983761754756c2150422096c0f64e87857206f48314e85923e29b44aa4e6d989628043b28d969bcf379c2c38e230abe27bc4bf8599140a1d9473687bd15aa27f2736ce231bce16644bf855f0b0e281440689948a1f0c5c2874e578bf62642711cde70b32312c2c38e2312f227cc3dd880d131d388e6f385991896161c7118e4b93061eb46bc87b71c95388e3d68de70b32161c3dd8c4b053e388c09587b720d23ebc50086931c9b17444f44e4b95aa25f2717c009001a38ba719c009001a002c4124e2f801621ea711c997101a281a6f9c283037235ca6f3cdf3040a25fc3da8de69be737cc102899512fe27bc2af87b113fa1e6c8358a04894b12ac25287109c0315cc27a4ca58a8e13546524df3840a25fc6f3ca030ebe0a444e589bb09b2157c39746978d2e37660d385ee86b70d641ad4d3d81ca3bd252ec30114b9020600780808923001c248423b82de08ea0e4c739039129b63168fdc851b1c2c14640cb86ee34f2064c73f058e032c0648a6c8cef1d0c33b4c758eb231d21adc75f06b51d36003874c84131dfc1044dcb8e762b526c0c7391b012ff63bf8bfc9b83001c8414ce399c641da555c73b155536e61848de697f310f45fc4db38eb63ab26d6c0071ec536a6003907299a701ec6694d9f800e3d52403c00d100d08ee03d823a8feb1d0c3fa4aed8c662bb236dc7390db52e760068b9c88531cec21441c98c4e0722411c06310450dfe186837e9b3b16a47424c1f8e7a307a655c007195502460038090804f1cec0134b01800e2c025cfc007173d15d61418574851b180c1464d939fae29920a1c143010504e6003813896a7188c5a94bf1800e2fc2684c73d1a112c160038b0491d7001c47541fb83ce07ea67bc00719ed2e6e0038b9a95df001c5774a1f800e287a66cc33719b1286614f8a189af31dfc7a94053848e014a6b9c3291bb10f7e043808907bd343e4c78a1d13251b6e1cc86e30f11073e36d81cf0c1108163d6820494b7273c4f989fb140220cc4d6479d8ef2321c00146c394b62582269c4950d850cee29f85190676145a102c05909a60814727853b0f421eec20e87570f6e1e7418783250ba2343c393900f18a625e44be8953123a072c3168cbc8f3b0814269853b0a321e74682c0e320511e7626987b70f761e842e887271a0a1e744f84d059a0a35cc4b6893912fa25ec3438cb69ae7403c3938c529a0b25447e689828c1b18b43064ce199c218cc315892e99c3269c3168920991717540dd8215042209fc0f64af18376406a102c7bb040919fe36c8c00840b081433f479d9b02281a102c05915e2081418788b70eae1d1c3ce42058f421edc6258cc9040a25e44b68983213e25f2102c7a10f6e08146b94af189a61edc3d08cc915e225b449c83610ba225f4645897a95e31e8462580591a0a22dc67087b7040a263c4c9893b133234e405483190eae15144c2862b15e108163d084d30f6e174410248b78a9222da102cc4b040a4132682c4d30ba230943d08c4b1992341479c872e9a0b1edc3d08d051ae725544cc8d39181134163db87a118963414699c20513e53416682828d1bc64132682ca0112ca3a4463489f499c326bc4b9898912822bfc48347d9864e1f62666c8190f2920ae19787d889a7134c41587a11c9e10744f389f10f6e33165038bf313fd20ae3dd84d30cff27344f8873f0f42281c3db8d8089a71eec3d087b70cfe134c4ef898d13d228a46e044d38f6e3384269853b0a3203043db80590f423334393882b08921a4c725482b9402264c4b2882b122238044a58c43864e1d5a415c2e91a11134e3dd84d31386277c39f89770f6e1d7c3d089e9145240643c144d38f6e134c33fc9790f4238ea269c7b719c2310c3db8059198a38b43d0867f09a61d5c2e085491055331662187b71e1e1e8465c8cc51c662802670c9ed17ee263a621c75f0f6e310c4f68c41131d33461488da8988715143db805918861e84666c67f0ead331679f84491a8519fe18c830f0cfd310e3af87b718862724620898898873c3c2a28c430f6e01643d08cc5151239b2662c4d90ebe37ca621c7b712e226cc4dc8bf7130d0ac62f582b087230e446214c5585be0b8c4804c43852e36ca620c35118c92d165a28900984f2ccc4d94115822a3152046c29701191d1e05c82bb057a3dbc3a3482b8aba02e415e82bb212206dc41540b9813604fc05c4bdf865e1d5a57fc2911a55237e4e18941124a367c4e348cf928a1a144a4408181c6324202cc0810f5a0162404c68511bd08168078de2810301643d08ccd010227c44f989ed00b2187c40489eb201e1a1c1028663119d081602c808113e220244f589b50c3e277c57f866d040a268a57fc059010233344f689f313e220244f5900f0d0e187c467c92b17161eec4c74809810227c466689ed00b217444ef869312f21eec2fd898e8103) (q (ReplayFast.packedGroup 6 0xff44128c1312963ca44a340eb81d601ec03f8073017e01bc62587ad1b5e03b47b88343104a1d646e18587202242d479540ed8a8a19b4020832f1b2a172c6df40eb80de03b43d68073017e15142ab811901d6201c2cb84cb216a12f48548147068e0d140af821d1fe617320a3cf371eca051c2e68565201a36bc625900f0b86209464d45c3932e0e5c7cf44bd899610bc81684bc8aaf1eb405f8f03100e165c85a852b8bba1b9a076c073017e01bc62587ad1b5e3ce47b88343104a1d648088f03100e165c85a85df0996165c3ac90a9085e2fbc6514073817e01bc2a28c4b18ee03b403d855700861eb409a8fdf201e01cc5cb80e880e704d47b2807f0a8a31dc16d81c500e63f9c30f852a826b08942ee834b024a04d22abc8b706361eb430f82d305aa0d540e280d5215217747b290af201e14ae304898f13da2e2c49540ed8a8a31dc29587ad207e201c2cb90b501d203b416d452b8a8a31dc18d82d301db06540f440bf80de15143308e2d017e010c076807f0ba236542e185bb14ca14ac43540ed817e38b42e880ed01d6155c2cb905281db40fc30c90b50b2e002205fce2d00de151463b85c500f603b47ba8125013e02fc38e4f758ba6175403b45c580de151463b8e2d01d6155c2cb90b50b7b174c2ea807881d7166c09190b501d605c42e285bc9e07166c2304e2d8f5a01bc6258be71c5a3c0c03f85d110d60044092871d1b0e0d2c1c680611c0f3fcc2428e069e072f9c3d68f031eea165c85a85d110d53dd6006800b0e6e2ffc6f8800911662fd43ac909d00293c0e2cd846120a538b65f386610a8a01041978e2d00f636fc2df90b501de0512716c28b03da06c46338e238f920852037c7b700dd381e1a085609a870d1c1a2811d024a2d248474c0b848a3c0a5e2c9c3128a13647254b7b99d2412c1cb8e0694b709140e14897939e25ac44b8950843329941118219217601da2abcbf51dfe1cdc45988210fea358a295d0b50c3101be3a2806f098b388c262406f8f7614ac2db806e8a57155c295806f0b0e312c3d68c271b863e122abc06f0b0e312c2ab8f870f5a425a44dc31916f62b0c16a45578a5601bc2cb85dd0f5a3f542ab85df183a42a244bcc13122d14ae3d6806f0b0e312c44b85d11e6e407c6a1852a912f01bc2c38c4b0a9217448218047112e3dd47c348978a920c6c2df811101aa40a240fc89713890ff648689110892242a037c7bb0f5a312c40f889b07fa36bc0378f371c5a28fe80888259eba3f6c1cb8a5a80df226c2ef882514ca15945e2806e904b177485443fda0ca1eb440f8e2d1e6e312c51f9065103e2e5c3d68f3711360ff48548197032a0d2c16d882505a50ff67b283fd181541963d6881f105d39b6736898e94b711244c6482f8bba177c8548125216a158c23f8fd4903f207c1c787ad0ba23cdc625901114b5207e2e890b50baa207a412c31b1059207e2e9882f104a005440f887f109e4186212862b0e0118662ea85d3205218620a8c15107b538b64f98c631c5a27a282fd00f1605417609185bc978b0d345e2489b93e2279c716889a9b5f25ac71d8960978b1dcc3ac8e7b178a27a244dc89b13e111866d78123216a118403a4daf80f601f46d74bd194ca15dc5e85053a16a21aa821c32f196540fe09183bb1b0e3fcc2de503d94021a4c4f44e53928e25444a78e5312892a6e54d89b4a073216445088e50fbd2146428889911ba1f7a81bc0370066147a7dfc0dd06363efc0fc4feb85023f460ee82129f7327c47f589e68e3b1c741a44bcd93e2253c4cb8933179a25a26fcc51901ae40a26a7c1cb15f50ade1fe83fb1fa106466fc86808103353c1878081171e06447dc85d321222d2405c82b6a06b1a344a4503381ca389a7e8cfd10ac540c6147839720470b7c6eb501583863ab27f5c62514f93f5e28b85191fae10d47f55013851e34aa57ec32715f940163369001865e2bf27ffc663064a3ba27fcca8115862a7a7f8c7ed051531de18c8c7699c333844f6892b0c8a268a7f5ca8b1c73158c71c855c9fbf27cc4cc8fdf13d13f9e23783f71bc137fe1dc8dfe9fbf280449a89fb051a3c92467c8cf12952d6616f8b58817f052405f4f759eea3d747ba8bd720953f761cb8c009faf145c28c83f91516158a7eac3b90776201a7e6c51711ae15627e3c7270eda370a123c24707192c5606e8b149a9f353c06e831b03f2169c8628c909f7f2b0c16b4fb9806600d416b4fb7872e326a7dac6250d4d3e8623f85609e5f06ec7974f998c5a3fe27c9c3bd16813e2649a828d18ad3d9e7b389f2856f0adc1a44f7d930e26cc4dc89bf136e20244914f75a01e1e226b8c12500de37e42b145af9082002c6b885ae984f309c4da4f71a14e281a6fcc47b17f521ae2ea85d310d60054417880b14da207a66fcdf9024a337c7a882b5013d3d9e50089fb12d629b449a4f6397f6306c15d81bd016e01927aac39918d1305e3f68e27182e22ca7a9cd8704553d3e4b48be713553d2639f84270c0d3a9e49182f312b23a9c1478afa8d2f188434b40c9851e0e5c16f80c89e8f0f042d748419e56049470f45af8246118403d85af1b5e210279cc54b17bf19b45ef4daf890236ba795c5dd0269392e3ac8ba8912f225c4e14e3ba06e25a2613cc27137d13163dd82050b32312c2c384c51c9625e2620c7ad12f226043db8e3a898b) (ReplayFast.packedGroup 6 0x3eca0f1c3c303c60b6a71cc31700823faa716c0411b29384e31e892e9c0f24cc349892e9beb181c4f84331866208326efca19141e25326e2d0451cc223ea6e1c4b107f238e22fbc5f702ce1e52656c3291959086610c8e129ae30f040918d869ad728fc7984d43812a24c269bc3f919b9337e4a5863512893336021846c995f25244a58c8d129d328e32c820c992f1a4c7ca4c559e8e355a60ec9f1181728744ff4ae195c225825f7c98f13e217ec4bc4bd3861a0b525e8c6290c5e269a1b9c967110e0e441b98930979b0a140db8214979333847984bc58c4618bc4d048778c5221da5cbca0b1e612de61428215048a1c82570cbc3131d29fe50e89ea90ef19044d145a985ee3e6a10fc5a900fe10fc43b8f1b043d29967628f9a949f19044d046378c6e279251fc9ff0c6a279a477cf1f13fd237e53288ab8bb6119244fc9f713ca1a34501489b8c7618f4490489793fa278c4a58eb5125d121686584851c720184718487f83be187243bc6fb1999087e10f8e3490d70784145421fa05a176c10f484f87861e52417c62b17750f1e40c83c71586377a3fac7731e9a35a2382c93912da254c3fa88fe806b00dc01a80770c3a175c3824615864e22aa309c3bf1ce517163d082cd80de0b342ed85d70b8a048c0b788248207173c21c853f1fce146c3ab8103008517163db87bb00de185430986570b9e175c2ec82cd0b0e16542cb85c5105e0494004886b0e3920be2ed85d910fe213c39d882e90d704940048e810f5a0ee42628ae11b0e381a2e2c2cd0b2e165403786150cae161c627882f024a002438e806f0b9e175c1a687ad0b8920be2ed85d914fe00545bf884e8c2b01bc2eb85db0bb20b342ca85970c2a11044178ac304c21872417c82f1d3a187403b825f15c120be6b5826315c201da30ac06f059a16ec2db85970b9e175c2ed85d90a8a1d5c3d6882f0c2a00dc74e8125183a1c74693848508e6293c262482f88e211a40188b311839209603d84bc900f2d9c503474b932e0e5c4b44717940227a431b89ac8dcf1dcc3498f6a897b3d4c1a543158a92410a166c7b70f7601bc2eb85cf0f5a3d942ed85d9059a2f4403b8075002a213c43b87051dbe3a7430f865717163562166c7ad00de175c2e785db0bb201f403f86bf00f2049485a8a650ac60e3c1e784b509620b3430f86570c263a0418a42cd8c3a0b342e08756862b04d425e852b1a923d943738a01062a24d2373c4bd1a923d9479b8a371a6912f625e8f651e6e1b9c5008999171624d2373c73b0f0517167b285c48d93278c4978827134d06460c889b88d7f10fc72746198be60a9c39745c59e6e1dc409a45c3934e1b3c4d2452b9a6e27a2262c061195d12f646f89c8856f08741a4426184d21c12102c00d001640da0d0d04b1935064636789b680df1e8403740ed817e039e713889a817f0c646ff408180820cbc0a2406f8f7601bc2ca82050a76146472787ad0f6e02fc1fd80e7086a2ad4040872701da36bc7b881911e6e28fc7b341918bbe35c485440ed8ba2117443540e78b2a0814727853b1f9a235c2bb857b1fe6158c5fd8125211e06cc01b40bf80de165410287ad0a76146472780ed1ca6064421a8431034204645cb8037032e06547638e2704c20e3c1dc872701ce401405f8f6684c342fc1a2834b04821d2a0d0c0c10bbe20bc85487271b5e068406b8c55051e2f4a0c8c06f0b2a08143d680ed1c9e107429d8fcd0aca098479b8f650ede3e9c5038f8f032109860378595040a393c46b8563024a1eb407685df105e0adc8544191935627c471f89e681db165429d85d501da37e419d85d11fad03b62ca8e4f0a76146446b8563024a40a2037c745098a1eec03740eb81720d22039c3fd122901be3db8c4b00e603ac076806f071e06443d68f3720223d9a0c8c7ad0ba2064425e8bfb0d92017c5bc8c0a832317442ef85dd215204946b885970b36201c70a826103221c72037c0ed01d601cc0378d43069a0de45fd8f710e2e12f62bb847b183a14aa037c0ed01d601cc03785d10fb23c14435800f024a361c66f41479e6e281c4cb905f12d103b6075807300de151462587ad061e40fc44f80ed071e34847b28f37202227cc50089991f1227a209aca0713ce27fc4cb8933101227e2076c06f0a8a0c3c3ab889f0f5a0b4c16a8d4317f60dd42bb84cf11de1acc15e80d501fe37142cb8807205604d420684790d7e41ba075c07300de151455a407380de01cc075814701da12f41c78c4b0f5a36bc61385570686207c3ac84d90b86326c6a58a371a71170e5e286931c96252a0a3c4bd01d6051a25ec0eb00e60e3c62587ad097a155c2e187590ba240422e1c9f3133225ac4a88bc91269155e5e68a06897b1eb403780eb00e60e3c62580ed0ba23cdc808889681db1514020832f02c60f3c03f80ec81d701cc1c7806f0a8a312c1dd83b918ee1eb407588070b2e20bc05f8fde81d701bc07587ad0a8a31dc021807307720eec1c78c4b0cc2174479b84bd202227cc5008999126a3ebc1468094897b27c450389ff13f237c449984cb0c5a325c23840eb80de151463b807307720eec1c78c4b17ce22dc3d6861f100e165c4178f65017e27cc5008999126a0a345c540bf9eca403c64d89f113ce37d44a74073817e01cc07581478f5a309c6d781471332281c4a89013122d051e40f8daf0b86))) (q (ReplayFast.packedGroup 6 0x1d222fec4850f521e9430985fd12e63a244c445fd8f521e942fe8993130e14946fc8613090a17f43d489870a4a22aa513c91f060a2402455c7a50f521db47af85cf1e111bd601e870c8bfb184c3b684851ebe1e9410c85990bfa25f41a886f505ee0c0c1758301129625943a488ab1f06414c2de48ab8a262e523a4c5cf1f051bd63d2871b137117f624287a90c26001c10c868711561bd418183011ae2367460e876d0f521e94513859900b21ccc03e85fb19c623fc48e87490aca132c2a380411d0617f45224d9d8a4a1ea43d28c8d0b9e367237ac613090a1bd26b8c6871e5522ae34386f505d60c0c17b85fb1cf224e447f903f12a51bd63438f9b0a4a3caa242c7a511561bd44db848513e9343e34c8e0a8deb22ac37a87a90f4a184c6878d71138a26244e48a2305ba0bac6f8895a9ae31ea43d28525136a26e483883bd14460b746e14d0f91561ea43d28d711a1d37e650e898e9ae322ac37a87a50b3235c47cd82dd05d60c044b2892f077a3e4c85a80790ba62e5a6b8c6130dea22ac7cd82dd05d635c46f8c3bd1b872e842cc90b5167232342b2834d18ce11926b8ca1d12c122ae37a85990df63b4c45587a90f4a35c44ad898913920bac2e78a1f138535c63d487a50a4a26e44c3895905d6173c50f89b291571bd437d85991da61ea47a586130dea166437d8ed30f521e9445585651f3635c459c89929ae30bac59c896491571bd410c807d1b2622aa37ac2190dea41746b88ff2982f26dc29289c68f4732341a68f8c8deb1ea47178eff182e3dac5fa4613843216643d287a90f3626f44ff861313e218a437a84670bee37c43d1906d10b624546b5c5331e611e8e2cc87a3096b3b4c25a84b91e22411a309c7a50f3627fc4de85990c261e6c3d282730b9e35aa5f7c301160112164e385ff13d50efe09c891084331e943d4879b077e27dc50189fd132a1a1c83c879b077e280c3d289fd043227da233c5990aba370c7d643bf88ce1e9403d8599077e0f0c4278e7304ce39dc2428fcd1c6a145c2908e47172d12161df846710b61ea43d28485145726e44c98b9b122112163d2879b077e16641e18e73109e099c5d082dd090a086451544859eea27fa1dfc4670f361ea43d283bf1bf212145fc8bef14b12fe6003897d1326259414b82eb16d22f0c060852115752fbe003868717de18a45dd8aa7083a3ff255ecabd12b1121603d807f0b322fe42428abb0a4214f45324df992d2265c4ff82eb1bf23dd651189f09bf326f42cc8613946a417a1dfc7a90f4a166430983bf13ea29665068a2b944627aa1dfc7a50b32184c03d8467077e42d437e841d18fa1b2c51589ed14b23dd45054ae18a7a37e252cc0070c0d28ae3d287a90f36166430982190f4725a44f8899714b227fa37ec599150e28ac28b44678f521e9437e855f15c21e8c2338f851bce25327c2cc1d1e8920e64c8883913d53d164dc89c919cf264c7d4894a983b30743148ce6983b26d47c289c488cf16644278267078601ec03f84668f471664570884f04ce098c36583c30dfa1e6c3d487a517420d2c16e8cd30f4627dc4f78a0313fa2654498868701291e8e7d58c1d1392271449286290f45307638d89b7136a261c50989b91e8a248a570c79b0f521e9457089f7140627f44ca8687183a41e62fd897e983b2b844fb87a513fa1e6c10c8a0295c31bf43cd87a90f4a41e4513d08120e2149460e8ae1144e25544a98ffb0bf5289e2928a26a0f31bf43d487a520f242064e4898912b629644e250798b320efc85a86fd0f521e948388f750a4a2e5a839c9891cba256a10cc599167232342b2834d043141c64ac8987157b284c72e46fd8f361ea43d285990c261bf442785cf1eca2af483890770a4a27244c489c320e6256a83bc959130e26e44d990738c6a3972838cf5f1ad63c267c18d9d9b3a0d444c68cab132536764bb8cab12f9085e78482168d6f1adc390421f80fa10fc10f84771b393f564ac89b5130e3f544d9506d88be206463e506b81b636b26f4c0db1bd1329e191820c86b705ac0b38dc3150d0816004820486b30d64653835aa0d32f0c4b44609800e27fc31486089ae735cc0c681eca0cf256c1728940a0cb2594172894aa0bf401c4d55053922224bc822c0b3145940fe1e28bd2a06f263c5ff8b9b078a2f4c48645fd8bfa28b2816c5db115d40a60dd86009f1b048c1e083469e9726445e18962847308e41154e2b83760c8c15c4aa39b322a8c387870d026e0e12289c3c51e96144c7c64bd381b22f4a345c02f005638ac44842718d1609c2806c993200b3dac4b24f9597e22242709c6410c862482663cf9513c505560aa89fd1c26278a0aaccc702aa24c27efc63713fa293e4f1863b134d18de527863713513f5e4d4840913c93a360088e8c9fab188c72e4fcd80fe12140f180769f5f261c7cfce5d12b13e5604889a6949f18d45274e8d88623a327c4c0411dd13e1e175898c8bfb17f42ae4a1585d628527c2c11b0e35119e233845d05b5119e169846705b53dc64b28cab12bd38d61fc8e34951b358c5468d589ed70bac38d4f5385ca1c6a066c02b01993cae2fd89709e532f144d18f1f8c76277a78dcf9b137521fe32c887e97a32f444d1864113d90dce4bf837313293c0e57c894496e307845b84dc39b86158a74ecaef12153a061158d529cc301041074e3f893a) (q (ReplayFast.packedGroup 6 0xe0c2138fef071206dc103806507e2103478a842f1951028e2a383290082028c0c18dbe804700e401140a385a219b4332866b0c3e034c2a38329008205ac0bd8c95016e119c03180a308b2125c2c084b58f52114a24bc16d0b99028e0b58467092e0e2420680a2892f05ac233816d0cca004c232448589b613644e04465899e11ac59285cc884f06bc1c18f1285a3034c2a3832900820b4403e80db01b2322c21380131bc9109e2a3832905a205ec64a80b701b6034c06c804100fa365475681b7099e0192168c54706520b440c18c9485a3034c2a38329008202cc05b80ff078e0e24168846f085e10c471380ef04fe3f421e3c013035e175458b800b078e10d46f042d1871210340f8806505060b42069c5470652010432c85b308ca034c7138437084e11bc1c4840f1fcd034e32c8329008216cc2a380d302d605ec03a8c95086602dc238846f092e119e0f88ab300c911960ef827f0425114e1f48c2717e23dfa168c45104260fc416881ec88a301fc03d827f04262b0c1f844278652010464a847108de05fc24b841f83e23b5c03243e9903e273a1e3c03301de0e460d781d904210dce5f889c881770ca40c180ba86b732ac50042998ad22efa102c51901b6081214bc2971c2201ba14bc32512a226fc18c896b051e0cbc48b832b13321eb46958a0684330d845d241eb85e2287a0a9c9890a4a261a0a1c52b083d04864df81eb13d1020e7eb89ba80731e8401c4059937a187c32486551eca279c59b89aa807304840a1803907d21e6c4bf8a030f52054c4ca403982861e6c10c897f14061ea43d281210b3200e42be85d706b6109c3c78d571bce25345e98fe50ba2157c4fe89e51416325a01cc143043225fc3d489950242259c14b80391aae0a6479180590106030406d8b69020b0ba4489405982861e6c10c8a0312fe259c4dd89cb0ebe19da01cc1430f3608644bf8967052e1ea44ca8a030f4a27f4090859900f61be43ca8ac304ba228c498829900b23c8c01c808301822da416e82e9078e244c0208105219900e64f7896712fe26544dd89cb1bce0e444a6891306e6329c1e381bb007201045058fd71352109429184508433050c090884118a9050e09087a50f521e6c10c83e9028625f44ff81531325050e090821908fe0fa422987a9028626244c385250bae37e2229c5990cdd050e09082190f52175c0a1845282a72a742b28a40828718a41f4859900b2054c0a18733143a2a9c6e08f8b0ba2106422f84911f89117e2658b4688a704842eb89c5136a149409087a50ba22e5a1f4c47f0b32177c2b185dd0afd08663d487a50242166410c835b084e0fa44e489b91326144c070871b05ee0c0c4a58bd31221038600680e087d3048410c84270bae1ea41f4821e884f16641ad85d70106039410243e9824208643d4842707d1110e71387ed1519109e213859906b6288c17b83030bfe3bfc4a0903f120d109e2cc835b1c5e0f1451182f7060624fc5e9890487d316641ad85d7136a271438d903702350d6e37c884e84331ea43d2812104320a641ad87a50f521e6c10c859900b20fa404190cb0902109c4b4895512a625841a8862920d6389c37c8c7d071e2b0c12e844319e5109e2cc87a50f52086402c83e90106432c2408427131e18a48358e270df231f4561825d1fea247c221ca2305ba283c7628213041a035c0d78030884f1e943d483e90106030400382eb08a61e943d4821905d6288c4bc40838b322aec54385390b82020c22143e987d2256c4b085ff12b10fa61f4821f9312087c4c343e9957a0bac0c2435b937225944c982eb17f20b3e38d89c88533175c09042199082175c2d78f47001a00245ff80150c521f92090c2cf024227dc3d287a90f3627f44ca8a030d0e086414c84b520f10a6610c8467024227dc3d289fd0f520b3c03e859920da049437e85fd083a10d44f78f23105e26a210cc12113ee1e6c50187a513fa1a1c3d4899506b627bc3668d4302420a644b381210f36280c4fb87a513fa1a1c3d48995059e01f410c8db3167217ec4a6856512fe0c2c6c98f9308c90a66090886111da26ec4fb82cf0f4a27f43d489950f36280c4e5835b13de157c1f4829712fe0a6414d875b00fa22a410c8b39191a343c461856506c6364c3e887c1084e2eec7498a0a87d313646f5435b824227dc3cd8a030f4a27f434387a9132a0b3c2cc86fb0f2a0d6c1de907886b70b3c3d485990df61e5440c81210f36280c3d289fd13ee303446f42cf824227dc3cd8a030f4a27f434387a9132a41e409089f70f36280c3d289fd04321e8c6ab428b937240144e4421f8bfe263a0c2c71b1d75048610c85990f4a1ea42428467051627d416781851322166451a821f1ef608145e1835b02ca04844b18a87189229d2167c7a513ea119c3d48599024a048c10285fd096a2962145c48504320fa414541858bee081455381848517119c3d487a50b32184c02c85f7040a117c8368c7d10b6061429085390b82011482384b1150e0b3c168828b179106162cc81852199184e23387a90b32087c102835b02ca048455d8a870a4214f453a8c4914c90fa624285990432119c0918205024a12d437e84b1208e159421d80370c261d6c3d2876d0baa0fa225ac599096917f621f8aeb077a1bf2242c7a50c2612142fe89b713ea271c2928a7f0f4a1db47af87a91862) (ReplayFast.packedGroup 6 0x146c0b680110132293404e80e30b9e161c6f085d70086080c0fe8b2b09763b94004826104c60d2c0a14203802229047f28a0f0a42145c28d816d0b9e378402185d70132293404e80e30b0e1acc15f8ea505ba080c59586cb09763b9400482611f92098c1a5866d1492000c52788210a6641da527c91711762452524cfc9099e32641ff8f33180e29245ea8b5e949b173c32886ef1bc2187402182031db9291612281c094833f9421c8a0f8672244c4dd85311351223e44789d0875b0eb41a248e7875a002246fc9bf1167401c4d648ab922e0bc44b541eb85e224420a1cfc9028633545008a05122e07ac4b548a3999e1e02447c63513ad220e0b78c2290f72a1456f8f9a80f301e479848738d9e27f231bc653050e083203bcf151d1501d603a807680f318dc527407780f201dc004486f937e213e2b48b3c9097273c38d89be9093060c2a38cac908326ec2b489d88ddf1bc43778008905f16244ed482194063904502481b93ce18e4499480b936618d44dc43319cc20cc2144c23705111ff618681f88fdb263c318891e8017151c020800a878f10c41e3478987860f145b880088f0f39144c342578f02095c3c2473792d6256c62787fe8e670f1400446678b12220a221c07f079d106e28c853f0a9903d639c80e101ea1e120a2c30f057503ae15d8b4901d503d63b186d113ad039e094871d079e0d1a070c7890e461e1a01ac04114c500c663589b2802b15c43478c10801b0de4578400b89aa19ac23840098012355c01a80f48013002c004800d1baa1e8439b87bb17ea389c0738d631ff222cc1cb80e11dfe1cec0058009001a1edc00a87590062173c55c8bfe80631db40188d590f421cdc3dd8bf50016002400687b7002a206c5ce8edf18ad00c60738d630f421eec3db800d0016002401883251fe2198c32b90a881cf038477f87a10e6e1cec0058009001a1edc00a8e270fda039c4398edf05b60e3c3c187591ba9039e3dd8bf501c23bfc3d08737072e039c55288da81cf0024005800d0f6e039c3d0873701c23bfc39d85c501521ff2073c0e711660a7c0058009001a00c4713841b10420cbc2a4814488371e8439b87bb17ea0e5c0708c131dfd09363b1873281c314ec07041f58b0e2f52070c00d01c100de16f88ca806b0204290800b001a00240188e2710f6093477f85230a4e38cc41080350222106c0c18ff90c2a2fd433388b2806b002c004800d006200dc290808110f6093477f85231c66110c00a8527104200d416e832d06360c9c1978bf51166358c6ac82751016198432a881b17fe06940fa480b8102002c006800910f6093477f852710420c6c459832d17ea00c401b85210a4638cc6f085cf0ccf01bc46d86670f421cda333c5891b75110e3338d9a849b003429080e18012002c42540818886355a01ac5210016003400480370062187c01a8bff0102355c317862901c1020601a8bff0c3e1484005800d001200dc0188e270f6e0054310862b0c5a0934719880b08e231dc7ff887b010220842938eff0b7636f201ac00b001a0024221886f0f6e187c006800900161e8401a44438012002c713800d0a4221246fe40e181c2366c71940f59f3603d42218bf481eb3cc430f82dd001a002c00480310fda03d45ff8a1d0c620384547880a81eb187c16e800d001600240188e270fda20bc40580550422005407a8d6305ca1f6c439482f801a002c0048cf705de358c6dc88728887003400580091f362f0c18082f7088621ca40cc539087214723f2c88f1052082a3d1c4391fcd0f1e2a080410646036c06b83c7006d1e3e06b85db00651d6e73f8bbe8e930c6465947338b12372a38bc5c513b91bf668689868d2b3a847134677915e026476a466f8afe22ea2bec915011a2732242c57d090a26ba336cd4119b24082334cce912d118fe66b8a068c2727444ed868d13a917f671484f70b5f26ac20489e68b33102431f85ec8aff25741cb898a8afb121462f4575932e15a44c345138b4214ec28c44c98e7a1e0a25ac6691511125e49e8b7512dd119e5ba8d690ee111966c38dfb068d109e62990210f050fde7ed899312962d644b243d1872e2d621dbc7610ec62752168c69511cd081e31d8f3082ff04844f48a010e2e1eb45e78a06823306f403240ff883a3772069c34d03e5028e2a380a281770ca40208d730425028e63780bb0232028c06d80d701a60b4433680230a8e05fc09480dd0652010410383b704fe099410581af01fe00ca1dbce2707a210d41b683490442089c0328033081a32a2103c3b71c4e10d41fb41198176151c16880d30146199406d80d70cd60ca402080ff0066081c0d78f731eda2cc468e8e270f52046452643f78b62145a0bfc329016e05fc64a40ff814610c406d80dd0a8e01041fb8e8d08d612bc5618575099e418a05dc0a301b6035c2a38329008202ec103843108d6133c07f441f93fa27bc52989f681ff151c19480ff192a05fc20f40ff865202dc07f8466840f00cc0d78d1d1c4e10d423584c903e20ae205dc0a301b6037406b80d30652010405d80ff02fe081c713841f081a00cc0d78d1c840f01fc74c8013081a07b42ba80648177028c16886651eda036c2a383290082325405b8467081a0e240d78d1d1c4e167423240a380820ca42a382d10146035405d80b701fe081c336866b0cca187c06984b4840f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x275c4f1899306c200d44f6876d140207cc59942e1806a2a9c3b681b3059a272418d806f13ae2f6c3d08a010b12101a166c31b0a9603743fe8c91161e43120d9c035036601bc4eb41b3954e25f44c98a9d01df15a44dc4035954e1e8450087590f760b844e480351372148c4d380ef053e195461188b71fb60fdc281878481df18544a54035806a252c30a83270a9238440238a8713c61eb44ff87bb134e1e8417089c913723cfc2048b8309ee15a405089d70226043c166818102fa06cc077800f115d00d63dd829f0f4228044c9803513c626e419789d70f5a172e71089fe865f1e845008c23059a0c5482b40359372264c14f87a11402308c61a83ff0812269c2a587ad13fe38844eb82cd20ae0cbc3698035008225942e58ee1006d30d617089c909b213cc553829f0f422804611856913ae1524166849720ad0b865a787a105c12d3e69d8a6981ae3b9a170c2e115fa1fde2a18bf885c329d44b2854312960a3c61a832d169e278c3fb892f008e0b840d28a691c0930d653a896512960a3c500854313263a4416f87ad1cf6375a5fccbf90c22035c28d4c23800e27f450087390e761cf44f689c912ca308c53ac31b0a86344c512843f14ea05bc7df4a75962629d2611ca010e7227b46118a010e7227b439e89650e76272400389fd061e26e45ed89a70e4614ec5728b4f0c3e1eb44f189ff0d4e0d342eb8f829847173c00389fd14021cec4e48bdb129626e439e89650e7227b422e86c894eb29d428a8c4897b7001c4fe8bdb14021cec4e4853f000e27f439e8b9118ee25925edc0070f4227f25c8c00713fa1ce439d89ed1392298632a8102906b066441a48078f6e19ca3a3c9fb100e27a235fc6ef0c39070e32b8319038516e649d839712a1125e1978e1088cf195c03f81df0c3a17643fb8440852f0a5c197806f0a92384222ec65706322e442ed8045038720d4596823f03850a5e3db85b900de00e416687ad0f2e1eec22e84970da6119c2a2829688cf3d943a38467130227344cb808d12d1119e2338c22892f11743dd87ad1eca16e401c82cd0f2e1afc6118a6117b6125c3a3c74712212f6e4c389bf12e2340c0c88bda94c327a44c6852b1a023f623a3c917028623fc4838a611201125e24b84090e8d308e49d8d4912a224e44a08a618e76378a3a3cda116ea25ca35fcf6513ce26f44ff89ab0b5e298222ec74700de14ec2ca8abb0d7e117260ec7bb1a691d1e5fc806e8b730c940378a5500720b343d685b90b821eec3a3855c981b15140224bff97fe264a569c039153e2a047378ad2980f0c647084bff940225f44e48911011a25925afc73d16be257a5fcc5d90bb601d25fac58717f91e5e3cb80390b8a1da23cbcbf50f2e1be666d86f913f12fd61db89fb0ece27725e4c7a114012ef63a0909c977709d41708e1c973b1e844f94b979cda265a5cacd8113e101ce03989168df31d9c4ed46f78dee1be40044b7193321cec4c4439d873a26fa5b4c28f05c2353a5afc93712362564413895681bf01f403d8708813f027c03a403381be00ca5a3cec112f61dac4ea4b2b938a16244e9412f825e27421f6c3ed0e410ed6496868d12510dc62c48e4081ab001c48c8cfb05ba33e417e87b512661ef449787a9126a02a448e83b511f2060c586834d06de0dc461a8ecb05a603545958129168e32344964b47968e17748154b479fe63c72595c34b0326097c0f485d709792c361f88b0d046e0d12586cecd05a50ed61da83a9126a02a448e4adf94fa0aa427b4abd934e269482d8e16957314ec3ab4ab38a862ef406e85bf0a312a9e3d689fe837f17540df4a8f816e0c3415d4a8d96ae256205ac0b500e916962d185a4950f0c9c2a48b4e94ff1e8429d89bf049a26ba52dc3251e0929163db89b891ef0c9c76447f78cae40022d2c5a500111d5629d8aa5135d1bae25b816d001112b60f0865318b21f6c0b588f71dce176c30e80e301aa1bac256804516f2070c10846eb83c2194c30e8ea100120a047f58ca308b6296c39046e9862e2c321afc6e90dd60022157c7f7055e005c159829506be36d2369c659063215143ab44a38c421b4c251870c89072a944e4444380fa110a20dc94312a2391449f42278cd60cc2075c2270bae03aa113c07f044a0d141348227057e177c0e08a450bba018c67a85c50905089e05c871c81d7089c07582b8844f29fc1878a871692089c15f85dd00ea0e2404d83470eaa00240b7841b11051d5603e8755079d2a1e1a283491482059c54580090eab16c43aa851894ff32d41b6832101d5298e1888aca94b30ee46fb4a4f80fa01fc1e64a4d9c221c2c2f187bb0f421eb44cb8e7f140e3e9c1f4891513e21b443c087830b0e0e5c6898e3a9493269c4d589a10892268a520c349068a059c1e744078f6e425c0378e7f0f0a177c1c782d5080303541c5c5dd00e906ce7f082bb115e06cc1c540a589b614c471484f3080e02ac05284008ce3089c1a4439f8dc60e7c53c42619f02280a0fec9110a5a27220b0c1610b99050e48b86cf121d02764888533137102667f28a410a42146c28b85950b3e3b9c507809d0cb214845208fe50a2e146c0b6801101322934071800f0b9e050c4f289bb13b207f450289fd1406080e3498e4483fb09ac3da83328287283c04e86591fca1484520851b01c633ac338409d8a4229047f28a0f0a2e) (q (ReplayFast.packedGroup 6 0x1a34485497b92f60594007497ba0a205940944881936e39144ea483d95b21b846ed483b85ca0a3c0ad44238dc2108a3fac00714a11f7e2c6839b0f09117678c845c8a0726043fa893889d31eb44c086a309d2173c28144e98f6e25f42748bbf12ed0e561ca817507b903a618781e501d113a6274897081d30b4c540816b01d113a6281800309d21f7c32a86150a8a1eb457287a111fe29543dd898112a62a7c33689830ad225d43b489731fd2149c4a9873d0a06109c365883a8fbf1eec28187df0b9e25da3efc7df12de102428184e90a76295448e87b712fa35942eb897a906b175c14b47df8a06173c4b9896d0f6e25f4001883d118a22044bb87ad0f4226044c185730ae22aac3bbc73b21b21f7a274c0030a0624e4274864f0c9225f44bb87bb12da28e465844e99272140c27489730a761e843d685d9130626042b48975157603043dd896d0eee254c336873d16b11dde28187058bb6038a274cb47184a15242748cb111fe0f4c022856912ea00e44c187051272140c3bb88350f31309626c89390f5a26042b489750072260c39d87bb184a22dc7258952984b140c3d6896d130223fc382875706321dda274c4e9168f1eec4b644e98a0615143d68981000613a445b88ff18ee1dde49c87990b9e38da3b4c439211113a62b489750072260c49c8953184a1cf401b84e90e5d140e4b8806f12ea1da43dd8c3b168e140c3308979000615143d089830e721b446208ae5084d140e037897512e2140c3b4c5691961140e037897512e2140c1a681f31961140e2818c41061e1edc4be87bb12da25bc0378975168e25e42828f2f033206d448e8c910eee23fc3d080dd0ed2260a620c0030f7625b449c87ad167a2602281c7bb0f6e25f400189790f42254c3a08503130530ee3db897c968f1e846204769849a25ca357c5331f35000e35180030d5331ac5a346a393020cbc01c8b088007000c3cd89828007000c2e889768007333c2bc80030f6a1eb44bf877d0d4624e47ab847b208e25cc67489708d470a7c61d876880071ed400187ad12fd000e4b68cd50f36260c66786a912ee1a8c4be86af107e336c4b88cf31272000c5478cd699e70bdc38d8b9f219225ca66ac6a912ee1eb44bf895319aa1a8c50f897c99d32fc466dc6350f6225f23b4c765199e35e42bc8f5712721eb44bf877f0ed21ed43d8896d12fa0bdc2e88a1f12ed3366292897299af23fc1818a1e99ab0bac3da896c9987078416d44ab895609443ee4cb98a5e01e265acb931db6077442b47a38a7e2ad402186550f4532c63d68980995318f47984ca78b42036c40c4c97918600543e88c750dba29e2645c63517e11f7e63e87df188b0e6c6224c7d8dae0e643c14c6f85ee287a635c0390ed1317e4af863512c931562ec85db07111846308854c908327f44208b3898a71d047254c498efe3f1a284c4fd0a1120963bf909680f31d1403c421985e608622fbc1690bed1ffe2978f30873f1d941cf47158e761eca0e7c0751049049639d87fe823f1d040e74075823e01d2071c0e300e902c60588074816702cc03a40bd824a01d204dc09b00e9004600880bc82530044094400f801e04a2074c00f01d117264ff8715126516f62cf85bc86730ce479845bd8b7a172469e82d48b930f1456145bd8b7a10d472345bd8b92038c2de4b3593fe24cc4cb87158e2a26aa549c9270ad2248a3a8c575131517262e4804500fe01f45f182d5166a2a4c28c8eef077a32440dd82b918921e7c3a88e22989306ec15c834d0a4200e43cd8f6f089a104c300861f1e6227644dd81f3140517263fe80dd17260f141e18b350b923bbc2ea81e9208a01d261ac4350a8214725edca1b1f652eee4da8a2313712e9e09c890c970705cc2e64b3f94463ecc318892e90df39fc4378a0696671d2c3c14b13899610d423442cb800e0b2a587c5211e6121be4b48a471606265a3c9c03512211e1e3dd898a8d871c9c22286c30aae1e1c4a8893512d62eec4cc47878e4e155c73f87870f26352c36885cb18051e4e73f87828f0f34e43c146c38d861d2e3a58a068d8739fc36187871eb916e62dc89368f0f15fc3c386d1072e025448d46c392a227744378998888b27fc01a894b122225944c990131371004e00984448a133c3c36187930a122cfc0638902953f330c480891f05da255247bc58912b60e5c4c447d9936a1b4e6ba8c108907120c50045cb9aea26d2241c48313ad140e3688426880f281c7e0873b13990fde5898b4100e90e2e4df8bf1139d0cbe65c8cc913010b8616e8bc0836704941c540f58306151c2e640e78a722c3a06bc2d7032a324201ac5490f5a1e843dd8a01184600d40d980f51b2e00d403789d70366039c1708a01154a27242c3851901ae32c2170ca011846404207ac03500de275c50080e7154a272407a85871a2503d601a89ed00de03d450040e785c2252c5008c23137200d403789d709b6039c4d389ed071e3f6c54f80c101ba272421285890a190b864c98a01006a01bc4eb85cb137106ce4ff875d1cf600e44eb40e78f763ce43d0892f006a27b417089650396264c5ed8fdb01ce218c3ec894a81cf0b84553876d1cf62804497803513da25944c981b313c60cbc4a5832700de275c5998ee3069a0aec15c88f701662d24073807b14810cbe173828f174d0b865538be705c2252c3d0803500de) (ReplayFast.packedGroup 6 0x1c9c29d8b9705be0e5c6eb82c71cfe030455d40ed8a7610f476d859d01d918463d083430f76172c32b8611172a281a308c5c70f420d0c3dd85cb0cae394c29d863f1b5e3b6476d859d0c2118fe2748291065e00d4161866d0c36408c5cb461b93322fdc4f445cb8686171c3fb86728687171c3d087bb0f5a400445b8343140e429c2abc5d702690d0e3d085c70f761eb445b803520020d0c2ab85cb1332254479683610bae1d1a2e5ca570892172c49d89471232175c40489488b970d0c65b8b97123e175c0d28b851321155e4f48945131a32dc4f343439eca175c3938e531b5e155c3498343131a24a45b489de8b8f171c29d8035208622dc2e787ad0f761e842e545c78a76410c02380350f5a1eec3a985c701ba1e8432485cb80de1b0c2e88727028e3d9c7388ffb0d0e24b44f58b691321171e58585188b7f1a1c7cc453593a614a64da8f01131d116e4f889ed0eda27ac2e58b38814b15a40524419921202b44d843f5928a252c349812b0f760fd44a6894b128a1a4c3bf8e53127e39144a18769200e24f21fac9451232148429d8ca912990f961da84e90efe101c1f286930f7604aa1f2c77f1a022d8a1dac77f1846415a116c77f12762dc405440558eda33d43b6822d07ca310402a8cbf0eda0ed43358c6b08b629a41fa8b9b14a2001c3b68419062e0c8c3348a9f1c96144e273803688330f946208cbf18d6116c26a852114d20fd45cd8a51008211cc2928cb1194a10c420c806300c201543a28081153e144c0878111159e16fc76d90148a2731ac22d85251962148453483f5173629443ac876d01ba40c43344081886210d40208521078e043c08880b302fa06bc58b808088b729a41fa8c6b173629441f28c4100aa32fc3b68f311f362f0c30f849d05ba0bdc3348a9f072301041c884d50a8e329423983f301664354087443d8b42373a1f2c76d0e0a227c67b876d088e0154382889f0f3e3cc212ac60b04aa181a0a8c39b02a10ed65a38e3e850314945a940558eda33d43b68055045b116c31f405594d20fd43b680550cd20bac65f868316f60a0472e822d0c3e310426a8c9f0d961c841368132845b29a41fa876d00aa19a472e861f178614841758cbf0c7614a429a8da3196208b41da428194d201541fa876d0cd22f0c534805516f60fd43b686690eb22bdc2c38007155e144c1408cdb188a32c451a8cf718810a06534805516f6327c1fa876d0cd21d6457b85870dbe3de46208a3519aa32c202accbf0d061db4140844700aa0f9422d863f087a171c1da8b470c36347421e45c78ca60a1c65085d9187d144e34e868f13c110f61f28cb1197e1edc21e445b8f4a32fa1f2ccbf0eda0f943d2863e87cb116c1f280e505b607841da82810a26039416a82dd0b8d0f9622d8d2b03f60f9416d45c78eda186a22dcd2b0eda10fc22d800902de193c0f08b4701ca1464290876d0a26171a327cd2b0eda10fc22d800902de039465f82d705ba146429087b70b8f3e6c44f445b9a5632fc341876d00f60f0c31f8d3d08b632fc3b6865315e6193c44f445b887e0f9422d85c70a3134f63b683c30c7e3c9c1c78cbf0b0e1edc56d889e9a5732fc02a8ca1076a0a043b687a50c7e2d1c3db861a9107176c2ec80e31105328632981e10c392bce140876d15e5186e6d1889e80ab186c65f86ef00aa32c42d080e50a3d186e3b68cbf0dda18fc382889f0dde015465880e50d96186c65082da95e70ed45a38da280ab32fc3db876d197e1bbc140889f0a520152441c61d03ce042221ec3f50eda227c21e8b19050110f63b68b4706060bdc2ed8a51153e176486a8efc8503310465f87b70eda227c3b682e119620a045a3843c90a71bbc561861c88b71bbc7338008887b1c6c63542e18bb610f421c8852850332fc34181e105020b8465880e50872220c16d42e1997e1db434183b30632227c18b82e114a10a060f08ea10ca20024377828109aa1c821d9c1e11d42194462c87db02d60024377825d1fd621fc22d872080ab1db42238f9b168e078402a80d90dd23bf41d98a9f05ee0fd202ac76d168e0b7465f8a51008a0c0c02a83f48f3f2f1478f46378b56169c0044417882e15246c28cbe882f1d1420b879f0a9201bc31b8af29a3b1ee465f4af38eda18fc5798e410b0e344c097479f93be1db439c879e99eb1c1444f479f8c6e18fa382c7b7197d18de3cf8cbe882f1db444f8cbf082e1e7c31f44178eda227c65f87b9082d10f62ec80e287cb10f4382422d8eda2944233843f087a10e4686866919ea400416e822d113e0f94175900303b626340d786369a1b0c5c6744cf594a21db467a9001113d33d667a8a5099ef14bc6354cf588ce10e46208c6b0a5e3e6a679c5a1001129a63de8cbe88cf29a428d43e5997e194c528878f087a1db416e8ce90cd2400444f82eb20062634059817b0a7a0432116c76d0cd20b7465f86530dde00242ed81df0502119c106889f05d6400c4c680b3036e0aec1b683e504591e3e21e878e99d303743ed4cdb99b6278434f903899b71a44346885099ab149463548c78b22231a658c9c70d1a270a635c9b70d1a26ca620c9a50d1a26825a3cb470f7a3d9261dc3b107660022612cf150ff92d1e7b28b471266265c18087b7113d2d1e1da8c25168e2632612c3b50d1a26445a3c30115b3227c3db8f64953f40d44a24a51921e))) (q (ReplayFast.packedGroup 6 0x2c0c6d742cd972e2a74274830f06760b3452f8aad1a510d0e2a2814713e2279c6448cc4858f0fa40978b2b0b1211244ed427188921a4c369422d8da239020d0ce7f0b8a0cba0a3c7bb01ff17443d6822d028e068429f80430cc204843cb806d0b9e01bc1a182c710ca22b4478893313b627fc4de8997122a27e47d389f109b602b4316827101fe1d3c2b58567100d03fe27c80ff20f90b1e1b882c713250dc61b885c11df2116c4c3437188b626421a1c94f127e250c7388e44845b06840a387ad02421744036822d0b8a101c1b88343129625044a1871512910dc64ed89ff139a1c544fc43438d320d0c1b889d686870d0c3a88b45130d0d0e1a189b70e2a26c21a1c3611b660d0a34cc9af13122eb44e044078e762e445b889cd128234fc4e3422d824201b42748407076a08b46f1873b128236cc4e341478242174403687970cc21eb41ca85cf0e4e051c20b8fdb0f0519263c188f70afd120e7ed84828c8b133c20884728b6b324c4d743958a8a2b920d0c7ad0ba20682146c9b9136e340c5bf412182421edc50041218e160e54726828d0e16178c3b685b5024213a22dac5b5137e171414c89dc8b6b1db4293c5271991152e1a283bb0772002229ac07f00f616d2293c5c51cfd06861ca85270342152c3dd85348b87173c0374535806a2f9c41585cf0f2e14d22e0c9d51b66262a2a5c54b088e3d3c4ed873d00de171430a8bdf1f81149e3dd839502fe2f9c4ac89b7130e1cf47ee41a1872a00d40d08ef9072a06840bf8be7088e3d3c39e87bb0e9630020d0c17f17ce27e44b187bb0e7a06821cac395137d11061928cb2872b0a344fd8a010d0e1db43cb876f0ad227742e287bb209905fe3dd87a100da0cb43b689fb02fe26fc59c904d0ad21c5a196c06d0f420a3218dc7891d150a363d68a06843302cc04f417f979201b60368aa701d31eec0c8806d0f261dfc0748d491a6a2bfc1b0897d0b8a07cc14640e9a01e173c036879301d225940bf89c9018e064429382190b8a332c1464219806a1dfc3dd8bfe82ff403c0bf83250a7638420bfc77f0a5606440368035201e1e8c2e184090eda3d9418d40e982fe2b9429d81d50eda3d940bf8ae5061e06440368035201e1b2c07482190c3a078433b8e4513ae17143dd85c115a508660368035201e07543b68f6504321dfc295817f15ca0c3c0c887bb0a8a170c0228441081201fc435831b94ae17b210cc5d9201d07562e7900e80db05fc0ea87570d9e1eb44fc839500da0754322892d065a0c6c69a904b043119163bf817f188635221cac06d0d9e1eb44fc81d520863d9414b888083ab1524036c6cf0f5a27e4807877f0f2e0644036892d0b9e14ac14b8bbf0ad20a32036c17f201e1b3c32487bb1a6a1dfc0a188e511421b5436b86030f2e0bfc1ca82c315ca151429d85c3138e191401d87f704ea01b43fd81d4872b1b3c3dd8d3512c61b5c36a87ad13f21dfc0a1819120960bfc13a83951ab6396c81c86990ae23042324c1910d9e1dfc0a187ad13f23524324856913aa17142748e6b19a23072324c77f0d9e1eb44fc87bb1d350a364eb86cf13a905fe3d6828d0c921e7c0bf889f0d9e1f644d3828d0f3e00e4324852b1eca187c59b8190913f0a34324879f1eca27e42e284e90f76395a3cfc28d0c921e7c4fc87a113aa27ec4fa89e1040606423cfc7a1051a19247b287d90c3e14ac3cf86cf134e17b420489b88f3f0a3432487d9135a1e7c295480783361f423fbc73b18890a363fb900f173a1e8414647f7a01e2f223ecc655201e2f2432a900f0fb21e844fd47d98caa403c3668b9c8f3f280452189be82431eec090417f8072280414689f30caa05fa3a9ca4713e11d1e5048fb288bb173c22e47058c46175c4f946c38d861c742ae856109660022361c12314cd19a632c8b2c8c9f111c65c463f87321b7c3c1419b8fbe1f7436e819a8b9710944c245c78b8e172c4a645c78c7e1e844a885c70f6e175c6a4463f8f421edc4a88d4b0b8d186e40387568b9723ec49d8b9b127d171e2e385d7126e1dfc2dc89190e7a251c2e5894f0f56252c316909a8b9724dc3ac84c88b8f1dfc2dc89370e7a1e5c3c1445b86c232341b089b7068707cc4ea42c78eda116c6018a93058e15a44eb85bf13a90b1e4dc85bf136d04861a18a0081db03b429d87ad0f7604848218a87008e0b1c543853b20861eb401a87a115661c9c2e881470a6b1c9c7b38417882e255448d896112c63fec7cc4417a0223d741cb8e85209504860768afd0c3e1eb43dd87a10242195c2eb813518c604840768afd0cae1eb43d085350b8a39fc3dd8035082e171c2eb8f7c8b8f17146e88a930ea215a440485d713a9105e2e28327136627442b4876f0bae105a090c5350b8a03b457e861f0f5a0c9c3dd803501e21e8433986110e4e36bc0908b97072e172c2e389df1452326a2e3c5c5006a112434987d88243281c4f48121179d14d60768afd0c3e1eb401a87a10b8e309c29a8a0713d22dbc4d6453589d21e842e380ed0f5a0c9c57e86730c221c9c03787bb006a03c45cb83930b96326c36885348c232c5465a45cb8f5a14ec27e8a4d13cd171e29d80ed17f22bf21a1c61b140d03b63d683430b8e1eec01a87a10b96195c72980ed140e26644f48693146e0b1e3d0806f1cfd03b62e387a106861eec2e586571ca618440768daf051e) (q (ReplayFast.packedGroup 6 0x2214369850f800e143a369c7bd11491836016802f0c1a183c450460d87a222a417b83d111522edc2e8889887a300b430688990f4222c41e88c5b11490f4636987a10c1a22643dc888511621ce4016802f0c161ce41ef88910056187c3128627111221d45d5831907a221f2369c7a111621ce4306889907be2244016802f10f2182c3128627111221d429f8ab48c1b1cfc36988750c1a1edc452460d8e7200b4017860c8e7f1e84458460d8da21832369c3df11221b4c43c853b08811b4e3d688ad0f4222c4301888d00de22542b48af50f5a300c456450d89fa1a2a1efc3df112a138439f802b005e1b4c454850d0b121b9e3d0812087bf0f7c45486d38e7e13f4446868b8a4a1a2a34cc6230c15143e016802f0c5242821efc60300dd0f7627e85230d150dc64ac852512b50cee1858efd18aa0aea179cb090ed6276a116cfc3133a14bc4d7408980f601f42a58a40810f05ec72a8cac810b20bc4e64067989e019a035c0690ea228e436940698dce3042033c33b06e101365df895e809715c467e4049811223c40338069009601ac024804d07ba346404288d50e7e021c476806f11b20bcc47a85890f6e08b447442f3810e1e844764085810e23b452680851172021c47683df064a22f416e82f3146223221efc08711da019c034804b00d6012402683dd1a32021445c87a10f5a1edc29d88f511e223a4659844910a10f760438a4685e7021c44f40899102021e025804d00ce01a40358049010e21442878635011223a20c6c533015a1d32043c3df010e1a64474408791a2021445c865f031a01ac0348067009a0124025871b1f3623542978533119a22d465284391a321ef404340898f4a23d43de8089119109c60608818811309c4460818d072e4162043c8c905e609c4460818d0112021c1ee83970f4a23d2179c8e90c520bcc4644699831a288a287c18d1f650bce1388e5d118109c60c68f9b05e61eac34c88c9031a021445c80dd04e23b6c2ce80090a1e0e3c82c480783060c442a386651092010464a8df301b2191403281490296114400484cb19e203d23d5ca5f11690f561858610831b06341ea88c105ca0bc417588bd116a23243de80851172028c46688e90c823cc21eac3d5116a0c0c46486998f561ef447486991b3223a23d5c85d0f521eac47a43d5831a0f5447486991e611eae36786d111ca175c47043df8b9e23821eac2dd031a0f5445e82f714110f5604288b90c2223541ef87ab07aa23743fdc5d507291eae79880851172187c1c888e90d3318a431a8a0511c10f7e46880851172184446a806b00d2019c0268049009628b442883d517e2187c31a839111d10f56466863b1635063616e808511720634464830305d60bdc45a88c1117a1844179c80711a9063641580851172063446082e505e222f405188b4831b201c46a80851172297c45a808b80822e8a042c08b11da019c034804b00d6012402680851a3218c4798808b11da063418288b50602232417788c105f61fec45e418d831a019c034804b00d6012402680851a32022c476863115ad063604588ed031a23a447a806700d2012c0358049009a021468c86311f660c043d388c8831b23d40c687a91191063604588ed00ce01a4025806b009201340428d190602288a045c7a111ea022c478808500ce01a4025806b0092013468c87ab1a0e23a2045c18d11d2019c034804b00d6012402680851a3218b4044808b0f4223d43688712831b294404282f3117a0f7c468806f11b207cc17388c105fe22d416e808503de0d341ea83510a0a231453383bd11ea2a9446a864b031a2e4a1efc2f3117a02140f783df20b20d341a8838f118a299c46083970d31299e2828d29031a07a403f825f0a95297e29988d094a31ee44644a3186c20f7a504c7bd1191021650488bd146223b417d804b00d60134034804900ce173c42881a50c7a0212526c7ad11e10bce1b082f307bd28265048a4791da28c62eb8a310f6e23a2518c04b00d60134034804900ce40e4385817f0112022c388868514092826025804d00ce01a403580490b9e21446548a0905de0c0418288c1119222d43fdc8070ff623541bf88cc94133ecc31e8a058b9e237247bc0550edd227e3dd88ec91031eb4476485d8f7a23a2415c7fb1199201e29288d08ff714bc4684277849e09da3ecca1f14011e8e11083488f3f0c7440e47978c5235aa3c9cb9b122d1e2629c87688e9f14f458e420d8622083238bc9b90d2626ca369c9b30ad22742362c8a910c228c2195c32b19651a663d088f48c972e4c36281f88c9306ec1a6901a8c2b1c6c4e745c18242281222dc96b05de24d2203c64b00450e562e980b2841b0784106434385ee3eca138c53d0879090e121814900c901b613881210686175c036434384e2051c30a87a30f7619541ca8c4f034204841a183718c921e021a1c121189e068419dc5c5084d0b3662781a1166509c63dd81a1028e04840378c27059a0cec1a187810e7209c47d34343984e1d4c3688270867704840d089ff067601b46908c48867704846118780859b051c61381210f762e5c03781a1059a229442e88e9125e278c4eb89ff13da189c449858d0b1615a481781c90fba42f43e842cd8b0e051c613812100de0b1c1a182cd04e309c44ef42cd828e309c09087bb172e01bc0d087390da211244e88569059a) (ReplayFast.packedGroup 6 0x18a404986d10e7237bc1ca40938ec21b4439c80930f010e563b086290da219fc3b783950e1919fe31488510ec21b4439c88110f021ce4352815d0cfd21463b086d10e72093c7a147d182fe1f42417c30b0a4a14cc4e38611121d1f563ea8008859706ec18582cb183520ae43488550db221623f0c90d0a5a27123eec90b0a5a270a3ebcbfb0e391f561dd84bc8fa727dc4a482e512c51f4643989f68f9717542e881ce8f8f02f42b0468f8d221a3c287412799f224c409389668f8b01c428c47c3836a31b23e0cbbf13bd08d639f850e8353102453e85ed046a06a23dcc5710d4a143a362c3970d8a27043b18bbc8d8b1b1436881cb197a1f0c60f46c5954a249a163c3e90b120b1c4eb404980921b12014c029009238320cdc0290092066a3bbc02900921dda255c049005212aa1d3c02900920e9a3d5c0290092325a168c04905a10abe0248029055d0296014804901491dae01480491b6906a602481a88ed300a4551435980920d62066c04901991d7e02487c6819301240644385805201241c24025809200a4012436b80920daa2c9c0490052164a3a8c029009231d236ec02900921b7200ec0290092007202dc02900b51d360248da68e8700a43e240018052000239fc0290f811b960148049145d1b4e01480490fc11a9602480290fb91a8e01480490f951a6601480490fad014602480508d1701243ea463380921f4a287c0490fa114364958929089224ba268c6331465122e44d8d17125111562a38ccc880f11544bf42338cd611a2086cc2b071100be18e8a90805708cc2a0802f063e028c21c85cf0056146a017c233005e3ecc0c1854101460c7c24e85d50ba60432179c2f30d450fb631889ec821b02cc038810c851302cc15d425984b20a221eecd8b13910e56245803c81df03bc4eb42338f7a00bc05182038406249458089c884071c6c7d989230c8626e2026c25907e100be101802f05de1ef44b286430f522564026895d0706060c2a3839503e21ed43b482331b5d0e5626785770b99013601782ef12b21ef44b287b512d21ea44b587590ad2013401782ef0f6a25a43d4896b0eb22d341194203805e0bbc3de89650c861ed44b487a912d6001c2c38959072a16544ae820312be390436885cf12c10e564ac838397e2256a017c0a3063e248c01785210a4a24940c187b512660e0c3de892f0f5224d41ca87690b2a24ac2e68449099e24a40f88e86872b028c017852103060e0c3de87b512660c7c4938a930eba0e542e684cf03e20f74743892887bb24cc703876e872b028c49389230f6a24cc0698007014600bc49187b51266060c29289250f5224d449385870b4216740048395063e0fc412c8007072a246c1a28bd512390e563ae8ae88707028c1c187a912690e0e05187b512661d643de892f0aca2ce43b7892d1c0e174449442878b3a33ca017c02f1e62028c49486350f7a24ba017c02f04670c7c15c82bb036a0e52017c02f03e2028c1c1893306da24743af834d0e8a10443b887730d06159454985cf080e060c267854720de173423485951a6d00be0518383126607c41a6802f125a3cc4494861f0c6a127449786e509a21a941f6402f96ce24a2015cc55205900a601488a9111a00bc458802b10e214cc143823311090a1e143850f11310a1e3de88a5111a00a4454802b10e214cc655402d8b421bba015c88d005222a4015889d005a22948038889169e1432016c88d005222a4015889d050e22242978f310c7600b2143c02b113a0f7443a8653111a00a44548b4f0082224438d868b110a028c1438879165e1cfa345c02b113a194c01488a905ee0bac43c887d03c23bf471c8ea120f50f76015889d07ba00a4454863d0059143601488a9000e1a2c44843dd911a00a44548f95005222a4015889d07ba0bbc18282fb060221f44388879110a03746128b9300fe10fc0f2810887bb00a43a8402f87ba2244015889d005e167c51a402f911a143401c889509b600a445488890a5e00bc279450d807222542b4879b11590f7644680291152001c286402f80562274204802d8b9e2262014caf507ba21f4017888900521e842a287ad116200b443c86398f6e183655a806c805b22443a1802d16b50f76015889d005e222432a87a10a8a1eb44588ae5180e22b443c87b7028e32dc4528693113100be0148891111a1e84458873b07b900a6287889900562274014802f0f421edc3d687bb0a7622c445288ad110a1a4c34c88750c72183432a80ed1112223443885311a8d1a66015889d14aa32dc43c460d8eb2143c44c802d005228e443c8afd15ca33045c6450f8056173c44e43d18606288a015c3d1115200ac30687a90a1e22c2306c6d300550f7e30085d50ba61b0405a82be86870c74548831d0cbe06ec14382150baa07c435a86010ba60af420880b300890b2e35a8c8680570f444548007005a00bc34c8885068621e41e888a907be22443068899005621f41e888a91f660d0c43c83df11220f44454862f0c62222443a853903760c2c30885d51f621acc0ee88570a3100ae1e888a9110a00b4015876b0e9a22c41cb82ca8ed70f443a8cfb311511d361e8874d1151183616e830306020bac43888750c2221f21a1c3d11152183445883430e9b18a43d288a486870f44454874d068622123a6c60d0f5222c239fc2e510f918361e888a90c1a)))) (q (q (ReplayFast.packedGroup 6 0x1e8418a81a1140e25a43a5873d0e8627c451a80850f1501b64de87a1018e007418a813f09b60684503806d129e03ec4b4873d175103ee063801d14c20b0c00e87a100da253c07d89e713fe206c49980c7062a04fc22381a1140e3e9c4f88753015204d641e81c90f021e0c2c683a70d4a315c13a88111de9031e06387a1140e007407d85c500b201b41f240c7939a1e8409f8a07024a1d4c042c5d7065900ee3ef82570dc9007600e80850f4200ec09f89ab137a281c2eb89f10f6e199c07689cc803b26f43d0803b027e136c07d85af13562454298801d1b12253a00ec0850bae007418789ab137a245429887a1007604fc07d89e7140e3e9c4f886251f6a32744e680c7026a38647d886b3029219d40e281dd0c1610740844135818e1e8401d813f140e26ac4de89150a6227c400e830f193a27347d381a10a762b9425a81ff0ea62f92063c9ab13e2007407d89e70c4a0c3c5c781990f761edc42e408593f200ec3d08a07018e2734042873b0f6e2dfc4ff40c7818e24cc3d0801d135603ec4f38a07026a253c0ba8a750a8628947d389f11f1e10743128df482eb007407d89bd0b5e26ac48a845d0a621ee209ac01d018e24cc3d080fb1356279c5038f191f4e27c47c786250c0e107429d8e4f096a161c41240c783de03ec3d087bb0f6e04d202cc83500dd00ee03780fb106a1e8403787b701f61eec2ab401d8076007429089690f42281c29d805913b61714274857d02e9016648a8969139a031c3d08ccb140d00ee2a4801d803a00ec02c84971265016602c89ab137a03ec41389e682eb1eec4cb4059807600744a783270eae1edc2eb805881fb19840bc403b935626f401d8523139a0074055c7b701d900ee01d89330156253c25a87bb0f1102ae4de87a100de04fc26d80fb13ce27c450385af135621943c38b890ace1edc7dc89ff034e067c5f98421046900ee4de80fb003a16bc0f78bb301f60c9c30d401d92d203ec4de85af1356279c3d089150a621eec4cb874b05d205d44f8806f027e136c055829b035200ec2478aed01fa363400e41a981f626f42d78915135614c40ba87c9129e1eec49984b50f1102ae07d89bd0b5e26ac29887c90f4201bc09f84db13ce27c431282e9140e21943c38b890156159c57d82ed039a06a23e4c9bd0f7302b43c347898f4201bc4f88743940e25a439e886e82eb1eec0ba894f14aa1e8407d87b70aad05d63d08969122a1eec3a58997140e1cf40d087430a9e171427487b713fe304c63e8b5502ea00a23a1c0fb135626f448a80ad0f4214c42d787428f0f1e844de806f0e872a0c09f474188fe0022330c6990fe1172601e805110250cae55f8d12859b05bc56140fb8b9e03ea0bfc17f180103ee4f880fb139a1e84503806f027e1edc12689fe81f71edc2e7853b0f423e9c4f8806f01f61d24195886e81f71e8403782cd135627fc4f8862b1f4e03b448a80fb0f76265c437830f171e06642e440fb859a03b448a89ab126600ec4de8531129e0be405680fb0a761e843a98fa70342281c55f8518862b1e2403742cd8cc20b345d587b70f42051c18c8969064a253c1478a070e7a14fc3dd874b03420b7454a42cd8b9e1eec16687a11e0a0c6418a42cd8f761e8450387b70ea60b32251ca2d192110ae3a086210c0e31ec251874308551dde20a82028eb701545ba46d5828225ea11ac0a7015e08d2309c99305d625922bfccff199e260a293c7d913d1135e18b90d505ad112621b84cd08e108fe108823f04250e46335839086c726c410a89d91e623ecc5f8852f05de267c4e0837f12b908563d0813f827e13a43dd87ad1316276c1a886d4827f1edc09f89430f5a276c293821513a2275c51c8786827f184c10a89d10f5a276c29381210892249c42687bb131604fc16e8327061e25742bf873d1362135c07589c10f6e275c3fb8ba506c60d945578c7d0f722efa26bc121027e0c3c22487bb0afe0b744c58927069a2e9426b413f842a11243dd813f069a1eb436ac21513a2276c29387b718ca275a09fc2bb05722d241a48089017204fc00781290165184e3c3821513a21eb43098449124e1edc4eb817f18ad149e3d68e7e8a0b1b5437241c38bb6070a224c7ad0f76276c10a89d10f6e275c28287a10892274c2938121136215cc2b8884d13161d6c4a18a550a76270455587768eb7262c3db89d7042a27444ed87a10a4e28e2224c7a10242276c10a89d10892135a373cc030241141628284d70eda08544e887a10eb514163d689da84b70e8c6c142158f0e096c37341078baa06ec2208215008a041c5b644d78f6e275a242c5d50b9e215220cc73d10c5096e12d89270b9e1edc4eb89d30f5a276c2df85d113a90c563db80fe84b70f4c43885d5062a250c20c80450f6e08560dd8663064a084410a825b0b9e1f242828eac88330c544a1854908810c5618a89b110e2267c33187ad13b60f4c4848045083214c417a803712ba1edc18c89d7157227042428dc915fe13a405f886b13a61b4421284d690e31eb44ed8f3914b6250c439887112b921ce18c8f0490e3106401b41d18da61fe40e8486982fa395408542ed85da30b242ecb35122903ee06080fa90b3038c648485787720d5242ac5d321aa035a428c9c31312249440489c68e33402438c473380e2042a08cc1191e790f0e1e187328cff250c6778974872b) (q (ReplayFast.packedGroup 6 0x3c5a14bc29713a208544ec825514460b1a14bc21513b2287c12ac9b1042a276412a895d05d6262c247821513b209544ae82f11212106c175898b0056401c4cf4255883608544ec8255092e0a5c4e88363060a249c2e789d3068628744eb436384aa106c16e890906c6102430884b5808e2e8a204c90906c6267c20d8255092e0a5c4e8821513b227042e7888b13a50d8e20d8255092e0a5c4e88807124e10241b143598d7a1a941ac4497842a2764292852f0a6627044cf832712110a5e12a8297091f1ef44eb4297842a32ac4ec425588360b7410a89d913160c04181892712120a5c4e080fb13a209544eb8391133e18ec5f84409924e085420489d88837106c4a144838c822c6a20dc21513b20bf448482e512ba0bec49382f71316106c22ec0dd182a11161438eda883726c410a89d91382149417b898b0f7a275c7988a1d082f0b1c44740fb837603ea204c631058d0c3e10a89d9138210244938301061d10261f2821513b20bdc17583031286257448487fb14590f9610a89d9061e27021bec7a513b90dee3d889da865b0c8c3328f88864f0dfc0154325868a0d2c1be897a86431b541a243158c62274a187c71b13610ba646584e718a50a6e10a89d9052e3ecc30f829b05d2249c0208b4f0646274c77482ed8c462742174c21513b23ecc475863113a20b1e2e789d2853708544ec80dd17261ff4186861101ce249c5618631194e274a14bc21513b20b7418082eb124e18444ae4257946a267a12ac21513b218d45f889c083ff08544ec8f311f66397416e82f7060625744a189090c2226c429289c08397402c82441c383621934728416182da05820d4c62f14650686305825503a106763b6806c82eb25640a3c03500d905161bd8a26827f060c186836d07521ef4586412f8872176c088c5d901c6146a07dc7fb057903be035806c81d31d0434040d3873631a2035c03500de26d403580e901a503b61cb841881d300d44c380e9006a261c5228035124616fc2e889b681d300d44d887a102421edc07786d101d2256453f874881d31ce47db40d38f4200d43b687b7184d02a639c87df0aa21a92035c7a1024200d4601898680b30e5c4ac403581f601643db80a90a921eec193803501da1d5c06980e90bbe17742eb80b300de19cc15e806b03fe135a074c05901520c9c02a80e900de0a5c075c5db0bb202cc81640e98f4204bc09040a981a602a42eb80eb042a171427480e90f7604fa074c0fb015203ac10a85c509d2175c06980e900aa1eec2f684090bf62612075c0d30152175c02a87a11c8a0482074c7a102421edc05485d701a6015407d8a57052e04ba054c0d30f6e016407d876d0f420684090806f07fa292410a853109b615a4054861f14ae2a2429d8c4b058e207c0ce8507177e3c2a054c0d3015201bc10a8059061e15a43d081210f6e03ec3b68a49034207cc47b834d0bbe177415d86a70712277c540873914522d42054c06f042a15a406987b700b203ec3b687a1034204840f988f701520d3419083250e0e295c07580e881531e8409087b701a603ec3b68a4907fa14c4037821509b601640f9834d01520aea069c5cf00de085406985d30baa173c02c8f2f02220c3c06b8389028904462e787bb022104fe02a85fb131904be7228214825701542fd406b842a15a43d0876d034204845df806a8223016407d87b7020e33843d0812101f61edc02c8107022224bc4b289ed0396174479041118f421c9c3b6805901f61edc08381a10242174420b40e989b62ec4241813f03522714362895a815302842fe406b825e196a034c17d01b20442033c01100e101663db81470f4204843b6805900ce01a42e284e907ca0fd42eb875a80d3085402c814701f61db43d081a1024201ac3dd806880d715a44a28bbf129501a63b6806b0d91019e034814701f61e84090876d00de02a202cc0fb00d2011403381470f4204843b68059038602a610a83fd1492394c26d80ad0a6217f2034c067028e03ec3b687a1034204842a487b7006a03b40348059180e085440f8569049a1f02034c0fb0f6e03b401a87bb028e1e84090876d02ea0f92033c7bb0f6e051c03380690eda111405485d700dd02a63b687a1034201ac0904069828e25143b687a10f6e1114349841b0b8a04ac274406780d203ec3b687a1034204843db80ed01d2019a034c14701f61e8409087b700d215a410a85c5052e13a45af80a90b8d01a63b687a1088a068403481208353162428441478b8608542b487b7028e174471e41478f6e1eec3d081210ba22eb44c989910d0e391209fc989049a263a07dc0fb027e170c10a413f8eda15143d080fb0f761edc306814718ee11142b48b390ba23a6a07dc7b70f7604fc18a82150eda1e842a2860d01f605e683f81f2827f1db43d085450c1a03ec27487bb027e25144a58bf7127504fe3b687a10a8a183407d87bb20fe13a409f8bdf02f206a44858bf7120106a60bc8aff0f421db40d08c65131905e601a891115fe264a09fc3e5024103ee3dd87a102421db43db85450c1a171410a8569034204fc4a580fb132505d63d081210b8a08542b4876d034201a209fc56900d103ee3d086e6818f15143d08638810b29d422e406d8f5a007200bc0ad002d00763db801d018e14fc0368c770109005e310883d18b631f43ef801703a1021600e80c70f76) (ReplayFast.packedGroup 6 0xbac48a894f12d2177c019821880df00e4074832f00de031e1ba80c717f503a601c832f06de3adc063c47b020d01be0638039065e051c52c85df0066027c0a48465048e0cf41dd80e8806700742ef8a0321aa00cc0718915139a14b40374147932e253c01c832f0e9625a40a385df0e46389404f4147803a13145018149048611947d980650bbe187c12085d70ba229bc57389f106622f12063c67b018d04864f487051f65031e01c832f018e041e2ef8ff30f8d03ce1818916818f361c134848f0ac502ae01c832f0bbe06ca037c5dd00720cbc03785df017901be2ef806f003a02ac4cb8039065e280c0048a5920d102ae01c832f0156031c077cfa10ac20eac23d821a818f26f401c832f0bba031c03783aa818f007401c832f140628f41a5821b129e089424981390ac6245431b90d5018e2732055c0ab01de02842b2872909ea26f2077c5dd013d031e7a989688157007401c832f1406158423d86c31d6e2fec4cb85a9129d01be23f85970ac501b600e89991a72265464f8996803b1eec00e4035807205ba00ec06d006a1e84090801d09d21d144c383930156031c49f806f0f6e295429d8d031bc6175c3e8406f80da00d43d0812100de05bc3aa806d006a1db43d087b70882309a063c0ab00da00d44c387a1024203bc3db89b9018e24142a490431b9a26ca063c06d003a13a43d081210cae0d441c980f105ea0f641ed826d018e05d46038c0d1701031e17a8d0901e600da055c06d006a00742748987124602ac49f87a10242342c52240ab80da00d4491801d09d2261c1a887a102420e4c3b68147018e02ac48282ff020d051e0368035130e007427487a10242340c4d787b71372023c4db85d700de26d4126816e820f1edc5d289b88207063c11c401d828e1e8409087b7003a05d43dd8987072e1cf4081817f136d040e2e8806d006a040c2eb89b4820701b401a87a102421eb477940ff897a25ec05fc05f02823a02042c14d071901ae0c9841718cd00763d0806b033a007401a87b7010a174461340858bae01ae3d0806b033a007401a8923024202fc08183d30f6e041c07f8085184d041e01a899b136e26e40c888d28207067400e80351a3d02fe2e2819d003a048401a85b5006a04843db828c80d706743db806b003a00d410080bf06321e846138c070cae21ac45b8c0c80d7007401a8201017e1d2400e80350a8a1edc0358107127d01ae3318749063222dc2a287b700d6011443540858caa021408142ed89d225fa0e7c5d70bb617640e780e31dde0b6a174c1e5115e2a64059429b8baa173c3fd90d5061a128a14bc7fd078603742d88c3484e30a54000425384a60e9a12bce8d00e109560a0800e842b06640db8a4b0b021a0c571416f82de08541b189d882df09c412a816f042a2764314864104ae274a138c21513b226c44e0852504aa1c2c20c888f1e61095612a89d1052e262c1878297042a09c44ae89b102de262c4ec8edb1736242212ac255042a09c44ae89b113b20a6c292852f1382267c1708bb713a50a6e12a82151f362762138c21513b20a5c4c582eb04e2250c7cd821513b226c414b898b0a4a14cc29789c112120a6c4cf427193ae0dec14b898b042a276417589d7136205bc00382ed0a4a14bc4e0899f06fa0e5c17489d304e22d62176c297131608545e189d883ff0de419d416f852e262c10a89d9000e161c0b781ff13820c541db89dd0a6a0f3c12a83e505da274c328830f13a22f044758909124e32943758cc30cdd0bb614b898b076e27740ff8255042a276456b830f05d90f9612a821513b207fc4e08b19133d0f3e4ed87b106290ede3d28315862a274c0ff89c11362275c10a85ff13b10c961868aa9017204ea18ac297131605bc18a821513b20bac18082f712ba249c7458942862b0f940ffc59f13ba07fc12a8215081227620ffc3250b3e277473e82971316161c0ff8af712b908ce2dd872083ff08544ec82971316167c4ee8587000e07fc1e7828702de08cc10a89d916760b6c49381e7062908ce1e7861f0b3a0a1c0b783b7042a276428a851108361424441822313a2274c071862f0c62267c49384d5081e08ca1e7c255042a0f3c4ec441b8a96105e36a834a864b1ec414b898b042a27642cf89dd0b0e001c0ff89d7052e08544ec859f13ba0a1c0b78587000e105c4ae841b05b60c941128b7f13a9106e19b898b042a27640f3825f13a63a5c33f44178a0e08544ec829713160bac1e7c59f083505be2c38297131608544ec816f082e1e444ee8507079e25741758496882f1e4410a89d913ba161c3d88007071e39f43c243cf852e262c10a89d9000e0ee40ffc80d12e905be0b783b7052e262c10a89d90b4a0a1c46d83cf096e105c4eb841913a214240ff88eb124d07fe14b81ff1315142610a89d90c7a188c4938ca113a5106614b830f1315105e10a89d90e16095420b8215083627620d5c36108320a3c0d543b7852e262c10a89d90f1a16dc4ee85090afe39fc1db853106020bdc1818927128624241bc87308a631e342848e7f0f6227741db821513b23ecc2e8888e8a131e344ee86cb0b0e08546a289d88a0f275c10a89d9082f18a420b4497842a2b5c4ec448f82de12ec004441b95ae2772204c9d71446274c10a89d915ae173c44743ab8756239a14bc297091d0d8e12a8fb286871a7431942c78172))) (q (ReplayFast.packedGroup 6 0x3dec0c84461a15a0482229d0250b8111067618190883f33942e0441b9426055a20cca1b0299035606a819c882f103c418411b86fa33ec49d82fd1202264c0d4898907d6046c3148bf1130d0fae49d82fd120233ec1be82dd079e0fac4c243cf8082151c03483ce87d70b741be8cfb12760bf448083eb01b21f6a1f5c2dd06fa33ec49d82fd120233a44c483eb08131bbc1f343eb8906264a1e7c1e100820faa1e2c0410cb20f12166ce95059a0f3a203c55b02dd0fae32c87db078a3fac34a43e58ac605ba16cc1d905b10f160f08669047e383c62c4039878a0df449d83e5007205bc2d28ed312723c0449f43c587d6008c49d830311f60df416e86f7078a30ca1f5c6cb06fa33ec49d830311f6008c0d489410066001c81287830f02378c092838f0b0e24e40b7846106be174472943958cd6199472941a99db60a1c0ee83ce804724ec18188fb19f6001c1be82dd004606a476d85870b3e0a1c8128b611bfe228a0d4c02303522d843d2885e827b222c49e402392920f9408d8039004604f481241a992820f941be816f024a254402e907f024a25443d28cae827b252c7388394804724ec18188fb023633ec1be82dd00722d8442d8941004606a449e40239282008c0208ca509aa151c6ca84730b2e12c425c8b791fe6156c2e6813d00ca24fc20885251e050f9e65085cf07f612b21f2c94f02ea0bdc4cb43cf81ba0c5c16b43c18baa038a1dbc17f024206743168330803b00746aa438d803a1f4a1bec01d1bbd049e00e812682ab00740aa437b803a41221b1c01d080d012600e8048868300743a74081803a0202130c01d04c10cf600e8820866b00747ef4333803a283a04cc01d0131089e00e82268663007420f432f803a3e42190c01d08a5020e00e80828633007478d4315803a225a187c01d110d0bfe00e87e28047007401142f3803a2b9a146c01d0cf109a600e900a84bf00747b44255803a3f22123c01d1431090e00e83e6848300747bf423d803a1c9211dc01d160d08e600e8fe4846f007479a4225803a3e8a111c01d1f79086e00e855e843300745f44217803a36420f4c01d1651078e00e83328397007419a41b3803a1efa0cec01d1261065600e8860832700744ca4191803a27da0c7c01d12cd05fe00e89fc82eb00745014169803a26a20b2c01d1395055e00e89ba829b00744a64141803a244a090c01d13dd041e00e89e4820b007450540ff92f22edc4bb40978aa615540ab809681df105471f40e99786257c57c8960818f19ac71640ab8cd601042a38d9480fb00747628967020a2652037c0330ee5017602e83bd007201bc03d807d05b6078c12f81e7068a0d2c2f08141025101f6037807f077a00e420d82631da6167c00e87a500fa280c01c812080fb0074037803900fe0ef420d825f17420b7403e8317020d01f600e806f00ba00e403f83bd08361e9412f8ba105ba05547d9406f80720ef403e80ab032e01ba05fca3f1f6502ae25e80ab064101f602e83bd00720b6c03e81e103b212f43d285f70bc202fc094407d877a0b6c0ca81e90c2e03a2035c4cf08d901761de80ef05b601f46338d5304be03fc00e80ef077a0b6c03e8c671aa6097c11e822b046e017456482d505ba01ac0f0830b062e298c2fb80c70396002425d84b90a3e051e00e810680bb0ef416d80ff00ba174c3e580090de63b4c257872080fb0ef407782db00fa064c12f8341097901f63d283bd069603bc16a82dd05b601ac03e8beb03c20c5c2fb80c7001212ec25c851f003a00e47f28f9b02430074090407d803a1e941de80ef05aa0b74035807d0b9e0fac10189f713fa24c44ca85bf13dd048642089f680fb0ef41a582db0072051c03e812100fe2bac0f441478bee085c5354121877a0b6c6e9859f1da503fe2e781e881df0ef401c80ef082e0d12077c7a5003a00e41de85d50156098c12f80ef068e0d345d082dd1da6167c07f83172092041e7f28f9a81ff007416e8203209103be2ea8039077a02ac12f8ba105ba098c769806b0f4a167c3d48cd3105a0c34101801d13ee27f48058c8c815712f4115805f12f501be763807c80d70ef401c806f00d63b4c055807d04461692055c01d077a02ac16d81c51406001c4fc80ef17d6079c49989f10c621e9452989fe81df01ac074c5a51da502ae1de803901fe01ac01c83bd00fe106c12f8ba105ba3b4c00e8a030b3e3eaa035c06f077a01ac05580e9097a098c1a540e9807225ec02f8141187a354a055c01d0d96280c1de82db038a374c37986fb0c1227c2035c06f077a00e403e819300d60b6a03ec34504aa0d2a035c06f1dca27c413180090de600e41de806b1742007450189ff05ba288a037c3bd007201f403d806f02ca106c0cb87d480df0ef416d806f1da608ec0b48193069501be2e7806e80eb00745cc8a0280df01f403d87a50e0500ce01986f900723cda019c0331cfe01bc17986f70782177c2ee80750cf901be2e8801d006605bc3ae8a0305e639fc4f3806f1da6167c2eb89f104e62be2037c01d006605bc3ae80ab12d2280c51f8e7f0f5201ba063c5a50f2902ae01987a51cfd01be72e8996806702ac2ee8039065e00cc1a482211fe61b0a019c03300de00e43ac85c10ba20482037c03900661d642e0832f00de40941b78ff301dd01be01c80c7065d00ce00e8a0301d2265c037830305ee) (q (ReplayFast.packedGroup 6 0xd2c347c5d50179086e09086cd0436378a31cc0a50b8605d40c8817f03160594340879b0b8204843668124876f17040b287d10249066e2bc8558831702942fb85c302ea066c0c8818b0b3a391c20e843f086a1e6c0bf8169024218ac36a418b814a17dc2e18175033618e40c583b70b9e15321dbc79b087214e41218d05087a0b6c00481c503ba0eda0c5c19b014a17dc0c5853909e5062e31c80a50336170c0ba85f702fe062c0c84681814a173c2fb418b8f3617040b485cf024218ac0c58b6a8c7302942e181750f3617040c885f7071e18e233ec1bb06163ec2279cd050a35112e2e78120814b055c3d284f30b8200740cd87bd0f62090c34781910dee0484052844b033613cc09086c30f6200cc34785c1048600740c887830f020e3c254860f0317071468282da814b17040ba8691006619f426d8edb0282065439780a5087a145c0c58009086a1a02052c569032a148429c80a502d119f60ba85c1032600cc0ca824b0cfa1baa37bc1210322161c2cf86eb97ae1702347c4f303221ef43d881930f4a055c09081650b8231a42e0839b073205d401981950dd61a3c6a686a48dd705d401988c28dcf00746f146df817a157236ac7010b8113ce3d885cf15b1062e0c58c890c1d112e27e81750b82064c19e8c9b01a60e642c940a589b61d8439780a509e6062c5b5844b0c1d1b2609281648d8b018c02f854e8d871ec456c46b982d20ccc5c4467d8b161634352867c8d4f15dc2bd806489a313440ce468588e212e46ca4673817219d47a8419b83361ed433981748c23048c1a3419b8cd2173c0cd8035051a064430885c08cdf15e4571419b8322066c0ba866f0d0a05fc3cd85c104aa1a561468e168d0b066c3d881748cdf19bc0cdc5c30f7a066a340c0a502d119fe19984f48cf70da469646738f7a170a0cdc67304aa17040ab81910ece06540c9867b033619f6461868e83371b7c0cd467b84aa18dc2e046798f7a064a339c7a50b850b8e171814087f30fe46b7466f8f6a05d2334cad90f6217da0f1c2bb057e06ec0f146678baa0eb2331c255051a300230bc2850d6d169e2ea86170e3a1f542d38e4707ca10d446b466198d2064232dcd25031d195e41981648cab02f40b7464d9bc60bb2325c0b90205095e68985191bd2095a31cc5cf0c2118de1468c9a8c43173c30dc5d310b1185e2e980bc82070d2438e81028c2701ec08180888b530de46778aa901720aec15f830b1691169e2d485a700110ba618687fd04ca2e4c06e8c3905d10be617c81408c2331a4090460d8ab2409c0b743e7829a0b74123821707ce0672305c71b13691826709892f0c8e269a2fec0991e6117de0c8817f0d0a041a2e5c9c70d0a270a018c031137117162ed85d9061a43543ed80ea8b870644343817e87670ecc3d2894a87671c2c3cd894f004600d41d985d71c7900e635282d080471e6c0a687a912761e944a58023128a253c34985c305ba0df467d80391bfe39222e1c023128a1e944a58a1f029916fe50f894a80471e9401143b38766253a011c9470f5205344a5879b0ba2008c51145bb9e9a16c60f9893e8b5f2fc44a0448d8cca18021d9c569127d0e1e5f8893e85cf28540c782e7033903ae2e780ea84d7176c16b82d31d4205ac2e785d918aa002413582bb07720ecc1c386b91edd10be387848d0e250e1e18585d70b9e0ecc74780650d8e0e1c19d43eb8a720a1c77d800884cb2e4c13287fc823724ec1be8cfb05fa240408d81a91311046e1be8cfb07d6263c49d82fd1202046c2d7800705ba13f42d889850cd60104005854709aa365425c842f19ba2de43d289990b7613f40a986fc8b77240426a8547008219ac23984fd0b12054c2da80651e621044311898c8b6b06042bd85cc8b630fac445898e8b5f107476c800b0b9626222c2caf9131d152e2a3804108d620c426784cb0fca3acc2a5427d8eb21f9a13bc27704f9025e3968096855f0ea4157456189b617f214dc5d30535153e2a78584801f153c00741298a9e04a20b7c56102dd15662ac816e8abb15740b745aba07605ba05ec0bd02dd11f623e816e823b04740b74123824605ba23cc47902dd16a62d5816e8b37166c0b745978b2e05ba2cac59502dd15ee2bd816e8af315e40b745778aee05ba23fc47f02dd169e2d3816e88ef11dc0b74481890205ba23dc47b02dd15fe3b68033147101be3b6806e8afb1db40198b3c81030c8c0404563981605d204bc72b012d00ee3b1803a83371d840cd455f8e7220f2189c73b118d0abe1898b0c803f007c1574321820a0c822adc2431a65155e3548a708413097c10445038066140a054c7630151109e12f84268aab3f540ab455391de05d22a4c73d1c951516638810688d33d6c0b4423584be314200dc01b04690b2e32e82ca875b0c343254089875a022222ac45508d1108e39c84228a871d8c3ef4391861a0e4229fc01f0ed5117e2a3845e8a77367c2e041178762045a224c65108910c6e32c831a8a6b1cf455b45318a722c4a296c6651be5147e3358e388a2b0b845104511864603ea284c7dd020d141e309817e89d31f84090437186e2063a262cc5f031d027604e817e8977202c0ab44b799be0532258d06702c9054e0a98192895f28fc0ba427384e605d2256ca0d0321128e8608168892f400c08344939fee055a247ca1705d911b67ce85c088cb) (ReplayFast.packedGroup 6 0x17040bf81930cea1f440bf816903220294344870d0e1e2e2c0ce816902fe13040c887610fa2055c26d81950f06150c1c783851d2a15ac057867e8a8305a422583790b82064c340854104bd1a061bc81930cea150657885408b07142425f45278b2a066a10ec77d0b02160c10e433f8b2a15e437b855d067e047475c45098dd6142429386810dad1bde2bc852d0efa156475984790baa1b7a375c5270d020cd436bc6d5200e1aec49e46d5927e1aee2378fb28d03149c340850906f21aec4c28e5d12ae2bc45f789208d77401c1bc89871cba25645788bef12451a0619a85270a0a1a0480389851cba255c7d9830104fe0f5449046958ffa16a2340c9871cba25647d983010606248c1ea89048a4f26e44d3852f0a4e331a33ac6950b811666237871a8a5b1aec3bc811d068d1416282852d0b8205942cc817e889718ac225459982d206442e790610241031606281408a832e2c0ce452d8a0a08b4293cf310a13173c5e8447d88fa19ba282c335097e132e1168f3089870c3425844bf820e06440b4817f1486055a258c6750172359a251c98f1446264a24ccb3f13d909c61498270839f176c0e785d907720eec0718f06892f046c1818ea2878b0c5c1e2449388a6149a23fc837024111f608e86ba88df0bdc08d41fd94ca36b4284863503f911b60088f9a88d7385c0c8445994020e4c4be4451920e2a9448b42b782de349c2ae421d843a0adc044800e8857203469a8780871b26444c487151325019e23e806686df20240ce41d9835e076213fc90306062612105c999060224d20ecc1d916820b5c105816b04ba0f3213ec2e7082a064a109c0070e5e17bc1508fb283db11fc2ac41c3814a05a4083859902ad058e32f9028824f1774089c5df017901fe1d18ac480e31a7c6ec401186fa1ef4009837d00221ea42e040118026055c009827f06de01c403f842b092e1f44052825f006600440a6828f03da1cba03fc01308561f44052838d00e205d40bf827f024e0dbc008837d05ba1994296825f008201fc0b287b30306151c32281c3192a36fc032812102c6052413e821280ff060c03f81128857174400980710efe175c12041ed83da05fa0efc541008238240ef436f80e2016e235801302fe11b402d87d105071b442eb8120840b14f4102405b802605a40bf805b0c56112c19a405b8506004c0ba803302fe05341b7869b04aa11b400981750066065400884510856016c3198573092511462b8815688571c342e880a486df0954236801302ea05fc008814d092e1a4c38681750d2600cc0b4819509860dbc3b883690c66016e12d878100b61e0a1b7c17500661a6a141c01302ea00cc0bf876f014a1a4c2e8810684930a0c1b7822104910e5612d86e485cb1b5c28241c38306151c0e14205850e0812009c01105ca0df400987b5129d004e00882e50926004c30f85af0026124c13f801105ca1db409383b30d02419480384a3169e0e52009c76d0d0209fc1be8183024e0044172906509260b7480384a30a8e004c4a08bf10832070c25b40138306151c64a884907662d3c009811303b6394a20bc1db02250b8e233878f0a3109fe0088dc505c605320f6c447032a136426f84dd02ca2d3c21581208387010464a8cad03860e2421984168227150402081df03da044c004801302921142109c61105d907b606d81df8a8232b205dc0410cca2df203fc04100fe2d3c21a8541017611c413684bf0e21076e02086650996151c64a8cf1191d05b6032811d0ab9058635380b188fe019e2cb855880230044251818f0d024194235846d00ce015a043c47b0ab101c63da837c80cf34540c74013959e019a008c18f1b8a0df439a818f0022132c340812700820df42a38b1f05ba1dfc0098071169e036c4b0800904fe084a038c77f00261a04093837d05ba1ed42a380410306044c58f8071010e36bc3328417042206c41c440878082151c58f818318aa044a038c1270082151c16e837d030636fc258818f0d02419400884590422124c5f884c50c5206c44b08433010d004e093837d05ba063c34080110f6a132c0208547163e060c038800901b602c40b0801303d902c6093804106fa151c58f818f0022132c16e81830d021ed4038800901b602c432c81db08de021c20783711ee102c6093804106fa151c58f818f0022132c16e81830d021ed4038800901b641944b086290706124a038c04100f6077c0eb8dbf1b5e05b403840119b8a1a04093804106fa151c58f818305ba11ac23680b1002201ec0ef81d71b7e258403887b51c7605b62188416802301042a38b1f030600440b682871b7d00462a380410306044c00880f50296058456781ec82c3151c0c18041169e076c21980871b7d02c62a380410306044c58f80b112c219645a7823f08e636fc3da8161029612642a786a688d71ea41be40b18a8e01040c1811304260a0c3da8e3b0cca1914238821108e601940d883f30161084e10986650da900462a3804101ea11c4235814b0cca004459246d58f6a38ea340c7bd06f918b63168629033918e614f82fb01a9086e798841915de086c48645f782ca0bf4483421b85fa2874488418b85fa288a052c683014a17dc2e18175032205fc0c581650d021e6c3da81930b82048431c85790efa086c1768eb30daa20cc0b446d58ec21044267849f08f217545fa86de8d87))))) (q (q (q (ReplayFast.packedGroup 6 0x30469a89911326001c2138e17071e1ff450f82dd028a0b5477880e507d5030635480c102021b3c0038de3084e385c1c787fd19ad0306003897d0182378a0e9c91107aa24ba060d00f12fa001c354842b0b0e28d2035c00f007201ac10e823d042a08f406082091e8903060e98325047a07f4060406b80d6087623f85c080d708f4007806b201e141410e81051b6d08760828325043a403c35490111bc6413c2ff8972843b403c7e7406b847a003c0358215832604ee3e8864c80d708f4007803900d604ec104c63503ff26342958fd8827704ec0fec6cf1f6636dc18083031b521aa42138de3078a23fa035c039137227245f8803182aa1c6c00fc99305ba141c18183cf1221003e00785c1140227a431a801f08a63eca00fc00f1332170400f8017802e082c18182eb122e0f544b54017940227a450f85c0801f00e400f800f0062041400b80a50d76233a00bc039003e003c0188105048614e403581fd03fe064c083814d002e0b7417a8247028237fc222401782ae064409080930ec2064c0f7900f048613f46008b7f18fa0a341cd83970b0e164c76d8017028107fe41c81ff131a3eec4ef41ff8ec2407c2c38a1f092e344c00841fd820a05fc0e0c6bb129500c6018806b82aa0c547bb819303220dbc0834031887214e451a85db0b420a1c2ec851b10fe414407182631c2a0d2a007c039003e14e41bc800f00621a0c57181ff0cdd00c601c801f001e090c8078105006201ac0c88e17071e1a54146406b80d604ee4f08101936e001c7988fb3046e20bc256406b800e01ac4c68e5d03fa257a035c0071c2e0de41c786951eba17bc51181991421003e1bc806b0796003c09d82b90962040469d400f80d60f2c1bc8103048a184c03284d3099e126c2938c99001e19640e0403186f200e400f853900621a0c571866f00d607fe2db821d0a2e0fec2f0403193ea264c611817f003e00c4082900f1cba25940fecd7b0d2900c61bc8039003e14e421c806b006205540ff8b4f0bb6146c5458d6680d72b8c2db8a34806327d43b0801f00720f2c0188bcb13c500c61bc813b057212c4080830d1032161c104401f807201ac00f80310b962722018c06b0072007c05288cf08de1c6c018401f847a007c08280c1032606442e0817f02ae041c0b2814d1012064426c817f0fa21d845d481210126009c63e83311aa20742060c0c1131227247a089c48183041410a401f847a07f40c981910b8205fc0ab810702ca05343b08809033a030426c81930e5e0a3c0c783c5028202b417a8da10bd2007a060c16502ae13643b0817f03262ea40c783c504721fdc2f684050ec2180c2238e1718fa2aac1c786d31986203c060842d0a1507f60fe89c91386250410fc6350d7507f60fe821f13660cae2cc8944843f18d410acbf10da907f667389b880d701ac0fe8193014a06442e0817f0fa2041c0b28809033a0854092866e842b0f2c0828bcb06f208520fec06b020a07f4571866f0b020e2c082900f064a087c1bc81251f660b7418082b9036e2492192c3731371085609d82b9064612c20fec06b020a36dc0828379064a07f44e18fb305ba0c0415c8215124907f60828bf106f226cc1c281fd042a406a192c3cb0d0604141bc89e313da39744b28ac7033204ec26182b880d701ac571866f0b020edc23f838d06f215ac0aa832b071e0e5c6778b4905720c941c1838486571d8c19588510def162456d456b86f206dc0ff82b914220c8c0a3406b86f208f403585c102fe11ac1c7828d19de3a2c2d48b491fc501ae035847f937e28044f48c8b139d01ae035840d932626340a98caa80d700e4195806b02aa21445f881fd94ba248a035c37903fe07f432c83231e1a010415c85b30206091405986ff08661034035438589763e7a195c9b913920cac19fc15517e10cae4dc81ff201900e619f85d1070a055c0bf85c102d2064c0ca833f066a041c23f86fb071e0a341cd839307320bb456686f70ec6175c12181210da22cdc01c852106560cca01cc4db0ec62b545c4858b0ad600e237dc47f070a05fc2e08193067e1bec12181210da21c0c6f1811305d91c0e3688eb0822715e429385950aba120408946fd9b12050223fc38502d20594083817f0b8211fc37dc5d7067d0e161c289bf1166280237cc5790a4e11ec7ab4385870a261c4c2900713251bde2c085950a4e157423d86eb823a019236bc22d00f11a261bc85a9151e3132340c2d10ed119c62cd8008870b0cfc2e88384897f17243894385870a12fc3388681200e2682001c76500051a0619a8079200e397447583330ceb24840d489568a13164c28480288ce30e1425f8583866a1242284c80d000512fe25f89590a1226cc03c88eb066606a44914509933608b402b44bf866a39720cdc579033611ec2408eb300ca1b7c08e8670870b0cfc2e889a7197226e219fc33f032227ec4d289f508ca015a19fc33f070a12fc28488df0b8115062bc877c8a130e14260833f070a12fc3678505157a1b3c8038fce8a0b19340c944bf932611645008c230d5207543c14385870a12fa225c9bf0c9e26b21c2c079045a0ccc19a8fb3070a193c4c28e5d06020bdc4ab892107aa24f21c2cfb31366261c4758e5d05ee248c4ac83d5127d0cfe2828509014a06440b485c102fe1f442c1833f0a82112c1c284c18b9e090a1c2c14d0322) (q (ReplayFast.packedGroup 6 0x20443f787eb007e02b417a829504e2034423a80f907ae05dc38880970ace00f209ac0a50da204d4064c19d0c5a2e2a05bc0030ba2003414682550191003600185d10006173c09d800d016e06d40cb8d1b1331065e67d8196816f04ec01380b7001a000c2e78667028a065c59f89f2832f2cfc0db413b816e00340138003007204d42e881d10b9e065c09d81d1038206da0e8c49701ba3b6c07382cc8383288c0cb41b7a01e001c4c78de312f1065e500899308b2065a0dac3b51401066e0208732816f000c2e880b6818b09f47d940b7801a19b400185cf033602dc00881970189066e3368f67032f1aa42fa40b78006173c00686a90cda144403e85f50189003600185d10019005e83a8964801b000c00b800d032e02dc67d4197801a000c2e78499030b288c580892a801b000c01380170b9e00340c38497030a26fc50089f30f2e245a0c2c185144606264da8ba7128d06164fa818513d9061e74a83b9088906165eb85871db6038604e8f9a81af16546828518802f00e401385390006005c070801101ae09f2070c01701c2031209dca2313e504de511898e81c304dc00b900f144627ac7ae80e0826f005c80789f51fb603863b08a7881af0de433285110376078c05c8aa906921c742218ab1105228ec004820f02d6147422b85d51ace1802013c0390006009c07080d70ba208f409b81930276170209bc23d0b9e04dc229846f201e3f4a09bc1350536051209ac66503761e7457840e18006174411e8003007204d42e0817f02ca06442e78121049a038209ac0d7004e000c2e780b7025b11bc4a0893f08322fc205bc2dd06f2003415d82b9028a02dc08181b50c260a24094847c81af000c06b812d0ba217040c982ed072605fc11e846a825b000c2e880d702ca170411e800300721f44092819101c31d84070411b826e1722089c1851775035e00180d7059e173c0c240e18b9e15e480f90110b0e0e3c29685411d66133c208849f08f21b7c0cb86c281af173c5dd40278006009c008807d0a2209f2013c23d004e035a060c4cf0822030206bc0030ba20a34064c17f08d61702062c9f3011f288c5004027804e174400140279096005c11e900f004e288c009402793d63d7460040178b9e000a009c2cf1371003e0c982f5042e05040d4819c8007004c0bf85c1032600e40078003002e175c12181210da2193408385d70242055c0bf808f088e0cdc089876309b603840a6872f0ec61b4416181350586316c14987630a86154463e81d0802f004c0bf85c1001e063c00b82ed0bae348c090401780260a3412a817f0b82003c00181130ec61e0c14185c0802700e40078003011e031416e8013130e266400b85d71e6214cc48081a901ba035a00bc11b05ba01f420a8843169e20fc69c80170df1004e06280c90006003c180830300260574013820b0352245a013c5d7004e001c368812d1bc624740d488fe825b044c3b1812c82bb125c0d48cfa825b2d9434a4027825a2432009c0c505d6003c00182dd019200e44b5801300fa0b9c0138b4f107e258437c86d1002f1d8c213837915c6005c15c413382ba094a097c5950a2d04b60d4892a81c31a541dd83b907d503260018993018a141c17b83010606074c4a540c5801e3ecc047c5d70209000e001821c802f06dc2c04003847a005c001819305da378c001808e804f01f442182e68007005c11e8027081a000c062901914f103160628de312e503167e78de3191625f2018cf6b12bd009e01381051d7a2fc46ae40278bae003a00bc23d006205940978017004d01ae0ab816509b208e4062404f83260bd4123821700d60502013c14d02ae041c0bf8193001e00e42eb81050242013c17a8217028206742148039001e049416e82470a8e010403480c9042e0b7c2eb81050af2009c3038c5b083a07140e8854b030e2cc40b785dd017903262bc824b0db600242c381ec809f175c0908429032a175c09081c1088e181c62d8f490192013c1cc826f178e04cc1ae81fe809f009c092819b01c20e3c56686a5102215e4223869703fa013c096803d107e019438984cf08f6127c13a83ff03a206242f8419b8d4a1cac280819a83ff10bc25f41fd8dca1a9431982d10816303a0e0c0270f0231f455586a50da6181c7a4850104e2066e70d8680802f04bc0188017032504be018808f82fe0a0c007406b878a0672018c40d00d6023c0e0808f00d6066c01840c188f6127a047c08f002f003c00b8763047a1e0c1c78397159a1cdc2c0868880d700c44d980c1135e023c035800e811f00c4047812f0336070619589c2833718d45f88a1f05ee2502097c9b30183087c49f408f80621b44007808f0bae277a047c0310da2003c00b8763011e2b8c2c085d7159a27141c786f6811f20fc1bc8a1f05ba0c0c17582bb016e23f4228838f0b5101ae0928016806327244dc803906e600c4082401786f215e43378c4d0d6204740cd871d1902165c004400f8072003c0358539002e064c0c885c102fe0bb4047825f025e090a00bc0c10926005c4cc410188720402060c0c10382278c4d9894508de04e4511890b169e277a0e0c1c1097612dc0828635169e0efa0e0c007038207f4003821f1fa507f6365900f0d9e10e482a810190fe0a1c51a40c1800e07fc29c80c1020a18d42ec8439146a176c4be851b0b0e038c82040c18d52) (ReplayFast.packedGroup 6 0x189402487a50002004456f84d909b605942ca8edb02820bd433c4001800604843128175032a1c2c12185c10096137c26e801b14fa067c0008c73034e0b342b8868a8037000c385819502ea170402584db09b205942ca84dd09be02b40a083411a26063c65d80ad015e1a7c34e863300361fa40e682c9058a0564067404b8c4a2e2433d85ed09ee15c434f80a7084629f40cf80508093055c39684f70c4a009615385f080331e94016803d0242055c0a681070486170402482dd0022009400c84d909b6059429c8595087a04bc13a8d13086210d40a080e300120bd41aa83b103250066001801105ba055c0a68175009601c400c404b800605d4313819d009613dc2f28cb70cf1012e05080ad0282151c020800b032e043c20e8c1902c90066001803302ea055c02580110586111c0a6870b003213dc3de826905621dc200cc00302ea065405780ad014e0aa431985f10f9e200c40284f10a7e006460183070392071c13d81f6804b000c26a812102ae05d43968293052a0a8415180250c3e189c0ce81fd0d3e17cc1ff87bd03260bd40a08547032e117c06341fd800605d40fe85e509ed07f62f9826309e9009600182a1052a0a4c0ab81750be207f4012853e83fb000c39682a31c0205d2024c1fd007a00b408381570092000c019814d02ea1ef413487710bce0aaa0fec003006600f4083814d02ea34bc001803d029a0a3c0c7829505261cb40168121020e055c0248627033a05d413e853f03fa065c37e41fd800605d40ab827d052a0a4c396819d020e055c29f84f702ca0a3c0c7872d0486055c05080ad0282151c020800b062e043c20e8c188093090c083804903f90b3626f853f09f507f6001814d02ea01c40018175205e053413e81950f7a09a415c84df09ba1a2c0fe8000857300cc397427d806622fa024c107029a17040248003029a1ef40c9828f031e05d460180cd8aca15a42ca8d7f02bd009634f8024809300cc0b284d90b82090c0908d4d062609f417f84d9032a0a3c14982950e9a012428584051b42033213ec0330e3d025e3118ad680a3014428788130e7e131c2018421089d00f601e89b3005a26d43118fb304be24fa01ec7a5005a00f404b8f290ffe268204bc003007a279c4f4802d13be025c167849d057209f4299890b0f7a26340cb895f0a26314a13ec27d012d0ae604b803d1386149413e415f8b2a14e426a85cd0aba1ef40af403d805a025c01e8f2905710a061168f291e6101d60018074807b00cc04b8007005a135414080f10a8e097c01e84fd059a0b4430f849d0c4601040da847312c20ffc7cd87bd131e2f6401b85e709ce1862168c2b9012d0b3e12f8ad6859b000c4f886230573097c7d9403d812e097c016803d0c460a2638d89c4807b2b5c01e4281812e00b414082890c462e9a144cad705071ef424b428193e6245c3118b9e812f254401680970b5e0a040088ad68503025c4a887bd02ba2b5a103c5691aed00b62eb802d014a073e0a687bd0326000c0198a3702e900b63d2802d040e24fc4d989bf04be073c5a78b231335073e1408207127e26fc0168003135e08b44de89b3000e3ad449181cf12b21ef40a983970a9213fc45d4281840e24fc12f8318840f175c0018033005a081c14085210a5e0a0c5a789ab00aa119c3c78b7704e90a0e00180330a4a305c13989c30d1a1ef451b81528503081c13ec25f1f3509d62ca851884bf1ef423741cf862e073a103c02d040e14942978941169e24f2103c02d128a3cc47cd8ca90c760b7448c893d0022073e3de83ce805b1e9401640b78c76266a016c5d7000600b40ab814d028202b40ba80a5016e063c01b8678816f00b40a0815704be0b8419982e1029a02b400181750ac20cbc2ca81ce805b097c103801104ea02dc4d98eb512460c640168332816f175c1038011016e0636357890a816f00cc13a82070022097c05b805508da1484199843916ee04ba05bc00312d22454147818d09b6165451a80b7135509d61038011127e1abc47d42718b2a28d2103c25f05c20ccc103827115de2412138c5d705c23a74137c26f00aa2bbc5a1890284df000c48a89ab05fa02da103c25f05c20ccc4a282071279097e00187bd04be064c0ba814d0b8232dc2eb80a484c715cc29f425f8472125c7cd4033800600ca0dfc1bf0c01032606489b284a702dc4d6424798562162122cbd11e6107ae798887b1f3607ac2624237937214bc4d340d59ec2035210fc90b169e268210ec3dd042b26e404e852f169e269a107c057143a3e6c4d18807043508264db839d1c2d000e3da800283ff136c63c41fd833e0aaa0f6ca4302d1078e2d185a507863bc20e9c30b037616f45c98fb080071e6c00141d18b0a26320dbc6630b8106d64e2890d032f147c22241778a4a04ee4e18623138904d620e86230e01040600380f995363f3a06cc3331f35034616e849719f61f6c06c840881932c1449140b78a5e2dca016ca35005a040204bce69128900fe1168f9a807b273c14089f280071ec400140398246166c2ae402785d625aa006c2eb12ae18ec4af40038072000c013800d032617040bf80b70b9e090c2e885cf02421b4429c8447014a04d40a6803f05da00f4064403f872611aa01ec1ef03221d8405282c302ae065427e833701ae061c0a0846b14f60e641cd86d10aa202a434c86d30f9a))) (q (ReplayFast.packedGroup 6 0x2462014c7bd20fe165427e83f506623ecc1c683fb13d6263c827831900510cc61fa87bd20fe13f40008fb30806155c1fc832b852219b41f4896104220cc4195859287f314e42ca819702be04bc28c85770af60fe471883e4880714e42ca89710272174c2ea87c511fd0fee1bc86311236248c76d813911f10fd62e8800087d30de41cf89550053015c01443d7928e24f41e5c62f15ad0efe2ca855911ae12045f643b98bbe038a1dbc143076b056407b83b38c5e3baa1d8c6310c5e24821cec98710ce248a1cac9f31332219c49a438d92da25e4433891c870b31a40d543838d06031a1bdc37912ad04ce6348bd702662daa1a2c3a90689087e052821e86f33024302853480ff298c08b9032806700cc03f425b8066096a1aec03316ed0d560198ad4842700cc109400380061b121a5c0030a9d0176001805c80db000c03643498006140a042c00301090d0e0198c288683000c1bd433d806623da13bc03304ed0cc601987f4865700cc41d4029806600a2190c0330abd0c4e0198312863300cc31f431580661fda039c00300e50bfe001856285ef000c3a542f380661eaa173c003172d0986001826085cb000c19e42e18006292216fc0030ae90b460018560859f000c1f442cd8066109a164c0331a1d0b16001881e8567000c2a942b180664042156c03309910aae00184ae8553000c6d742a78006309a139c00304e50a9601982fe854700cc38342a180662ff214cc00305e50a56001844c852700cc80f428b80063e3a120c003048109ee0018f6484f300cc7c1426f8006405a131c0031edd09460198d44849f00cc461423b8066093a0adc03302b508d6019869a845300cc555421f806628da10ac0331a9908460198aae83fb00cc11a41f7806629e20f4c03315ed073e0198780838f00cc3c141b3800606ca0d5c00313f1069e001896882eb000c0ba41a58006265a0cfc003129d0586001891482b3000c4de4151800627fa0a1c00313e104460018a0681ef000c4d540e180062732067c0030d8d033600189e6818f00cc3b740bf80661dc2057c0031265029e001898081171a7c1a140839b9203dc568407196ba245a02dc3bd19a6387a027c003160a24ca01ec229130900b60018997000e260480b8291069e378c40681ad00ae094425588011c0609e2012cca10bb617646d2865480370e5c0d540018006000400d8107004a09040bf8003006605d40ab829900690096001802d00220b7400d814d000200940aa833503c2013c2eb8eab04750096016803d0022006c083800102fe00940a6403d8006006c0838175000205fc02d814c805b000c019801b020e05d4000817f0d26055c0168b77006900b6000801b02fe00b419a803d04aa08f40f485db0a72044201ec001003605fc016833502aa17040ab814d020e000c01981750d26065445f857f1f2e391401e819305da09c40108165031e311c5558394805b000c00d810702ea00040bf814d005a016e2bf819280af00cc0a8402d8036041c000817f02ae053400180330b8205d40ca88bf004a00f412a818f051e056c12d802c807b00cc6978d0f0c6500b601986e505ca129c6424025800605d47cb82ed000605d401085d7033a16b40c8401b8006000400d893f136626f44dc8c6f0d26261c75a892304022dd44b8401b8002009400d894508de1d1c4f18fb30c82015a00dc001004a006c082802d0d760eca016c003020a1aec729401b8002009400d846f0d76055419a8635132600b41e28b4f051500b631a80e08037000401284b700360b74008849719f60f3c6868490804b1ea4001803d005a009400082810e8e016c31c82fd08ba01ca01ec001005a04147d98003000200b401280110c720bf4039808b064100b6000803d00e226844f1802d13d101c6001803d004a0004038805b0c72160c2eb8d0d066609ba038c001007a014619a8fb2807b0094000844700a200f402bc1390e36087c4e140518006004431c82fd03c2175c2ed85d90ef6135c1c78915122e24440a18c9e807b00047cd803d143e0852024c003017d00f67cd8001143e0f72012c00112a2252c012893d005b14bc02b4025800600044a58945129e00940088cab0a66149447d894116ba022c1fa8938804b251400dc0010b7d00660128036800300f40a6815700020064008801b02d2148c0b2800f8f7a003a00dc0330032004401e802d02ae053400d87bd0326085c17a819d0282065c17f401b89aa00640008521007a041c016814d05421ef40c9821705ea06740a0866b008211cc1ff85f30f4a170400d85f1020d00663d2800300660004290803d02ae05340ba801902d20ccc29181650f7a064c024828f031e0374427827480970a4414782ed16ba063a00cc001007a055c00c87bd0093000c0a68175032609a4156802589da15f200cc03d005a041c0008019029a17040e7801b80060484313819d0c3e0a3c0c784d50a42055c0ba80a50bce1ef40c9801b0352010418b80c70d0a2de471081608037000c0ab81750f32050200cc14d003200cc001801b02ae13ac0ba85ef054a1dd200dc00305260a540ab84ef02ea1a7c2f5853f06d20aca00cc14d004a0a3c0c780190be2090c0908199034a0674335804100160c5c108841d17c10066001828f031e1cb40ab81750472033427c4001807a041c016812102ae053400c81690106) (q (ReplayFast.packedGroup 6 0x371c0ac403d807a03e2001c7bd0032000c04189468007000432e84d5005a1ef400c8003033e0a640ac80db02720582001c0010cba135401687bd00520064042893b0086000c2e381cb00f5010e49f80db00850216000865d09aa00b43de8029003204c407680030396034c03dc0e507760b52001c53909aa168403d817d0b9a000c04280890ba2175411540ed8a72197426a80db087a2b5c07684db0d5e314c47e40ed92b203b41cb8605193d036e29c85a102fa036c02085cd0006042a098c5390b420b7c4c386af120205f406d85cd0a3a000c085804108ae0e0c0df410b8c8a229c085402d8f7a00b408889511332006405dcbad137d00b601683d7005a02ec09889a31b4624aa098c0bb005a1ef41d88f7681f30ec456b40bb805a02ec6be8f9a817700b40148019076a00f606c8187077e136c7cd852f18a6255a016c7bd005a251c49d8319000200b449f87bd1276251c2e88949007a010e5cd88fa807b24ec0cb8b57126d00b629c80010cba13543de8029003200b4041803d0396010c23884350862002405d80d381a61abc56b80df8c6223e2069cea7130d02ee42b8858807b00f40d281591736058201ec03d0d5e2eb4480403d8ba2261c4db8a8d0a72261c1b085d1136e034c0f782c3007a092c2a88bd70da6161c3fc8517083a35b4307403d8a72002421a84f2805b1ef400c8083000200643de802d0532000400c87bd005a0e7456b8631175a247a016c0f10cba135422384fd032e002c21a8009005a00f4041c143136a2eb44c7403d807a0bdc1c2403d9f3600f45d684db12aa0a3c15c403d930e211c4ac853718a603b440a84e509c6073439f402d8d423b42014c029029a00b42e0402980321ef407c803d02860ed401e819f0f7a050c014815902720cac0b085a10a7205f406d8fb30c6202bc76d80410792042c5d78170807b1ef400c907f0b62037c3de8029029e006400085e31f36148456b8083017610f4230803d0c5e0e4c552899c817702ec00d898e817702ec56b40839f3641fc223808302f204c427e8589101a054a0bcd07f03e626d2098cf9b073e154434c881703e614da06fc7bd02f20062014c019005205d40ca814d0b820bb414883570f7a064c1c9880d0a86378c6e48d8f15a20f6411781310956143c2b68b4a805300a406f83b6829725e4317896e817718bc1bd402981760fe405d87af0176212c05d80010cba13543de80288177006405d811112a2260c6b089be817714e4000865d0176006406f819f0286029c0ac87bd034a09bc1a783db07b204e40b9826d02c23ecc31880af0016010421a84310c8a00241a5814b0336075c0d88e6081bf02ec2b287bd210d020e0788533010502ee05d803f017606e405d80df1f360ccc6be8ad70c5e18c41bc8674837327cc0d6c9ad076626fa06fc97912e20ecc4b740bb81761ebc3de80bb1096051c2a380010cba135401480df014d02ee00c87bd0176067c2dd893881771ef429c801901760894000817901be41fc7cd81f301070a444c389050726020a0bcc0a712e215a41a440bb8f7a006405d80f9822205e44df40bb80021ef429c80190176037c83f85d103e603e206fc65d09aa050c0d2826f069e06b41ed826d02e617342c38bd703561a841af82328177029c4bc897109b63ecc629863112a6065c48e40198002173c00c40298bf23e6c0a98393035a378c13686cb1b562dd200cc01902ea1ef40c9814d0002174410f4019803227cc4df87bd0c2a26644a880010b2a0ecc7cd8fb30272219c4d685210c3e245c49a84d51afe16d400580410d8210d43228065050a06e4390822704ce081200cc019127e396400c819f128e24fc00085950f7a24ec2e88e6307662e6c49e88fb1afe16e464d401980021ef400c83fb01763e6c1e58521047200a411640bb930e26bc7cd88670a4208e44918fc30053135432e80ab001601042cb84b90c8a16d430b806480331ef400085e3003226d40148dc7134500a64c781430b2a04e44868d7f0037006c4b0401987ea1ef400c8159051600a46e380f68053165409c81611afe0bdc15681a6803316541fa87bd0002100c00c83b31f3626941998edb08d1006600080290f7a0fd420184fd09aa197456b8f9b027218c41f2801902be243c47c857b0d4e1b6464d8e410d820a140dc838f072e0e641cd85930e42180447e84a101be374c20783c105b5006626a85951afe006436c8c9b072e02ec48d40198032258a1f2c4d50b2a240448f80bb801602ec21a843118421a3c1f24403930e2a6c1df853919360e5c06b895887f7182c4e243cb95ae1c6c31889248157135405543bf8796266a014c001005227cc4df85c113060ecc4d684d50cba1ef411289990e36219c2a389cf126a16546bf80410b6a25ac3228065185e06e414281c51cc100a6014814d005b04840ab82ed0f7a00b207ec565077d00b60ba8357032609f457f83931bc6015c1ed82110dc603f2014c029007e00a400084d50cba1ef401683f982b20cae38d80e0805b41fc00085f91f36148411c8153072620346f183d90b0e1b2c13685b51d7d00a638587bd005a00a419583e9927e371c49e432b8e161ef4016802920fe165427e83f507d23ecc7cd855706663b6c19543e9891e3e6a016c19f005a07bc14c40298f7a00a44a3893b12720e4c1fa87f2866315945c1431990ce) (ReplayFast.packedGroup 6 0x1ae00189ed1f3602740d48b3e8023000c068400580321ea400080710242000c0bf80f102ca02b403880e50486001406d819d01e2055c11c81650242000c0bf85c10da2000400882c302160bb403580c10b120b92085c12102ca136410a819502ea0c4c1ac40f180e200041218121000605fc2e086d1000a039406d819d00220b740e3838f0ba60fda072c243000601c42e08001000a00440ba818301ca088c157834d0ba2170c64140e580e2000c0bf80f1000a0044161814d032a05d41e981ef060e055c0bc8804800b1ea400282430b9e00141218255000601c40bf814d02ea041c34980e505da00840ce815517690396083817f1f2e05d2061c35d02ad021e7228156800b00042e7800300e217040bf8121000a05941268071000605fc00281650242090404380ad82d2174409e408780e20534001817f0b82055c002808702ca048412083d3015a0644061806b0c5a08a409940c3851e0a92035c071000605d42e1844702ae05940bf81210da205340ca83d3031e201c11c821500d6071c1d3823b0e220d041b48367023502b6038814d000605fc2e08157000a021c176816509b2048412080ad0186063c147834281873adc0728221068902b62bb80ac8183042c35380ad1d6e019408e871d02b902b635580c0810f05940ca81750097053c1148358800b000c038817f02420014316819d02fa1704025824080ff1744120404b866e000c038817f02ea0f4c2e885c30322024c5368132800b05f419b84fd00e2055c2e0800302fe04843688241029a05d41e9804b0282021c2e18191000a05a43158e450126073c0e3813304b60e942c9400583de13f42e086d1032a05d41e98005023e063c147827d00fe02fc1b380c3039e164c252875f0ae2031a043c157028202b40ba810b010e136c2b4867f023f1704368819502ea00140c781810b1616340c4807f87460ab2002c66500fe0ea4298840f0009021e2ca86a7010e05b2025c4fd00e2055c2e0800302fe04843688241029a05d422e81390096063c0b4862b031617442e181910126047c0ad8593039d062e0ba85c1032a06042c5858d04b606260bc86e483030d542e0417d80e2055c2e0800302fe0484368814d02ea088c1768c09031e073c0e383110b0e0e3c1fb8b4b065e15942b485c30902156209ec8330321042e356824881ab0e3c0e340718032000c03881510286067c06a818b02c1022629c80890a2d0356001807102a2067c06a863903090356001807102a2050c085800101aa0384403848301ed042e001807102a2050c22e80d58022288a038c07101aa1ea44f940d580e204f400889470c720bf4486845d0216000c0be800080e301c408580d5128218a41c340d580e2042c314813d00223cc40c080d51746037402380e71876357a0c0c1a91cca23ea038c10b0c5204f4008863905fa06040c4819700e21ea44e784e1033606b44f4419b8c521a4c10940718f5201c20cbc13d0022062431c810b0c52065c0cd81b1100e132a0d8c2391439066e0858629027a18e40c08189032e1b4400181250589065e09e8011075201fc002859d08762c3c28b4189827a0bf431c810b0c5200440c4819703361ea40d6c917139e201c58d89ac8337042c0c487a913063e5c4f441978c72117417e87a9122d06260c0813d05f618e408586290022001c1e986d1000206247988251049a15442c685f712e6201c1cf899d0d4a20046f6823104ee1c4a0c4c6d10c52001c79882510a42161c5608516830300d409e82fd021618a40088181122e0e2c0c3c5951db5060601a813d021618a400380030da206040c481970336061c798419b8da209420cbc639002217dc403899d200e26ba0c4c6d10c52001c1678f3104a2061e2808606830318e400880030b2a3b6c10d8521025e0224199417d82e2083a0bcc235059209f4319413d827a042c51183fa82e3118440384e8827b042c0c280010216288c7d9887702720622085c00313da252c09e810a82bb00e40588008827b04f4001894b02ba004417e891102e2201c1224171800604f4076415d827a3e6a09cc329030604e209ec003129627b409e810a829f16441d08b10827b000c00083dd000602741948183046e04e6332841703bd04c62e8805c821718e459f40f980062f6a076c1051e6103963758e4281a3050c5118150801f2f447d940038006004400786030f7a03440a6819307ce085c17a86cb0dda1bbc378819d043205042e084450dd208f41dd864c81a3000c3de801101a2003a06dcf6105f20532007c7a5001e17040a681750f7a064c00085d1014a32da014c7010321003e001828301b6003c4a08947000600443de8cfb000200a409e40db84be000a069c5d30c1a15741c484b3187629ca007c0030022034c007814c81a7000c3de80bb82ba0042044c431086a30ec00240858d82321c032403d90ce02ba001c7a50002130400180198b9e0002001c019000605d40a687bd005b064c5d681568007000c01f80030f7a006400087af005a044405d8998805b0fe4436803d10da00b45d6839c805b2eb40ff8c5312b2051c014c65d09aa151c055800b00820c5c25c864516f201940c081da80070064000802d000627cc0d684d50cba26fc7d986af0c62245c06d89348007000c1f487bd003200a4041403d975a26d2014c0030052006401e80f70087)))) (q (q (ReplayFast.packedGroup 6 0xa540a481dd07ee04240328163149e153422b8bcc8273000400287bd07aa047c09c8001000a1ef41ea80f3028e3cc4002814b060623fc48283510ad2422a0a5c9870a6624020a3c001000a0f5408f8f3100020f542908333025e006c20e8701088104e6311813792160c0c4c640f381e6266208fc90d0606263a071c1a5060202ba070c5970ce1029e49a8305122d010e4ac82f11209008e24e8f30800b00142e78023019a010c50f815080871e94021404980020c2c77e8d0d0bb201140ec80e2808700142e780230092008c05380f700860442053c0230222029c00281590e36038428a81f51469044e36e8c0081ff03fc06340238046173c0024051846e1a1c2324023804601443de811300aa008c7d9811f0bf604ce4c2863b131904b629083330b2a0b8a08fc96f0c7625da08dcbf71365044e2eb8004811f00043fe8b9303ca2b0c0598f58804700142e7808f000a04040008b4f004504067cd8fb307ba12ec50f85251385023e3d28001000a008c3de8005011e2d3c3418f9b02a617ec085408f8002001401180050f7a040404784d50ca22d3c2e7866d000e3e6c0a9837102163ecc676841f04da2e1c64d410b99b225c2080c001000a1944080810b0046033e00084d50a8e14441918041179a11cc24d80ce821700040808005108a210c011410180020014068802281ff0b7c2b48f2a81a3000426a86510a8e0c8c020800b0b66112421980d1016621a206cc34d017d03463778ecf0011023e0008005004600042e2800480e300040f0830b04d5008e04c8f9a801f0cec0004005804603440118005001d01ae00083d50ccd005e11b8f30800b005c0a38001000a00d401180d9002e023c03581d320e215a42e88ce280d70364035818500462b744f640178002008c0478511040600040478511004600140388185002d03663d4800481af159419e408f80461d1a038c297000101ae47c89231736247a01ec001037628b4578830b0d66098c0a482d500ca0f0c14286f3099a1ada011c7a5000b008c088806b000a01c40d28143007a03e47cd40718ba20a2c1664023804601ac038898313320d440f989be80e3008c03580d900d6023c3368023000a03fc03883510ba207cc7f64071800a01ac047866d01fe254c03881ef1cba035c0a540ff98d20d4a047c02300d6023c06cc52912f1023e011806b000a03640478f9b10ce03e4780892281f3000429081bb06162bc451681490ff630ac11c867d0d660ccc1fb843d01e3039c561408f80020014011897100e215a404740d980020b7c56b8631011e247a038c06b071900fe4da85331219008e011806b000a00fc4bc898f0ba2156a01fc02300d601c40e04023800201ac002802313e626644df803f12d63fd449a83b3173626b41968916807f26fc30a8999030e1e4a011c06b007e008c4c789b512c203647b589c481b301ac011898f12f20d444da803f0cda16545dc83db1b8e3e6c2b281731346148472f4023800201ac002802300e23e6c11c851107960402011c06b007e19b400384fd00e2008a06bc00112da25c448e8b9b065a23fa011c2cd18d208447d286e31862008a038c5d1000900fe035803f131e26d4144818700e100fe06b803f15ae18c430f806b000a001c2e880d9123e24742318de281b300042e881bb07222bc451682950c020d3405c806f0aca0ada06bc005030e036429c80d6811f1924037406b80d627cc3de808e81cb0004184818717c6165400981bb145a045c33e8f3d0d6602e4084857711ae101a035c00100d61ef40728f9b1f662f44015823881cb1ef403580051f363ecc10181710c520f7206dc0db0902183206dc2a10b0e1572060c0010376123205dc0b3021d01ae000800515ae1ef45e8832700d6000429c843d21ae13ca035cf9b00d602b6314809c812f0fb449740838762268c323892a80af00041bf845d096900b60008309030e2f8c016838115e21882016c001030e0c245f18595023215dc2e882b1071e0b540718e3108f2101a011c0570a110016002802313861c6c4d94023800a2edc1fd4005810600144ef898d14463ecc4f1861f093a3ca400089b31f362e6c05d890a800b00b40118005010619b407f8097131e26d41a88fb3020a3ca429c84d503e602b205dc081001502b64c783510b2a2ee419883da8107008c04189b300023e6c7d985331e5200ac4854083805a008c04b8f9b00d700044da8d7d0a6600ac4864037800225c42478533005623fa011c001004626cc7d9849d07aa0632016cbb713e5008e27e8bb7136a3ecc082849d1e521abc0da401b8a7204bc13a8431077100663de81048027000429c843d21ae04ba002c143176e0332001c29f000300640028001006a008c001802d02e9000e00080230006004c03580010046001401a8083003600040118013006a000c5d689b8803700040118e9700270014000802308de02ea000c001000609040ba800504d2000c05f80118ba2170a000c003000a02b40098037018200dc009800506fa004407c80010bc63a5c00d40c1800a0df409b4037802600141be801101f2000c4f6899313722594629803709ce3e6a05dc003094502b64a889f314023a5c4cc406b82863a5c0a840138006001400980bb0259004e001806b0226000c009406b80d606140358003000a3ecc511841b131e06a4038cb9b1219) (q (ReplayFast.packedGroup 6 0x1a9c598803d0156022474f810f014219ac020854709aa11cc1ff80cf005600bc01c8aa1027500f62ca85588073033c017808102ed00ae798800f010206047d940258002061c1c88076803f00e43778024801f0004002836d063e003c7b187c31c560aec03080b3003e00d43d38a97075e04a4244817b04b20fc200fc001000a0db40078e2b003e02bc08887bd02a2190c09f818b15ad007e000800506da003c71587bd027e00ac3048f31000200141b6800f1c561ef409f802b003e1744028835d124626fc4cd80a71b45007e000831f000a0db400782bb0f8602cc7b181830aee00e403383ab00120134244400f80021ef40078155000a04fc0158017003e01e429780d1143e268200fc9b3014e287a007c001000a0804051800f01ee1ef4327400f8f5200043de80a3000a08040078079003e01541ae401f8002001410080a30f7a14bc2eb8116801f00043de80a300f20004002820101461ef4290822d0a5e16541718116800b0004002800f003e01240a2807d01d601cc578834d0ba2110401e8c8d145500f60008a2d15e20524615826303760a5432f8163007a104a039c0eb000a007c0248137011e28ac349807281d7012400f8005034a0c0c0b04073803e003c07f80348093000400f8005009201cc14d841480e70004024800505ba03ea024c01f001e00d4002807301c6023c02485690545026e0bc818080e7001400f80730296003c01a808f01d2141c2a2869301fd023e3d2800e80e700041ea807300ef01b414040738002003c1ea831b0f4a041403a8001001e1e9418d81051e62000400787a507aa007c01a815307ba042c780811a80db1714000402f936a188c4d9401f8f52003e0008005001e007c20a814505360004002800f003e10541058145011e00bc1748005011e003c00f815502da3cc2024c14d130d00be07182e70602143200fc001000a003c017807d003e0b740dd86b301e6023c2e882d503aa0e3c0fb401f800a003c017807d011e01b400f804900ed007e0008005001e00bc03e808f00da3a2c77e816b079a09740f0813705ba175c6518441033223cc00f406d81e60b9c1818072805f01b42e78005001e00bc047809b03023cc4074c507098a18d47c3409b80da0014007802f011e141c5a783350a8a05cc542406d800a003c01780270cda023c283806d05d6258436882cc805f003c047802f1a1a173c1e286d680ef023c2e786d6805f0004288802e80a70f54265402f8002023c15383d5059e1494076400f805e173c002808f001e01dc029809b01b718a4630409b80ee026c0ad405f800204640f8805f0af634c437f80db0169026e000800505ba00bc03b8be3001e186c67540778002003c047800500ee00ac04d80a7200e034649082ef12ad029e53b892281372594177892e811315dc2cb8477080d01de000829b005d015e26785d10aee0a4c2c380f4806f000408c805f20c500be000800f011e00140aa8037014e17f4017405392220c1449740378002003c00282dd01d600da021c5d7067900de000800f011e00141538037059e015c193845b0c9e0b8201bc33f054d00be09c83fd060a1432007c001011e00bc00780370132173c0f54037805e173c00080a3011e112c000808f01460cd47988001005e023c10e800f006e028c0038043041211942978d2512ad010e2eb802e801f0004017808f0b9e010c04c807900023a2c1c785cf00ee078400385d7001e196421b83e30c3a083436581990566326c1ad89e88087000401785cf011e03a2017c08f000a0224068802f17a20ce400280d105ba03ec000402f800206ec16e8007005600bc455818917c6010c0f885d30ba20af420884cf0136403c05080c1092a014c0b78e29039e14842c383ee81a30004044808f000a034415380a30c9e045e17089ac8113023c0448117028609cc17f4117800202240c68a2d01422bc40f8808f022e028c2088239018212540298f310c1a38a420d4117811e2f442654089800206340dd808f000a0b741ea81170d660a1c28c80890a4209120c6c08f020a06340398d6b054d063600080e98146015c36b40d185520bc4039408f81d2173c00287bd011e03a401380d1082a01f40c080cf1e620036006813281a3001403e853d03fa161c17140cf8002194c42180d1108a033a0c5c0af05de069a0c4c1a705e20582047c00101d200143de808f030a17140a241858002194c0388e8b1dfa293c0b588530b8a39d2047c0010f7a03a400282dd02fa05140fc8265149e30e406e8a99011d05f60388048827302bc182816081d3000400282dd0f7a04e420a807d02fa03ec002818101d2263c4c686231b6d06061b882eb02a505f6000800500fa105416e80fb000a05e4074800503a205e603e8415010205ce63f82eb1f950206000800b0cd602020a5c1a505d6069a013c027133104e63de8005027205140a5816d000a051416e8485004505c64958301131d05b6754852502a605361808922829700041328444827300043de800502720694181816107220f540a5413980021ef400282dd0272053408f815b0c3e188c317827f09aa04dc57885d1037628b413186b31f62052403282d503ba0a1435b8a4f0e11056e11c8f30829b000409c839102970a040a3c29b000104e600087bd000a0b741ea81390cbe2bc40dd8a2d17c619f42e98d0504c6) (ReplayFast.packedGroup 6 0x8e45324063801a187c002807900d2021201fc001000a00ae07785d3017200fa011c00d0032001405187bd012d006600c802b1f36003401186230049006600c800c8057003400081370c46047a006cfb3001a00ac0068001028a01f407c8f3080bb0c0c488403f825a01a436085d1007d00ae0008005014600ac675405b800a0184000809101560464064810d1595016608c80c9048d011e2ea85d31a0a02f404f80b50d8200fc310808f0b4d00fe0888135164e0ada018c06300b2029a015c00500c200041638118802f00ac03c8016801b003400081611ad6056200bc1270f4600aa006c00d0002005a017c71d01c21572013c5950bb2176c36f401781323cc2007c1230ca21afc2ed843301790036000800d002e00040074025800200fa011c00117b9005e0a28e3e801f0034002800f19d638fa007c061068a2d2407d400d801a005c00087a500463cc411c8001001e0274299807d143e242a011c00d002e1e940008987120a26e41e889b4802f0014000806100a203d405c8080801b00040ad800d000236b4798800f800a013c6ff807b00020fac199400d800a08040008f310a661ef41fe891680030034000800f0556173c017400f8002003c00b814b1f65005e00080750002003c0d480e31f6500060118017001e00343bb806d0001008e0008017001e00342e7802301d2008c0128bf1002e003c83940258046003c7d740238002008c2e78017001e0f3c03b4001805e009c017802500860004023804300b5000600b80050062000402e4031808600c202dc035006300bc00b800d00b500be006802f020900960128027804e005c007803102da28740b84031802e00341014027802e0034192402580860034002827b00d6009401383bd05aa177c20040258062009202dc2cf17e20a9a018c017001e003438b805b01761a4c4c68031138502ee00b800d06e5016e006800504f6005c0358001877a016c0008ef701da0022035c00d0e2e005c5f882ce805f010c04b4017802e173c006802f00d6025e06d809680d7003c00b806b018a00be02180178176031c080800d002e2d3c19a800f005e15a47cf82de8177005c00685d704f5005e00b802f0202011e063800f0ad2155200bc02f001a041400b827b0a7a011c2cf80ba802f003400780170d2631c205dc5df04ad011e006903d001a00bc1548105001e3974736402f820214f40068005004e06a401780bb03f20374094807b008e0ef4561810f050e028428e843f054e045c29782d08203003401a800f036503a6074810081db0eec076400183c6000209ac163000104b6578800082530994000411b827e000208ccd3100010446165800082170eb400041098f3e000207fc3df000103ee79d800081ef0e4400040f5952e000205ac0b50001026604c800081e319dc00040ef945a0002076cbd30001000e001836a81d7208c00040d187c20002067cf3d0001033677e800081973a2c00040c997c6000205dcb93000102de5fd800081671acc00040ab81960002053cc1b0001028e62e800081372074000409186120002047c2b50001022615f800081070b0400040818576000203cc375000101a61bb800080c30db40004059837a000202ac1bb0001014e0d7800080a30c74000404f86160002013c30d0001008e1918000801b1e9400685cf0046003402180af001e069443381428047009c00680430046173c041404980b2261a021c5110001009e000800d001e14442e78395000200342e781470a22008c013800f082a00e438d83cb1389009e5a78001001a14440a38023001e010c01380390fda001c10881f70ba2118c415863113d6001c2a18e450d220bca021c7ed072e3d74318891a8073248c31889b4804f00040068511001e173c1ca8001001a051c288800f082a3e6c0008023001a173c0138511001e051c20a90b30c620f2c491402b8d4e00aa013c59515c1008e000800d001e14440a380c4801b003c0068023019a038c0274023801a003c011848b018a008c00680390916011c0138f3100020c34290822d00d22e4c06e82650085009e000830d0916001c01383ad03f20e3c7988c9b0bbe35f436c8464808707940fd8108804700340118049001e009402184150ad20322024c00d000a01b40178027893a003c0138f30805f00041868b9303f2037403d80f0804f05b471f4023801a003c0138023082a3e6a015c02f0001008e013800d00da008a013c00d001e00ac013800f082a03bc5a7804915ad01362eb8054809301242928eae8093248c31e89b2805f049c024402b801a003c0c3816d00da38fa013c53b13d1009600780ee801b00340668159004e000400680cd0646003c02083910cd6151c26a800b004a052c23983f303560fe42ef83c701750036006802b005e00e64f489ad012226fa017c02f1e5201cc2b485d700aa3042017cf31005e003c026402f80a60002015c00d005e00ac4df8f3117e202044e7402f8cd613542a3804108e60ffc067802f0072081a015cf3100020e44007808103022b5a013c09101ed009608880cf001604d40a1400d801e0094015800d13d226fc0138252801b003c028800d1e5201847cd4073816e26ca033c5950a7a0b8a030c12d045901460078f31009b026c56b404982de057423d87d6805700040128323008219ac067854709aa210c5e6847300ca))) (q (ReplayFast.packedGroup 6 0xd42e087bd0326009c0b2823d02ae0c540158191020e0024089800f800a001c86c824f002a143a004c001000a001c1c780350b821ef40c9800b02ae00ac01482ed014a064408390d9017e00543a8834d09420d1c308800f03ce002200ec0350016194c03881e1003a013c022823f0d4e007a013c001000a1ef400581930056029401782ed01ae009a017c5fb000900ae2eb800a80330014000802b0f7a041c005804d005e00640c88033067a0012019c001000a055c0b280350ae215cc0008007000a064c2e0802521b2143a012c001032617040128662803300040028193002e0062017c06d001500ae033800a805304ac002401d801605f40c2400b8f4a002a00cc5fb05d9002e00080050016055c2e08019014a391200dc061012202ac08d80588017000400585c1024200a40b2801b0f7a005c0c8801d006600bc0b484d1008600aa019c001036d00be000800b048600a400d80170b8200740888147005e035405b8347023a02e40758064805f135432e85770822174c2ea845519ba1b7a014c0050002002c2e082430f7a006c00b801d008e18da00dc0010f7a064c176803900331744005c0010032002c3de8121048600040b285c1024a000408385c10326001486c86e10dc600a4063806f06ca006a014c005000e15bc2b68633000205942c4803a80370004002800702ca022c18a86e48017000409085c10f7a00640c9800b002e06440b28315042a006c7aa86e480370004002815700360cf400280070ae215cc319401b800a00040c990d9020d006600087bd0326048408385c1003600640ce8157000e00143138569205e0724449803f00790066000801b0052002c3de8121048600040c981070b82055c00c802f031e07a42c6858b006600140038569007e1b94045835c807f00141b2806e805f14e4027843d1bfe0faa00cc001000a055c2b484db0032041a00dc00109fa002c3de81930242041c2e08017003606441c7828d07360e645eb859309520c843078627038a067402782d28053000400380050f7a064c09081070b8200bc0ce8627112607240ab902f007e00a40c788e30dc2010400081e90b8101062c686e5049e18ca014c0010a7a048409480dd02160a1c28e841d0bbe00a201fc00100161ef42e08187051a006a017c00100161ef40c981210b82090c0d4818f051a006c017858d0b1600040028157020e00cc3728e45000e0014127808a805f00040d481e9031d006e0008121002e1982005c0010036002c0ce87bd005e041a00dc001001606743de819305da006c187403d8152143a017c1570002064c17682610002001400381210c4e170481781650392224c2b98633007e16442c786e48017000417687bd0326170400581410082063c017808d02c900be00087bd008200f40178001000a16540c7819305da17041a881150ab9010600087bd001600f40c982ed0072006c01f8587000200bc02780b10ab21574240882d008200240ee82d68083013c0b382d90b5500fe00085c10486203200dc001000a1ef401e819305da00e400d80fd153900f600280010047055c0c98f0105d9002e00081570b821ef40c982ed0242090c00581650046000426c81ef020e0b0c07b81690c4a109410a880d0b220ae414e81a08017000400281570f7a064c17683510a7a07cc2ca800b005e14f401e88d7025d002e26a866b0016010423983f316622c942ac40398002170412186e6805f1594130402386c60a9200cc0010d72055a006cd11031d001e0008194800b05d4000c001001a0014675800701323e6a002c005000e000404c800d00b60062002c00d000e000404c8005003305147cd4005801a00040038099000a33ac7cd4005800a001c00080911596176c078400d800e173c00c800700020264017800d00a2008a017c5d7000d00367cd800d000204dc31a805d1325006600c85cf000d00663de800d005e04cc0398b9b003100be3de8001000e02640388a64804b0c5436e4023800a0184000809b0c96020200cc00d0002242c31d8902800f003400381430c52008c0a84007800e003400c87a5012d006600380350032003400280a30046106c012803880471e94003c019001a0004002800702c2050c31880af014606945cd8158800f00640068023000e025c20d8025005e00e60008e2914ca0284077402f800e009400c800d012e2f440118001000a00bc2bb80b7025a2992017c00500aa000401c80b7005e034201cc0050822175406085d3017a12540b74025801a00040568024800f008c0008007028a3e6c00680390002009429980de800f008c000800706662994003800d0c3e00642ea8001066601142e88023000a03bc0278feb017212f47cd838f01e6047c6348440800f00fc00c8055001a187c031808901fe02841ff8069000e136c27c40078032001408880230ba2001c4df8a9b0092326a034c019000a0444011800100fa00fc2b48905178226bc2ea801900aa003430f806301fe103c26a80050112174405a83890d82021407382850e321c2435b403f80320154006861f0002001401f85d500d215dc05b80d1186e03fa034c055000200140348089005f02e40174069800a174405b86b5026a174c05e82b6807f006401f80050ba20154011800d0c3e000426a8063011202e438e834700d2110c35387090c2d01a6011800102be) (q (ReplayFast.packedGroup 5 0x55a001c0350002003c00285c1010e00342e780010022002400a80130b821f443318001001200140078017020e0f4c0ab8019033a055481785ef0346000400a8011001200140038107180a09e42b980028033000400b82ed001a0044030810900a6040c2ec80bc802f002c00080150026063c69285c0802700342e78001002a002c0098193020e17041b78011000a00240068001002e08f42e087d1155a032a00bc00d0002004c0c98017033a3bb406640178012004400580150002041c2e087d11e49004e007800500021704043800d001202440098eab03ca0ea4055806100420d1478b8259169202f45908c2b0105004e000800f000a004c04385c0802700342e7800105da055c00980010016001400385c102ca08f402540138002002c00a8157020e004c0f64015802200040c8401384e20032008c5d70019003e0058005001a000434985cf020d00360048001000a055c00885c30026002c000812103221b34007800d036d004e1ae8034801f003c0098131000a00040098035001a008a009c0090002001400780110b86004c0ce80d90259004e00280090002002c00885c302421704368800d012a064a008c5d1001f002400080050016090401a81070d26030a006c7a90012000400581210b82090400781690c5600340c78015032200440518d1103390046000818f203a0bb2006c0010016003409085c10da21b240008009048202440078121001a005400885d50c410046000800502d203bc050801102ca11740ab83331c510036000800b0242003c0b4862b0b8200540c88013033a00340058001002a064400781690242195c00480010482004c2e08243003600b2009c0090002002c090800f02d200540c885c10482028c176801102ca039432d4011800204f4005400f801e00540048001000a170c061400f8012000400581210b82090400a81910022063c00982ed0146003a009cd23001500460008009002a090404880190022018405580310ce60462008c0010012002c1208091003203242e08011002a064409080170c5a024c121801302ca111c36882ed0d7a017c0a786a3090e204c37a40198002002412082430b82015c01b40178122028c02a804301de033c06480b90aee034a00ac009000201fa008c009000a000400882408027000429c8013031e17440c8801500aa010c02880b304e9005600580010b82003e0ce862d1a21002e004800102fd002600585cf001e002400280010185003e000800b0bae19a2004c001004e059400c81410012063c3de807d006a064c2e08157020e36c417680170322009400740098002009c00c87bd003a067401581c30002) (ReplayFast.packedGroup 0 0x15000a002c00080031df2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476684 : (runProg 6 (evenMask 217) (s2476684,get4 s2476684 0) p2476684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h58 h106 h112 h113 h122 h128 h181
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2476684 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3545,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z984,Z4164,Z984,Z984⟩,Z1695,(R Z2593 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3951,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1196,Z1895,(R Z2750 u125 125)⟩,⟨⟨Z556,Z4019,Z556,Z556⟩,Z1393,Z2175,Z2854⟩,⟨⟨(R u112 Z778 112),Z4088,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1519,(R u112 Z2369 112),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3854,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1039,Z1749,Z2648⟩,⟨⟨Z421,Z3969,Z421,Z421⟩,Z1271,Z1958,Z2780⟩,⟨⟨Z619,Z4036,Z619,Z619⟩,Z1414,Z2223,Z2908⟩,⟨⟨Z856,Z4106,Z856,Z856⟩,Z1550,(R u112 Z2415 112),(R u128 (R u112 Z3296 112) 128)⟩⟩,⟨⟨⟨Z187,Z3913,Z187,Z187⟩,(R u70 Z1097 70),Z1794,Z2664⟩,⟨⟨Z474,Z3985,Z474,Z474⟩,(R Z1321 u122 122),Z2017,Z2801⟩,⟨⟨(R u70 Z667 70),Z4053,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1462,Z2258,(R u57 Z3014 57)⟩,⟨⟨Z894,Z4123,Z894,Z894⟩,Z1576,(R u128 (R u112 Z2473 112) 128),Z3317⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3933,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),Z1837,Z2687⟩,⟨⟨Z513,Z4003,Z513,Z513⟩,Z1377,(R u57 Z2076 57),Z2823⟩,⟨⟨(R u71 Z717 71),Z4071,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1494,(R (R Z2327 u105 105) u125 125),(R u57 Z3116 57)⟩,⟨⟨Z933,Z4148,Z933,Z933⟩,Z1614,(R u113 Z2537 113),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3610,(R u65 Z25 65),(R u65 Z25 65)⟩,Z995,Z1707,(R (R Z2616 u49 49) u179 179)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3955,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1212,(R u6 Z1918 6),Z2756⟩,⟨⟨Z574,Z4023,Z574,Z574⟩,Z1402,(R Z2193 u171 171),Z2858⟩,⟨⟨(R u1 Z795 1),Z4092,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1528,Z2394,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3898,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1051 u69 69),Z1763,Z2652⟩,⟨⟨Z433,Z3973,Z433,Z433⟩,Z1283,(R u7 Z1976 7),Z2784⟩,⟨⟨(R Z628 u69 69),Z4041,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1418,Z2231,(R u57 Z2924 57)⟩,⟨⟨Z866,Z4110,Z866,Z866⟩,Z1561,Z2420,(R u128 (R u112 Z3300 112) 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3918 u106 106),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1105,Z1800,Z2675⟩,⟨⟨Z490,Z3989,Z490,Z490⟩,(R Z1346 u155 155),Z2038,Z2805⟩,⟨⟨(R u70 Z676 70),Z4058,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1479 u89 89) u125 125),(R u112 Z2268 112),(R (R (R Z3074 u58 58) u64 64) u188 188)⟩,⟨⟨Z905,Z4128,Z905,Z905⟩,Z1582,(R u128 (R u112 Z2480 112) 128),Z3321⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3937,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1156 71),Z1846,Z2691⟩,⟨⟨Z522,Z4007,Z522,Z522⟩,Z1381,Z2124,Z2835⟩,⟨⟨(R u71 Z727 71),Z4075,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1500,Z2335,(R u57 Z3123 57)⟩,⟨⟨Z947,Z4152,Z947,Z947⟩,(R u128 Z1623 128),Z2557,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1001,Z1731,(R u113 Z2623 113)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3959,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1223 57),(R u70 Z1938 70),Z2762⟩,⟨⟨Z578,Z4028,Z578,Z578⟩,Z1406,Z2203,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z4097,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1535,Z2401,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3903,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1073 6),Z1774,Z2656⟩,⟨⟨Z448,Z3977,Z448,Z448⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z1997 71),Z2788⟩,⟨⟨(R u6 Z644 6),Z4045,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1424,Z2238,(R u57 Z3000 57)⟩,⟨⟨Z875,(R Z4114 u106 106),Z875,Z875⟩,Z1565,Z2425,(R u128 (R u112 Z3304 112) 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3925,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1120 7),(R Z1823 u164 164),Z2679⟩,⟨⟨Z500,(R Z3993 u106 106),Z500,Z500⟩,Z1365,Z2049,Z2811⟩,⟨⟨(R u7 Z694 7),Z4062,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1485,Z2280,(R u128 Z3095 128)⟩,⟨⟨Z919,Z4133,Z919,Z919⟩,Z1586,(R u121 (R u113 Z2519 113) 121),Z3372⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3943,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1176,Z1850,Z2695⟩,⟨⟨Z527,Z4011,Z527,Z527⟩,Z1385,Z2135,Z2839⟩,⟨⟨Z735,(R Z4079 u106 106),Z735,Z735⟩,Z1510,Z2346,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z952,Z4156,Z952,Z952⟩,Z1634,(R (R (R Z2565 u49 49) u58 58) u178 178),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3746,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1032,(R Z1744 u106 106),(R u113 Z2636 113)⟩,⟨⟨(R u65 Z396 65),Z3965,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1231 57),(R u70 Z1949 70),Z2767⟩,⟨⟨(R Z602 u5 5),Z4032,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1410,(R (R Z2219 u105 105) u123 123),(R u128 Z2896 128)⟩,⟨⟨Z845,Z4101,Z845,Z845⟩,Z1543,(R u112 Z2411 112),(R u128 Z3292 128)⟩⟩,⟨⟨⟨Z141,Z3908,Z141,Z141⟩,(R u70 Z1089 70),Z1780,Z2660⟩,⟨⟨(R Z469 u106 106),Z3981,(R Z469 u106 106),(R Z469 u106 106)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z2003 71),Z2793⟩,⟨⟨(R u6 Z651 6),Z4049,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1451 u157 157),(R u112 Z2254 112),(R u57 Z3010 57)⟩,⟨⟨Z884,(R Z4119 u106 106),Z884,Z884⟩,Z1571,(R u128 (R u112 Z2467 112) 128),(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3929,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1139 71),Z1831,Z2683⟩,⟨⟨Z506,Z3997,Z506,Z506⟩,(R Z1373 u123 123),(R u57 Z2067 57),Z2817⟩,⟨⟨(R u7 Z703 7),(R Z4066 u106 106),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1490,(R (R Z2323 u105 105) u125 125),(R u57 Z3106 57)⟩,⟨⟨Z926,Z4137,Z926,Z926⟩,(R (R Z1609 u64 64) u160 160),(R u121 (R u113 Z2528 113) 121),Z3378⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3947,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1186,Z1883,Z2699⟩,⟨⟨(R Z548 u140 140),Z4015,(R Z548 u140 140),(R Z548 u140 140)⟩,Z1389,(R (R Z2142 u58 58) u170 170),Z2847⟩,⟨⟨(R Z761 u48 48),Z4084,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1514,(R u112 Z2358 112),(R u128 Z3199 128)⟩,⟨⟨(R Z976 u148 148),Z4160,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u65 Z1679 65),(R u113 Z2571 113),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,Z4165,Z985,Z985⟩,Z1696,Z2594⟩,⟨⟨Z315,Z3952,Z315,Z315⟩,Z1200,(R Z1900 u69 69),Z2753⟩,⟨⟨Z561,Z4020,Z561,Z561⟩,Z1394,Z2177,Z2855⟩,⟨⟨(R u112 Z784 112),Z4089,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1520,(R u112 Z2371 112),(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3866,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1041,Z1752,Z2649⟩,⟨⟨Z424,Z3970,Z424,Z424⟩,Z1272,(R u7 Z1965 7),Z2781⟩,⟨⟨Z622,(R Z4037 u106 106),Z622,Z622⟩,Z1415,Z2225,(R u57 Z2919 57)⟩,⟨⟨Z858,Z4107,Z858,Z858⟩,Z1552,(R u112 Z2416 112),(R u128 Z3297 128)⟩⟩,⟨⟨⟨Z188,Z3914,Z188,Z188⟩,(R u70 Z1100 70),Z1795,Z2665⟩,⟨⟨Z480,Z3986,Z480,Z480⟩,Z1322,Z2023,Z2802⟩,⟨⟨(R u70 Z668 70),Z4054,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1468,Z2259,(R u57 Z3015 57)⟩,⟨⟨Z896,Z4125,Z896,Z896⟩,Z1578,(R u128 (R u112 Z2475 112) 128),Z3318⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3934,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),Z1839,Z2688⟩,⟨⟨Z516,Z4004,Z516,Z516⟩,Z1378,(R u57 Z2081 57),Z2824⟩,⟨⟨(R u71 Z720 71),Z4072,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1496,(R (R Z2328 u105 105) u125 125),(R u57 Z3117 57)⟩,⟨⟨Z935,Z4149,Z935,Z935⟩,Z1615,Z2541,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,Z998,Z1710,(R (R Z2618 u49 49) u179 179)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3956,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1213,(R u6 Z1920 6),Z2757⟩,⟨⟨Z575,Z4025,Z575,Z575⟩,Z1403,(R Z2194 u171 171),Z2859⟩,⟨⟨(R u1 Z806 1),Z4093,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1531,Z2396,(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3900,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1053 u69 69),Z1768,Z2653⟩,⟨⟨Z434,Z3974,Z434,Z434⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1978 7),Z2785⟩,⟨⟨(R Z630 u69 69),Z4042,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1419,Z2232,(R u57 Z2925 57)⟩,⟨⟨Z868,Z4111,Z868,Z868⟩,Z1562,Z2421,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3920,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1110,Z1802,Z2676⟩,⟨⟨Z493,Z3990,Z493,Z493⟩,(R Z1347 u155 155),(R u112 Z2042 112),Z2806⟩,⟨⟨(R u70 Z677 70),Z4059,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1480 u89 89) u125 125),Z2269,(R (R (R Z3075 u58 58) u64 64) u188 188)⟩,⟨⟨Z907,Z4129,Z907,Z907⟩,Z1583,(R u128 (R u112 Z2481 112) 128),Z3328⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3938,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1158,Z1847,Z2692⟩,⟨⟨Z524,Z4008,Z524,Z524⟩,Z1382,Z2128,Z2836⟩,⟨⟨(R u71 Z729 71),Z4076,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1502,Z2336,(R u57 Z3124 57)⟩,⟨⟨Z948,Z4153,Z948,Z948⟩,(R u128 Z1626 128),Z2560,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1002,(R Z1741 u106 106),(R u113 Z2624 113)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3960,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1225 57),(R u70 Z1940 70),Z2764⟩,⟨⟨Z579,Z4029,Z579,Z579⟩,Z1407,Z2205,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u65 Z830 65),Z4098,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1538,(R Z2404 u48 48),Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3904,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1074 6),Z1775,Z2657⟩,⟨⟨Z450,Z3978,Z450,Z450⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1999 71),Z2790⟩,⟨⟨(R u6 Z647 6),Z4046,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1426,Z2239,(R u57 Z3001 57)⟩,⟨⟨Z876,(R Z4116 u106 106),Z876,Z876⟩,Z1566,Z2427,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3926,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1127 7),(R Z1825 u164 164),Z2680⟩,⟨⟨Z501,(R Z3994 u106 106),Z501,Z501⟩,(R (R Z1370 u89 89) u123 123),(R u112 Z2051 112),Z2812⟩,⟨⟨(R u7 Z695 7),Z4063,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1486,(R Z2297 u173 173),(R u128 Z3096 128)⟩,⟨⟨Z921,Z4134,Z921,Z921⟩,Z1587,(R u121 (R u113 Z2522 113) 121),Z3373⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3944,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1178,Z1851,Z2696⟩,⟨⟨Z528,Z4012,Z528,Z528⟩,Z1386,(R (R Z2138 u58 58) u170 170),Z2840⟩,⟨⟨Z739,Z4080,Z739,Z739⟩,Z1511,Z2348,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨Z958,Z4157,Z958,Z958⟩,(R u65 Z1670 65),(R (R (R Z2566 u49 49) u58 58) u178 178),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3756,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1034,(R Z1745 u106 106),Z2639⟩,⟨⟨(R u65 Z399 65),Z3966,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1232 57),(R u70 Z1950 70),Z2768⟩,⟨⟨Z613,Z4033,Z613,Z613⟩,Z1411,(R (R Z2220 u105 105) u123 123),Z2901⟩,⟨⟨Z847,(R Z4102 u106 106),Z847,Z847⟩,Z1544,(R u112 Z2412 112),(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨⟨Z161,Z3910,Z161,Z161⟩,(R u70 Z1091 70),Z1783,Z2661⟩,⟨⟨(R Z471 u106 106),Z3982,(R Z471 u106 106),(R Z471 u106 106)⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z2004 71),Z2796⟩,⟨⟨(R u6 Z653 6),Z4050,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1453 u157 157),(R u112 Z2255 112),(R u57 Z3011 57)⟩,⟨⟨Z886,(R Z4120 u106 106),Z886,Z886⟩,Z1572,(R u128 (R u112 Z2469 112) 128),(R u128 (R u112 Z3309 112) 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3930,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1142 71),Z1832,Z2684⟩,⟨⟨Z507,Z3998,Z507,Z507⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2070 57),Z2819⟩,⟨⟨(R u7 Z704 7),Z4067,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1491,(R Z2324 u105 105),(R u57 Z3110 57)⟩,⟨⟨Z928,Z4138,Z928,Z928⟩,(R (R Z1610 u64 64) u160 160),(R u121 (R u113 Z2529 113) 121),Z3380⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3948,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1187,Z1886,(R u113 Z2738 113)⟩,⟨⟨(R Z551 u140 140),Z4016,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1390,(R (R Z2143 u58 58) u170 170),Z2849⟩,⟨⟨Z771,Z4085,Z771,Z771⟩,Z1516,(R u112 Z2359 112),(R u128 Z3200 128)⟩,⟨⟨(R Z977 u148 148),Z4161,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u113 (R u65 Z1682 65) 113),(R u113 Z2573 113),Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3582,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,Z4166,Z986,Z986⟩,Z1701,Z2601⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3953,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1202,(R Z1901 u69 69),Z2754⟩,⟨⟨Z562,(R Z4021 u106 106),Z562,Z562⟩,Z1395,Z2190,Z2856⟩,⟨⟨Z786,Z4090,Z786,Z786⟩,Z1525,(R Z2380 u106 106),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3868,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1045,Z1754,Z2650⟩,⟨⟨Z425,Z3971,Z425,Z425⟩,Z1274,(R u7 Z1967 7),Z2782⟩,⟨⟨Z625,Z4038,Z625,Z625⟩,Z1416,Z2226,(R u57 Z2921 57)⟩,⟨⟨Z860,Z4108,Z860,Z860⟩,Z1553,(R u112 Z2418 112),(R u128 (R u112 Z3298 112) 128)⟩⟩,⟨⟨⟨Z189,Z3916,Z189,Z189⟩,(R u70 Z1102 70),Z1798,Z2666⟩,⟨⟨Z481,Z3987,Z481,Z481⟩,(R Z1344 u155 155),(R Z2033 u48 48),Z2803⟩,⟨⟨(R u70 Z670 70),Z4056,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1476 u89 89) u125 125),(R u112 Z2266 112),Z3052⟩,⟨⟨Z898,Z4126,Z898,Z898⟩,Z1579,(R u128 (R u112 Z2477 112) 128),Z3319⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3935,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1153 71),Z1841,Z2689⟩,⟨⟨Z519,Z4005,Z519,Z519⟩,Z1379,(R u57 Z2083 57),Z2833⟩,⟨⟨(R u71 Z723 71),Z4073,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1497,Z2329,(R u57 Z3118 57)⟩,⟨⟨Z939,Z4150,Z939,Z939⟩,(R u128 Z1617 128),Z2553,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,Z999,Z1720,(R Z2619 u179 179)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3957 u106 106),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1215,(R u6 Z1921 6),Z2758⟩,⟨⟨Z576,Z4026,Z576,Z576⟩,Z1404,(R Z2196 u171 171),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u65 Z821 65),Z4095,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1533,Z2398,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3901,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1055 u69 69),Z1769,Z2654⟩,⟨⟨Z437,Z3975,Z437,Z437⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1991 71),Z2786⟩,⟨⟨Z633,Z4043,Z633,Z633⟩,Z1420,Z2233,(R u57 Z2928 57)⟩,⟨⟨Z872,Z4112,Z872,Z872⟩,Z1563,Z2422,(R u128 (R u112 Z3302 112) 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3921,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1116 7),Z1804,Z2677⟩,⟨⟨Z495,Z3991,Z495,Z495⟩,Z1353,Z2043,Z2807⟩,⟨⟨(R u70 Z679 70),Z4060,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,(R Z2273 u106 106),(R (R Z3076 u58 58) u188 188)⟩,⟨⟨Z913,Z4130,Z913,Z913⟩,Z1584,(R u112 Z2483 112),Z3351⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3940,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1163,Z1848,Z2693⟩,⟨⟨Z525,Z4009,Z525,Z525⟩,Z1383,Z2130,Z2837⟩,⟨⟨(R u71 Z730 71),Z4077,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1508,Z2337,Z3158⟩,⟨⟨Z950,Z4154,Z950,Z950⟩,(R u128 Z1628 128),(R (R (R Z2562 u49 49) u58 58) u178 178),Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3725,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1003,Z1742,(R u113 Z2632 113)⟩,⟨⟨(R u1 Z373 1),Z3961,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1226 57),(R u70 Z1941 70),Z2765⟩,⟨⟨Z580,Z4030,Z580,Z580⟩,Z1408,Z2214,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z4099,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1540,(R u112 Z2409 112),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3905,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1076 6),Z1777,Z2658⟩,⟨⟨Z453,Z3979,Z453,Z453⟩,Z1307,(R u71 Z2000 71),Z2791⟩,⟨⟨(R u6 Z648 6),Z4047,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1427,Z2243,(R u57 Z3002 57)⟩,⟨⟨Z880,(R Z4117 u106 106),Z880,Z880⟩,Z1567,Z2434,(R u128 (R u112 Z3306 112) 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3927,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1129 7),Z1828,Z2681⟩,⟨⟨Z503,Z3995,Z503,Z503⟩,(R (R Z1371 u89 89) u123 123),(R u112 Z2054 112),Z2814⟩,⟨⟨(R u7 Z700 7),Z4064,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1487,(R Z2301 u173 173),(R u128 Z3097 128)⟩,⟨⟨Z924,Z4135,Z924,Z924⟩,Z1588,(R u121 (R u113 Z2523 113) 121),Z3375⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3945,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1181,Z1869,Z2697⟩,⟨⟨Z534,Z4013,Z534,Z534⟩,Z1387,(R (R Z2140 u58 58) u170 170),Z2843⟩,⟨⟨Z745,Z4081,Z745,Z745⟩,Z1512,(R Z2351 u48 48),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R Z973 u148 148),Z4158,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u65 Z1673 65),(R u113 Z2568 113),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3757,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1035,Z1746,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z405 65),Z3967,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1234 57),(R u70 Z1951 70),Z2770⟩,⟨⟨Z616,Z4034,Z616,Z616⟩,Z1412,(R Z2221 u123 123),(R u128 Z2902 128)⟩,⟨⟨Z849,Z4103,Z849,Z849⟩,Z1547,(R u112 Z2413 112),(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z163,Z3911,Z163,Z163⟩,(R u70 Z1093 70),Z1786,Z2662⟩,⟨⟨(R Z472 u106 106),Z3983,(R Z472 u106 106),(R Z472 u106 106)⟩,(R (R Z1319 u89 89) u122 122),Z2005,Z2797⟩,⟨⟨(R u70 Z661 70),Z4051,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1456,(R u112 Z2256 112),(R u57 Z3012 57)⟩,⟨⟨Z889,(R Z4121 u106 106),Z889,Z889⟩,Z1573,(R u112 Z2470 112),(R u128 (R u112 Z3310 112) 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3931,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1144 71),Z1833,Z2685⟩,⟨⟨Z510,Z4001,Z510,Z510⟩,Z1375,(R u57 Z2072 57),Z2820⟩,⟨⟨(R u7 Z706 7),Z4068,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1492,(R (R Z2325 u105 105) u125 125),(R u57 Z3111 57)⟩,⟨⟨Z929,Z4139,Z929,Z929⟩,(R (R Z1612 u64 64) u160 160),(R u121 (R u113 Z2531 113) 121),Z3382⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3949,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1189,Z1889,(R u113 Z2739 113)⟩,⟨⟨(R Z553 u140 140),Z4017,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1391,Z2170,Z2850⟩,⟨⟨(R u112 Z772 112),Z4086,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1517,Z2363,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z980,Z4162,Z980,Z980⟩,(R u113 (R u65 Z1685 65) 113),Z2580,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z990,Z4167,Z990,Z990⟩,Z1704,(R (R Z2615 u49 49) u179 179)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3954,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1207,Z1905,Z2755⟩,⟨⟨Z568,Z4022,Z568,Z568⟩,Z1400,(R Z2191 u171 171),Z2857⟩,⟨⟨Z792,(R Z4091 u106 106),Z792,Z792⟩,Z1526,Z2382,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3897,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1048,Z1760,Z2651⟩,⟨⟨Z431,Z3972,Z431,Z431⟩,Z1277,(R u7 Z1968 7),Z2783⟩,⟨⟨(R Z627 u69 69),Z4039,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1417,Z2227,(R u57 Z2922 57)⟩,⟨⟨Z863,Z4109,Z863,Z863⟩,Z1555,Z2419,(R u128 Z3299 128)⟩⟩,⟨⟨⟨Z190,(R Z3917 u106 106),Z190,Z190⟩,(R u70 Z1103 70),Z1799,Z2667⟩,⟨⟨Z484,Z3988,Z484,Z484⟩,(R Z1345 u155 155),(R Z2035 u48 48),Z2804⟩,⟨⟨(R u70 Z673 70),Z4057,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1477 u89 89) u125 125),(R u112 Z2267 112),(R (R (R Z3073 u58 58) u64 64) u188 188)⟩,⟨⟨Z902,Z4127,Z902,Z902⟩,Z1581,(R u128 (R u112 Z2478 112) 128),Z3320⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3936,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1155 71),Z1844,Z2690⟩,⟨⟨Z521,Z4006,Z521,Z521⟩,Z1380,Z2121,Z2834⟩,⟨⟨(R u71 Z726 71),Z4074,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1499,Z2334,(R u57 Z3122 57)⟩,⟨⟨Z942,Z4151,Z942,Z942⟩,(R u128 Z1620 128),Z2554,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1000,Z1722,(R (R Z2620 u49 49) u179 179)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3958 u106 106),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1220 57),(R u6 Z1925 6),Z2761⟩,⟨⟨Z577,Z4027,Z577,Z577⟩,Z1405,Z2201,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u65 Z824 65),Z4096,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,Z2399,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3902,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1069 6),Z1773,Z2655⟩,⟨⟨Z440,Z3976,Z440,Z440⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1993 71),Z2787⟩,⟨⟨(R u6 Z642 6),Z4044,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1421,Z2237,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185)⟩,⟨⟨Z873,(R Z4113 u106 106),Z873,Z873⟩,Z1564,Z2424,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3922,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1118 7),(R Z1820 u164 164),Z2678⟩,⟨⟨Z496,Z3992,Z496,Z496⟩,Z1354,(R u112 Z2048 112),Z2808⟩,⟨⟨Z686,Z4061,Z686,Z686⟩,Z1482,Z2276,(R (R (R Z3078 u58 58) u64 64) u188 188)⟩,⟨⟨Z916,Z4131,Z916,Z916⟩,Z1585,(R u121 (R u113 Z2516 113) 121),Z3352⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3942,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1172,Z1849,Z2694⟩,⟨⟨Z526,Z4010,Z526,Z526⟩,Z1384,Z2132,Z2838⟩,⟨⟨(R u71 Z732 71),Z4078,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1509,Z2339,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z951,Z4155,Z951,Z951⟩,(R u128 Z1629 128),(R (R (R Z2563 u49 49) u58 58) u178 178),Z3446⟩⟩⟩,⟨⟨⟨⟨Z35,Z3729,Z35,Z35⟩,(R Z1027 u5 5),(R Z1743 u106 106),(R u113 Z2633 113)⟩,⟨⟨(R u1 Z385 1),Z3962,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1229 57),(R u70 Z1944 70),Z2766⟩,⟨⟨(R Z601 u5 5),Z4031,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1409,(R (R Z2217 u105 105) u123 123),(R u128 Z2890 128)⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z4100,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1541,(R u112 Z2410 112),(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3906,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1086 70),Z1778,Z2659⟩,⟨⟨Z459,Z3980,Z459,Z459⟩,Z1312,(R u71 Z2002 71),Z2792⟩,⟨⟨(R u6 Z650 6),Z4048,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1428,(R Z2245 u48 48),(R u57 Z3003 57)⟩,⟨⟨Z882,(R Z4118 u106 106),Z882,Z882⟩,Z1569,(R u128 (R u112 Z2464 112) 128),(R u128 (R u112 Z3307 112) 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3928,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1130 7),Z1829,Z2682⟩,⟨⟨Z504,Z3996,Z504,Z504⟩,(R (R Z1372 u89 89) u123 123),Z2060,Z2815⟩,⟨⟨(R u7 Z701 7),Z4065,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1488,Z2317,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z925,Z4136,Z925,Z925⟩,Z1595,(R u121 (R u113 Z2525 113) 121),Z3376⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3946,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1184,Z1880,Z2698⟩,⟨⟨Z540,Z4014,Z540,Z540⟩,Z1388,(R (R Z2141 u58 58) u170 170),Z2846⟩,⟨⟨Z751,Z4083,Z751,Z751⟩,Z1513,(R u112 Z2357 112),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z974 u148 148),Z4159,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u113 (R u65 Z1676 65) 113),(R u113 Z2570 113),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3823,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1037,Z1748,Z2647⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3968,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1269,Z1952,Z2771⟩,⟨⟨Z618,Z4035,Z618,Z618⟩,Z1413,(R (R Z2222 u105 105) u123 123),(R u128 Z2903 128)⟩,⟨⟨Z854,Z4104,Z854,Z854⟩,Z1549,(R u112 Z2414 112),(R u128 Z3295 128)⟩⟩,⟨⟨⟨Z164,Z3912,Z164,Z164⟩,(R u70 Z1095 70),Z1789,Z2663⟩,⟨⟨(R Z473 u106 106),Z3984,(R Z473 u106 106),(R Z473 u106 106)⟩,(R (R Z1320 u89 89) u122 122),Z2011,Z2800⟩,⟨⟨(R u70 Z664 70),(R Z4052 u106 106),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1457,Z2257,(R u57 Z3013 57)⟩,⟨⟨Z892,(R Z4122 u106 106),Z892,Z892⟩,Z1575,(R u128 (R u112 Z2471 112) 128),(R u128 Z3312 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3932,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),Z1835,Z2686⟩,⟨⟨Z512,Z4002,Z512,Z512⟩,Z1376,(R u57 Z2074 57),Z2821⟩,⟨⟨(R u71 Z714 71),Z4070,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1493,(R Z2326 u125 125),(R u57 Z3112 57)⟩,⟨⟨Z931,Z4147,Z931,Z931⟩,(R (R Z1613 u64 64) u160 160),(R u121 (R u113 Z2532 113) 121),Z3384⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3950,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1194,Z1892,(R u113 Z2745 113)⟩,⟨⟨Z554,Z4018,Z554,Z554⟩,Z1392,Z2171,Z2853⟩,⟨⟨Z777,Z4087,Z777,Z777⟩,Z1518,Z2365,Z3211⟩,⟨⟨Z981,Z4163,Z981,Z981⟩,Z1693,Z2583,Z3524⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476684 ok2476684)
