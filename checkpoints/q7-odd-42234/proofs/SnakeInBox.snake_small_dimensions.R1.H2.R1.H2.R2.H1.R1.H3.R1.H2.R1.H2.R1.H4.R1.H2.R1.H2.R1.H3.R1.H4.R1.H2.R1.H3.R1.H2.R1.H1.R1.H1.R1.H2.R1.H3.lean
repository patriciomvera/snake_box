import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2476674 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (lf 1396180759429439510) (lf 62128917192781) (lf 1957999)) (node (node (lf 46732801155093) (lf 14630838362) (lf 46732801155093) (lf 46732801155093)) (lf 35738221977629) (lf 52233044189267) (lf 2072757)) (node (node (lf 10537361557) (lf 11274993704) (lf 10537361557) (lf 10537361557)) (lf 106115691389105) (lf 140202833862863) (lf 141304358969569)) (node (node (lf 128104447402149) (lf 126457259802696) (lf 128104447402149) (lf 128104447402149)) (lf 128107132035269) (lf 66528037642341) (lf 3408183))) (node (node (node (lf 1188972293469110281) (lf 3506553) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 35737953558569) (lf 6107603027) (lf 140203773452495)) (node (node (lf 47832447049751) (lf 1523729) (lf 47832447049751) (lf 47832447049751)) (lf 106115557138589) (lf 120960977551514) (lf 8121032761)) (node (node (lf 6375596055) (lf 123157382692916) (lf 6375596055) (lf 6375596055)) (lf 9445602264933595480224) (lf 123710025212065) (lf 9482770506747171569856)) (node (node (lf 8560118009301034107016) (lf 15301640278) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 120410416439491) (lf 132506789404873) (lf 3522881))) (node (node (node (lf 1417373) (lf 3539327) (lf 1417373) (lf 1417373)) (lf 106115288719541) (lf 120960574849172) (lf 13577312605488242360368)) (node (node (lf 101715631349911) (lf 15435874321) (lf 101715631349911) (lf 101715631349911)) (lf 1432213954964668446) (lf 123709890977997) (lf 1711436586065690716)) (node (node (lf 87046200935750735069642768) (lf 131953610063926) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 125907840311491) (lf 195720318353509) (lf 3195149)) (node (node (lf 62126769446953) (lf 136354475212896) (lf 62126769446953) (lf 62126769446953)) (lf 14027432133) (lf 9150666052579048063144) (lf 3359063))) (node (node (node (lf 1695919) (lf 15436128358) (lf 1695919) (lf 1695919)) (lf 136902151184553) (lf 6510272537) (lf 9445818464107210014928)) (node (node (lf 120407194820755) (lf 116558433779736) (lf 120407194820755) (lf 120407194820755)) (lf 140200551833759) (lf 9298167940976408625308) (lf 14093884494345342271550)) (node (node (lf 1026919682362613892) (lf 109964048269376) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 127007486189767) (lf 130857454854342) (lf 3211553)) (node (node (lf 8855301943827497320592) (lf 139654620758136) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7449862223) (lf 62129722662989) (lf 3424613)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (lf 101717107859607) (lf 123709085573325) (lf 69826572574823)) (node (node (lf 99516071190675) (lf 16107233392) (lf 99516071190675) (lf 99516071190675)) (lf 1423172670715232284) (lf 104576584825608357357961290) (lf 1135043460841767092)) (node (node (lf 12684894365) (lf 126455112319016) (lf 12684894365) (lf 12684894365)) (lf 141300197744817) (lf 1008928926708908190) (lf 141304358772929)) (node (node (lf 101716168335497) (lf 139651399532616) (lf 101716168335497) (lf 101716168335497)) (lf 936859236700815496) (lf 66527500738601) (lf 3522871))) (node (node (node (lf 7379382255801213173892) (lf 3375485) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 66524279136297) (lf 5704933445) (lf 1080995317645164718)) (node (node (lf 100615985504407) (lf 13422362641) (lf 100615985504407) (lf 100615985504407)) (lf 9298023808194401697964) (lf 68725987057755) (lf 16712016057)) (node (node (lf 12819112095) (lf 136351522422836) (lf 12819112095) (lf 12819112095)) (lf 13624713411) (lf 141302345474257) (lf 3219847)) (node (node (lf 12684992677) (lf 16912449622) (lf 12684992677) (lf 12684992677)) (lf 5167996997) (lf 128108608430249) (lf 3342661))) (node (node (node (lf 253969) (lf 10201636888) (lf 253969) (lf 253969)) (lf 106115288719513) (lf 6376054855) (lf 132507192107217)) (node (node (lf 6789122479188201341064) (lf 16643981329) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 140200686117051) (lf 139103053766869) (lf 1711436585126035516)) (node (node (lf 123708011454623) (lf 12886425664) (lf 123708011454623) (lf 123708011454623)) (lf 125908377215173) (lf 15906709733) (lf 3326221)) (node (node (lf 97318524526761) (lf 131956697071716) (lf 97318524526761) (lf 97318524526761)) (lf 15906480325) (lf 9150666052578913616040) (lf 3359067))) (node (node (node (lf 270353) (lf 17046741118) (lf 270353) (lf 270353)) (lf 9150449853405433594024) (lf 6510256201) (lf 9445818464106941382832)) (node (node (lf 981871590655615122) (lf 125354526933016) (lf 981871590655615122) (lf 981871590655615122)) (lf 9371810785588751483038) (lf 69825498701911) (lf 141304358756543)) (node (node (lf 127005875314855) (lf 123158187999296) (lf 127005875314855) (lf 127005875314855)) (lf 1035941177349128326) (lf 130857387475110) (lf 3424553)) (node (lf 1387141674337476628) (lf 16040730831) (lf 132507057823949) (lf 3359079)))) (node (node (node (node (lf 1351813) (lf 3473779) (lf 1351813) (lf 1351813)) (lf 101167352037526) (lf 123709085556937) (lf 7449927759)) (node (node (lf 117108525703317) (lf 10200743953) (lf 117108525703317) (lf 117108525703317)) (lf 106115557187741) (lf 122610379350219) (lf 8121147447)) (node (node (lf 14832607389) (lf 139649252048936) (lf 14832607389) (lf 14832607389)) (lf 106115557105825) (lf 6510338141) (lf 141304224686273)) (node (node (lf 101716705222793) (lf 125358553464916) (lf 101716705222793) (lf 101716705222793)) (lf 1044949476249731208) (lf 62129453998121) (lf 3162431))) (node (node (node (lf 630813) (lf 3473789) (lf 630813) (lf 630813)) (lf 66524816023605) (lf 6241820741) (lf 1974385)) (node (node (lf 819742003801809030) (lf 704529) (lf 819742003801809030) (lf 819742003801809030)) (lf 9298023808193998979228) (lf 68725718605853) (lf 1024123)) (node (node (lf 14966579355) (lf 105565330604086) (lf 14966579355) (lf 14966579355)) (lf 55531042054213) (lf 1153045214564942032) (lf 3482023)) (node (node (lf 11879702695) (lf 126458467762266) (lf 11879702695) (lf 11879702695)) (lf 6241787981) (lf 136904835899593) (lf 3162443))) (node (node (node (lf 1302673) (lf 1523845) (lf 1302673) (lf 1302673)) (lf 136901614297241) (lf 52232641372183) (lf 141303419363537)) (node (node (lf 828750302635278472) (lf 17046683665) (lf 828750302635278472) (lf 828750302635278472)) (lf 140200686117039) (lf 123709890928797) (lf 16980353213)) (node (node (lf 123708011454617) (lf 14631256154) (lf 123708011454617) (lf 123708011454617)) (lf 8412670172895966150788) (lf 1892455) (lf 3260687)) (node (node (lf 132503030849705) (lf 131956831289446) (lf 132503030849705) (lf 132503030849705)) (lf 5436465227) (lf 1941613) (lf 3277149))) (node (node (node (lf 1319057) (lf 11275395112) (lf 1319057) (lf 1319057)) (lf 105016045559963) (lf 5704851481) (lf 1007699)) (node (node (lf 6241361947) (lf 138548666662936) (lf 6241361947) (lf 6241361947)) (lf 35738356260913) (lf 69825364451407) (lf 140754602934462)) (node (node (lf 1035927981531652230) (lf 136352327729216) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 5436416069) (lf 57731273498697) (lf 3211569)) (node (lf 169328817643540) (lf 14966972615) (lf 139104127590605) (lf 3539303)))) (node (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (lf 35737953558581) (lf 8265082710607389065360) (lf 132507192058063)) (node (node (lf 7822230220957683957892) (lf 12080021521) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 139100906021045) (lf 122060556427466) (lf 7986798679)) (node (node (lf 6375612447) (lf 109963242962996) (lf 6375612447) (lf 6375612447)) (lf 141300197630113) (lf 6510321697) (lf 141303956119745)) (node (node (lf 8560118009301034123428) (lf 138552693194836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1486237360290627659) (lf 136904835916005) (lf 3350935))) (node (node (node (lf 1679505) (lf 3383707) (lf 1679505) (lf 1679505)) (lf 35737953443865) (lf 14832804037) (lf 62129856716849)) (node (node (lf 2214797333) (lf 15033171985) (lf 2214797333) (lf 2214797333)) (lf 69823350956063) (lf 68725718556749) (lf 1007707)) (node (node (lf 8191210140627843104918) (lf 119858981978166) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 112713432342723) (lf 1153045214564843680) (lf 3211529)) (node (node (lf 16040452263) (lf 139652607492186) (lf 16040452263) (lf 16040452263)) (lf 14027432139) (lf 136905372803241) (lf 3342673))) (node (node (node (lf 1433735) (lf 1089622) (lf 1433735) (lf 1433735)) (lf 101716973658265) (lf 8120885333) (lf 132507057660081)) (node (node (lf 102815008792731) (lf 100065759117336) (lf 102815008792731) (lf 102815008792731)) (lf 140200551866551) (lf 139103053717661) (lf 14093884496544902529118)) (node (node (lf 99517413531813) (lf 16107651184) (lf 99517413531813) (lf 99517413531813)) (lf 56630687948871) (lf 1612353545167495238) (lf 3277077)) (node (node (lf 132504104607917) (lf 136355548954736) (lf 132504104607917) (lf 132504104607917)) (lf 6375989323) (lf 8389501029) (lf 3490145))) (node (node (node (lf 10403094675) (lf 12886007872) (lf 10403094675) (lf 10403094675)) (lf 104466222637210) (lf 8120967193) (lf 2040021)) (node (node (lf 4093878293) (lf 12483625000) (lf 4093878293) (lf 4093878293)) (lf 11806208974138999439392) (lf 105784551419033653416149022) (lf 141304359002353)) (node (node (lf 10920940896786848227336) (lf 13422477384) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 128106595147973) (lf 62129454243881) (lf 3424565)) (node (lf 846777897163456660) (lf 1712209) (lf 1080994217999302828) (lf 3391851))))) (node (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (lf 11437512784544570728470) (lf 62128917192777) (lf 7584211047)) (node (node (lf 46732801187861) (lf 15033491552) (lf 46732801187861) (lf 46732801187861)) (lf 68723839311925) (lf 52233044189259) (lf 1876181)) (node (node (lf 12684861595) (lf 119858042454056) (lf 12684861595) (lf 12684861595)) (lf 106115691389089) (lf 140202833862815) (lf 141304358969537)) (node (node (lf 101716705222823) (lf 131954818023496) (lf 101716705222823) (lf 101716705222823)) (lf 114912455598217) (lf 62129454227529) (lf 3424567))) (node (node (node (lf 1188989885655154697) (lf 3539321) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 35737953558553) (lf 6107619411) (lf 140203773452463)) (node (node (lf 1252047977422454807) (lf 1523857) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 139101174472877) (lf 122060489179290) (lf 1693419988264484920)) (node (node (lf 6375858207) (lf 125356405981236) (lf 6375858207) (lf 6375858207)) (lf 9445602264933327044768) (lf 141302345490641) (lf 9482770506746634698944)) (node (node (lf 11879686309) (lf 15435874390) (lf 11879686309) (lf 11879686309)) (lf 113263389532354) (lf 132506789404841) (lf 3547567))) (node (node (node (lf 1679517) (lf 1106053) (lf 1679517) (lf 1679517)) (lf 101717107974313) (lf 6376054867) (lf 13577312604388730732592)) (node (node (lf 88520954912905) (lf 15436226662) (lf 88520954912905) (lf 88520954912905)) (lf 106115691405495) (lf 139103322218715) (lf 1711436586065690684)) (node (node (lf 88521357631641) (lf 136351656640566) (lf 88521357631641) (lf 88521357631641)) (lf 125908377182403) (lf 1603340847951945796) (lf 3244301)) (node (node (lf 1369129474381381648) (lf 138553498501216) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 14832771277) (lf 8855486620552901755048) (lf 3424599))) (node (node (node (lf 927837191354318982) (lf 16107217008) (lf 927837191354318982) (lf 927837191354318982)) (lf 136902151184537) (lf 8120885321) (lf 9445818464107210014896)) (node (node (lf 120409073901723) (lf 10201251864) (lf 120409073901723) (lf 120409073901723)) (lf 7084410014100092207262) (lf 1826911) (lf 115457101795695841518534718)) (node (node (lf 1026919682631049348) (lf 116561118134336) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 127007486173379) (lf 130857454854310) (lf 3277089)) (node (node (lf 8855301943827497287824) (lf 139654889193596) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14027448523) (lf 68727060930637) (lf 3457381)))) (node (node (node (node (lf 106662426886276) (lf 3359091) (lf 106662426886276) (lf 106662426886276)) (lf 105015642742935) (lf 123709085573321) (lf 62129856897103)) (node (node (lf 117108257235091) (lf 16644104312) (lf 117108257235091) (lf 117108257235091)) (lf 1423205656265465884) (lf 104576584825608357357961242) (lf 8523817079)) (node (node (lf 14832378013) (lf 131952670539816) (lf 14832378013) (lf 14832378013)) (lf 141300197744801) (lf 1144037465621381278) (lf 141304224751841)) (node (node (lf 128105521160359) (lf 14227783764) (lf 128105521160359) (lf 128105521160359)) (lf 8560226109437932765320) (lf 57731139051561) (lf 3178813))) (node (node (node (lf 7379454313395251101828) (lf 3391869) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 66524279136281) (lf 5704933397) (lf 1144046262788145326)) (node (node (lf 100615985488019) (lf 13422960712) (lf 100615985488019) (lf 100615985488019)) (lf 9298023808194401697948) (lf 51133398294605) (lf 141303956185273)) (node (node (lf 14966595743) (lf 138550545711156) (lf 14966595743) (lf 14966595743)) (lf 13624729795) (lf 123709890896033) (lf 3350935)) (node (node (lf 15906218149) (lf 17046683734) (lf 15906218149) (lf 15906218149)) (lf 6241755211) (lf 136905372803301) (lf 3162439))) (node (node (node (lf 647185) (lf 11275378728) (lf 647185) (lf 647185)) (lf 136902151184567) (lf 6376054807) (lf 132507192107185)) (node (node (lf 720660063086346376) (lf 16644186232) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115691372719) (lf 121510733455517) (lf 17249050813)) (node (node (lf 106113677893785) (lf 13423296584) (lf 106113677893785) (lf 106113677893785)) (lf 7822338331541218279556) (lf 15638241477) (lf 3162383)) (node (node (lf 106114751783085) (lf 136354743648356) (lf 106114751783085) (lf 106114751783085)) (lf 15906611405) (lf 8255299693) (lf 3391835))) (node (node (node (lf 401425) (lf 1105937) (lf 401425) (lf 401425)) (lf 9150449853405433594008) (lf 8120967253) (lf 9445818463007429755056)) (node (node (lf 1286173) (lf 126454038577176) (lf 1286173) (lf 1286173)) (lf 9371810785588483047582) (lf 69825498701903) (lf 140203773386943)) (node (node (lf 127005875364007) (lf 125357211287616) (lf 127005875364007) (lf 127005875364007)) (lf 1646665) (lf 1908841) (lf 3457321)) (node (lf 169328817668149) (lf 13893198023) (lf 132507057823917) (lf 3408231)))) (node (node (node (node (lf 1613957) (lf 3539315) (lf 1613957) (lf 1613957)) (lf 855785096552431766) (lf 132505178579145) (lf 8523735119)) (node (node (lf 117110136316053) (lf 10201735192) (lf 117110136316053) (lf 117110136316053)) (lf 139101174472891) (lf 122610379350171) (lf 8523800679)) (node (node (lf 8117414157133615939732) (lf 100067638165556) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 141300197728433) (lf 53332690051153) (lf 141304224555201)) (node (node (lf 128105521225897) (lf 126458065109076) (lf 128105521225897) (lf 128105521225897)) (lf 1663051) (lf 66527500509225) (lf 3211583))) (node (node (node (lf 147339658625040) (lf 3506557) (lf 147339658625040) (lf 147339658625040)) (lf 31339638497305) (lf 6241820693) (lf 62129856946281)) (node (node (lf 819742003734659206) (lf 1187926) (lf 819742003734659206) (lf 819742003734659206)) (lf 1564735) (lf 68725987057749) (lf 8389615707)) (node (node (lf 12819095703) (lf 109963377180726) (lf 12819095703) (lf 12819095703)) (lf 55531042086981) (lf 1013431976714698912) (lf 3514795)) (node (node (lf 12819243183) (lf 131956025983066) (lf 12819243183) (lf 12819243183)) (lf 6241755205) (lf 136904835899561) (lf 3195211))) (node (node (node (lf 1433745) (lf 12885991488) (lf 1433745) (lf 1433745)) (lf 106115288703145) (lf 103367511432038389123694614) (lf 132507191877809)) (node (node (lf 828750302635262088) (lf 17046839422) (lf 828750302635262088) (lf 828750302635262088)) (lf 140200686117023) (lf 139103322218701) (lf 1153060608667254972)) (node (node (lf 7084274890716363292816) (lf 15033909344) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8412670172896167501956) (lf 13208400242012188368966) (lf 3293455)) (node (node (lf 132504104607919) (lf 136354877866086) (lf 132504104607919) (lf 132504104607919)) (lf 6376005711) (lf 7584194661) (lf 3342685))) (node (node (node (lf 1450129) (lf 12080701492) (lf 1450129) (lf 1450129)) (lf 104466222637210) (lf 8120868889) (lf 203417839386706)) (node (node (lf 2214830101) (lf 139648178307096) (lf 2214830101) (lf 2214830101)) (lf 11806208975238779568176) (lf 69825364451359) (lf 1153061708313116862)) (node (node (lf 1384489) (lf 138551351017536) (lf 1384489) (lf 1384489)) (lf 5436416009) (lf 57731273498665) (lf 3309873)) (node (lf 1387141674337476628) (lf 16040714439) (lf 139104127590573) (lf 3228009)))) (node (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (lf 31339772813353) (lf 8855378520966094717072) (lf 132507192058031)) (node (node (lf 7822230220957885309060) (lf 12080783412) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 139100906021037) (lf 999920078253801626) (lf 7986798647)) (node (node (lf 4228112411) (lf 116560312827956) (lf 4228112411) (lf 4228112411)) (lf 7121298999747529801888) (lf 12986944728738600452128) (lf 141303419248833)) (node (node (lf 8560081976655523119240) (lf 139652204838996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 113813212455107) (lf 128108608659657) (lf 3375425))) (node (node (node (lf 1286277) (lf 3408255) (lf 1286277) (lf 1286277)) (lf 66524816023593) (lf 121510330671253) (lf 13577312605488510992464)) (node (node (lf 88520954929301) (lf 15033573472) (lf 88520954929301) (lf 88520954929301)) (lf 69823216672799) (lf 68725718556701) (lf 2072701)) (node (node (lf 1318945) (lf 123157516910646) (lf 1318945) (lf 1318945)) (lf 117111478853827) (lf 1153045214430625952) (lf 3227913)) (node (node (lf 16040583343) (lf 125359358771296) (lf 16040583343) (lf 16040583343)) (lf 13758980293) (lf 132506789159081) (lf 3391829))) (node (node (node (lf 1695879) (lf 14630821978) (lf 1695879) (lf 1695879)) (lf 136901614280873) (lf 5839167513) (lf 141303419314385)) (node (node (lf 120407060603027) (lf 12483493912) (lf 120407060603027) (lf 120407060603027)) (lf 140200551866543) (lf 8265136760400524181660) (lf 14093884496544902529086)) (node (node (lf 125905692598437) (lf 16644522104) (lf 125905692598437) (lf 125905692598437)) (lf 1468220762757857351) (lf 131407277777063) (lf 3227927)) (node (node (lf 132504104607913) (lf 138554572243056) (lf 132504104607913) (lf 132504104607913)) (lf 7449731147) (lf 7315693645) (lf 3514795))) (node (node (node (lf 10403111059) (lf 13422878792) (lf 10403111059) (lf 10403111059)) (lf 12617998490) (lf 8120770585) (lf 2039989)) (node (node (lf 6241361941) (lf 105564391079976) (lf 6241361941) (lf 6241361941)) (lf 106115691421873) (lf 123710025195727) (lf 141304359002337)) (node (node (lf 10920940896786848227336) (lf 119860189937736) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 110514274869385) (lf 66527500755017) (lf 3473717)) (node (lf 1499191) (lf 62127843434569) (lf 1135039063399170220) (lf 3441003))))) (node (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (lf 105015777091751) (lf 101553310987325458780586000) (lf 8523751535)) (node (node (lf 1243039678521868309) (lf 15301927012) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 68723839311901) (lf 51133398278219) (lf 1876149)) (node (node (lf 14832345243) (lf 123156577386536) (lf 14832345243) (lf 14832345243)) (lf 141300197744825) (lf 140202699612367) (lf 141304358904033)) (node (node (lf 97318121824393) (lf 136352864600136) (lf 97318121824393) (lf 97318121824393)) (lf 128106595131529) (lf 62129454227497) (lf 3473719))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (lf 66524816023607) (lf 1744981) (lf 1144046262788341966)) (node (node (lf 87421443301523) (lf 12885426193) (lf 87421443301523) (lf 87421443301523)) (lf 139101174472861) (lf 1810525) (lf 17249018089)) (node (node (lf 10805829787) (lf 126455917625396) (lf 10805829787) (lf 10805829787)) (lf 9445602263833815416992) (lf 123710025113761) (lf 9482770504547611443392)) (node (node (lf 12685025453) (lf 16107044950) (lf 12685025453) (lf 12685025453)) (lf 119860593516738) (lf 136904835915977) (lf 3178821))) (node (node (node (lf 1679533) (lf 1089553) (lf 1679533) (lf 1679533)) (lf 101717107974297) (lf 5839151175) (lf 132507192107241)) (node (node (lf 101715094446217) (lf 16107044881) (lf 101715094446217) (lf 101715094446217)) (lf 106115691405487) (lf 123709890977949) (lf 1711436586065559612)) (node (node (lf 106113677910169) (lf 138550679928886) (lf 106113677910169) (lf 106113677910169)) (lf 117111747322053) (lf 195720049893444) (lf 3260685)) (node (node (lf 1369155862660448272) (lf 139653010145376) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 15906513101) (lf 9150634525732254580904) (lf 3490135))) (node (node (node (lf 1187857) (lf 16644087928) (lf 1187857) (lf 1187857)) (lf 136901614182553) (lf 5839069209) (lf 8892402629997261095088)) (node (node (lf 120409073868947) (lf 119856968712216) (lf 120409073868947) (lf 120409073868947)) (lf 9371810785588751548590) (lf 53332690034775) (lf 141304358887647)) (node (node (lf 100617059377319) (lf 12885606464) (lf 100617059377319) (lf 100617059377319)) (lf 927851487757353094) (lf 1071984270166769830) (lf 3375401)) (node (lf 8855301943827363070096) (lf 14027448519) (lf 68726792429645) (lf 3506533)))) (node (node (node (node (lf 1122437) (lf 3391859) (lf 1122437) (lf 1122437)) (lf 104465954168998) (lf 132505178595529) (lf 69826572574799)) (node (node (lf 117110136283283) (lf 16912539772) (lf 117110136283283) (lf 117110136283283)) (lf 106115557187765) (lf 104576584816600607743361050) (lf 8121147495)) (node (node (lf 12684861589) (lf 136350717116456) (lf 12684861589) (lf 12684861589)) (lf 106115557171377) (lf 1144036915530023070) (lf 141304224751809)) (node (node (lf 128104447402121) (lf 119860995244116) (lf 128104447402121) (lf 128104447402121)) (lf 1044945627757707400) (lf 66528037642313) (lf 3277117))) (node (node (node (lf 237585) (lf 3416479) (lf 237585) (lf 237585)) (lf 35737953542185) (lf 51132995625029) (lf 9372026984762097385646)) (node (node (lf 711652314142883974) (lf 14227767313) (lf 711652314142883974) (lf 711652314142883974)) (lf 9298023808194401632412) (lf 68725718605909) (lf 140754200363192)) (node (node (lf 10671579287) (lf 139650057355316) (lf 10671579287) (lf 10671579287)) (lf 111063963566275) (lf 141302345474209) (lf 3416479)) (node (node (lf 15906349229) (lf 123159932829786) (lf 15906349229) (lf 15906349229)) (lf 7315497035) (lf 132506789388489) (lf 3342663))) (node (node (node (lf 647199) (lf 12080685108) (lf 647199) (lf 647199)) (lf 101717107875993) (lf 52232641470487) (lf 141303419363561)) (node (node (lf 828750302635278484) (lf 16912449553) (lf 828750302635278484) (lf 828750302635278484)) (lf 106115691372703) (lf 123709890928845) (lf 141304224653501)) (node (node (lf 123705863938201) (lf 14228602964) (lf 123705863938201) (lf 123705863938201)) (lf 8412634141899923931268) (lf 128108474179749) (lf 3211535)) (node (node (lf 132503030849709) (lf 138553766936676) (lf 132503030849709) (lf 132503030849709)) (lf 8707854109071898132676) (lf 7449976907) (lf 3440987))) (node (node (node (lf 663569) (lf 1187975) (lf 663569) (lf 663569)) (lf 9150418326558640242840) (lf 6510256153) (lf 1007735)) (node (node (lf 2214830107) (lf 131951596797976) (lf 2214830107) (lf 2214830107)) (lf 9371806279240076607646) (lf 69825498701855) (lf 140754603065566)) (node (node (lf 819750800968704134) (lf 126456722931776) (lf 819750800968704134) (lf 819750800968704134)) (lf 44535120453701) (lf 62129454243941) (lf 3522857)) (node (lf 1387141674337476628) (lf 14966972619) (lf 139104396091597) (lf 3424615)))) (node (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (lf 104465886920854) (lf 132506252353741) (lf 69826438291535)) (node (node (lf 6641530511650192507012) (lf 11274616849) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103916399665325) (lf 121510733373595) (lf 8523800663)) (node (node (lf 1302559) (lf 12483723316) (lf 1302559) (lf 1302559)) (lf 141300197728417) (lf 6510338081) (lf 141303956250849)) (node (node (lf 128104984289417) (lf 131955623329876) (lf 128104984289417) (lf 128104984289417)) (lf 6107537483) (lf 108807751488355205487820872) (lf 3277119))) (node (node (node (lf 1286289) (lf 3539325) (lf 1286289) (lf 1286289)) (lf 66524279119913) (lf 5704818709) (lf 62129856946257)) (node (node (lf 1253401) (lf 14630469649) (lf 1253401) (lf 1253401)) (lf 35738356211743) (lf 68725987057741) (lf 1040507)) (node (node (lf 14966579351) (lf 116560447045686) (lf 14966579351) (lf 14966579351)) (lf 1459212463857270853) (lf 1153045214564941984) (lf 3547567)) (node (node (lf 16040468655) (lf 136354072559706) (lf 16040468655) (lf 16040468655)) (lf 7315497029) (lf 128108474212521) (lf 3342667))) (node (node (node (lf 1695889) (lf 13422862408) (lf 1695889) (lf 1695889)) (lf 106115288703129) (lf 6510272597) (lf 141303419347177)) (node (node (lf 1269787) (lf 92369177608216) (lf 1269787) (lf 1269787)) (lf 105015911309487) (lf 139103322218653) (lf 2089087)) (node (node (lf 8264866511433774596240) (lf 15302344804) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1630279) (lf 1612353545167503463) (lf 3326223)) (node (node (lf 106114751766697) (lf 138553901154406) (lf 106114751766697) (lf 106114751766697)) (lf 7449747535) (lf 8389533805) (lf 3318163))) (node (node (node (lf 1712273) (lf 12214919222) (lf 1712273) (lf 1712273)) (lf 12752224443) (lf 8120967241) (lf 2072825)) (node (node (lf 4093911069) (lf 98967321215016) (lf 4093911069) (lf 4093911069)) (lf 11806208975238779568160) (lf 69825364418639) (lf 140203706269886)) (node (node (lf 1333122668064800809) (lf 139650862661696) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 99135754491495030974873608) (lf 66528037642343) (lf 3375413)) (node (lf 12685090997) (lf 16040845519) (lf 1135039063399366860) (lf 3309929)))) (node (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (lf 31339772813337) (lf 8855446076609906966672) (lf 140203907735759)) (node (node (lf 1237015) (lf 12214255633) (lf 1237015) (lf 1237015)) (lf 139100906021021) (lf 122060556427418) (lf 7986667575)) (node (node (lf 6375596059) (lf 12080300084) (lf 6375596059) (lf 6375596059)) (lf 9445602264933595545776) (lf 123710025212113) (lf 9482770506747171700960)) (node (node (lf 8560118005452542083208) (lf 14630469718) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 120410416455883) (lf 128108608659625) (lf 3408193))) (node (node (node (lf 1417349) (lf 3441023) (lf 1417349) (lf 1417349)) (lf 66524816023577) (lf 14832803989) (lf 13577312605488510992432)) (node (node (lf 101715094462613) (lf 15301640209) (lf 101715094462613) (lf 101715094462613)) (lf 1432179870104207390) (lf 105180088500219139439820828) (lf 68727731888189)) (node (node (lf 35736342732825) (lf 125356540198966) (lf 35736342732825) (lf 35736342732825)) (lf 125907571876035) (lf 1876069) (lf 3260681)) (node (node (lf 1071961176731410598) (lf 126458870415456) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14832738507) (lf 136904835670185) (lf 3424597))) (node (node (node (lf 1433759) (lf 15033475168) (lf 1433759) (lf 1433759)) (lf 136901614280857) (lf 6510272585) (lf 141303419314353)) (node (node (lf 120409073885339) (lf 105563317338136) (lf 120409073885339) (lf 120409073885339)) (lf 140200551866527) (lf 9298167940976811278492) (lf 14093884496544902398014)) (node (node (lf 810742502202318980) (lf 16912957564) (lf 810742502202318980) (lf 810742502202318980)) (lf 113812943986883) (lf 128108608413863) (lf 3195163)) (node (node (lf 7084346957107568115856) (lf 139654083887216) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6375989319) (lf 8389501005) (lf 3375461))) (node (node (node (lf 84672462880915) (lf 14228185172) (lf 84672462880915) (lf 84672462880915)) (lf 12752216218) (lf 12691792315561036808216) (lf 2072805)) (node (node (lf 6241624093) (lf 109962437656616) (lf 6241624093) (lf 6241624093)) (lf 106115691421857) (lf 140202833862875) (lf 141304359002305)) (node (node (lf 97318121824421) (lf 123158724870216) (lf 97318121824421) (lf 97318121824421)) (lf 128107132035271) (lf 66527500754985) (lf 3522869)) (node (lf 1396180759832100919) (lf 62128917192783) (lf 1135037413527748780) (lf 3457387))))) (node (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (lf 105015777091735) (lf 114912858317001) (lf 7584211023)) (node (node (lf 86321931657363) (lf 15436144742) (lf 86321931657363) (lf 86321931657363)) (lf 68723570810909) (lf 52232909905995) (lf 1745077)) (node (node (lf 10805813397) (lf 125355600674856) (lf 10805813397) (lf 10805813397)) (lf 106115691323553) (lf 140202699612319) (lf 141304358904001)) (node (node (lf 128104984289447) (lf 138551887888456) (lf 128104984289447) (lf 128104984289447)) (lf 1044949476249747652) (lf 66527500738633) (lf 3506487))) (node (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 31339772715033) (lf 6241820755) (lf 1144046262788341934)) (node (node (lf 100615582834835) (lf 12886089792) (lf 100615582834835) (lf 100615582834835)) (lf 7084401006900703232156) (lf 53332555817045) (lf 17249018041)) (node (node (lf 10805829783) (lf 131953475846196) (lf 10805829783) (lf 10805829783)) (lf 13356277955) (lf 141302345490593) (lf 9482761497348356702400)) (node (node (lf 15906250925) (lf 16643981398) (lf 15906250925) (lf 15906250925)) (lf 1679437) (lf 136904835915945) (lf 3227973))) (node (node (node (lf 918828892453732484) (lf 1187973) (lf 918828892453732484) (lf 918828892453732484)) (lf 106115288719529) (lf 5839151127) (lf 141303419363565)) (node (node (lf 101715631349897) (lf 16107315312) (lf 101715631349897) (lf 101715631349897)) (lf 106115691405471) (lf 121510733455565) (lf 14020088513050138345532)) (node (node (lf 123705863954585) (lf 139650191573046) (lf 123705863954585) (lf 123705863954585)) (lf 125907840344261) (lf 195720318328900) (lf 3293453)) (node (node (lf 1369155863667154960) (lf 126459138850916) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 14832738501) (lf 9150666052579047833768) (lf 3178841))) (node (node (node (lf 139273) (lf 16912523388) (lf 139273) (lf 139273)) (lf 7084382990303170461848) (lf 8120885273) (lf 9445818464107209818288)) (node (node (lf 837756402579759250) (lf 123155503644696) (lf 837756402579759250) (lf 837756402579759250)) (lf 9371810785588751548574) (lf 69825498701915) (lf 141304358887615)) (node (node (lf 127005338443943) (lf 119859653066816) (lf 127005338443943) (lf 127005338443943)) (lf 1035941177416278150) (lf 127558852591782) (lf 3408169)) (node (lf 1482805) (lf 14966989007) (lf 139104396091621) (lf 3539301)))) (node (node (node (node (lf 1220741) (lf 3424627) (lf 1220741) (lf 1220741)) (lf 104465954168982) (lf 132506252353743) (lf 8523735143)) (node (node (lf 99516339658901) (lf 17046757502) (lf 99516339658901) (lf 99516339658901)) (lf 106115557187757) (lf 104576584825607806998102042) (lf 8121147479)) (node (node (lf 14832345237) (lf 138549740404776) (lf 14832345237) (lf 14832345237)) (lf 141300197728441) (lf 1843297) (lf 141304224686305)) (node (node (lf 101716168319113) (lf 123159530176596) (lf 101716168319113) (lf 101716168319113)) (lf 1044949476249747592) (lf 66528037642281) (lf 3309885))) (node (node (node (lf 630801) (lf 3441021) (lf 630801) (lf 630801)) (lf 35737953542169) (lf 46734814781461) (lf 1144045712428351662)) (node (node (lf 819738705199775878) (lf 14228267092) (lf 819738705199775878) (lf 819738705199775878)) (lf 9298010295745849426076) (lf 68725718605901) (lf 8523849851)) (node (node (lf 12819095707) (lf 12483739702) (lf 12819095707) (lf 12819095707)) (lf 1613893) (lf 141302345375905) (lf 3449251)) (node (node (lf 1062952877965025444) (lf 125358956118106) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 5436448837) (lf 132506789388457) (lf 3424585))) (node (node (node (lf 148439304486928) (lf 12214902838) (lf 148439304486928) (lf 148439304486928)) (lf 136901614297257) (lf 47834326425623) (lf 132507192074449)) (node (node (lf 828746454143238280) (lf 16912621692) (lf 828746454143238280) (lf 828746454143238280)) (lf 140200686117047) (lf 139103322218709) (lf 16980484285)) (node (node (lf 123708011454621) (lf 1523798) (lf 123708011454621) (lf 123708011454621)) (lf 8412670170696942895236) (lf 1062977070777794724) (lf 3244303)) (node (node (lf 106114751783081) (lf 139653278580836) (lf 106114751783081) (lf 106114751783081)) (lf 1695823) (lf 1630370142700273738) (lf 3178845))) (node (node (node (lf 1187977) (lf 10201653272) (lf 1187977) (lf 1187977)) (lf 9150449853405299277976) (lf 8120868937) (lf 974931)) (node (node (lf 4093878299) (lf 136349643374616) (lf 4093878299) (lf 4093878299)) (lf 1581121) (lf 69825364451415) (lf 140754603065534)) (node (node (lf 1035923583082487942) (lf 131954281152576) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5436416071) (lf 66527500755045) (lf 3178801)) (node (lf 169328549208084) (lf 16040714443) (lf 139104396091565) (lf 3457383)))) (node (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (lf 1515577) (lf 132506252353737) (lf 140203907735783)) (node (node (lf 7822122132367603810436) (lf 11275477032) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103916399665309) (lf 122610245001371) (lf 8523800631)) (node (node (lf 4228128799) (lf 105565196386356) (lf 4228128799) (lf 4228128799)) (lf 141300197695649) (lf 6510321745) (lf 141303956250817)) (node (node (lf 6789194545579406164104) (lf 136353669906516) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6107553867) (lf 132506789404901) (lf 3309887))) (node (node (node (lf 1417361) (lf 3359103) (lf 1417361) (lf 1417361)) (lf 66524279119897) (lf 12544200348022960848916) (lf 62129856913457)) (node (node (lf 18143619768341) (lf 14630920282) (lf 18143619768341) (lf 18143619768341)) (lf 69823350956087) (lf 68725987057693) (lf 8523833435)) (node (node (lf 14966841503) (lf 12214517814) (lf 14966841503) (lf 14966841503)) (lf 1459221259950293061) (lf 9445746397716005126304) (lf 3383707)) (node (node (lf 12819226791) (lf 138553095848026) (lf 12819226791) (lf 12819226791)) (lf 7315628109) (lf 136905372803273) (lf 3178833))) (node (node (node (lf 1302663) (lf 14228168788) (lf 1302663) (lf 1302663)) (lf 136902151184565) (lf 5839167561) (lf 141303419347153)) (node (node (lf 155033153011739) (lf 98966247473176) (lf 155033153011739) (lf 155033153011739)) (lf 105015911309471) (lf 139103053717709) (lf 69826438225983)) (node (node (lf 8265006124671624773776) (lf 15436562534) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 56630687899719) (lf 1612353544764842054) (lf 3178773)) (node (node (lf 132503030833321) (lf 139653412798566) (lf 132503030833321) (lf 132503030833321)) (lf 5302214727) (lf 7584194637) (lf 3342687))) (node (node (node (lf 10134659219) (lf 1523847) (lf 10134659219) (lf 10134659219)) (lf 104466222637210) (lf 6510157849) (lf 2040037)) (node (node (lf 6241394717) (lf 100066832859176) (lf 6241394717) (lf 6241394717)) (lf 11806208975238511067168) (lf 69825364418591) (lf 141304359002361)) (node (node (lf 1333122668064743432) (lf 116561655005256) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 114912455614661) (lf 62129454243913) (lf 3391797)) (node (lf 12148056213) (lf 8781650092566125297862) (lf 1135039063399366828) (lf 3359083)))) (node (node (node (node (lf 40134926082057) (lf 3473785) (lf 40134926082057) (lf 40134926082057)) (lf 66524279136309) (lf 5839167571) (lf 140203907735727)) (node (node (lf 47832447000599) (lf 12215001142) (lf 47832447000599) (lf 47832447000599)) (lf 106115557138605) (lf 999920078253801626) (lf 2039929)) (node (node (lf 4228112407) (lf 119858847760436) (lf 4228112407) (lf 4228112407)) (lf 9445602264933595545760) (lf 141302345490653) (lf 9482770506747171700928)) (node (node (lf 8560118009301034123400) (lf 15033172054) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 120410282221763) (lf 136905372803303) (lf 3440961))) (node (node (node (lf 1679493) (lf 3473791) (lf 1679493) (lf 1679493)) (lf 66524279021593) (lf 14295802005) (lf 13577312605488510795824)) (node (node (lf 88520954929289) (lf 15302008932) (lf 88520954929289) (lf 88520954929289)) (lf 1432213955031851038) (lf 123709890978005) (lf 68726792364093)) (node (node (lf 53330676293657) (lf 126456051843126) (lf 53330676293657) (lf 53330676293657)) (lf 117111747289283) (lf 1603340847951945796) (lf 3178765)) (node (node (lf 1450033) (lf 131956428636256) (lf 1450033) (lf 1450033)) (lf 15906480331) (lf 9150666052579048063176) (lf 3490133))) (node (node (node (lf 1695903) (lf 15301910628) (lf 1695903) (lf 1695903)) (lf 106115288604825) (lf 8120967255) (lf 132506789224625)) (node (node (lf 102815008776339) (lf 109961363914776) (lf 102815008776339) (lf 102815008776339)) (lf 140200551833775) (lf 9298154428528259072156) (lf 14093884496544365527102)) (node (node (lf 1026915284316102788) (lf 17047175294) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 127007083520195) (lf 131407143297191) (lf 3178785)) (node (node (lf 8855234388183685070992) (lf 138555109113976) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7449731143) (lf 68727060930661) (lf 3391845))) (node (node (node (lf 1220629) (lf 1106006) (lf 1220629) (lf 1220629)) (lf 1548349) (lf 1794139) (lf 2072789)) (node (node (lf 10805813403) (lf 116559507521576) (lf 10805813403) (lf 10805813403)) (lf 141300197744829) (lf 123710025195679) (lf 141304358969585)) (node (node (lf 101716168335525) (lf 125357748158536) (lf 101716168335525) (lf 101716168335525)) (lf 114912455614601) (lf 57731273269289) (lf 3359031)) (node (lf 11437512784544570728470) (lf 62127843418185) (lf 9298240007367613317292) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p2476674 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a0c5374b9383de10d42a24b8b80e201bc10b823d01a2224a5c3cb9311951cce45788b3170e22cc457806f0e6601c45c580d117112e5613f86c497171ccc45988af00e201bc01a8847172a116c44980cb013200245cb88af00ea01bc01c88470cee0d441c88b8a972f22bc459807500de01544368039108e2e5c1a88457115616941b48388972f16c45c54b9584ba2e225c6c35507111f16459878788aa22ea399c8af11662e1c45784e3171a22cc5c4807100de00d44238733014e094404c80d28e67027445788b3083e01d4038806f00a221b401c8847113e02cc34e800900ee034c10b82010f0e1ccc3e2845308ae0d54455838f0b620d441c44b9388b222ca5c8c39111552e3e038806f00a221b405680b3048a034a5c6c8b30cf62e1a5c5c45711552e2622d8892970f11644654b85838218f25c1cb7514dd2e0613f81ea96ff01cc037824f16552df630286d896f7174c3028aeb0a812de656e854096ef15045bacb410fb92dce127821096e30e8c2514b6f8d621b1a5b6c8410f430bd439ac7350f412dae317866896d3183c2a94b6789d21b62504ca090fc12d96201864296c71ac45b0c5d90d852d7e2e985810a7d28ce519804e96bb027c1004a218d3228825adc6b50c1e0adc5314b3f80e601c4118821f167e229a5acc60f0aa91cfe39f803296af02040f74b55905e2d4e397877903d92d462ea8a0b9416206a5a7c3310a7d2d3614181ec941f1b6401984f509ee283c3a04b4b856609d25a4c8190fbf1cb43ef8540968f09fc1904b458bb215025a1c81716831cdc405c80b0ce52cfe59d889e967b1a3c4594b3b859e0c8a59cc2c911452cde14186c4966b02040f64b338a7e282c3f04b31965e2a0c2a04b2f810208cc0f747b1904a1ec2155c32907760d42154c2ab00820aa2570c41515c12cb61238b2b82d2067a544c2a515112ca6123820c964f053c26a8534964b1bb437882d314ad2c8e1e5804709aa17f2590c3c706952c7e1e3835096332c6458f88fd0b0a25fa58fc5910b06241a58ec61b0cd12c6e4d0856d134500de01b803900ea17f43354b199392260c2c5890a962f2c5c4c0858b12112c5e2b8857311f92c56093813306412c4e1f783e30cd11fde36388290e6e1fdc40585cf090e19ca588c61d081a19a2587c2cf0de12c3612f8b0b82a20342584c3610ac1299630d8a64960f16842b14b0583b60c72581c6b715e92c0633581b50cc12bfe15b86da95fb1f743048737106e1b8a57dc6c115f329f44144af789d22bd634b82b70db91f0641c87c095e707040bd4af194e21f72577c04f057a1e563a887ff0f292bb61ab85529593105c53a4a8f87a62b223ebc253151d1d563eb872b809e1cac3aa4aeb95ba1b62574c6930c2a1b62573c0e504f92b962f480468edb1cd43b64769903a1da256eca7d0fb907ce0f98add0d892b8e2f6866a95c317a43354ac38bda2b0a56fc2cf15252b76504877895b718242a94ad986ae155a56bc2c3041d2b560b4856295a713a434a86dc95a32b143b34acf8c421bb2566c1b700c52b2e1aa855295930f5436c478b8f160a2a3bbc82d0eed2b1e53e86da958b20b43ef4ac38bde011a3b2ca290ec92b0630486da957f183c2ac4abd8efe20e43cd4abb8e5e206a55cc81b103a1e7a55bc4e315592ad636e83e10db52ace413875c956329fc36e4aaf8c1a1b62556c737106e1b72555c1db06452aa614c8276954f29042ab476b8c3a103c33347318e621daa552c6730eea20e44054aa38c2e198a550c5f3008d2a7e30b86ee953b1b1454dc819153320b44154a9794521dd254ac72d0fd52a4e120820e9523105c29c4a7794ee1daa547c1db06492a3625f849c95171cd43be4a898546011a543c819150b20b43bb81ee8f7f1ccc3df47bb905a1eea541c7e30ef52a0636d8a7f902e29f641c883694f7206c40e880494f312a43624a779012207a53ac3490721290e521877694e7086c0f785570eea29c641c87e894df0cc42a24a6d8d7210843394a6b906e20f439b872f0eea1e6c3c181ed05ea02dc0ff4a698f6220943d24a5787e6295a533c62307e6018a532c61900c5298e34586da94c317642e74a5f8bb2286c2e78a5d9052296e41c87f694b30fbc52bc1bb00c5295637f86ec94a7180c4de4a5187de1262527c29b04e929362ba855494971874524c6f90dd9291e3588a19138529163ef8a43905a20623c2c1fd0aaa1e14520c8090fdd28fe03f81ee947b039424e4a3b858e09da51cc81f0a7e1f8e39887e2946f027c0ff4a3587ea1262519c74d0e5300cc39487409463180c2aa4a2f903228b6396877703d528ae0fe8817145320e43bf4a27902e1cdc3f48554944b0b6c13a4a238b021502510c7e90aa5287e1468276943b177c50dc2830d85286633a89fe942f0cc44be4a158d32154a509c35d14230e841964a0f8e5228363a6804e94171b04504c72f105d281e12680d0940b15d434686a2940705a42b34a018b021a8a4ffc67f13c927f64928575124d27ee118893093f324c411d88f693ef264c2ba899493eb27d44cf847512f127d622f846312f927ce4998463126d27c64f789310462244a4f7c21f044a245a4f6c9ed1396274c2b689d893db27b44e38575139127b62b7858113a127ae4d0845f137527964f289e993ce262c22f898e93cf11ac22c899e93cb265c4d384551381) (q (ReplayFast.packedGroup 6 0x22fc2ef8bf717e60cbc29f87dd10721fa45d24bf7980a230c459886d18921a642a987eb105a20ac5fb4c49918615ac2bb8c47980622aa5f9c07500de0d541ab8bf2988b15b429f4c438e5a1faa614c57706ae288634c8bbe90db233c399807500e200d401c84e10a7222cc60288c30d3201d4037886d00aa1294380871511a6231c3578a211156310c45f85df0ada30a43608355105e0e2440e832f0fc214fa621c5b107220e3c19e83689443301446188d3118e182445984a506ae15dc510883910522f0261cc07500e214e23dec81d0f79301645987c3180a16642cf85a5117e231c4558c39098630fe22e88ba9873174c25288cf0d6230da602c035007230e46208c050e2a30fa620c73300ea01c401a80390a7230fe33c84e0980b301461ec679115d301661c88cf118e175401c86b1116600d4252842509c21b043808719180a20c441488d3114e202441c8605100e20dc36d82b7113e2dfc44b81c10c7a161461dc677117d30e645987c30986132445d8455115d30de2c18c14986b20743f04c3386560e8a618c2b7185930be396883a985b2cdc10c8c22985715cc2a24c298d5e177c56d8bd70d811ebe40e87ae984f0b0c13a4c25907220dc5ad4c23905e2e7c0ff47898f461e22610c60f11a5307e1598320983b16045f44c1b8c0a306635a86da982f0a4c13a4bfb801201ec5b847c38e6601d4038803500721f0c45784db09be2fec5c3475d809e1d34413875d01ad300e03a806f10da01541c7839106760da253fca7f0db12e4630786d88f8719fc60188b70e6601d403880350072129426e85390f86305c46547c39166300c45f803500721374399807500e214e45c88c0f118e233c25288b70d66177c360882f103a1f0c10b806f0846301423184671156224c06880d3013a10ec049838911360d541188453114e13bc38488d2981f1c6c38a88a711962e2e1188b8a97231ccc03a8071006a00e426e8539180622fc45b84a5181e305c46585811722231c345870511a5305e60b88b29723303c2b5873300ea01c401a803909ba14e445b88cf0d66300c45f806f094a2e442c38a0b087622ac463838f0e0a0d5446988b309de108c2ec86c1105e20743e1845308ce02740658892981f1ccc03a8071006a00e426e8539116e233c3598c03117e12944598c05182e303c4654c17980a233c35988bf0e2a1c0446388d30bbe13bc5e54c158d82304e4178c11903a1f842a04c0f8d46303640c882d1056302e2ec86c098132a6c3514c0780f609ca602c68f0d2a232c38088d2980700d401c867d0d06137a5fbcbf7119d30062d88a7497ff18145e78b7c95972b2c1c44bfd9012201a5fdc70b0a712f865f088ba97172e2c44d4bf98e1e14e23a7c74f009d2036416880d14d91f6e37e8b0e8fb31f6c3ec472d8e5a20ac5e04bf7894a2f063588bc096a31ac45a84bf5801203945b84bf3871222aa5f4c5d30a812f9e4658be188be22ca5edc2d904e92e3e5e88bea9017175431e47338e66202c5f8472f8e5e1de40f54b3f90521cde39b877f0401202e39988b317d2229c40588a380e201bc233889301260954069480b9166226c5f38be9114e2f6c2528be1119e202c40c872d1056228c164873300e601c425f851f116e0c843598b94901722cc40588c717b61ccc5c78217167e147c5f34b8f8d1e2e3a5f4c8b30d1e202c463873317e620ac396881917d2226c1188b8f94022e3a5f4c8b317b62fa45f9882b0e5a20645f088cf11661a3c40588c70e66129445b86b31716282c5c7c6a308c622fc2b58a7511552e2e112823d1716227c44980a701262e3a5f9cbe1119e202c46384a517822f845ecc6b1119d202e5ed88b31016147c37f88bb08be232a59cc6b1166d202e5f08bdb11661ccc252880b114e2f6444f8b3917e319e44654be38cf6226a59cc8cf00e62fc4300861711862ce401b8a7508c622aa53ac07500de29d259cc6b10d1e15ac5f18b3897e3228c5f2c2d90ddd2ce62b5868f0d46118c11d8b3897b3129439988b317b62f84467807500e619e44658bd90cd2199c5f285d117df2064396882b17db1ac43604bd9919e1a74300861711861ac45ec856b17ca2f8e40b88190e6e1cb43f4882b0aa61b041ab8be297b301d4039806f006e118c5ec4be58ad61a74351846304522ce645585bb112d202e59c8be5113e233c34e807300e20c8c190821704fe2fac414880b0e6e232c3bf826316ba224a5f5c6b10d89202e4148737101622dc5f4c4fd17cf117c45d4be580e601c416783230496092446584671125202e35984230d1e202a5f1c5d9115616b445f4be18e66015402884c9099e14225efc7eb17bb1cb4406867297b71ccc02a80510a1612fc2864a0b9402177c5054bd994ea22aa5ebca7110512f5641e872f0f0608025e9c6c517a320d454581ea979f18ec5e6c837107220025e5c6c117532ea44144bc980ea01bc2b5858907220d2445f4bc795f21b125e2caf90db12e4603a806f0ad6161c5c84bc397561a8a5e0c5d50d812efe3018552977b0acc0fe4bbb8ba6190a5dcc6030c812ede2aa82b3176b18043774bb384762ec651386a2975f2d243514bad81d209f25d5c81717531cdc41b8b7d8d6a2df25d3c5d10a7d2e962b58554952b19cc2aa8a9510192e8e0fe8ba1907a2e7e40e8782973b15545cdc83d173320743f64b9783d6) (ReplayFast.packedGroup 6 0x3ec0f64d0f9a1e018a68bc805103a34563f68c029a1f343c13b474780661f543a34d1395761a8a688c10f0a65343e06f800a9a1b11d44c74d0b8d6234262ea86c298cb12a44c647e998ca1fa4683c2610d59341633183c50cd1340e342891a9a03070c31e4cf588062f3c5b34cbf82560c8a3f4c26118ca19d44cc8c7d126a262c34e80af12ee16cc2d385b91322264c4ca835719ea266c56d87eb0fd220b441c882b100232fa67ac3570cea26642ef869d0dde180462585530fd220e440083710c75319663e893513161a7405789770e061c5c3868719133626544cc898f080633d45b3883f1012201c63247e1903a1f843f6853f06da2b6a645cc8b0c7533fe27384a919fb30bc5be4cfb8c7633e6608880499ef18144cd4cf58e061c5c679c99b19e318144ca40af815e33be1308ced84be32cc4cb4ceb8306159a674c14f0641339e35786c299cb207c671c8090fde1e52670c99319bf183c4cd47a7902a1e9a64ec0330e82209c3b881c29617009464e8b0a994b05444f240af931602bc4708ca508ce265a652cca5131502be0578ca3196e02bc651802510ae279464ec15101a6327418f4cd18b7a334266ec5bd13c9336e03c810101313366189827499af00940644cd584fe09d2669cb5d11c1332e5e6863c998300940684caf8d662cfe25486c0815f2cfc0578677196d1d0e3a180329957027c4704c0798fa24d44c888570e061c5c668899b132a238435785df043a2e965e886c2967f02bc59f8cb696f713a45be4b3f98fa24d44c5869d0e061c5c3868719133626544cc898f0d5e13a45bd8990863300941c840af98fa24d40578685123602744c5869d0cee3302057cb3f062621f463e8c07015e0c640128ccb17492cfe4c88cab18fa24d44c5869d199a266c59f8caf132e21f463e898b19a6215c318871d196200940a880d30636327603b8c9c99a70a4c18d8c07024e02ca59fc991013a31f449a887d10ae1c5c386899513321abc2ef8cd111c202bc058807b024e287c18d891b04fe087459f86c299a300940d0867b02c606a413a4ccf932a1c5c6564ccd8e06331a655cc7d126a262c34e85a90b7a16ec4c989951956331c4cd4ccb825a09da664c5df1331331e38489e48f2b1a6c2aa460b882214ca15fc60b009e1e5415f4cc58bbe1502661c27719720c6a660c997043e1a8c39b8816997f182435785df0c7a1b0c0df8cbd84fe0c72653c355194d32ee20b814f192532e609280ff02a904e60a480e302712c2e0128b0a996f265c4c589e508ce238465ac025161932ce4c58cb188ce2382657c995195b1c6c4f24cab8c12265c4c589e508c6119c389897711c2266401286af0bbe328456d835508921b6441e883f103a20243f088070a7e18ec654c32f194f0fe41c44ca18fbe1faa64fc5b90d59324635785df0d8531f61238ad7193e265c457887d041a05946508c7d133532062ef8c8c98fb091c1068169132605944c58ca511c231f44bb845d131e1c640a886ad030e0c8a63ec24713163294470869910fa22bc42b85bd19221ab44c887171902265441e86090ada31f2652c46108ca263c4bb8719194716f43564ca18e06326264fc247041a059456b887d115e215c34f898b13ca118c233897711c2029c0128c6302a2002c069806306ba102c1c781870636327614682910131326e307899299331bbc37883f5026a018a64bc4231319325638d84170cd1324e2fb866a9923091c053802518c6002c031835d191f0cf41c64c8d8c7a322e3618c899532200a572c217043e246c146831a8bef17ac57245f58bea01142fb4c878462087c4b182c31269321635886c28f5720943d54c038d26300a641cbd70aa9320638b870d0e321c0c4ca8999131e266c3578b6715a61824159899318ff05a41064c7d903a1fb42aa4c7b8b0a2e1263ccc790d2e1a744d54c79926e1a544a34c77925e1a744a74c758d1e1a4449b42e793ae1a544d142e585ce01741724c73857631c627b86dc98df0d941f283f30cc931b616b8a5698d7136426b804698d3134c26a804685ff0c3c17f820c854f010c02282a698cf100c301857718cb175431d4aa78d1a15bc55386a298c70b34054820e98c31a6c3394c5f878a10623c2c69b0f092b3600c8acc98bb187c16d86ee98b7074430f866898b30b843784a6d866229b429f87e31021314e629854098af222c0314887910e21840054c558a822b440bb4c53950607aa628c357189f15c46254c4d86520e8a625c55318932bc429f4c418dea1bb4164872697cf1e1c46588b30f862f9c45d84bf184311644574be78f0e2f9a602c4c309922792553caa7103d300e30485548e9720943a5804e97ef0b6410a4ba581a2034c03b80b290db1bdc37647878f8621b426488af1166130c3c346c7905e1b1a436cba5118e21b446986ff188121b65d288c7094a1ccc3e188b3180a21b425f88bb17ee16ac46188cf00ea01cc02980550daa300c317866498071abc34c85d10c1e2bec5b34bf7919e22fc61088c3180622ac1ab869917ee31242a94c038b6e300a624c7eb188f20b44158c0b8d62302a5b3c6af16cd310e35786c09843230c2b58571188d2fde461860114aa30825d2cc051186180c5d24bf38382190a5d2c8cf094a310c60288c311662e94455835710da312450a4ba59166301446188cf10da312434c8c011806))) (q (q (ReplayFast.packedGroup 6 0x24d434b82b3100e266460c883d103a206c5028c870d02246a403c0af0592266c30482c3126a0acc3578a631a2e20f440e881b140a321c1158cc3123623844c8828d02a2177c19287ed837e18f23f4c993132a1f844cb80af0592266c161893505661fb44cc88070fd22642403c0af0592266c16189350566330c60347ed815e0b244cd8609058624d415986af14c620f440e87ed103628140c28cc313211f863be82610fc2328c4bb47e18cee264440387e10cea26623f0c56d015e0b244cd8609058624d434b82b30d5e1f8436d4bcf86da18ea403c67519911df6403871b0efa2792403c0af0efa265c164899b058624d41598995100e330c3028ba18d2e07f45d08c18900f2654057877d132e0b244cd82b305de26445e7898f0e2626643a0c5df0d5e16040b988ad0c0a298c41d883f105a202441588070d821d041d8863a979f1df441b4a59815e0b2467b48378a1e27923bec6770e32263c05782c913361c5c4ca870d13320b0c49a86970d5e1df443e88af058a0b1c03182b31322177c41b89770b06100c6788bcf0db528d6302863a906f1abc2d382b310fa22bc1b0898b15a620ec416882b0d821294254898d0ac2296451a47418bbe1b0436180fd00661d0441387711a011df605782c3126a0b244cd82b30efa265c41b8991198632b4603c9930d2e26544fb860918071a8c5d2cb0b103520de3be8cad106d2e06012838e8fc3345c41e87e10c7520de4c980af0592266c4ca86090efa265c16189350d2e0acc41b8b0b903a2b9641e8c18906f15bc68a47e98c1215bc34b86811236087c351881b103a20f463086e08efb264c05782c3126a0b244cd869705661c5c38689951332182435786db107a20743f68d31030b15b460140af815e06144bb877d03b634cc4ca47a380be18aa3bec18512ee20dc4cb87e9174a06144bb877d132602bc41b89970b1a2654457887d14ca1e8c191814913c920de3d1818512ee1df44c98ba5015e21f44578261064619dc4c88583132a2994092827c8f4706144bb80af0f46331c4cb47a3815e06144bb8d310b0e160c4cb871713291df6057857b0ae2349a0c2c7a31616073c0ed828f115e215c1488047106e2e94057856b0efa264433b8ae5030a0fcc3154185868e159c0c2817d17011df658581db132a1e8c186877d015e15ac2c086ad132d1ff640487fc96171df46778ced16152e062a783c507152c2e3be8cef0646279463e88570efa2c2a572c77d106e2e9443e88af0c46326465b47a390ae22bc43e80af0ad620dc57287a3039e343c67547a3915e21f45d288370efa0c843d180af0ad6341c63e8ae5170232ea3d1c6230f452e0643e88af14ca2c5465b4ae5815e15ac3be8d0718fa215c18f8ae516172c2c0a48c9295cb1df4057856b1a0e27923d1c62100c604ac378477d980e279413a8291115e215c1478047199a09fc18982931332301c63e8935132e0c54572828d12361c24208899b19b21e8c3be8b8099b31abc348883510821b1436c84a519a3138c2994c0784ea0a4c4cc828d12360c4c187827f015e15ac33b8c069977097c65d862b00be324a65dc25f00ba324e43e80b1196d3186274898a96c300940694837974a3334057856b18fa24d445788571326348465d827f05260a441478999008e20dc4cb89f70ade076c2098c93132120de34d856b10fa22bc130898b19b226540ed8413064619ac2f483bf079626443588b61105e20a440e8839101e20dc6308423131a126427183f502561b64031861f133532ee6908993015e15ac457885719a2265c4fb856f03b6264418e832104be238465d8d0299a3098418e81db19a1348663e893513261a6c66680af1a42265c4fb856f0e0e1c4438d8991133626644c78cc30d5e09d413f828d123607ac3be87a3106a210436285110db134864c980af0e2e265466cc56d1a612e96057856b115e215c5d28cd912ee34844cb858d0b0e26544c881db0cc617dc1488321029e2792690c56b1a0d340e23c898e99b32e94057856b10ae09d466c830d0d5a265c4c589e5161632c266cc275051e22bc42b8291008e2e94057856b10fa341466885630ac2059c1b0835f00c6002c06f827c99a32654057899313ee15b46934ba599b22e923d8c7b10731331e2c689950e363432661c21f1a052e9663e89351986265c6638275051a0a4c18a891b15ca32b45d24779903a1de25d2c99b13321abc13f89950baa2e92667c4ef13191fe641687f8998f331c661cccd015e31f449a87030e2e1c3438c899b132a26644c786970d5e330c4bb8577132634bc13f85d50d8620a441c883716ce262a661c70d1332098438c80af0ad622bc42b867719a2330c13f828d180e246a666c601199a333c0ed8d209a6b03fc18f4d338b1a160c693cd31132d333e0578ccd0c0215ac6678291115e215c14780471a0a34864ca86ef19ed33be1308ca2999f3334677831c8e9b1abc6928613009e1d3441387411a4e3482666cccd199d343e1b0835f1a1d33366668cf69a5f02bc2b5887d115e098418d85630ac2059c69789770b0634c633b89909a5f0d84031812504ed34b609882769a57108c4c54d29882a14da517ca2f0d45349e2ee80329a4b12dc691c2870d89348636186c1050e12d40194d1f8576347627686dc8fd3097c23d88e0815f1fa44cb80af1a3725dc231898a9a33) (ReplayFast.packedGroup 6 0x1a8a6a7c5990b56352420189d09a9b107c69b445188a2263c22b897c88a311542284d4b8e6a21026a4c5990b6226026a3c60f1a8b2f7441d86d89a8716642b04d418a8228342ed87289a7f15ac2a04d3d9376268427289ae916f22dc00380050fa934ee4cd8695131534e64e7869513411d6e3ad874e9a6f2f7441d4d33923e139448e4d2f9a5e08ec11888f49a5f23ec11a89169a4f349c11482351225349e47a821f11ed348635b89509a3f347c69089ad09de267a690c4e709d2267268fc9c5135613944dc4d17938212a44da4d1587ce0fc41c74d0f91f616144b74d07920a117c4804d039a0623dc11f88d89a0708ac11488d49a03176449e4cf7826203a267ac9cf0b122442676c5a10ac102c609a80b099d70fc41b44cdb8d262d62661ccc319b317644e74ccd93ba275c664c6030b9d331e09880e6998714fc4e74cbb8bb214fa65cc94915ea24ba65bc53f1021326e2ea85d9139132664eb89470d36155a649c05b00ae142a643c6af12bd31f609a80ac98a70d141c448839116220a56dc13501652afe2c2858f139500ae037802a847308e447b822311a908e611c822111b12af64dd847911d1223e472809f1271222e445899f08ce239a446c6b312a1222e22f847911c52226416845f10cd22163ea84a91059220e4e089a708c223ba440c00f0026110243fc921123a117c494487d8086039a43dc01b003215a2227cbdd0aae113c100487984a2244a43bc22d03d521d655e82f290e7254c254895090e315cc629486f8ada2b6a435c693157d002e431800a90cf2164439485b90ae21c2423c85310dd210e427886a9073219c41c482d90ba20b2413c865104d20964348824903b215440e4815909a2052409c8491025204642f8810901f212c40747ff90a21ffa3eac85b0fa9018e42380628f3321143cc4015801a0052015c00d0055009e006802680530034014402380ce008a010c0670041018e4218062800f001c0314005800a018a005c889001521ce43f800a90e321f4005486f90f2002a435c875001520e6446800a905b220c00548279116002a412c88f0015207643d800a902b21cc005481390de002a408c8850015203e438800a8fff21dc00547d59102002a3ccc86b0015016602c800a80af015c005401b8036002a00cc0190015005600a800a80b7016c0054017802e002a019c7990065013e3ea804e8e931ffc3a447458ffe1d1239ec7ff0e791fce40a87f28eb720543ad473b902a1cea3d9c8270f651e4641287908ea720743a947cb905a1f2a3e4c8390f9119ce40986728ea7203c3394751902219ca027c753009d1d263a8804e80671d2401947458e8a00ca639c69b03f91fde35887f694e71a6c5394a6b843a29aa15fc609057d31be34a8cf4972f162c5cb4c378bbe30da636c01b18dd2c9600d8b2494bf1ac452f4c638d2e347a62fc69718e52d9e34a8b6695b71a4c56d403780e600da626c68b0d45300e1328ca29747006c6364b7f84ca3302593c24918c52c862b98540963f1c4c5934a678036299a0e3c06b038d071603581c4828301a40a041c380d6070a202c06d08092c2e3578a1a95cb1abc5314a618d622982532c07518bd29660098b2094af169c5bf483780262c7a1b4c01b06d10d9600d836486cf006c1b3434f80260d3a015c0150055106603a8418883b01d420e441b80ea106a04ac00f0129025e00780968133003c04c41df80e6077a0eec07303b9078e03981e283cb01cc0f2415380e2054a013c015004d00a600a802882ab01c40aa482b8036295a056c017015902c600b80b082db00640b640b3802e02ca1a5c0130695026e007809a83c301cc0f0415780e2055a0b8c01902e105be00c816e86a3004c1a8434d80260d321a9c01306a5058e008816282bf00440af4161802205820aec01102b9206e0388cb89013003c66d47e987763132155c01305551e0e08884e10efb01141584741903620743028ae488a311744bb40af815e21f445782c5058e018c3be84510e82076c53285a30cd20f942b04741932a02bc16189350592266c34b82b30e82085c12f88e10c0a1e0c40e883d0fd11fbe30287e88fc3054429d47418fc2265c4ca80af058624d4164899b0d2e0acc3a089990c0a1a0448d821f17461fa61598c188e83265c05782c3126a0b244cd82b305de29643a0899119862e823f0c4510efa169c356477f979a1b6a228c7e113261df405782c3126a0b244cd8697056611444c7877f132e1fbc3f4825f11c2326c58587838f0607fc04f898a8fd31fbc43e88af015e0b14163806303b60b0c49a82c913361a5c15987e90c1e300c45788570ad615bc40385f713211fbe05782c3126a321c115891b11c20a340a887d68fd30a440a783248eff098464f4451932602bc16189350592266c34b82b31056266433e86750d0226444cb891b0ade087c351881f1036205c404881d10721fbc41e877f03fe1fa42a986e108a2262a415c82b106d31860a58324905702bc164899b0d5e1f840ed877d058624d434b887d115e0b141638063056616e458987e90db620ec416882b100e174436084a50952263424c8c0787ea0f9c33448078cc60fa433547e9815e264c1648cde8fc3264c05782c913362654304877d058624d434b82b30fc2265c3f4898f100e085c5d28a04900f27dc4c980af0592266c4ca86090586)) (q (ReplayFast.packedGroup 6 0x76c71a8b05032e168c1628170960b1c445824e7984be38d273bc001000619fc42d4e7597ba39c63c081fc9cdb098c70d4e4189721b0254bca9703d9386e007800d1ba119c670d86708d8f1d4c36346718002000c3388e410ddd39a6181853485131d143c682889c3b141c24c46718ce2000c0008e69104e0b4c70e86f10a06222270ec00300023872734c2d30006000438186f10a0604d4095885d10b239a423088129bc716146f14e69801e003413180c89c831c0c4138e1d8e1222223f6c05d1c3919c6427800300021fb430f86230ce239a43418e4110ad398e520881f1409289e5a186a28ce3213c3f6861f0c4606d40dc8671144e000c00086b1107239c43ff4a27909e000c000800b10be39b444346718006000430086711cc6216c33c867f104e1a7c00180010016221c42f856d0d3600340088839110a212c0cb821704a6282c34484a51101221634d8229144e36623f6c601109e000c00080630c3a0fd41f78621110e1fb44428e69800600040058887007a00fc73485fb10a239c61648c169cd3004c00180010022153c734867d107139a62b5869b0d6239a2728c63b06de154a442c84f0d36000c000800b1ce2209c2ba8e510e121bf441c888519062f02728c03b00023942739c2c90de139c601d80010e0639423f6c06307ea1fb473888649ca31bc472882c901cd39c63818e1b0de11fb6031800300021874005885f0ba61884443856d109e1a6c0b883ef07ea180470d87ed0de2000c00086fd10721ac47364e6f851a09d23f6c00d0006000400886710de21c2437e8839110a282c3608217045220c44258bfd0fda065a442c0030002129424c88849ca3000c00084a31ca21f52736c56d1cd71a6c734c6031529399e0da81de81eb0bdc07a82f29ccb1bec3764e63883e2162730c167039e06f272fc4fd0de1397634788669cb728a40fe4e59856e07f25d8c56f1761395e35c8d8e9cab11bc42a4e539c6e215a728c42310cd393e3578b369c9b0b3c54f4e4b903e290466d4e4982a20c8a723ccdb110d39160fe884e9c6b00340088e349c87105c1c84e41883e219a71fc589175d38f609b8d2c949714045254e3b8a06018a71cc8271c6f11644334e3583b60682719c5610ace186c0b64d6d9ada07ba718c03d001a00440ce81a103620782717c1c102e938b62ef8e2b9826286a713ce27001538a61418b969c4f0db44434e258b0a0704608879f05e5388e22b88589c431a7451b4e1f81a6033c09381569b1b0e346c683909c3b017c3144e1b8592214270cc703108d385e16487030de1385609784a29c27115442c4e118506304c3644e0f968220a2706cd4d15ed382e1f684a09c13115442b4e07825e0b8a702c12b02ad380e02180410bf938062db83909bff1e243394dfd850607aa6fdc45b11e537e620b838e9bef0c9c1b44df5882e14ea6f9c7eb0aa937c64e28455133537be082827a9bdb15b459088710fba0a0c5388a290aaa08040fe811f057d37ae31d8a7b0d45308e15b8c23161537a62c286050a7e379e63d8de5958a200a6f1cb7517d11ee636186c1050a0ec43dc4de18256054a67cc3a906692f3e5ba853e8f5b22ec002882c875f12742518111077a011a1b6c5df0ada1a4c304836d1942154a1b6c56d0bbe33e435786090d262f3c36c83dd06da1b6c091856d0bbe2a8431d874b0e561edc3d683af0a7e1f8c41886c10a270ec42898404875f0f741d7835b09d210125e7c56d0bbe2de21b6c6090d2615b435785df06da1b6441e883f186a2ff45e7853e86db0d5c458836d0ada177c67c4ddf8e52377a1b6c6090d2615b435785df0c760ffc1b6853f0fba1f8c53e88310db61b043618ddf01fa1ca26efc3dd1bbb048c5064ddb82d2093c0ce4dd98b6a375e012838c9bab16243514dd3800e005a6e8c15101a5373e2788ae89b9b164c6264dcb88f611944d34dc983de2a0c6154dc789e21b626e2c5890a81370e27789a09b832d043ba81ee9b7f105429d4dbd864e0d2a6ddc421091536e60ec86669b6f054418f4d878cfe361a521ca4303d936d62c08906958f2b1c4144db38cf234c26d8c677117936be0d281de9b5b177c31d4dab90521f242444da982a214d259ac22f1669369e1bc832706991d562c28be889f31d5427c4da58a6a14ec1f3841a9b472e645764da196be30e656e8b7c954301b403586408be317c45504733987201c403a87330a751ee620280330f71367e19985e10a8536762e9853e9b3708d411689709b33163c3514d83859a360a6cbc32907760d326cac73b0e851d263a481409b2701fc0674d918386190a6c7c42317b936361f2841c8ec71d8c24c45d787fe175c31d4763826212823a4c7490ec5362e0b585689b13040403c80949b0f1a0c4e64d85876e1ca26c1c2cb1b03226c0028007102935fe22f89aa98cb12cc6324d7d95f21b723e8c4bd0e8a1f426bdca090d8535e60ec866a9aef183c4e94d7589d2269a6b9c3490a9d35c65ef81849adf18144df4d6d8ef61f8c6aa4d6b804605da6b4c41f13551d6e3f1854080cf019c035817a814707fc3ad80a29acf18144d24d658c0a27226b1c60512dd358620f87529abf020c0f64d5d82560c826adc007000a00626acc3ed0fd1355e0d4815c885f10bc2a24d558b1629ba5ffc5d308062ffa51ac4031469354e4608a329aa3164c4bf4a7f94fe) (ReplayFast.packedGroup 6 0x1ab242fc45510cd0c064278ea310be000c00088810cea20e46e286ad1c46207418088691c761ffa6e2cea310be000c00087190e021c544298869001616147164881909e003c001800104a2204c22d8866909f000c000885b1dbe0004001885b1dc620e44408ee1097e1f5435984a51d46217c76e86c1105e30d46e2884b109e002c72e8a0a909f3b8400180010026213a76ec00100063b7442d4ee39102133c770c0030002222476fc67910c93b76751885f000600042ec8edb8cfe20e2217c42f15093b6637c86ee9daf04b40564ed589de2df2769c6490a6d3b462c28c109d9f168c56a4ecd88422f72765c28509621b12764c4f515d13b1e1b6800a9d8b0b0c60b4ec3958a1512760c31f0636197438e4ebf896630da75ec1bf0cc93aee1aa8aa69d73103c3304e2d8d5e3a8c716885e9c77003c16c86ef041a1bc40dc8e3a9d6f2b145374eb5857228ca759c6b709de1b72758c6f90de13abe54c8b629d5b0a0c5b1470d86ae2a9a008cea310be000c000870d0e0620e41b68868801b003c00680111bb7169c6ed4851846208d442388511095046608b81190db93aae1f783a29d5306cc0f04ea78dea19343784ea58d62286a751c00100061a0c42b86771c713a8635a86930db53a7e0db816e9d3b09440564e9983820a0c6464e978d863a1e54c879c9c8b1a8c67bccf7103d215638388549adb048c5774863903e29044314cf7948228c2431c6030d1a155242ac2cf0ddd2146001800110b222242338e871091213e42a846310cd00ee2c08cc4801f003c427800100061a74433400f801e217400080031ada213433d8687104e11ac42b400f801e214c4278e45056e21a400080031d2e35b44268e99104e214437d870510c620e40058819103e2a645fe868510be177c2c08b630002000c427800f10a61ffc15b8869056600ec13f82f104ee18f43008cf70de92146722884f001e214c15b885110d13a6e3588bdc9d33213c0078853056e21a438088509c8b3a5c7224e3b8a0238ea74bcd6d109a003c429884f044a3a5a722cd6d109a39143c4882310c63a5e33d886490c735b4426800300021a1c34286a310ae217c235846f0b02162442e881d10c6004c4254e09895a1acc3624d6d90b235b442e8e090cf2000400188591ada217422f88269d2b038c13e4e939a6e2bd2748c5a30ac53a3e1ee85529c8f08645e84e2783760baa6b6c0010006219c72386751ad9214601d800300020acc37887ff09fa21426b6c003000220e43588d6c99ef13f467b4d6d801e214c1418e2710ae107c6b64e8b8506086473bc72f107939b635784ad09de35f47274e5585060bca723ce2710ae000c0008459104d0ad634e8219056a028605081fe9abf0a046af4013802600342dd8e429c4f000c00084251cee20e444084bf0faa1acc211800f10a60a0c6b6c84f0d3a303610c8aa503d52d6636e8ab509f12d46158827690c308646fe485199ee09f2422c67908b6215a145c0811ad9003e0008003001e219414586718cf2216a145c00f10ca216422a845b05150c0600180010b6e1694713428b90ba39b442440638e2e16dc356403d96aa1b0a007c851109e19c44348697001e000c00080110516213414681f90d0a085c129885f101e1624626881f148200f45ac8886807f05b42b4403d8ce221a400080030516213434088390022003c428828d03f2085c129880f0d0a217c2c48c4d102e29f4357869f007a00fc13a82b3058a0b1c182830114c605b403186010ac615a41b083e50b9217f4333428b909e19c44348013001a000c000801116a2203c145885f181a1a0c422856b0b1e164c2be854f10c620744308e470c920e42723c8510ce200ec001803f000215842b1836102da06c41d1805d058a3254285827d09c212640744845909e19c443480030002087c626881f1482391c008884f0ce221a4001800116a2203c145885f0026303441c868310ae21142a7859b1ca9211610f86af189a205c53e8a291cf2206454c8845000600042e886c1094a12e425684bb0e7e1f547458e8d8c261d2a745c697108a000c01f86d909c61d2c24c83cf074539fe7258c4c981b000c000880f1cfe0a2e606828a8f1f0fac2b4428b8b12087c34b86a310322b143bb81ef03d638fc07c82ef108a0a2c3c787471d130ed42a24e798d2e0aec0ff81210db938d62f2854307661b02606c5891c6a1abc10f8c0c9c6b087c2c48c4d10321ddc0f586970d7e38fa5a8cb511cf238d2742c41f17b936461d88d909cf3000c0008e791d0a3a1e12f8e1a9cf31294009800f0006000442e84b30882216a5a8ce350ce221a44278013001a000c000801116a2076c73c885d1d0e20742dd8417033632541c581b90abe05c273ccb510006000423a8479103a21242dd8e7896a31abc10f8697000600040058e8910aa16345a88c4c9d13000c000800b1416217c35d803d002600fc00885b50bf6153a743c003000211bc42d8e870d06217a5ebcbd719b53a1e357821f0b0e30366068c4c885f10bc5ee4e358006000441c8e351d0b204c000800308ce219a741c4e70d6e1b7424582b31d03035413b4e7d8eee2d5a3c6c28b0e8a1e3271ac84f043e19c443486970006000412f8e35001639f45008e7f8cfa217a73ec84f043e205c51488510526213c33888690d2e39ee5a581fc9c6b2144149800d0022)))) (q (q (q (ReplayFast.packedGroup 6 0x15b45f4406f915e019423688ba80733c7c5f388ab00ca22ec78e853d00ea01bc01c85a517c60e4278fc065117619e478ec47911953c6e19884b316653c6633a88ce9e2f0b3c5944c3b8c2e2c1a399c733187531be3028c6e9e2b1dd40f5476584021d940bb4c3f915622ce4598065187d3bfe00480948e671ccc61e4eeb978e1b6a773c4b318852f8e1c7832706a12f867008df7071d01c603888ae973b2e743704b8b913e232a59ec23b1ba91fc611086970ae615543f887891cb11dfe302877f18f52c0e0b181a094af139c581489f80ca2f823e2cb9f16451f0e41e8b9903091e1e34b8e588e6701943e2407188aa22ca032c07500e23bfc4678787115e1f0c3998065115614cc2718b3d11961c0438c87151802234c45388c7117e1abc52b889f15ea20ec54c8a1d17c5295e3c388af00ea01944558733167a232c3808eff119e300445f88d30e2a231c1b688c300de16941c8832f0bbe1c644538a571bd2225a59eceeb167a3bfc46780710f8601d43c388af00ca22ac29984e30e6601bc029805100aa1c2445984fd114e22dc5c584231e2e0d5477383910ad61a8c40c88170eee1f042298467013a224c78a80ca9dcf1ccc38488a717161c144638787115e01944558b3d1dcd3c5e3998709114e2e2c38288c700ea1e1c457806511562cf403783891dcf0cbc1a48c6b117d29d607b82f494af1ccc38a88c714ae29d2032c73300ca234c3808ee697e3120c2e74b8b8f0e2e2c45740658f0e22bc0328bf09e2b01fc0498b4d1b012eae07d87d0942b0d5c50a4b878d162eaa3e1c787115e12fc3e147878f0e229c5c388d30e661c6461d4f13850a3c4625d86c48f0f2e1c4698787187701944654b89865e10da3c3c07117123bfc4678425170e234c3c380750a66138c33d8f1094eb230c53a8c3a9e231abc029805100aa360401a8251113e3a2c57a403580e201bc01a80d301a201dc04c4f0f82de084a5c3c7330e022e1a786c8191e1717643ef4b89971222ca784c22301020a0c54b8a369e0f175474c4f05848e31fa781c83d0db13c061e983e10c753bfe399870b11961bec7754a37856e28da501c59d14053bf62cb862e9df7163c5c24c1d96fa20f461a8c1c9df308540c5820e9def180c2e98c4a9deb2b145af4ef38d6a1b62623cc4710313bc6072827a9ddf15f42aa4eed94fa2e42775c8d300cb01944594da18d163682774c4890b9a1b62773c8cb08c622ca599c5df16653b0e76188189dc71b64770c83d1d0f2e6466d4be788ca22ca5e4ce8705e929d63858701119e0db4469475d8b061d72451c0e509411cb663384b30e5a200a44dc4030c7637943ae48578d36215a039c4231a6e3aca032c68f00e2228c461845908ce117c23188af112622ec455873314ea22fc5f380650ad616043508bc9118e225c6e2870f114e233c35785d91dc20274039889f1846226a039c07300de05a4126819e9dc301c4037805300a2015406880cb04b201fc6c08283007929d62cd8a749c6b07bc03f84409843206435a8bdc981f034c06880770165228e22c845f115e22ec4518683117d228e607873280cb1b5402a805100e201d4299850d08fe1a2c610881915322b1422c88af00ca228c44dc6871135228e770867f119d019622c88af0a1e0194029805100aa228c389871b1b02233c46386af0bbe1b0c62182871c6a1f42610c07300e201bc029805100aa1a8c10b845908ce118c45788931156034c0688093011636040598231046a229c44b85a91659303e7718c0f18413b8e77188cf1dce206454c84a50bb2310a773c81714fa1a2c77188cf0d5e01d4038853309c62e42772c38f1bee0e42771c81f14821c3c0c288c69dc3206454c8ead114d303e2b7868b00e201bc029805100aa1a8c10b845f11761ccc60788c706da119c46788930e26034c45380930462360276fc1db0cc50a6614c82749dbb174c2e74ea399b6257a74fc2111d3e083a72ec295052e011a5a7c25b04ba009a3d1c1bb0f460bb23aec5d3169d123e1e58111008d03c62478489023603c43ae4e53986a151271dc4170a6138e62d18e3182ce158a3c8c2bd0f221cfa716c2d30de1388e37e8e1b8c46384e16886ee9c17227c0028007108537b63888ddd83b619aa28ac5150a221b1228ac8350e6a145417a4dd3956a04645064dc5882e1c6c29d4d5b8ac20d7c00d4c9395322ce2635ca01148a2d7a634ce0b0939204e4498007000a204a591c21903f90ebe3788c7d0429000600083ae958700046e945f1800217c2544c0011ab50166000805880af000402b40178002005a02dc00100b5006600080188037000400d487b800221ea517c00118d517de00085f691030004634486980022c8a432c001158521760008a88808f000402348598222041413c4857843637b2429c4631039214635b84ef0db1213e0008c92909b040c073484b820e0c82424c21f0d2228ba422c3d31bb90c0627b82b90dc1004e14186c88023105c2d0838a801f091c1618c7e801b08b45cb4003849e327a000c00d109a000c000867b0d0e394c413400d800600040068217001e219400888490cf2215c7118e13103a217470d8853045a212c00985bd1c61004642c800f108a2192007c00300022142006c0030002213c71c884f001e000c0008e1310ba0c04425800d049e221c711881d002616f40058e310022) (ReplayFast.packedGroup 6 0x3afc74c81b508da24cc47b88d91e5700940cf4f2983722a22793c46d11b13c9649b898b133e083c0548f2388da238a78fc69b0cf219dc33a867b0dde1bc44d08937131626a448e8f23037217645448135041e093c12889011e3e238a544c03515113c8e01a867b123a19d44d4867913161a6c49b867713421bc4377820d042a093c128813512020ebc4718573000a2cc430f8c9a9e3f15cc5984f1d98ca1b02768c4011345365606a827c880319b433b867b0d3a1a642008d95124a24fc4e38f1d0dde1bd438186ff0d4e25b44e8820d041e28742ef8135105e211c0b28ed112113c7634e8699127e19e44c98d951e3a1bc478f89d10c3e211c2818135137a083c1288f2188da23aa78fc6990802365434e893f1e3a1bc43008677138e19e44c9867b124a19b42ef8f1f137a140c42381b9041a093c125890912da161474c4f1f8bbe1a6434e893f0cda12cc360882f186a11b447582510a8215ac3564f1d8cf2264c38086a7137a0834107846d037223ac05488469e3315cc78c479185061e4242bc5df10ad39ae2bc8e6a851708cc1454de98ba637a26a3c6931a8d28de1118a3698471a5c6114f1b843a38825b4c69316d1189e01a8101008d189631280610c4d3c6634d844e8f230a1c3c8489b8b06226a712c22d1c4922162be88849a8f1ad46a34a378d2a28da736c6951cd9308e10c8c229c7f08d471f4b7b8d2a2dea759c68b0db1367e2c28d9e9d43183c7504e398c3638e2726c6951d65211603688449b9f1adc6e74d958d3219e44c9800d1c9a0fd46ca86f09daf0cbc1c34e4d8d3219e44c9800d0dde36563808b9788aa26f2006c6990d3a003449f82d912ad234e1c683e50721211e01a8005000e221a006c69d108e00343108623172e382a006c67b0d3a211c4898679126a19dc49e840111a600345cbc2dd18ed003643d88b305a2158c49885a70b4a0a0c47b800d1265234e33c869d126a2e5c376870111a52e5e34e89350a02234e22a893a908f100417082cf05be0b644698d95108e19ec5cb89149b2b00d416f82e10c4228d400288b30d522b0c1084b978cee21ec61e8b9712a930f633c894c972f19dc3368b971b2a15841f883610dda295447e8b190e0230f44854d958cda15ac2cf86a50b4a242c37688fd0a0230f678d8904972f0a0c336822d172e07ac3bc882f143a30f42b0859f0b4a260a61ec3f106c229544c148478cf219dc200866d12c625ac3658621108e15841f883610dda295458c89610e0225bc78d8968908f19e44b185a508ae2582365c035000a001c42344018d321a743478a6b0d96100433a89d5171600d433a867b125619e44cc8677139a083c1068c7f02d6243c61e86210c2e2a244ed80a90ba6161459888f0987b00d437786f50d4a04d42b083f115112e2e16c895c96132c2443d4a35806a188453388b30acd234e01a81690b4e234a200c68f0d3a29ac5f4840091a72b54533856688031a3c34e8a6b0d961a644e989df187a25c44698681125219f4107820d1196366c5c58401146a02d461fc07b1dad30f601a8e23059e1bf43ed820f041a1bbc09a8c3e91a700d434789df0d0224a433f89970cfa272c34c89d30d961a7453588d30b1629bc3f3876d15162cbc4778c3d164e388c16786fd041a1bbc61fc621151130f633e8681125225c46cd895b05b22e2c37c817503822762469c68f0d321b2c34e8a6b1196231c4ad46cb8d1e1a745358c3d13be19fc4cb86cb08ae2612365c68f0d32274c10b836b0d96234c05a824912e210045f4c2d912b51006347867d13961a04494867f132e1a644e98b8b0df61be44e089d9157e10043bd87e317d110064648d5f0382174c5f487e7158a1db4401817b17e6008c2008d949717272c377861713b22afc5f487e7151607ac13f827512b5234e0b98681125219fc4cb867d139609bc47786fd165e39343bd89d90fc62afc5f446cb806a1a3c34c89d3121a232c2d485670ac6299c1708b8b042a1b2c09688d290f700d4002800710f530f6347869d14d619e433a82511803266422d88f0971700d437886ef14ce157c566c135042929ae4a28675128528d636588d384ee256a465c90d02d2274a45fc251049a2404347890c9177022c03e48b3806a2b32455c69f13fd227e4cc8455135101c60b8819e80cb15f466d4035916622ac01a88bf00ca22ec44f88cb180201c2467c21903d5231e16c820c915f1a2c2758aae914f00240734897905e2fb2449c59114691cce3578af680ab020410e81ec80a729ac57a405189d62ba201cc28317a100d65c58679006900de3f18831181500d65c5867b0e66234c5c580370dee233c03288bb115e12cc37f88c70e06229c61e80391126014c02880551b0200d40098265105e3b4444b403797163c7478c80370b6e30fa78ecb8b0cf23c6446788c71716015402980511e3a360461e80391126019445d88af006a12cc1318265114e225c009858518253c7633d8b8a9e3319d45c54d3f97fa2fca61ecb8b0bb23c625f3c16d0ac52f66608882f0a82286c3f1866d00df207c351403980de233c2ec8065117600e43f18479119620c45ec8be70d812f660378bd897cf12cc61e40398e66234c03288bb0072231c0378be70dfe3c725f3c8cf0bb234fc01b4be3838a0be2461c2c90ddd01be33f806e806f14f401b40758ada331201cc0391186)) (q (ReplayFast.packedGroup 6 0x19dc4918679123612cc605882f186a3dd27b8c6770cf6248c33a892b0cf2246c7bc892506da24b47b886ed0e0224842598f7318153dc67bc867b0cea24ac33b8923124a0db449684010bb21ac433c891b1f5224847b88faf89663db27d4c67b1f513de67bc8fad8cf619e448d891d1efe3eae22a89209f533dfc48e4fa7826e158c2b08f9b87e222ca7becf7d12413de633d8675125619dc49186b10cf2246c7cd892d0dda1bd438086a51242158475f8f7912313e6e33d8675125619dc49186051f3629841c98fa5181620c44148bfd14fa24747d38f7d1ede24827d3c6a50cf619d449586050cee248c2ec86b1123a1a5436d8fa71efa245c38c89209f4f31ec47a82b715aa244a7d2c67b0cea24ac33c891b094a12b424c891e9f3719ec33a892b0c0a19dc49185d90d62226433c891b0ff61ff43fc8c35106220fc401875d17822d8c2598921123a1a547b786db16fa1c6427a89170f720bc431f4f93924e18144964f6f8cf619d44958677124617647bf86ed125a1abc7c986791236107c7b68f6f094a3dfc33d8679123619d449584ad123e12641c9867712461bb449686af1f26107c7cd4f6f8cf63dfc376892d0cea24ac33c891b0c0a183c49389250b3e15847b784a5095a247c24c83eb06560e8c1b284130a613dbe33d8f930cea24ac33b89230bb21ac433c8f6f12353e8e1ab8f9f8c1e312a7cdca610ea61fea7cac27d12293dfe33d8f951efe24b438085010a061bbc7cbcd8105b624527bfc67b0cea24ac33c891b0cee248c7bf892506da249c7cb8f9a9f3b13ec6c04f9b9f2a19ec7bf89250cea24ac33b892306da249c38a867912363e747cd8f9f0cc217447d28fa31b013e961b689271f3a1c541f884fb123e12b422b8c43123220bc7c5838f186a1ab419781910a7e15cc47a4fa38cf619e448d8675125617443578695083e13fc48f84ad1ed93e7e33d8675125619dc491836d124e074c0d981cd1f3e198433d86750cee380c1588fa184ea24527cfc67b0cea24ac33b892306da249c0e888f503a6245c0d881b30d520834489860f0fe13e6e3348f978b6e3e6a7bfcf950cf219ec48d8f970e2a167c2b1856107e23dfc27f8d81036219a47cec4171f37115c48c4f7f8cf619d449586af0d2a19e448d841f0cee248c48f84ad1efd3e5e33d86950cf2246c20f8f97124d3e66125820c9f2f19ec33a892b0d5e138c69b8b7c9f2b138c33c867b1236107c33a892b0c023e547cb892d0d2a1abc6a24f9787ea140c3118d809f2b138c33c867b1236107c33a892b0cee248c4928f951f3224b427e86eb1f2e247c49386b3095a2f0441487c90916365448a4f998cf6249434c86771246180433a892b06da1abc49386d9107a30d45cc855306aa0d5c48c85b7082e0e1c1978cba9f2b15c42b685731232249c47a871518063e527cbc3f50a06187c6c04f9588b6235a7c9c67b0d2a24b400686ee9f23180430c892506ae15c47c7c5d918953e3601a85b7082e018c298826304c2009c700838f064e20da628c33118a13e2e2db83869f130b2448a4f87837619ec7bbc61d1eed3e1622a891a9eef3ddc6c04f838d623db27c0c6b11eff17647b64f7d8cf619e448d845512393dee16c89149ef319ec2b18361036e2a247bbc2dd12293dd603a89249ee719ec33a892b0cee3cbc4914f718cf219ec48d841f12393dbe20f8f6d9c1e1b027b5c95912aa23e44ab88a110ae24ba7b4c4a3093204140734f4f9e9e0e1a7b3c04109c13d9602e86289ec725642ef89549ec301ec0734f5f806a1bc478f86ec9ebb15c42b689829eb700d40028ac29eb318a437a4f2193263c844de4f57924e180c4924f558aa615cc2b6890a9ea731944c784ad13593d461bd837f07993d3e19583689e9b0ef41d14f4b9e92128c24c8105078613827a4c3e3077210727a3c2ab0946126408283c709c13d165ef8bbe9e8719d444f4f4182ca083279ec41f0ce61e246394f3b826a3ca279cc263063d2e2e33a8b8b113f270c33c889e9e6f06ec3144b8b8cea275433b89cd0cf624ac33c89990e0226a479b82b31e721bb40dd8f3b1e6618741f489db1e7a2e2a79fc5bd070d3cf622d88f10a7205444b982191e7a1f745148c729e7b1d543ae890f1806261a79dc6751c430b744ae4a97952e388279cc6750a0204dc79982db12b93cde33c8675133226a420f870113aa19dc4e684010dde1bc430085010a0613f44db8f330c3e276c2b686b915293cce01a8007000a20e2798c38d071e0f041a84b8b97162512792ce47166d3c7e099882a9daf1c043764401880200344d1869b126e3b4616c894e880319b433c86770cea100476889a1131626a478f850107e20fd41f3899f0dde12cc37f86a5134a2c6c75f8ed69e3f100433a8ed1135219e44c58677134219b437886f50e021bfc352860107e60fa42ec899f134a226c2598b1b1daf25e476b8b329da3100433a89a90d3e19ec33b86791da2100478f87010e061bfc3538f331e4a1bd4798820f026a2a240b2891d0cee26844b289a512020a0c2ef822d10e13cc634d893d122624ec79889409e6b00940d04f338d36083449e8913127625045358f31926a24c425985df00263cbe4178f2d986a01d2792cf1f0d4e1a9437f87030e021a6c33686790cee19ec34f86011e4a3ca4106893d122624ec4a08a6b126a382c498856d0bbe) (ReplayFast.packedGroup 6 0x12cc6054ed38b4a0e1a323c6471da5401601a8007101d3c7e01a82110ace3c7c2b15003991218ea800c105160d1e2e10d869b0ae615143ee87e714e228a43b68a8b0aaa155c0fe820102ea07ac0f783df023e0bc407c874b0f153ffe0dc816c9ffb00241a8804502c5134601a84cd09a2011a5cec69317393fee26384a09ff33fdc4f186b313713fde35786b7136d2ebe2c08bae8fff00d400280070ffd3fd62bf8556993f098438b8c9e9fe7169c2b14feb80ba01841b2800901593d8631186f4960f04b47b04691923a1a4433f8fea8d231a444968d83102e29f41598b07123e3fc6726891c960f21e44948691125a0acc6c1881714fa24ac5728ea1124a1a2c35786dd09c61804583881915322b147dd89231816129424c83eb0ac23fbe2b58b449f771a0c7dd4c33893a0ef46194fe3826e3f8a7f3c5d5124d3ef62cb85629f6b12b46214b0790f224a47ce891b160e3ef27cecb071232360c40c8ac510f224a4341867f124624ac2c38b44960f360c40b8a7d0d2224b4159887912522474726891f1f6a24847ce8fbb0cfe12fc4958fe715ca04bc4598ea10c0a249458389269fdb166c2b14fe79fce12727f5c87912523fa622c891a9fcf360c40b8a7d10f224a4348892d0d160acc2718fe58d6a1b727cecfb51242360c40b8a7d0d2224b41598e4d123e21e4494860103762b946c08f9d125604bc261849c9fc704bc24e4fe181ba09ea7dacd83102e29f4348892d05661ad45694d8390f224a46c18f6f9ede235a6c1c8791252360c7e84f77836619926c1cf7710f224a4348892d0d16360c351856b123a21fc22c891b0d06248c5008dd50ade249c47a8925082e009471c83911b0210fc099812901953dde43c89290d2224b43458d830d4615ac7bb8919123a21fc22c840b12361a0c4918dd50ade23d4492802506c20e3a6c1c87912523f4401a8d8300be01843488fe105d621e44948d2f1ede235c10b892d004a247443f84590816246c341867f124624ac7f18fb506c224941b689270b760e4421f834501a6033c0a6820b008e075c0cf4fb58cfe1a4443c838f071216ec21c871f1f693f8e341892310f224a427183f11a2a0e242dd832f1b42249a7f0c8791252360c7b788d700be085c7f08fdd1a4d3f8616189149edf119c48e4d8390f224a46c1821710f224a47b781330252034448e8463123200946978b271a4d3dbe10b8691125a21e44948d81116606cc7f082cb1a5e247423184591232246c0128fdf0d0619fc0cf8927124624ac2d48f6e9fc321e4494891313de0b1448a4fdf8b763caa7eec929123a21fc231815112323f6e0128c0e9b07235c11e822b122e360c4894fd98456244a7ebc6b50ea53e7609b8f9c9ef71c6c76f469190f21a447bd850110fd3f5635c8bdc9f2f00940cb4f7b8d2204dc7cb46919ef61a427e8c9191eef118c48e46919f12244c7bb8817145221e449482b313de1a427e5c8230e6a206454c828514ea1b22050c0a114651a4643c89290d2207f27bbcfcb10f224a43488f77124e3f544f78fd09fab1bb43848fc89f973e247e54fd382a214e27e5c87912521a447bb892713de3f2c7e8ca0112463f3e3418fcd9f72246a7e5c1bb0c021a4440f8a41122a0b746c08621124a27f42aa4f779f9606ec7bb4fcb8dda1c147e4c87910fd3b36072805a891b21e4494868f123904763588ecc81af1234244811d01ad3f1e30e86ec9f8b16ec3354fc3804a0e227e0c2d305a236027dfc1d906493ef623789189f77246c43c89291f73116448e4fb7806a198c33081d9082a220442e86d297c32f847d9c0350322009a7d6c0a500ad3eae35285309f53038402b4fa597fa18f27c8c6af18861a5c5e24f8786da249a7c2c135026e083a7bec16516513dbe1b68924941f19b42c18b3290f319ec48e867b10f23ea449086791f0921e633d8a0f124e21e437f8a551f0e1bc243cc67b0cf2246c48e8fab0cf624b448e8695141e249c7be85b71f5a19d449586b10cf2246c33b89230e2a105c7c68f6f0d5a14c429c89170c0212940858fb31816247c4148fb714fa049436d8153056e21e27bec67b12323e94490867b141e249c38a8677124619e448d83311efa3eb449686751256247434a8f6f1f2218046c08fb3123e3edc07189149f6f128c24e8393094a298452e8c0a9f671a5425684ef1ee13e9633d8677124619e448d8919066224b433a892b0bb212cc6218fa1905e3e5661a85469efb19ec7be867b125a283c4938675125619dc49185d90cf2246c7ca8601036a06ec30d89250d263e8448c8c4f06ae24727d0c0350cf6283c49387151f5a19dc2db84170a6219ac43481ad1f413e5633d8a0f124e1c547b7891c989f0cc46274f7f82d6158a7b9cbdd10761b8a7b8c6b1178a302a507c67b0c623dc450783f51ee618ac02e891d1efe142a7b9cf71141e0fd433d86eb1f5224847b986231b0204c47ca4a0f9ee219ec33a892b0cee248c2ec86b10cf2246c7d98a0f0e022474378841f001a3e947b64fb58a6214d420581291b013e960dd867b0cea24ac33c891b094a12b47d2891f07de12740978d80941f19ec33a892b125a3dc430086b1113219e448d891d083e1a547da84b9097634dc5074fb58d2a19e433d891b083e19d449586771f02248a7d9c67b1ef93ec62598f7998163dd64178c3516893dce33d86751256))) (q (q (ReplayFast.packedGroup 6 0x6dc17550d3825a01ec05950d18ba62f3a867c043008a0aba866c71b1fa52ec60798bb0a1971fe43f54dbf8e3636fa864c3c1078e14ea863c1cf21770b2c191507583b6168c0cf507198d21fa42504c098462302450e5063895a3052768c5690ac216740b64c7582b207e23cbc4a9186d0b063cb82c08d1f177c6098cae8d1b16742b140f381e631d2345c82f200d03ce347868b20c603cc30b8ed10dde1c1434689a10d3e2a4e34189e48d1b1a3c549891d0d1603cc831861710aa259434689011da21bbc37c89a9046a16242ec8bd881e71a3c34590bb20ea1a3c4d280f320e243162e989a0a187029c137507181e61a3c4d2867d0e9317544d440f38d1e03cc86289a881e7430c417868f01e6267c345874920e1431607988aaa18703cc347868d120226942c7869f186a27943418541134141c633686c3195e253c13f899d1c7a141484447498d7603cc85d868b20c61a7c16f86ef0e4e222c124907081e742ec347868d120226942c7868b1526247411a88b10cda143c85f90750a02422416f86ef0df61c244d48965050607042ea8a1b1d3200f4418883517fa1cd45f982f305f20f5407980b9022e1d2285fc2e10a061bd285dc68f0d1a24044d2858f15262474831868b0cda1804310862321120b8485d86f1217e1bec38489a921833c1c4b250bf8d1e1a2c83186230c42422485f8b27111542fe345868f20c6188c310908905c2269485d86f10c021a34480869f12ca1c9c85e867d134142f63aa85d31bcd42ee345868f20c6188c310908905c2253c85cc13104f942de2568b36a16b1bc4859c2d905be42c617087fea15f20c450d50ad850642ae59b882f0ef221da854c28317a22cda76cc7c90b9a122245fc61f1db11a36346868f117e268a853c77317c542960b28214a1470b7c1708006a13b093484e509f8a02399245fc68b0d1e05a40b9909f18fe22fc47190a70ace2b5453390a300ae0d7c85250a78b52429623d8978a1470b840558214a043188481050a188de25e284fc68f1da21a2a84ec2e1213702a41094e918c2e3a4284cc00f129d1a2e345868f1355425e14182f4a1270b0c13b508f82d2091c2d1908ea123106c29d508f9e3e3c12840c1b30ccd2a4e345868f152626aa83bc005000e20925d6c2cd116609041658f5b04212aa63348661034e0772549d07705c22eb43478a93135242040988aa8a1031a7c84086f095532aa44a74a93a0ee0b84347868d134642345d6908f12ca2a4c12081350156049c1069091053e424c84ac6170e0e1bca849c69f20ba0c8c3848882a1230c7c18d870720ba01040d181f90d0e025a847c68f20ee0b8434689a3211a24045d6869f2122423c2818882a1231a3c34689a30cda180430b89a50b1e17540e08c8d04fe09d44a7508f8d1e41d2846c24318fd41de3478ed120ed422e0848152a113001c0028866a10f090c82a5077a0ee0854347908720c605ac54486210a0241d27d2c81f0baa3e92843cbad111542161cd83f707820cb20f0c19f033a068c0f0508384863d0283fc97f16c6261a83dca99195d41de346868f134641b483b856b20f625e483cc56302d62c2283bd077175a1a3c471907905be41fa83ccbad0d1e238c83b80ad00ee1a344d1906d0cda420c4d48479133e421437786850e0a147c4d089a516660cbc2209078a10b13f44ce84ad0d0e262a841c69f0dde420637d8882a0ff3d6c2808479133d41f60d181dea0f7161c34289a0a0f311cc4c550778d1e1a344d1906d20eb41844a7507387ca0d92636c1dd18d941c60b5906f85be0832836c6210c463d6a835c7270dd941a601580d0a0cf2ff43215065a076102c1fb82ab0711418e346868f13452eb65d6868f129d2eb6346868b0d1e26ac12282d9118e083c05480a7134605ac544862120c214145ed82971759418616c86f4a0bf0744332505d8362077a82dc261063a0c7c0ea810b008d41661248ad69bdb168c6f6505798ba1bbc30e8f5aa0ab05a4108505388b22682828c5f5035d374e32e8655035d0a86150829f008d361614186af0f3e20bc41e82f516162cdc6e980f71b09413e128824f004d413682688dd044a2362826c23d045624c26f0c53b1bc214c2825c6b912a141262c78deaa08f183c7715045896228ca1d7c3af0419405e3469016a08715a42b1859b06c9410631186eea07f196c29a503d85220a3c023503b8b362c2281cc29d0536011a81bc9010b1226821d7c24911061c241d7503585860832819c90104762592818c2210f0d29e623f888d14f140be81789070afa271a817c56f0b122422247c9cd0b12243a01ac035091d2d3e01a8b4e800300d40004ac3806a2b0a2f8c0350be1001601a8004800f00d40034a2f806a28ba2fbc0350bed2e8e01a8ba2910300d44404869806a21a2432c03510c92c9601a8b2490bb00d442e4a67806a299a013c035004d00a601a8028905700d44154047806a011a816d02b139a19d44e5502b8cfa19dc4ef502990f224a434289caa04f1a342be902594561a8a811c5a10c3240861b08564a03f00d45448005000e006c2b2501d8ade14fa80dc0350996131c02350198462281280bcb43140940560d48162a02700d4003882698af00d4282850718ad40463778f290429403e22c89aaa01b277415b896ea0171a6c5388ff4a01314d429c83c30835397601a8e5ca00f) (ReplayFast.packedGroup 6 0x127c24d8007000a13f48f6c85b10ce11543d651eb929a11ac4a9487d800e001443e8350a3d3443c4a691dd12aa252c4a98ebf12b145c64e7899b1312278c4ee8ebf138943e627d89e4914f1c4433342e585ca19d415584a105ca1264453832f22e136768ef86dd107a30d487c8459139636744ec51df935611644f051db8d6a257a8c7c0f323be27828b8c2b30ad6257c4aa895b0d6a45c28bac0f313a61a4c4f048a780ba0b4437486d30d020a9c08188a706a10b9602e82ab094246fc24c84e305660cbc2b5918f23b60b94165917523cf16948269198a3cb107c6f15175a3ba0acc197856b22ea06dc0dd91050ad1454636e883d186a45428d1c9e1234624b28aec07922b90b9615584a10932476c02e91bf00c20b948f1c5a523c345844ae42e585ca477415584a1237e0e1424c84e3237a0acc197856b0e3e43fc285853b01fe054c0738b0700f2033c12291b3237203cc8efc695134d476e02e91bf05be13f44f285a50b7a476a8eec6b112b9476e4ae8f6b10f1463e02e91bf036606ec8de82b3065e15ac33386e90b4216dc8bd918ea3b301ec056915d01a5475e4e68d9d13b5475664d86c2a3a7458488751d180ba473e030850aa39b25344a9846d11b5472e4cd898908d227128e4c36d13b1471e65d8954a38b266422c89a8a387330c4f151c1a26a03cc697913b0d46206440b8ac514fa298c2a29130a37f0d3c1a9800910f946f61c083c106a5463e89a82b3065e15ac8c79171231946ee8298990855b010c02282aca20b0de4193834e9ca741348b5856b1ca616e48dc89cd13c6276c36e85d3220946e664d91b30dba20f441d8c35153214fc36191b792d60a0c49151b3939e24b44ee89751986282450e4e53a09a45ac3c591950dba4634729883ca32b273c49689471222275c4ba8cd904360a0c438504da2ee251c34d89d6955b03cc8b58aad2366278a556d04d01e646548b38817155a330a8dac83d157645fa8d9cab1232946c656e8b44a35f261c4d4846511e146b62ea8c8ca35726144d3846511dd46a64c384631351469e09b812f0fd2126a8d2c1c112d5468e07989cf13ba251c10f8c6aa34303cc8ce919f8dba450c41e519d9312118c4d551979936465c4e6519b81e61a5c4a14b9d89c64664337d16b09c619bc5ce5199a2d645e48c686dd107a30d429f8c9b232f174c4ed5195a09a1a8a8c8d19113c1464e13884a0a32303cc4e7897513ba251c1128c6a948b03cc4f189cf148a46228c7c9cf22e227828c6c9c71dc23a826f4c9d11bd225b28bcc9e313ae277466187dd14e228c28b5c6b122f145a689a910d22d615143ee87e314fa29c440f91890dba462c8b4844916d2264a8c5c901167a25928c4c911167a25d28c3d17f12b5461636e86db222e182488d518392b646064a6847311b545fe69386a2a2fb24444f0892d046a24444eb89e1204e251a8bdcc8722f31ad44f1466f8cde45de3498697127d19be337891113ae39ac4a35175a26a45c48b551738e36199a8b8c0f309c615143ee8a7d0dba45be807899aa26b44d44f0516d89c615ac886916b0a8a1f743f18a7d103e1b744888975167a27828b5c9911342273c8b4c4592269459e3ee87e314fa207c36e86a313c1459609b812f0935458e4ae88f9227225528b0c95f12aa255c1b68958a2bf253c22f8952a2bb0404073515b9296253c22e8952a2b327d44c289a708ba27028abc9e322ab411c4ea5153958a15144aa51519936150c4aa514f924a24746148918a29b14c41858532820f033c06881070131451e0799147134d452e4ca841f134941ae167906aa293253c20f894ca28f03cc34c89d2a20344044c8449f8a0a127a8a2cc35173232ec8a0500b931224444f189cf1356275c4a383571976402c3ee5143986a2e642a291419342271c4bf913f86ae2da2886d10d05ce26aa89ec9cb1976277a89dc9e11222278c4e7892d2273176471f51379d42275289ac9cb13a6277c7508add197544ce53e86b51d42446c36e4a45948a330a898c60f138d44be3828530a25b205c53e8fe4a24f449c4f1512b8a0a1262894c1dd0e42199a893c9e11222273c66c892d224b03cc71f5115a22a261a891cc9b1f3e44841738b7d107a30d45cc853f1342271c614897ea24327144c489d7198637946334f9f993627744e889c9134a44441738f9e8f17273446689d5121e25143c5892a973b27744e8860f1739447e4f189a909d2270a88ed11b06da440e88189a0a23726f427489a2a233234448889cf13ae24b442b8946a22f27744d284e9137d44564d4845d1385444e4ee904713a144464e8835713050b9e34982e6a21f276c4f189a9139a270c2e9853f15ba2dea6f8cdf11355443634c82e6a217269c27489c0a21327ac4e54d7f938a35fc4f051078dba441656e853ea20713a44dd5101896626ea87fc9db13c6277c6d089cca1fb26444cd89951b42265a87dc75511fd43e64d389a116be2692879d0f321ee2384230898ea1ef115487ac45b11cd43ce4cf8f23131543c6878869d0d36268a878c9370d3224fa877c463123143b664d8a9921d71ac4874ca1b0d82258c2598968a1cf03cc4a1869d134d439649480f31226249c49189ef18d5438e1e0834aa1c33a8442350df81e6306286ec6af0c761b0c62183ff21b703f43e850d9988618ec86bc3b10fa13b1e7638810a1ab)) (q (ReplayFast.packedGroup 6 0x489622c885aa44718ac43d522190ce214c4134d1ba142346a90fc46308b225da90ed1ff133539a61828e6886970eec194834aa437205c53e86db12bd48664df9217946226f28f6c007000a47b290ad08908aa216a909cd2f0d4548468508962a41f25344a7920d88ae252a8ffc98908ae26aa8fdc9e1130a269c4e98ea106ae2e6c5b451e78baa27728dcc98b12ee1194470485f90b6217c41651a789fa27928d0c96512c225b4614896ea2a314cc4f242078196081c069510793c61a4c4ea4e539d4225b2174c06105c50b96159856b05ca469c174907101ca19fc6ce84991ca60b1416182c918f219e48b584e3065e454427d9077000e47fc7994e5385ca0ba483880e51b3a126427182710cfe03748d382b3065e15ac88391b905d6389c86a81b300b20c9c19d833f008e06bc8d0856923ce170c0ac8e52a3cf16e48f351a198f2138c2b591a123f617240ac90e513f6127a8fdc5a323cd46868b591a12269479e3438160a37315ac16d912b000e3ccc36588110d62176429f87e31062286c3438d80a20f138c159832f05aa0b648b591b909f641dc0038f332112204434a9106a37319e48a8c84f229b0cec8ac4d9d8fd20ca402d42e985ca19fc17291a70566367417491b9229a0bb48f3867918f2138c197856b0d0e468c8ee915121fd47c64d5898908c62782890c9e3224227728a6d1a7065e0b2c8a684e323f619e427d91f0a3f70cbc33c9206a30b30d45fe854312fe241c4dd8893139145368c284990fd20f8c8a65185a3ba0acc197856b23f619e48c2520b986a2e6429f9140a30b443489a8d7f230a20f461a91d7193614fc4f551fba41216948fd5209865e481e6bf920192aa253c4ad895312b213a46d051b985ca19e48dc51fd8c1e24928dcd1a71b3a47f417681bb23ce46e40d982e90e36199c1c083c1069a002429284e30ad64802902c9cb13be26144d389d31f4717647d15203928e087c496520198f2469c17681b305660cbc83880e702060c9410b849ea3fb46e41748d9d23ba0b948d382b3065e15ac165867923fa138c27d9077000e0014799918f23ff2044883c5d9220d47f617491b90e3638ec8fdcd97093147e64e789e31356262466c89d723ef0d5c62551b99b3a0b94159832f237219e4886856b226a27d42dd91c18d0e458c43f51b98b3e16848ac42e99b3a0b948d382b305d2479c27191c10cf24774197856b231e43fc34391b8a3df0de48cf51c185ca19e417291a71b3a0ba40dd91e700c2138c0db832f23de15ac159918f226a127c8ee86870d22470411885bb23eb25942318960a3df16848cf8568a34f017c8d351e780c21fa424c51d3842e45928cfc32706c9464e03d80aca017183c4ea4d9d85ca41c40978d9d0a0a1bac37484fd20161ffc0d982df05a2199c33c9192a3330a0c7125193865e439c343916da1ca27ec8b2c95512b631ac4ac500b87020f0420c4d9d85ca41c4097915d09321fa41dd83ef06520f8c03083eb069a016c1c2807b01b6011c34386790dda2e746ce82e30e120c1418580d311053676097915d059e41ac2998153019e081412685690b812e7632e85bb0e0e1c960b082a9035d0b9615582e51b3a402c35282e50556367424c900b0dd2138c5ce832f22da43f4392871313c91c9624c900b0dd2138c8b2872509f647bc8ef516d85ca0aac6ce900b0e1e2792876c161035d402e8c986d29b3b2e7417282ab22ca4414159832f0ad636748e9900b22da138c876919f000e0fd463c9199007f169c01f519f89c60cbc2b591e7069d43b66ce91d322da138c8b582ab22ca0acc197856b0586467c00384fb0cf621e488790ed236620ec36e910d1a761a542d2897923e711a44cf519f85560d3c2d285bd1d3f128407286a9002e3a7a805c2e5173a474c6ce916b055645948de82b3065e15ac2db85b90b3e0d3c1a98007008a12641fa84e3221a1a9433381dd0586467c80551d39b3a0aac8b282b3065e474c8f9832f0ad645b427190f920ee001c00290131c16466c1a7849f0b7608a480251d39b3a0aac8b282b3065e0b0c8e991f38932138c87c91f1a0ee47be0038005202620446d0800aa3a70cbc2b5916d09c643e400380050d96404c1a780f30b76127c11d9004a2db0aac24c514588b242226cec2ab22ca0cbc2b582d92256382c00380051e660d3c42d88110bb2422465b869d0fba29c422c90130b6e16940058a31108d2e7617282ab22ca4414159832f0ad601840dd81b7058a0b6c0d982d50942126413884e3173a1a0436986750ad241348a291a321fa1ad46ce51458e1e142a89ec6b5208d27ee4fd8943043225c24fdc9ef13f52e768de9105065e15ac8a2916d227a16942de8b9ca27b138c89e516da2d616dc2d085bb22d945162718aad0ad215ac8b38c7922d61b7441e8c35228a475a8b3c9dd238626ac4eb89890fba29c4614513d98f245ac6ce90fc955b138c2b586670d4a1c842938c79093e2ab42d191352142258c1128934a14311648504aad842e00ac6078239155a25c224fd16b22ce470c36e883d15761a8c89e42e5855645948de832f05ca474c24f82e923e221f424c84e307ea47bc33a856b21fa0acc8c791db1b3947be38888a705f61b4a24fc2ab22ca127a8e9c2ab22ca0cbc2b591ef23e246fc43e849909f643e42db85a523a547c615584a0a3df0aac24fd12b10fa) (ReplayFast.packedGroup 6 0x2b0e0028ac315120852894cdd30e1a0b94197856b22b20e141c085a10b7645d48949163230f4a8c3439186a2c70cbc9599175106e0d4415580430942256c9518cc7160e1a8c03c8217019d44a6954883706a20aac2508043008a2c1c098850b00c20fd40b79129042609048b152b5907a30d465d91baa56745d44ad92a31a061a8a958c819102e2b1453e86d912aa183c65d89d48d172e7434552af938223bc2368996a55727bc4fd89129ba71c346e992950b764aac38d924d254d4ab62268bdc806f273c4f1803723854aae7a392a98d0e458e8c79162a54f0e0429852a5968a25528e0d1c112794a8e40c8ac52543255465d895ca383340429f516390fe458c4ad4dd3a382493424c849d252a1fa41dd83e3055616ec71d85330d0e03fc154804702c2374a94fd15310314a7640f8a412537336c4ab5299958220bc5cc8ea2a3834a542d08f470b76451c8e0895aa52f1a1c43f52959b2e0d341e38498a5272064948ca9915822572947c60f17614a362648836a513074c33352878a0a141c9285279800a039a926c4bf106d48fe0678882973b30d465d470d85ca3a9c283850509fa1c3445f924918ad1c361728ea70a0a13f4283925105ca1c3491f8689087241c41a2861f0dde016406d8b9d008d48fe3438ffb906e387615591a709311c36172923f1b2e0d341a785c500860f041e38ffb2256387407380050c3e07440de866702ca1c1c343891513f6256c4aa894b129e1c344ab523f8b42185c37791378e0a4562560cc0b12a90b962a582e48cdf181430789d085cb0b9421c866f24f24554193832915820b941e384a5065e15ac1a991bd0b6e16f42d2923f0c4a4934020867509c24a1c15982d5226d4a1e003928589f60fda89bd04d22f245ac8cb9136a49b011c06e811104f548fe16d82c9250a078c251810504e2011c0d7867b02c144d61e3843906a12b062a58ac0a0cb06cc0d74d7d932e261422b89a6958349e4172927d05ca498c337927922aa0b941e38353070a46f489a832706521294159832f0ad6465c6be8f47098a011c943916b15fa4194079924d248a27544ed89e310762b02832c56b250e45ac57e84a304e2002415985a920ca48ac0599289058a0c0c00383f70c021a2494681f7019e340c3518a81247d4a360fc81af012e0c1c0685289a45645ac57e82b32322465c9448d650a861f8c40f88312316310c945c459133141968b5919705660b541618007231e419430092891396278448689d90efe25c2944d16b148a1b6c41e8c350a8646ea943c4a304e215ac16d800707ee180431085c10d1205640d781bf232e4a1c4c889a108b2272a943c53f0fc62b1441888030c7a302c4ed4d7d9afa4a1616d8505000d4a0e61a8abb0a8a1a8c940c93d24ff087c491513585ca44d493c927d897e453289ad13524c60b928b4c46b133544d617283c706a61684337927906520c9c8de927d0b760acc197856b24fe3d1c8b591690586433489a4af195e2336a91fd265133544d68ba9135247e20f49328c66a4ff19bc93c8329064e46f493e82e5078e0d4c1978d7d826e45ac87c8d7d000d49f616d82dd000e141430e83f6a26f4914926883b226d455609b9154a4f726a449589451e3623c293cc2e508720b942a58836a47745d44f089d32476276293bc90d13a627644b8892924eb1ac42ea86031d3149ce5b3894ea4e308a4813526f898a011a396c979133e268c39689a4a4c3266420f89a898cf266c75089928cdf19bc17284a524c212fc264927124de0d242cc895d12a6255c4ac894b18ce2f02929c05f24a549c617292610cde16ac937c34924ad319e6448c66a4db253c04f88daa4d7453c4935269930e26a44ea8c2913b5499e0dd86eca4c34984337430386060c1429c526588e61164471526389862792930c67724bd3f4e3848fd2a4bf256c92ec94f24b711644a64f07921a27644948f0712e14966099812f00fa015a11ccd2f047225c2337c2e5087219ba840c1bb2101495e25f9158a4ab05a42b4525380c20bb2928cc57249f001c924c0051111491e4e1845f135149168cb9246a2ab017c09787e909452bf64e589df16662762337c2e515fa19ba453c1d9114d2bf6261867513c919be17283c706a60e1441b91bd05561294159832f0ad647749249245026e19bc00390f909f616dc2d2910d221e465c926466f89c6477425282b30ad635f42db85bd0b4a257c337915513b6475c57e89d4a2ab465c8ee924e8cdf0acc3378693059637a64848de9138d35f6271856b1afa278c4ef90ff01e616848aa4d7d836606ec030813709c61294159850b231e147c333919721fa1b046be91dea48b0b9441b82ab00124914251524f85664936360882f105230d453e91c30a7e44c436d524b933226a422c89dea493002492284a3026e141427e90a309c202cc087810b019643ca923cac515321b048eb5245820a04bc0735243928225bc7458926a23344644ee5241844a1a8a8e4c9cb13c2277c8e489d2a47f30d455d85450d4624f411588e885cb152c172523d88c6422291dca3124732e6c7504d9d947a367424c5237800a0fb4451485390a6219a71bc8271c6e216a91ad22b13c2480c351523389f64562918ccdb13a948be4f1899b131227744eb872d138948b68bf881f14823a8e7518956a45703cc8cd89e0a453001c0029227a112))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd3c98185b70b4a4c1c42f51f3a32e47cc29f87e3158a20c44018b63121e27544ed92e712e547ce8cb89c7139a2724483896b22021ac430181c1248a47ca983c8a30d02397c97a5305997628245b1512f9396241c4b59131225d4c0e0f282e50776228c71b4a45948a2782980c99325ff11644d152fd905e2e6451852fb903e290497cccdb25ef260423189a2a3c7250c4b882b723f544be11d8a7ea24713f4897512188c626921ddc3bb223b397413a41e583ca19d48f151158c0a42f27cfd121222a3e7c88e9122a5eb016402d80571d8d4bce1b68954a3c7079433c91e2a5db4bb4972c16b0419478e2a592e503ca0d3c2db91e2a5e315544d152ef93de41c43f4805f22b94a3694680aca5db1aac1288de0a5cb079433c92e4a5d7270c974c9a908c223c27b5cf6b12294b9e3018c7aa5cb0b940f28e5f25c7254c4a68455129d47ce401863c88a311444bc91f313153ff67fe89a89cbf1c0472f52e1990e1b1296fc95f122a393c4a452dd8d4608ec96752db88b2259296ccb3712914b5e8f78914a5ab02a47ad52d3905e2aec35192cf045208ec49852d191f2255c4ac8885125d4b3e48092cd88b223fa965c41f17bd4b26030816ea58f197c19152b9841a02f410a4dcba572372c2338978a58b03dc17c4853800a214a961ca891eb6084a960c60f12ad4afe10b81f8a57b286c48a52bb94fe08c495ac96508b2258a94ac5d51a122f04302863b01fa435a521c95d1486254a946c1352519442e88589e0a51b04b424d4d699ad2266a941cb7d12b149ce4ae927312a549fe7608193064149960e581aea41324b41188974a40f252c231894ea403127425085050fd132ce65989a7132e116c4774cb3a4ca32ca8f7c283129107962a581e49a6b040c69a51c3830e0c6a8d2c357103e29047fa516584d20322425c10d10953ff64cf84b31315290e259894c90370c74190825f10350d363f491530a0a1bca18bd1a5120d079618b928d03ca017c3f48762855b290c35141e5862e4a34156832f069a138c0f284fd0cfe3fee87e8239a3be256c4aa8da112b1079618b928d069a138c15682e5065e07942df85c1070a19fc1a882ab0086128490080e70cfe0cbc28292790d022b0c7fe8681228e08e437e81cf0dde06e48e981968473451c8b641e5862e19fc0f28317251a0d3427182ad1ff5079618b928d069a0ab417285050fd212844f7867f065e0d441a7887d008601141c285a91c46188c58381e502ae032c0de816b21ce1a0411c9164a347087c11b88d89d8f001479988471d8e41da681c93d1a06248a8c9c941124e340e10f81ec95d724ec22f893686f3032c067825f02ad0c5e156919723ba0b94197856b226a0de4681831709c643fc8c984ff09f61fa48c784a115d61a1c95a85a91586468c4ad866f25461b6441e8c35238214fc93f4ac39c3a2b0a575d18f065e43fc8ee856b069e43f42d491df0cde2baa8c9cd0324113fee1979200862f340c89a919723ba0cbc2b59295093212741c085a9231e0e4c1558687240e4a9c299871f01fe0c5c583820f2505340e89a8ffb256e10fc838850709fa141494391ef1a0616fc1c28e1d21a6220c06580cf01fe097c7024e1d82ca083410a824d2325340e31181670ad10de615685c906f20e142e082e5065e15ac70e8d0320e2470c098918f240e13ec8c3922322c648fe03d8016a38717241c083790b820cbc24c92070fd2454c953853300c215a438f814f062e2c1c8e14d03865e0d441558043093212844f78763160e138c8c7920109f649e48b1895b2546085c0678d02a40343f490091de9c3b387421f8687068a41c495b84fd250e188c2b486ef036205ac02c81610e4e434c06d8047035e0c3c91f52b78dea454c24c5283a34619bc4ad92830ff6173a03bc077002d4ad62df8d9723ba0cbc2b5849909c613fc27d90ff244647bc8c781670ad218048f88aeb95d61b627eecfdd12b54ace49e836d12814ac61b6896ea1cb27ec87252a9883e2f3a8e3c53f2201470e107816ca2a70fbc3f4513ba2de2782894c0f314fd430e4a482b7125d3a8e0a48dc49ba7085410690c3002d27be24c89ef09412bc602b80e695d720f461a91c68e1b005c10742ad8e1a0cbc2b582ad0b42454c3f58ea293df04c48ae42ad855a19fc1a7434d893219fc15542ad8e1a0b94197856b1ba6138c89484ff069a0e141c085a10b760ab44af89ef1396277c4e98af1197527be4af918f23b6461c95192b3042e303c0a88cb9256a2572156c32f09fe13ec4f7918f09c6476c15689cb13be274c65d860f15d50ab6197924d09fe13ec4f7918f09c6476c156834522761c6c6e2814f008e36e43008f290db220f455d86a3042e084c5839070a277463c1978fdd0d0e34ba156c32f249a13fc27d89ef231e1fa41a882ad0941344e0a88dc4855b011402184e323b62c1c8ae927902be0ab438d81d30cce180479486d91a26084a156c2ad1fba085c0fc8d2e9a2720f410b8d129fbb476c95886a293df463c83b91c30fc620c44f189e1139e44ec5228b6304821c6c0e98cbc869b1c346e9912909fe4934172832f0ad60d341a7804325524adc8c7895b2546085c4f9821f04564ae43438fdd13dd4ae6471846311bd4ade8c7856b230d4a8e95186a2a55313ec3f484ff255217142508b07214a49e2954c4a1160e49e48b1c16b0429) (ReplayFast.packedGroup 6 0xb9403783270652293c250854b06722ab42df827505260cbc271867f21fa172434087630ad613ec003918f02ce477c5228e1d0ad2439430092b6955b01bc527804506520eec2a5867f237a1d8c19382e5155a168c13a829313ca1c3c8834a4f80de0ca425080dd07760b945278046948b272c4ec85d314892ab6037832909420eec2a586810ec60b942b58aad06720cfc2e291c1052643e400384e31c3a2b748f189e095bb45d4955919d0d46205c53e86b514fe312c36e4aada2ea01bc19484a101ba0eec2a5868109c60cbc2b5804705361b4c33f871106a616ec89d932313a6272c48686b50c1e1b6456e8c2a877701bc1dd84fd093f45344f2448d836206ba1ddc06f09c60b94197856b0776127c2a59197091a43f465690af06721724344908d232248ac55650af8a960b946d1d11d0d1132b62a5848d23820a343444aada1422912246c32f09c6152c87f919722d60b942b5833b0b922ab4079922b1396003c846853f091a25c43f190ae955b152c19d85c9067e0cbc27190ff232e45ac193856b238209fc72e903d0d8646cc4148a7d0db219743009254948b272c4ec8c390a7d1d9614792648cbb1b745be930e8cb72654293c4591349127e1dd806f09c60cbc2b5854b0b7e0cec87e91c9232e45d48b5849f107a4c6c8ef449f986a14fc82943bb80de0ca43b184e305ca0cbc2b58da30cb6193432e83bb0b2e16842d191c104fe149c72e828d067e1c8452284fb000e463c0de816b155a127c65b4527865212842d185a10b2e197432680dd0a4e011419f8cad0561149e194827f00561d8c271832f0ad640f41a9872109f6149c003918f037a05ac134849f087e034c3b24cb792860adc4b84b9d92d62bd449e43bb89c60cbc2b59175238209fc2a59315173a397419c9157260a0eea5cec56b065e09fc98f865d0c9a0b9465b903d06720cfc9198b9c996f4c7c98a917522d6138c390912f196e13ec003920582ca06f28e0c2e504e93e8e4cc898b12ee3e8c4c9515792fe118c4d04e1988d611bc4be4b9da2ea45ac2719157240a38648e092890db24aec41e8b9d12554a268fe860f13aa0a0c4b651c1924644c495d4e199c324aec89893052015455e38d850a9c33248c982892a9b4701bc1948763064e0b946d185a31c3209d472e8295051a0f04883d0dd0c36199c0d88568893f291424f89f993f2089411488fa893f45ac24f86a31032205c54c8a7d20fe441c4b98af51289441e3518819158a470415b846312c9437600381dd1d3d38666d1806f065212843b180dd05ca09d470c80070c36437402283c125120ac286ecda300de0ca43b1856b094203742a585a10b460b9413a8e19000e186c015804706a640f40d281bd02d648ac8698269087e033c6e587658eca250a70cc4fb1d3e0694023833f13c9368e03783290ec6152c1728da31c320ce488e4e19a2ea45ac27182e5065e15ac2e29233000e074413a827f1cba4c5498f83c1067e199c30086d910762a6483f846f13224c144cc4da3a2ea01bc2a5916b09c60b94197856b1b460ce419d85bb2276386413a4da39b4601bc19487632466142a74fc3e707ea199a6d1d17500de0ca425087630a9645ac06e84e3065e15ac27d80071b460ce419d85bb008e058489d81cd035e386613f903d225e4c526d1d17500de0ca48b5800905ca0cbc2b585c503a209d413f9015262a4c7c6d18cb726420f0481e4da383a215ac0b281bd0c02193c53f82170426065c94680bf0a7532de98f931522ea45ac955849f14fe312e307930a90bf217c36c898513a6269c6d1883c907326fc4d2882588aa265240ac6ff18b919c68b5931f0cde19c436c91070d264c144e34671907a20ec61a8a9923aa475a1ddd16b22ad0d3e4969047124901be03781e507760b9433a8d9d065e3564451834f1cbe14142b58815107220b443386b1104a002c6258811166612cc3384c4b8016175435880590ad616642d988870c52203c30186ef1d323862412c56b0b5616dc2cf86ff1022207444386ef0bb20d5c34c860118950d3e993916b1ab2228c271832f0ad611fc3cc88390016209430285d51d3e4bd465b85a50b4e0d3c3f18ac5103a203c21288311006224c86e4e9f914620942b585990b663a7c443904d208d4c9e8b58d5909c6167c451856b104a221c992c693208d4c8e35a912ea6431c6c8b9860114fe085c19181511b954c7e4e7930513c544be9098819158a1514897531d883e351a98dc66f0db14c6630f870725114c564ef93051395217e6978a7e80df01bc0f283bb05ca15ac6ce84e31ab2228c4138815110e217c0799315104a183c95bc6b514fd217e00b8019042e087c109884280df07941dd856b0a96217c2d085a31b2e228c0374765934e24a4486898511de007e10d801f013e1d92037c32f104e2054408880f01e608d42a287e300dd217e2a581e505ca41c407292b710bd332e5be860519954c5e1f883f50ad1217e1978d9d09c6217a95bd2b7262b13f402c9286869f16642d2834ea627016402d805724454c464ed860513c54c3e8068940a61b1c6c298530b92da0adc49f530985063422983d2771a5e1a8c40c881f153229043588d090aaa27428c6c93d12d60adc8c65303856e4b9e2ec896a87771a1c1dd485f904e20440058da110490eee0f282e507760f1c88e43bb83ca0b941dd88a30a96)) (q (ReplayFast.packedGroup 6 0x1e52663c52b0641324e190831d02a209b2637c9a71a5e269c48e89650d46324c40c4b95887201ba57ec0e525e9217e81e827490b316642d283528ce316ac2db83528a9b241c4bf889313750d0e81e827883cb079433a8342893f23fc4c890bd12c50d0e1a182e503ca397c0378493078e1534270811104ee4b8a1a1c3430cea07921a1c34303ca01bc1e382e50a96127c2a6835109c22164637454d8cf2079224fc54b0686079403784e3078e1294197856b097e0d4c2d2803722d640fc922883a868701bc0f285ab078e16dc6694295930611bc4ca41e580de0794261834313c907961a189e50686138c03784a5065e15ac27e916b052a079487e8afd006e11644d28da1134107961a181e5067a35f424f925c852b01bc1e384c5008e147428f81e51a920d0c252832f0ad607343338601052a127c27e916b231e138c92580370db220ec54c8ac0893f01bc24982e504f90a560f28d4900de147c28e83c7098a011c0e686670c3613f48b5918f0686138c252854d067a06bc14a924b093e20a45ca429580de0f1c262804703ca35240e6851f0a3a199c2a681af0b5e0cf430d860109fa45ac8c784e30ad63f7414a885f23e10d0e037927d03cb01bc17281e502bf124c13e406f80de0ca40af8675068612621c0d0f912550d0e037815f00120b9433883431cbe0e04663833b25c5331e9008cc70086334e33c83528703397c1c043438ce2334c037815f0686018402e8f9f0a15293e8cb8a4f13b53e7e33c832900123e7c8de84a1198e03fc352853a9f3f19e419e856b0b3248748ee84e3207e20f45cc929a868735241a18c6f8ad60cbc637910f1f3e16948b04f9f865e47a2637c33d22b50d0e6a48343067615ac4ae919712be253c4ac894b18de254a6a4c4fb09fe001a338c67100de334c0af82e51a9219e47cf90dd065e15ac22885a519aa47ca87cc9871332243c4e6828b11e1437619e84509a9319c40378329094203743b18cd302be0b946a485050e06001c73790410cf23c0c7cfc5bd08a13c0e7ee81610b860ce47d14d498ce201bc194876319a6057c1728f03239e3522527c9871332273452789c29a93138c197856b000e0fd46a485bd0b66169c7cf4d499a92092c106816f1d0f16942284d49864e0cbc2b5803f18f2352491785b122f1352663c916b065e15ac81f883d107630d45cc8a99246235248cb91c7188535262b58b9924323a1c6a490af88d2264a848c995134a3e6622d88ec8ce301bc194876309f6001c172815f1cbe128406e8cd30ce219e4194876309f6001c72f916b09420374271832f0ad6152c8de867b197a3e6481f92ed18f2197281fd10d26353e668d989e2997b465c41e883b186a2a6429f89cd1392248c984896a8ce3138c197856b0e323f747cc85a704c2073c65e86709f333f748b5832f0ad63e644f18cc30fc620c47fdccd523a93e6633c8fdd237a465c38c916b09c60024197856b0cf614ec0b081511f3231f42d2916318f2343413a827f0a7e1f743f18a7d106247545be89da9f333f74197856b0b8619c419c827f1f313f762a683411f4740f47ccd265008d3b060e9832099a701bc1948cd302be16dc2d580091e060d4c0218cc70941334e0af867502be16ac2db8f0306a6011403783290ec63b046698f990b72142c03086a521b93e66669815f0b3e16dc2d5806f06523c0c3b18ec10b720b94197856b0cf6472c8b584e305ce142c030816f1f463e643c54fa3a28620bc41e86d922623e8c307900713793c0e33c815e9d83141440a800699a7057c33a82e502be334c72f916b0b3e44342db85ab09c60cbc2b58679093e1f749504e1988ae116c46f4d0d92fe264423888e899a701bc27f84fb000e057c19484a101ba0b9472f859f0b5616dc271832f0ad6334c2928e1906a60114686867b056209d2686d16b221a1c540e98d0c9c3345ac8868715065e0cfc02381cd1a1b199c30091f922863c0a669c7150b5619e48de853a995b11644ad487d848e470c594415f82be01bc1948498909b40fc29943bb8bb2255211cc26f041d057e037832706520024172832f0776057c2508763109a1b4c33f854b0d0246fc65682390a0a1bf4372887d19a615a40b590e722d9334e8a385c1158645b211cc32f0ec612848df8cad09c643f42718238995b138c2b586f90e2216842dd91db22ea44ec897895a989709fc8ea4add88d22702522ce191a1a25da24fca7d148a48721c0c33d068611420c6ccd31269057e0af84fd093e01ba0afc06f065212841dd8009198e03fc021876305ca2b740af818d0e3e312c1c0833b0a762792625c71f22b213ec848418d8012331c07f884d09c60cbc0c685c906763fea0c6c56b031a1c7493f418d89f6001c8c781cf1895057e172806f07760ca456e84a10012331c07f80410ec621344f784e3065e15ac656818d0b4216ec8ba895f02be256c7ee92bf2645063619782e500de0eec1948763094200244268cc701fe2b74656804100860c9c2b58353031a168c7608721239e4372760c4fb000e463c30d8d8b230d0636271832f0ad645d42e2895f12b63f7410b86872556083c106818d23b132b66568ec10ad6256c10b80f3254532b638d84fb0642074c0034c4b8636085c951895a95bb0d0c92f4a45a5821b621ddc3bb0cfe469c1dd867f148a2792556c5d3149f181444d4a458776) (ReplayFast.packedGroup 6 0x633e800112be3424000895aa30b029c00b517d88b22652684c6851a11456e78083dd100a2e645b44d098002456c68491798b6a481a8b6c919043e24ca8a7c91b043e24d2684d17b22ea15ac4ae914f03f625642ea866f1142255c47c8915046a28146f58a7f1032486c54c81231a122f041d88790a2cb08d411f88d6a2b71a148ad516191f208a4497515b8ad600042d785ad12be256c48a929d189a08d447e84631201453e8ba922ca29b40f4849512b842a0834124928ca04f0a3c13a50139462274a7d1c7f90b9d00062a48000996f32dc4f04da1a0361272666c2dd05b20b6c0028afa985b1ac461647c58b5a16bc000856b0f8a1a0c666806f1b423a9a7b3c4971c6f0cb402c4da18a0a0d9c13e80e5092e0cb471b4ccd85b60b6416482dd199a360e91b8a3c999b21646d080071c16211c80990050d96207492091a510cd2bee15982db05ba0dba42ccf672255210e27e91588f8b16bc000856b094a1a0c34288591dda210c383878315f60acc16c8691176636844fd8ccd12e2250c3588b370f8a20ba666c6a30d62206454c8b3712da23ec813893090873bb442187830592057c753484395f60acc16c82dd1085320e2828fc690873174778827b1086124c7e3800695f709dc2498ea690b3011463784fd0e0a3a9c3768c5d05660b6416e861d17ea0dbe0038842852b187433340018cfa00020f2c4e3208d000642c917522d600044f089e303ca1a1449641e593ae277430191e711a215ac0f28a990ff22f046849309199a03f41d587470ee628c45208b99103e2014351863d046a070a0f2c56b0fd6200c40c85530c761a8c1b78235131216d4488418b95f61b6a000c685000216d442c866f22d645d42b5829503160acc36d883d10762e6455d8a9903ca47ea522c34f0b9d07968ba81e5148a28f424e849901ba038c023839f073a016442941e58d46056c3418d830462320c24e84a503ca49a2641c271035e07548d04295a2d645d4271931b107a2e6464186830529320e4e9898513b230a44d34295a2d6138c98d883d173219bc14a914f257642840574a45a0362912602c49d093203741cf80468317062c4e9885913b2277c337916b22ea15ac13a827f190634220c5c18b000216d4341827d01ba011c0718ae7180a01641cf8499148b3bb45224c05980a207402d923c980b0e7c24c8eed22b1171e5df89da831700042da88590ad609f407280e304ea09fc1478fa3031600648d4866f22d645d4602816525860e8424c84a50b8e1b127d1c66f22d645d42b591a9180a3be4106824d015930169558c4d1032205c54c8a7d0db6342498745c7905e2e6497c434f894a0e4c24c40018ad6216400084e322ea45ac98d883b1532171c1a789d913be3354684434fa63620f45cc866f14fe444c1a7823514622422000c56b10b2171c74a80008b8f19bc8b59175180a456a000c0010ad621640ae866f22d645d40d485c722b609d22e3cc0504e9000642c85c700de15ac341914d13be49dc8ad8fa30002039406e9161104d3e8e022804104fa3e8c0729143225d456e159923aa29b171c8b5917500de15ac8ad866f180a00048b2914c8003000413b516581ca037402c9161808e0e7c24c8eed13c9456e2b5917522d619bc60285c700de0114020915b1f4609d4909827f103e290491891750ad64c1a8add17522d619bc602914d84fa03940b79143108e001c7ad9005001608544428e0aa287284c02d4c058566301436d82c3236944be002901290a7001c4294eed898249ba42cc8590b5a47c242cc68510b135f61628ec090b32164271916b0b5a16bc8ba856b0d0635f489788171dda4bda897d2cf0d46428411a891aa1c3392c8bf41c78e961dbc0e348598d0621627b3c3a100b53c0e1d080069ca709fc6134c6f808a3d9a42cc85913c930166979213102e2aec53e8c04910f1e0c13a485990b245ac2d685af0ad631bc9868415093a037444380469b4f36e40234d579aae09d2637c5ad0b5e1a146374da3a5ba4842637d175243a35f42b592fb2425301672986db23fa3a844608d8513a92ece4ea890f13be25cc4a2823b204d2e560d482b090b31304262804722d616b42d7856b10b2221e342871b22ea217c15982c5058e0b0c8fd917d1a4e1a8c40b8a7d14c618046dc840f21c1210e4218887104e49c440748598b5e45d42b5885913aa243c4ef89e312e6183c5d948598ad616bc2d68685094a45ac8ba8c6f10b220bc41e86c504fe2e5413a4859a2ea2aec42c921313a60d5c4c24b9585662e5242cd17517322aec909885913c12e565ca892d166e25d25cad289183121665b489d280df00dc5ca806f078e10e442c4b9d905e46144184b9580de30146d14733800e038c25146719d161cca172d10317390aae22c899083cb2f0414a403783ca19d401b41e5972a01bc9318037972a152c0f282e51b4600dc72f8f46806f00dc037854b094a15ac94c895c806f2e5403783c70a960d4c6d185bd0ce20d448de82ab1b4e079425282e5065e15ac7a384a3098a038c886862507ee001c01b8e6f1e0500de8b58037248a19bc6f98de89b472e5492f82e500de0f1c5ca854b1b4544767e98cb2a21f187c3795107a62a43fe4b88283125143f64a690f9929e437622d88da891b12340b74fdd805645927cfcaed12ed368607989d30d36250a669c8051732))) (q (q (ReplayFast.packedGroup 6 0x26844e686af0c1222f4287856b08fe43648ecc83b107e2a645fe84592529436612f802502a2034427189a10ad62b9415990d90d4611649408991015212fc299840b2586387454650d98d5e22f4287847f0557206440f8a9917fa0aac21292949dc7061400081e5239e47226c8c46711d10616287871f03ca00048e485bf0b8245d42b5847f030a23044e889d50bbe1abc6c889a308b219bc759883b107e2a645fe86c119ce03f486c4d9193aa274428782ef02e615ac23f84e313463644351930108ce12fc47582170d0e0544012892501a214cc10f840b127e02a454691d9108e2b0c1388ee29b23268c27b84f50d5e177c4608819103e2a645fe86c119ce03f43a5876f0f9e4c042128d9109793b8e0e78151004a034c18d82c522b906160f2800123923b8c4ed8609030a1f0c8b4c6b51d6506160f28ee313b61c7c00091c90b7e17048ba856b09c645a425f81850d46085c343892b046e087c478894502a2009406885330152102c7ad8a8d05963872771c1e522ea15ac357928f0cde3b8a947c6af0ad619bc893844908862f7c2a9528d843e07fa38fc1e50002472438f9109248b491493fc9bd08be268a922d27f248a270a93fc36d137e491622f9126830b207c5208184981311ac4df471f83ca1c7c00091c90b7e17048ba856b24fe4a342718687181215ac92289c9139a25ac49186090d5e08c453f5245884a143c0b9856b08fe49144ed89731256182411892b6a48b0db435788c512de249c11886a314fe20644118abb0c2a2a647888735248a3612946c4bf0ad64a9c220868700fe302494789cd12d64a34491528fa51e276c4b9892b0c124a661188bb0a51f0db44b78927251b08c414182ac981327444e389d5124a25b43578c08a51308c446b527f83ca00048e4930103ca00048e491bb22d300040f291c922d2462293bc4c1082214c28c4c99506da26628b4c459224f26941b689a890370a4c162881b04ed07960f2867f24ed079689381e50b7647c2893c00103ca46244e291690d0e449a8b4c1e522d146268c481e5000217144f089ab22de12fc6e2815124fb119c47951898002079448889e3139e27848ba8975231208ec40c877722de1a1c6fe892ca4ef079489d5169a2d227828e0c5bb1a35357609b8d5c9d6f3adc8e04d418d6a086c6a0526f9e161faa91ec32f179d2dd65ba8b20a3c745245ee51cb883e24d23d6c0070f59411e81e82c5064135068e0842f958a10ba56ec25302b2065a0f2d1e30cfe49bc35a89d322ea15ac0f2926f12b615ac6a085bb23c649bc56e86b513a645d48e5910b208d472e8f18a3d24de1c3c8e588650da60a6c91e4add932e26142618adca4df478c6a085bb24cb19fc68d526384624a3a5c8c6b51721495607b8be2a48b1abc1418b3705721f44853c04f01ee429a919c1db04a61c6c150831ca3c700042b592331396478c4ef523d980a209a91dc4b50bca310a919c0011a8216ec8ab8d410b7646a49198d40a46f1a1c2209159093a21346c4814722b948ce2dd856b1e161fac97c5231958a3fba917c56b1e1948b602d83a2a4373bb429852198e361f5a908c25f02a20c92416c85b096620b28e5c0dd093935066a089d30d6a45d42b5904709c600046a092110b8a472c88552119a82484289ec60f2279484600089cb13be15ac8f1d1e313a5480608c851aa3f71abc4178eb51b0947e616b82d5225d05ee011817aa00b01a403582f689db001480244eb8d5e13ac2768a0d0e5247ce25b82850d8947a64b18459231540761db853e94eb208c39a881915320a1453a86c49e232a6456285e5203a0ecc6214ba7850e3c4201bc56b065e2e9c01b4eb59e263ad286dc3330bca14fa6a0cd4121b61a1c98051df87b20e6286dcd4122ea15ac86d91dea27b1ad48d886d8a1b71a0489e90db23c6233286dd1c108fe2b1454c90db0d0e471286dccbb18162d8c1d985110862436a8f1cf0b2381477e0008d41239f1a1c8dd51b58e3644e60a88a909adb0a4c3694d41800235b42e291750ad61ad489c8909124a271c71f82350ba2176c351881714fa19fc4c991b523be35048e786dc9a83180438888c109c635044de84c3082e45cc36983110a6d350630982350d4620643bb8ac509da350404181eea3bf45d411a86a3102e29f460c91cf8566305c4ab51b5924a242411a89c712da1a8c40b8a7d10321ddc56288c10d6a473c30991b50dba0ae46af8d40a36b184c35188230e6a205c53e88190eee1ad436b91b5023213b417a89bd04fe130c38786d2a39f1ad453f84e32236472e26191c78e1e38ea8e1c12501fe054a8dacd5f1aa544e60008d6d0cfe3f348dd92cf0c1e44e26b6c0011ada27544e6890f201624ac89cc235176135b68da82ef000215ac6b650e1897e38ea6b6d175227243840fd916b22ea183c6b685d91e161fac41d8b690db211244808e3f123935b630788bd120e248c11a8c4d14fe207c40b8a4114fa2da475083dd1ad944e648489252272271a8e0c7eb19b546fe56292a4a1c345d48bf8819158a43845a289c6a36b45d42b59213103e29048da9230869f1fe454c8c0b069e29828dac56b000245d490988191532207c5208cdb1d5b24944b68ead138d46ce5cc8bfd1ca12eb65d6820ea34b0e7c02c519d99ee40628c8c56b25ba4ad27d1cfa31031461e3fc84990726173a684c7fd107d) (ReplayFast.packedGroup 6 0x1dac7534855824a03fc93c476b80020dbc42a89ff089e2b6416982d10ed614c424c8415081e47a23b5ceed098a13042f581d90ed62dc256cc0f30b5a16bc2b58da3103e29044a5894f12ae03cc56c4f1988c6252a227c44f06dd3ab61de84a293ff1a0c1b7485580020dbc382844f8b5a27d21b7c00106de21544ff844f18ae0b6c45f444f8df21bc416d82dd089d27fe1b7800113fe315c756870718ba2152756c36f000227fc8a384fd13be272c78c86870bb21ac44e08ead134d3c664b889df13961764358856b1c5624a24ffc00113fe3a9a756c9971c8b107c7d749ff80020dbc42a89df13960b6c16e912f0ad627fc51e885893ff12947bc485586de256a227cc83225d0dbe000836f10aa13f42278d1b082e447242ac9e5089f00041b78707089e268488484fd21c21936231897e889f00041b787070cfe03cc2b5844f09fa12fc54690e10932365c91b82c901c61bcc30f861d253a3ccc32687ea889f00041b7870701e615ac722844f10aa206435186871a4e2c3c64185070dd1215633f9231248d19361a786010de5113e722800106de15ac22788190d0e1c1c079917f161e215464185070c3e1ffa227c67f12ba00041b78707089e141428387ff00021c1c30f8e12889f19341a7436f889e46ec00089ff1d5a13f4666836f0d02113c079856b1e32171494d84a5238a4b4c6054f19889e4702756c44f13c938fe20f8e9a8dd30b6482b9010889f1a1c1b7c001089e469c1b745cb800e20421b7c5cb13fe1ba42dd836e999b0b64753436f80023a9c15982db05b20b74641800506dd1ba62278d1a8c9f176450d444f8002113c27e80010b96113c4ff8c5d250d113e2b5864f0b76000433f89ff089e18746668ea68c9f000433f89ff0ad6456427e84bf0c9e1ba44e68973125608c4931464f89fa03cc2b586a32556448c32790608dd3207c5208819153200042e580f30ad63ab4917897f13422bb4326c6010dd9172e00087050b961a1c4f245cb80021c144f280010b961ba428385050df21954037870513fe15ac8df8819158a2a643bb864d0b7634bc71f89cd12d6248c3588b37094a38d271fcb45248d193640f8a4110322a64079856b0b8a193471f8ead254215ac95592629c7f207c52091868c9b2b0c13e45cb8002172c34391748b9746742dd800113fe193437c856b089f41840799213102e28a440f8a41103234bc2e589c7139a268449e86b1089d172e0799213102e28a440f8a41103234bc2e580f31e1a484a2e5c9d5125626a44a2890f0aaa38fc2e58f18a54325fc56c89a0a4c703cc351881f148220645628b45230d467689b8000a30f27544c38ad9135127fe000919d230e27fc27e84c324c527fe4ff9186a53b180430f8847000a001c8448aed10393e7e4c98f9f13154a5602f80610c3a0b8c3794b71a4f2001c5b8526399061bb475386450c3e1b4c34082a709323f8c8f4cf030745461e000856b230e498c94a85bb253612948f4895ca3b3320c8ec51e981e62b044178abb25ba47a44b5529b882e448a94acd1b24c700048c384fd233a12fc87084991b2e48da8c3d18713c948d616f86eea30f461c4ae51d98dda3a9c30f82e11e65473e3008a60a33b000438289e500021be48ce895ca37f03cc2b591590b761a1c909519d80021c148c3c68701e615ac8ac85bb242646fc40c513b953244ea8bac70513c944ee4ae911b94862b02722c5bb22b12db60a785368d9b097c19141e585a6141c379418585ba00de003800510b5000600081850cfe44ea000d175000200dc4e581e50b8216fc0c289eb138e27242b586cd11d21a0449182371c891b362b586cd12d6473c8ce892291cf2db47504037830a00dc33f8cb288f311e4470846b11cd11e623c8473131d302648a823711b500de00081e50b8216fc0c280370d9a27fa565c0af129929fe604867f13291b3612f802509861c4c0a88b0d0a6a13ec27f8c0f218e3d6a01bc6cd03ca29fc4ec85d313a619bc00085bf0b8200948ba803722162e42366c1e514fe27642e989d30cde00042df85c1004a06148ba84c3006e2e44750895b09c60acc13a9039082249dc366806f079a47641c440378ad600da53fc1e50cde48d48ba856b230e29fc0f2923524c6061433f8aca94ff25b449282310d6a446c53f5187830a130c0f2866f246a45d42b5867f24c64a544b6892504621ad42e986a314fe20642719186a52b079491a92631597174c565526393a225bc9318926806f20f441f8c3517322ff401b4197835206940cb4acb800207942df85c1004a48d48ba8acb251f3f3480c92b4959718242b58819103e2b145fe8a41006f18ec1fc856b0c1200dc5654ca78c1215043ee8ac514e2200c2a98ca70c7549164b68231124948d63408184a3b30e741cf83689dc70964047814d16c106160c289e303ca277400089cf13ae47248ba856b1dc64764922923522d6177c79786c31ca6257a922c1e5000247240c290d8a3b315ac351920921b31a1c8b74ee383ca06144ee8001139e278c4eb871f90322b1403a418583ca00048e4818513d606140f28001248a4722155c36d137d06160f28001239215ac23f850f030a22f44e489c7139a182435789a10556476475942ab830a00048ba81e50b8216fc8e4871f1342273435789c7139222f4287856b08fe3b8c49190d911d208dc15586a2a1b3)) (q (ReplayFast.packedGroup 6 0x1c64356826304c2009c72f8b2515260b447348303071a102c003924c9ed725544a68e29012e0c144ab8cbb129e1c048cc895719761c04356867b1ed6116c13288daa33338a404b83050d5a19ec12791eb1cbe0acc8cc4e29812e1c54955894d1c523e3413192bb9c32253a95bce19134538a604b92ab129a085c1828955129243e412e826517c2245447c8e2912952f8638a8417152214c40638e01071e0c9c9264b6b8e2a105c29c85310216054c02f805d17c22daa955c0970e2a0c1435652a38432087446e409792ba025c20092a3129a3d8c4a991dd1c8a253a953ce0f14394a8e04b8a550c3e18048ee86ff19061bc45c58401254204bc2518393223620bc41887530ffa4a8c20f8a6113414a8e5308990a54300140038f691d56010c1de80e709390aae4e189bb137a0aac4e2529d9e8e3d2c1c85189a31226425a9c7531b092b065a98d84812f255c4ae8a43158101e603c8101012d4a6e4b0847111b929ce2b98a72a50f26ec4c789c51242241449d85731a8149ce931927309c1498e1e59262a4e704440858324a4c70f0c33545ab8afe241a182c3050cea16aa917c9a112ca42f448051f78ba6248a8c3c92311ea31ec48b50b180123aac2514ed7925a2624488828b11e52c8e195801a8b5716ac4ab487590ea2c8a708cf5b000a041a2d5c3050cee0c1433c91871c2216ac76b895d060a16f47b54ed7a37e255470890f1245e0c142d5856b12b2177c4a7894d12960cc422891f70c023b5a708d22f060a461c2d590b11c22397c38082b30dda498c2de895d12aa46664ac85df11f225248cc8914a4c746fc4aa8601129a25642ef894f2223252c628c69918a138464ae89550ad625642ef8a431292384448a4c4fa24e0db48c489832222313a91bc331179d48c622b8982a2cf459c4e7522f8b5647ae65d895ca3d306dc0b851d993b618244f151c1939218244e751bfa0d626628d3c719063946761e585fe94e702045395191933637ee6fd89aa994f273465389e2a30f19ec182517980ae016c02c8b7087730ee420d4aed97be2bb28bac3311311459e4cd89890662459a801d0030d8132ee65d895ea23b11544df45cb800a172a858c703161d32ee9798958985f27244dd9101134230bc5bd484d909a312200fc8ff126a246c00f88e098931c542db85b90056098c0a880d10a72303c09992c6909b092c2db85b90056054406880d3109a029c26280989583257c560882914fa183c93945ab860a19e44ab83050b5631242db856b1975428e537894a9977253465d906b9352115c4c34cbb929644344a691dd1976273c4d092cb228132ee65d894ca0a320bc6734cbb929e0cc465d87dd14e20d5c5b4895e9987183c4d54c67a21a2bb43f58a41158a20fc36d8c670662330a80ed1fd1259400630789889fb744c44e74c49860a19e46244f8f94c22552624c3050dfe1bb430f860119061bc42d585b70ad631248ec82e12146211c84480050d322074408885b06ae0cc47c74c498b5618048ee85b70ad631247ed8956989343c430089791352262c4d092f10bb20cc46244fdba1e245243a88a4115da252a0f2c7ed03c93f0e10d89289f5f126480084a2844f027c1138200860b0c144ad4fa585a20b4c8974f79a28e3a9e6b089a6860b0004182836f1eb23a9a7b2c963122e2d5c46e4f599cca130c37d849907de3cdc3784ea7860a19fc8f54da39346180c4d24bfb8c061e52174c05f05d127fe1ac8bbe8c8b0ecc80e4305860a2572056c24501590c1618289ff06de2fec341800101e615ac322895712b223e45758603129246440e08fa4999b0fbc3144bfba2f20c125c6c3f307de0cb402d4aeb8e122c3a549c7091c5927fe54983048f8b01ec5fd84a3077a1272322d2d1199a255a2dfcbc112b10c164ae800106de16fc18289ff0c8a17042b58b8d1b461f149808cb324ee00947538f6501e61a8c10b865b1e52303c0a8814d251e2bac02381b5032e05648284a45948a1b02753c6f1037642c26d1c64507d20fcc2fa806f1b452e3600083050dd9191625f8a8d254e14d4092864493ff00041b785bf060a1bc437685c11e6e0fa41f985f500de27fa182c30524b91f163e2895695d703cc70592410d952b6696180a91df11f164aa87c51031222e094813301a11f16562807512b10c163e2836f000217d40378305151a191402e812f1eb10c164ae836f0bea01bc3e285bf0b820c14300862900ba222c227849c911717d4037919723ba03cc2b584a5098e1b0420e882f173249fc4458afb0aa50c161b785bf0b82000418286f48cab087c575430b83aa0c6a182c72705a61b9c8358305061619523e2c36f0b7e2b6420587c50bea01bc2e0856b238a2e3424c83eb1b473f0c6594ccd8c0625625c6c0f3094a2b044178b990cb64c046598bbf15f700945c64ad993ca1f161b785f500de017c2df85c1000219143e286f507d20fcc4ffc389004a222a3e2c05f0c8a1c9c373906b060a0c2c32286559fb6222a322c4bf151a113e8ae844086df00041b785ad108600041b7844f0cfa16bc66686550c8a0dbc000844f1906195633e8654889f113c4ad476b8c3e0b44379444f86de16b4000867d0ed60dbc2278001199a16bc4ff86550c8b1f142f4864517ea2bec37949ff80020dbc2278c830cab19543e2476b89fa27d2227c0010ed613f4227476b8002) (ReplayFast.packedGroup 6 0x46244c942e58cf60b929adc5d5137d4d6602180410bf54d5e40a86ff19064d348444bf795123d6c5fb8e0a9e5b205437f8c8321d23cb4365535584fe2f6a9a9cb9f0f0d4d4686980cea69f0a0c59a534d8a0e0b7437842e58cee0b929a4c2190f0d450e47f822d0f0e24d288ec4e9263d43ae40a86ff1906061401b8f2d8a0e1bc26f3c73505ed32866f38b2085cb19d41724b978c0642f25a9cc0321e50b961728b5312362484491892b124a249c2b68fb096a70b945a989a913aa27344ed86990ada465c3018ca10aa92d4e1728b53172e26844b59101083e326c009882f0d623cb27c0c2db05ba172a796c9c70d321d4a5cbc2e516a63cb45cb89a29e5b3e042ef8f2d105e43aa874c2db05ba1b2a7c0d11d1349061616d818496a7264c4c889950d62258c509cf2f143920b63578b5285cb19d443c882d05ca138c6f88a131ffa268c4b28f8113513cf653e8b90942719d443c882d05ca37c42718a1313aa4c744cc4a13a2d64434509934d1325284e9a48a1322860a0c4338b909427263c4b18cdf05062d9c433caf916c50b961728675105a21e49718f471e7a262c4d1899f12ca26844d48cc314be11a41c989790946284c07288669e7b19d441682e51be24d3c33a916b221a3cf49a68f3d21d2450e22a8968a1d321e49a4914321d211428a1c4a50932183c1c98a5ea1d321e433a92e31e8e393c4148a7d1d420acc573914285cb20b497182e52642142a633c13704f90b9633a882d10f24b8c9a382e518ce47b416a827d158643a44d4934f93aa266488f931ca1d343a47fe89a312ca26844808e4f0bb215cc60950e9a2d6443479e90e9269b26f44e3934b8bb23912874d16b21d24d264b5910322023e067c08b90a1d343a44b48905050617642b9911198261b0a874c41f22213cf64c9898f1322337c5b3834f1075319e8868671933627146b489e3096645ac66c8f6c85cb19d44168879269245ac1728670958f262c4c98963132224d466f8977056e15c46334671935227544cc8973128a0adc10c8f3c85cb45ac886867105ca3ff44d18965126e2cdc66182b7158d0b9620f86af221a2d045ee8829107643a42ec82e48ce3262c4c789630ce224d29a4c82d1be14d1e071849d268b1e0c13d4f8195f2393a416d2e3102a1bfc2008b8b190620b42838005006e001c844801519d6115c40e85b71e6120b637f88150de20b740028037000e4224408882d083e3e029a1d12713414ace9598944a31346244cd532d8e0e4d0c6418c571f4a4cb29a1c7070de2320c7d25341834206740d881709feb1fac7fa533f88aa253299ec2df265d334e2b68cd318f54c9e4ad8d459a8a255a969c5b91c51351699392e309fa443427d84ff09c6253c8a4895f0ffe4cf433a894d129e4834969914903ce4cec6a2533d92be253433a920d25a64cf46a2c9590c12351299ec94912ba4b4c58085d11c1e2c2a99dc84b0b6e105c64f9339804e3b92425c7191cd2054413193330b7200ac60780d301a2029c7ad809903a60b2c4254b018e2a16dc20b8b00a66f25ac59a88e8a65307449944cbf8e2e09840ed8c070a1604dc65f4a658cd2299433153359642242a999c26300c54cc6168932f8dfe4cb630f86ee96ff00942de8d150a1604d40958b7e903b0014003881ca65708bc46c53298b72198a993c09712b54c960ea815b1e694c8e0d4854ea107051c29a43e1868e011a1e9c3e107a618fa5c0c41717012b8e2098ae2803f1a6400f43af859e0eba1bcc02506f12f661168bd88eff174c3bf4ad9a1062b62039c6b700e54c8609b90b8a63f1ad49924a158ae228525fdc57917f54c5614b8c26a61308745ab4f3d8d3a3cf2983c69d0ea53ad63578eb4973b2c645ce401f8ae2007a3dcc06d0f714bee0798dc095db1a645764d418d36350232ec6d50cb944ce173913297b316245ec477f8d6a1dfa43ac21910e9206e0e7881a95b3096456c503f8daa40fa8b8d16b22e101ce34a8072a5f303cc5134deb81e637aa624cc491cd1071e03581c6a5e71a642aa521381e6484a978c6b126114bbe1628274a2ff03cc8bf518b81e6462a70ec05d1c390ab607982ac9d8f001c763504981e641225d7c0f3175d3e3638b8f8c9e131a7478452cb8d2a4b2a946c43b25dd490607992409feb1a6c7fa4fb78e363eda635c0f318d50c0634a83009b3303cc6cc4a0b81e6282a8efc0f325192e463498b909527140c5494add83aa2b72453c5ef114d431e12390c69f17105c7c54dd581e6375259ec0f316791a8e07986a2940303cc500422385de088a3b5c7070ed5399627e8e6487530ea48ef49fb83ce27ea6e5c69f1b954bb61f883649f3b1a1c7ce52dd87520e62969c6d522f50b9e36a82e6806b06b401a4f3584be3cd2968c06900d60be2965c4e917214b1e37a820f0c3e187496a52c187d60e3a95fc9c9124e23b44c1828b12153b5e76b89cea557174c44d5287a09a4a1c4de40978cea025a655ccab13154936926857f0aee242a926c9830af223f28f5c7190d594666304841f0aee2bb254bc081043a2a5a888c4e91a8d025e33b80969ed709743564b53856e08645a94e2984ca1ab2111d2a30446235a5f0cb9f18e52dae7078b36812f025c4ae4b258e2a1ab45f08b6a812f255404b8f6b0e3238a41828957129a3d8c65d894f0dda2c9430091109cd31c6413186ac964b)))) (q (q (q (ReplayFast.packedGroup 6 0x9d45cc8bfd04fe15647fe9368994f19d4573827d0cee465c43c9167094a125465386c104a220bc13a870d186a09fc1969369065e37a46229334a2cf19bc24c8275072609fc9b48a5f1a8132868cb89e320163282842cac31c3a4ada627c02504ca041a3c5c6750cee4624886867b20d61e2c27191ff0d5e465c8b3478b8cea19dc8c4906b221a19ec43c86251eba45ac8cb93430cde49a49db82b3056e0a0c50d827d15ce4e3441780e31732313c3c583550ab2115c4c04c4f8cde465c91c9369277a313c4c0478b8cee19d456192f5074242141a9832c8607102c29c830302a21ab42b591970f154ce638c8cef1cd24ce27f0c4110a4a40f40e58fe1008d4e4e8c8934308b64e4c478478ba312009c886878b2232329e9cd93428f1727544ed878b065e329a9e8c5b7032219ac9e7ce0327554e9671393a505d54f364f189cd13b625cc3bf890e9d6f3adc9a153cb8506070443a5391933626ac4ba8947125a23cc54bc283152d300660089a8a30f461c5cb538f800e001436592f100154ac62bc8e98a30f465c3378ca10d5e1b6c41d883f15322ff467391b71a820a0c8c389269a834ac44b64ca193aa27344ed89731942243a57fcaff2722350257fc6b512e634dc57f452f8b7a009471482651dca14bc60752b7a5ea4a16205835d1e064a1275bc41f1a8334dc9c74c9982de0832624d35903c92c5e624801f803e32642d5cb170b5625fa64cd16b19324f346a093cb1d6e4ada9e5c9a1083e4f2a64cc9d713562624496835719314f3630792b6a797268457689c69a83350448c53c999d217da00fc98b132625dc00f89909a832604499897f1a8223f2624cc4909fe4e5a9e3c14f0a7516ae2d589c6a78b1abc36e8af919cd4f0e3f88ac725c64ef441e53c192da23ec48b8d4112614efe88692f30d8a20bc5cc93bd1326337c7cf53bd986a2e645379140a5e726044bc900112fe4bcc1a787eaa7771c542988eed039a199c01a8274a6074c0c68053b99dd60a0c9db47f18fe225829dbc96312da25944b08c5112d53bae3578eeaa76b07740d28274a76706ac0b153b19dda30129d7c1ab0bf91e1e20f8bdd0f021e1c100809f11b94eb64b2891d1342297c4d453ab83ca09d29d4c05d00c23ca413e8275033603745ca53a783ca09ea9d2c1b30cd14e8e6028058a7431b2c7999089006e41dc70588131e1236029cfc5d51995072e0e59046a73b41ac8ff934327324e6e22d9392a7331c64734826302a2303c0cac5c3032a0c8a9cbc26302a2303a5b9c24f16e622cc1075167a63620f441d8b991532459a9cac4a51ed94d760148f5d231245ac88691990ad64d7481e92ef1e064bd29aec04526b948de38c8da8a3334d0c20f91972332271c91b8980a3334d0c3379197189e25fc8cc89c8a397472c49b50cba196173a0c5c6af03154d0e9a189a2a72723ac476836d11d1459e8b391a0a7234c2c98782b706da25aa9c7c66f0db549a633786db107a20ec5cc8a99234249a48b3cb0b24d53d764eb91671eba273a57fc66f15fd4e364a392b3127d4e2e10c81f2a713038c9c3c2d704f94da68cb936913914e164b18999185a246a9c1c7831de13e1e492892d12563e1c4914c99a09a24444a389cf1932086c21787eaa70322f4519537f879617ea9bed01504e94dee02f805d01c6015c39983bd06854de60e8937782ca067a9bac83d173221aa9b9d13b10754dc68ca89e2a69712cc9a5536f8cd619840da81dc8fe325fc4c0900111fa1fc4499428b92c2237447d896b0516245a9b6c999139a261c198878aa2031b1467385d922014d2e803934b12d54d760b19340a6af27344c385711d6d4d2e6218e4f2663176449152e397224c2c36e528788ee2382926c38f071a0f0420e5239a49a274448485911301449e4b489bf13864bc44904f4d89463d3424e50bd92e6276c85e890e9eab138c98f472d8cde1cb441e883f17322ff47aa8ffd9ffa25b224fc49f13292e5e4eb8975172e273a7a0c2d51e8143ae91c8b689ffb274448485d318f52e5e4ee8b9712212fee8fb892683ff08640ff472da6ba2e4498542e585aa0b5c76342ab85aa0b5c544821083cb06b41584155a5c60b940f2898b13460aac38182c926ae1bc433a934d0dde26942828ffd13523ca4314872d26da06d45e08937105e2e645fd890104c2300c191831d02120552155c87903ca267c17290eb0cea26a433b89a113164b8c8038469105e25e43bc9333055644764719309126d43ae0f28677134226ac4d18675224d2d4e0e3817483cb19ec17281e50e2e4b8c87586770cea44348b58b53132626f44e3934b13a92d4e17281e50cee4b8c5a99287015e263c4c888ff133615cc88e528788aa327c9434b53a5c60b940f2845105570b0c125820f26664d9a0f2c67b0cee0b9497182ab0e060b2437881e50dde14143008f2926da19d48cb933108aa26f449088b9137626fc4e1893b18a2215c4be8b5312094cc64c988ad015e246c4c88995133223fc42b8934855719d433b82aaa1d743ac9988c83269a11543d6536d8496231a9b5ccf90a8d334e4b9894519a6243a9b4c9c712d6241c4e6857903821ac43018c8c94631fac5185367987e09f29b2ce0f0d85334e3018cd28557462422a82aaa6c7258c4c8899513361dfc47f53618cde30629afc9c71392273c483857923194d7633786e0a313) (ReplayFast.packedGroup 6 0x1e0e33a801f0b3e159c2b08f2901c619ec3c18278851719d4573828b0cee284600f93131e8e221e1b18a108517007c145867515ce221c6378677094a4c4c9bd80070cf63a1c44d835f22e2293c6178c0b105e30d40b18a9716322d1254bc26102ce073c0cc497d949e30bc8cb827f220220a45ce8a7d12fa0cc44c5898f16f626524bec97912fa2dec4c14887851628f400f9313204e3012145c6750cf6221c1454a5f86c6006a145c28b14be28f402d4a5f80c2017c78184988517007c14585a515ce297a145c6750cf6221c33a867b268e09f406e815715ce19dc00f8499232e488c989832b113621c4354802b25ca303c1454a5f91360d7c989489b8ace15840dc862a90e3169c0b385668fe318ac01f428b85161fc4679484d9ade27123f8ced70c0a4afa145c49f051631e43f88a47137e267c48291e513751fc663c8ed7257e1ad49178e0d0fe1212e1278c7e8fe324d449d8933113624f23c5c6b51a990c0e2b38f290ac10b9602e862a82ab0fbc1f58560812f158c1f98566803f055400f870109fa397c04b8e1705b60b7433a88790cf619dc5c582711e5a320c1418bf70b96211c18182190a5e176443884ec84e3007c33b867b0cea055427e80971cbe1c0437682d905b6385c3c582e508160fbc29885390bea128c77680e521a609c48e18c4f03c643b2364c2830d910b9616c90f105ba0b6c7ad800505ca313c181478b803e19dc33a815509fa1c043768601012e397c3c583ef0932128c26080e506a62e32364d1970d92304c9b4478b85ba0b6c40e8185000e172c00288471e66422400585df18a11c3649a8cab2709193e111932a86070b7416d82b31b0206148748bf71e66422454b881285cb0b7416d82b31b0243a45fb8007000a3ccc27693cb0015007e34f8879003e3512133c5bd04ca3caa0cac0e3026609f200fc6770cf619d40aa82670e32065417284fb09fe007c99d91891d8e3f84977903d098214ec0a89392803f19dc33d8675003e0b147639089006e212c70c401f8cee19ec33a8303193e212c00f4303a73a4622172c267032a055438c86770cf619d41728cef1f1a49dc42f82c7058a0c0c76342e584ce065433b867b0cea0554172802b162e19dc13381950cf619d4172936d0b5644348c491190d5e4662172c267221a19dc33a80af193e0b94159916b1d6e3d72172c15504ce02bc33a86770cf6327c8358261032a09f457380e301ba4e64172903d008e07548d342e589824d7424c419582aa1c64161824b15ae0834172819509f613fc961419584960b0c0aa871915fa06540a8927706cf40f418f42e5836209f41918151187d065612582c302aa1c6433b867b04fa2bf44048e6902a221340ca80d284cf19dc33d867502aa0b9438a836709f613fc327870d0b6e105c3568ee5274a1e2c13380c702be37d23c5c5b7274a4f42386c64f06ce138c88686770cf619d438685ab26da4dc435793c28e1b193c0aa836709fe13ec17287150cee19ec33a85b90a5e00a49d081d10e1a4e9486a8e27082a066c9d793288e1b07442dc86770cf619d49d48b971c064ca2327c15506ce13ec17287150c9e16dc20b86ad209e3b92327c15506ce13ec27f870d09c6487433a86770b5646fc8b5910d10f2193c4c98db319be49bc7cf464f8b5644343c5864f227a26023c5c9a108ae25fa386caff0f150d9e17286770cf621e433a815522d61c341b38a5f0b564db48ca918d0fe22b1c9e0833105064c1252fc36702aa19dc172870d0cea1c54886867b10f216e42978029237e329c1599391198612942628eed14be075c59286010cc606ac0f2819b04f6038c86a4cc38a5e1c5424e91c30a69329e29785b90e2a19ec33a827d01c603748e18b972742103c29c4b9783a24ea49d5866296e740044c04b258bb24ee252fd1b71fb63baa1b3c2e502aa19dc386921d02aa0b9433b870d06ce2dcc33a85ab081e1c5429884a5237e45ac43c8a5f12c60a0c9df4a5f8b56193c97947999352115c4cc470d8b6e2c921b3c67510f219dc886815527122dcc3cc82d515ce09f4172871506ce1c348e18c3f0a7214d410a8415092a0d4c19680188e1b0d9c5b986770cea21e4886815527121e6416a8ae705ca1c5412886ad0e1a083479493bb237a0cb41c9921d0cee16ac33a916b10f22e5c979864f1326258c6d98cdf14bd193e2d5910d277a20bc6508a6f0fba29c4653864f12d9329e2ab855506ae330a650c45713412e5e4ea935713311e660038f330b963d6c36590771512001442384ed0f3208542b9822d0bb20acc6088d8496e705549c482e50e2a19dc2dc8aff0a5e2c943c5840f16e603948e1853709823bb41a981d7171a19a25b9c49d09463bb40eb8b1295fb09f461f820e8f173d6c5b9452f8e2a4b4a172d10d0cee19ec43c867502aa46243c582e509c613ec27f8ec7172e2bfc2978afd1bf52e5e8cb916b19422e5c98d883b1532475450d8d41236d2bfe1278f4085cb19d433b9189221a21e48b582e515fa35a44ee8975139e4a9c4f14afda71a45ac8869343083e2bfa172c6250f1619d488686770cf605549c48ca705660b541729285230e055433a867705ca102c2de8afd093a128c89a8de987d60e1a653c1550cea4e2433b86250f16462413e8ae7210a21e433b8675172e19bc650919722d644348b38ca7094a0d54360882f1062)) (q (ReplayFast.packedGroup 6 0xb1438c88770b32465c2d285a7005615ac271912b0d524e5c63c849f064606fc6659190971b0b1454bc32d092e0e7c1a14877803e00fc3c18b2324462b9c181801b0a160d7c13a801f15ce00fc09c8e6918fa19ec8b584e304fe0a3c33b916302c631e48c89091152e0e045d491d4909f25cc15b89448273007c01f81391632167c33d87830cea2c8c4278ae715f9213e2cf87831646001c285861b14221c5433b93cf0cc51e0e1f883f50ac104e633a8138851727744e78583131104e65c6803f09fe007c14585a50b32169c2b5867b0272138c91187830aba213c35482d50419213e8b58c79194e213c8ea91b710ee249c4968913122e23d415b877e90ef329c8b5884f23aa46dc8cb8a1b12c625d443b865c8f070a2c00f85990bea01bc09c803f0f062b9c7b3827c8f072c5c3c14b9d8d8a177c8db428b85162e3601f91d1003e04e401f92231633038c633428b8cee0a2a58ac4ff1a922b1e0028afc8517007c09c803f09fe2c8c181922315ce006c1af828b158e4b9474e9162958f45ac01f84e318f2213c7fd8ca6942306d40d88562909f20bc4148c3514fa19744cd89dd139e1d744c4428b807e007c27f813924462c8c181867b02ce3fcc573801b06be4df465541398cea007c33d803f07e20fd46a1856109f6018402f85f500de221c42793831b0500fe145801f027200fc2cf87150c32103c3348661034e486a43bd197107632f454c8331161625823f8c0c7004d127e4ca88ed08e2260a01fc01f051604e40308675093e1fc42cc85f500de221c98980e515ce128c16183ef007d1fc600f81550932128c26080e500b60d8c196856107d21e1c33b83528f0f39a438c838f19de009a24fc01f027219ec33a849f0b3217d403788872626007c2d285990b4e15ac33a869f01ca2b9c51e84a3056612941c98b8d0f0e47fc3f886951acd1fc68cb916b279a1b044178829186a29f43f84787a32e45ac63786c1106220a45fe8a7d0f0e2c544ba47878db61a549d6449f851619d400f81390cf6018402f809702aa126425184a509823bb4072805b06c60cb42b083e9093e1e1c0f186770bea43b23c3c4a502d202cc3c3418d831a262a3c3c16918f20cbc8b588790cee0d4c1c78c4f14223004141896312ea259449892a30f0d127e2b08601065e45ac34f827f10f219dc8cb8353071e284424f8c6f0d8a20bc4188c3517fa2b1c43b8b1593ba244463d89ce90ef30d45638779173a1d4c34a887712012b1e4b58d0f0a7d28468cb916b004a3004362882f186a1de42a3870da66e264236bceed093104e600f828b0dae1c542cf8b9715fa2b1c9d884c10e1a40f40ec8b19000e0b1c58a81388e1b0a2c00f86d70b3e2e5c57e8a1116321ccc3f4832b1f161c3258cc59f00ba2c8c13a470d9422007c36b859f05162e5c56384a50cea19ec2b083030ace180430d80e304ee21e415982d702da31e42978c0127223bac38682832535284600f86d70b3e0a2c5cb8ac7094a2bf49d886750cf61c5413f81a5006a198c300861b000e1ccc071832b04fa159c15982d702da31e42978c011dd64e423f8c6db168a330a36bc28b0cea007c50885990bea169c33d8b9702c24c4c36b93b1008a1d94147922301c645343f846d78dae28423f8cb972626169c2cc867b02c219d42fa84a3093a0cac77687f120ca09e236bc6d7003e19ec2d285a700560a2c35286a920122c6413d880926a2470a653c9e3194e251236bc01f0b4a0a2c33a867b0efa106c13f8599232e169c2b5916b0d3e1a943548fab2012129458c8c790dad2c6658c827d041a4b940718a8896332c5c16a812910f528461458675003e226c33d8b9700362b1c195835f094a1304776873300ba2c8c58c86770bea284438c8765207a416c0b04a11851619d42628275003e158c300867b0d3e09fc5ca8cab1422085410682511fd532ae0da93a9033209940144b198cf645ac34f81b102d6059c63c8677232e17d40b08b19035e1d9413f86d7942232ac362882f105230d453e8cc30a7e1b5c9b18331131218144c146d798f2487436b865c998735944e74cab93c629ac653c973056e4f32508cb19232e31e48b5849f18de2844987922f191a107c18b84571bc623f2637d0bd20592846508892d194e248a508ca11194e27744ba8c6f1221329e35786db1076490c54c8c90942325ac4e7893d0d5e2842637c5df1c492e5e0728b9714792c962af86648efb010c3be4a119d161b6a145c01f1422167c145861902aa158425183631d990a2e50886750516007c2cf8b23058e2c92338cc790ce1138627081111de130163aa8900973b452c20f8605245d2e3669d936294232e34030828b003e2e741618a1107de055401fc3eb007d28465c6801f0cea12642518c6f01ba0394023805b14220d045fac36306592e765c686750cf619dc50880e5268a28f25cbcead17e92e36145801f171a0b1c1629222971b007c74386750516007c5918b258cf64d1a591c303116620ac2b14b17837618aa52fc6b514bd2bfe30286b50ba6297e2e78d0918311e0e0db856885170a2c573801f0b3e1e0c30c8a5f0ac11e0e3c1871715ce007c2cf8afd158e4dec181800706be074c30d8a648f0719d4573801f0b3e2bf4563878306561ccc251861b01ba158c27081b107960f0c3324afd8032006c2b34ac7893212740718b230605) (ReplayFast.packedGroup 6 0x25428385c90cf219fc62590cb065e4a3483880db00f643541bc8882a1ab465c74590d52212160451c8a00a1ab085c6978d2705a2083a865cc4b0cf242f609c8882989717245d586791896220a7d5c0591ea30d7c1964c4b812a14142e48679088227bc0488f4918960b7c95c816b02ca00642e0832b070d312e7a4867f23ba465c2fa91a50746011c1958387071215ac01281610b8245fc7458569103206c45628a99035e312c7d54e37870e0e2401285c0997b249c2c0892297570cec02c40958a0e141404a885f9a86492204ac687217a0b6c42f82db012a09f218ac9271a1624aa09cc08b0881025616d90bd0b920d143778679027219fc5d58507092e039471b8345079a0fe402189ed232e3d44220809524fe09d413f830f062a3d047458cbd1e590c561878315181d42f633c867f05b61c9c37741398cfe0b6c2e486790dde1c9c09c8a9786760d7c54b4ecd8b5206625d5c67f0be9210e122820e8b93210c76684bf09320e4c33f85c90cf22eac865898513a6277c4d390bd20d62762865cecd10862eac90390858e1239ca5d5c8431d9a12fc24c83930cfe172433c8bab130a274c4ef89a7217a2764842895aa17b1ac430185d5219630a25d5d20710863b348428687175533365128ccca10b2a3407184bf09321c148428415081e0e8c78182db221d421625f9122975742142e492f71756260c4b089192163406484eca9b25e12eae33c88431d9a12fc546849901c602f4842850f0b92109423f8baa817b418416c83ef22a63ca41068ac3042a09bc05e844097571ac44f892f70af61a8c40c881f10462a643bb8a410e6a46849358a1b166e0a0c97885dd25a22eac8c950858cfe46a2835c67926592fde16c8bf6a0b7075c0ac81a09de303945cb90b109460f8c33281a51de12fde0fd906104fa187c30e80e317ed413e38386f09a071ddc4ae8d031fc1401e2b7857b12fd340e2ec8d02a003075c0d081ab0cc93cb64e6892b224a243a76bc0e11e9917262e488431dae3b3425f8a8d09323cb43788f610dea1c143108855077214ca7fec58d12fd383602f8e0c9e5b12640aa8f2c9ff7160c4e54feb93b616044e64f6783aa0c6c0bf81ae9e5b12740978b228b931a0c2e4478f93b6243c5c289728b93210c33c85c90c2e3d9a2e4c67924ae19e42e4856b10863b5c24c849d0726365c766867f1fd63cb4384878f0c0218842ad92a11f1e20644ad86a31b961a1c84e89f09f1f47743fc8f8f13b63b744e6478f893a126437a812f05c605a43c7887a9fd7127402e844e9e5b31bc378812f000a3cb27f0c94912aa23e45ec89149c63188c7184fab9b0e3e7e3aa890e9f032a644ae8a1b12913d9e89b86ec910f221c0034f5d85b6057a796cf0324410d0e26384c909260d0c3934f2b930a272c4ef890d1d8e302c2c58c129daf210c7668b190cf212fc5468a3d01c6216440e908908c644ba766c67922b13b1e4e585d913bd340e4e691b71a053ade2c3858911f93ab614182ac9d3b059c34648438cf2210a745c9d91392249c892890a9d0f0d7c1c34e259f5e0e8c7a68043160d38660b385649c2f2d5448c4e0d8dea04bc7a684a31bf70cac2b04df78c2e29525aac28316a935be480845d11f9359e7b48f03245935966fb924c9a8b0b7c37a4d438a0a141c0034d4185064e2a684c9d124722fcc4844cf384320a0c5e892f099bf46dc9b44cd3800a001c00a4b5596aa004a665c005000e002a65ec6b10c06322a655c5851665329e8cb89d513b6334c4e64c6f8a0a2b3a633c7030a0e38b2627c78302aa128a5d4c36506052e360b4824f0e1b3c7c63f46f7922a25344a4892f1e12236a355c15506560c0a270c5a702d2093c7f98567105631fa083c03f020e0e06071818585ba09f2083c03f003e041c2cf86ff102a320c30b901e820f00fc0c2810705b22b9c0c28b8d1752061601f801f0e060b2470b90411cbe14148f64107807e13842828c4f007e1384059801f18ce16942d3802b0b3215ac282818518de0b6c82086f70d5619ec083883907021c344c7928712ed1c3638691b7168a1f8c4189007224d1c36685882f186a1de45a2870d124531be00387ad006e1b2c2e5881d09da002c20185d30eba37945f94c67807e13842828ba9189f001416d8ae6978f0b6c8204ba9830a114401f84e10a0a007c563800715f92b1e311805906be1582270c18509c22b1c5c6c01f0b4a061422844e1803e00fc58c80e5147a00142518621073a21b42704b1985b63d82563c03f158e007a58ac3c308392b1e57e897d16463d84003497d8c420d8c2b04185807e007c38084fd1cbe1bb4567867505b618040c290e91e66001c002800b0baa25f42d385990b4a13b47c0881d18f637943ae497d807e397c00f84fd0e022b3c16d8877800e2b1a3b2c16b0ac9127e5cf81fe82732b9c02c403f82722c6401f4139803e00fc24f859f0f0604e438b850b0f062c5430d81d3163a341429290468d531abc5e386d886a70f1c1a9449f807e2c6433a801f10ee16642fa806f0b4a169c09c803f093e1aa498980e522e245ac28591d112fa4c5c849816c8d53221c285449f803e21dc2d385990cf605842fa8139007e13ec91182c50eca127c5739312893f3bb409c801f007e13ec91188770b3217d40378009171a157419584a101ba011c1e685250272007c01f84fb2446))) (q (q (ReplayFast.packedGroup 6 0x2c483880db0cfe0e7403d8d5913de19e430f8e0502c2220a0d7c5a106dd05861a28047039a0d240658379070a0e0c33285d112b63f8479640b18d061a1c03785050a0e0724002861f047201bc2828507039200141d7901b039a002424986790c3e172421e807d02c202c416f81af06de33ac1c69205004d06be0b58c3a82c307241d78493087a01f404e85050a0e00140048f5d00de19fc154901b039a129433c85c9014e439c2488e3902c24a4443f9109035e1e044fd85d10402250c89288f689230dbc675838d004a0efe42f895a837b05ac0de43af8cf242f40e4439d801201bc33f85c901ca228c16d82770746104c1df93190ef9072634385070a0a19e492885c9175619e40e483af18ad0726341806f0c3e08e42e4806f0392124433c84cb0cfe141c1ce895b1f56129430f885f092e0b7c3924497892e220a42fd02f2526484a32bc24d004a4de224bce0515b610f4246c37904d203321cecf5d039301bc30f81c904731c1c70941c980de19e42e4839d06de072411c849712b508e6037867f0552187c2e4867905be1bbc2468c7d017a08e2246c44113de024495c90cb003205941c38161073e195c2468046892f01bc33c836f0cfe1724441844100fe27bc865838d004a340c817881924250e762d08ac68393110416d827d0b92125c7d580590cf219fc16d807f073a125c0e4832c873b24a44e589df1d8e43fc4e986b116c620bc61a8b21121a38741ce41c986aa19e48a382db0cfe141c282885f158640bc69781c890bf0d5442f487b80ce225242fc9f10cf2451c03f82db0cfe09d413f81c910be44242b785d913a9217e93f8aa71b0e248c358803c83931a8c40c881f1482155c0e4472583a24812135c0251dc9078e2c4890a82bf26a4478892b128a08dc5ae410184d60662061c9fb13e224a205ec2df214902568d18fd911ad01be2e48679012a12fc27e8a8d0d0619fc24c85f5017a0cbc1a291530fd201bc02f806108160fac2988533071e1c2407f8153008e1a1c01281e302aa1c944f691971d1641848728ca719be2ebc88340bd812a13f425f8499072619e42e486830cfe465c54684410d0e01fc0808d89017a47748ae8b0700ba051c54985c7025e14cc37a84110c023aac7c7835f1032057c061892913be43fc1cec9fb0079057e95c820f0ab603141c640c393e21a8c2b58567071a00940b640bd8b92025425f84fd0932110454686871b12030c03f83930cf21a0c33f919701c60e7484289ed017a057c4ec89df13a643fc3018a6682bf27c435188191532057c512827f055a0c52061c40b07d6030a1cec4fd151a038c2e484bf08821a1c6c484991632221c1ce83a308160d84061c53301860e221cec4fd16320e74208885f10f5025633c809514d2256a543cb711e9a03848bc4a69812a457a52ec3eb1865171e3f6812f0de90ff612f8cc0869f010c1cf8af0812b1a1c341809482732a1c3514095812a17241b58679084a11fc2e389d91382272c2e9867f13be29744f689d30c060d3c401863b07fa04e425284990726299c13f8ccd188104e63588bc1166620c43fe813914c1297633c89df13b22c6462086010c4244bc071849d094612941c98bc114ba29822e3c0950cf229a426384c9189619e444185c9012a29a426384390cf2132462083811a862a5c2e386289a87188420e885e98970b643788727207a2f6a57dc67911052a5e1f983e91c6d1cce24a87331111225e1fc821f1bd5171e2e48a69094a131c264867913da018420e91970b8e225c61a8abb0d46150494045c793b624ac4a289d50b8e087c73145c7a32e03cc79689d515f6171a534c095093a038c33c867f188212641f791531e9228f42e4885f0c523cdc51286f10e4e0a3c9d14a678d62173c52e91d490bf2c645338cd307110256341809482bf3ccc9c78d80812b19e404a895b0cf202544e58c570cfe277c0af86010c46451c4f6865513a5057e33c89d918ae0b6c4ef8ae702be27b433c89cb13a6180c8a386559e1637ca0afc67918ae0b6c2e486ef104e2a5c39340958a0e141404a885e827333e453492dc812b1a1c33c80950c4627b42e4867f232e17d428385051e521bac09c84a5098e10740af832f00de35947ae91dd21d1057e25289ed0cfe465c0af8883221219545a486a3042e08321a1c55313a904e62e4867f0a0e19e41a18883011604e4197907101b601ec1bc90d4868717245d580950c46172433c8343110611044f78f49219638da1a1c679012a188c4f681b50b92141c2828f290dd61804079827d04ea125c441927f08824ae402c9015065a0d542a98a41103e1a8c8bf82171f2d07264e38f0b13a9025634380950992465c2fa8505098e1074249901b094a141c2e48679068600147ae91dd22020cbc946806f21da0cbc8ee8883221207246a18c4a839303cc0e48167004a474c0cf51019106022c32a8d43814e01f21a1c343075f350c4444343812a132428284c7083a172433c834317560eba876c9ed1dca43a64419109004a3a2c5998f2c875f465c25290e905be1bbc393910910fe0ebc89281651a0d43a64418655a3ba465c079910910fe312c012838907220d542b585a924fe43a432a86a2a1d3206440f8a9914821b042e34c4ba32e349c7458a0b1e590d0e33c82db06861bba04ac5070a0a02543ff86871895432e1958cea9897) (ReplayFast.packedGroup 6 0x188c7ac4491815a06bc27e82db0de10ebe4d4806f251502b603781af0df61c2438286cd075e02b42488a25264e24a2512c06f12ba25644ab928f10322a6496b8d0a892306bc27e8d4503720b7c02e8061092102b60d784fd075e35140dc860105be1b3437d87090e0a0174573827d015a387451289d313be27644b88929121a1ac42ea92b0944b01bc8e28a25134a268c48e89010aea1ac48604a2580de11644c9896313ee265448d927511fd0ebe534895b0d9a29a40d7870513b21bec4ef86b100de265c1d78a2494d31b3403781af0df61c24382850f14d22936526894e94d31b340d786fb0e121c1453489a512ca26a449b89a30aea490440c8a9914492a5e35891d494d31b340d7870500de1bec384850f149b11645244a259a1609fc5124a49933224d44c9896313ee265435885d5044a1a8c23186031032207c6f58a9914821ee41ac8a208d9b01bc0d784fd1632497a283c1450d9912362838c588707187c91a4207870626920d7c2070cee081c037801f149a292424681af14d21bc43768617025e45547a5844f1da529a65268a49040e1bfc246806f003e06bc7a38f4b14d12a1e40480cc94d3017c534835f1da529a67d48f4c8b930cac1b2448d8b92081c0378107003e12340d78acf069f001c1a745c98b92081c037801f091a1b9c5268a5d8b4a2c22526c06f08a10d3e0028f4d1ed200141a783a28b93081c037801f091a06bc37886f50dfe180431085c9000a001c2d28afc949319d41034a3d8bd6199250bc5970ac127c60798a4d13b522ee49b821f1239228e4a0821f124d21b60b4868c908702a442145c9800a17220f1c85f13b2078c4e4485f957e36d448647c5898e27644e485871305131e2638ffb13091db64c2833113951cce4c78a171375172601b87ad000e20742e592ab00151236030806f040e007c31181af1ec206dc02e8107091a410c4368a55232e0b7c2e447258d3a39122e4d1dd229225745218c771ed914164c98963126a26442b79240898f16047fe4497844a25aa24ac2831091124e30f8a48892302b43e28214815b08340568214891b00242b4832b1ed106be0d7806f0a0a141c8f643f79c5e23e20d7c06f035e081c00f87031c35042618e8323207a0a840d68109055d0efe12981cf02ce3b320d7c06f035e187c103801f265e167c7d343af9ef220ba1ced00713020d362c389c6835f01bc103810712b2081c037801f0cee06bc083834c870b343c4b5434d92aa0d342c288f8835f081c33b806f020e06bc4ac43838d3a25020d7c20700de007c083867b035d0dee6f28b64835f252448a89550ba60d3447c81af0a810de60e0890e86df059c7f9434d8b4e38c2103c06f13c906be11681c10fce1db40ba40e78b523862058c9bb0eaa2412037c5c900de02c427e870521c1036e81786a281631a1c05886790b9201bc0d7867f01b60d2419d834501ce1dac3838207069a126425184cb20360764588927906de015a1a6c70722a61fa42068b110cc207642fe420780de1c1c3b5906b05921bcc1a6861d0946038c92740e78b92036c1a2833b016201bc073820722a6187c30e849909962a1a11cc0250195081e57d80db0472132c25280e7251a17241a2833b069202c433c806f035e19fc37a915502ae0de416f820716e20dec1c1802507ee0efc24a90211ace082c45d437985d238941bc42398cf2220c2e480b101b612643f4806f081a018402f83eb01ce0d241978679035e0e3c0128b0912b640bc697929f0d45039e06d80b100de19e407391530c3e187424c84a3172e038c1d740e78b92036c1a2867900de02c40d7906101ce132c80d843b073a0e14830806f0cfe434c05993a71de1039e0588d9d01b702c403780db0472039c383848d0c3a124426584c71c5a2dc2248c06f0c3a1274827812f2541123603787070dd90dbe76b8b7081cf039c57d42e382d24082073c6830b92039c26384cb094a08e406d80b10cf201bc0d7867f05c60dbc5b882e10dea1bc430b865104d60efa1b7c40d07220e1c0128361077d0b8e2e480e7098e132c252823901b602c433c806f035e19fc17186170c3a0efc5b88dd7004a0e4432886f11ebe04a421e80ca85c7172407384a50472036c058867900de06bc33f82e31c1a0efc6eb836f025e113e52e84a286df02c437a42e385c61bd2073c5c9016212740378679035e08e424c844101ce457409786f10dea194430b8f4e847302c4037868304721c1c73942398cf2220c05886790b9201bc0d7836f0472038c16e839d09461bc452e8651070d0dbe5cb80e501ce128a11cc0b100de172433c81af01b60dbc5fb84cb094a19fc1d7840d07220e1c059887f221200941b0837913f601fc11c9247205e10e662386a2875f001c89787331e990e7616e86f486df126424e8a3d01c63c0c07383a30036334c2098c5281cf10346f440db8cf201bc05885c900c2017430f876b01b6132c1b78d4501ce00243e28f4d22ba0e16441837982ae1232073c6830cf2172403781af0c3e036c02e80b106de3da426580e714ba1584252876b0cfe0efc6eb888286df01bc058861f05b61bd211cc92913be3b1c4b889fb16a9036e058806f0c3e017424e86f505b6113a058c68701b610e405841c98ade49fa0cdc16702c300940cd40db80de141428381c9000a187c11c806f0a0a141c0e480050b92)) (q (ReplayFast.packedGroup 6 0x142e99283e08a132b5450182cd105503261af833d07150066012825f15ce076c83a8f351512051400c81ab0352222c7b34019804a005c0ed825f20ea3cd42848145165a2b9c02381630a1600641af833d0716194428383250266043406446518ca23b42285c25f010e299a284c043008a104c0b183470bee2c941c544078672001c1ae840680e3097c0128070802f079c43c8017004a097c0678093161a2792105c509006e142a0fbc14b16c102ee80989d8814b2b74023401784be07dc054820b011e02ec57e8017081610447ad82cb15e1005e00b81f70d0e1a0457e85bd0b7616d40528a691fa60b3c2808ad895fb1a1c66e8016957f0d741c4420b8d0e005c2de825f194a2d820fbc687002e16f412f802503ee32946074001806e00020fbc0170b7a16d42dd80a504be00940998145026a2d840478af1008a07dc1be820b13ca22047e98a69a31247241f2c45914f1082e09a915083ef04cc57885bd00ee0ce41c4841113c902ce210841f1339005e12f8017028a2d8405280a9004a07dc9a04017814a097c01280b316c22afc0a8814b0cf6082c7ad835d07ca005c1c880a726820564023834513c9082e55f80a504be00940e7819f02ca29a2059c0a504be0094044808f017601dc105838d06ba3d6c0598afb839e4dda105c07706720a8402381d50415029612f80250b522b9c0528f5b06c22afc1c7808907d22b5405940a58b52097c01280a50266051402b8b6106be023c1c7838d07822bc6150830b008d2b9e0b381cf033d2b6e1b08407880e0e2a105cac7033e0c6c1058170958f018402e81cf033e22cc18d4abf84be00945b0838f071a052c1e082a118ea011a534c17100c201745344a79a68626aa534c369001202ca533c0a5028a335a526c3e907ea14e2522c60313ad096e12d8a37807e257a12dc25b125a266c127894704ca23cc040826112ea26e433a89e31ff20a0c256938a944b0a0c15b872f1b0925f614182ef03ce29e496f803712a1225e34a822f056e28dc5cf8d848edb0e0401b922b0cfe278c4a289db232e27347f5860512fa25cc3b68037223e26a425f846711e205443438533112e24aa4bec2b7174a49021c0c38112fa40aa2acc3550ab125f61c088278d0619f48e2478b822e07f21c0c4e3006e48ac1c089e113be276435a8b7d107a19fc75389968703138c01b922b0702278c4ed89cd1fd61db21c0c67f0cb619fc271803724560e0460e91ba8edb2df42e98b7889fb174c5d744938d06196a246ca6912690ebe3c58b7c870300dc8b7434f8d6a44a20d7c99b22ea273a037c76d132d00de1a78037035e13f4380806f003e31bc3668107075e0e021a7c037035e13f4380806f003e31bc366810718ce0d3a1c0c1af006e397c037810709fa1c0400f86cd1c0e0e0401b867700de00dc08381af09fa1c04376801f1bee18044ac85d51292128c1c98a670cf60a0c48a4381806e01bc08382218cea2572056c1a7035a0c82050c40b063100de05080ad006e088464189d885d33a6c7384221806e01bc4cb80ad014218c417489df18de451c4d3822113a50ba663781af09fa3d62050c03700de265c0d7870513b21bec4ef89a70142274c8a382218c06107c35885d50ea61fec4178a44814300dc0d780ad09fa188437a8be9014202b44be81af0e1213f431086f505d200dc41380e5189d02868738037134e0e0401b81af0e1225c44a1890d09fa02b431086f505661bec4ef86b10e0a27642ea806f079e265c4648221083e2f747b68781097612e405043818ad6439c01b81af00de265c4d3841f0df6277c358870513b217542ce85a913961db45e740ad806e256c01b80ad070244ba1a7c1af09fa0d3a182ca930ffd00de01b8304875f12343ff4305944a253a01bc0ad006e01bc1d78493269a0c14641865a949317743a14a458d6206bc27e8a44892729340d784fd1586143c03784931ce618c435d92db1491124e03781af0a1e13f49a68a4d24522b0c2498abe95870b643784abf85de18c435d8a4914a20894534c459126d294622c8a051345124e9a68492949329244c54a4da69a01bc6379228875f0ebc4a783af144b01bc92d48598bc639021d7ca25075e0f3c0d787090e0a01bc01b80f30a1e1ac4528898b1346368c4b289a508de15d42ea8a4d044a216449b4a51835e1c2438286bb01e6143c0378459132626544fb8a4910b30b6497e8858949b37ac5028a9b0f7121665738bc1094a2162512c3af006e02b40d784fd0c424184310805f035e1c24382806f0d6228944c5893712ca2694237822512f240ec4d08c6b0862282a512c6b10c4206bc27e86f50566017c384870500de143c23f845908c622b44ca8963126a25dc2ea8225207626445008c6b14163f2c1d987d090c71ee45f9449390322a645e084a51b062162248c57510c50ebe0568381060b01bc9144037860a0ebc24880ad006e45140d784fd098629447324037835e13f424884c31cca01bc01b83e90a6112460d784fd0de2130c7f1430580de06bc37d91c4815b06bc27e80ad09261244182895a89270b7c378430580de06bc27e80ad092612443668305144a2534526876b12b1293635d850f149a187c37981b30cd2105c8504a25815a06bc27e850f0d9a124c35d806f092218c452682d10de1124e248849312b91b3631186ec892706bc27e8e650926) (ReplayFast.packedGroup 6 0x224e5bd8bcd11253cc63788e370ddd3c5e1fa820a9e070c7c19281b303bd3bc628180049ddf0fc409a8004815702ac02b470d82d2168c3864ee9849a426a76dc74b0ede2f8a542c22d1509049e0948127042936ae6d586c0903b20bc789881c9daf116c4d24c918db63bac41d84ad153226cc64889ae9da720bc55d86a29da3108c4d44ecd8dda1bbc62e8ead826e0012753c24715ad3a4e4c1898712fe0db44c04e8f8d2e3a4a741c27b04ea04bc1754b15962a3b92738c46912f1399630488509cbf43d44cf4e4185ba0b6c0024e3787ea1fb41054e33935a38c622a899c9013202413e4e2f8d36485a716c81915323c4482286c496db1c6c5b64e2785a60b440024e25a40e256a70ec35f06760e1a70cc8ed08ce2692709cdcb2355023604680569c23049c2994e0d8d0632ca705c5df1f6911e623c92ae9c0f465c5d74e0588e625326dacdb5135d37fe273898e9bef04d46074df3858e09d20c0c561030215a26f4c2c7000937960998c0e8f47011c26d81d5242105f63d18de5063a073c0be8563012e18aa6f2c12924a62c8a3d1c325063e05f43d185629b6b16044d94da38c0a27620ccc5a303b606626ced03d058e0c826c4c99b095a26e26c3c997095a26d230dc61b0c320012439c8730b7d360e389885d063d36061b08cec9ad30ec45f94d679292255459e88f89acb00dc4ce4d4593be1aa44f04d43935e16144814d0f939a16144874d038e12386a0b0c9910b022652080c161020128e651c86a299df205c53e88190f963ba266fc0250d9532a62108f6c85c725d401b896685bf0b7c17082e30009314e3e488289557097c5554403880612a48014bdf88462bb212bc25723d52cce4c188ed1806242a574c2e100092b0619888de8dc33a0c4ee405b938a118447940598846122a02bc05b00b2015c00246df8dc219b436f4a898bbe32ba51fc5d3132121de2c48b4490b712e42ee8c42903b2164394478d83de07ac07c878c8c2b2ba430a8e8e902703cc7ea481181e6207c5208eee8fab03cc1188d848f5b3cf440b46cb882e16ec1c745cb8aea336a276c1db0b763252109d00319522cca00dc2cf042500565ef879480171c5c3564007856e086456040058faa19e43ea8007000a005442d908908b6204c005867b1c21002e0028007002a006c3ea885b211211543d68457103a214c005845b1026172c10b826304ba09943658d8109da070443b85b1102205d43b38ac50eee2e4a444c43503dd21de3ea8007000a216c84480150036115c40e86771e61214e2db8df8908f02440a680ca901f104462947d5a25e203c00280070b9600547ad908911121164233885b10261a1c6c087d50d46054440c80cb0eee28fa3eac8531c161b2c897908908ce204c003800508b2216c40788470016172c00a8f5b0d4620644118a990e6a1a0c4088877019604ec33f8f33212e287415b86b320ee00dc3ea487780fe3ab476d48538d9644bc84484671026001c002845910b6203c423800b0b96214c12684ed0d46206456286830eaa2042429d12f2112119c4098007000a116442d880f0b9600547ad8a8901a2033c109813b01260acc6c086a310461cd484b8eda901f001c00280151eb6085c40786cb046208f46c08813019e42240499224901f001c0028853101e001c00280151eb642244448467161a204a429c217000e001400a8f5b047e204c06881511111211e8978007000a489c8978cdf10ee44bc00380051112001c002801b002a211c42984170711211e423832f000e00143438d8110a616b42dd881109da08d461587e3103e33ba43bd12f10ee214a665c60f225121de8978007000a006c00a838f082e22222e5c007000a006c00a856b10ee211c2e5912f0ade15ec2ba8cca8b9721dc4238007000a340c005856d0cee172a681cd03103a001c002801b002a15ac68786791e61343e681881d000e001400d856b002a0e3c20b87ad071a0d2490a4d0390ee211c00380050afe203c844845d08ca1eb4297881290ef15ac43b4cef8d4615ac003800500360054502856f0af6332e66585cb103a0e341c78349082e216c23587ac99bf001c002801b002a214c44484170b420e3a66ec11109bd0f061e083c70a6d182e266860a99b3266c25989e28c233ffc2b341538a6214e40858152872f0e5c30885ce99af1c646774a9d953a1a8a669c8b5006e2342660c6b31981333627484e51983251c01b89389823304482844dd80821372653d0231eb5329653e8a5698af315c41d4c97864e38ca641c455126931f64b18c7788aa259263ac99f083e263a637cd69006e2f3a623cdff188d319e13d8275025e389a5f4c2b304ea31621b2c36520e601845f44bcf979e02cc4c54c579532315a62cd0c312bd315e4aa8b6312b9312e6808944988f49b41014c4199b2278a619c9af0bb226da60ec41526dd2fde49c82b712cd2fa630c8aa8979f02cc64b4b1d92e612b44b1429794222c72139c29704e52eae0fd816c974b041c4a94b978bb23e525c6ca1102d92dc60b28f1696bb47bc01e449f95ea0adc24f883c96ab430c36d4b35a61e25bc49381ff12812cb633c899a8bc3178439f4b25946e26e2583c36b24392bf62c285df18212bc63bc8b3513352b767a989b71386129c4cc4ac185062b0256cc5a71719209633c882494d3108c7b64a6782aa0e8a328c1350415)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1acc2108e0f1c111c2e1418f24840f26cc33c8270807f2694527803f13b61c2c412403f950e25bc42a89dd0d5e19e48a5887903ce00fc33b89c916fe2b641034b7f8ef20a0c4ca890b045a07a421a8b9696bb112c36e4a87949e269438c8825904a26fa01fc99512de20bc42a89270506382401f4a4f934a2a1c1288a4e950f21545438b5d042e097446286d713ba2504806896f124e1cbc4ed89a512b2429403989b296bb293c4d24b1384321cba543c9a504c6293e33c899510e248c242ac855146f19d44ed4855806e26cc35986bb10aa269421188390cf619dc8cb89271392226c4b78a1b105e30d410382511fde1ab2103c2070ea5226e1318e6902a216942d38e1b152600ac7a38c0e910f0b2418f48718b4a1ab242ac701107319e441c472f9b0a0a0c39746f7826e2c8a006c00d0daf1b5c4ee400d801a274434c89a48cdb12a4053c66d2159003607989d90cf226544d28207001a3e642d28251041e029c054906d1ab51b5e34a89a4807f26cc01f89588b8705f42e14671937a193e30789c487c7365c3f483e3004a4b02270cd7b0a850fbe30d85648447088c46c8913045e24c2145c917056e24b2130c93b199a24da0bec67901c3007c2d3826106de2b5401b803f003e03840be83ef000a0a2c2d382651c5213ec0aa8c4f09323ebc8ae852d01990fbe0708265003e169c01b805f07de14bc0a384ff0cf6226c227812d150d0fbe01b817d007e0a2e33a9075006e19c462c8953227620ec569894e84c305f4070801f006e00fc33a90750c020984297861b051631e4338937316a90a2e13280a920a9098600f8ad902fa00dc01f8a37006e19d48cb907510f231e45aa8f81107505f600f85a701c239a433a803702fa09840128b7f2539098633a80e102fa007c2d38e69003e41d401b8675007e2b648b88a4f232e31e44a6828b1c8a254a0bec01f0b4e39a41328037007e1c5c0ed9273197e126424e8e3916262154002812f155503860708c9f0cf6007c2d38037007e19d483a817d005209841278ddb16560b960d1816284c3245462c8c7912be25741308963115a262c4708897126909864a4864f05ca02041308d0116b90b9644888df11d236142ec83311f290986784894e82fb19d433d8aad01c2007c2d38037007e41d40be8715082e1ab456c8c7904c2180430d8b5509fe257441d85311532129496f42618ac6060c334417d92ba446c41788db129a05f4236899e82fb107c34a875281c319ec00f8037007e19d40708ad9146e1bdc4ae40e18cf6007c01b803f01c243cc13085a70e32335c0148ad902fa0682070c2e5003e43cc2d38009006e335c070878325da226a070c1d51dda335c00485a70dae12740aa80e1175105f680a817c85cb00dc01f867512ba00dc01f8057003e13847f9816721e6352417285a70ac2257c193888707de19ec43886f70e32052436b8e1506451b5e0ea86d690e300dc01f82610ded138601b801f00ae43cc1728c79007e19ec33a91970b4e41d430084e110e2059c508835f0052257c0cf821704c231645aa883d10761de45cf8a991eca4af493d44e1803e169c1f78037007e3524315805f1ed10b9600f85a7006e138456a805f05c91bde37b894e87df00dc1cf83ee955b00dc51b428b92f226844cf8aad134906be4ee828b139e06bc86846ab93ba273c6f1891087df0fbc6fd8a6687df0fbc3158eab00ba1aaa24fc697093d41d683a803722d642948ed50bb8d6a25d2852c67f020d41d633a87ec8d9b1bc456786cd0b230b74002437b8b2207042e9837b0ea91fb63589074853b116c4ce407b85b22b0c37783f50fda40445ed827d053a01ec074509b8fd61e52844ce6b11f5289611686971449421650e8afd105d41de95d894c98a7314c24550098252402283ac6b9136d100e3598402a0e7036413e50718d362a52835c99511fe264c73589348447088c9518916a0d325d482ec69512c9415e48184ef1221414623888d4a09f1094879504589a62172821c2b31ee53c3e00280a9059a3c3a810cac304a20b64107813520ad404e21284509fff13bc4a74e75856e39d26ffcdff13193ff64d8842113253fee4d7842113213f8e470842111c93f8655281e895d3017c02e862e917f292c45f838315d13f6647e913f120101f603e8056917f22fc5e68eb09f971bbc09b86ec9f7f0b4c1904fab934613bc4d84dc39b8626ba7d4c70311853e5e450804e9f1f054438d83249ecf0e0c7a34f5f83a60b441914e818d662a643e586c5091609fc7404f5d8cca0c4c3304e678bb2241a683ce671a0d3d3e78b86ee9ccf03cc47a8d2f042e349c11b8e670e26243c38d890b0e12244447c8f4f11aa09d413f828f05222c9c82c80a704fa03a4685882914fa2df427193b100ad3d6682e820c9ccf23540a88f591e9e0c8c18f81bf1e9e06940ef8e671eba1bbc4884f5d84fe3d3c48588f905264b9448789090d5e15d430491ac9eb323540a88f4b1eb24b3c26881d9064a0c8c01a82cd000a103c74f85389e9b3d344404f5b88b224027acc1511e963d6400280a902a237148344f5982a2103c29d4f4f858623e27a6c2a31f7d3d2e0e990ba9e8f2c3c5498f4695832b0447046118c2215827a4c7130da53d1e28080049a67247469984e9006e24b279bca7d18353cd60d181dc9de34d4c41e437786ee438a5e6c5011de1) (q (ReplayFast.packedGroup 6 0x256c5428819129e08844ad83051ace20644ae89550442256c4ac858111372b14521430595323694182897d145a253c38d8893082e052470a895d113625346e28539094a134409b92e103b22d1a70ac2211ace256a182c97d145a253c18289530442117c4ad43058e12340c1824d218442256c656ca8512a928b64a7822112b6496c4a4867f0d0e1a0c4ae891512aa4b5c7238b6292fb253c110895b125e367c4be894d0cfe1a1c341895d122a25546568949046228b43ff8958945b1a1c48a822112b6252411886831b3e28b4386824d1e5d32b64a6867f12ba1a0c4aa8687122a08844ad872511f208d4627c589187b3c343514a4392aa3d8c2a0497d929e226e1108cac9127105c38d82970c362c22392c1691e0a091c78f422184423e521dcc24b23d50886110897d0b4a313a110cd2110f208840f383b90d764774449870b0cee3d8c73486790d7647744a9894d0e4a253a449c94925ae3c92385c70b0cf62452385c8931f2a252433a91dd12ba0ee4385489392fa167c33c894d0e2e1ab413190f887730ee461e488d8baa224a1dcc4250772143c33a8a42877319ec4a98d9f084a12944be8915111a167c2cc85a70b4a25644aa88f9005641dc1dc8949210a08821dcc719246e0544131889b01a214ec1dc813507ce1432446c953129e48346cf8425094a25f433a895d095a254401b895f129e452434a888d129239a466b867711f238544aa8f6312b216145bb488d8cea25744a78f0903f62232557c4f5155d3e56446894e9e1312b44a8803712be0bbc48a88a1125e316434b8b1297c32f8441e4d71823a20ea690c8db0cf23c22627c94b129e19e422b894c88a70274229497d8cee25f25c1d375172125f633c897c8f871f0c684497da1fa25f44af8957003e25345c189490d262544210894f114219d443c888d105a25724bec94d003e2544210895712aa2284907867510f210045c591dd095a313c46d897d0e02300c4a788f9111a215c4ac8753266620bc96c497d8cea477443c89530ea620bc544897d12b24ccc4a44b8392a210844aa895f0d2634846b8894b0ae22e0a6b8c95f0d2625549998d7112b13e0633a895b1ed319fc92e4f6582a209241914f2f88ce236a784cc4f12990c165e68acf06093bb61128bae9dab16ec62d4eab82d20852743cf2f1511399616782470639386e0ed84170b7613b433585e70bde21944348b6d029e0fd46fdcd5d064206ec0024a638c261b6242dcf1310b61cfc75a8e8d14c5376e4ae8d678cfe496a516c91501e6359c40c8a2d25ae257433f91e2950b1a0c92d47cf90322b142be89151142255459085450e9628341da87cf1bb62a1404187289bb720643bb8a991142253433f895d0506393c71681e901f612f2651c91518e31a1c92d4a55857231c24f7c2310fff280454d8a1c870736944978383179a1bc43ff86ec911b369449786750cee19e443c895d12aa25344f780370e0222346ed8ca3267a2f343788a550fff0b8430e87fe994725244ae8959210a115c47c894b049e328a6edc70104963d1c1679235037208324f7c679129a19d44ae8da5125e376c25284ad12a2007c56c8e1b1bf625241258719077221c483b43b98e3219e400f923710e2054427d802b01a614ec1dc89ee9c3724bc33c894d0cea25742568951003e2b642528da50e2a167c70a82510d5938562cf87150cf2009c83b8853082e37d41b08531052e04ac3ff4ddb8cf2253486e867512ba321c33c894d0cee255443c8da5125e09446ed8949166e20bc61a8dfb0e2a1ab42b585b7214537ee33a895d190e19dc4aa887912b232ec842895715b223e26edc7191bb632ec22b895710e2252a6edd333241936968af895b12a6253c33c933e8a1316742848f049b3f412c01b91da9b2f2f3437843f792ba1a0448a867f129a05cc33e867512b608d46cc88190eee217c4aa8ac51b3e207c39888a107ee1e326bdc93d0b022502364c6bb0d9132463578c909ab71a6c416472da2ee1cb203dc03700f533be35a8cee85d31a6c1744d4f8d261852003c697000d057e079815e9a9345dc9714b358dae2cd22e3c1310b8d34263498e648b87170c0004d018d2a3b52428c05704f9039626791c681bf1a54428405781be015a043c08700ad022e04580568113022402b409981ca015a004c009013103a600480e899b3240c25688fe999b2c744b34cbf940a1a8c2be890a940f00945034c89801a23b2627c45b129d2ea60a78da4909f213c4f1428b8516244a009c5b1124a25b46a78013191234225cbcc8916c92dfe2778937056e2592138c32504e20c7a599c2b3063d2a1e66c89c4949f0cf47434a3782a214ca42ac3cb063e0c7408581a7008d00fe28784e5007e445a370c4890ea61f32138c1b320f9081e21180f31685003633c8995001a260c22b89a482ef0d5c211869b1faa3fd201fc0371365003601f820704e200fc4e880b510aa250443c800d06d6231433b86750cf227244ed89950d6610842568bdd0ea63db43b3883b0f9a20bc2f28e09174e256413f87430e76008c0bb890b1666335c38186e1137d05de10d857302ed2156138885504c61c0c167820d0de21bbc59383f51e51215633b89c9007e274442a890b0ae619d44ed86b3001a27744d284ef222521561388cd7107109c6006803f12de28dc33c8879132a09c414189b3104b) (ReplayFast.packedGroup 6 0x3b1c20b8ddd01ce08fc73385a1041e084456f88b30dee051c16b86b10a660334252808912aa4b5c2c48a9c9c5b1c541288870964737746568c9b0b4238b4128820f16460b5c1104e2d9a421aec22f8ec686ff2dc46568b471c5a039c0138b471936174435d84171e220dfc7638b010e2a19e40028e01025643241a84f119936039c0138b47195a1aec7888f1f88ce3b1a788c4170e2a19e478f4ddd995a1aec0738c9b0ba237741af9185168e009c2338ec71e222c0420b87150cf23bbc78fce01106e14c2788ce2d19593c266568df988be34826eec0e71bba02a40138b47195a326c2d08df91c5b11846904ddd9936168430d85609ae310341c740e78d76174464d80e7049e3b1c1268ca1968e0dfe2338cac81cf05a481185a118fe415409980050c3606cc9bc80e706fe19921a6d00706990a563838294976f198c403862e94af17644e342e999360ba42cf8e2c85d319e463980151c2a2d1a12ec56b1bba40ba00ac69f19361aec5db825d1896005464f852f25a625ac69086790dfe31cc00f8c41186635c452b425d976e1a7c35d867918e6007c61984ad05d232844b5825d050640a2650c67918e6328464d425d8d7631047ed8dc30d51005635d8ec7176e1ac400a826304ba25ac9988be1188200dc33c8c3318e63fec5a08829216d2f864b586bb189622f49818b12976f271c35d869b0d26312c62082e999361bfc8108220802b1aec7638679003e3fec4e3823f1936312c00a8c410dfe1a6c356856b1d360ba43f58bb6802b271c35d8c4b0d363b1c33c801f1ff61ac464d913117c24ccc2d5801497c3271c35d8c4b047e4c0c5f08ea09d73041c1104e478ba2326c6ed81490e36391c335853b03b21342723ccad0d76326c7168ec7082e31c26edc71b0c363ae46ed4e2d9cd219e45a38c731c2b116c6564ddb8c3600140e9866288330f0c20c4d678c361992690c5d9137532ee2ec938098e3118c5b8485788c632b211fc857195a215c11f8c711d8e11643438c72995b17644d04c718cf608fe42b823f18e2465c7339331046a3b1c33c8c7319434ccc5b885d9194131ce2ec899096e317644bf485798e208fc8cb890f10ae24ac11a8c731d8d215e4878857189608a45b8485798e208fc8cb8c731d8e215c38d924690af465c10b823f18e231cc7638857175a02a47998f4b02a2491a56fc2cb059a001242bc857195a465c11f8c7118e63b1c247919718e63b1c56f83f52272491a56fc9a9232e10346208c730ba21f4c330800113aa30cc277931e90af465c10b823f18e217441678adf164e083442b92c91e523ccc3798f5f263214943284cad847e31c48cb8c731352261c651c4631d8d31ce9998799930e19e43cc4c7198e2243c4b9823b045a21e47634c719cce17644b5823b045a40a211fcc711cce2d1c11f8ec7046621e2638c90f11e208cc11f892b16e319ec7634b478bb223a259dc71b05420c7c18e814f154f076402348c3979a1bca42bd1970f9e25723e9c5a1081a19823e7c7070c2e230a2e0c28d262a09041618ad704f216fe91f812d01d112f63848b3a87ef05247df43dfa19a4c645e643b583ae3f121c1c5a900010bc610f8e788457087c1438d191539071e110895b02eb481c0e38819158a08ac0ba89570b4225642d488f90b361d544aa41c7845605d44ab85a911f215ac110895b0d4608d417841758442256c0e3817505e32454343925c838f367c0e34175845605d447c85bb12b216d42b5822112b640643518949043e24bc6d2894f08b2253433f895d144e32ea0e3c22b04421544000895112b603cc40c8d8f129d05d60f382210456154400089510ad6256c07982350d46205c53e817503f636942878d9f038e16b41c1895f1b9e0bc43e7830589e60ae436e42f1845615ac110895b046a1a8c40c8ac5038e16b44aa8b210a8a0ed43bb88a10f1a08844ad822b0ad608d43518819158a071c2d692a4838f08ac2b5822112b608d43518819153205cc2a8800112a21704341867d129a257425685be82eb08ac450892f02ea25641fb88571a42253a0bac22112b608d42b586a3102e28a44978c7301e6080408f881f0e6220643bb86310b5a25545d88aa703d605d41ef82f1038d08ae4a7822112b6328c4a7822112b6376c0f3822b1b4a0c144ab822112b61aec5a3841716e22554344856f097a205c351823112921c6c63844bd8442079c35d8b710d121094182895712b625542b78d9f1b4a143c1158b470c62257c4a780f3114229f47648cad12924b5c1188a55153a1a8c7168f970e561f3c40c88230ee61f4c788873524aa12f2656cda50442079c35d8b710d120c144ab895b12aa15bc1158b47082e1c6c61e8c7183ce08844ad8217181208d40a887e111f210f45b04b71929e0884542895a968f253c110895b150a32ea115c94f0442256c656894f006e25442118da51b3e0c144ab822112b603cc29e856f168e2454115892f1f0225741c189591ec62f74892881911f240644a48a278e122dc47a343838e0a0e0a115c22112b603cc1158a26968f253c1108c7112b5290e0a8871b155528b67868c4c92fb0a0c704422b8442256c112822b12910c164be8a2d045636944a7822112b60c1422c86a3129a119c34188db12aa16046ea895911f2224c02f8018845707ec110895b043e08ac8b08915002e236a182c94f0442))) (q (q (ReplayFast.packedGroup 6 0x205c53e88230e6a207c52080f30bba326c31886150aca0ae43ea8cbb168e00b4142813d1db5159608e92e70d5e084440b8a7d10461cd407985dd193618c48028a750e5232ec3b881190ac91f5655581730faa4cc4108881714fa0474973881f14821abc17480f30c2a1d945b885dd19364c0c15c8a571976348414284b715391f56108881714fa0474973881f14821abc17480f30c2a208c39a881915322aec2ee8c9b0c620a0c59b92d10faa0ae48538cba9557084440b8a7d023a4b9c17486bb049a2d6c6254653847e036a108c65304212a963b28b71023a4b9c64d86bb042e08941188c4b2662295e012841717020e44193808911cf461406746538ca60ba42b7869f22121a84174856f001640bc2b58ca110af1d945b88c9b082e0474012839106760d1434391b711ce0934045885691cf047499880f317c1215e64d876516e22e0401284170daa047497382e900162d8409d814d11ce011c98190010cae0fcc3174653823a4b9c62682310ca51d9635d876510ae3b1a3b2c765195921d65e486c48f43010c20a83c71bc11d9622b867918e5047635d87651d8e19e408e437fa666413a08ec6bb0eca3b1c1bf811d1a41081e1038cac8ed7022c067476584ba3c223b0c71b03b61a6a385c5dd19751a9e2688e3a8d37105c7e2434d8962348a174c00b14ad09766508c9b0e36002c35d81510d3631cc12e9139077636a48668b71008a076425284bf081e0d343f682e90e162aac9088adf04fe0a8462586a715391c2e0058b71069a1a7c64d85d10d7608fc2e28a9d0cc62edc13f81bb06410ba635d869b18e6326c38d825d1b5212fc3f6913900162dc41a690cd081e12941dd81d902a21dac00282d307ee2aac13f823f153909760a88c9b0e361a7c00585d104ba2f340e982d115560ba212ec5d11936002c38d815104ba138c34d8c730d3e1aec62086b10e1608fc89486010ec214ec6dc84d08ec31c6c20a8417081e1714015866303b2074c0238005026a211a385c6b10d7631042e88c9b00161c6c0a8825d09c603cc0ed8aab1d3e48441598adf026e1b746258005107a420455d8415189a0a84353c21f266109762b5902f04ba2aac76f83e903761bac317469b88b232b21ddc4d11b510ba698c861f082e171433141ff881e0a5200ac5d9002904762ec82e8818b1a6c552805480171aec0628ec7001602ce33c8eb880171aec0058c4b018a3b1c64d8c33023a185c62086970c0241d433c8c73195a02cc5ee883b01bd047635d80c51d8e19e435d80c51d8e326c0ff87151a421c5c973800b189604746208c730cf63ae49a58c33194a20a20ffc1ff1a421aec0628ec70cf20dfe656845518e507fe35d80c51d8e326c2cf85d10cc606fc3308679082e31cc5b8837f0d7603147638c9b0cf64cc40058c4b023a310434b859f1cd24b9c981828310e9047664d86bb018a3b1c2cf85d10dfe198438586ff0d9a0f9c76640c58d76326c08e8d21018a310430b83bb038b1c1462e8bcd0dd9031608e8d21018a4b9c35d800b189608940798c9b0ba21abc98181c514ea490442b856b16e2105c656845918e60fbc3008665037e03d43cf879b173e29f457a844b03fe194e343933087df0a140798ae51dd6210407b87a0838b215c5b88c9b038a045430d80c525ce002c98186bb189608941f788410e6a20f455d92410ad62e7c08e8d2101e6174420b8665037e1e2c17b41c5818a4b9c00593030d76312c11283ef10821cd480285dd0e521dc43b0883d173e047464d8631195a119c0a082f7206207122b2c1c505ed0fbe062800b26064b9c35780f3156a177465d8a551959031678480c51c8e08461088cac86cb052438d8653082a367208ec45f195903166568c9b0b4231c2005c6bb018a32b4651811d1936167c125800a823b32b435d80c51946326c38583651936167c08e83ef1efe00142e882d70b3e3dfc9da827d0cc604b4353820e86cb326c2cf811d0ac2326c2cf83ef195a03141b5836306ca1c5422e8d2087df04747678c9a8557168c0b48564823b32b41f78c9b05561aec30b8c410d2a18046908b67107619e435d8c731d72047461943ef99360aac30d80c50cf22b641b5802b07de02a4128814701a10fbe639837f88e22d1a181cdc3095a1aa2155c6bb1d8e118c062cc9b16e20314073c6191b0103165b88ddd195a039c64d85a1018a0d7c18182ab06fe348411082d7041e09442308b4686ff214c716802685571aec6568ec708be348464d85a1195a105c70e821188b231ca062cc9b16e2168410880c50c361d9400240c5818a2d1c65686bb040a3c7c3858c9a840b0b5c42840c5993616846ee80c50112091410792590555031664d8ddd040a168465686bb01ce08fc733837f041e0854128816b1d8e00146fc8417028e0e3c06283ef103237544aa43ef8d764a442528533026201f21bfcd9f195a326c2d086bb05662b7c78892d71a420aac1708c4118ae2b4a155c61b11661592102c2050556083a102c5a1040a08540b588510009081610282d707dd08465b88ddd01ce326c2d085d106fe2c8c20b8211048a0924788821502d6157c002866503ba06941dd805704f13c4635d8c9b1c5a3b1c20b80e70b42174479282d71e213c9630d8f7700093c466cf92e726620a0c35d823f1cce051c09b8533094a2a742c4895484231aec64d8b231c5a) (ReplayFast.packedGroup 6 0x4c4268c731a470b7c4254c73806e180461b8969127631cc33d892098e726b4211907518e530de3818b8a82db3d0c300816d1a3a30dc426868f12d134762ea8796986f004c2d98401194630dc300867905c237c261bc0b31e8605b42d9860120ea2c9460a89470d1e24c2592c9b90d1e259a0b6cf43194610043cb85b30026180483a816d1222241401b8903186e0b8447b416d9e861e5c65184010c0241d468e8b250cf6348c4909085137608847f68b1902d9348e7a187970baa347459280371e861e5c83a8d3f0cee348a69fd075210a21e2691c9af182a24f258cc06100ba082c58c4b259e8616cc83a884d128e479c33c8c15164934767a182ef0d7616cc83a8b6519461004009860105c315847bf8b0906be0b84428c851044132b616f908c995719d44f14ca58cea26da651c67908a131ce34e8e0f25e130de2ea8c158d3a164259fc5d5167d2e5e22e89aa97171bbc7d386ec96cb19dc42b8878880316cc3cb8a4517161004301879688031e5c2ea85b3148a194c01b8b6520ea19e47fe84011ed92d9652984a90c0626c231cc22f0c020a0c09f909705f20acc31c86f509c6146a3cbc5b313ba194c41c47339dae32222e1c00d212116ce3028c89134a19e422d8cf0816f02dc84b45b18c0a26ca23bc42316ed0dee33c898a802719d4059860100261a3c2d88c730c0a11da009c37b0ca64c440098d6312e9004e2d8801308ef260c64484651349004e009859906f6194c661856b0b62169c8cb90750c0a244442b89b91f2611dc3298989105e170c41844778ca6302c256868713350dee0098599232e169c2d8856b20ea11dc2d9837b138624144dd8969210a24821bdcd6f0e662d943cb821109520dec4d74b6592ce12a44b947338e6625ac4b98c3712c11cce0e087330f2f27341bd89868e6708445cb8bc088ef322423b8982807f00fc4d245b3802616642d885a70ad641d42d989c3120a26ec3438add0e6632aa2e1cd3f186a0dc429f45b3a0ea16cc48788fd120e3afc34388fe8b67465c83a85b3130e11a434389988b6716cc4b084690d0e258a2d9c1c10d0e3c744178831186a2ff45b28b4512fd004e2d8866f1942305465185c30b66291401b86530f2e294c30189b10baa12a40098687215d1e5e60a866f0c02180c34789d68b8716c460a8ca10cde170c3018ca320ea275c4e389b10ca61e5c5294ca38c06260260acc890b62260c33789dd0ca611de23b89be8d1f3ea411045b18d1e169433789dd0ca626fc6508037136612a42d889c9232e15ac83a8c148d1f16c42d28ca10cde15ac30189d7138e00dc32989b10d1e294a650c9d50c06276a64dc2d9044131ce4ee860313ae169433c921c98e312b45924a099412310a631d1d913a9315e048844098971ad43028edc97c3206454c91d4832f2b7c002830b02ca065a5e4c5a916552f1e167824902a23d9418f81a51eb12dc6182874b1d1a371a171c4e509d20b8a5adc679020d2aae35b860d09e244a2275cbcd09d5215e4f18975139e277484289108ecb0adc60d470193c62514427869727991b1e15982788ca719dc33d865315561c0436386170c4618843b28bcd10ae0012363caab0cf22e2c20086c70dd641d400a882b16b620bc3614b5ba0ea1b545a3cc6f0ea51b1e36a867918de10045c5865315561c0437881bb0d8e215c00283e920ea00549ca853090af017c80446c7955606ec380861d10ae001483a801502520b7429a92d7094a1b1a329caab0ca62f3431190750c3e1bac36a86790cea2e2c2008c6f232e20ac9b24b23927212b449a482b84fe1b2613a82208ca71c0453a8aab0e0200dc36a8b23037619e433a887918de088432982d905ba2e2c83a882b000a102c30e8a4d0a62054c252810b1806003426f83c7070e15ac364896d211224c2591c7010de12aae3808221154b1bbc37682db17992a3684f8fcb246a001253ace730441215e16882d3000a2f343808fc68fab4d9c80847658e021c2e8208d968ca71c043668bc717991856417883d18c61d322c8c4a914d1159630e84eb8b221bc2174c83b259508464bf89611c56246200ac6bb0016081c7638211002a2d1a108ce1518e61aec10386791d8d081e35d800b0422194c0288c41006e30cc3f6820684233c2435d80511882326c3b28b710b761c1420b8c5b179a1744330861d000a0ed43538c730a72051c2398b4680a3047497380f30d3e0ba400586bb0d5e084440c881f102e2a645208a7d00a215ac000861518660c14765870a80a31d945b88c9b00a2348420b821110461cd440b8a7d103e2904357811d25ce03cc174800b0ba21aec275823f205e159430a870b0572046457282f70c023af22b2c00b09d640bc35d823f0eca2dc464d80511a42105c10888230e6a207c520881915321abc08e92e701e60ba42e882850d8a129425880f718660be40df86650c0244a42a984e306aa12648a9838689d70144690811d25ce13ac11e8aa5168d0146174811d25ce1abc108881714fa206454c80f30bba01442b291f31975159615c8d1c89d70ba4108881714fa207c52085dd0aca15bc45e8ea1172213ac6ef886a89d71d945b88c9b023a4b9c2ee82e90aca15bc45e86af0422205c53e881915322e442758d21082e138c35d82851e261b1463984a5096214cc6198a8d10ae470a2b2c17305d2047497386af0422)) (q (ReplayFast.packedGroup 6 0x8b4968879d15321e7c3b482ef0d760124025802d005e16646a981730d622cdc65588a90afe019a655c4010cf2007c56e4ca397d222e2643cac51006190a633c8ad08aa22c2617c65311622b4622a88b88b3330bc44c85991192319c4668ad118e722f45cbc683172d2b4611a858910ee2b440334c678b32232433f8b968b33166461bc6751199166661788990b3222e464388b08b3330dc83a8c67114a05cc035806d18e62314009863f100a30d43aa88bd0b3239a433c8891115a325e22d88b0990f1154641c679115931ce2cf8e69070a19e444888a908e222b2638c1071169319e141822d1d2e4b4261bc04b009200bc0168677197530be60a867b119130563438b9697d3117c4584a7794ee1a8a5e9cd350b7d2eae11a8dd494ef29dc0334b9791621164456436f89ea13c44ce425b84aa3e3a0b6c1d5008d016e33c816d06de016c38a825a971b0cbc220464782a23e3c20788070cd2301c01a864696ff079c11a8d07043e24ec4988a4323452d960ed8b4f8e363d925a3c9b31c122652088c11107d214da596ce9d11852c967af8bcc960f198c5c6856296031bbc37682d1179916e62d78ede84b716e412d86ac8def1e0c37b4af18b463b7a556c4b115392a1e0e9871b02a23e3c191803521010eb6022804109bd035e39483ad01ad29ce76986c09477280c0b48ba3041a085413e824d187d026e04d8009230a083a510c0e3147528262d180008ec71d8c1058498912729ec3214857a5ca4b541074853897e038c27f849c909b16cc7b88c2e87731b641dc86da906723a422d89a09003179450490da8fe329e46e18fab09de0db44db47a19ff2041c8bd47979a021b5e57c8fb487732dfc5fb430388220d1c1c84213999e262a063ceb91a3d016e488867b125a031c02d8975045a19d44f182830cf22a1c1098bd280b70c0c02d933302d9016e4d580c700b5084e1098c86860726240638b971389031e33c80c72439095e0a48d9c818f1e5c06385b702d9031e36b89d7018e095c73483b9060624b23cbc71502d91b5e0b683858b4a100420b93330cee1e1c013889306be0e4489a8ea2860723cc0138947122205b433c88530cee266c1aa8a73139d031e06383f90802194c33c86750cee21e41108b5b1ff22d942d983030dae1a5469c89a9133a24042c28796860719d443c86790606276c4b78995136626941418379895a1c02181c6751ff221e433b867906f2350c687838505061e8484283031b651e864808cd90e0313bc35443799ff21c0418b872d0f2e0de44b947978bbe322c801828316391cb64db89671206177c74c47019ff219044008a7d0db2370c38084ef20ae26dc84289668e0326a44b2828319010b8613a8c671d0606dc2b142d584ea0b5c16a8004818f1ab438080c70a721fc417040c78e021ab41708027018e14ec3cb86790cea3ae43c1867919ba1cb23cbc6750cf2088400f8cdd1bde137a170c391071e0c9c17047018d5a1c041c88387004e2d3c063853b0a72134c26083f10efa1cb6329850d1c7a0882380c0430d5a10043298347078e43242988de1018e138c68a8f6b04a20e3c1aa86750efa465c380816d0e5a1bdc63c8be910564f12396c72d26bd10062db8715082e1e84200804507924dba200c7a10cf210042db87150d5a105c3cb8df50a62031c0a3814d1a2a214c0028327160217dc1a847978f4219e42db87150d5a100412884170cea194c33b9135192e0c9c00f88531ff2337406385390f2e01845268aa88f4319e420085b70e2a1ab420b86751f163804063853b0a720fc433b87a1109a0a5c00284ff106521362db8715082e1ab42008e01018e14ec3d086770cf219d400f883389be0104701936e8f2f41342718bcf0a1a017471e8aa912be18043cb47a1808a0f2c9b7479798b23dca355c06100ba1432347ca4d0c5d100620b87150b6e009c4298391064e1e84170c6770cf20d42109c1071ff106be34b82b725e22be460c416d8cea19e4583836f02da20bc61a89dd1312084c66b81af1221084e4c4867b125a41d4170867902da20bc33d892d12ea278c1418af111e631bc4cd89ab13ba17545cc801320ea2ab401289b9095a19dc4e7840115b2275c2b68a2106aa084a31cd04d1ed9100663c875286df19e46f841af8cee1d544e7416d965a32ac4ee85d5084a41d463886c0802716cc0b6865320ea1e5c0be8013035e25d443c865313561a74978882f0cf22d1a0d7c5b302da194c4d580130d3a41d433c8c6f035e335c33b86aa835f31bc33b81ae802705b432985b30026251c1dc816d0ca616cc0be840120ea0dbc33d892c86df194c4a386bb15b20b8633b885682fb16cc0b68653195505b60b6817d0cea26a20bec16d0b6626ac651840100261804347817d05c224da0bec16d0b6626ac20080130c0205f41108b191756158a0bec16d12ca267c2d989ab006e2674254879719461004009860120ea05f4132802506de21e42b08b091a820d7c7d68d9282fb25944d588e30cf6267c01b899d095224749788833106a1f6439a863882db2c942d984011e8605b456c894723ce213483a8c15137219dc0be4b2580261004651816d109a3d0c3cb85b318e6004c2008ca302da348c3008c37006e3d0c42685b320ea34745928c15126131ce43c867918de348c83a92f1105e4c1c641484d82da3d0c65184010f2e) (ReplayFast.packedGroup 6 0x2a1c6e2489d8d022514452889d04521a1c351881901e6472c5ee48a58d5e330244ec01711ee1624342893c8f7f1044260853284531efc114889c914312b435785df17952276343848c912b1c240a88b2522710c9619281a71e0522460a8871b1b8a4334543831f179a494c43dc1370a191efe00b8687259d1eee6ae85388f4f2c9c3cfc61b20f11e6e13188708e9f169c714451b9ae6056c517433785a202b206bc02d09e213cc351881915323ed470484ad08421eec359874f141a1e9c06b803101f210dc2378c0b066d035e0168ab308421f2c06b43b98b420a5a189c69d16810b964a6895d1c122542170cd331241080e02e805f05aa3a0a035c5bb1dbd01a633a89b480cf05147d683fc80c70c4c80a81a080972e7462140498772041c5aa402f946600b603588c91906325c28d88cd0092012c016802f00ce354c03588c900c62254448806911a20b8445c852f118a0db46d84069840622b40358c2f1191019e03588c900ce018c44a806b119201a456c889c80d301ac4648679115a22c403488a500c6225403588c90b4e116c4488e6915a101a617288b10a36233403588c900d20adc10c90970f3629f44508e4d0cf231c228dc06b0cea2322275c61717150b9603588c911a2194c45c82e198ce080e03586791191065e38186ac80d7328c0178049009600b45cb938100d61604462856f1182161c454856b0a36018c44a8197114a13b42af8b810f7d065e0178049009600b45cb938100d61604462819709d623420cbc2e1119a0b9444e819701e622f415b86af0f3e1e6c5cf8a7d04062bd422588b085c300bc024804b005a2e5c9c0806b0b0e22a42c088c5082e018c44a856f118215ac172870f1132229443d86610bda29bc4508b8b05c129be81c88a090f700bc024804b005a2e5c9c0806b0b0223142b788c10c02185c537406b832e1a8c40b8a2905ca22740798bbd032e1a8c03588230e6a22f445288a110f6305c466487b832e00bc024804b005a2e5c61e938080db1c6c190866902922a02035c1970d4601ac46288a110461cd403688a510f60acc0cb8cd525a101b6468802f0092012c0168b972702065c38387cf0592354c5da8bb080d7065c0178049009600b45cb93810d46207c5fe806b00da2eea55fc5750c0637aa55cc6490a752a862078c070a61146e28d88b09503103c0024a7b899a36fa45ec2e5113a065c0358069056e0bda28dc51b08c622a228dcca3117a231428d860118e6065c2c08a0114f62a8253bc5810ba637aa537ca7711a1146e28d88c1032e01ac0258049005e00b40368fed27021604500881f0ba6419a45ec063112a146c46085a9117a186c2b148bd80c6225428d88c10b5230ec46888bd0e36229453b86010ac522f603188950a36230461d88d114de180453b88bd114929de172889d032e03cc15b90051a963062537c063112a146c46084170b523fb43348661034e22c443484671122051c29d43f78b76105c62d8bcd09da1d840ed861d000a05241fb80350a6d146e28d8ca3114a0b9444e819714de234415b9005184a1e6a537ca6f09d722840e2c705038a317430e84ea94df23142ba819700d601b4502881f17fa2ee228dc19700d601a403688a114de23142ba8a05103e20845fe87d90c82180430488d119a60b2437786f50dfa1c2427188cd117212a428d4a6f80c6225445ec7bf10fb076c43e48b5804a097c0a88cb5181e04d409983bb03aa141a44cc7611c3617b442e48938c0213b243dc2e5113a065c43d487d84be3f7a43dd241157240122ccc8190d450bfe12f8db685cb0bfc452819700d601a417288230e6a4b4417b827f056609d445042e580c6225445884671122118c4548025049a11644568c15032e1a8c2b58599118205a43418b2b05ca06722ccc56b00c6225445884671122118c454802508b222b465182ff114a305444c856f203222f456488c4880f054412385b5196a00945b0932501520c0c023810d021e2b1c002840b1a2a28da17fc8b105fe116434188ac85ff00bc024804b005a4e040318895048e2fa445c840710f62314458846708b2118c44888ad1152054465a8b610b3201dc46684cf05fd21ee031889516ca1efa407c0f30c122a045024599832e01ac03685991402177c44947bf8f7e22420cbc19719451da620a871b1ebe0b4c5e680050a6e0f2c14a46278b5e2b822ccc063112a16042ba88bd0a122302203c2c31141065e0cb88a504621da20cbc8b1042e018c44a846708b2118c44888ad1152005c0128151196a2264069821f113a02a42cc807705fe13440cb840b157d0bfe0318895004a32d40a880d301520bfc45082c304ee3d0443e830b080e189a2ccc33b00ed0bfe031889505fe40f445042ff996a0544012860b0822203c3f08eef02ca0bfa031c0631192166411a8769982a22622ccc049009600b401785991aa6018c3b488c88fcb15f435147bf88ce22c23b4c57d14ed018e0318c3680cf19ec44c406380c623146d88049009600b401785991aa615e4035806d0bbe321c03a40638092012c016802f0b32354c0b98067114a19dc43c8679270222b400f8573116a1084256876911524ccc448823310f61d9c3bb80632612092c44e47698092012c016802f0b32354c2b9817306d60cc42388a6f005622443f2846904c61efc45c843700fe3742033c8790506)))) (q (q (q (ReplayFast.packedGroup 6 0x26dc52489ad07a226cc3d88b450fce2a2c3ee8a7100b629bc66d89b094df0a7448186790b3e26347348b2f11c91ec614e89030cee26bc2c5857312f60e144d843d18cee26bc03489b700b60a744818d430c0a1d543ee87e3158a296c418880318962f046858dad07560a1c1e887b10e6d2996306874a853b01a433c898d053a2b7454089b10b4e29bc66b8e6914c929be40a89670cf20a7456e865314de2a044d8805b136e263433b828315b224e45fb80130d2e3242537ca81136219ec48f8679053a2b74297865300b626dc56c8c9f127229bc4b34a81933a19e44c6829d15ba194c02d89b70cee26bc1b689b30a5e116c472429d853a19e44c6474f94fa2bda14ece330cea0a74472852f1366194c02d8677135e26dc1b685df13621d3c56c871912722fdc00986970315292633c8a48917b1a5c45e4a6594ca25ea537c8e5112e267240ac67b123d0dbe1b787468acb088440a85650dd91ba616c86ef07ea42e437440698d3e01a2532c47111c92926718898c9413018402e820a90a7051c7d680ca8f6f21747a447b39e9600123d2c7470f49146e09b8f9a89b316d426c85f10a351eae3018ce289bb011426e476d8416001493386f08a2f1ecc3a5451392f215fc4d14209841201f2202c57d11f9044e04881128533247c14c895086b715d41eb86090d260d6c2028b7d0a2e1fec3fc8b9910063942202c575107a46cc41f43d78d6a1824349915b0db220f441d8b990ff2154c1eb8cc886b71ad42ba86090d260d6c2028b7d0a2e1ff43fc883110061b04289863a8a2f15d43b681230e961ad46648bd719ce1b0407e83ab0e5110162ba883b107e2a643fc8bfd0d82332431d83ab0a2e10121adc5750f6e0d6c98f476d8aea1ad430486931dc21b6a1adc7ab0e8e048c27b835b21d51c860098da28ad323ac23389a28acf23a4227c467134109a65a486a2847303f43a641958bb61e320c7c0e3031e0b1c13e418f806e19fc4298679032a1a1c34180e300be1c8474a82b3026e04a416b8f9d093a368422789fb094a10f48b58a490ace0004574818f0322277c3b692eb1766075c11c8a6483230054360418f9052220c06680cb04d206440c78101226647c22b3c03722d615a42b38b170ad616845048f2b1fba4bac0058a7294933a5416b867910a6065434380e3026e04a424e843d1106062606680cb031209a2519c9df16c6272a512c5dd0e6d28864e089a72216139401b89b4941b349c4868fc3128527a616992d71c4123464d480071239233681e831c8fe329e427787f1136500b601690d6919300b45ac48c5805a2dc230ac02d0c2923060168aee917b00b4589472f805a1cba45cc02d1449216e016885a8bc300b42f0481d805a2072003c02d000d1e36016878c912f00b444b48b1805a2922454c02d193920b6016882c914b00b46ad489d805a47ea27cc02d09f122460168eb4910f00b46c247d1805a3a32144c02d051103c601680f08f2300b43c847bf805a377a3a6c02d0fa1028e01680a28e9700b45064747805a1d2a395c02d0e55013e016804e8e8b00b43a24743805a1d1a019c02d00651cfe01687428e5300b43944737805a1cfa15fc02d057d1336016874c85c725a4171896487972e6c50a43a78a5e4ccc200438187ea1432192c02d123a24044b289a9144a24da172ceb71aa2241a138c6672102077212ec5bb070d08a63838f5e83bf2ccc36e4179813a1cda00ec68104520074343869f13ca00dc343801704aa0544384889502f222b40ef881904fe2a6417241df806e3c0c1388325063e0eb48328bcd0a6905e6146888681af1a7c6ea9108803b0074047c68713d10076114801702a20074340808f008a0e9c20881790e36097451b84e30d56077c3438ff904aa079c17780f3115a205c92e8a7d051a0e0418d80d705661b746c44381915a205c53e89b71352278c68089da81af22b440c87cb01ad09760bc871b0d02023c1d3801d0452005c0f382ef0d3e129426688ad10321f2c92580d781ae03bc22c88a881df24042c789a481af3fe48b7802d179e2a7406b8213131a0a24077848a81af00b454e8459133a0a2407780d71b7505e6340808f082201140a8801704aa1f8426681791e060a3492e417984aa0074340808f0822097444888a50fc20f2c0a890c90a7205e47ae8387149a3bbc28680cd15d20d7c0444179803a1a0404784110fc213340a8853909c63fe4114856b0b4205e212ec255114a1a04047841102a214e427187e10796133400e8ff904520a3418f82c7000a0fd43e986610ad605e60bc84591336332c4c941799356332c4d1408f85421a1c00e8151113a08a400b825502f2105c6e2889109be023c4584179915a206454c868504ba05e44c5899d134a26a470589a084bb3fe44dc89e3133627744e784ad141505e645688171ff22f3c189401d82a200740bc801704521a1c3df91b50d020e04002840b0a6622b440c8a990d0a45ac12e91c491630334869827a84bb129412e86c087030a84510925c82f300740a887bf0d0e0a84977925c803b095434f84fb09fe0014452838104aa13ec27f8005114a0544607801d09c61a1c114801701e6436435788ad102e29f436e8179051a4a0a0bcc2b3115a207c39892ef063623e44ac81bf0b1e05e2456c8ad120236644d248ad88b21a8c454c8ff0b1e2652452c151082e) (ReplayFast.packedGroup 6 0x19ec0fb80b31a3e2b6413086ff05c620e467982e083ef07dc27180b31a3e04e411041f783ee08820bcc9bd02f2268a103c90502f224020fbc1f716b6138c68f829d0d9a2b0c8788207133e108c33c829d0d663d4c7b64207807e05e433b89a116363ec41bd41f7a6b6175401f417989d2139402d8037053904e637886ed05ba18743b640f985a6141a06bc96f044a2502049c09103ed023e252807f1719008e067869f011e21fc049845f110602d44fa836b13ce279433f924700461a0c4dd402390ee1f9c5458589046a07bc0f580f9010a1d6439e87450046179462a40cf8d3e023c43f809308be220c4f289f501e624140678683137604e40bc832f068a011c04881f712d208c419585bb01ae26b42118a470cfe491c10383839c1e286a195cc6b137d05e6049845f13ea1a7c4f28905019e1a0c4dd813911060094047887f08820244023832b137e05e44b482311402206454c92f10cfe491a0bcc09308be27d434f89e5120a033c34189bb1106009409c84410122011c19589bf0b02023c43f80f31156491c78587eb1032280410f893b02f200946eb88d306aa2b7c5df8f0513790cae2dd8413072107de12f81f68273024c22f89051156491c523804513ea1a7c4f286831376220c012808f10fe03cc09c89ad0846081c0bc832b070626fc6c6858124790e0e523802501e621cc00c89690506383c5b1432b8d06081c02289bb004a0cac34189bb137a15bc01280f31e161fac40c86a3042e087c11884cb127625a40ce855515be4b1c338432b937a15bc52380f3247a36320bcc90501e615ac2dd85a9137e26f4529865482730114067869f110627d44f2838301af1a0c06b876307461fa41958dd681af00944698d1507c61262067c09308be1a7c4f28883019e097c126893b01ae04e426489ad148e108c4fa84d9137625a410b80f31682205c9208a010ad615bc4df89bd03ae17bc4738d7f1a3e3a3a09cc09308be25a4252869f011e21fc079924709ba291c01b8b371afe20a415b8c3114fa2d7206bc69f011e21fc049845f1106033c12f8969042e12944f28a2f248e291c85440cf894a1a7c44189f5004a024c22f89e501e6035c067901b145e011c4d69247068a0f0c2118a47072216d42dd89bb137e177c7b640cf827227d434f89e51106023c43f809308be07540bc89bf019e26f420e85b5070626ec4d684dd0846291c21f843d127510fe151809308be26b44df81d50d3e10fc3e18d7e887f1bf4732443d81e6087c5a08817140110760128b1500c2067403840cf937e0754022802501e616a43418bc91b1a26ec49d832f0876087c067809d04023bd43c0417982721a7c44189f5004a16ec0bc8873003105e6049845f027227d434f88830b764c944dd802510fa0bbc4f2808f10fe03cc4de856f0cfe491c20e832f067610ec2a287cf019e1f7449d91e916fe05e220ec9bd1376375c1aa85570fd62b14690854082731a7c44189f5004a279406b843d1c3d035e048810b16c1024e34f888313ca27d4049929701ae19fc4d440d7926e087c34181391202268406b8819158a21da09cc937043e1a0c21f867f083a01fc09c85a91bae0d7c04541399342268c2b78138887326a44d089a514f22a246b2441d843e1a0c4d08441094a26a420e89a30ade10e220ec441094a00944cf80f30b52375c1c888d306be0f0c20e8019140e25947488563050626ac30085150d5110fe49b821f0d062684197843f10560cbc49b821f0d06268452489a30ade3b0c3514a498b760cec012899f126e1a0c0798873140e006433f89651d2226a414189ab040e0adc28a93c4940f059c2d4802510e600147d680cb024a01f2473c6f9154521ce1b08d70905731ac4d2412d824a04b406840938d3e2794049868710fe240411a86830cfe268462789a882873c346ea409393ea024c2da89a1133e16ec4d285a91346050c4ce869f13ca19fc74389a88f9f093447340938f9e1a7c4f2888313ea024c0ab47cf8d3e220c4fa8025049a27940488795019e042c220833b2309055e012824d033a00140b2819f039e06cc95c8e1e81271a7c44189f5004a09344f2888b01523aac06880cf13461a0c0a280931342022c4b2887f067608c475d838c82871a7c44189f5004a09344f2838302ae06740a180050ed702a4503419d804a0934469833b230a1daa0c7c19d0346067a0abc165033e06cc10641438d3e27d41c189e51106050c012824d031e001457d8156831f1a7c4f2818f129d132e68a8651041604ac0684143899602443ca80ff02861274634820a8a2b13a4118850f0d3e0bbc35782830a2a0acc15b89371106144454e8e4f105e2aec3e7824d18fe268c34188158ade26823e7d18b0d0626823cac24d16c11cb62dd8a568acb168430b83b915510a7665288150aca004c83a89b30cee26bc03486530d76292414e89030eaa1cb43f1883110e6342c164882a8acb292433b89af0cea26dc33d891f0aca259c83a8c331c55159633b89af0cea26dc03486ff14922d143ee8a71044215943e78fa90dd226c430087951271292633b829d1a8626cc0348903135e1bfc2b5857309d626c212bd173081e105412b80048f63092c56b82c317a6424a1e8c71902a23ce2034c81500d219dc61989b7149226b402d89af07a226cc3d88b450fc620c45378b0b12cd29be33b89af00d2)) (q (ReplayFast.packedGroup 6 0x1aec05386530f42016c173837f04963ed44148471074e260c7498ad90b6624cc7c8869706550e9e212867701c20a7423884ad10f2042c64f8961045e385a1bfc2e7084a19dc0cb80e1053a12b421088790216029c329805b158210dc3de882f12fa3ed446e85df193e23b2173c4250cee065c070829d0216029c329805b09d60cc41258fa11f69092e33b8014832f21e433b810b0d76109405386530f42065c21e829d095a13a461a877907862cbc6aa88de832f19dc08584251a19054e25684d8821719dc11080a7084a1aec083810b02a6065c43c824b03c31c640f0424b814e194c63c829d095a109402d85c3049620bc62185df1065092e3bc8833114213bc88e4197814e054c73485a5032d054e35d8425014e194c085867b020e0a7425687a100b6054c399804b105229f412587f1221a1372125c05b15b231e4009804882a7029c35d8425021619ec083829d095a092c132892702a625ba132c0a70ca6016c2128107053a12b435d87a104ca13bc34a84dc84cb099448e424b814e194c35d842502161e84006824b04ca21e2125c0a70ca6016c34a824a84cb2684480908512c9092e35d8425014e042c083829d095a194c3d0805b09de13720a9c0a70ca6016c727882f0ef24d3c64488d515fa23a2085c107074e105c38a867b03ee092c298853902a60eb48e1810b02522d42125c3a70e2a16dc356824b0cf6041c329850d1c7a04ac3be8cdd1be9092e20b805f02a6301c7d98d1483ef16dc20b82071f1a1e1c1f89338832f029c38c8425020e0a7425684210d76194c3d0819703c3092c16187b1041e0a442df827c832f005431c40c79faa1faa053c67b018e0b9c0538037053a1acc21081970d7619dc0f0863108aa43c4707843883c3413c0cb800d03ee07844b293331ce107de17380c7014e00dc14e86b30842065c25981e121e22dac48e41e188aa065a063d04f014e404c1bf85a5087e07dc0638265004a132c37a8f610c4207842af924c86ff1c0c3cd40c7a026029c2d282e703ee031c3108623000a18441af8850818f031c5f341f7a02619dc05381970b4a10fc009800d03ee21c4601826306fd07de2d286e70ac2158c1b081f711650dfe22a922e85cf029c64d83db209e0944173837f0d4a1e0c42b437f814e413c1ed86ef04a21b94375837e87b70b9c8278251014e0f6c31090b310ad0f6e053906104410b9e17380a7006e0a740cb8677107211544d18e8713410dfe3788f851e9d0b9e053822102731bfc09c40a788da0dfc0cb805b0d7610943d084b310f20884083829d09ce029c17383db18ed046e53e87c90dba046c36c43db89ce10842598e4f105229f43e486dd09160acc6ca42e7884a0884083829d084207ec17787170f6209fc70486a9105229f43e486dd02371224245811b07b62302053c2e700b61a5443c846d06fe065c2598ad9090e2404053905d0e2e11a4283448780b61a54791819685cf0b9c02d446d8442065c02d86bb084a1e8433b84b3020e0a7427384dd0d7610943d0819706fe121c41487c900b6041c14e84e7084212cc24580d508d211b428a82c304f9145602d8693053a21e435d872320d219b42838f2115b22352283c05b0d2a0944886887112f1121e35d84250f4219dc24344eb9232020446f437f86fe404a274c82f032113760098bc50321121e259819086ff19dc02d80b318f213741bf848689cb4ccc87944878cee121c0cb8c7900b61aec21287a1096619ec192841f09b3383c0c844878d7616f443c822109b213942438265004a300c3918e3910e60014096c12d111609f2272cc79032e016c2128221020e0a742738677193e13760cb84b3084a213226cc19700b619dc35d84d9193e11549a144d9832e016c2128221020e0a7427386770d761e84259819115f23522264ca990321121e35d84250f42016c0cb84b318ee2cdc2368f2710521d3c47141978cee109480981970b4a007c14e89bb090e26f20cbc9bb084a065c00f89bd053a1094243cf530842121c4df85df148e267c34c8f6c832f132414e8487137e26ec2ef899f032e1e5c02d41979376121c4df9013148e136433d8d231242241484289690496065a26cc9bb084a13247a9829d0842121c4df85df1276267c34e8a471ed913262128ba4890f404c2db8a47084a267c63a8487137a1a6426489c50dfe21e472f93330d5a25a41288283181a24ea264ce5f090e26f443c86d5133e1a64212801f1ea602cc809933312d20a0c32786a8890f02cc4cf90130b6e109421e829d1ea643dc33d9333124225a4141843f00b61a5473686a905660adc300893b04a2360442b443f8dfe13aa21ec4251d7110767d4870304962b0c81a8ad707ea3cea209c2b711790f8e75c829c8787414447e43858cea01a2195ca5b1682121c62540698cf21e64034889f074e3002103ccd7070905f6210875280d319e475c89a90656081c03489e302fa037a195c9a9040e278c41e86950cf249843d0875285c7402c2aa42078ca6227a09cc6530dd204e20fbc2dd044105e66d7831e818f282437a40b38cf2031c01f84e30e0629d201fc1f70166347c37f803f02f2081c14e86b305c6004c2ea86771a7a31ec4018a990ff22fc4360403f807e26fa130c1030b7d05e605981790cee34f20bcc26102f202cc14e86b303ee347c37f82e30cf620e450982e084c3) (ReplayFast.packedGroup 6 0xc260df829d136a26cc6da8c4d103e2ff42d8864082530c24159829d136a04a42748db50cae2c044dc465793660a744da80f30cab1d04626464f858e254231cc29d136a03cc36e84e30a71184614e89b51366240c6cc881714fa16c457241298c2206cc5e6899d1372138c0ed8903060e0c241598563123e0a744da8129135e18e44db81e50a7518e607986b115622eaa308c307061214e2303c2c912a1179614e89b50b4e1a8c40c8ac5168a26ba2e4c9af0ade26c22e1c29d136a16242dec683135d16de23d897a8b67118c4ce45ab8e12340c5498b010c42001201dca0110322b1401d45a786da158e28386871319146620887e089bb13744ce448188e623921b6c91f06da12020abc09302ae05143b5436d853a26d44ce84dd053a26d41188967043e24e410b8235120608dc472851506da25441618c7f1362290c4d98575158a101c66289ae86db1ac40a8883b06da14643558709218d0db64ce8151053a26d42b189b108c625ec20391b50126182c4d789b3008e0db40ea84bd1371158e4ce829d136a05a426e852f82a200942d480930c16063c0234519853a26d407984e3179a26e436c86dd0566290c2d84515931a141e14e83c3136913ae0ed8f8e89d304a44ce44dd88c625ea26ccbcd0e4d132e14e89b50b023c3492044ab8c8a08e2243c6fb154a01ec37886231799120614e8023136911e622c898c88e34c8478b446d8b5a153a1eec3dd10d50dde40f8a4100c90b762b789ae84470a744da86a30462247c3438189878626320bfc685123d04be01b8129853a26d422c807d8d06263201ec6850daa1a0c2cd803d146a31bc16e82d3056601f4094865321ce088c4978d9f188d04a6110868308f101f62cd803d146a04a409986e70dee00dc3418677004a2794341859b21060c0c065810f0cfa137a01ec6851d3a40ec16981290266166c2b0835f0d1a1a0c37b803708da19dc33e803d068e0ddc0c4808709be454201ec68d0b36158474e903b026604a4169868305ba367c236867d0cee030c012812f06be01f403f803d02fe034201ec2dd0a9e1a442e889e9007a2572236c2dd239a194c8c1443d8c3640ea21cc61b1f790fb609a8e10858300940cd80050116214a027c04f05810f8e006838487b719e434f8935001a29aa1eac6b721510be67a78b0e85e720344cb411785e6045c17c4373853a26d44c682371cf903d611b8b56814b103c20a871b24660a843eb8129029e22cc052404d847603cc2c78d990382207c40b882317fa29f439a83d106e6013417982f701ea09fc35f86bd16462e145f983ad023236241ea8bdb12990f5625683c388b22672026c23b038236644118735103e2ff42c78373009a202a1b9c285258901362c7823b1b32207c5fe83d10382208c39a8819153231941e1804d022e0be435f86bd17e6218c1b9823b1b32207c398858f15e50f462f18d688787181c01740f58476366440f8bfd0b1e208c39a81c105e61afc5c28bf307620bdc07a8817145203cc3c583ad87aa00ba1d3c28d184d0dfe11282b706fe144457a437f90821cd428c82f486a7005450d433180060e1217dc2c912ad0a5616882d3000a0bec01a8294865b070c195c04f0ee50b9e20b9319179a1a9c29c81d9029207fc0024265833a195c0024263872a12ac244425184be3182125c241082a103c56f8b3a8423105c6e281e5914e22020dbc1db2421065e38d85af03b64f2476f40398072393a0aac15b1ae502de006867912c5014e06f8900800719e433b8002803f104c49a4003816e194c02d800d13261a4c00f898d12c60a0c35786bb2312055429788e1000624d441682b70902014a001c715000505560068653003e263405b84af0962016c4c9896305061abc47f822d0e6e39dc085c693060a373c3a340b78ca6016c0068993003e258c14186af0d76042c29e91890e2a02dc00190ab11fd02de329805b1c9e20d439a882f173e1a4c00686af126a450c4528c311a820adc10c852f016e3f8a085c00d1a61038615b8934814f05542e4409b8dae3932024c0451839003633d810b0d7610940538677032e0384015800d0e2a026c108859f0d5a09440248b070ac62f9c0db8e0303ca1b22024c0a70ca6065c00687150422167c356825118f21094085867701c200ac04d86bb0f42016c3008049002a20ec54c8fb507c5084621280a7021619dc0cb80e10056003404d86bb0ca61e8402d801f053a12b42d58015032208444178b9924160cc48a0412d828e02a4068409b8e2a39a40a8826301a2026c096888b026a0c8c32f90cc825b098c0a887150f664e5a04dc15104c6034438a805f081e4e5c866853b07da0fc41a9832d2309003604d8197001a042c070802b014e19dc1108265272e098c096409b832e003408580e10056029c33b842504a2088413282c307a23744148809a81c3029c0cb867702161aec21286530f42016c070852f053a003421084ad0496177c7da882f05ce3a4c1988a0f0ea50b9e053865300b6109433b80e1053a065c297800d0496177c7da882f186a21e40858ad90b4e16cc734875d126606bc4b0424b832e029c297800d084a19dc070829d10f2042c329805b12fe092c17389c715b2169c2d9893d1cd206bc4b542e79f6a20c45fe882f17321a4c8e085771ca1065e33b810b084a34342128677032e038414e84ad0216))) (q (q (ReplayFast.packedGroup 6 0x48c19645b78ba20dbc4db80f5053a26d46268db5163e17c2295c5d106de26dc38980f513660a744da81290c02207c40b8bfd14fa14ac29b83f90c7619f46da452b8e2603d44d9829d136a03cc44087ef01590dbe07a89b3053a26d409486010ac6247c17786550d5e169c14e89b514e61a8c40c881f102e2a645fe8a7d0d860a1c1b740f582521c6c07a86490b9226dc2db84a50a6204a4271852b1372187c5e6452b825203d42e489b70b6e129435885a70e36180414e89b5157214ac89445c98c92192c38d85ed10ca217426a814f064214dc0dd813707ea00122dbc6b10b4e04a407a86490c96174438d829d136a29cc295853b149a14e401a8dfa8a5703d4094829d136a053c0a485f70c36172207ac29d136a14ac4bd876112060f4c07a418989d226ba07ac0f5094a06244db852b12f61d8420b871b0ac6247c2db881915321ddc2f985e505ce13444dc81d9188619ac2d680148be706244db86b1053a26d42b1891f0a5625ec3b08903046a105c0948601236a0f7c2719129137117964c6829d136a240c11a8b5711c916de14e89b50ac6247c295897b0ec2240c11a84170e3631344dc82e707be1206240898c81eb0a744da8563123e14ac4bd8761120608d420b871b0fc223942db80f5189a26e423982e7131903d6295897b082e1c6c3f0812901ea0b9c6e28e3b02920e0207ac8e5053a26d44c688190eee158c07a891e8b6f14ac4bd84170e361f84472876112060a744da85c30b6711cc4c641898e360a8c14e89b5099e0622151c2a30da510be21788188a4b1c6c69487b685fb076c313412985fa26cc2d9871b025214ac4bd8309882e16b4330419782462302094c12905fa26cc29285b3032e240c14e89b506120f4e2e1818886130a744da8309136e04a417e89b30e3614942d985f7029e0c8432c85d10d62169c1e98a728b670c244db89af0bca0bf44d9829d136a161c2c4897b09da240a292c2fd1366149420a903d12a114ae14e85b31369149613f82fd136614942e8852b135e17dc14889508a570bf44d98129053a26d42958903148613b42db88e48a570c244db86b1053a26d42c491108a4b09fc17e89b3061226dc35885a70e360a744da86610cce15ac1888a9d07a7129429d430982520bf44d983090e360a8c29583d30a4a1964190452b85460bf44d9871b03ca193c36944fd8b122d22184c71b0612217426984150bda14dc188866686131c6c18483d310ca196467443d3882a1c6c7db87b70cbe331a184c71b03ca1b4c5b6886485fb0a744da8309136e19f44d785d3175e0c244db871305fa158c48f829d136a08d411b890311ca08ac3f04373853a26d427e89ae86df1aec7fb829d136a169c7598ae506e60a744da863109720ec44c6863b0d0636d2184c563123e0dbc29588191532342c5e08287094a0c221b9c1230e6e1ca43a38771108a0f4c82481c286df04a44dc8709118606cc40c8a991a1633544a84309853a26d42d382fd0c62158c48f850f01e614ac2d88819102e2a6453e8bc116fa138c2998151061210940168a770b790c261b988e485fb0bf44db830913720dbc295c5a70c62195a1b7c2fd061226e414e89b5136e169c1fc863105de03cc40f881717fa29f42d885d518362df431f90490246070c1b7876e861304a438486ee83670a744da85a70c6228140d98d991362059c48142fd8e262c042b1891f0c0e24e414e89b5043e04a44dc82fd05460a744da871307f218c43218321029e14ac02386d30be616c453b89ae85fb18c41fc8607053a26d43368563123e24e410f87130252075444082fd0c860c24369816d0ba2060c3468abf13610bf617e88e50c72217217ec63107f2181c33687130252054412f82fc8cdb158c48f829d136a24e410f871302522544149867d0612324a303c713053a26d42b1891f0c0e239411b866d1206163c54689b9189a19c640c8ac50cfa1d544d7466d8c0e239409482470c7205b6389885d1b060c740a7816c8c730a744da84110b6d181e38981290492054417ec31f05470a4c4a84129853a26d42b1891f02520db410f8235046e26dc49c890311ca1c4c56f815104561f841f3853484571c4c26784d51102134c15187a2825308ac336860705fa3fe44dc81290c72195a336c29d136a181c4dc82b301e61c6c4d987410caf0a744da8c4d0cab13a46da4639853a26d41598563123e143c079881714fa28a44a882c3127239e48ef88c9111e054431c4129853a26d430389b905fa26dc7fc81290566158c48f850f01e645cc33485d10ad629cc62684a5102e29f451489510dba0b0c27189390a6e39e48ef8151111e232217ec1290e2608ac17e89b322e60794327d3c710c90bf61158607137204a415982fd053a26d431887130c9e205c6268d991b6a240c9088e0c8c9f0a744da80f31e6d0bf6389885d05fa134c29d422b8c0e26e4159822b0c222542321c4d3078a1b4a308c2c51bd108ae14e89b501e6103c20589b312f6163432a41b3853a26d44d98d99140a1a8c48189b10d1a36d2094c607137219b433e89b9053a26d40948657136619b41fc81b3037e0acc2b1891f136e3fe440789b10c2221b449c822b0b1a25ec205864e845703cc6268819103e205c3bb8bfd14fa28a41158643156a39e42f1802e8caf06cc32b466d82520fe40d983090caf103c327c64f0009) (ReplayFast.packedGroup 6 0x4e402d8dff13261a4c56e896310f20a0c67086a884c319ec48d8ad9066108ae33b8069001a08ac3298260845701a40068677132226542ef810700161acc56e86c1105e30d45cc822b04c32b648c4422b80d2003433b89910bbe0b6442589930ada3114197822b0d32262a115c24f05b2083c42589930aaa155c300835520c2194422883e71e7d088e110895a8413016c4f041898e220a4c1648eb10dde38f478b41558922281207fc7d10db103d6098818480370b3c37e801b026a0be2005c29d136a002c01140e5857213e2005c29d136a0f0c005408da13a1a8a03ec4ab0d85002e005826080a33394502400b80a226c407a8967053a26d400589b30aea01f44d7808d053a26d4340891f04620dca046c08d136d025e2da8154801726342de800b131a03944db829d136a01444d8856f011b0a744da85a71879014614e89b5133a023404b805108ce2394126870c80a3025c005898d01ca26dc35885a701ea0a7434189af0a1e26d448181b30b8637544dc8819158a2a6414e89b5135e01440c8820916c5025e046898d0d0626bc14e89b5136636d407f8189012e240c14e89b501ea259c4d9823b1baa207c5fe85b10ba62e1204bc95102d216a400580f5012e40e430583450822049c18c908a812f0b540b485a9012d062614e89b501ea259c4d98683135e26dc7fb85a70ffe062207fc29d136a002c4dc80ff136e169c097cf0d140103fe37d8acf216902364c68683135e03d44b38939011a1684097408d931a023449c89b30d0626bc07a80ff12cd02364c6800b082e03944db808d13721c1430b86610d4e069c334420984720ecc2a141b3882e1c142b2412f936603fe265822a811b03d449c8bf701ea259c14e89b5044a03cc343872f123d002e07a8967053a26d407984e301fe267409781b313721aac111826104e626c42d084e9135e002c22c8467167a263447289030d0e2e0448f8eef05063aac5fb80512789002e07a896709c6002c09781b31372088c358826104e626c42d08417053a1aac07f881714fa2bd449c8507131a387467683f11dde001410a820f1d5604c4104808b011a09ba139c223036626e427187ad0b4e0a744da8c4d09d20b72130c29d09ba26d20d9c12f038a2542097c99d053a26d422c898d025e0626343891e825f062409789b9179a03d44b389b301fe002c4a88487136e4bc454d81b2831303d44b389b3127209844db84cb0311098614e89b501ea259c112812f13722f344d980ff01e61bec33e9041135e36d44d88cf7140108ae33f89b6825f04bc111c9b7053a26d44ce84590cfe2632097c29d136a26742d3822308b204bc6264223853a26d44d984e3170d06d633185230cc905fe16a826104f903fe07f817f05b625420bfc0ff00c221ea094c6b515e903fe09b82b30016138c07a8967053a26d40798bcd116e26e4175899d07e203fc4d984e9135e04a40bf8903047644b46ea417f81ea259c4dc800b09c6088c15588171e7a26c2094c29d136a16242b78903055626c207fc29d136a002c2718631025203fc2c78db50aea240c43689b0825303d44b3829d136a08c448f868708f103fe14e89b5137203cc5e1400b87ea002c0dd8eac8017180407a89670a1e0a744da80f3001626e45e6899d0c3e188c4d989b10aea03fc4db87ed0b4e175423186a31bd6206440f8a99148227fc3dc40ff853a26d407a89670cfa26bc94c82988017002c48180ff01ea259c14e89b504761804271834f12060a744da85890cfa26ba07fc0f512ce0a744da823b0c02138c7fb83d32251002e4a8800b025224e4271860101ea259c14e89b517ee1b7c41e8abb036a20ec54c83f50d6a03fc11589b702fe26bc6da8b630c3609fc696417f917a05fa115c0f512ce138c33f8bcf1d1d06d614e89b501ea49044b340ff853a26d407a89670daa26c4312862f036a490407a8967053a26d430080f30ade15ec4d7897b0cfa1a6c4db85d10bee062c58584a5123e2ae407f827282531b541b6812915d20e02094c169159a186a005c6e513721ad437289b90c02138c287829d136a03cc36c883d10762aec54c87f902521c3c4db85a7189a13a44d7856f1362002c0c886c3133a29841d58459047104a6300829d136a1b944dc84e307ea03d44b3899d0d560e04316812922521164097c07d1b6904a614e89b5044a08ec11e832c81eb03d41158129025e0db61fa86ab0c550cb649c89030a562392115c29d136a2674115846711c908ae094812f179a188c4d880f513660a744da81b50dd61c2430081511eca0c8c49c825f110a240a097c563123e0a744da822b137204bc1b6821f136e1f6c49c412f853a26d419689b1025218040978bb1135d04be4ce822b025e26e2196c22b0b5626e2115c0f5136608ac4db85d506dd0a8e124885684570cb438982a3053a26d4115815111ca133c2d9422b81ea26cc14e89b50b6e08ac48186711b3108ae14e89b50bca133c11584808bcb1c4c19682a28b6f1c4c19686d501ea04a42b1891f053a26d410f8235046e24e448188e5218e08ac3db85370812001456f862d0a5705a4774432d853a26d42b1891f0ba20dbc4db8713065a16dc11a8237120623940a8822b0a690cb62e8836f136e03d44d9829d136a04a430082ef01e6206440f88170a562b145fe8a7d029e17c44d78db50eaa2df460d863d1e02)) (q (ReplayFast.packedGroup 6 0x4e600185c4820f000c4f64103925612a449040a7814e158205ec56f04d102ce2dd826a812f000c026895a80b32f34575404d830a0164026804f838a008a026c003009e0b6410a805902d2083c10b804d023e465c0f186a31032207c54c8bfd016641845618601012e1c24081878e812f000c0598ac3009a013c16c821500b2083c10b816903c61a8c40c8a99158a465c01b800b012e1c9a059c003009a013c16c821502d60164107821702d2078c351881915322b148cb803700164c845e68f170166025e2e08e8b016232bc796405980060b6410a804f02d224340268ec71396277c13e80d5006e047c02c81e313b202f48308ac30c02025c384897103c231ec34388031b0e132204bc00313b201340f18037012e002a05ec003023e013402782d9042a05ac13e80d513be3b1c02c89d902d2078c01b800b179a025a02cc003006e002c0e286171382345c8308caf09c620a44d387c900b1013e00180bd009a0b641078217042a047c13e816f1d4e013c2e380b313da05e48a380e9105e040e9aa91d481d3000c5cc8abb0d4602ea05ec003009a0b641078217042a00dc02e80f5017a06e4830827504fa09fc18781f5020609bc34480e9011628240e2851f232e27b49b48441065e14fc02b87e3103e036a07ac05d00c20b6401b817f2021015e00189df139643fc982404f85b2013410782431d4e08549e781831df20714027932108e2015c105404f80063a9c0e282d9041e0934121821502d2085c02681fb006e002c08f90610c3a001408a80f5002a04e44178abb020e43fc02741078d46072455e40f5939a041c4ea404f800600dc00586d5023e277c76389d312e2270468b88ef0d8604fc41888750ffa0e5c02740978006047c4ef89cb13823dd459f404d809a2f6a02bc3e70cc9013616c8185041e0854103804d00ae05a40b580970426001434280f518920c3c5614057809a081c16c827d030a083c10a85c70a921a146248ea7061e416410987d4809b081c0c28057009a025e16c820f042a156c0b58be5061e02ca026c003030a081c16c80571df209f408180d504fe083c10b8215031a00dc36a811f0b8e03a40b780610372152c80883a520c20c3c39384e30a3e148c1e686831cba013202bc00305b209f40818185041e015c121824d1d4e0ac409280971c2504960018cb280af081c16c827d01aa09fc0c2820f042a084c02b85c71e524044830830f09c60b640c2820f042e063401b86d5023e1a14341804d98de01340fb405780060b640c282150426081c13e820f006e05ac0bb80050d0603d4092805715860cf41a0830f083633742998726842701840b786210f064182103c185040e071416c8215042606e45049060842705bc30b8a170b2e41841f89321203d081e00181c505b2083c1268882809b047c456881915321b145a38cd9009a33320fbc003006e002c4ec90ff1b0e314c68541e180063c1a0c6c00313be1a0c8e2418585b209f401b81e082f3000c30089df05b208541078f29042e187431089db13aa398c4f841778a9e1a146ab411f8fda00dc8b54107800618044ef820f042e2ec205bc11f057d02ce00186ef09b21bd2034c8f108ce26a202dc61f000900fe60289a0802705e4191400380060882006c0370015000e33a8069001a0dec33a8069001a07dc001867911fd000e33a8069001a004c0018679132500e641e861516cd000e43c803907b6086c001867500d2003405b801321e241d433c8107179e14545ee81770f0225dc999818c800719d403490750026000c05b820700b602cc81f883b153219e401f40b7830a02da0fbc003030a19e40fb8c7d12d107de33c83e3015d000e43c8013070a000c00681f70cf202ba0fbc67904260e14006801310f2000c01c9075020e2f3c8dc906b0cee07da109c879070a003400980030ca600e487890750cf239a40838bcf19c2264c2b58a94816f02dc1c2403f801a41d4083803f1319081e009870305923cc20c2c3e30cea061429e8069002a19e40098993020e2f3c01c83db040e016c4528878840f01a40838bcf002600e487890750ca62b747b64185870a00346d9411d8a26240201fc995167e263a009c67907c60e1408e8963020e002c83a86bb040e084c329898f15ba08ac00989950baa2cfc2019003106220a44bb83f917fa1f242d2880b170a06fc47f8bcf131600fc58c848b08c20354470802504ce0e3c2af818514b908ae2cf843e842700e41ed811d12c6016c15b8697020e19ec33b891b002a0a0c10993c4840f04744b1810700720f6c33d891b040e016c34b8bcf1059081e103856b087d081e01c83db0cf6246c08e896319e6265208ec11d0456081c272422b80720f6c057898b0d3a041c5e788ff20ea26546f18db2823b25dc01c83db13161a740838bcf015e23fc83a86771322162c5bb811d070907862df810317b504e665786c312420a0c4b440398cf200e208dcc39168900e6083867500d2003401c896303c2041c33a8069001a00e44b1841d00b636cc1098d3b179e002c35981fb15ba263c08d882915121b144ca827f0e2e1ec201cc22b0cea01a40068db311fe041c00586b310f219dc8428995027201a402d800d020e002c35988ff210a265414182ef007210044bb858b002a304201ccadd045a00e2115c675049e08ac386810700d20034057822b04c2) (ReplayFast.packedGroup 6 0x24947dd89230ade03d400686b9060e0eec21c892b05a200540814439801a10e4210867f123510e60bc89251f76248c2b783070d462064409800c877705e449289231eae2ec2183c91501ea05e4061800105b2008a168c179124a15bc495800125ae3b4c5b1410394e60714081429582f2143c01140f59f920a5438482d1179a03d448a42d1852a1c245618914852b1c240bc829505a20b4c21c830711ea0fdc48c85870af6248c492861716590c1e0bc829505a20b4c21c87090b2615f448c8925082e0ee45e6909485a7025452183a485a30eec0bc8fcf0a250a560bc82d105a63f0414a809508720c1c49384510a261634310903b12310c1e2b582d1179a3f04169870902f2187420786690cc20c1c0ed81d90a6e23d443485930afa246421e8924852b0b445e68fc10e1205e40a8850d123218e42078537052a06dc1d288f50b2610e231ccfc105a22f34286891902f2249c2c683bb9f1210e448e817909be2f341d280950e12100422c81d50776246a286c40b1fa510e621c86a302f10cde19b8bcc89bf0e9438482d1039e100202cd0c700b110e640c800d123a108c40981788807119c46b4401842e392404a43eb83ce13621aec0f31461066e459843882c7259410584e90046119c341841711ba337c012868707220d1416084d1008e053442385331dde07440b1819a8583337c1b08025082e38740eb82c10356199404588530c35065e4b28023018634bc2008917046e23740cb846312c216ec01284171dca06742744349829a13142994197a3ea245c11b88dd1a5e030c2008023042e065c2018965004a04b4002835d065e0fac1a484e887d703cc4b6896f0aea3bdc4b5435d88160e241c883f306ba0fac67585b509be25d4830894889bf25b44b5896f10de290441f8d0909d212fc24c41978186008c48b823711ba085c6978025025a25bc1aa8965088a137c1c4840b032e001226fc40112da13a41a4896b065e25bc07984df188a1f7433f811f1681137e2e9896e890f13748eb42638d72098a1adc5d506b50b6616c848688ff11fc28644db88fe137a250c47f09b5002e250800a89331264005449d893a002a04cc09900150e861d0800a81bb037400540e381c6002a1cfc39f001513fe27f800a89f713ec00544c5898a002a261c4c300151306260800a897f12fc005462d8d76047c50e45858d76047c692430f8d76047c505411b8b0a046a01cc6b10071018e18780628c571ad446246158d5e1852313c6b31b55189614c865c82171adc08542f9859e0be2311c71b0c8d187e2d087a68c0f010c5d445f384923c3a2f2c9f103911416282817e82bf057c0e445c79e5a07222e2c6971059170e14c928284c7108413145c18d2a2aba101cdf304050c1635b83048b7f1c245e345bd848a1cb22dbc69514a916ce3898f4c8a1716d428540198b5200620cdc5a9033516c68c581848b4f0b2c7be403d85be00f20c4c1c503110a8e56f82a2890f071424345a58b4221ca2cfc5a9195915b62d487248ad31c1c587421984322d321fbc70707ed15961208bac8ac718643e9455f806a21522abc59b149d1556389889885bf16a416f454b8e0e3d9a1cbc6b9072d15262da93248193166c06441cb808a072a2a1c567027d035e06b81f48a5715a40b740ef81de0612246c48d03ed148e6bd81f68a3f1be445f416182c205fa28ad2470391144e65e81788a0f22ec0c244e9a56a082a272d24502dd13767f581c889b3302411144cba38a0722264d16d0319131e940813e8957453c0bf44a3a406082224dd2f702dd12469048208891f123c0e4448199ea082223cc9f303ed11c64fb817e88a327f40bc443f9a0e084a20dc33d1bb1100e4b78197880249142ba8d2f01e6030c0fd821712ca106c5df8a41107e100c90490bb21d62e4476481968837100492285750835107627b88c08837030c69789650802491410b84032412112498f440382ca41ba200c917046e23740118d2f0186085c8fa83e3804a04b41f143f18c363b3a1f1c169004a0f8a01bc0250b5200da1f3c49b00150f8e2d49055006e4de465343db8946002a132c8690a6100de0b48bc9031e3aa463f40019f920004061826507b64072000c3c3248a00dc00083d32411099648e8917078608f446b92451a5e030c0058265125a0f6e026891484cb037c41e846317322464012826506aa1b2c1e9c9271fce0d6a132c6a116d1000648b823d11ae34bc0618217123a3f24877891d0002009409682651fd10f0e49581c9046225ca001c0031aed0bce00182f28187000c06143a5800628320f1c00303c50e160018a208703000c5194101800604021bdc0031a890dce00187c486df000c709436d800638921a0c0031c1902ee00180ba80df000c03743318006131a196c00310bd0c660018ec685d7000c8fc42dd80063de2000c00300010b6e0018fa4857f000c65b429d800643fa14cc003233509ce00189fa84df000c8e4426d8006463a135c0031ba509a600191f084cf000c87342618006451a127c00322b1090e00188ca8457000c6cd4221800635d210dc00304dd084e001890c841f000c4e0420b800625c2103c00304d907de001894283eb000c4ec41e180061c720e4c00313bd06360018984830b000c4d34183800627920bfc003132d05e6001892882ef000c477416f8006274a09fc0031395))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10dc7279028886f0154075820b0d2a047c0e48489037a13d427b882f0f7a088c20f85d10e8e0b5451281a91cba05e4041843708ae0cbc236818c837b1b5411182eb04fa038c00281cd05aa09fc1bd8601037a000a244c695083e13bc11182eb09120a14512862b1d0220ea244c4ef08ca2fac76c882884eb17cc0bf8185083e129402a86430632147c261820904da13bc06ac6b90ea61f34245848901aa17347b982b304e9195e16a82228be70b2c32144658d2a1c02075c64308ca05fc07582cb899e1a0c18c40eb8596190c38d8da901d516e626084c5008d169e1c783f31dc914860a4861a8a3b2b0c1114465830a0b2c32186a50e360544548830d88ae0632165c64300aa174416583190cf61c6c36988810a4214740f281d907ea2b7c19042cb8cfa0b2a17ec45702fd0b2e02a809705fa16b42d7802b061a063432180550596074c5a7805d00c2061423f845702fe12fc075430d831a190c38d80550ba2061422b817f061a001420783f51b7213443f0836e861b0dbc124812c85fb01542e886430e360c4456f82fd061a00140e98b4f0cd61474075c0eb04450c4620783f50cc10c3638d805f00ba140c57485b9061217cc1b742fd9bb61bdc098827584fa088a103c71b05f903ae2e8865100aa0c6432182070ca2013438d80eb0a1216bc0ed85a7176d03ae81e871b02ee061407581d315c216b423240eba07a1054328804d0e3609d429b8149062203aa13ad03d05861c6c13a830d15ae326409a85971bb509d620a8ae10cce3a7c77e4207984e0152075c71b04ae00141f483f50a610156357868500a9031626084c5154e0312063c611063d015613a86430446031c357867d03920b4438d800d041203ac0fb85d10d8a015426084c5207a011c0ec80c50ad6165c2d7816f0d321e12062c71b100e19ac3088cc680ab07dc0bc80c7001a082413a864304461abc33e81c905a21ad4348817f0ba21b2415982070d9a05dc02a877b14821b5c32b8ddb02de195406246d78e3613fc0a485348d9b1c6c0a886cb0d9a001427f82770a6e105481e46cd82a21c6c0e98dbf208d1b2e20784fb0a6d081e063800d041207dc36482bb056605e413a864304461abc33e81c905a21c6c2e8827f050e28943a383cf040e05446be800504ef038c13b42078e361b2c00286b10292081c18f46cb801a074c18e82071c7206ea364c5d10c86088c13a86af018e19f40e482d10d8a07dc006820901d62e82362c1790e3607dc1d2821d0b5e076c0bb88070c22290a357c275018e088c32185d1063210e4261865084eb031c0068c7903ee190c2e8820b057e09d40bc80c30d5e0c6421c84c30e1e1b4c13f88cf1cb61dd2357c1f704ea031c0068209205605e4356c413041509d634086850631031e0638275205610e213ac2750416088c06381c90d2205fc21086b903ee190c0e28681041231e40bc8bdd0f024d22336c1cd1d0509d611180c703921a440bf84210d7207dc32185d105261c4c33e86810da610e40bc88810312099c0ec820916821dd4336815104e919b66be832104ae0acc3008f7307c313bc0c241159afa0012063c69102fe108432185d1002a0b44356820918f21abc10986c50e36031c08a814f0292376c0b78fd50fd6336c435857f06aa063420b866b070e07641f041158d2205fc21086ad18f21ae45ee869102fe1d9c08a83c1831a05ee22b8184822b1b1432182d10d22088c0bf8421002a1ab41048c790d5e084c08a80c70ba203ac1e0855111621fcc39d871b0bb217541b584170cda165433581bf02f61a3e0bf845b03090f060fb8421041231e410980c70e3605bc1e08fd5207a1fac6be8cdb0afe06343478308818f031c32b43c1882a05bc38d821308421ae4335866103a62ba400283f507e60f041c3818d0afe41c208ac0150d5e1ab463c869102fe176421086b90d0a40a41d2828701063f82075c2d10c861c6c00a85d10c02000c2cb8ddb0cc6198408a81d9082a1f4402380eb14491b1635782130d5a08242ec81f7041622e481446af8d5e0612358c5af0e36076c0a48ae11b391abe16886ad04121a4432184ef0d5e1ac235ec2b314851ac610484ef18f205fc21086b908b605dc7b982b314860afa357c6ad18f21a440bf84ad08421ae42e686e08d5b0b44355c223038a190a354c86103ed1a9622d81768d3f08740bb446588ca063234ec61104451a661598321063a05441034697a07a088a348c6830d1b19fc18c4689a1e20bcc84d467b8526088a33cc07b0445190e3218182877b0f6c24e83bd14cd09d69848176837716bc5db8663037609d233bc1d7147919d60bf8671830a0e1498e466d8d0a0e9232fc67d027d190e3218683027d19764488ea08caf15ac2cb86568cb30e4c24c465799b605ba32ac41f0309194e38881db10362eda328c7111ad9106638882930ca237b43698619083119463888af08c9f08cc0bb43cb82de000c1e592ca8c97026413e464988460612323c17904e608ac76782128c8714f418c85938b2618e633f817e8b2710940c1450d8e92269221ec6831a3510e60fa85d3027d0eee37d870a860f1be454f42df947e2652168c5d503e90a5614a82d1124103d614a892101ea249c168c1c5122903d607a8fbb124503d607a82d1175e05e207ac10301ea05e410b80c31a5e31fc16f8fd085a314f48fb410382f2) (ReplayFast.packedGroup 6 0x6e6164822280b71c1c0ed8edf100e016a0cfc4fb0931063e38d885d054a0a4c4329045082a494c8408ead0a4905c627185c282db05b426440d181a237dc29a4009801213240fb816d88c6141a038c09308d612aa033c87d0b76076c0dc80710c32006202ec5bb03b601842068d6700e100260fb809500460e9401281f70186085c0a8800901a60a9c208816d00ba251c3848401063e0754086903d055d017636a805d03ee08d41d280c3042e0a9c004841102da00940a880d3161a019c0b8938d083601da0b8c025161a054460781350a5e1232033c3a5004a085c06181510a0e07dc004841101a60df40c7804701221164255405d874a030c10b815100ba0b4c1d28025018607dc004840b042e054402e800502e216a41c68067067612320b8c3a50186085c0a8817100bb009402e4009812a08d415383a5004a030c0a882170562128c0cf800900bb01746074009804a2c340a88df7004a0544069800905a705c40a8802506be019c607419f804a05440698b0d033e24fc2d48ae7031e0e3c1c88c0f05523bbc1f6852f021e0f1c26d85b88563025406184df179a3f4a0cfc02502a2034c0cf81d505524acc2da8303071e0e440238327010d0aa638988810a75067e0cf83230b6a1c4c95942a7842e0e9401280c302a237945864009804a28dc1c78389021e10ec2da8009106d08d604a83a501860b4c8da8cdf0a3621f210dc0dd0015083623184c883bb205c53e881f17fa20643fc8ac5084a0dac079860518322df409191030ba614fc6258f010f4a33e20dec5790aea084a0d8c1e7046a10fa095c46711e103560fa81c9070a33f202ac05508720b44815405580aa06a43558209030a107c09580d509c6064e6a3816e81ab04ac32180eb00aa19f410580d50e0a1a0c0bf811f039208240c285dd02de064c1ac82dd0595064e0b7811f039217740c2820910d629045cc883f1d920b2a06ac64301aa01540c28e3b032506a6341817e83271a0c0c3c2fd031905ee09c839f06524c8c02341398132127202ac0d501d6190c2e883190e1e1b4c02a80610cfe05fc09c83f502fa0f0209cc40f0e1e14c202ac3190d0204ac2e8864301d60c6438780d50da605ec02a851f0c5e04e40bec4170cce19840d285bb03b904e609580550c860c6428f817b0c5e00142e880d50e1e1b4c0758139035205f420a82a70cc20b5c0c98187041906a62e8864302560c6406a870f0da6015428f817b0c5e06f4333417b80aa190c18c80d501d61a342e880c102bb06340bd817e82731c3c09c804902f9030638784172102057434d8667037203020aec70f082e42040e881b10183105c3878681042a083410d80c10a7504ae2e8864300aa03ac09583190b2e06a4154815d00be195a154c61b1d9e3dfc002840f1e6a19920d4c12b0632165c07580550ba2153c34182a90352011419e42a982560c642e885970a9e0154321805f0fd20ac485f82a904110ac609586170412174418c85970a9e017c3f482a98446017c09583190d0605fc0ae81c901aa38f424c837b0309057609583190b2e072407580550ba21a0c0bf815d0d0a153c154877d009a08240d4805f05ae09f40c2837b01c506a62cb861b142e3dfc5848dbc82bb04ac18c805503520ac430d8ecf0d0a0572158c05501d604ac18c81a90d0a0ac21bdc4ad09110ac602f82a905620bac839433d8b2e186c7678a171efe2c248cf836318d909d6002861b1b1504ae31c80d50ba2190c38786d302560a6c111412b8ba20354321870f0da604ac0dec41502fb40e4111412b8ba20354321870f00aa04ac333866b0c36156c0938537026e2b32095c5d10c8603ac38780d50da605ac0be81d1000a14c4095853a82fb174432180eb0e1e4dbc2d083c082d7018420786190cce19840d285a303b9035632185d102d605f438784cf02fe03542b183c081ab190c0be84c3099e05fc0de8209094a44341f0842101a905f6321816b081e03ac02a85d1063205f40d1c06100be18642cb903b142e21b4332836303ba068c2a7868314b105f618c86830c8603ac0b581bd063205bc886820900060cf42968275031a07242ee86b5079e082c0bf82cb02fa03ac0b583cf037a08240bf84a5221a000c18c86430a1e1a140e4820904160a741bd8eeb0572115c27c427582de06f41048003221a07242ee80eb0632190c0b5840f079e129410580550a1e1a0c2d6817f04460b2c3de82750d0a05e414e837b1dd60acc15c8809070e13e43ca86a4870f0f3c03085d1276a13e43a38665083e28941f9808317120e1a13ac17f04ea082219ec1c90412103c25285d10d0605fc111818508ae06342d68309100e0fcc19e84650d0a0a7219ec5ad0b7206941c3827b067a0262165c82f107a197213ac4211fad06f6321816b081e018407580550ba20034382851f0c3a0c6446186610b5e09c4341843682d7190c165827500aa190c23681bd0a3e2f3430b831902d63ef20dec64300aa09d427181bd02fe061420f84a5041209b406a44898d7205fc075820b00aa12240e441bd894a003426185b9041209b40de446d8c8609d427184a500aa0984236800d098616e40de820888db09840bf8185083e138c35580d5041109d6321827504121c1428e8054886f011402084da84eb17cc13a867d0392047c29e818502fe1294075820b00aa190c24484c10b72)) (q (ReplayFast.packedGroup 6 0x13040bd8498841b015480141ab80d60a9c107416d80aa18ea09ace610009031e271849880d7141c1068009043e24541d2806b04fe02540618217018e24840a88cb50266434c13c40c78012087c0634133804a222c607407782a201da02ec01900be0172063c45f123901c638992110da60754440406b8012087c07a892d00d647f4004821f018e24841d280c3012a01ac15280f5004a01c47c940cf981e04d4099860b008e22d4031830a818f0e94004821f01ea030c020806b0c02031c7bd8f92818f01ac004821f074a03d449680c70b4647f2063c06b0012087c170406b8d4201aa005c49d1ab2002a038c5a5003101ae1d28173019e085c06183a5001203cc10f8071062a24ac07a892d012a05440b6806b1146047c0d584e30db2031c41d416d81ea24b426881d502d906ae04a80c302a214cc1fc8fe7191505b625284d11dd62454159828f063501ae0d5823502d9019e033806a862b05b41d2809502e6030c067871311690b8607a8f9285a71c4c26186d28357002410f891d08be2482063ca99062901c6004821f1f7212aa020c09500120e940618217008201c40ed81a104a206ac264821f0652248438d82d305c2031a194c1ab074a030c04a80710082085c0ed81a1054906ae06183a5012a01c41288041098e17440e481ab0652083c19d800d1f4232ba19dc0c3074a02540388251065231e4251820f035607240208179023e131c2e880090a8e1f743f18c3514fa20c430a86d90a22310a194c0c3074a025403882170082076c7c780350e360b4c0a882511b7e17f2170c15114f617f20d5c217074a025402080710186076c0d0832f00de06ac38d81511f1e0b4c53d803518ae011a128c1db10ca1c4412841ab812a01c40208217074a030c0ed824f034300942dd8b030356068204ac009012a1a7c0bc40bb8fd602ea038c071008217d406183a50b2608760a8821d0be90b1620f8638855339145628a99247616140e7c0330f520cd42a340718082002406183a5042e087c07a8071039e3e1c011802502a232d4607888b026a0aa401a830b23390aa62d485350a66018c208830b0bfd073e0208009043e0e9445180c3039e24840a8821d8e260b4c2fc83c50551073e004821f01ea24b40798041098e174428781cf05c22df20e7c83d186a288a038c009043e132403881cf074a030c0a8871305a6220438982a90c0e0f1402341cf808217d203bcb6107fa01dc1af841a818f11bc255404180821a0c255407188ea2482020c50708b201c40bc804101860e94004821d0bee085c0bb869d0296076c18d8291044501c60388c79094600240bc821d02ee01042e883a50186085c0fa867d058a07840638145000a073c19d882914fa0ca219dc1c9023e1b0c111827f0c220c72063c67d00e20b140f081c9023e01042e880c3042e0cec41d8a990d86088c13f80c6867701c416281f518f2128c194c38516f90b1633e81c900e2047c0fa8c79094600240bc821d02ee01042e883a50186085c0a88329000a073c162883b06761fbc18d433b844601c433e84a30ba2072401a8217018605e408f8009043a05dc0a88041065200141d281cf058a20ec0fa8c79067640f2162ca990d86088c13f82c506350ca6038867d094617440e4832904fe339c4148a7d035a00d40048179043a05dc061815103ea31e42fd833b96fa0f1466843298186010403884a303ea19f40e4869d0ba20ca441d8a99044609dc7da81a88653088c13b8d01030903660048179043a05dc06181511532310c11184a501b209dc0898fb509550c66742818480e319f4061804105b600240bc821d02ee17441d2821700e20bb610781c9001a12a408f8109830a099c534407182a21c24191855f039e00145e690828083174400483a50186042402080f5043e08740bb867d00e214040a8870905a60bb40dc86f285db14041f4937f0a6d0b4e0ea81ad242101c600480f5043e072408f820f00e20a9e0c6845d030901c6006806100be1a0c25580710c4240ea038c4a7084243c47b640418212128c63c804100e207d434184ab0d6a06146a68b7a80e3010403882a588ea1322038c041012a030c152807107490a9608488a30012087c04a804109460e9406185f112560d6c492859d08ea132401285490a162b6c02340418d060102022c0250b6a102c5b08d151a21010625580090082087c06189210cfa24ac04a8151094604244518c7926b20a9402282a6856322a44054045812a0e94061854908de1322020cc790946042400483a50186085c0fa8179041e08740bb8151008217c40e487210d0612ac1528045054f011c9bf84090a65011663c85d1008a0754164818b14be12942568658808713bc02142a589c613ec021c4ad19f901060848043008219f42fd4251854a0942084c5d100120e94061821703b616bc2f385f70bd2042415382b102f2083c10e862302ed0ac61d280c303b6002410b8095043e188c49042a798f2128c08f83a50186076c00482a7012a087c49580c30296128c030805f042e2474158883b1532310c3618ee7094a09fc255811306360bb483d80dc85632b4c1598915207a0c6a153c11f042e05e40e4821d02ee052c15382b105930acc34b831a8563143c1c281850dba4f1441d827f153211541118c4302fe03742528112854f16440c24109842e03d4383821f0212) (ReplayFast.packedGroup 6 0xcae93280bb0cfe0b862d084170e1e0494170802519be186c1c8835f0cc217b41a84329902e29f47ff8cb88637499405d85a10cfe105c387831581ce0a5c00282ed8e1e04940a38bf90a761b4471e42e18b42105c092802519be051c1c8835f106e14ea16fc4c305b7038c27f849c85ab1a8c164c459102a4bfa162c6b9202d0a9e3158736851f3dfc2b08b0906be081205dc67d017509ce105822f04e608ac1478176854b1d2c3a387290bc20ccc622428f806e084a072d115042502ee147850f0cfe1a0405d80e5218a2692072c6810cfe143c14780bb05be116402a40bb84da0a9408380e5041205fc0c2841f0d6a2f7405d40e581ca27744e78a4513ae12445d840e5820e09b433782a712ca26944c589a3123a1ad41eb81b920323084407834f08420392152c26d054a082c10481f502fe04fc0c286b5222a084c6b0883d18360afc01b8124854b0a9c4d289a1054a2472153d17d08b20a9a158c67f0cb5037606e8046855313fc00242a7947e264448d82a583722eba14cc0dd04f50a3e33f82779a36057212bc9951a02262a127c96b139e27243b2893c847b39043108aa4846b108c4d2400981ea003410b8009045a090c463423181e6395a033c373031a07d409f8067041d065e0cb823d251100de1268036841b3864500854283ff248c5fd85130a7d06e61188196819702740a380ca83570a2c7f8419f83c6167c083418f8742067a0bdc003142a05ba0a5c15114f504ce6208a1b13c5043635b84e7225103e611180f90986133c0bf842109a61ad436a90390d02043463c802103ee2f743c08e7a821f15ac5bb410d910217bc38784d3207205bc267815d0ac60b5207cc0f9110217bc3878417076a084c34984c3099e05fc21086b500aa2d043ee867d164204fa07cc6930986133c0bf8055031a197c067c57114d901ae0b7806b0cfa063409f860f00aa19fc0bf809598a20612035c09500d621940a78dc4812b05bc20b870f0d6a1a4c02a84c3099e22040bf81d90bde1084335867d0ad62ddc09f406b8ca2088a033c38517fd016e2568ca880832c5c737402181860e9404a804100d605e4010818504ce002400684a300b6083c22e8183049e1a0c02e8067098e05bc388811f039203ac06792ca80b701ac0618021042e0e9404a84eb02a200240068a43031e1a5c38d84c1219e1b2c3084009874a030c01081db00d6010404a8217001207243888067049e05442758a4310ba1da40c7400980d605e400481850846099c35987530446030c1d280950082008402d84a3042e03e43b08039041d03e60c2818d049e115c0a884eb02fe29ec81e405b83b61c1c07c805b0b76093c0ff82db148503660c78a4280c7293412b40218296085c06183a5012a00840358063041203640c180d1801a00940a8870916c20344607810f09b6140c2088fd281b301ac0318209004202541d280c30d06036438488b481b301ac0318209029607240fa84c70bbe0bb2031c06b0296072408f802106d605e404a83a50186085c36a829900aa1c8406c84c704de0614031817f0126083c5b380cf855220ea049c0930b5200940a880cf1969018e0358095074a00840a586d501b209bc0c285a900aa07240fa8299023e009406182170caa010c72281ab1eda083c27184a502a204cc29a8223181e018c13b40d980d601540a581c903ea0a6404a83a50042009406182170a9216d434184ab021a33f45be84b31076083c0a883030446303c023903d058e0362086c5b50a920a640128185070a010c0a8830316c2303c023888b021a09dc111414b8cfe12ac061804102f621740a586d30dfa31e425183a5041a02520a5c67f02f6030c1d28095008200840358217029608d4251414b90ba01c400686fd0942052c0dc831e846b12ac06183a505320254020820d804201c403581f5030a0e141d7417b812a01ac01083a5030a0b14061804100e20e140bd86fd18f2128c0fa81ab96fa1ad469b417b81860e9404a8041004201c40bd84d7030505ee03580c3008219ec36940718e2601c482287e108222172010c06b008202541d280c3004205ec107867b00e105ee03580210c7201ac234818c82db16ac0b78c2903090086010800d00d6047c0c681f502da05bc2bb860317be06120b6c021018616ac127402180d6128c390802106e61a0c255806b078100860bd81ab00d606340fa823518f2128c0358021107e2ff40b6806b039205e42518c79004220fc5fe80c3023e00241d283fb07fe083403581c9074a05cc06182ef056108360b982ef050e01541064021894a0254061815100d6072408f817900120e9436c86db09c60aec01083f90a650086152850f016a05cc177828f00410a9625c81a8851f0a1c02a8c8a804322a43df87290c821ce43a58805004213c43d7837508621d3211ac0c318f2128c03581c903ea00240bc83a502e60bbc26385df19f607242ef811f031a0fec1ff820d050e1ca45bc821f8db2211436d420d8d8632344148a7d0db6070c15d832a82f701ac0c6817b00d607d42518c79039233f403581f5094631e4106806b07c108361ff83fb00d600240e4811f00aa2f040c5883105761ff439587b50732173a0bdc06b0392128c1118095018606ac0a88c79023e07d40208217041a15ac1b98055178233f40c5883109c60acc5fe863f037e0c6c164829107c2))) (q (q (ReplayFast.packedGroup 6 0x12450c871300361b5435b816b03f6008405d88f511fe108423788fd082e05c446a81511a26084482284d51102079443281d9149a18bc8408320817746ec0b581fb00421adc2c480bb0182162402482ef0d762ddc5a085db0eea1e3205dc1fb0036246c210917f0176205a108c04902a21c4c68984170b42084444085c91af105ae50c801b009205ac0a8825111ee23fc12485b31a2611bc47e425184a224f4162895484a301241288293184e1232128c16b0d6e006c12881b11229094650c804902a209440678935049216cc6898d1a84a301240a889131236092423785b31a2624620b8c08125f505ae0b588db1c0a05ae0b582c511b105ae1628473126903665bc816a819f10842c4817080e31ddc0ca401b809201c4133826d04c216ac00d40718cfa01c402482510aaa033c9328184819f01c402482510aaa036414c829b0cfe16ac68d813f01d606340bf80cf02dd0a6e104846313110a66038825101b200340cc895e84a3008c03880d9009208240c4822283330124149829905a5036633f80d900e201240cc85551a35066601180d98daa01240388711030a04fc33f817f0332094422d817702a203640db4251853605bc038804904461a04152825100ba106214dc18502fe01c402480eb0daa15443078c5100d606342dd82230ca61a0412882a4833319fc0bf8071009204fc0ed871102e6091c14d816f0486066434083f1059a405418e429b8092091c0c2841f00e21ad407581db0e2215443078c5100d606341c285bb15c621748218b0480e319f401f804900e200fc15881070536082433f82ed807e07dc00681f502de180c344429b8cfe00fc158816f02fe19c401f818500aa04fc0fa82b102de180c0bf8c51031a0a6c09242a582f2008415242e1801e088a158ca19007e012403882b1053600fc02485ab041206141b980550d6a19fc15ac13f02fe01bc95442b1807e1a0401080490b5608240bc867f054b1ad40c2817702fe020420f8dc080d701ac02440ad82920b34191407b8c220c82038cec5044500fe340867d015a012437e803f05c201ec7c0403f8562012405680230b5601c400686d501e619fc63786b9168241ac3ee8459007d01c602480ad00e2289c02487db0dfa0b3c3778e370037012412387db02d2006a038c2a5056a19fc03842b594fe0a9633f82e1056a041c010804905da1a8c40c8ac508d60a944a642ed820e02b400680f31276263c4de8a4708422f743f58e2e85c302b402482df8b56008a16cc5a902ad0b56470823712350b167628048846b08d45ee416b98360acc73740ad804602b40b5429b85360122056c67d015a19fc0248ec524b908768b2843e80e301244ca909108de08740388982815b02b433f82b4854b0a944c8417196821f743ba8b92815b078c02487130cfe346c0928151003a45fc40c881714fa0b1426180ad02e214d2162c0f30d6e03045ee40ad80920a4c0a8871309860b4c28c87e10bf2102c30880ac856b012468d829b024901de12f8076854b02bc87d429b843a01c211ecb7d1896138c32c40c1884234aa05dc6b706262472024c67d0cfe01240c1409580aa1f7a024c04901820254024868101ea03040fb8021001a19fc0bf8421027e082c02a86b9017605bc87882f3019e2d043a88781031a1f743ba87fd1642357c1cb821302de19fc0bf820b00921a0407a8185024a0ad415281f5047a05f620b80b28177012405d8222818303040be8f68847b292c024417d8d02012407a81b9001a1b5433f81c518de05f422c89a3058a26920bec993058a2652060c0491f0202ee37d823d0775025616c82228093012450c407398f20afc60c40618ff22b145af92dd189501260248223017601cc02482090182025407c867f02fe1c3c0c2812508ae063420b85310a760bb40a6847f10ca01841fa817d0da502560018055012a088a060c049017619fc111817f0e1e061422b818d082e168418a409582de1aec816867f02fe030404a818c809301240b5c67f22dd012633e804881e308ec3f2404981761a0407880490cfe346c0b58197037213946978cdf123a0d542778b8282d719fc02480f10d0205ac16480f10cfe0124340816b08421adc97c427593423f6c06f416b9322264c48d8ce1131615bc0dc84ef069d03c67b480bb00e619fc68d80c189861c3c14c86d32072105416f853109f603040024049817601cc33f925d0cfe1a0402480f102d609ae10b81971a5e415405483f082d71adc0798459134224740b5890106761624217416b9d9e05a430d82d704d503c602486810cfe26444b1891b037203c40b54271850207aa078c2b30d6e262c21184ef04e223fc2c48dd5224a0d3c40c85cd0c261f2c07842719d9e05a430d826b9dd204920b5c9911316393441e8abb167a23fc1708d1a80931a04387867f09860b7c30d8ecf05321b4c14d903902d61054024827504e21574882826b073e0f3214cc8650d9e0a62039c073041207dc33f817f041631e43408021030a1ad420f8e74852f18041848b7280e719f433f916f0cfe1a040398021052e0b54261881714fa02ec93284170e1e14c427186b51a910b5635b8c79102e29f46a484ef131610845a1429785aa1412039d26501760c6c6cf8c5906560a5c1948073067716c44d042978b42105c38784c301ce0a5c00284ff210614dc199d1c30939) (ReplayFast.packedGroup 6 0xa2436141f391ea015c49184fd1ba907c6007891483db00fc18785df1402206454c86c301fa205c53e858101e62aac25782890e6e0c143a341df924603e42c4858711ea24647e4810f1edd03e63518819158a248c02b8540812f1c6c12481511e961b2c0968004812b16846898ea3004e186c2d28c9503a6001203ac4170b42198200cc01b0032025c09f809504de00fc00d81c902fe0034210816f03ea020487887510fc601d204ac183012a008410b809702f2006407c81e306e605a41399035044503e604a80f9003600fc04b813f039200640fa85df02f20a74139806f09c103e604b8021027e006407c81f4812b006c01f8097027e072400c81f50bbe05fc0bc8095001a12b4360882f0ef2077c0f183730b56082c9a78177006e1aa20efc01b007e025c09f81c9003207d42ef817f012a418c00641a1807e2d0204ac26d007e006404b81f5012a078c104817f02f204fc0ef883b034220bc6b081848343006c01f81c9174e18b40d0820b0446003c0c281f718be17043a541df807e0c6204ac01b012e082409f81c9003207d42ef8095053a304204ac097027e05fc00c81f5012a1e04401883b03bd0796111800f042505ae73c816a83bf006c01f82090392177c0bc80f918f207dc73c808302d6304c0d0c03f10b21ca20b5c03f0e9629945478dac81f305ac4178c3501f105ae00d803f0392177c3618e530445025604b8095027d03e600d8b450391025e0c1801b007e006404b891b132226644ca89ef0bbe258c8928acb11fd025e829801901f2025c083816b01ea06e4130416b803600fc0838f870372084204bc01901f2025c0b5803f0a4e27bc274416b803600fc07c80970372006407984dd03c9025e07c8097042e00840cb8d2f07c6428204bc01b12560064493830f14022064562809681f3006c01f80f3003203e4006816b139a465c02d416b803603e438480f5003205ac0d08217004206c411b804d059e236c0a88f65218e0c7c0ea8bcd11860abc088c1110c51068600c80f9001a0624256830f0cb5066600d804d12b105ae2d580f9803600641f28d1b1f72057407c905282bb00842b681b081f3006c00c84cb0cb6177c2c0830f086228e204bc43103fd020600d809680bb15b40cc805c803300640c1405780364cc4495401981f205fc1e0801b007e03e400c817f0392015c14e82dd105e0e0202bc057042e03e40bf8179027e00640ae82130466020444a817682bb091c0924081807e0824886871b042e05bc2b9823302ee46d40a884e3030a0b7420f883d16821f743ba8545086a07c413f81de80af03e40b880f902ba006488680f9027e05bc0bf817900ae15cc10981a10ec202042e8842902d5068600d803f02f20724105829d034207b40f98775084e2d020d0c03f086610ac5b5408181f200640b7813f0ae6084c0bf81790ec2091c2e88177010207bc541854680af00fc07c8019221a05fc0bc8057085210d46e040578036006488680f9027e05bc0bf8179024a06841098057048f06643b041a1807e30ac6e487dd08562d02056c71b05861d8427681db048e2ca42af80ad15423ca20ccc1db04be06820a9c4b91001020e01f82870976020c0f940f99a36006c01f80f9123600640a98991132606644cd8999002a15bc0928265094a344c71589628333006c2b78a2d1331054e48d819905a903ee01f8287153a03ec15640f9807e03e4006842101e6054c0c44265807e005407a8125033229ca130c03f001a108497c40f9a0a603e468d4251828a2062108c0f303cb10bc35140f99f7204940cc801901f215bc97f4199837206c48da8cdf10fa146c52140f981f2403a0c4c01b099503e601f80f3085e313200cc01901f205c60e2822281f300640bf817904da061420f80f9004205c20b5c03f02d505c601f813f00aa05ae5a087dd0eea22242a340f9803205fc0c28457031a006c01f801902f204fc092817f0392015407c822302d60a74361882f186a1de42a3843503d103e610b80f9042608ac111816b8e36344c12482a30586157c2b140198032047c0e2920e828b00fc5ee411f8e0a185c2d08417077219a43308bcd034e099200cc11f1236266c092801b1316346c4cc899101e6005489288ff021e009449a85a5003213a414182b70b8a110c9e2411f824a3ee400d803f08b203cc2878d1b099626844d585d9224a240401285a5003213a450d882f10522e7c53e810f091a0bc415b805b1191043e12680f98ada0f8a067c01b12b901ee148807a8177006c01f896b06a62732035c71b03b6091c05683f08093038c13e403f823e006e340867d017600fc07980cf02ee01ac00d804901f21bf42d58e2304ce092416782f9028a004a07cc26d007d033e01f80f30c7200fc07981790036084c09f806b03c60154598406b807e02ec035826c8177098401f406b807e012413382cf060d00fe33e86810cfe01ac01f813f02fe006c0f1804914321c4c05d82090b5619e417640bb807e07d435a86550036378c109406b817604fc0358a190332088a035c05502fe108435c80cf00d60822067c01b0426286402485ab16ea05ba035c6b90842015400d804914321c4c03580f904460a4c32885c910ca053c6be82c5021e2f9a05dca19017606640e340bb803646ec96780bb02d6006c0d880490d72033c4cd81891f0105ae07a892c8177)) (q (ReplayFast.packedGroup 6 0xfc15b80f315ea2ad4090844b014503de00c84bf05b6186c2d18261082e03dc27d800502ce0744332808b2766040207cc01901e64b5c03e803f002a1b0c4178abb0d46161c4a5407d84c2105c03e8c5901ee138c00a93c481ef12fc199853280fb105c25f816907e213fc093853280d301a400d851480d3006c02b805300ba01c40678019097e0b6c30d8069130e161c3518819102e29f4514807c80d3006c1308068811712fc16d83f080fb006c01f897301e626a476780f680e3006c01f805d00a6015c00c807d139a27244b58071143620bc55d86a30ad60b944aa80230017105c70e84bf0016022a03ec01b00ba015c03e89db121625bc04bc01517b101f602e80530046143c02b8019084a025c00a807d01f20b9203ec03f0d4629cc40c8ac5153201f207cc4bf0b42105c70e808b01f2002e04c800a81f300fc96b86c3105e2aec5d588f8812f015c00c84bf012d03de4a2884f15ea4ab48ef40978036123c3518819158a1ddc00c8545065e38d2045c5a1082e387407c84410116009a02ec05300ba025c4e48023003212fc1089156812f014c02e80970045027600d815e812f00fc04e80970032143c21280ed10322b1454c801518861b0c11c83b30a8d03b6351820d0ad6024c1b9409d812e006400a803f097e084438d80f306de03fc5218da910520acc55b40978036006425f89db211e08444c385870d46205c51480f3003625140af86bd03f9017600c805300ba2724011801b007e241c4e684bf0e3602544bf8dcd1032255454c80150d8609fc23d88e902a236a43658d7d05510176011805300ae017400d81e3187a276a02ec019097e02541728c3d003612fc04a802b235e006c38d84bf02a2025c6d486cb128a13fc424800504fe35f44ae405380ae014c04e89cf00ba008c4b589a10846150c326801b139a043c2e2893c80bb014c04e89c900ba2682054c01b007e27340798819102e2a6453e8a29069a1b0417884af270213c4531405d8c9a01746c8409d803600fc029805701e602744ee8023015225d4099882f0ea6108c4d540a981e602a44d540b99312161c61e40a9803600fc4f180150536108c9ca8210813b008c05480f70d46014c04e8373007e25bc4d28e19084613bc01b8e8f128100c600a8030813b02a407b86a30b0e0274029805701e602e44bc896106de13bc1418015278a0acc15b8479049a31fa05cc50f015203dc35185870ad60274029817300ae00642128163025600c601f80f3143620a453e8305050620bc3bc88350e6a1f24132875f0ede03b45f18031028202e40f7412b802a0272054c0f7013a014c01186a30b0e15ac0958373041a024e00c825f196a00940498ae701520674002412b802a03fc4148a7d025625e41b786bd1c9904ae38d81db09da1d8410886010c3600d45728149183d03fe01f871b0d821b0c252827f042206dc1b740f7813a014c02b8819153203dc07f803f12de0a0c8ea40ff80362a64785858701fe2584141907e81ff00fc2d180151436058a07bc09d00ae014c01188191532205c5148a7d1e1a161c07b803f103203cc11a40f7807e0d34079908f002a1b0425284af042224cc394873705e21d2c27880fe813b006c02980570032276c07b897302561a8c2c389870a2a006c01f85a3135213bc23388f1021e0094160894501f2127c1a2809d108e011a095c01b13b603cc40b89a900361f0453e842309de037c72686010566213c0b482ab042a0d5422940f78036276c02980f70d46161c4c3805d00d103de00d89db00a6205c53e80f70b0e261c0a1801b09da180406f89a881ef206456285410036014c02b813d0a2a00fc00d897301ee161c4c389a9084613bc7478945021e04aa07bc01b01e61a8c07b81f3135103de1db80f683e7108c2778cee81ef006c4118735102e29f44b9817301e607cc14080f717c618ac3b7413d8036276c2e8813d1386050c23a89868287006c4e1805d25d104f600d81db0b461c6c7bd866b0c360d944ae405380ae006402989cf00e204f400d89cd12d62c2c4148a7d1342108c2778143095e0e543134143803625ac4e681f309620f5209ec9c9027a15ac17280230036273404a84a509a2310c0ec8829192a29f430080df134104f600d803f1392273453984a5095226ec04a915680e3006c00a89cc80a7014c240801b13c6050c488405380ae03cc00c842500e207fc61e856b03c616242c382e50046143c02988fb05062c2c4178829106a2aec53e87c90e6a0c1409e875f0ede2f8c07680310282119c19d413d84ca23ea076c03f0ede1f1c39b8be3096204f4076847d084613bc245426581e618aa029c095094a134462181d91052325453e860100a507fe00d85c700e3005400d807100ae123c4b986a310322b1474486a3102e29f440c877704e207ce07982a680e3015c038801b002a123a038c0150d462064177807083bf1c6c2d08095082e35e426840f98b42390a02bc01b1256248c01d81f303be248c00c892700ae03e414581ff0b0e24647e4891d0806098620b85a3004a0b0466f8391068a011c1a488471c723bba0ffc91301e6409207cc9271246098407c41ab856633a202bc92703be244c4968057122e3bc40d5892c80af07cc491805703fe09862c3891900ba3dba108cdc50a4213b20ffc01b007e0bbc49586a314e6206425784b11532) (ReplayFast.packedGroup 6 0x273a029c01b007e00c449189cd002a014c4b591b717a2286a029c03100a6006401f801b001a273400a80f31342108c3a9882f00b21c1c231897f0a860b9c0a8814b236a0cdc2fe40598036273465789ba80a7006c01f802d0062271c49189cd0032273c02980591fb6005405d883110521ff453e85cf04ea2e441c984bf018d016600d8031139a273c01680f300b23f6c13a883b00bb00fc00a8a990ff206442e7848517b901660298031005a271c00c89a100b240bc80382471b21016601f84bf0e36273c626881f14823f6c8a080692251014e4f58031804600b400c803101ea014c2b7805d00b21a8c40c877700c2028c6fe896e80c30064016803101ea014c01f801b0ade1a8c40c800d01e6363c4d440598062006401680f500a615bc2cc80590062017400c802d01ea014c006806104622692030c56f01450166018805d0032018400d87091352118c4c3846711e2054402c88b480c3006c4ed800d121e3b4401f80f31bc5017600c802d006203d4029805d002a02f202ec05d0062006401680f500a6018400d87051352118c233898711e2105c2dd80251daa169c3348bcd03ae1a9a030c01b001a3b442b780f304a2484a02ec031003200b407a805d002a014c03081c5129d018601f80f3001a108c2b78b7680bb006c02e8097135101760188019005a03d402e881901b5017600d890f05de0174029c01b13aa014c00d803f13aa1c1400a809512da286c030882f15761a8c2b5839d082e3b545e686a70a72075c5888005028e14aa04ac2fb012a0fdc521898108f623aa04ac01b007e275400a800d01e640bc23b89a2806300b404a803100a5028e38f86a280a7041c61e4031812a00c42b78c3c8063028c04a8053005a006449289d701721e7440c86a30ad60e7401884bf082e25b429580b309f60674299930b0276425a018c02d014602544eb80b910321a8c2c3896d124a18c402981730032143c2128030817300b4492896d05063aba058c71b036e052c81e40a98036006420b84ed0ec2091c12e844107e6380c77f83688147025400a80bd00a6076c04a802d003210944eb89a30162206405180a8816300b4351839d048e14aa054c03f002a143c54c87f91e160644673856b073a08e464a83ab239d028e0798423028a206441d86a301be15ac1ce86011929025e00d846708c623c41238986812b006c01689d50ade006c4ea8e7f13c501c601f8c4d102e29f40858737050a2ab2034c4e31c75014e029802d00c340bc78680da80bb2b143bb81951641014e016902f01b6207c520801b13aa278c07982e28077168420b809503be13440d681a70cd2186c0a487ba805b008c01f803b005a03d400680f300a62724030805d1032268407684231c1e02ea030c32d0d46206402eca990b5602ea029c1c512a900ee030803a8097006c8cb403b804600ec01680f5001a03cc0258015134a108c01f85ab070625ba025c02d007630f42c381c5023e252a01dc01b005a276c28a801b038a2572016c053005a273c00d803b13c500b6029802d00c227aa016c02d00a618c402b8061009620f441d8abb153203b405d404b803600fc00c842500a6012c02e802d0a1e01843188cc300d20cc48cb84bf01e62df4271849907263e8c029863101e608340768037049d01a600d803f0c62465c3518a731bd620641d88a9904724752030c01b0c62381a016c01b007e00b402b805300ba0cb435188191532207c5fe8ac5009618c400c9197016206442c284b500661ed403081dd0a99018601f86a3102e29f44578061103100b602e804b00a6015c287801b007e0cb4351881915322b143188019084a465c8ea8191050e08e401683b31bd614fc661405d8036012c02980f3139a280440c8817158a1fe453e801b139a18c42438c4b16fa306c1ec83a90246145a025c05300ae03cc025805d00d201c467f89ba80e300fc07989ef0b020c3c500807d095212c440f881712d22ff453e8a2912a61ca4007816b127501a601f832d0d46206454c834d007600fc35188210fb2205c53e881900fa03cc4dd87290952139c086907b14ca18d4900404b80d2014c01d80530c62012c1b9806900ae1a8c038897e80fb00fc2f184af14e501c600d803f102e29f440f8bfd10322a6431880f3232e330c8ea80a916fa306c2eb84f30f2101a600d80530c62012c1b986a3130e006c4e68819158a18c4243860506e229da025c05300ae012c02e8069007625ac3188cc3089e06bc4748037127901a6029805d0076012c2d480930acd017600d8053139a280440b8a7d003634044d4404b807e014c02b832d0d462aac40c882315321cd402e834d025e01a418b804b12d646dc08b84af270101a63518aab05de006c40b8a7d0c6203cc8cb8b7d183602a427988c080bb006c4e68053065a1a8c40c8ac51f3d014e011801b00ba273c4f180b90032014c02e89dd135601a4130927c80d3006c00c8053097e01744e789dd13c6015c4888095012e25d202ec05300ba01c403489c913d6006c4e691b701e6455c00c80f700f901a6034801b007e276c02b805d12de0a0c051837317c21a8a051c01b007e26944ed805700ba25bc141807123aa20bc4148e19173e29f401b862508962cd2034c07100ba014c03480230032015c07c80f70116005401f847906de02d48fa8a1b184620bc4148b9f14fa)))) (q (q (q (ReplayFast.packedGroup 6 0xa4620b855701e3039c078422799be0d840a7ce390009045608a8049858e012208ac71b0b2e186c08a814f044d045638d85970c360454113c5f70cc2198c20a8aa6822b1c6c26282910d9604520e5c71b040e40f40db40f18336192a03dc08f01e204040bc817f00f6082c02a8ea5022f0654417407b811e03c40bf816f04120ac4054800b000601ec1098185083e045c0c6857f0359045e0bf8213030a040420b85ad018a05dc0138e3f0f021fac11381f7022e15641c54117868e045a078c08f22de023c7e6808f0152002c0e5930101e203b60768459014503c607892db057607ac09282c11a350aee40c881f102e2aec54c8a4114fa3a9459c83b717220f7416540f18a1e258c4c582bb01e2049447f921f0583105c2d6817d19be009427d83f306060d2433b804685770a0c40c8a990eee3a9459c83b71a321d3215ac413127d07ae62684590afa24020e5c08f2602002c05482b100f6072c0f5811c837701940dd8fd88397023c15880a9024a031638d91b502a2344c27d84ff0b72072c002407b840e16bc03d903d098a17dc06242b184460a3e047925c84fb25244ab80f111f1084607d874c83d7392c2be81bb8af623f208ec6a3023a126c231840480f7076c103871b207a06ec2fb814f0d9601ea0f4c2650fa21d1c2788ef2839f12bc5f641c381c64e1a045c08b11fd04d60ef81448153060c047c6830015022e2be83770d45002e123803102e209b4018824702e2002a042c2ad027d002e04580690ad600c4104824702f204fc08080190152082c14e8223026a0214109858b031a002c02a8ea5105e30d43bc854703d2023c1ea41358202082410581f7057e221c02a812118464f142268184810b00c408081790152082c1118247010a01540c28ea509de20a453e8ef30c02073a054c247006204fc08080190e3602a400a908f044602c409a8109094a08441b740a98e36084c01d858b0319022e018820902f2040404581f70d5a00c4080820900d205bc1118247027e15c40c6857304261c6c27686010152017602e883b01be0612045c247006201a409f816f0ae206342b982130ad605e40808223015a082c14e81ea810b022c00c40698062040409f817900d20214105411389a205440a5903d008e211c869811282cb0b0c0a8814b04920d9a09ac031048e006425f81db0b46088c16d861b0cd2103c3088134822f40f461340a9803212fc6e28e3b0152053c27d8345008e1844813406d85b60594002827d031e0262034c2ef00620824123813f020200640c280551e16200c41d806903ea1c846808b7d052618f425f84f70e8e1dbc0e187550fba296c11e4069806204fc02a828f048e1c6c3188019084a00c4287813f02023c2c41d87eb0f021d9c02a82ef097e01a411182db0c3601b41098b4518221f743f1827f14b620c46058239075601643098c2703ee045c5a9406d848e1c6c0188179003202c40ed85a3211e05dc68281f71e3640f41598e6100d901a60b7817b172201a40c642af81be045c53242ad830a0a3e21181278eb6049a123c0310072091c140c08104cd091e0188039001a083c08084a900aa3e0c324800c807300c401c810103df0a74105817903d701545e88ea4839f15ac56a408580aa091a01cc0310412083c0bc813f02020064212826d030a0a0404281f502ce078c2ef85830446003c0fb801b007212d425b8c35039d021601881850412083c0bc813f0202006421281eb107a20ec3bc8a99247616143a28759010a07ba0f5c031003204041078209070a09b40c2817905020ab42128ef30c02184c157882f0ef20a3c0fb81170e8e1d5c0f781eb050e02162308084851f088c2b5828f027d0abe1368209070a3bcc3008101041e061411181790ad604fc266811703ee0a3e84782130b160a3c0c642ad830a09b41c28209041e04fc080842502de15c402a800325963dc441e883b096a12dc61a87f914c200cc3d4936a83fb299415d81fc850300c41368385041204fc0808223043f3dd409f810123620a0413f8b4b1fc900fe01f82b481ab00fc10f405b807e016a00dc01b01a9042601f810881a3006c06842ab807e0d32153c01b0a190a9600d83c28003006c000429b80364782026c01b00990a6601f837e852700fc2e0428180360e0213ac01b11a1064601f819084e700fc539427180360c92137c03f101d099601f82f0847f006c11f42618036318a12ec01b1941094601f85b6848f00fc71542358036213a10ac03f10b5083601f881c83ff00fc6a741f3807e2a720f0c01b1639077e00d926083bb006c53c41d1803617920e4c03f10b106be00d8342835b00fc57641a7803646220cac03f05b905ce01f903e82d7006c5ca4169807e2e9a0b3c01b04dd058e01f8f4482bf00fc80b4149807e32020a1c03f1cf1046601f8118828300fc735413d807e4be2099c03f1d9104be00d8e02825700fc6a64127807e1d42090c03f0ea5047e01f8672822f00fc62f410f807e1b8a086c01b03c1042e00d89448203006c0e440ff803625ca07cc01b125503de00d88f081db006c4cc40c78036276a05ec01b13a902ee00d89e28173006c4c340a3803626a204bc01b055d025600d85fc80c3006c4e64059807e173a029c01b121d00c601f802d0062014c0838059001a268421192f880b3006c01889cd005a271c02989c906b6) (ReplayFast.packedGroup 6 0x46141b18a16808b008c104800b007a0084847843f02f208cc0bb820f020204fc110826d04460a8c82c8619230a0d8c2b0856b043d00f60058021007a0a5402680450372088a022c045007a002c2a58020808b002c010803d009a369201ec03d008a01d41b78179001605dc117820b0466084c01085bb015a136203ac045041205e40808075041601ec341817f00aa045c585407b808a05e400580750456084c0c2816f0412040401e8021003204fc054818d0ae249bc0bd4075808a06140058217004200f403d8075011600ac059817f083e05bc21f818d0afe082400181ac81671c6c0a88f4b029604b406980050122103c52685f71b4d022e0228223007a01ec3418045221a038c062407b807a1c6c022800b004200640b28222808b011403d8f6e808b01ec48e803d001600840458d2f0166011487740b38016022c697807b123a00f4010801921de02a60be85bb0339022e03d891d0116023e3418fe8811700f438d807b123a24b400c808b09c613bc25f8da8811701ec491803d125a03e448e910d08c6246468984a5203a3dc203dc03d221a002c11b81b1037201d447588f3001606c40dc80750e36076c010821700f6081c1f582c3119901ee0058237036206e403a88e30e360064474856f011601ec6e584e309de12fc71d408b846e3c2c07b407b9076372c4498ef280eb1c6c0ed800b0042290c0db815115be103c526853b006a45ca01ec00b0042008c0bc803d02ee08bc105816f020201d454c822300aa394c6424075830a083c174820880b3008c0c2820f08aa06a201ec03d004605bc10486830ce900f60118185041e05bc104813f007a0f2c0c6403d827e06141078209020200f414e8867259500f609f8019041e08240058021007a10fc2b9823f0fbe0ba201ec5bb02ad00060dc80008017016400580f30501002e005810100ea0a7402c8295001a061421181a11e29002e03a802300f60164005803d011e346a01ec6170e0a06cc20b803d0772230a03dc00b0116023c092808f1a36016401181c50046105c054808f00b21c1403a800d00f602cc28092948153023c011807500b20034005804d00f6011468d407ba5ae01ec54c8e09129901ee40c827c80eb016403a807b02e20034080820f095201fe02a810880f7008c02c808f024a346c0a88707082e344c8da83df006a14045e68e271d8101d602c804d04460164047804d004646042b4824902a208a45e6405984da023c05a8075019a023c03d8059020205e4105817f030a0afc736405980ea0334047805900f602a40768125003e12b42748d1b091a116415b8275123a09c4616807f044e0094065401f803e246a03ac08f00ea02d68b7820880eb023c03a8124815f1a3c0bb40758562033403d808f018201642a880a9001614f40e5807502f205fc0c280eb0426115c0c284ef016a18c40a28767020212b409087cd105e098c5b782870e861cfc3fa873b0b2a35aa03ac18902a21c6c0608d1b091a3714252807508b202bc48e40758182262c0a2883b01be180403a85d11f0503360e38059011e002c05482770b2e105c2ab82050f3d021e56a8a03049a2e8c63f40638e3605441248f4b00c6017c15140638b2e186c0028a17081e0d8c33091850bee021c066405980f6018c08081790412039c105829d02de040402a80031d4a20c441487fd14fa01645c884830fed039e03182b100f602a40058185011e05fc18680e3824a16b420b871b1a2646d407182c702622ba4330803504f1038e8da8d130b5a061410484ef0e3611fc00183110bee00d408282f310761b1c0874063801610f4031807b0152002c3418fcd0d0645bc34180ed0d064c0434184e901ce038c4be8a9b03d5039e34180c101ce049422c8045114a24da073c6830182262c4528935196201162d6841702fa337c012824d07e60c0c8008047029a0112071c96311fe0a0c2be81f3095e01c2064c121107902c6090882e815f020c090811f00b620f43c481e91449007e00f896280c7002c03180658d0645ba031c2b101520194031800b0d6202bc08e406380ca346c03282b10152002c031836e815f207c52081bb25ed018e38d8165016205440a5802b207a044c6be85eb03b2018c002406580ca002c045c68303110196054800b056201ec34193010d060dac38d808b095a02bc0f58819103e205c54c8a4114fa3ed42e8829701be019448040af8e36081c3b081db09da40f42e885f70c0206ac0c5408b815e022a05cc0a3014f118c05c407b8152002c03d80c9020205e410480e3022a051c0538185041605dc44b81c303ed038e11180c9801601ec054828f028e029c1b780e309fe017c005841705b6130426285b90bee0f6c073802701920e8a073c59702b61fa42a740a7828e165c30d80e7014e13142dc85f70346069400240a781ce186c053859709f60aea073c61b022a165c20b80f10b7228f40e681d7276a039c0cd40f1882e053c01380c901e1053e0a784fb031e04e20a3c1150b2e1a0c0da84ff01c6051c16d83db098a0d2c2fb854f02d6080a0a3c14701c613fc02f84170aae14cc26083a307b506d62cb861b0522068c00280a7098a16e42fb81a5839a198c2948664814f186c2cb800505760694053821a834b165c2fb8a110369068e08a8597081e13ec15d84c50b7217dc51e81a3034a19b215dc0a70931)) (q (ReplayFast.packedGroup 6 0x9b4104800b00ce003c1c2826d041204fc00c801b004200ac00581f502020b6408d8212807b00d40f24039801e006c04080208057006c010802b001e0202015c00f02de083c00581f5020208240b3910d0c1200aa00dc01b007216ac01e4069859e3c1201ec1830d06091a01cc03921e2003c040801a8073003c0b7801b001a002c0fa810100d201dc0c28423007201340fb8e9b02821fac109816d031a00f434180ae80ef006c006800f0202083c254800b030a108c1688f8280d3003c00d800d001607d4080813f020e177c156401b84da006a021c00f0412002c080804303e9017602d817e8037003c00d817f030a002c10481f502f201a427b84f500b901a60078185003605fc0058209075e07d200dc6830035017620f81010e9602c4054401b8016003c104810100361c8402e401b801e002c0fa8069065a006400d820900ee0dcc17081f7027e15ac0498177097e0614390809f17aa3bcc11e87fb0886048203bc00f02f2002c104806502fe0404168816f030a107c08080831f06351c25c84f7005f13d4017406d801e07dc203812480cb003c028c00b0d06059a01cc00f0445006e136800b001e083c1048101007205fc259801a80731a0c01c402b830a2d9c09581a8801f00ac16f800e805b002c4ac400f8056003c07c802d02ba02e2016c02b005a209c007c0510042003c48e80651fd243bc10e802b0042085c48a8ad70546309c81e9185068a0e6c7a8406583e200aa007c051004200ac0ae81b1001e3c6484c802a80a3022c03b800b00ca0144493892d123a23d4277858f1f260d3a028c0510016277403b89111b3220640328231135501460328077005600b4005806d00fa1a0c4568819102e2a6453e82ab091a014403d80ee80fb002c03b8065005601f44568819102e2a6453e809d184e09fc704825680cb019448e802b011e00b2032c02b005a019403680a300ee00ac016800b0d0622b440c881f102e2a645fe8a7d1452123413280ad05261d2c05488ff0b1e03ec39485e304e60ec4678863a815b002c456881714fa03cc5148265103e2ff440c8a9901de262c0548a6501aa0a9c31d40a78016196a051c02b0046025c04ec94f150a00b204bc24915ae0a8c613903d0982063c8c2407780ee022e0158341005901f60158683005901ee06f82af0c66073c3944077805600b40118077087901b6015802d0016124a035c6a31556206440b8a9914fa28a405482650e95014635180fb102e014453e8a2902850146555807d005d00ae005802b018e02f407c805101ee08dc5028817145201ec035804d013901ae015805101ee002c06380bd01f208dc50280bb103e290406385cb01790146005802b018e02f407c80f305de01440d8805300d6205c514807b00da0134045810a80db002c01580c701f201440d8806b103e290405e857519b602ea028c02b004601ec0368051009a00f405c4051801600ac06380bd0aea0984028802b014601b40118407014d01460108051021501b6015800b018e00c4051807b0042013413080bb00da02f42ba80f3028a1fac41d81af08923bca03dc02b019d01b603080bd088a110c4378b9b22d100f612f868301a100ae011800b015a085c010803d124a06c411b88eb02a200ac4eb8709059e12f402682ff218e07545e688c30222025a015c03d004602b40108925036201ec01e80ad004200ac079800b020e271c0fd82ef13463c2c41d829302e610749b0403d805600f408180b4807b00ac0568021004606c411b803d016e02cc02688f31356108c062806d139d03162ba80f30bbe049a05bc0ad016e06c4010802307d6101c1b640b7805615d405b857506b902de005889a807b02b411b81b10042008c00680b311e600f4036c40704d100f601180ad004200f40d882c3042e006425f806d206902d61ad892c815b02b44d1803108b21a0c4c940b386b600aa048c81714fa1824779812310322a6404880a9131604cc46040918c120244779407584de15d4304834f0246281440b8a7d103e290403a40ad82aa00aa054c1c902d21ca2048c1230f260af2045d271102202dc100407b8936101c295407583fe13e2035cd99140a242201ec00d00560d6c4af402b8016386400589d1124e00ac0d88cbf102e28a440c802301e600f44ee85bf128226941008447028900f600589d1124e00ac0d8803c8057002c03a80210332002c4d280f313ba00ac211814509de20ec0b9402b80162774011892700ea08dc4768151004201ac00c89a508c6260c10b807b0586022c271860b207a0c2c015408b80ea00840058927046e23b4011806b13921a848d8817280f7002c14d40758016124c018406b880e44844c1406380160662022c3d3124900f64858377197d00ee05e826f018d00ae06e914c8017002c010803d0aa200ac01d81790416191c115822f0c36084c12181771dd20b5c111403b801600ac010826b007900ae022803d00160084035843f005600d68b2864f02f100ae0058021007a0114035871b042e018c0a880191e9600ec0a5802b01a604b4048861b000a011c20781d91b7214ec01a8f8e808b00f42a8800b0042011401182a504160a743238179045a08bc30b861b0426090c0bb805504123ba4159826d070a4f12022c00b0042008c0408023001600f4010908f087e05e41198177008a088c15190590c32) (ReplayFast.packedGroup 6 0x9ca023c04708b240da023c8ff0b122642022c4a50012007427482b7082e313440c881710462b1454c8a7d14521cd409484e30a6604ec17a86bf00ae0114829403982ea0024002801d007213a4012804722dd00960128000808f40bc06d8819103e205c5628a99148229f4980801503fe3a8402b82b9042900962d08024808b001c5f680fd01e6191472c8288804b1e7c16b8842800b006400080230d0e01148b780010d0e16ec20b80250722337c1938837000216ec12c802520b63b8c023841707220f2466f8327000a16f4343801d007613a4675848d0b4e313429982b70cca208c09d81bf1bcd015e2a08990808b0004002868705920112028c3a70001007600c800102ea0e9c00e4045932615bc4c8404381ae148c2c084968033002468d40058b460064002403d80021c6c0ed85a3148613ac15084151a0a498c30d813726190046000801300be0b342b28b3b01560ce41af80108077123411284e8807340cc22c803589d208ec47f403181fe08ec029402d8002092c38d81511e96008429b84c10b720a840ec825a804313ec154401f802a3e0a00dc6a30cb6058450090528033000420b868504b2009482d839107920252002c001082e16840128cdf0b4a0d7c002808910a5001630d905f0009004e2d0861b1bb6325409781d303b2011c00283c915b5003e00084ed0a424862005c685000100263438000800f079c000c00b001e00042a88007020205e410581f50036085c010822b042600640048c7f041209b41598013027e18b44148a7d0e42306200dc0070202003c0f74019800e088a009c001000e167411180870681001e000800b001e001c00980211a5e065c01b8fd08027001c07a80011f9e015a003c007007603b2003c0f30016001c141803b002631bc32d80b11a15004e01d8013000e003c0dc80a70032006c3ce883b091a0adc57286371ca9006e00c803b014e004c003800f03722a643bb8b391d4a178c319801b095a007a00dc283091a0adc10c829907de10cc3a640198032001c00781b90119006600980070016104c4a040138076006400980a70b1e3d6c00d40198032000400781b9006228ec436401b802600ec053858f003215ac00781b90062000447f808702490066009803b001e0004005802d0b1e163447c8125006e252a009c03b001e06e435188191532001c97880a6800f003c01d84e88003003c000800d000e43c40098101053a0064412817e8033002c00c8683020d00660008103000e004c0058101001e082c87880c305a23a94074882e8027000400d80bd0016031c00c80130205006e00d8019001e001c0618001020600341418035132612b45c740358002040c00c82830036003c00380c3001a00d42ba901903e62064256877710c224d201ac019003600040818283000e43c4006800b104a265200dc00f000e030c01c4019801e25b4005896f000e24c42ba80c3140a1eac40f4007800e02040004013a032207c52080bd001609740e84007800201340678001009a255c0098001020642c4003401380c60002003c001001e01344a440018002001c0bf8001022e0004080800f041605bc00581f50412061430481790152004c0ca883c80270c04149874a800f0144000c00b001e000400380bb125a275c4ee8975128e15d424a4007801e0004061801b0a1e004c00c803d000e00d44b18459008500d60038001001e030c00c80130036143c88682b50506003c06186090aea40641378035069e07cc40f84b9097629043df85528087003c061896d1262258c2ba806b00e9001e01e8001001e030c00c8013001627444b78995128222942158006806b0a0c00780c30aea40640f98819153200d42f18ea48003002c0078001017624b44eb89dd12ea406440c8a9923ce3a92000c00b001e00f400082a5017a031c0ef815e8003003c000803d03f6002c05380430d4629442384043a21a010c053801b0a1e4c0440c8a99102e29f440f8a41157615d40228b391d4a0edc01a81ff11390116048826e8087002c0078451124a245c493891b0d4609bc40c881f102e2a645208a7d039207fc448403d801e00f41528038807b002c01d8044806b15d401a403b801e06e401cc683006100d603882108037002c011805902cd0066007800b046a00ea009c00f00162494145826f124d003e005800f003600840098039003201a410985bf0069006601c801b0042003c00c803d006a1424109403d8032003c0c2826d0072004c00d802104461a0c04b804302fd006600780390036008401e80190036008401c8217001e088c61382a315ae40f48c2833f07362fd201cc01b0042003c040800f02de002c0fa910d030a01940bf841f007206342bb835702c500e600780670026006c01a821300ca00e401081fb00d9019e0078067031a061403282fc80cf004c0a8800f02de002c0fa82090c12443401c801b0042040420381bd0446309c0c2868304fe40f40bf837900261044007816f041213047aa85328073003c00d8021001600ae0408166802700e4033801b004200ac007820f0016085c0fa8101041204340c282e10426088c01a82c315ae0a8c972918500260d8c05f8077111a063203bc59b191d019e015800f041e002c00d802103ea040409f8067001a2a244178c3500d2002c0fa813f0eaa084a033c00f00360084015803d001e))) (q (q (ReplayFast.packedGroup 5 0xfa011c031082e46d46898a8700410076004818280230014004800300c200740168185211e009c0088186803b001c0028009003a01bc0c6820f027e05fc001908f0426162c345401d8012000c30f90f2800700140018171000e00140018055001a083c2548109000a0204001c00b0005006e002800702fe12cc5a5818a800700140c28209000613bc211819280070014003818502de04fc104800902fe000c1098573003a006c0c8882f173211245b4401d8046007498f40038012000c0924023800e12e425d8728800700140b781c7001201540c2813f02fe08240018c51031a16ec011817d19be028427d8327106e04e2011c0050ce9007627b84f50e95006e0028007041244340018f70803309443e8400580120494002800780120622002c00b004601c40048007003200740028161008612b45f7801a8047001c01d8023000a0074005804503c60f8c1b9400780320074004803508b2258c00389350182089409e4035800e01ec00c801d12ca24dc4c582250069001e0ba804d001245bc0058006806b12b413940078032002403b801d00ea11644c88039006a001a03ac00900ee011403d803b004600744c58075010501ee002804b8016012a00cc0050012006403e80ef00f6163c966407d80160034002804b00fa403c03e807b00321164041c01d01e626844b2833b2066240418781c11032207c40b8823097212ec54c8bfd14fa1cd477d8bf30c1a0eb4448811905ed01f603d801900460024287801d000a258c01a88ff115a09cc40c881f15322ff464283d104710066004800d003a0014079800b00720064021801b102e29f403d8581049d006601c800d00f600648078459003a03cc4b28937044a0adc9208817157629f4514820d03fa437a00cc0390012003400e80f312c6266c49a8019044a28ac920407b801201da01cc03b0072008c004801d00eb0f8c68d403b80f601c400e8009001601f40418075007609ca041c00b010501f60ba804d001601f2041c00d00fb002400281dd08b2069a03dc0050016041a038c0710baa01de002865a80e31a0c0384075800a007425681e1132a24d4776899080e300140254007800e07b2000c0d900010106020800080db067c000406b814a000200bc017000101a61df800080cf416c0004065a10e0002031d08d00010186120800080bf287c000405983f2000202bc28d0001014e14f8000809f0564000404784a60002022c245000100e612c8000806309540004005800a013c0ba401981c2258a002c00b0032002400e8061000a00c40298dd5103203cc09a4019803200240118005007245bc00e89f9001212340238045002a) (ReplayFast.packedGroup 4 0x82c00c801f00c60acc004817f0136061200fc005001e04fc072820880330014001800f000e0054105813f04121c84004817f030a09b400c821303c607043bf815302924e7c0918285005d00660098007001e000c0088005038e09b41048721001200540c1817f027e01940318019056613ec0c58c1b15fe129441e839307ce30d461f875d006e063200cc011000a0bac031401180060014003801f02fe006487882d10022016c006401f8d06000c0028007001e0064878813f02ce177c006801d8012017200cc00b000600140154015800a014411140138006012a008c0050006002c0b3400f800600140fa40038016001c0028003001205fc00784ad00fd000e002800902fe0f0400480030249003e0048125000a00240bf8185061a00140048185001a09b4007800300220014003817f083e007a008c005000e00240bf8185083e003413684b90976032439b80050416082400c80728007001400180250445003e0028007001a04fc004801118f200740c28023001e06340148013002a084a009c71b0006168c02381db00d6019c33485b90dae186a007c00500460074001800f004e004c0248222801f0074001800f09da1d84029861b10d21b5a011c007000a061400e800d002231e409f8009000600c401e82130046063400ac58b002a)) (q (ReplayFast.packedGroup 3 0x4003800500260024006806d04ce0072006c001000a004c0048185084604fc0e3804d04ce049a004c00d0003001400980070002005463c801c8003002c0028003000e004c007801518f20824390813f0002082c15f807303162bfc41e883b075630d454c8a97050a00cc3d4814516f2151c2c1842d0669000600280030026003c111813f002a31e410480010026001400181850446015c104801518f21c84004801b041e05fc18680110006015c00b804f04f616e404c818f06be01040c040178022011c00b85a900ae01a402c802100f20f6c02f83bd07421842000c1e3000100560058013000e00440028209002a) (ReplayFast.packedGroup 0 0xb0006000400280090026071c0268267000e0dcc04240078006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476674 : (runProg 6 (evenMask 217) (s2476674,get4 s2476674 0) p2476674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h44 h53 h58 h64 h107 h122
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u108 := (R u44 Z2223 44)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476674 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1346 u19 19) u25 25),Z2025,Z2806⟩,⟨⟨Z437,Z3962,Z437,Z437⟩,Z1493,Z2277,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u70 Z664 70),(R Z4038 u107 107),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1618,Z2416,Z3296⟩,⟨⟨Z981,Z4107,Z981,Z981⟩,Z1837,Z2658,Z3574⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3863,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1380,(R u57 Z2070 57),Z2849⟩,⟨⟨Z493,(R Z3987 u29 29),Z493,Z493⟩,Z1519,(R (R Z2327 u105 105) u125 125),(R u44 Z3072 44)⟩,⟨⟨(R u7 Z704 7),Z4055,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1637,Z2465,Z3313⟩,⟨⟨Z1003,(R Z4125 u107 107),Z1003,Z1003⟩,Z1889,Z2679,Z3619⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3886,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1402,(R (R Z2165 u105 105) u108 108),(R Z2884 u64 64)⟩,⟨⟨Z559,Z4003,Z559,Z559⟩,(R (R Z1560 u23 23) u29 29),Z2357,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z761,Z4073,Z761,Z761⟩,Z1725,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3373⟩,⟨⟨Z1181,Z4144,Z1181,Z1181⟩,(R u70 Z1944 70),Z2695,Z3716⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3928,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1419,(R u44 Z2230 44),Z2906⟩,⟨⟨Z619,Z4021,Z619,Z619⟩,Z1579,Z2381,(R Z3236 u64 64)⟩,⟨⟨(R Z895 u81 81),Z4090,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1778,(R (R Z2641 u113 113) u123 123),Z3470⟩,⟨⟨Z1213,Z4166,Z1213,Z1213⟩,(R u7 Z1978 7),Z2765,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1356,Z2039,Z2811⟩,⟨⟨Z450,Z3972,Z450,Z450⟩,(R (R Z1502 u22 22) u29 29),Z2297,(R u122 Z2998 122)⟩,⟨⟨(R u70 Z673 70),Z4042,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1622,(R Z2430 u107 107),Z3300⟩,⟨⟨Z985,Z4112,Z985,Z985⟩,(R Z1847 u108 108),Z2662,Z3579⟩⟩,⟨⟨⟨Z189,Z3873,Z189,Z189⟩,Z1384,(R u44 Z2119 44),(R Z2855 u117 117)⟩,⟨⟨Z506,Z3991,Z506,Z506⟩,Z1529,Z2332,(R u122 Z3093 122)⟩,⟨⟨(R u71 Z720 71),Z4060,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u65 Z1673 65),Z2475,Z3320⟩,⟨⟨(R u70 Z1100 70),(R Z4130 u107 107),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1912 6),Z2683,Z3641⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3904,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1407,(R u44 Z2175 44),Z2888⟩,⟨⟨Z574,Z4009,Z574,Z574⟩,Z1564,Z2361,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z775,(R Z4077 u29 29),Z775,Z775⟩,Z1733,(R u122 Z2578 122),Z3380⟩,⟨⟨Z1190,Z4149,Z1190,Z1190⟩,(R u70 Z1950 70),Z2699,Z3733⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3938,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1423,(R u44 Z2234 44),Z2910⟩,⟨⟨(R Z628 u69 69),Z4025,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1584,Z2388,Z3247⟩,⟨⟨Z933,Z4094,Z933,Z933⟩,(R Z1798 u107 107),(R (R Z2646 u113 113) u123 123),Z3510⟩,⟨(R (R Z1290 u18 18) u25 25),(R u71 Z1994 71),Z2791,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3839,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z1372 u89 89) u123 123),Z2048,(R u53 Z2818 53)⟩,⟨⟨Z460,Z3979,Z460,Z460⟩,Z1510,Z2304,(R u57 Z3003 57)⟩,⟨⟨(R u70 Z679 70),Z4047,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1627,(R u44 Z2436 44),Z3305⟩,⟨⟨Z994,Z4116,Z994,Z994⟩,(R Z1851 u108 108),Z2666,Z3606⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3877,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1388,(R u44 Z2128 44),Z2859⟩,⟨⟨(R Z525 u107 107),(R Z3995 u107 107),(R Z525 u107 107),(R Z525 u107 107)⟩,Z1533,Z2339,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u71 Z727 71),Z4064,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1707,(R Z2482 u108 108),Z3335⟩,⟨⟨(R u71 Z1142 71),Z4134,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1920 6),Z2687,Z3661⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3912 u29 29),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1411,Z2188,Z2893⟩,⟨⟨(R Z578 u108 108),Z4013,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1569,Z2368,(R u122 Z3203 122)⟩,⟨⟨Z784,(R Z4081 u29 29),Z784,Z784⟩,Z1744,Z2594,Z3386⟩,⟨⟨Z1196,Z4154,Z1196,Z1196⟩,(R u7 Z1962 7),Z2753,Z3746⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3946,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1457,(R u44 Z2238 44),(R u57 Z2924 57)⟩,⟨⟨(R u6 Z642 6),Z4030,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1589,Z2396,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z950 u81 81),Z4099,(R Z950 u81 81),(R Z950 u81 81)⟩,(R u44 Z1810 44),Z2650,Z3546⟩,⟨(R (R (R Z1294 u18 18) u25 25) u58 58),(R u71 Z2002 71),Z2796,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1376,Z2059,Z2838⟩,⟨⟨Z472,Z3983,Z472,Z472⟩,Z1514,(R (R Z2323 u105 105) u125 125),(R u57 Z3013 57)⟩,⟨⟨(R u7 Z695 7),Z4051,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1633,(R u44 Z2448 44),Z3309⟩,⟨⟨Z999,Z4121,Z999,Z999⟩,(R (R Z1874 u5 5) u33 33),Z2675,Z3613⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3881,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1392,(R u122 Z2160 122),Z2869⟩,⟨⟨(R u44 Z540 44),Z3999,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1544,Z2346,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z735,Z4068,Z735,Z735⟩,Z1720,(R Z2486 u108 108),Z3352⟩,⟨⟨(R u71 Z1155 71),Z4139,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1935 70),Z2691,Z3696⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3920 u107 107),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1415,(R u44 Z2226 44),Z2901⟩,⟨⟨Z609,Z4017,Z609,Z609⟩,Z1573,Z2374,(R Z3232 u64 64)⟩,⟨⟨Z882,(R Z4086 u29 29),Z882,Z882⟩,Z1763,(R (R Z2620 u19 19) u49 49),Z3417⟩,⟨⟨Z1204,Z4162,Z1204,Z1204⟩,(R u7 Z1973 7),(R u53 Z2758 53),Z3762⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3954,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1478 u85 85) u125 125),(R u44 Z2242 44),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u6 Z650 6),(R Z4034 u29 29),(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1613 u64 64),Z2404,Z3292⟩,⟨⟨(R Z976 u19 19),(R Z4103 u107 107),(R Z976 u19 19),(R Z976 u19 19)⟩,Z1828,Z2654,Z3566⟩,⟨(R Z1316 u89 89),Z2011,(R Z2802 u117 117),Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1347 u19 19),Z2028,(R u53 Z2807 53)⟩,⟨⟨Z440,Z3964,Z440,Z440⟩,Z1494,Z2278,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u70 Z667 70),Z4039,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1619,Z2418,Z3297⟩,⟨⟨Z982,Z4109,Z982,Z982⟩,Z1838,Z2659,Z3575⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3864,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1381,(R u57 Z2076 57),Z2850⟩,⟨⟨(R (R Z496 u3 3) u9 9),(R Z3988 u29 29),(R (R Z496 u3 3) u9 9),(R (R Z496 u3 3) u9 9)⟩,Z1522,(R (R Z2328 u105 105) u125 125),(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4056,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1638,Z2469,Z3314⟩,⟨⟨(R u70 Z1095 70),(R Z4126 u107 107),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1901 u69 69) u117 117),Z2680,Z3620⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3898,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1403,(R u44 Z2171 44),(R Z2885 u64 64)⟩,⟨⟨Z564,Z4004,Z564,Z564⟩,Z1561,Z2358,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z766,Z4074,Z766,Z766⟩,Z1727,(R (R Z2564 u18 18) u49 49),Z3375⟩,⟨⟨(R (R Z1184 u22 22) u23 23),Z4145,(R (R Z1184 u22 22) u23 23),(R (R Z1184 u22 22) u23 23)⟩,(R u70 Z1946 70),Z2696,Z3719⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3932,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1420,(R u44 Z2231 44),Z2907⟩,⟨⟨Z622,(R Z4022 u107 107),Z622,Z622⟩,Z1581,Z2382,Z3237⟩,⟨⟨(R Z896 u81 81),Z4091,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1784,(R (R Z2642 u113 113) u123 123),Z3472⟩,⟨⟨Z1214,Z4167,Z1214,Z1214⟩,(R u71 Z1988 71),Z2767,Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3833,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1365,Z2042,Z2812⟩,⟨⟨Z451,Z3974,Z451,Z451⟩,(R (R Z1505 u22 22) u29 29),Z2299,(R u57 Z3000 57)⟩,⟨⟨(R u70 Z674 70),Z4044,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1623,(R Z2433 u107 107),Z3302⟩,⟨⟨Z986,(R Z4113 u107 107),Z986,Z986⟩,Z1848,Z2663,Z3598⟩⟩,⟨⟨⟨Z190,Z3874,Z190,Z190⟩,Z1385,(R u44 Z2121 44),(R Z2856 u117 117)⟩,⟨⟨Z512,Z3992,Z512,Z512⟩,Z1530,Z2334,Z3096⟩,⟨⟨(R u71 Z721 71),Z4061,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u65 Z1679 65),Z2476,Z3328⟩,⟨⟨(R u70 Z1102 70),(R Z4131 u107 107),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1914 6),Z2684,Z3642⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3906,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1408,(R u44 Z2177 44),Z2889⟩,⟨⟨(R Z575 u108 108),Z4010,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1565,Z2362,(R u122 Z3197 122)⟩,⟨⟨Z777,(R Z4078 u29 29),Z777,Z777⟩,Z1741,(R u122 Z2581 122),Z3382⟩,⟨⟨Z1191,Z4150,Z1191,Z1191⟩,(R u70 Z1951 70),(R u53 Z2702 53),Z3735⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3941,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1424,(R u44 Z2235 44),Z2911⟩,⟨⟨Z633,Z4026,Z633,Z633⟩,Z1585,Z2390,Z3257⟩,⟨⟨Z942,Z4095,Z942,Z942⟩,Z1799,Z2647,Z3512⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),(R u71 Z1997 71),Z2792,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3841,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1373 u123 123),Z2049,(R u53 Z2820 53)⟩,⟨⟨Z463,Z3980,Z463,Z463⟩,Z1511,Z2306,(R u57 Z3010 57)⟩,⟨⟨Z682,Z4048,Z682,Z682⟩,Z1628,Z2437,Z3306⟩,⟨⟨Z995,Z4117,Z995,Z995⟩,Z1852,Z2667,Z3608⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3878,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1389,(R u44 Z2130 44),Z2860⟩,⟨⟨(R Z526 u107 107),(R Z3996 u107 107),(R Z526 u107 107),(R Z526 u107 107)⟩,Z1534,Z2341,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z729 71),Z4065,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1710,(R Z2483 u108 108),Z3337⟩,⟨⟨(R u71 Z1144 71),Z4136,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1923 6),Z2688,Z3663⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3914,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1412,Z2196,Z2895⟩,⟨⟨(R Z579 u108 108),Z4014,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1570,Z2369,(R Z3208 u125 125)⟩,⟨⟨Z786,(R Z4082 u29 29),Z786,Z786⟩,Z1745,(R Z2615 u49 49),Z3388⟩,⟨⟨Z1198,Z4155,Z1198,Z1198⟩,(R u7 Z1967 7),(R u53 Z2754 53),Z3749⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3948,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1475 u85 85) u89 89),(R u44 Z2239 44),(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58)⟩,⟨⟨(R u6 Z644 6),Z4031,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1609 u64 64),Z2398,(R Z3261 u125 125)⟩,⟨⟨Z951,Z4100,Z951,Z951⟩,(R u44 Z1817 44),Z2651,Z3550⟩,⟨(R (R Z1295 u18 18) u58 58),(R u71 Z2003 71),Z2797,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1377,Z2060,Z2839⟩,⟨⟨Z473,Z3984,Z473,Z473⟩,Z1516,(R Z2324 u105 105),(R u57 Z3014 57)⟩,⟨⟨(R u7 Z700 7),Z4052,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1634,(R Z2459 u64 64),Z3310⟩,⟨⟨Z1000,Z4122,Z1000,Z1000⟩,Z1879,Z2676,Z3614⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3882,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1393,Z2161,(R Z2880 u64 64)⟩,⟨⟨Z554,Z4000,Z554,Z554⟩,Z1553,Z2348,Z3158⟩,⟨⟨Z739,Z4069,Z739,Z739⟩,Z1721,(R Z2487 u108 108),Z3353⟩,⟨⟨(R u71 Z1156 71),Z4140,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1938 70),Z2692,Z3708⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3922,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1416,(R u44 Z2227 44),Z2902⟩,⟨⟨Z613,(R Z4018 u29 29),Z613,Z613⟩,Z1575,Z2377,(R Z3233 u64 64)⟩,⟨⟨Z884,(R Z4087 u29 29),Z884,Z884⟩,(R (R Z1768 u3 3) u33 33),Z2627,Z3425⟩,⟨⟨Z1207,Z4163,Z1207,Z1207⟩,(R u7 Z1974 7),(R u53 Z2759 53),Z3763⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3956,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R (R Z1479 u85 85) u89 89) u125 125),(R u44 Z2243 44),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u6 Z651 6),Z4035,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1615,Z2410,Z3293⟩,⟨⟨(R Z977 u18 18),Z4104,(R Z977 u18 18),(R Z977 u18 18)⟩,Z1829,Z2655,Z3568⟩,⟨Z1322,Z2017,(R Z2803 u117 117),Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1353,Z2033,(R u53 Z2808 53)⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3966,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1497,Z2281,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u70 Z668 70),Z4040,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1620,Z2422,Z3298⟩,⟨⟨Z983,Z4110,Z983,Z983⟩,Z1841,Z2660,Z3577⟩⟩,⟨⟨⟨Z187,Z3866,Z187,Z187⟩,Z1382,Z2117,(R Z2853 u117 117)⟩,⟨⟨Z501,Z3989,Z501,Z501⟩,Z1523,Z2329,(R u122 Z3089 122)⟩,⟨⟨(R u71 Z714 71),Z4057,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1639,Z2470,Z3315⟩,⟨⟨(R u70 Z1097 70),(R Z4128 u107 107),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1904 u69 69) u117 117),Z2681,Z3632⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3901,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1404,(R u44 Z2172 44),Z2886⟩,⟨⟨Z567,Z4007,Z567,Z567⟩,Z1562,Z2359,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z771,Z4075,Z771,Z771⟩,Z1730,(R (R (R Z2565 u18 18) u49 49) u58 58),Z3376⟩,⟨⟨(R (R Z1186 u22 22) u23 23),Z4146,(R (R Z1186 u22 22) u23 23),(R (R Z1186 u22 22) u23 23)⟩,(R u70 Z1947 70),Z2697,Z3722⟩⟩,⟨⟨⟨Z315,Z3934,Z315,Z315⟩,Z1421,(R u44 Z2232 44),Z2908⟩,⟨⟨Z625,Z4023,Z625,Z625⟩,Z1582,Z2383,Z3245⟩,⟨⟨Z929,(R Z4092 u107 107),Z929,Z929⟩,(R Z1794 u107 107),(R Z2643 u113 113),Z3508⟩,⟨Z1215,(R u71 Z1991 71),Z2770,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3835,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1370 u89 89) u123 123),Z2043,Z2814⟩,⟨⟨Z457,Z3976,Z457,Z457⟩,Z1508,Z2301,(R u57 Z3001 57)⟩,⟨⟨(R u70 Z676 70),Z4045,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1624,(R Z2434 u107 107),Z3303⟩,⟨⟨Z987,Z4114,Z987,Z987⟩,(R Z1849 u108 108),Z2664,Z3602⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3875,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1386,Z2122,Z2857⟩,⟨⟨(R Z522 u107 107),Z3993,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1531,Z2335,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u71 Z723 71),Z4062,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1687 u105 105) u113 113),Z2477,Z3331⟩,⟨⟨(R u70 Z1103 70),Z4132,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1915 6),Z2685,Z3651⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3908,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1409,Z2183,Z2890⟩,⟨⟨(R Z576 u108 108),Z4011,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1566,Z2366,Z3199⟩,⟨⟨Z778,(R Z4079 u29 29),Z778,Z778⟩,Z1742,Z2583,Z3384⟩,⟨⟨Z1193,Z4151,Z1193,Z1193⟩,Z1952,(R u53 Z2703 53),Z3737⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3942,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1425,(R u44 Z2236 44),(R u57 Z2919 57)⟩,⟨⟨(R u6 Z635 6),Z4028,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1586,Z2392,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z945 u81 81),Z4096,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1800,Z2648,Z3515⟩,⟨(R (R Z1292 u25 25) u58 58),(R u71 Z1999 71),Z2793,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1374 u89 89) u123 123),Z2051,Z2823⟩,⟨⟨Z468,Z3981,Z468,Z468⟩,Z1512,Z2311,(R u57 Z3011 57)⟩,⟨⟨Z686,(R Z4049 u29 29),Z686,Z686⟩,Z1629,(R u44 Z2442 44),Z3307⟩,⟨⟨Z996,Z4119,Z996,Z996⟩,(R u53 Z1860 53),Z2668,Z3610⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3879,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1390,(R u44 Z2132 44),Z2862⟩,⟨⟨Z527,Z3997,Z527,Z527⟩,Z1540,Z2343,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u71 Z730 71),Z4066,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1715 u2 2) u33 33),(R Z2484 u108 108),Z3339⟩,⟨⟨(R u71 Z1146 71),Z4137,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1924 6),Z2689,Z3670⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3916,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1413,(R u44 Z2224 44),Z2896⟩,⟨⟨Z580,Z4015,Z580,Z580⟩,Z1571,Z2371,Z3211⟩,⟨⟨Z787,(R Z4083 u29 29),Z787,Z787⟩,Z1746,(R (R Z2616 u19 19) u49 49),Z3390⟩,⟨⟨Z1200,Z4156,Z1200,Z1200⟩,(R u7 Z1968 7),(R u53 Z2755 53),Z3756⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3950,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R (R Z1476 u85 85) u89 89) u125 125),(R u44 Z2240 44),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u6 Z647 6),Z4032,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1610 u64 64),Z2399,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R (R Z973 u18 18) u19 19),Z4101,(R (R Z973 u18 18) u19 19),(R (R Z973 u18 18) u19 19)⟩,Z1822,Z2652,Z3563⟩,⟨(R u122 Z1308 122),(R u71 Z2004 71),(R Z2800 u117 117),Z3799⟩⟩⟩,⟨⟨⟨⟨Z141,Z3861,Z141,Z141⟩,Z1378,Z2061,Z2840⟩,⟨⟨Z474,Z3985,Z474,Z474⟩,Z1517,(R (R Z2325 u105 105) u125 125),(R u57 Z3015 57)⟩,⟨⟨(R u7 Z701 7),(R Z4053 u107 107),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1635,Z2463,Z3311⟩,⟨⟨Z1001,(R Z4123 u107 107),Z1001,Z1001⟩,Z1880,Z2677,Z3615⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3883,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1394,(R u122 Z2162 122),(R Z2881 u64 64)⟩,⟨⟨Z556,Z4001,Z556,Z556⟩,(R (R Z1555 u23 23) u29 29),Z2351,Z3168⟩,⟨⟨Z751,Z4070,Z751,Z751⟩,Z1722,Z2541,Z3355⟩,⟨⟨(R Z1158 u85 85),Z4141,(R Z1158 u85 85),(R Z1158 u85 85)⟩,(R u70 Z1940 70),Z2693,Z3710⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3924,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1417,(R u44 Z2228 44),Z2903⟩,⟨⟨Z616,Z4019,Z616,Z616⟩,Z1576,Z2379,(R Z3234 u64 64)⟩,⟨⟨(R Z892 u81 81),(R Z4088 u29 29),(R Z892 u81 81),(R Z892 u81 81)⟩,Z1773,Z2630,Z3443⟩,⟨⟨Z1210,Z4164,Z1210,Z1210⟩,(R u7 Z1976 7),(R u53 Z2761 53),Z3775⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3958,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R (R Z1480 u85 85) u89 89) u125 125),(R u44 Z2245 44),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u6 Z653 6),Z4036,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1616,Z2411,Z3294⟩,⟨⟨Z978,Z4105,Z978,Z978⟩,Z1831,Z2656,Z3570⟩,⟨(R (R Z1344 u19 19) u25 25),Z2019,(R Z2804 u117 117),Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1354,Z2038,(R u53 Z2809 53)⟩,⟨⟨Z448,Z3968,Z448,Z448⟩,Z1500,Z2287,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u70 Z670 70),Z4041,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1621,Z2424,Z3299⟩,⟨⟨Z984,Z4111,Z984,Z984⟩,(R Z1846 u108 108),Z2661,Z3578⟩⟩,⟨⟨⟨Z188,Z3868,Z188,Z188⟩,Z1383,(R u44 Z2118 44),(R Z2854 u117 117)⟩,⟨⟨Z503,Z3990,Z503,Z503⟩,Z1528,Z2330,(R u122 Z3091 122)⟩,⟨⟨(R u71 Z717 71),Z4059,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u65 Z1670 65),Z2471,Z3316⟩,⟨⟨(R u70 Z1099 70),(R Z4129 u107 107),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1905,Z2682,Z3635⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3902,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1406,(R u44 Z2174 44),Z2887⟩,⟨⟨Z570,Z4008,Z570,Z570⟩,Z1563,Z2360,(R Z3183 u58 58)⟩,⟨⟨Z772,Z4076,Z772,Z772⟩,Z1731,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3378⟩,⟨⟨(R (R Z1187 u22 22) u23 23),Z4147,(R (R Z1187 u22 22) u23 23),(R (R Z1187 u22 22) u23 23)⟩,(R u70 Z1949 70),Z2698,Z3725⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3936,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1422,(R u44 Z2233 44),Z2909⟩,⟨⟨(R Z627 u69 69),Z4024,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1583,Z2385,Z3246⟩,⟨⟨Z931,Z4093,Z931,Z931⟩,(R Z1797 u107 107),(R (R Z2644 u113 113) u123 123),Z3509⟩,⟨Z1269,(R u71 Z1993 71),Z2790,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3837,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z1371 u89 89) u123 123),Z2045,(R u53 Z2817 53)⟩,⟨⟨Z459,Z3978,Z459,Z459⟩,Z1509,Z2302,(R u57 Z3002 57)⟩,⟨⟨(R u70 Z677 70),Z4046,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1626,Z2435,Z3304⟩,⟨⟨Z991,Z4115,Z991,Z991⟩,(R Z1850 u108 108),Z2665,Z3603⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3876,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1387,Z2126,(R Z2858 u117 117)⟩,⟨⟨(R Z524 u107 107),Z3994,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1532,Z2337,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z726 71),(R Z4063 u29 29),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1693,Z2481,Z3333⟩,⟨⟨(R Z1105 u85 85),Z4133,(R Z1105 u85 85),(R Z1105 u85 85)⟩,(R u6 Z1918 6),Z2686,Z3654⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3910,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1410,Z2185,Z2891⟩,⟨⟨(R Z577 u108 108),Z4012,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1567,Z2367,(R u122 Z3202 122)⟩,⟨⟨Z781,(R (R Z4080 u29 29) u107 107),Z781,Z781⟩,Z1743,(R Z2590 u113 113),Z3385⟩,⟨⟨Z1194,Z4152,Z1194,Z1194⟩,Z1958,(R u53 (R Z2721 u49 49) 53),Z3742⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3944,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1427,(R u44 Z2237 44),(R u57 Z2921 57)⟩,⟨⟨(R u6 Z641 6),Z4029,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1587,Z2394,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z947 u81 81),Z4098,(R Z947 u81 81),(R Z947 u81 81)⟩,(R u44 Z1804 44),Z2649,Z3545⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),(R u71 Z2000 71),Z2794,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1375,Z2054,Z2837⟩,⟨⟨Z469,Z3982,Z469,Z469⟩,Z1513,Z2317,(R u57 Z3012 57)⟩,⟨⟨(R u7 Z694 7),Z4050,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1632,(R u44 Z2446 44),Z3308⟩,⟨⟨Z998,Z4120,Z998,Z998⟩,(R u53 Z1866 53),Z2674,Z3611⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3880,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1391,(R Z2142 u58 58),Z2866⟩,⟨⟨Z528,Z3998,Z528,Z528⟩,Z1541,Z2345,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z732 71),(R Z4067 u107 107),(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1716 u2 2) u33 33),Z2485,Z3341⟩,⟨⟨(R u71 Z1153 71),Z4138,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1925 6),Z2690,Z3689⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3918,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1414,(R u44 Z2225 44),Z2899⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z4016,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1572,Z2372,Z3231⟩,⟨⟨Z789,(R Z4084 u29 29),Z789,Z789⟩,Z1754,(R (R Z2618 u19 19) u49 49),Z3412⟩,⟨⟨Z1202,Z4157,Z1202,Z1202⟩,(R u7 Z1971 7),(R u53 Z2756 53),Z3757⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z3952 u29 29),(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1477 u89 89) u125 125),(R u44 Z2241 44),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u6 Z648 6),Z4033,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1612 u64 64),Z2401,Z3291⟩,⟨⟨(R (R Z975 u18 18) u19 19),Z4102,(R (R Z975 u18 18) u19 19),(R (R Z975 u18 18) u19 19)⟩,Z1826,Z2653,Z3564⟩,⟨(R u122 Z1315 122),Z2005,(R Z2801 u117 117),Z3801⟩⟩⟩,⟨⟨⟨⟨Z161,Z3862,Z161,Z161⟩,Z1379,(R u57 Z2067 57),Z2841⟩,⟨⟨Z484,Z3986,Z484,Z484⟩,Z1518,(R Z2326 u125 125),Z3052⟩,⟨⟨(R u7 Z703 7),Z4054,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1636,Z2464,Z3312⟩,⟨⟨Z1002,(R Z4124 u107 107),Z1002,Z1002⟩,Z1883,Z2678,Z3616⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3884,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1395,(R u122 Z2163 122),(R Z2883 u64 64)⟩,⟨⟨Z558,Z4002,Z558,Z558⟩,(R (R Z1558 u23 23) u29 29),Z2356,Z3178⟩,⟨⟨Z758,Z4071,Z758,Z758⟩,Z1724,(R (R Z2562 u49 49) u58 58),Z3372⟩,⟨⟨Z1163,Z4143,Z1163,Z1163⟩,(R u70 Z1941 70),Z2694,Z3713⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3926,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1418,(R u44 Z2229 44),Z2904⟩,⟨⟨Z618,Z4020,Z618,Z618⟩,Z1578,Z2380,(R Z3235 u64 64)⟩,⟨⟨(R Z894 u81 81),(R Z4089 u29 29),(R Z894 u81 81),(R Z894 u81 81)⟩,Z1775,Z2639,Z3469⟩,⟨⟨Z1212,Z4165,Z1212,Z1212⟩,(R u7 Z1977 7),Z2764,Z3776⟩⟩,⟨⟨⟨Z421,(R Z3960 u107 107),Z421,Z421⟩,Z1481,Z2276,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u70 Z661 70),Z4037,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1617,Z2412,Z3295⟩,⟨⟨Z979,Z4106,Z979,Z979⟩,Z1832,Z2657,Z3572⟩,⟨(R Z1345 u25 25),Z2023,Z2805,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476674 ok2476674)
