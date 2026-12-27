import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2173255 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 2105533) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 119856968712216) (lf 1351717) (lf 1351717)) (lf 140200686117039) (lf 6241869851)) (node (node (lf 647185) (lf 3227927) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 128655746220096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926090784102505085681668) (lf 9371954918371161194654)) (node (node (lf 118208171548823) (lf 3309933) (lf 118208171548823) (lf 118208171548823)) (lf 35737416605737) (lf 129206509478091) (lf 7584161893)) (node (node (lf 10805813403) (lf 12482723847) (lf 10805813403) (lf 10805813403)) (lf 101717107875993) (lf 132505178595529) (lf 110620845065368920025317422))) (node (node (node (lf 73733) (lf 140203773386943) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 11275108392) (lf 1368103) (lf 1368103)) (lf 35738356162593) (lf 51133398294557)) (node (node (lf 139273) (lf 3162407) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 15435874388) (lf 129205167022243) (lf 129205167022243)) (lf 56630687948871) (lf 123710025212121)) (node (node (lf 3246879172297385738248) (lf 1089543) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 7084346957107568115856) (lf 6241755205) (lf 128108541313192)) (node (node (lf 6375596059) (lf 15435874311) (lf 6375596059) (lf 6375596059)) (lf 104466222637226) (lf 48384216432660) (lf 140203773452495))) (node (node (node (lf 1630343) (lf 141303419248833) (lf 1630343) (lf 1630343)) (node (lf 100617059377319) (lf 16107044916) (lf 100617059377319) (lf 100617059377319)) (lf 106115557171377) (lf 69825498701915)) (node (node (lf 84672462880915) (lf 3309885) (lf 84672462880915) (lf 84672462880915)) (node (lf 12684992683) (lf 139652607492186) (lf 12684992683) (lf 12684992683)) (lf 8486466157489772093574) (lf 59380608049220)) (node (node (lf 7969822190145161576584) (lf 12885991488) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 30790016876566) (lf 5436465223) (lf 62129722712165)) (node (node (lf 1318945) (lf 12482723857) (lf 1318945) (lf 1318945)) (lf 106115557187741) (lf 122060220711062) (lf 508967238012370992))) (node (node (node (lf 368669) (lf 3244301) (lf 368669) (lf 368669)) (node (lf 3837174991453258285064) (lf 12482936890) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 5033746499) (lf 140202833862875)) (node (node (lf 1237015) (lf 3195211) (lf 1237015) (lf 1237015)) (lf 7449468967) (lf 128107668906183) (lf 130857454854342)) (node (node (lf 102815008776339) (lf 15704563818) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558553) (lf 14966972615) (lf 1080994218401956012)) (node (node (lf 123705863938201) (lf 15435874321) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956063) (lf 5973385241) (lf 132506789224625)))) (node (node (node (node (lf 9518817198302440767492) (lf 1941693) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357404707) (lf 128653061865496) (lf 55528357404707) (lf 55528357404707)) (lf 140200551866551) (lf 121510733373595)) (node (node (lf 9961593105864873607174) (lf 3195163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 117661166649416) (lf 58827831861283) (lf 58827831861283)) (lf 109964384813188) (lf 1843297)) (node (node (lf 118209782145171) (lf 3285391) (lf 118209782145171) (lf 118209782145171)) (lf 91880723694654925561987088) (lf 120410416439491) (lf 7047258153)) (node (node (lf 10805813397) (lf 13422362631) (lf 10805813397) (lf 10805813397)) (lf 101717040758936) (lf 132506252353741) (lf 132507192090831))) (node (node (node (lf 1122437) (lf 1153061708313116862) (lf 1122437) (lf 1122437)) (node (lf 30239724216359) (lf 139649252048936) (lf 30239724216359) (lf 30239724216359)) (lf 292768064666533920) (lf 12839352759550854397980)) (node (node (lf 1187977) (lf 3326247) (lf 1187977) (lf 1187977)) (node (lf 1053944578930204834) (lf 119861129461846) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 113812943986883) (lf 141302345490593)) (node (node (lf 88520954929289) (lf 1187973) (lf 88520954929289) (lf 88520954929289)) (lf 31339638464533) (lf 14027432139) (lf 7449960491)) (node (node (lf 3468267126628559306774) (lf 16107044871) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 104466155389082) (lf 51682952798278) (lf 8855513644349823500462))) (node (node (node (lf 79791760533807327459983364) (lf 3195139) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338427555) (lf 109963377180726) (lf 127005338427555) (lf 127005338427555)) (lf 141300197728417) (lf 53332690001951)) (node (node (lf 29139004465171) (lf 3350935) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906250925) (lf 131956428636256) (lf 15906250925) (lf 15906250925)) (lf 48933166964805) (lf 1892455)) (node (node (lf 32437539397651) (lf 1089620) (lf 32437539397651) (lf 32437539397651)) (lf 101717107859607) (lf 6375989323) (lf 59930565189677)) (node (node (lf 35736342732825) (lf 13422362641) (lf 35736342732825) (lf 35736342732825)) (lf 12953559213) (lf 5973401685) (lf 132507192107217))) (node (node (node (lf 1286289) (lf 3162383) (lf 1286289) (lf 1286289)) (node (lf 101716705222823) (lf 12483067962) (lf 101716705222823) (lf 101716705222823)) (lf 13624729795) (lf 123710025162911)) (node (node (lf 47830836387863) (lf 3211601) (lf 47830836387863) (lf 47830836387863)) (lf 12819243183) (lf 128107668971721) (lf 1071984270166769830)) (node (node (lf 837756402579759250) (lf 17046741118) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542185) (lf 1712209) (lf 62129856929871)) (node (node (lf 8264866511433774596240) (lf 16107044881) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216672815) (lf 5973286937) (lf 9445818464107209818288)))) (node (node (node (node (lf 1204359) (lf 8523735135) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 100066832859176) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833759) (lf 999920078253801626)) (node (node (lf 1302663) (lf 3211553) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 126457259802696) (lf 102816082665643) (lf 102816082665643)) (lf 47833655337027) (lf 53332555800657)) (node (node (lf 7896026205551422750854) (lf 3162491) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132503030849709) (lf 981897982156300482) (lf 62129453998121)) (node (node (lf 14832345237) (lf 14362001415) (lf 14832345237) (lf 14832345237)) (lf 4094124075) (lf 8855446076609906966672) (lf 132507192058031))) (node (node (node (lf 1105927) (lf 17249067233) (lf 1105927) (lf 1105927)) (node (lf 56628003266595) (lf 13422362676) (lf 56628003266595) (lf 56628003266595)) (lf 106115691421881) (lf 14832853197)) (node (node (lf 1204243) (lf 3309867) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 128657222615126) (lf 3288703013) (lf 3288703013)) (lf 127007486189767) (lf 141302345375905)) (node (node (lf 119307280507017) (lf 11275378728) (lf 119307280507017) (lf 119307280507017)) (lf 30789882642452) (lf 14027432133) (lf 130307900137643)) (node (node (lf 14966595743) (lf 10200743953) (lf 14966595743) (lf 14966595743)) (lf 35738222026781) (lf 122610110881991) (lf 1974385))) (node (node (node (lf 7379382255801213173892) (lf 3326211) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486285992611741450374) (lf 123157516910646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933595545776) (lf 69825364451415)) (node (node (lf 46731190542357) (lf 3293509) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 16107044964) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 3246987285079943315464) (lf 60480119693350)) (node (node (lf 10404368998033204142098) (lf 14630821978) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167352037526) (lf 4058707078566841499718) (lf 13429720636300764741676)) (node (node (lf 87045020344130017658339344) (lf 14362001425) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356244535) (lf 53332287348761) (lf 132507192074417))) (node (node (node (lf 1417349) (lf 3293455) (lf 1417349) (lf 1417349)) (node (lf 128104984289445) (lf 139650460008506) (lf 128104984289445) (lf 128104984289445)) (lf 55530236715075) (lf 140202699612375)) (node (node (lf 47832446984211) (lf 3195229) (lf 47832446984211) (lf 47832446984211)) (lf 16040452267) (lf 8560262138234951729288) (lf 7047274597)) (node (node (lf 6241361947) (lf 10200743943) (lf 6241361947) (lf 6241361947)) (lf 3825639465) (lf 62127843418185) (lf 62129856897071)) (node (node (lf 2617548835) (lf 92369177608216) (lf 2617548835) (lf 2617548835)) (lf 96114251522628260181950494) (lf 123709622395033) (lf 1040475)))) (node (node (node (node (lf 1597587) (lf 69826371108926) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 11274977320) (lf 95119098552483) (lf 95119098552483)) (lf 9371806279240076607646) (lf 53332555817045)) (node (node (lf 1695903) (lf 3195173) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 14362001492) (lf 129205167038635) (lf 129205167038635)) (lf 56630687899719) (lf 436900847076180000)) (node (node (lf 18143619768329) (lf 3277179) (lf 18143619768329) (lf 18143619768329)) (lf 106114751766697) (lf 5167996997) (lf 128108608430249)) (node (node (lf 2214846491) (lf 15033171975) (lf 2214846491) (lf 2214846491)) (lf 105016045559979) (lf 48933972254741) (lf 131407411994831))) (node (node (node (lf 581639) (lf 141304358772929) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 15033172020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197744825) (lf 1008927827197264028)) (node (node (lf 14295127719955) (lf 3260721) (lf 14295127719955) (lf 14295127719955)) (node (lf 7315234853) (lf 14630551642) (lf 7315234853) (lf 7315234853)) (lf 127008023044291) (lf 9445746397716005126304)) (node (node (lf 6789122479188201341064) (lf 12214902838) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638441930775) (lf 15906480325) (lf 1071986469458493610)) (node (node (lf 12819095703) (lf 426001) (lf 12819095703) (lf 12819095703)) (lf 35738221977629) (lf 999917878962077846) (lf 62129722499121))) (node (node (node (lf 630801) (lf 3227913) (lf 630801) (lf 630801)) (node (lf 26940786663433) (lf 131953610063926) (lf 26940786663433) (lf 26940786663433)) (lf 9445602263833815416992) (lf 105784551419033653416149022)) (node (node (lf 83418980732527781374738436) (lf 3227975) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 139653412798566) (lf 4228259887) (lf 4228259887)) (lf 128106595147973) (lf 131407277777095)) (node (node (lf 120407194837147) (lf 1089636) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558581) (lf 16040730831) (lf 15906726093)) (node (node (lf 106113677910169) (lf 15033171985) (lf 106113677910169) (lf 106113677910169)) (lf 35738356211759) (lf 6510288981) (lf 132507057856689))) (node (node (node (lf 1679533) (lf 3227925) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 119859653066816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412161093) (lf 140202699579599)) (node (node (lf 87421443301523) (lf 3318163) (lf 87421443301523) (lf 87421443301523)) (lf 8781505959783715651750) (lf 12175256455500821782594) (lf 62129454243913)) (node (node (lf 4093878293) (lf 425991) (lf 4093878293) (lf 4093878293)) (lf 4362543129) (lf 101553901283135817486237712) (lf 61030076833871)) (node (node (lf 11208532131) (lf 105563317338136) (lf 11208532131) (lf 11208532131)) (lf 140200686117051) (lf 123159866572952) (lf 745531))))) (node (node (node (node (node (lf 286739) (lf 17248919773) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 123155503644696) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117023) (lf 423388948615217178)) (node (node (lf 385055) (lf 3277079) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 131954281152576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97926681079912863791333380) (lf 9371954918371161129118)) (node (node (lf 118209782161559) (lf 3342701) (lf 118209782161559) (lf 118209782161559)) (lf 62125695672361) (lf 120410282221763) (lf 62129454227529)) (node (node (lf 10537361557) (lf 12483354682) (lf 10537361557) (lf 10537361557)) (lf 106115288604825) (lf 132506252353743) (lf 110621361574202983892762670))) (node (node (node (lf 172037) (lf 140754603065566) (lf 172037) (lf 172037)) (node (lf 25841275035683) (lf 126455112319016) (lf 25841275035683) (lf 25841275035683)) (lf 35738221944865) (lf 53332555767885)) (node (node (lf 270353) (lf 3211559) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 15704342612) (lf 837765199746654370) (lf 837765199746654370)) (lf 98530627489893313900199942) (lf 141302345490649)) (node (node (lf 3246879176145877778440) (lf 1106053) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 8855234388183685070992) (lf 7315497029) (lf 131957033337000)) (node (node (lf 4228112407) (lf 15436144742) (lf 4228112407) (lf 4228112407)) (lf 104466222637210) (lf 414379549934518292) (lf 140203773452463))) (node (node (node (lf 1122313) (lf 1157564758318907584) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 17046683700) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728441) (lf 53332690034719)) (node (node (lf 1220629) (lf 3211583) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 15033204832) (lf 15906218155) (lf 15906218155)) (lf 8486466157489704943750) (lf 59380608049188)) (node (node (lf 7969822190145161560200) (lf 13422362629) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 279253966913847318) (lf 6376005711) (lf 62129722712141)) (node (node (lf 35736342749209) (lf 12483436602) (lf 35736342749209) (lf 35736342749209)) (lf 12953559227) (lf 1777753) (lf 508966138500743216))) (node (node (node (lf 630813) (lf 3260685) (lf 630813) (lf 630813)) (node (lf 3837174995301750325256) (lf 117660227125306) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 40686628405315) (lf 123710025195679)) (node (node (lf 30238247673875) (lf 3293515) (lf 30238247673875) (lf 30238247673875)) (lf 7449600047) (lf 128107132035269) (lf 130857454854310)) (node (node (lf 120407194820755) (lf 16107044869) (lf 120407194820755) (lf 120407194820755)) (lf 4362543159) (lf 16040714439) (lf 1957999)) (node (node (lf 123708011454621) (lf 15436226662) (lf 123708011454621) (lf 123708011454621)) (lf 34638576148527) (lf 6510288969) (lf 9445818464107210014928)))) (node (node (node (node (lf 1204357) (lf 1810621) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 131951596797976) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866543) (lf 122610245001371)) (node (node (lf 1302673) (lf 3244315) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 119860189937736) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 112163408068740) (lf 53332690051153)) (node (node (lf 118209782210711) (lf 3309935) (lf 118209782210711) (lf 118209782210711)) (lf 91882494582086001678942224) (lf 129206509461699) (lf 57731139051561)) (node (node (lf 12684894365) (lf 13422878792) (lf 12684894365) (lf 12684894365)) (lf 105565532782744) (lf 132506252353737) (lf 132507192090799))) (node (node (node (lf 1220741) (lf 1153061708313116862) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 12214255668) (lf 56628003282983) (lf 56628003282983)) (lf 292768064666468384) (lf 123709890977997)) (node (node (lf 1319057) (lf 3162411) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 123159664394326) (lf 1417261) (lf 1417261)) (lf 118210990497987) (lf 123709890961569)) (node (node (lf 101715631349911) (lf 10200743941) (lf 101715631349911) (lf 101715631349911)) (lf 33538661720085) (lf 13758980293) (lf 495455339819909162)) (node (node (lf 10805829787) (lf 16107233392) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 51682952798230) (lf 9372026984762365821102))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875298467) (lf 12214501430) (lf 127005875298467) (lf 127005875298467)) (lf 141300197695665) (lf 69825498701903)) (node (node (lf 46731190509587) (lf 3178821) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992677) (lf 139653010145376) (lf 12684992677) (lf 12684992677)) (lf 48933703852103) (lf 57731273252903)) (node (node (lf 50029725442067) (lf 14362001413) (lf 50029725442067) (lf 50029725442067)) (lf 105015642742935) (lf 6375989319) (lf 62129722662989)) (node (node (lf 53328528777241) (lf 13422960712) (lf 53328528777241) (lf 53328528777241)) (lf 12953559197) (lf 48934106603545) (lf 132507192107185))) (node (node (node (lf 1417361) (lf 3211535) (lf 1417361) (lf 1417361)) (node (lf 128104984289447) (lf 126456320278586) (lf 128104984289447) (lf 128104984289447)) (lf 111063963566275) (lf 140202833862863)) (node (node (lf 47832447000599) (lf 3244369) (lf 47832447000599) (lf 47832447000599)) (lf 16040468655) (lf 8560262142083443769540) (lf 130857387475110)) (node (node (lf 981871590655615122) (lf 1187847) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542169) (lf 53331750412361) (lf 62129856929839)) (node (node (lf 8265006124671624773776) (lf 16107315312) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216672799) (lf 123709622509769) (lf 9445818464106941382832)))) (node (node (node (node (lf 1335431) (lf 8523735103) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 102265856147496) (lf 55528894341157) (lf 55528894341157)) (lf 7084410014100092207262) (lf 120960977551514)) (node (node (lf 1433735) (lf 3244321) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 128656283091016) (lf 129204361732267) (lf 129204361732267)) (lf 56629748359235) (lf 53332555800609)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (lf 106114751783081) (lf 1053955576194228418) (lf 7047028777)) (node (node (lf 14832607389) (lf 14362402902) (lf 14832607389) (lf 14832607389)) (lf 4094124059) (lf 8855446076609906933904) (lf 140203907735759))) (node (node (node (lf 73735) (lf 17249067201) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 688180) (lf 56628540137507) (lf 56628540137507)) (lf 106115691421873) (lf 14832853149)) (node (node (lf 1543675923) (lf 3178801) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 131955757547606) (lf 4094042157) (lf 4094042157)) (lf 127008023060679) (lf 9445746397716005191888)) (node (node (lf 119309428007063) (lf 425989) (lf 119309428007063) (lf 119309428007063)) (lf 270246767524872212) (lf 14832771277) (lf 131407411765419)) (node (node (lf 10671579287) (lf 10201735192) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 119311441649815) (lf 62129856946257))) (node (node (node (lf 7379454313395251101828) (lf 3350935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707295297670) (lf 12214632502) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9445602264933595545760) (lf 52232909938719)) (node (node (lf 46732801155093) (lf 3342661) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 17046683748) (lf 1433647) (lf 1433647)) (lf 3837319124235667931144) (lf 57181517430822)) (node (node (lf 10404369013426501156891) (lf 15033171973) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 855785096552431766) (lf 14027448523) (lf 16175177963)) (node (node (lf 87046200935750735069642768) (lf 14362484822) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356244527) (lf 5973401673) (lf 141303419363505))) (node (node (node (lf 1679493) (lf 3326223) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 109964048269376) (lf 128105521160357) (lf 128105521160357)) (lf 46734412128323) (lf 122610245099679)) (node (node (lf 47832447049751) (lf 3277149) (lf 47832447049751) (lf 47832447049751)) (lf 12819226791) (lf 8560262142083443769480) (lf 57731273498697)) (node (node (lf 2214830101) (lf 10201653272) (lf 2214830101) (lf 2214830101)) (lf 3825639449) (lf 62128917192781) (lf 69826572574799)) (node (node (lf 2885984291) (lf 10200973336) (lf 2885984291) (lf 2885984291)) (lf 106115691405495) (lf 123159866687688) (lf 1040443)))) (node (node (node (node (lf 1597603) (lf 141304358887647) (lf 1597603) (lf 1597603)) (node (lf 92370051022980) (lf 117659019165736) (lf 92370051022980) (lf 92370051022980)) (lf 1581121) (lf 53332555817037)) (node (node (lf 1695919) (lf 3227941) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 14630469716) (lf 102816082649251) (lf 102816082649251)) (lf 47834057990211) (lf 436900847076114464)) (node (node (lf 48930482233367) (lf 3309947) (lf 48930482233367) (lf 48930482233367)) (lf 132503030833321) (lf 5436448837) (lf 132506789159081)) (node (node (lf 2214846487) (lf 15033491552) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 51132995510293) (lf 131407411994799))) (node (node (node (lf 1122439) (lf 17248952545) (lf 1122439) (lf 1122439)) (node (lf 96218610196643) (lf 819252) (lf 96218610196643) (lf 96218610196643)) (lf 106115691323553) (lf 1826911)) (node (node (lf 10134659219) (lf 3309873) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 126458467762266) (lf 7315365933) (lf 7315365933)) (lf 127008023109831) (lf 9445746397715736690848)) (node (node (lf 7969714099905612644488) (lf 12482723845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307581975) (lf 15906611405) (lf 129758144315562)) (node (node (lf 14966579351) (lf 1187892) (lf 14966579351) (lf 14966579351)) (lf 11658630518499585654812) (lf 122060287959190) (lf 508967238281003088))) (node (node (node (lf 237573) (lf 3260681) (lf 237573) (lf 237573)) (node (lf 57727649128487) (lf 139650191573046) (lf 57727649128487) (lf 57727649128487)) (lf 1597507) (lf 105785658228184424664121374)) (node (node (lf 83418980840616371454885892) (lf 3260743) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449485359) (lf 131957099724906) (lf 7449485359) (lf 7449485359)) (lf 119311039013063) (lf 131407277777063)) (node (node (lf 102814874558611) (lf 15435874309) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813337) (lf 13893198023) (lf 15906726061)) (node (node (lf 123705863954585) (lf 15033573472) (lf 123705863954585) (lf 123705863954585)) (lf 35738356211743) (lf 53332287332377) (lf 132507057660081))) (node (node (node (lf 918828892453732484) (lf 3277077) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 123158187999296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530505183301) (lf 140202699579551)) (node (node (lf 100615582834835) (lf 3342687) (lf 100615582834835) (lf 100615582834835)) (lf 1450033) (lf 12175328513094859710530) (lf 62129454243881)) (node (node (lf 6241361941) (lf 1105972) (lf 6241361941) (lf 6241361941)) (lf 3825541145) (lf 114912858317001) (lf 61030076833839)) (node (node (lf 11476967587) (lf 109961363914776) (lf 11476967587) (lf 11476967587)) (lf 106115691372719) (lf 1794139) (lf 1702429935492874298))))) (node (node (node (node (node (lf 548883) (lf 17248788669) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 10201366552) (lf 55528088969251) (lf 55528088969251)) (lf 105015911309487) (lf 122610379350219)) (node (node (lf 647199) (lf 3326231) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 139650862661696) (lf 1400875) (lf 1400875)) (lf 112713432342723) (lf 9371954918370892693662)) (node (node (lf 100615985488019) (lf 3162479) (lf 100615985488019) (lf 100615985488019)) (lf 62126769446957) (lf 129206375243971) (lf 62129454227497)) (node (node (lf 12684861595) (lf 12885426183) (lf 12684861595) (lf 12684861595)) (lf 105565532897448) (lf 123709085556937) (lf 132507192090855))) (node (node (node (lf 303109) (lf 140754603065534) (lf 303109) (lf 303109)) (node (lf 30239321546787) (lf 128654135607336) (lf 30239321546787) (lf 30239321546787)) (lf 2398355985748246003744) (lf 53332555767837)) (node (node (lf 401425) (lf 3227943) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 16107044948) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 98531217785703672605851654) (lf 141302345490641)) (node (node (lf 3246879176145877762056) (lf 1187845) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 8855301943827497320592) (lf 7315628109) (lf 1925227)) (node (node (lf 6375596055) (lf 15704342535) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 1761367) (lf 9372026984762366017742))) (node (node (node (lf 40134926082057) (lf 3162371) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875314855) (lf 102266795671606) (lf 127005875314855) (lf 127005875314855)) (lf 106115557105825) (lf 53332690001999)) (node (node (lf 29138736029715) (lf 3277119) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 126458870415456) (lf 11879686309) (lf 11879686309)) (lf 1646665) (lf 57181383196708)) (node (node (lf 1269787) (lf 13422862408) (lf 1269787) (lf 1269787)) (lf 105015777091751) (lf 7449747535) (lf 62129722712109)) (node (node (lf 53328528793625) (lf 12885426193) (lf 53328528793625) (lf 53328528793625)) (lf 12685107373) (lf 53332287348821) (lf 132507192107241))) (node (node (node (lf 630829) (lf 3293453) (lf 630829) (lf 630829)) (node (lf 3837174995301750308872) (lf 119859250413626) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 13356277955) (lf 123710025162959)) (node (node (lf 47830433718291) (lf 3342667) (lf 47830433718291) (lf 47830433718291)) (lf 11879702699) (lf 128107668906181) (lf 1071984270166769830)) (node (node (lf 120409073901723) (lf 16107217008) (lf 120409073901723) (lf 120409073901723)) (lf 3825655849) (lf 16040845519) (lf 62129856929895)) (node (node (lf 123708011454617) (lf 15704342545) (lf 123708011454617) (lf 123708011454617)) (lf 34638576148511) (lf 53332287234073) (lf 9445818464107210014896)))) (node (node (node (node (lf 1335429) (lf 140753327849660) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 139648178307096) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866527) (lf 122060556427466)) (node (node (lf 1433745) (lf 3277083) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 123158724870216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 112163609419908) (lf 53332690051105)) (node (node (lf 6715326495144419672198) (lf 3342703) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 97318524526761) (lf 129207314800843) (lf 7584161865)) (node (node (lf 14832378013) (lf 688135) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 8265082710607389065360) (lf 140203907735783))) (node (node (node (lf 1351813) (lf 140203706269886) (lf 1351813) (lf 1351813)) (node (lf 56628540153895) (lf 12482723892) (lf 56628540153895) (lf 56628540153895)) (lf 292768064398032928) (lf 15101305051)) (node (node (lf 1450129) (lf 3195179) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 14362116182) (lf 3288703019) (lf 3288703019)) (lf 127007083520195) (lf 123709890896033)) (node (node (lf 119307817394327) (lf 10201636888) (lf 119307817394327) (lf 119307817394327)) (lf 32989107363876) (lf 14832738507) (lf 131407546245323)) (node (node (lf 10805829783) (lf 17046683655) (lf 10805829783) (lf 10805829783)) (lf 35738222026805) (lf 48384350666774) (lf 9372026984762097385646))) (node (node (node (lf 110512261243017) (lf 3227907) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875364007) (lf 117659958689846) (lf 127005875364007) (lf 127005875364007)) (lf 141300197630113) (lf 69825498701855)) (node (node (lf 46732801122323) (lf 3195205) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 15435874404) (lf 15906218149) (lf 15906218149)) (lf 44535120437257) (lf 61029808136231)) (node (node (lf 32437673615379) (lf 14362386518) (lf 32437673615379) (lf 32437673615379)) (lf 104465954168998) (lf 7449731143) (lf 62129722662957)) (node (node (lf 53330676293661) (lf 688145) (lf 53330676293661) (lf 53330676293661)) (lf 864795044787617948) (lf 53332287348809) (lf 141303419363561))) (node (node (node (lf 1679505) (lf 3244303) (lf 1679505) (lf 1679505)) (node (lf 128105521160359) (lf 128655343566906) (lf 128105521160359) (lf 128105521160359)) (lf 1613893) (lf 140202833862815)) (node (node (lf 30238650327059) (lf 3342673) (lf 30238650327059) (lf 30238650327059)) (lf 11745452199) (lf 7969930299079227113608) (lf 1908841)) (node (node (lf 1286173) (lf 1105937) (lf 1286173) (lf 1286173)) (lf 4362543157) (lf 62128917192783) (lf 69826572574823)) (node (node (lf 8265006124671624741008) (lf 17046683665) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 96111964126363120197550110) (lf 123709622509721) (lf 9445818463007429755056)))) (node (node (node (node (lf 1597575) (lf 8523604031) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 105564391079976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9371810785588751483038) (lf 122060489179290)) (node (node (lf 1695879) (lf 3277089) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 131954818023496) (lf 102815948431523) (lf 102815948431523)) (lf 47834058006599) (lf 53332555735073)) (node (node (lf 18143619768341) (lf 3195259) (lf 18143619768341) (lf 18143619768341)) (lf 132503030849705) (lf 1679437) (lf 132506789404873)) (node (node (lf 8117414157133615939732) (lf 14630469639) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228341803) (lf 8855446076609772716176) (lf 140203907735727))) (node (node (node (lf 188423) (lf 141304358904033) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 14362001460) (lf 56628540203047) (lf 56628540203047)) (lf 106115691421857) (lf 15101305037)) (node (node (lf 1812111379) (lf 3211569) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 139652339056726) (lf 7315267629) (lf 7315267629)) (lf 118211393151171) (lf 8302034753247350751392)) (node (node (lf 119309428007061) (lf 1089588) (lf 119309428007061) (lf 119309428007061)) (lf 1499191) (lf 15906513101) (lf 130857723322570)) (node (node (lf 12819095707) (lf 11274616849) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 122609976533143) (lf 62129856946225))) (node (node (node (lf 237585) (lf 3178761) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 126456051843126) (lf 1384489) (lf 1384489)) (lf 9445602264933595480224) (lf 69825364418639)) (node (node (lf 46732801187861) (lf 3162439) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 128658296356966) (lf 3288719403) (lf 3288719403)) (lf 3837319128084159971336) (lf 495453140528185382)) (node (node (lf 87421711769747) (lf 15033475168) (lf 87421711769747) (lf 87421711769747)) (lf 104465886920854) (lf 14027448519) (lf 132507057873101)) (node (node (lf 87046201075363972919820304) (lf 14630469649) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738356244511) (lf 5973401625) (lf 141303419347177))) (node (node (node (lf 1417373) (lf 3178773) (lf 1417373) (lf 1417373)) (node (lf 128105521225897) (lf 12885590080) (lf 128105521225897) (lf 128105521225897)) (lf 55530505150531) (lf 140202699612367)) (node (node (lf 84022336846697872777953286) (lf 3342685) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16040452263) (lf 8560262142083443753096) (lf 57731273498665)) (node (node (lf 4093911069) (lf 11274616839) (lf 4093911069) (lf 4093911069)) (lf 35737953443865) (lf 62128917192777) (lf 69826572574767)) (node (node (lf 2886000675) (lf 100065759117336) (lf 2886000675) (lf 2886000675)) (lf 106115691405487) (lf 123159866687640) (lf 876635)))) (node (node (node (node (lf 873787397950718084) (lf 141304358887615) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 94569074278532) (lf 119858042454056) (lf 94569074278532) (lf 94569074278532)) (lf 35738356260913) (lf 53332555816989)) (node (node (lf 927837191354318982) (lf 3309861) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 15033172052) (lf 129204361715875) (lf 129204361715875)) (lf 56630151012419) (lf 436900846807679008)) (node (node (lf 18143619751945) (lf 3342715) (lf 18143619751945) (lf 18143619751945)) (lf 132504104607917) (lf 6241787981) (lf 131957033582792)) (node (node (lf 4228128799) (lf 819207) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 50583441154116) (lf 140203773485263))) (node (node (node (lf 1237127) (lf 17248952513) (lf 1237127) (lf 1237127)) (node (lf 100616656707747) (lf 15435874356) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744817) (lf 53332690034775)) (node (node (lf 10403094675) (lf 3326257) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 128657491050586) (lf 11879686315) (lf 11879686315)) (lf 7896134315035445444742) (lf 9445746396616225063072)) (node (node (lf 7969822190145161576596) (lf 12483338298) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34088619008038) (lf 8707854109071898132676) (lf 130857655943338)) (node (node (lf 14966841503) (lf 12214255633) (lf 14966841503) (lf 14966841503)) (lf 11658617006051033448476) (lf 118761685827734) (lf 508967238281003056))) (node (node (node (lf 368645) (lf 3178765) (lf 368645) (lf 368645)) (node (lf 26940786647049) (lf 105565599039546) (lf 26940786647049) (lf 26940786647049)) (lf 4765294659) (lf 123710025195735)) (node (node (lf 86321931657363) (lf 3342663) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 139653681234026) (lf 3154468903) (lf 3154468903)) (lf 128107132035271) (lf 128108608413863)) (node (node (lf 120407060603027) (lf 15436128358) (lf 120407060603027) (lf 120407060603027)) (lf 3825655861) (lf 14966972619) (lf 16175177933)) (node (node (lf 123708011454623) (lf 819217) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956087) (lf 5973385289) (lf 141303419314385))) (node (node (node (lf 253969) (lf 3162391) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 12885721152) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042054213) (lf 9371954918371161194702)) (node (node (lf 118207768879251) (lf 3178861) (lf 118207768879251) (lf 118207768879251)) (lf 35737416622121) (lf 12175328519692063703115) (lf 7047274569)) (node (node (lf 6241624093) (lf 12214255623) (lf 6241624093) (lf 6241624093)) (lf 106115288719529) (lf 123709085573325) (lf 69826438291535)) (node (node (lf 11476983971) (lf 10201235480) (lf 11476983971) (lf 11476983971)) (lf 106115691372703) (lf 6376104027) (lf 2105581))))) (node (node (node (node (node (lf 548899) (lf 1941725) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 126454038577176) (lf 29140078338083) (lf 29140078338083)) (lf 105015911309471) (lf 122610379350171)) (node (node (lf 647215) (lf 3162395) (lf 647215) (lf 647215)) (node (lf 25841543503907) (lf 13422461000) (lf 25841543503907) (lf 25841543503907)) (lf 918844288368394372) (lf 9371950412022486253726)) (node (node (lf 118208171532435) (lf 3211631) (lf 118208171532435) (lf 118208171532435)) (lf 62126769446953) (lf 129207314784459) (lf 7047258185)) (node (node (lf 14832345243) (lf 12886007872) (lf 14832345243) (lf 14832345243)) (lf 105565532897432) (lf 132505178579145) (lf 140203907735787))) (node (node (node (lf 565253) (lf 140754602934462) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 131952670539816) (lf 56627600613411) (lf 56627600613411)) (lf 292768064666533936) (lf 12839366271999406604316)) (node (node (lf 663569) (lf 3309863) (lf 663569) (lf 663569)) (node (lf 1053944579064430763) (lf 17046683732) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 98531217821735768159698950) (lf 123710025113761)) (node (node (lf 119307280507029) (lf 1089553) (lf 119307280507029) (lf 119307280507029)) (lf 8855301943827497287824) (lf 3984911095072614334532) (lf 7449976939)) (node (node (lf 6375858207) (lf 15704580202) (lf 6375858207) (lf 6375858207)) (lf 103366643761306) (lf 52232641372183) (lf 9372026984762366017710))) (node (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059360931) (lf 105565330604086) (lf 100617059360931) (lf 100617059360931)) (lf 141300197728433) (lf 69825498701911)) (node (node (lf 46730922074131) (lf 3309887) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685025453) (lf 128657893703776) (lf 12685025453) (lf 12685025453)) (lf 44535120453701) (lf 486445941139210276)) (node (node (lf 17044376608787) (lf 688133) (lf 17044376608787) (lf 17044376608787)) (lf 105015777091735) (lf 5302214727) (lf 59930565189709)) (node (node (lf 53330676293663) (lf 12886089792) (lf 53330676293663) (lf 53330676293663)) (lf 12685107357) (lf 48934106603593) (lf 141303419363565))) (node (node (node (lf 9887797121271134814212) (lf 3326221) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 123157785346106) (lf 128104447402149) (lf 128104447402149)) (lf 13624713411) (lf 140202833862871)) (node (node (lf 30238650343447) (lf 3178833) (lf 30238650343447) (lf 30238650343447)) (lf 11879702695) (lf 128106595131529) (lf 127558852591782)) (node (node (lf 120409073868947) (lf 17046683653) (lf 120409073868947) (lf 120409073868947)) (lf 3825655833) (lf 8781650092566125297862) (lf 69826572574827)) (node (node (lf 7084274890716363292816) (lf 15704662122) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216705591) (lf 6510288921) (lf 8892402629997261095088)))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 11274715176) (lf 55528357437477) (lf 55528357437477)) (lf 140200551833775) (lf 122060556427418)) (node (node (lf 1695889) (lf 3178785) (lf 1695889) (lf 1695889)) (node (lf 10994736881380318609451) (lf 13422592072) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1630279) (lf 53332689952801)) (node (node (lf 7895918115861830975622) (lf 3252619) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751783085) (lf 129207314768067) (lf 7584161833)) (node (node (lf 12684861589) (lf 1106004) (lf 12684861589) (lf 12684861589)) (lf 4228358203) (lf 8855378520966094717072) (lf 132507192058063))) (node (node (node (lf 1613957) (lf 17249067249) (lf 1613957) (lf 1613957)) (node (lf 30239724199971) (lf 12885426228) (lf 30239724199971) (lf 30239724199971)) (lf 292766964886405152) (lf 123709890977949)) (node (node (lf 1712273) (lf 3244331) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 126458199326806) (lf 3020251173) (lf 3020251173)) (lf 118211393167559) (lf 141302345441489)) (node (node (lf 101715094462601) (lf 11274616837) (lf 101715094462601) (lf 101715094462601)) (lf 32989107363860) (lf 15906480331) (lf 131407546245291)) (node (node (lf 12819112095) (lf 17046757502) (lf 12819112095) (lf 12819112095)) (lf 35738222026797) (lf 423386749323493398) (lf 9372022478413690945710))) (node (node (node (lf 6198790635083801870468) (lf 3252619) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6715398561535624495238) (lf 119858981978166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7121298999747529801888) (lf 52232909938767)) (node (node (lf 29139004497941) (lf 3227973) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 15704342628) (lf 15906349229) (lf 15906349229)) (lf 3837319128084159971396) (lf 60480119693382)) (node (node (lf 10404224882845128286226) (lf 14630469637) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954168982) (lf 7449862223) (lf 13429734148749316948012)) (node (node (lf 53330676293657) (lf 1187924) (lf 53330676293657) (lf 53330676293657)) (lf 1564735) (lf 6510288983) (lf 132507192074449))) (node (node (node (lf 1286277) (lf 3260687) (lf 1286277) (lf 1286277)) (node (lf 128104447402121) (lf 131953878499386) (lf 128104447402121) (lf 128104447402121)) (lf 46734143692867) (lf 122610245099727)) (node (node (lf 47830836371475) (lf 3178845) (lf 47830836371475) (lf 47830836371475)) (lf 12819226795) (lf 8560226109437932765320) (lf 62129454243941)) (node (node (lf 1946378261) (lf 1187975) (lf 1946378261) (lf 1946378261)) (lf 31339638497305) (lf 53331750395977) (lf 62129856897103)) (node (node (lf 1335331) (lf 17046839422) (lf 1335331) (lf 1335331)) (lf 96114251527134608856825886) (lf 119311441666201) (lf 1040491)))) (node (node (node (node (lf 1335443) (lf 69826438225983) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 109962437656616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9371810785588483047582) (lf 1810525)) (node (node (lf 1433759) (lf 3178789) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 139651399532616) (lf 129204227498147) (lf 129204227498147)) (lf 56630151028807) (lf 436900847076180048)) (node (node (lf 31337759301653) (lf 3219847) (lf 31337759301653) (lf 31337759301653)) (lf 132504104607919) (lf 5436448843) (lf 132506789404841)) (node (node (lf 1302559) (lf 14630838362) (lf 1302559) (lf 1302559)) (lf 279256166205571098) (lf 51133264076869) (lf 140203773485287))) (node (node (node (lf 319495) (lf 141304358904001) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 14630469684) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691389105) (lf 15101304989)) (node (node (lf 1812127763) (lf 3244337) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 123159932829786) (lf 4094009381) (lf 4094009381)) (lf 127007486173379) (lf 9445746397716005191840)) (node (node (lf 119309428072601) (lf 12214255621) (lf 119309428072601) (lf 119309428072601)) (lf 34638441930791) (lf 14832738501) (lf 130857723322538)) (node (node (lf 14966579355) (lf 11275477032) (lf 14966579355) (lf 14966579355)) (lf 35738221977645) (lf 122060287959238) (lf 62129856716849))) (node (node (node (lf 368657) (lf 3211529) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 128655075131446) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933327044768) (lf 69825364418591)) (node (node (lf 83417800140907063963435012) (lf 3211591) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 131956831289446) (lf 3288719399) (lf 3288719399)) (lf 3837319128084159954952) (lf 60480052314150)) (node (node (lf 102815008792731) (lf 819205) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 14966989007) (lf 132507057873069)) (node (node (lf 106113677910173) (lf 14630920282) (lf 106113677910173) (lf 106113677910173)) (lf 69823350956091) (lf 53332287332425) (lf 132507057856721))) (node (node (node (lf 1679517) (lf 3195157) (lf 1679517) (lf 1679517)) (node (lf 128104984289417) (lf 117660629778496) (lf 128104984289417) (lf 128104984289417)) (lf 55531042021443) (lf 140202699612319)) (node (node (lf 84023517438318590189256710) (lf 3162463) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040583343) (lf 1663051) (lf 7584161895)) (node (node (lf 6241394717) (lf 11275395112) (lf 6241394717) (lf 6241394717)) (lf 4362543145) (lf 101553310987325458780586000) (lf 69826438324327)) (node (node (lf 23092294615075) (lf 102264782405656) (lf 23092294615075) (lf 23092294615075)) (lf 106115691405471) (lf 119311374549144) (lf 876603)))) (node (node (node (node (lf 1089541) (lf 141304358756543) (lf 1089541) (lf 1089541)) (node (lf 94569275629700) (lf 123156577386536) (lf 94569275629700) (lf 94569275629700)) (lf 35738356260897) (lf 51133398294605)) (node (node (lf 1187857) (lf 3326245) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 819284) (lf 129205167055019) (lf 129205167055019)) (lf 56630687883331) (lf 436899747296051232)) (node (node (lf 3246879176145877778452) (lf 1105925) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 132504104607913) (lf 7315529805) (lf 131957033582760)) (node (node (lf 6375612447) (lf 1106020) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 50583441154068) (lf 140203773485231))) (node (node (node (lf 1368199) (lf 17248821441) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 15704342580) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744801) (lf 53332690034767)) (node (node (lf 10403111059) (lf 3277117) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 131956025983066) (lf 11611234469) (lf 11611234469)) (lf 8486430125394151096454) (lf 59930162274341)) (node (node (lf 7969822186296669536392) (lf 12885426181) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34088619008022) (lf 1695823) (lf 1941613)) (node (node (lf 8191210140627843104918) (lf 12215001142) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187757) (lf 999917878962077846) (lf 508967238280806448))) (node (node (node (lf 630789) (lf 3195149) (lf 630789) (lf 630789)) (node (lf 3837174995301750325284) (lf 109963645616186) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 5033730115) (lf 123710025195727)) (node (node (lf 85771907383428) (lf 3162443) (lf 85771907383428) (lf 85771907383428)) (node (lf 4228243495) (lf 139654083887216) (lf 4228243495) (lf 4228243495)) (lf 114912455614601) (lf 131407143297191)) (node (node (lf 120409073885339) (lf 15704342533) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558569) (lf 16040714443) (lf 16175177901)) (node (node (lf 106113677893785) (lf 1187940) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956079) (lf 48933972287513) (lf 141303419314353))) (node (node (node (lf 385041) (lf 3211543) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 126456722931776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042086981) (lf 8265145767599913156766)) (node (node (lf 100615985504407) (lf 3195245) (lf 100615985504407) (lf 100615985504407)) (lf 62126769446959) (lf 120410416455883) (lf 7047274537)) (node (node (lf 3394471143134332141588) (lf 12214919222) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 106115288719513) (lf 123709085573321) (lf 69826438291503)) (node (node (lf 93469629776035) (lf 117657945423896) (lf 93469629776035) (lf 93469629776035)) (lf 140200686117047) (lf 6241869899) (lf 2105565))))))
set_option maxRecDepth 524288 in
private def p2173255 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x156c285855d0b820074416882301fa0fe428080bb017e0e640f687ff032a01ea5a1c40d0cf620b2581cae1168e0a7c150829913b6266c4aa87f116862adc287850d0a0e007404e807b02ce18cc5bf484b93b6266c5a3829f15c20a644aa8b03078e01ec280809d032e14541508b53003a02c451c83c314f60e641d585a50e6627644cc8953105a18ec0dd8ae316be16ac2d4832f065a0354069820b0426019c42e885f108e212c422886910fa224400480f503a6126c21483d901112c0e2d28b4715c21ccc398829f0542276c4cd895516f220345bb882f14f62b8c5648b71160628e41e7839f081a102423b836d013a2d3c528853f0ab6007419f8b5d01c21afc06080c306612de62d28b4715c21ccc14f82a10532276c4cd895513b226644a986170a5a01ec0b68b79079e0fe4206840914f602745a78a510a7e156c2ae801d104602c44178ae315920d8c2ce847708fe2d743a68067067a217411088470dd62114562823300112de65a38ae10532276c4aa852d00f62dd60c383a296072d1c570829f0542276c4cd895516ea20045bc8a7b16062b244178acb0fe22adc287850d003a02740b38b7f87462df60de860e96f7059c3074b7996ea2dde5a38ae1053e0a844ed899b12aa20cc56587f1156e143c286801d013a059c1fb83a296eb2d1c57087330e6220341cc8b43104a2b2a5b9c60f156d2c0e5a387b1083620045b8839f079e2b84150899b12aa28e4421836d081a10245a78a51003a0cfc58185a096e32d1c5708733053e276c4cd83a3108620b40db855d01392dbe23b86c096db03ac19f4b6988fa171c2ce4b67845a0cf25aecaab13b226644a9870106c60cfc19e86c301e203cc11081f100121bac4248b5d15892b865a3829f0532276c4cd895515c22d9c56587f1156e05940af809d163a01ec39a86310aca18325b3cb4715c20e7c5b48b6710492da65a38ae105420a644ed899b12aa1d8c5a087870f2e055c0b081b703662b1403d801d15ca1b3c247846b0b821214555849915192d5e3ff882295c3266c4ed8ae116ae185455b87f116d22b2a5b5c5c30b6e2b8a5b4c3a3081a2d044118b678ffa1cd25abcae1168e0a7c150829913b6266c4aa8b57156e1fc45658b650e6a1cfc3a98ac315922d9c1e781bd08120fe404e8a5114f6158433c8aab14720d64380833f0d820384075846d140611ac00e8b1d01ba03025b3cae107452d9641083a296af276c4aa861316ae18cc03d4b5b8cee19d404e4ae196b62b2c5a383990756276c4cd895507862d5453d8a3916c62b2440088270e6a2a7431d876316821e5c1b681970cf606ec5628ae1019a0cba5b1c82f0f0e20925b0c0cd0b3d2d7e1ab8359069e2942570ca9d155627644cc89530dee0db457085a90da20cb4250849f044207c40048355109229445aec84b046a2c12596c00904262cb25adcb47073a0a644ed89550fe22adc1e3807b16af18c43094b498c6201ea5a3cb47074e266c4ed8b4915962d5c5a0873712aa2d525acc40b07512d5e5a48acb168e10341d44b55878e2c725a9c9db12aa14141e383c500f52d265a389db12aa2d241d38b43878e2d0a5a4c73b163a0f1c1d34b4793b6266c4aa8b49030a2d1c0b28b4d16822b2c5a18b1d0e752d3639b873d059e14bc03d4b47969206144ed8955163a2d1a5a4c9db12aa2d240ad8b4c9693276c4aa8b4902be2d361d08b4d163a1cda5a4c95513362adc3f88acb16a600741d083cf169a10241fc873714a229ec39f875306c62b245618701067a2d243614b5396a60e845a68b4f0e792d4e55b87f1159610341d04b5185e607fa5a7c9db1336143c2858ab7013a1fc42058aca969b06d44ed899b12aa0bdc04e879d0abe2b2c39d87f1156e057c58e4b47956e1fc4565873b13b6266c4aa83ab030a0f0c1e28a7b00f628e42828501168e058400e87370ec61e1c3cb8ac9158a2d2e1b686f70da20cb45a4c221040207fa5a3cab70fe22b2c4ed899b013a2d163cf87369687276c4aa87f1156e0f14283807a96831e7c3ce809c967f21ac59ec0671677212c42f4b3987561c044ed899b12aa2ce400e8b31158e1fbc3a08acb07860f1453d807b147218c4281836d0c1a19d404e832d0d8208442368a1f0a7a15a43dd87c30ec61d9417d8ac504860be259cc9db133607fc59c8ac70e6e1cec2af82f501392ce611083ab0e020f0c53d8a3906da0cb41088a1f047e2b1459bc7650da12cd642380cd166721140044b318a1e1cea597c009165b019c4228b2b92262172594c7010d852c9e1b1833d044207fa591cb2310d12c965558a9d0b9216a4247846a9647244c4734b21891e170c2d44b1f89321b3a58ec75b0eb201ea58dc50d163319d43064b17896616da58ac47d15192c4e2548b118a1211aa587c7ef0fea2b2c55b86751616157c30a860d073e2c363ff88269617208c41687ff073e183a584c233046a2c1e00480891092245c4354b0590d60222581c0e101860302580c7f914cd2bfe233873495fb090404e80a9015626cc57dc38102812be624786d295ef040c2de4af5896609143734af3947a1bdc5204af186da291a577c37714212bb655086f715492bae5758aab0bc62a22575c5cf0ba62a32574cae7148e0db45154ae786ba0d8c5174ae595ca2b3437b8ad095cb1bc43808ad695c72b8454c85cf15392b862ec85c91555) (ReplayFast.packedGroup 6 0xcb43fa821113ae26dc620839b0c1e184c41086610ce2144c2f9846918b71c643704c418b8602bc0548827104a18ec33086710f1a274c2f989eb0b521c643a0848f18821b0262cc24506a930ce4f38c3307861fdc4e14c5790ba019a62ac0af015a1bb43808c38986730cc4f34c538c761ae2628c6ed0e2a1c5c4e589b7189708445ad4c3398961fbc3fb8c3313dd313e61789ca989b02bc056873f0e8227ac3f6878d0dda1b3c4f14c4b815a02ac22a883318931fbc4f74c47815a02ac1ab835d188b113c1f989be98870a0412289be985f1c1c6174c4188da13ba599c847166530fe24c85a8987b30d44df4c3b81a6167a61cc7ed13d530de38089ea986b0ffc22b4c3387f2270a618c0d3065d30be23e86c0985b02243c0887111f2242a46fc91311bd30ae233852b091530a6122828097370f2c5cd4c278f2209243714c2586fa0d32611c1e30c6e1ada610c823104e100c5934c058976301260fc53b183b18dc03d4c1b8a6e122a385c70b1836285c3828a8e98371c443818a2098331e443f5470b95a22a543858a26982f185430685c1017e18cc0b444db8b76136c2e04c15835a06e422a4b498c662d22609c55f0aa61faa415c4010f2a20aa606c7930b021faa603c3ff104d2fc61c181e50281254e4a9892f174a0dc44994b978be21aea5cac4b10dc12de638a86e295fb12cc2de495381c22e941ab893306da24fc1ae8937179a24ec5ca894312a6252c2e98b7892a72fc45f680e1124a247c4a98933181a2e941b6835d127e24dc2de85bb0ac219a457e809c92a72e544a180e112a6178c6068933174a0d7449b8b970b792e6618f8450972b2e54605894a972b24cc5f6892b009a0384492891f0bde30340a085bd0b7612bc0d8809d172a24fc5cc8c06972b24940708bed125617bc0268c0d028204fc0c485bb0362106c0f58bbb0cce2e52608c2f50501303e49b8b9986ba2e62606c933004a008c1ab833097e3170c5f84c0b9806251a5cbc48f172e256c604c24506a12e5e37e80270042134a5bccb7912b609141a983ff172d301e49b8afd87f62bf41a94c058f1e1b82601c5c9174d300624786ea97ff088419e4b79804e008437e8b7897fb1db458f4bfb84420d425fcc3ff069d2fde2c587850fc52fd6183826497e702241f688c590de24244624bf1974e251a5f7c6f7163d2fb65d2837312652fae316880c91ef244c47b4be98626113a439c8fb10a70224429887297cf20645f2c42d17c71edc34e4be18aea1a725efc48f0b812f762ba84d697b715d45ecc63b0d392f5e0b383a897ab192c40c4bd38eba1fb25dcc75d17712f463b686ce979f12643694bcd87e60d3a5e5c2450dc52f2620483a2978f19e45e2c7a110452f0e25986e097830bcc04e4bbf891e1b3a5dec5eb0b752eee32e85ba97731d7c03d48879226221a5dbc1bd082d2ed633c809c9113245c4444bb38a1e184a5d8c3c307452ebe18f8456975b1bdc3684bab8cde143430a4ba98f1a20925d3c027004616825d2cb9912652e8e33985c097431bc45c84b9f8ec61b8a5cec02500460cca5cdc3c900f52e66012802306612e5e3f98966972b259c3f8894e9727255c5c8c027004a1b125c7c6710b812e3624b86ce9717243c4524b89894216a42a786ce970f123c2d44b8589661b9a5c1c86d1703243c46c4b798932134a5b9c64f094216a25aec78d0fd52d6e23e86c4964f158c5934b4b8f46158c04e4b3985421cf2593c2f701392c960af816702ca2c9400e8295053601ec27f809c964b057c0b285030a1201ec148809c9607143c150801c9097276c4cd895510962b1c3fa87ef156e2b2c5818b39164a208c419882f14f62b245a581670c1a2c2c4168ac3079e102458787410e022944284801d0d8608045934b4b90962b1c5928b030fea2dca592c84b158e1fd455b8b4b0c16059c3f78acb1336276c5ad840b0ce218ec59c8955104a2b0c417880115920e843a0870105360074360846d16492d2e4258ac70fde2b2c4cd89db0fea2adc5ad840b1672209440083a29673212c56387ef15962d74410899b13b61fd455b8b5b05e20e841e18a7b078a0f1c3ca8ac90f462b1433b876312aa20241d48ac302ce2ce45a5821c96bb2c0c4258ac70fde2b2c3fa8ab713b6266c5ae8b77161d2d76581884b158e1fd455b8b5d16ef157c3064b4b87560e745a58a3896bb212c56387ef1596209c400884b158e1fd455b89db13360e841d182f102ca02725a9c29107492c3e206840b01392c0e4258ac70fea2adc31889db12aa18cc03d83c513362c0c1d083a305220594587809c968f1674247846d08d52c0e581884b158e1fd455b863113b62554319807b078a1fbc565899b07f21034204840b14f602745288b5b168e0e9c0b383cf0fde2b2c4cd895516a600745ae8ac50f422d5a5b8c79316bf20bc4114b5d8fea2adc31889db12aa18cc03d8a3906da2c9c19e8219045a287a5a9c7ef15961ffc41187a10ac61e4c564846b15862b9423687410d812d3e07980f116112d1e1cf86149607212c56387f5156e18c44ed89550c6601ec1e28a9d0c2e1fbc565899b0c0a18241d383a305220a541e783f9081a102453d809d14a2156c284801d06c60cfc07085c101822b8c570c0c30b3d212e54e8b0315962d1c5708b4f1556212c5614b4f8e660a7c150829913b6266c4aa8b43013a)) (q (ReplayFast.packedGroup 6 0x18e2684c2110d89341e05780ad0fd6200c3f34cef93de33bc03680690c721814303863b0fde279c403880b0e6a1d8c40c87f3079e0e8c4e14d058e7e1b02681c4b313c52e0e5c180889a03176c6704cff81a60cc267ec22d0da133ee2eb8cf98aea1a5a67bc211065933d63a987ae99e7040c1bf814099e3178461d4cef8d421974676c9d719bf1fc44f74cdb82060502350c08f01161a84342862d0d0d211e0b986988d43022c04786a10cfe181c30285fb139e274c4ed8cdb0c76185c05680a9011a01ac1a387ff100e202c66785f30bea1cd439d81130f2e2d944e182a3003607bc0fd81fd19be1c7c13c8381108d2d1e5a385a8909f08cc3684847937e26ec2e2896b124a02bc054809f0b5616a42ce859f016603cc247845d08da035400484ef108a2134423884f111e222c457815119da106c0e8869899db26fc4dd835d138e0e141e883ad0e361c6419e8427072e27ac4f182350fee0c141464cdf815e02a4047896f00da24a4261848b09dd1a864e789d30c2e02ac05486a119be17242cf80c3027633ae67189b299d302ac054835706f205044d94ce78fd61e344f186f113bd336e4e789d30b92337c30b8cdb19cb26cc2cf8ce381a626ea66dc5c9015602a466d4ce1839e1a6266fc0e1139e33764e9863b19a9336e570813a99b3172c61d4cd781c233562e485aa99a703842d54cd181d616aa667c0af015a1e1c3a987e8999b0c1c3de4ccb88fa1672664c6610d71331e3b186ce998b123c2774cc38e821b0a660c9cb197f1c1c5ad4cbd89de32ee23685a09973071434e4c43815a02a41ab8367188532de12586ea996b18642cf4cb38c2e167a658c5130c2932be05680a90dda1c2414189b6995b1ddc3674bdd88fa2f72655c5750f7532a62ba87c2994f0f3c1f384550786270a652c7770da1328e3b186d09943092c0ff4c9f84ae109a64ec47b0d81326e238849109a532660758c90992f18942cf4c95845a1b4a649c0c30b4132461e8833e991f1d1c646c47f0d81322e4e58c8988fa168212ec25d024930e605780ad0e7e1d0461c4c878e821c043604c858392033c08f4c8387720cba640c1a5160d31fe00488a31093245c4244c7d815e02a438c84b309dd31ee0e68b3f967e022263cc357068131de1b383409657019c59588a098eb0adc158842e98e703ac1a04c6f865e05f42cf4c6d87b631a6079833e98bf071c1ed842c987b02b4055836d06ba30f44e34c5d819e0cba624c0d30b4131061d68428986725ac492809f01c6039c58443478b86279c4dd89df1866271c6208c4913c6317c4f78c5d068e26da633c76318cb08843684c5d8de202bc056808b00d20844361873f0e8227ac41787e9101a1d8c3688221045a26fc62789c308120e8c4138355017e181c0b54c4f86da0eb4196434798be27bc2e18c33138e277c6208c4913c6279c4e780af015a0d1c3b1876513d620bc3f487eb0e7e1c6c627434798ce317c4f785c31866271c4ef8c411892278c37889e7139e02b4054806d00d61b443678221091e31a4100827d04f20d1c632881f18ba272c38d89eb0ec21d043dd880d0d821504350847718d9319605682210152279c4ef89cf0b8630cc4e38c411892278c37889bb06da123c634820104f209f46328c5f13de25ac492809f011e02342e089d31712126424f89cb0e361ea441188310bea0e044df8b4f067d0d1e0998347070d31a605780a90d861b145ad874108da272c4f5871b09dd319e62f89ef0b8630cc4e389df188231244f186f113ce273c05780ad0152319c36886cf044231bc4178c6904fa1fb41008c718e7e1b0a637c5c31866271c6208c4913c6277c37889e718be27bc63386d104421b3c4e780ad0152023c04689eb0f521d043dd8825105a1b043618541106211dc100827918db18ec2e1896b124a027c3fa89d70ce2274c2fa85ab070231ae5a789be98cb317c4f785c31866271c4ef8c411892278c37889e7139e02b4054808f011a01ac1e78c670da21b3c11087f718ca270c4df83a106760a940fd827d04f20e1c63487a90e3a20b42f7863b0b56274a634c71b105e272c62e882698cf1d8c3b28825105e27aa632c3cf18be27bc2e189bb1866271c1b68c411892273c05680a9011e02341aa834d01c204cc4d980d3023e073c20f89db066620c41008827104a09f435087a918c31f144064c5f8fde279a624c9df13ce317c376870113d631245aec0af015a20bc5ae4c5f93be273c4dd836d13ce02b40548c5f040208444db8c6104fa1c5c38c89eb1396318e3a08c2e98c302340358221047e091415289bf067a0f3c1e883a11385317e05780ad01522d6c36186c513961cfc3a0846d13d631443f684ef105e20ec24784b313de276c4e986470b5131064f38c491376277c61989c706da0eac0358069079a170c400880918aa202c4f3896b124a027c4b789291882278c62f83cf07320e6c20489bf067e0cf4197832d0fea038411080c30402275c06081ff0c1e0074338845b13a62e245a74c5f9882278c4dd89df139e30cc4e3836d0756170c400880918aa02bc056808f011a209c41287630f521b4436787ed044231744e5871b136e08441168333137e034c1a68355026626ca62ec47d0932274c338866713ae276c30c859c988326ec4ef8c33138e0db41d5806b00d20f34400880918aa202c4f3808f00da) (ReplayFast.packedGroup 6 0x341a42ec9e319ca337c4e785a50c5a2b8c4ed80af015602a430b859d08da11fc23e84771396167c061885f0c8e27bc42e84ed0276123c6bc485f8186272c08989e312d602bc05580a9013e24942d485ab0d2e1a6424780e1016615040cd817309de04e4252871906ae235c46c89b7122e243c42f88771126019c06b81d116af0834435c3b70659217635083470f2e2d5a143cce519be273c2d2862d15c6276c4ef86a112d6027c49286170de235cc2fa8113050e167423b859f0d9e2e2436985ad0b520b845a780b30c92211604480f510de2424441428799ca123c66f85a50c5a185c35089db15c635cc2f985f513be273c05780a9194e271c2ce846d08fe13bc2cf828713de21144178d76908b185c6728cdf0c5a276c2d28ae3139e1a846b985f50be6123c65389c713be1bc42ce847f015202bc23684ef0b3e0a1c4f7849f09421b244b580ad013e24944f5871f108a16ac324886b0da208846be8d7b04f20804361874d00ce2174489886901120bfc3e0868f18d535ee4b5809f124a0e044df89bb019a2c22635c2210de225ac05680a9013e249413c82010d861d343dc806710ba244c434808905be10b41b689ba90d71bc44b5809f124a1d8c3b8808910d6245c42f8c6b0d3e1ecc3db86c31af6019c6bec0d5137535ee15b842b1a670f3c4164c6b813e249434781cd00ce1d3418287c2908b030c66f862d13b6339424f84a10b4a2b8c350896b015602a404f89250c2e03842d380b302721a641ab8381038e26fc58486d1067a1d8c1e787ff10510a1e06189df093e128408986f10d9225ac05580a9013e249432385ab0d2e1a6407080b3038e073409c828713d61c7c3b6838118d61b42143c4c512d6027c49287b10e3615e44db88e711d2244c48b884510d2217c43b80090112019c06b822704160a1c0fb4ca799be33942d2862d0c2e1a844ed8ae31ae617cc2fa86c9139e02bc05580a91a6627bc323859d0b5611b407084ef0b3e030c09c837f070626fc653871e9a671b2405780ad015602a44198d430b3e35ec2ce80c308da13bc38f838308ae04e461a83cf1a6535ee4198d77999e0d1a6a1c8331a8535ce4ef89cf1ae635dc4f74d7981c216b26bbc6f10d9216944b580af0152027c045806912de2494047859d08da11f423b8d29139613b45c486d30b5a130c11080e1169e006423489bf0c2a05a46bac40906a935ce323859d08da34a42d44d6b860e1f0a694c0af0152123c24c8d289a8f1bbc3604d07860e10b267ac6f51a1133ae1e78d24994f27bc66f862d13b6273c2ec89e312d6027c4928617107a329c67a8d071ae61bb440c864d0c961b3c368859f0b3a11740598b0899cb274c6728d6b13de26fc3508ceb0b6e17040708d471ae70cfc1ae89ba9adf0d7419f4ceb9ad627bc67589eb091e35bc6b94ce593a633ac4f586a119ca17042dd8d750ffe02bc0568807068e1e143f44d75891e35ac4f78ceb13d635ce4f187ff1a0e33d46b8c6ed0d9d35be05780ad0ffe201c3f486d90fd935b63c2834699cb185c66f89d3139e18b44ed85d9020633926b5cceb13d61a844178ccf19ce356441189e30ec61b3c24783470b6d358600c80bf196135364d98103137d351e1e789bf015a02ac1f383dd1386271c1e1844f02663532675cd47137e1a8405680ab19d6170407087ff101626ec1ae833f079e209c22a89ef07ba271a697c3e71a5e0f444f78833138d33ae66f862d13b6273c67585c3091e35ac25989cb0e1a35826b5c48f13c61bdc35087ff17a227bc66388229abf1edc2164d4799be18b44ed89cf19d6170c3508d470bde040c4e585c10e1a15d42478d5e9ad311f42674d479366273c30b8d469acf006425c810d0b8135963cb88229ac711f42d14d038706113a675cd0313de1a8466f862d13b6273c2ec8ceb0b6e123c5e889e30966272c6b0c5751abf34dc2674d5d95c2050a6a6c08b12de043468cc0bf0745340e3508cdf0c5a276c4e785bb01c2340c08189bf1a32271c1b1833f079e2c3268cc833104e350c68c4d0381c217644d98d4d137e0d9c68189c7106634644134d03839e340a6a6c0e10bb234c44e381cf06f2340e671811e99d71c3468189ca99bf1a8405780ab00d201b44eb8ceb0c72353466f4d5b84220cc26acc82f0f1a208a683c0af015a1d8c3bb87e90ea6279a67ac0af015a02340478d0719ea1fb2653c0ad0156329a67cc5cd19f1355e09d89b29a0702bc05486ed0dee340c2794d558c7a173c2d44d538aea133a6a8c6510b51353e2ee859c9a9b20c435d4d4b8c7a34426a4c83b0d75351e67889ba9a8b0cfc5a7833c9a870d5c61e89ba9a8321b40444d3f893216b269ec6fd163d34ee1b989ba9a73030c69ac0e1027133ae69a85c30c2e273c2cf859d19d617c44e58d3788fa277a675cceb139d34d6034806d0c71339e05780ad0dda339a699c0e1067e26fa621c37b188626da698c833180d34be05680ab079e0f4422b89c69a5b18f42d54d2b8032059c6584d2989da272a693c46d0b393496070833e9a471ccc2894d2181c216ba68fc2010d85347631d8cd09a3702b4055844f103e116268cc3cf067d345e3d68734986b02b40558833186934563b286ce9a270f3c19e4d118aea178c34b4d0f891e331a686c763104933862f38ce09a1708443614cef88da13b2350c06d00d21a8467786670ce2))) (q (q (ReplayFast.packedGroup 6 0x37dc6e784a9149614e42d2844f038236f46fa828110662a9c6da82211b262a841218df913fa03ac63b4df9931e273c0ec809d09621fbc55187990dc137de2548a4b0a721c6c5528719154227344a3898d10662a9c5e88d930942127c5a78c109beb010c02689fd01d60d9c0914df3809a13d26d9c0bb1b6537c63cb882c9bdf30446ef4deb8ec620b26e7cdcf1bbf20cc5534dcf81c214e4608c83f176b169454e8ae31b5522de4c789cf068203845da4539931e2a6429c8aa109661c644e788b718222a9c6e785bd0b8217bc2f58ddf0626374a6efc45108ae0f040d881e89b9f2a6445b89cf131e14e45508719095212cc4a48ddf062637ac6e74ddf89661c6422884571bbe0f041df81ad021a07a400b85eb043a16dc13d86650486027245bc98f153214e455084b3139e22dc1898def176b17045da8dd3154d2ed640d8bb49bdf22dc2238313153214e45508719096612a44c78deb1bad37b611083409bd7263c4e785ef009a0404279809d0aae16da45bca990a722a844c789cf116e377e38c84b30bde013414084f3048616f42db81010aae0272608c825104e377c33c804d10ee0c4c6084b038fde2a8a462c6d107df1dbc3b88089118a0fba29cca99131e273c29c8b031bbe2a9c6f28de9954a0c7c6f3c3c308a137964e789490eda0f0c228845305f60c643de873f101a30746f1cdc10745377e41288270aca19ec33388770626114422b83c103d12c0e29c8b03153220cc5538ddf1b6937862bc8b23964602226efcbd1091e377c45bc9cf078620fc45b4bb596862ed44164ddf862617046e9c98f139e374c3f8809d0ce62a6a6eec2a10741374e33787f1153537262b2809c916f0e8c6e0844e8a732a7c5818a990bde01340a081d90a7217bc0268141089a22dc38d8281050608841008d77091e374a45bc5ef009a050422684a91496106c4e68947154a20cc553876d098a09546e4874b0e9a364c5e88221046a123c13c82010d8a11b422e848109da233c2b4890f0f8222dc1844ddb817a0e8a6ecc31f1549375e68c810d1bab06cc1d14dcd8756111c6ea4b038952263c5818dcd1b9f0f0c2298d19035a04326e6cb031532040429cc04d0bde263c4e789490786114422983130632077c04e807b095e15ec2768485183614e44064b039b9a2a646e78b029bab0cb4100827a96072a9c1e184a91a321fc454d898f021a19cc0d98b030749373e54f8a99131e25242f7804d01fa373c552831f0e360a0c140820103f200742558dd389e2374623686c49607263c4e789490fde1fc45518a9b05322d24581860c9b9f2a7c6e68aa70eda013454c85ef0202263c4e7894907861ff41d08dc90e822a8c5e882a1053e0a64247809d0b6e15946d287349b9b2a644c789cf10662d0641288270cf619c45a08a9b1b971fd45514dc98d861ef436882011b89371e338882c9b8b0bec6e1c22104f137060d5818103d136fe02681e50be205026deca990b862b8c2ea89fd009a2fc26ddcb1f150d36d641e8aa49b4f06041d14ca38f7a080417d827889530df41a6823d04822f344c789cf1292328c2e18da715322b8c2e985d5150e27f407d804d1ae6079400e8143013a12a42bf84f304d6113c6d9c3c101bd369e2e1898f139e2524081810b021227f404e801d0bce12d454e86650b6d328e6d38a9906fa0d341228aa1044236d454386fd19460df41a68221048a2a845e6810b131e273c120809d1b662a9c368898f12920df41a6823d179a042400e89cf0482042c04e824515421db43bb8aa51546142c6dcc7530e6936d61be834d048a2a846d4837d069a0914550898f1b4e2a644e78241179a042c04e82211b662a9c36887631b6936de285846a9b6b263c4e7837d069a09045e6810b013a0914550876d154a0c7c38d8581107a1faa6d9c6791b6136be41288270aca06ec04e4da79b4e2a9c1be834d048a2a841108bcd01c236bc54386fd0932362431d882d0ec61b526d7cda7154e0df41a6824504822f344c789cf1b5e1bb45768837063e115c60681ad013936be6d38aa706fa0d341228aa104422f340708daf1b63328c4164daf8c7616aa6d3c37d069a09145508daf0dfa369c5434daf86fa0d341228aa10442369c5e78a869b4f0df45e6834d1b4e1d8c1228aa10eda2a9418f80e10e3636b46d58a9c9b5b21042c587ea9b57191c2d54da786fa0d341228aa11b4e36a63788a9e9b4f31941a64da58a02142c03d801d0782056c1d14da387520e840c28b4c9b430b9c176844f07822d326cfc35d1465367639f87c29b3720cc53a4d998946365e45988d5922623526cac7bd04ae1b0a6c9c76d0da13646122834c9b1f1c146664d8d84960d526c5c07700ea1d826c4c4990b5d361e07585ae9b0b101c5934c1d8c6a30726c1c6190c8233826c0c6450d3a35fe2a085a89afb01dc03c83cc9af706f420a4d798b8a16726bbc6f10da535ce1fe80ff069d341e29a858c994f0f4419e4bc1807e2f02635c79508162092587c3150f2a1faa482c5d7199521de04e8b0f10ed236620888778cf6209a42fc91310d1217623385128db31e344f542879226241208bc9df050e1a8466f862d13b6278c67289cf0b4a2b8c05780a90c2e167442e846d08fa26cc2fa89cb09da13d424786d90e321c542cf85ad0b5226dc4f5811501d6045c32389bf13de34c441689c7079e) (ReplayFast.packedGroup 6 0x12a452580cf150e2d041c189fd0bd2075454e8d99176a2a620eac0cf150e2a9c5a0838313fa28cc2548a4b06ae0474686898f139e252402886891b422a9418f8877153203ac1a082211a3a0eac196820104fa1c5c0ea4877904e31ac33c88769b431a244e785750f820bec1e18d1c968304742548a4b019e28cc1ae8b41153a366454c8da105f60c646ec89cf129234346df4da1931e273c4a4845108ae0eac0f2832d13fa014410080eb1bda09e26ccc667104d2d0608e80cf150e0f0c5a04c118ad21a725a0c45108a60bec18f81c1154a178c2ba87c10d3a1d8c31d8828823b04746da4b258d9a0cf2452c2b9065921a617182e1067904762548a4b10d20e0c4fe8ddf023a304454c486d8c8e334208ecddf019e2a1c434838313fa12a45258a33088620fc2f48a9d0aea2d042ba8357139a26343b187750eda1dcc3b38aa1154622dc0e2808910da243c452811d0dc61b84110848f0682046426a411d95420d5c12a898d04da1bac54f848f09aa046408e83410662082c11c4869819e2a1c4198d99153221a441f85d3154e2a742ba864707861f0434e82fb1b9921a641f8833154e1d9c551876d15421d8c0678a871b322a642e98869131e273c4a48a9d0aea191c1e1869d0382113c17d83190f861cfc1d0873505421b846d28b249b3320cc5538869019e2a1c1e1883f153a178c2ba8d9916832d043dd4d99931e273c4a487630eda1d9c5508aa30dc222dc37184bb097207046cf8da1088f111c04e4869819e2a1c4198aa7078620fc54e85e30aea21a43dd87c105f6113c0e0869d0c8e2a645a0cdbd153d21a60678a870bc615d41e1898f139e25243b1876d0ece2a8455188691532191c34e81c1089e0bec18c826b0f861cfc1d08735054236943758b2588d212f2434c76d15421d9c5518763019e2a1c2f18575131e273c4a488b70382113c189826b0dd612ec25c83a110d20272223c447074522de4c789cf12921a7434f863b0c82185c54d860d0c1e2c946d1486580ce23e4432486987460a84223c1610039075658f8aa0819f111c1c189fd146612a452588b704aa106c262835716822a9c6cc80eb0baa0cfc4c68947139a0fa41f580cf0baa16aa067c6470caa022443788691212244c44a88550096048409180cf03a9366622384a914960e0c4fe88b716822a9c1e18a991b322a8438c84b31b6637e42f58de29b6709a43734d99953236cc2548a4b088e0e0c45b8d99154a0c7c4fe8b41154e0f0c6f28df9939e34726fac1e308a9366654c8db304aa12a452584c5088e0e0c4fe8a33116e2d0455383c31b3237962f58de49b33106c4fe8b41154e2a7454f8a99139a26346de8d989bcb1b3c2478de38fe22a6c6ebc65d0b6d36ce2548a4b088e0e0c4fe88b716822a9c3b18db3154237262598c5a9b671d8c3bb876d15462a9418f871b0ea61f925a0cb410baa2ed2424c849001134766f1845491a323e44684bb59a3a209a5a0c98f139e2d0454c48b7916e2a7a5d9c48f0b7d22de22384a914960e0c4fe8bb3116d2cee1848067167622d245bc8b71b69233e48788ce916f2a645da844706ae12a45258a330886131420d8255139a26344198aa71b6620fc54e8dbd1b92366455084b3116e374e11086e69b33364c11a8d989b932a646d984c504aa27344c682d31b322a8425982430dcd36666cc8bd09b7b1fc454d898f139e25243a08aa307420a7c14c8dd316921834592860e9b671d8c3b68bc3154136be16c82d706792ed622383570952292c1c189fd176a1754075833f10662a9c40a85aa976b1c6c55287191542111c2548a4b1466110c1c184c5083609544c789cd131a2a6441f8a9d176a2a9c6c98bd10eda08d42478d991b5e374c6eb85c09b5f1d045518d9b853e0e826ccc6c30d821ef43dd821308ba0c242b68d98976b106c6cd48cd87560e82462c3ab01860cba29cc9171199111e54f84470952292c29c89cf129223144fe80eb1b5e0bec18f831306322a941b38db315421c646fd8aa7176a36f46dfc7bd0e7e0f0c60e880c9b7b1d8c6f686e29b6727f42ea84a91496263c4e78db31bca2a9c41288270cda37226d7c4a9149614e446289fd01d6111c228845707560704519835b0baa0cb41a08df50402370a462ca9f088e12a452585390b4a231417d831f06262a946d78dbf1b7a36cc55087191bf62a9c6fc83c308a537ee41287630f2e1ef46fbc741154536ce54e89cd128e26346d98aa71b262f44250849f169e2ed26d9c9cd128e263441288270ec618ec3e086d10d9e15b424f8b4f0b5536be223804d0a72263c4e7894901c236bc5538bb50be207940a18db308a5231602684470952292c29c841b071a27344c68451075628cc1ae832d04020a0c13c87190e3608845508aa50682364c19e80f3118937be05e818301bd376e0fd821c9b9f013409c4dcd8382113a6cfc1fd0741111e2548a4b0a72111c4fe8bb381d637ba223c5391b9e367c6fb85a51b7a0c7c5528447089a0c64189898f139e25240268dbf02722a744198aa70fde2a8c6e682211b262a8411f8ddb095a1b843cc87f1013a2a6c5a481651765376e6ed801c9b9b20cc55386471b9a2a845c386e6982303ac6084dcd8952292c4198aa70c8e30443b68d93067620626cfc4a9149614e46fb8dfb075628cc6cf832d1b9a080411082830682013407589fc9bf7)) (q (ReplayFast.packedGroup 6 0x15943d680970d0919f634080990cf9382e04a80910d0938263e687d50e69381e0dd810e9c0b38142f185e9140538165468e038bce27ea700c1bb0221014e05480529bff37fc508836113e137fe1ba835f13e937f650080eb149d37ee19182c9057a1cda6f2c96f0b9e25fa6edca390b9e28d25e8c07702d126be020803f0dd526ae1b48cf6934f143c23549a38e6a0b0c39e499f839e0dd4217499b87a20d7c5b3499786be08b413180490ba233424c9c20f0d85263e2e38c3e93071bbc5e8401d92ca00724bfc94d130525ee4a4897e92ef25044bd4973927225da4b7c95512e525b64b4896e92a325844b6491f928a247a48ec9351239246e496891a9233257448c491792b2245a48ac9311229244e49e8912921f2544487498b87e62ec204ec92901392426494890891f3249c47c403b805200ea018c9210061232600f88c8930f00b46ed492385ca3792029c02900a5013e014804e80a300a4028404981420122023c0a1008d012e050804a809300cc02440478066011a025c03300950276491809c802b005404e401380260272008c011013900764d5801c9307264c00e497f931e00724bdc987003925de4bf801c92e7266c00e496f935e00724b6c9a70039247e4c5801c923b25ec00e491b92e6007248cc9a30039245e4cf801c922b25dc00e491393060072487c997003924264b7801c91f325b400e409381260072048c09100390106020801c807f00fc00e403b80760072018c0310039232648f801c812b025400e403d807a0072033c8c900cd00264648008917b232445e489f9192227a442c8c9110922a646488a8811323e404448e391f2238a431c90910c52146484885091b7242446d48b9921222e242dc90910b52136487884c9137243c44d4881921e220243cc90f10f1216648788589223245c48848ff922e23fa478c91711e1238648b88e0915b245c4564899922e2262438c91310e122ae48988aa9143244c450487d922621f23fdc9190ff5244648a87fa90e324443fd486f923a1fea433c91b0ff50226438808890c721bc044406790ce019a430c86100cd2146431806680132144004484d909a0022626c76318990fbe3b683ee9b13174c6c44b4f806a2d3a584c0371611359e00a8d66984301046104c8586d632126fcc76517dd364e3778d929b0b01046c24def86fe35ca6f6c6f51a15339e4178ce6905720dc4154c23907e308a61ec35718792d2e0208b4a81ef00d407b430b814a0c2a0e8c0a303a1074e05181d281b3008c06c40db8046036a184c0a5061108560128214842f009410b40f5806a03d211cc037047108de01b8236894700e425144a78072129a252c0390949120e01384828903009c2404577814e15da024c0210091011e01080468af3029c2bc404b8042012a06bc02301ad376e15f8dda9bcb02b46f24d07815e341a667c82f199d306e0178c1a8b2702bc2c944c38082130a25ec0410979130602084c0897f010425f4489805e1222029c03b00a5165605785948b1b02bc2c64591815e16422c7c0af0b1d037e01580de864702b41914321815a0c82193c0ad064d079e05581e683db02ac0f6404f8076013a028c03b00a107a605581e8964f0104593410d807a0432087c03d021d093e01f824e822300f40884325815a0c9210fc02d043d07ae05581ea84a700fc1294251807e0942245c02f0915121e0178486891b00bc246421d805a087210dc02d043537060558dc09bd300ac6f7485d8a562172615c02f1855379e2ea8cd09bcb0af41924de3839e0dac2144ddf809a0502223c4bb0dd5033e22380cf07f22a9c4c789cf07ea0fdc04e89cf12921fbc3f88aa315361e6428687350e7a2c741cf86330c25111e22380cf07f22a9c4c789cf07ea0fdc04e87ef0fe22a8c54d87890ea6143439a4dd983be11626dfc5650aae1faa6dec7e50ab21fb2223c447153a2a8406783f9154e2a943b6898f139e0fd41fb809d079e20643f787f10c762a8c54d850d0c5a1832223caa1154a033c1fc8aa707e6292c1e78447153d36d628687990e6936ce02684f29a3b12bc2db44478eda1bc4519835d17a2206419f848f0c76191c07085c11531033e2238d1d019e36943c687851b532c0c5534da5954a1c0454f4da1809a050a68ecaa11b52033a223c0cf088e2a1c3838a9e888f0f0c06786ed131e273c4a484471b522a825a0c7310c25111e3718243088d21de0c08452888f1b8c3708d9f096212b422341d583560e8a08ec1b70745033e0ea811d139e252443b8383019e2a9418f83c308aa34740f18b4116052ed62c486b884d31d543ab807a819f033c54388770706075408e89cf129209a41e18da1153a1fbc5518b4103c618dc22a880d05f61cfc3de4b41963a203460e88b785320e82134c8770706075408e87630eda1d9c5508aa3116e09d413486e2916f0f0c4e7894908aa37e40f18b1d0e6e203414c8c1c90ef04746f48877153a04744e78949168222dc17d83191b7d2d0643b8a9d03aa04744e789490ece2a8c45b831907863074229880d03c62c7245bc11d1bcd21de08e88771bd1217e42f808890ef033c543811d0aea21dc3e082fb1bcd21de0678a870bc615d434481d5023a273c4a487630ece2a8c43b82fb06321f0c39f873507862034229818d0a5a2d2431c487788ae070445b44a985860a920eacaa7023a) (ReplayFast.packedGroup 6 0x28a216ec3a305820ea20fac2dd03ea0a2a7dcc3070e1e1f027dbc33f1f3e0f6c42f4fb58362079a7d9c40907412c064258b009f63212c5334faf93b6004c008896e9f5b183c30a81930a5a01ea596c20b16593eae01c8b3d1f453ea633c87a110593e9e41c8d989f4b06cc0864fa38a963e860d38b049f3f0cfc16f83409f3b12442d64f9b818a0cba7ccc013002a00f27cbc1e502853e563c286e299ef0dc467b4f93814e028426b89c89f23084438486c29f1f162435e4f8d8a461b127c5c31d0fd13d8e32e8f629f1307cc157828c9f0f1c045104f8581a6047a7c1c0d302413e06066884c9eff17242d44f7d86d630c27bdc5530b1d121e26c8465090d3de60698c8890e721cc32c4f7788d2156c25e4f758d6e1af42ab858e9ee708446614f7191ce15da130c033006e267410882609edf029c05287c099cb02ac0578ce50d713db6758821113b93dae0f2837f08a53da630b8f678e7e20327b0cf61015602bc35086bc9ecb07942f68cf29ec7308c3168f5d0c1e07740b480bf17753d8605580af0d753d7e01c80350b593d76316865d0d6d3d6e2bb8f5980ce23b27abce6b1d3a0cc459acb3518ad3d5623f874b1d213d4e23c8f518c3e16727a7c3ad1cdd3d364d58ab89e97034c6ad4f498bd62c5a7a3c43f06a53d161ba8f43839e10b2111c2231dc13d063a687bc9e7f08140634f3d844e1b42781c99316793aee3a5874d1cef216443042238fe628a44f689ad12ce2b2c75d8371154e17647428f0315a638a41088cf713560cc41c88a8501a603345ad86c30d8a20f429184770b362b7c430885110b2213444a804903ee099411187b91cee3cee34b819f0d3d3ce60a286149e6f15cc29187ba9e6b07340bd86989e6712442d44f318fee2b72797c0b301ed3cb678681d29e570dbc6184f29814e38ba793c13f028206240f54f258442364a791c7351e43200c3064e65875a399278fc3ab065d3c762ad85129e233c443064f1b90f2036278cc5730d2d392634c8697033607442b98e489e2f17342ba8cf902ee1a7278ac5710e861eea789c22118013c460db86129e1f0744786c86311293c2e34e851d0d313c2612686ea9e0f091c1a64e57807200cc72b89889e0b291c41e8a5898bb146427d43b5876a3172781c3711d3939de7178e769e0327e441e8a0a9dff14a42c64efd839e10a277dc47909ad3be64dd8011002a004c48e4ef7940a294c5568a8f1d6a2b3277acaa10eda2a92779c1a70c8a2c12778c6f50d893bbe00989149cb3396406c4eed90fa03d2775c0b30b553ba62b5869c9dcf040c09f40b7816e16aa772c1d11b013b8e2a685a89da7217c7698b049d773aec770c7f314853b7e520876d14793b7651f876714813b6e0e789f29db3176442f8b051d0e167c2ce847f08ee315c06588489daf11f42694ed58e2a2f0a063c5d910be2c14743859f01a2031c769cc5708e62122768c4b30b813b3e25986ea9d773aec3f98aca9d9b1ddc5634ecb9d0e39fa764c85f160a35044268c571d0e11ca763c1fd05453aee74c87f314523aec762ca0d06de034c198821115a53b0e06a80cd18ae21845998ec190b23afe1138ebd8092098275dc7f314523aec54289ab15a5349e30b8d269d771fcc51483710bb239ac74e811313da26b44b387f715a638a41088cf70d862d6c362833107560e4423f859b08ee033462b806710c22ccc481885903ee1d3c024822504ca296c17d87b906fe1a7c0e084589d730eb46f14eb7950a0f4452d4eb582062bf62f78afc9d67092c25d8e949d63028405282649d5f0b6c170825e9d5717647554ead90be2c1462b8e8708fe168a755c85f1a822c1462b8e8708e62d84426447388e61672726c33f10d2393407b4ea9819a1682753c47d0d8d3a963b68a7e9d470a5c39b4ea1875a3a7e0e384289d3b0ed474dc0d5065d3a663f98aa69d2f06c422a4e95802a004401f4e938e9615cc3dd4e9184221b1a747c55d10b93a363c286e09d17146c34f4e8985f61f02743c6250c462cf2742c3711cd53a0e24789829d03186473f4e718c4639c273fc5db187539f63a78067120539ee4f089a1167d132626484c70d2d39e608185ba9cef074434f4e758456089c5834e73875a0cba30dc61b1ce315bc34b4e6f860e109a736c103069d39ae1d9820d065939a646a88ca9ccf2b6c2ba8a929ccb0c1c1b484269cc70f9c19f4e6199a2296272fc70f060e32a272ec5550b19396e1d5832c9cb321e44304e578aea135272ac0a701461a72729c9d7002a0044009890e8013120c00488d29ca311dc2524e4f8fe61fe45604e4d91023502725c1d11c93214444a4e478072151c252800911b939163118e4388fe1672720ca370c7a28d271fce3f06ee0db45074e3f942a0dc45174e3d9c7a0d941b88a2a9c7b283c1ae8a1093570eb44d54e3b8fe61fc45324e379c6e38e455b8651155538e63208647155138de5658ab50c7a2b0271ac6790cf60052719c5570ac213ca718c2a11b4538be2b9856d167d38b67168a1106f627d2716c36706ca27c2715c1b702d538a656987091451389e17882f503fd389612486ea9c470a8413487369c4309a439a4e1f8136157439e89a30545387638a86e09c37010401e85bc9c33155c2c94e17839e1a6a70ac3d707ce291a709c7ef14ad38460db81689c1f025c3414e0d94522b6464a8a5a8d03)))) (q (q (q (ReplayFast.packedGroup 6 0x82c10989271242003c006801f0016320448c8b8920261b0480c847f08ee35141ed8d41160a213459e80cd16c203c40b880b8a027082c10989271242007c35f874b0b3a168406a80cd10a22184479884d0c4e127c2fe85a899031724105821304aa09644938921001e003400f800b19021d0435f874b12a216742d080d5019a214443088f310b2213431380470fe217f464d89690b52247c3cb848f18b532065ed894112720d642e48927124200bc014800f001a007c0058c2f0d82406448f84770e3213d42788569091e1eec2d685a90a9e03c46404fcd805600a4005813f028606b40884f9d9f3a212212ccbdb128224e41ac800f001a002c12c895520da252406985e11f9a0f3c1ee841f12d2047c41880eb1b3225fa7e6c959127225240698bdb12820d64007800d001609644aa901306620844498820b0bc241b41dc83b702260e1c49389210052007c016833f067a038407580e3044225fc13f82790dda0bec216811920e6243c30f8fcd0b4141ce32e8bbb0b8217ac2478ed7128941b6007800d001630c44bd4d238ab2027212cc00f001a002c49c8bdb02260e1c4a08359005200b42f381cf1a460cf4216822105f609e448a8259024a034c4bd4d2380160034007897b1cfe002c006800f12722f6c4a083d112260f744b483db07b20f3c1ac89271242007c0398617129241b461886190c4618944bf83ab076e243c59e867107422c14306882d0a7e348a838c63d1bcd41be715809d05e20ea2836c93901d617445ed8941039e0d647c24fab876e3eaa834c11f03821ada6b1c5df1ac52f6e5ed8934a073093c3754bdba07224e45ed9068a0d7083459e5069801e0034005891512b20e34108870906ba3e447c6c331065a05e420d8927003e0aec1dd88c11f1a2192833c3a105da0a92832c3eb01ce0cfa831c47b0a3a133a830c3831f2d417601780290b1617ac27a4bdb927240e4007800d00162f6c82e891a899b049426685789fff003c006800b1ffd417e06985e119654176005800d001e0e3420d897b06ba034c6188331056e416606985e1124e007c67885a102fa148482bc3bb20ab214445f50538c2e404e67889489b3b1c044ac4bdb801e0034005838320ae0074809896920a6255481c83c312720d74493807100de00ac014801f005a415409c813f038207642e18bdb05f610ec18983a307420a9404e816b0a7e14344ac870120b209fc6ce89190e3a1db46c986cf0bde2534323849f20b72d3c2d54d9d8e321e644a287350aea367282cc2fb005e00a4007800d001609ac12987990e6a1cfc3e185690aea247c25884ee97b7003c006800b20ae00744aa9039078624e4038806f005201cc01682790506088419e83cf07460e840b582ed054a0274129850d0e321e6436e89450b2a2f6c2b35057a0720f0c014800d005a0c7c7f68b9904f21c5c1fa8252973320f45cc50558706414c4aa9039078624e41ae807100de00bc014800f001a002c01680e1067e0d041e7822107460e8413c81b305ca0c7c088816b054a027400e866f0a1a183430b89490bb241540e0812d0d3e15a42ba891f095e13b282ac3c30ffe114a829d039078600ac014800b107e07947cb8453027217b41fb8110a09f002c007800d12f53e5e01580291f2d40e68098ff089f3117c27c5013a072413c419800f001a002c8095051970212927eec8331fb9404e41283f90802100c49e809d0cea404a827d0392085413625086cea09703cc2d550439066208a81cc935001e003400590390806410c4bf867b207541260b290490c29410e49c90432071412639983a8a08f012c0905043801e0034005835d080601bc015802900e6410c49681d91066209c3368677037604e41c1891512b218e438482110d860cb439f904587562032821c403207618ec6f350418e0a3dca81cd03905e21e7c4b0800f001a002c3fb903f122540260178029001e003400586ed0df2402281fc3f9207b0f0c1d05039813a159481c903b9066209a81cc09d0f3a25841fc87f712793a861ea8ea09fd703840818feaa06f0dcc6184c21906630825eac77317a940d63b98655103140ce2e4859ea06310b40ba8426a05f20c4411502d85fe21a43e0502b8c2e332a814c51b0a3a1672813d025085205dc0b9859ea04b05f40bc859ea04717bc2dd5021844201c4014802d05a608a411a83251262257438c827ca03f3a1c80ec0d50b3d406e3e084210d3d406617f88690f79405e18982f89ef7079435b86b90be23dea80ac7a30139404e3fc890ea02309041fd8352a01f084c435500d853e1cda08dc1c101c200ac01485c3023604ec496500b87ba0cf2804c4ef123d401e2cd8330a00b1e1476a500386621afc2d1500183961a7a7ffc7f1121d3ff63f789609fdb00a40168fec9ff7162c27a4ff9896625727fbc66b16e13fd60708ff3838204e27f8cfd512d13fbe0e084289fdb0c7c1414feb99aa25327f4c7950f2602727f3c071005200b413f828305ce0c927f2c63b1fc734c44b44fe1860e097a7efc76d0f793f76412867b0cf2100404e4fdb805600a47734fd9893234527ebc5cb19a13f563f9893c9fa72d84109820b1fa303547e7c47f1f9b11dc5974fcb805600a40ec80ff02713f260da84129f8f06c40f54fc584261b0a7e1c49f09422c1a7e0c63b0b513efe2e58c489f7b11942614fbb8422) (ReplayFast.packedGroup 6 0x3bea08dc00f001a002c12c892d12c2170c0b8895504b625242f7894502360594487861920d6167208dcbdb128224e41ac8259125a05c412d81011292003c006800b12c2170c4aa8e9b0bde25140cb85a5005600a47e683cf037a10340d7833f067a25a409c83850fe20954487860f0c2e2d8408d83b709a13f3612d809717b6250449c8071001a0ea41d182a507563ffc1ee89690cf63f344134fff97b609640b8825b1292250449c835912aa0cbc066832d032e1694493801f16d20cfc21381c101ee0ac408d8e8710fd3f365ed8259125a05c412d81011292250449c8359001e0034005896112aa3a6c04c80730bde16344a281970cf620b441781bf0ec61e5c00e81c1123212fc804857516d210bc427902d1f9925865ed8259125a05c412d810100de00ac014896096d32f6c4a0893906b2003c006800b085231041d58b6892c304ec7e385ba84b7003c006800b12f62f6c4a0893904b625a41ee817112aa01bc0f585a504b224b41ac802b0052176474d833f067a038409d81390bde0e144a2825512b211f43838b5b0b420cac10980cd0852071c268485b876e3a1a12dc259125a05c412d800b001e0034338890f0c7625544b085ef128a252430c8d1110b625924b0c259125a2f6c0b8806f03d600ac014813b01c2002c007800d04b619c44878679013a01bc715893917b625047f4891308de25827f4c3591921367614f83a892c31fd44b04b598b6a13b242dcbdb128205c412d8679013a01bc0f5882f1fd231ac412893d079e0eb477d425b97b605c403781eb1b3a0eac5ac8bdb12820ee41db8259125a25240b8895512720d64493802b0052007c2ec885b067e0cf4070825b027604e42f78385128a09542e0848f12b211f426784d30ade236e73b804690b716940b8895504b224b449c8bdb12820d64493802b0052007c2ec833f067a10b407081c7027604e42f78385128a09542688003019a2d842d083310c4611f4430889b042d13464938921003e03dc43f88831d0e2cf442d88db0ade39c423c8473008e212426882330a96129a6cec93917b605c403781eb12aa25041ac8921001e003400f800b1df60f3c1ec83db104e20b441787631a46007448c8d9d065a213c4a48e9b1f9a1ef43e082b91e513f362ec89271242007c21083051c5e3aac34e8f9d8a961b3a77dc5a502e2255412c893917b625041ac8927003e0cfc4a4832d065e10a4213811b056202cc0e38e8710fe03da08dc17112aa2f6c4a0893906b210a40e384270b4a0964496802b0052038408d813b027217bc1c28945129209545b080f710fe0cb419e8899056207c466582169a471e8480a4b5997b6250449c8071001e003400583cf07a2244c1d08fcd1059223e176873682e3223c4b48259125a002c007800d02e225fc2f68b5917763ffa5accbdb128224e4447896907ba0d64692492985ee105a447c259125a002c007800d02e225fc2f686671062208c413888f05ee2d64494812b0202348c35d49298bda24a40158029027616fc0ed8b2696b324e412c892d0016003c006817112fe17b45ed894106b200ac0148d25027d223e5ed8941127201bc007800d00160f3c1e88827104a244c335866d0cc241ba237c29f16b105c64a489390b4a1a2412c892d17b625041ac81710be2251444789691f3a3a6c636846f07b236bc21681d31122224c42c8efa98db0d64636446f929217242d28259125a05c42f8888f12d23e744a28927124211bc58284950b52150c267906b88fa2562237cbdb128224e41ac89490b92169412c892d02e217c444789691f3a3a6c4a289271242007c77d885510b2217c24a85a90b5a150c07884cf08f211bc4308849076e081c1964e9b87723a6a77dc5c9124e007c77d83b7167a11e42d0832b0d8a25627cec945001e1bb437e870d12ba25943c686e1097a19ac41a88229df71724197832d019a249c490801f1f3a21241018207008e3bea7cec927003e11bc248859d099e134c28e906b008d3c36490801f067607c47ce425b85f60884014802d0dda096c13e8930911f096449681710be225144a485c912721a245ed894106b2249c49083dd067e409c0799063111e10a421381d31b5e3c32447c9390b922f6c4a0835920c60f74813833f01e6249c490801f076e223c5828b3d08f216841958cbf12b1418e32a9013892a16a2447cbdb12820edc49c83590b920f74813833f01e603c419e8259124e248400f8daf10d208bc216881903a6169c447889116662cf44ac84730e0e418a77dcb3d20523bea640c42919023fee0e0813a98830d641e88c409f9b0bc404e879d0549320649c85a517b625041ac800f001a002c070811103660cfc0dc83d116d30e8c489417192b22f6c12c892d0b4a3f341c28b69129224e45ed894106b2249c490801f02e20cb41988c4f076e0ee406686c508fe11dc4328861116221343618c8108fa2512640c93917b625041ac80710052003c006800b005a320400e87411ff615a4816828f03ee0884119895d0e321b8c13e82eb06493fee0178029001e003400584ed09ea123c38c8919046635da5b4c00f001a002c6ce870712ca320448f417192921724105821304aa1a2412c89271242007c0b889651902251423e8b69185e168429280d5019a218442c884d008e326a640c02f00521c6c7fd417192722f6c4a083590b92)) (q (ReplayFast.packedGroup 6 0x6bc1a74f97801e00340058f9712f5420e4b4811b20fb0fcc7ea4f0d82360d3c07081031a7e2532691c00d1a463c327f8c56501393f8e3c4873498a700a4016827f0442256408d800f001a002c00e8fe71b26314a7cbd08320fa25547cb892d06ae046c7f8811b2102040c7f5894d0c76191c7f15081869e046a83fc3c3127a046c3f989691a620ffc1a7863b1fd541f61ab800f001a002c83f8965210e2464840907d12ed422e08185ed0b79422608d802b00520f3c1a58ff30855421e1ab811b005200b4843894106ee24c438b824504fd421e1ab908912621c5c7f6507f86ae046c007800d001641fc4ae90871b222454844c3711269421e3d89061210d3bee08d83510dd6038424784bb1df5421e1ab811b00e200a4016894106ee24c4842c2451b2241cc13c507fa0fe420e4a0908186da24d283fc357001e0034005907d9a6a246c7cbc373126934d608d80291eca3e5c2f88d34a0f717c47cb50798c1a41de2b28734a0eb1e7433a882ca0e70ba4192506f905a1f34413506182363fc61ff83f31fe140861bf810317993ffe08185ed17753fee204882c9feb103c208809c9f9b0bcc1284fab839e3e12786c2f504a13bee2d6894c9bcb08841aa4c9f9282003c006800b122a046c1108de5079e327a6f2c11b069a0d54081838a993f102449e83ad193e313a62ec83718b934d64a2802b005225342fb85f30932079469a85ac98bb0ffc4124c5387fe25a25edc5c3001e0034005894d1bca1754830892c96d3228c11b493985be24e2595c1f106592586595823692730b5c213411b823624d242dc1cf19c21ba634f85430af1096e3dc842e84b3070462941719f9e1b1208dc11b12722f6c4a0825b12d20f745b4411b823631745ed89411272096c4b483dd02e20964496835900de00ac014833f01c204e40e0896103d5046e2e1811b129a05c44aa825b12d2191c5ed894112720f741ac8efb070a206419e87630b52216c24786cd0dd2257413a86e49df7096c4b48bdb128224e41ee835917fd31765ed89411272096c4b483dd06b22ffc77d81af04b224b4014802b037204ec2e18139012e2f6c4a081710236253449c825b12d20f744aa864706b201c462e832104ea206419e85a90ec61b3424786e512b9317677d81af04b224b4014802b037204ec62e81389df72f6c0b8811b04b60964496806f005600a400581eb0222105c09d813905d20bcc62ec6e910b7046c0b885f28dd3170c08d894d02e2255412d89690c8e2f6c4a0893907ba0d64014800f001a002c016838504fa1c6448c8819067a1b342d446d78aea1f0212dc00b001e00344bd825b17b625040b889551272046c4a685cf06b21ba45b48c5d124e248400f8e9b0dae0d042d585ad1ffe3bcc42d8fcd019a167478684791f560cb236bc11b129a002c007800d04b6244c5ed894102e2255449c85cf06b21ba45b483cf18ba31b412c892d124e2484037802b0052007c070833b02761b5c0e081eb0356360434c83a3160a0eac77d8e8696d324e40b88259125a2f6c4a0835900de00ac014833f01c22da409d4c5d927209644968bdb12820d64015802907b236bc7cf842d01c23fea374c939023625340b8895517b625041ac8259125a25243748255070a31747fa83d904520cf27facbdb128224e41ac811b129a05c44aa85cf16ae3a6c636800b001e003412d8913124e248400f8b051d563a1c59e822520520cf41a086d70d2d31762e7802b005219146c08ff519a91ba608d81710be6252449c894d12aa003c006800b0b9e2f6c4a0835904b6244c4988c5d07b20cf4110823520422574374863b1ab131764988bdb128224e41ac811b129a05c44aa800f001a002c2e789491d3617cc636825b122601c4014802d18ba0cfc19e80f1044241ac83781f104660cb44ae83ab0e3209f4374863b1ab2248c1928deb88160e82374c7190b52123c6f586e9081a348a837c5cf124e248400f8eab0c8a16a47e1906d893631fc11c506b876e0cb480ac2b1084d317608d81710be613145ed894112720d644a68955001e003400585cf12923a6c636825b1226249c490801f079e3ffc078833b0dae16a42478deb12323f0c2508b0510a62224470814f18ba4054412502d865a07dc1db828ea02b1d8c42786f112b131764aa85cf0b52127c25085cf101e003c006800b105e007437b86d10eca21bc30c860318ba16726f5c955005e00a4007800d00e6002c38c84ef0ad21a5c30c890f1bd619dc33a8d23013a402612186e89bd720b46ac87a10b211b5e1e78071001e0034005863b0c7a169c48786d712ba20b469187a30f2e059415283a88daf37ac36b4fff97b6250449c8359023625340b889550b9e3a6c63689271242007c1a085ab0b5a18f47798645111235040a98b8119023f342ce845d161212927e6c927003e1a3474383b71df731d4196485b8b9e249c00f832f10b6167a640c0cd01712da60e081eb035e25860d58b6889a30ee40e6842884b7003c006800b12f6096c5ed807100de0e341e68941075a24e41e8811b129a09644968359005600a4640425b97b6250449c8359075a0cb408d894d07a20cf40f8822118da3a6c0b889550b8a249c4908029001e003400f800b005a17cc21382fb056236bc12b8eab1262191413e85a90e32128448c411b97b6250449c811b127a0f441d68c410382) (ReplayFast.packedGroup 6 0xcc41058ec30772409c64281c91f3610bc074884905b22c12761c9271242007c62b8b3d1666215c07290469c570edc10983329a6b126431e85a89a4712fc2e04c11982213b2629c0e90ca616aa5fdc301041e097a49ec959001e00340058915123a084437a86af12823e5c7c889491de23bec2918ec2911f356c4ac46af92b200b47cb811b001e0034005841b06fe0df448e891b122a1bc41088f91111e25fc49e86af12d125160858354927b046c49e86711a6124f64ac82111de2148c4ac82111de2046c493892100de007c0058d311fba38ac3b1898b0d9e3cf449e894908ba3d5a447c959001e0034005802d023624747cb837d122a3e4410886f106fe16944478969128a243c3fc8f8c928b046c4a286771a61251608d83ff001e00340058915021e0d541108d230da2097c41287b5106e2592447c959001e0034005802d023624741be89151f2208441bf891b08361abe7cb800f001a002c3f9832d057641644bd4071911e0942016c6af17f625a47ea800f001a002c357895917f625a44a2811b00e20fcc5e6898b07860e841a681b305da08840168dc108a6113c41e8323003a09146c9891897f7046c1ff8d3117f606ec1a7402d80161abc016811b18a617ac0878bcd1fa9314e357883f001e002c006891b123a00b47cb811b18a634d41a780e11292034c65990689a6b20fc006800b001e247408d83fb013a15fc82986b298a7046c83e811b005e00a4005834f069a043c2da866509da027435382e708ad251601686af02363f2c5fd907b12892fee08d83ff1a6220cc1a6882505ea3fc24a2c9550d5e046c4b49083069e03840819094805b1abc08d802b005225144a48bfb129a00b44aa85f318a624b409f80e11fd636ac7f2402d929225644a2847d001e0034005802d17f625342ce86170d5e046c01580291fce34d40f2895d027203847f5863b1a6225a484b890f20fe046c7e5806f00163dac7fac1690c1d3dae08d83f31b223dac42087229fdb342448a4fe7929225644a2847d001e003400585a11236034c49a4f0d85461cda5fdc9451292003c006800b02362fec1a781031236314e6298934911f0bd44474c539ef225625fdd0610d5d00b64a286af12b2046c014800f001a002c016870717f624c413f8241048a3fb41108919003a364c6bb8c5312d21264368834f12fe1d8c085809d0cf220b25fdcbfb1289381e2b482fb0fcd2fee007800d00162fec4bd4c4b88e21b125fdc9590e0e2564007800d0016312c48e46af8d5e251478689348d5f2504007800d0016381c82e8fe7122a046c7fc8969210e2534357848f0b5a2fec070895d069e12c47fa46af801e0034005801d060e2564380802f005201cc27784f10ad21f0c7dc873f0e821d8c4a8909b1fea16443578824a137046c038800d0136155c2a9882d0e7210241515087801e0034005801d060e00bc0148073210e13bc27885690bd617bc7dc89550b22246c3b18f450aae34ca843c9590236003c006800b091e12bc2598ff512320d341108d769ff32504007800d0016381c82e801d1fce24544ac909b091e421c4c18ff912fd426e017802909de15a47dc87630eda1b844ae5087801e0034005905d003a256408d848f130616b44ae80e109620d3c844909aa10315a4277505da0ba24f44a0800d0016003c48e83ad12b225247cb811b1e1a247c843909b069e0d344d5832f1262034c12090811259426e49e8941001a002c007891d075a381c4ac8f97005200b41e78cf712620a0c849c2fb084d3fd67fa811aa10f381c007800d001600bc014858109de123c25784b1129a2fec48c505d9c0e00bc014800f001a002c48e908712fe3c3448f905d12aa424c8448581095e13ba849c94912823e5c08d9093069d422608d8407080a0272786ce07001e003400589491282256408d8029005a1c1c23e8efb126209fc122828312320bec5ad85a101a60cac49690891e19421e006800b001e00b448e8e0712b2252408d8029210e25143838efb126209fc122891909322fea843ce070236421c24785ad17f603844ae834f06a2093425884070139421e2d28949023600bc015802909de13c42c585810bea421c4aa813901c203fc7f58dab013a18ec4b48795080a20b25fdc959023616b46bb80e117f54266110827ea12f19442d550959b562532849c11b001e003400580e102063eac48d508181fe0272703c9351f2e003c006800b0dda25644a489411242007c7038965210224c438d8717128a246423e86c116b60ae410585a1019a034c06a90930a3e149423984d7166621540235093924e248400f8b3d18ae215c842cb33008e124c26950818dda2564007800d0016084477d891f0e2a2464778847f1d8711dc4ac8211124e248400f833116ae034c7614efb98962562703cf97001e003400586ed12b2250408d87b11c0e245438f8211060e3dcc4d5825f12a2244c110834d080e101404e87991df5381e3d88f97001e003400586ed1292046c84289190e3a424c840834d12b2046c005822104821b446c9876312d220b431d81bb1fd6027433c8e06a127003c005800d0f62421448c89591282046c038802b005200b41e7907304f208841a58d9312d2102449e83ad186210a449681c11b9d421608d8071005200b4842509185fe3ca2847c409104942364178826a10f046c037812d03d6))) (q (q (ReplayFast.packedGroup 6 0x2d9c5574dc387560f3c05680a91b850e661e780ad015201ac034873f0e8220344f383ab137630f41cc83cd1b870cb421883ff040208444df89b71b860cf21ccc39b0732183c4108736997b20c465e4ce79d7226ea61bcce7186d3e861828b3e9f3311742d44f8d8b860d5c12a84c51a6e26cc2f7838113a63e344df4cc5815a02a46628f9913c61bc46bb822104fa1b3c10089870ec61b0c39f8737068d3e661ab85c3068e1e5c5e186e31796274c11089bf067a0f3c7e0882c998b123c66289e3068e1e5c3704cc5815202bc24784ef08da02b437886c5040209f411086d10ec63312005c00b1f593e5e0058f989d67002c7594e9580163a52711c00b1c4538c60058e308127002c0494e0b8016382a710c00b1c4102460058090807b002c01e40958016025201fc00b007d386e0058e1a8083002c02049af801626ba60ec00b1839368e0058da284d3002c1344c1f8016307a5dcc00b17712e6e0058b9a9693002c5a4407b801601ea5a6c00b16992c760058b1c96ab002c5aa4f8d98da170c4b5809f124a1bb438c871b13c627ac5c483470e4a3e3424f8d4507b20f4458288ad12221864696859d16c20cec773902d1f853e365c48c6d12d6027c49286cf0b5a35dc3b8833b046641ac76c4cc58b860d5c4ef8255098a273c1a38725101e25ac04f808b124a023c66288311066276c4e38d37136617bc1c089d3137e2e2424f8c6d1a8a0f3c1ec83d1105a022443385fb0cfd34de04f89251a37034c0e78e2b024a3b2c42b804a998b273c046808b011e208c41283cf198a274c2f586710bde276c7298e81136533162e18357139e25ac04f89250b4a2e24039849f0bea0e046a289be9877081c59e40739ec2172461e80af015602a4046808b011e17c44d980d31876168430b846d197a1ae40398e530c7603942d48f971989275e24789d7197a276c31285c9187a25ac05780a9013e249466485a1139611b422e84ed09de1bb47c685c9187a275c65e85a50bea16844ed86230c4a203c04f808b00d224940588331065e0adc1d5886500ce234c1a384830e4a356c4db8867071a0eb40b489c70c1e0e0c68d4cc99a6e168265ec0af01563322350cb21011e022c0468e530d4218ec2e185a5015e02a42fb89b301a616ac0728cbd1f2f034c61e896b013e24943768cf10c4216847c6c32f0756203439f89df1dfb24b43614b218c762c82773cfd30b3d39d61b6832e97b70de477e4b2d830a05a24b4c7f9122525961f98940929b002c4a6495d831a07a24acc35d065925562a18fa0929b1d8c3b689af123125063f98912926b195c1f088189263191c34b492d88fe11dc596488f801600fc02086ed0de224641a2c7850dc907265c4849f09fa118a017c06f005e046c0e442598b5a152c2d5402f8d86264c01741c99cea2c1412f82b51679046e1158eaf0da1027607485ab033e047a039c5ab04b2047a037c20f005f0814597402d86fa0fcc6c8402b9c56315a014c37301a6007c2d0847708fe30c419890250426214443088f3109a189c07286010171007e1058330801f0ffc006c37d06a5002e49a801f005a0d5c2e1811b005600a4007800d00160db41b8837312ee24c44968ee717b500b600f85c3023600bc0158029001e0034005904f0bba17842ec85c9123e24b44aa897f020604ec016895d096616fc35384ec805b2564007800d0016007c82785e1125a046c2e185c912fe3f6c1c089150422223c2cc8ef0803f25344b48ffd0016003c0068959023600b400f892d123a0e0448a821106fe2504627891303922574037834521121e6437586e30962156c6dc872280df002c007800d12b2046c016801f125a24741c0891504220dfc4a08c4f122607244ae806f00e61cfc6da8f6b12ca02727b5c79b2019259608d801f125a003c005800d1f2e00b41bf894112b20e0448a891d0422313c48981651cb60e8a039cf9112b101be005800f001a256408d802d003e24b448e8381122a08441bf89411f2e1c2462789130392257403780731ed60e8c0b5809901fe14441aa822104be0c1c49e89649ed7002c007800d023600b400f892d1f2e25641c08915123a084472d494d8016003c0068959023600b400f892d123a0e0448a821106fe2504627891303922574204894d12ca327e4178ba8929b002c007800d12b2046c016801f125a24741c0891504220dfc4a08f970e12313c4898409039225741838f7304be25441108c9f0f2e1bac1aa894d105a123c070863b0b5d3bee3cb88249d8720bc412401f803e24d24a4c831104924f63a987850e69249e0d9810e803f002c007800d003e25ea490c7c90d711abe38b8bca803f25640168f970236003c006800b01a6007c4bb837d1ab6245200fc0d312b23e5c715841b022600b400f82550715007e0e4895d1f2e24c40698959124e00bc014800f001a007c00583311d36082c2d0847f08fa11dc59e891f1d86215c38c897f009612cc09284f1039e17ac4aa41c98016003c006811b005a24f448e86af12820e0448d894912b23e5c12a80d31c5630c41d689131d3607244bf859f0b42046c4ac8927003e11fc23e8b3d10a2215c479804b024a073c4aa86270fe225a433384091062209a0e4c9591f2e1abc4a0800d0016003c08d802d127a24741c0891b1292034c71586f104aa249c490801f1712168423f847d08ee) (ReplayFast.packedGroup 6 0x3be43c283ab13c61bc44ac820118ca07fa253c7b104aa26fc1ee802913b6106c407896b013e210c1b1870117aa129c2f381cf17ce10a421683ab05fe35045c58c4b0eda1ed480582391b9307c43614c4b937e0f74046880f0116106c20b808f10321fbc3f987f10c76279c4e18e53022e20341d087310c19129e1b183dd139e00a44ed85d9094e274c3238d290b5220642f9848f0ec61db462d89e2894f26cc12a85a5094e272c2f78c4b067e2064070863b0b75312e3b1876d1b92278a5f3c3dd0c9a071c5f344a78052276c2ec8bd50e02027c492857508fa135c267804710aa215c46a8c4b094e1db43dd8e9320d21d343128b3c989711f401489db0bb2027c4928c4b185e167415c8e869a9b068c2d54ced815602a40348143028202ec06f4ce592d6027c4928ce385fe3e8266fc73f0e6933260fe83a891f70f6c214465b90a623ec32d4cbd81a60cca62ac0e90cae16aa618c37d1b212fd62a78ee28ca31c44022837517e904662a1854f0f7500a64ef8029107620c40558cdf015e046431d86b51862274c2f689b30bd6272c4e78c550ca20eac81b89ba98ab1cfc6174c31939e00a40558cdf015e20c441d81190c761ad42e1808b011a023c4f789eb0caa195c41f89c70d12315432883ab1df20db46188113102a432a618c029011e0234045883118aa194477c83ab186131563fe802880e7143c306402980e627bc05780ab19be1ae4046808b011e00a46a646a180960492014c6a10e7e3d842e1868912d6027c046808b124a023c1a389cf13be3be43a989eb0e0230bc36086c313963b9c2f8802913652cbe19e89be96430c1c21746a1965e01ce05780ab19be1ae431d8f610b8602a4046808b011e32f46728347139e3be466780730d422c844e585ab187e332407089e301861e5c59a8138965f27bc66f880d075602bc05586b90c763d84056808d0116023c4ef8c5519da19744e98347139e3be466a80e1165e1fa43b187851032278c1e786d104420cec85a4b2f9ec202bc0558cdf0d7218ec4ef8b2f08fa272c2f88c31936634ec6184b2f93d6170c4ef8cd501c225ac05580a9013e24942ce85a1206e05ec06180cd136604e42f8835713963ccc1968c2f0426082c3a58b2e966b1bac370826d0e45194666f89df011a022c0478b351ca6194431d880d10760462328ccdf13de02bc05586b50d72170c41d81190ca2338c4e94b3599be27bc4ef896b013e02340458925011e430c40686a3107620fc1a389cf13d6271c307860d1df21c04287836d0fe6270c0b3890903de0a8439b83a10f5a0f3c20b824b03fe08048358e9b0d861b14198874b08ee2cd2866c3dd16d9432e4b5809f084e10a481382ff1e5904664f7811913bd430e05780ab21861ad2864c0d31365337e3168cdea18f1c3c66650c5979626da861c65d1a52274a08cc83f138e27ac38090c30b861a8c08c89bf06c60f746ab88190ee60cfc80580e1218a26cc07589d30bd6272c4e785c108fa30bc24787b3099d43162e1896b013e24942f685f113a6272c4e780f301e23ccc65f8b0503e2212208cc9eb0e02430c2e1883f138e25ac04f8335218a274c08c83df07c2431c08985f11396273c8318cd508fa35042d088811dd603d2863c9d3139e335407083cf10261c041aa834f04421b444f18245071504662e189eb10321d8c3b685a90b56278c24786e10dd6088412289b70e460ddc18385f1085a098c08c89b2a18b430c2e18ce38bda17ac4d989cb139e11f467185a0a187045c05780ab011a022c04786b51a5235364e9865d212933a61b18ce906f23532860c25b0d3942fe6188ef8a17b186472950bb846a031a85cc5250b3942de05f860ea16b0d544df50b3856a109a858c35504da0d3a857c22104f942b66e18824a157059c1d350a9851e07da853c1731eb215e2852c8e90af1428e2e98c3ea13718ec31e909aa13b059c3094ce593a6199c67250898b9216b2694d0891a51355e1f48775103134a684e8d291396277c4e780e108fa26ec05580a90b42030c0698d56a143050c0a080bb02214276046808b011e16ac84b8dab213a394c31689daa13f0dc46ad4d299a52427c4f18117213a277c05780a9170e13b438c89b70dda11b436282111375427e08b909d015e02a45c384f2a13b02bc055863b0c8e1ad44ed50838c2e1672694c11713be420c4ed864713be420c4ed85cf1a51420e8418f609a53203c2d2808b011e276c342808d0116023c4e785a91a5211b4615859d0c32426e3068e52a12b1fc472950898b92273a841c6f121053ef62798fbd09e9421e26184690e69420e41f89c7015e02ac054811710761ad44f5863b0eda364c4c18819091e126469483dd139611b427986c503e21b244b580af0156027c08b883b0d6a27ac38f863b0eda364c4c18255103224d425083df0112229c11b507f863e1f9283ec3cb163941ee1a080f101d60cf40d186d1093221a47e1885f040a215475e50698bba332a7e6c3511f9a0d3a830c2a10e754176429890c96a31cb41668b511b45416629d819300f5414e0c0816aa09f1c5c823c2430dc540b62018826a01b20cc7fec7a31ff310044124ff1937e004c008801512e53fae41e831f0fd93f9e01380250d8d3f962e28fd29fbb26cc00980150022246a7edc35906793f562b9862312613f4e0e686250d313f2e3b28a3e9f5b)) (q (ReplayFast.packedGroup 6 0xcf440682210e7e273c67f82010426082c617827d13961c6c38c89eb13c62f5485d4be7811e02340458ef9078624244df80ad015602a422783cf067a088413c8201164733fc4e74909815a02ac1be83f3089d216e12e89c7015a02ac3f989c3078624244db838310b63112484c08f011a022c77c88d18fe6270c12e89c70786311c4e7809f124a08447c8832d06621b1415d80d5118b148c82b485b811e02340458ef906ba09744e380ad015602a442d8201042226dc13c8221067a0d041e780e1089e231409c485b815a02ac054895906620eac061844f19d604e2266c25d138e01ac3768709136e0e0c5f38cae894f234445d426389e61194245425d8052276c660802913b609744e9864704c6278c37889090efa1dfc3b689eb0ec61ddc4f38f61094e216c34e8699013e24942d48c3f0d9a272c2bc871b11d2273c4db84cd1d0d216e378802913b625ac04f8925039a071c42f8c570b521b3424c89cb0e3626dc266c37717f5129e01489db1c8a273a12ec02913b6098c4f186f119d226cc0e78dab0d8209742908e8a84bb00a44ed826313c61bc467489b306f2073c6d586c318ea24243bf877d0eda25ac04f8925094e193440b808910be10b421488bb18ae0c2c0bc825c894f00a44ed826313c61bc467489b306f2073c6d586c318ea129c484877d0eda027c492869d099a2cf44748579098a17e2266c26313c600a44ed86f11b561b0467489b306f224243bf877d0eda25ac04f885b1646073c34e8f350999216e014885b13b536ae01489db04c6278c67489b3039e0de4484876d0efe1df43bb896b013e3cfc7c2874f1b5623f442f885b8c9a3f4c4e744a78052276c13189e319d226cc0e7837912121db43bf877d0eee129c070811f10b63cfc7ac8f85856a0aec2174f598052276c4b5809f0e9e36ac47e8f350c9a217a79fc5250a3e1a7a6d5c09f124a39f242dc3790052276c0e786f1013e249436186c118ea273c23e859b01a211fc7ac885a894f098c4f18ce9094e24243bb89e70eda27ac3b1841b0b7a123c6bb82210ea63d8404787351f421c6c1c5835099d3242413189e30eee1db425381031e7e33a46d54f3f894e040c13189e30de217bc7c289ca9b5702ac054809f011a022c492808f0276050406183811df238ac4db82111f223bc41998d298a460ee473e426384c600a44ed8cc18bb2273a131c26313a634a425389090ec6330467489cf011a022c0478ef91b5616f425989cb19123cfc8644e2f85660c2a694c26313a6129c48487631982170c69489cb1c5e26cc0818f85939e3cfe23e85a108fa129c05580a9011a022c04780c302720e0477c8ee99a1226da717c26313a634a401481130bf135b63258ee89a5300a44ed84a712121d8c660896b013e24942598bc31daa17bc375871913d6273c4d98221136e1dcc3ba8379060e3d145fd825f07c23cfa131c02913b6129c4848763198225ac04f89250c8e173c69489eb0eea35b413181cf06f2338434e87b70f6610bc216817d07c238bc771c2b70d85098e4e5802913b6173c32384a712121d8c660809f124a273c7e98fd50b52123c37086eb0e3208844db8377060e2fec1318b3d10ae01226b6c02913b6173c26285a9091e1b8437582450e4534a669480290b4a24243b18d6d0e2a17ca6b6cf61068d3306376870921892426253890915eb1bb457a89d30e121bc43808d29136e278c4f58d6d17952f9e771821c95eb1bb438486f10e0e26dc4f18af513952426253802913b6203c4b5809f011a022c492808f17ce0f3c1eb83e107be270c66085a50c8e173c2d586850fe203843f78e53022e16a44f3860f0c1a059c2878909216a07bc6c683a113c60eac77c8fc306da02cc1974cc18052276c2538be7079e106c046808b011e274c4e78ef90bb20db46d58355069e088436889e3048a26dc1c582111d6a33026d5c02913b603840818fab1365328630c869897cf2f9c4f184a70052276c046808b011e1b3c40c848f0c76191c4e985c10b6e038408185c31366273c77c8c7d839e0de47c24be7894e00a44ed808d0116023c08b8be7136e09143f788190fe6279c3f8863b0c8e270c72989d30c1e18340b3850f139e30ac85a890918fa07fc4e58201197d2f9e253825517cd31462e28daa97cf045c046808b00d6023c3f788190fe6279c3f8863b1386394c307860d02ce143c10f8909216a3282253c02913b625ac04f8925137e0f7425389b706be31443848be71032402c4f5864b0c9a08a41838d8f1d26217c81890cf8e9a315a865c6f519f9314686589e30ec626fc0148117094e26dc1af83dd0836203c046808b011e31444f58843060e109c1d5880d0e7e3e4477c4c51894e26dc05780ad011a022c0478ef91f221cfc3f38c51139d432e4df84a7136e0d7c861c3dd16cd3b8e05680a9050607e41404c4b85060a040fc821c894f26fc25389eb18961d8c1b18ee313c61ddc4f3808b011a023c4df87f11ca60f74407841b082e1d4c39a87370a1e42d43f9833f1386038415089091df2030446283a2a16b022c03490b5002e0a840b450b5811a01ac484816705453e8623484be9ec302bc05687530fcd3b8e38b86e318cb08848054c4b894e27ac5f3c9bf07ba0234407808b0836105c04788190fde1fcc3f8863b13ce270c72981170ea61834307850f02ce242415087370742) (ReplayFast.packedGroup 6 0x1cfc6858ef88ad700a44ed8cc111f6272c364825d13de333c08b80af015a02a4046808b011e01b41a38ef9160e123c2b584ab0d9e122c3b184f50fd21c6c39f86d8960f02bc05484f309da1c6c2368ee891f709744f78ccf13ce045c06389b30052276c4b580af015a027c046808b124a023c1a389cf1df233b46178b5b042230f4109820b0e7e26dc40687e907060e041d58763189a271c4df86d1092e24e476c81c711f5265e214842f05b20c2a484c787106e23461fc882488e31bc436140c7822e273c06389eb04ba27bc23889e31a761bc466780af015223444e589090d820d1c23684f50e3626dc6f689ba921309744f78ccf13ce20bc046808b011e1cfc61c880d0e360eac4db8ef9042232f2468c9cf018e27ac12e89ef105e34ec046808b011e30bc39f880d075642fa36ccded136d1a8611b86d2818f09744f780c706f2350c4e340c7811a022c04789cf0d421d8c77c80c70e7e1b62063c47113c61bbc01489db0da230bc3dd87bd0ada0b5c06346d98052276c23889e30bce034c37787630d9e123c368822104ba27bc08b809f124a1d347658857114640dc1d5880d103a206c41989c7039e047c09280e10db2167c2e083550aea1ee434589d3137e265c02546d98052276c2f380d308e2278c0e7811f003e1bbc36786d10f820b5c7dc869d1a6e08dc2a5849318651a864dd89cf0052276c2f380d3191600a44ed847113c6179c4e780d30d4209744f786ef022602bc054808d0116023c26286d91bda1b0469b846d138e13b441985f5104619c465a8e528db313144e7802913b611c42f3825d13de045c3d880af01521cfc3a089e70e6a30ac277871f04aa34dc4e38833215a2032350c9cf0052276c23889e30bce09744f781170dde0234045808f00da123c36986cf05c21dbc3b289e70ad61b6426284ab1df2031c39f873718f21cd2063c47113c600a44ed85e701a6007c4b5809f124a37b436182131d96031c42b81c50d411b6604789cb1f42337c617456b891e00a44ed808d0116023c4e984c30b5211a484d4471937609744f7856b0f2e273c23889cb02260dcc36c87191e9626da36cc029015e02a403686e1178612b42fa848b09e915ae23889cb04ba27bc05780a913ce15ac4db871916ba27ac38087410d820d1c484426384c613d22b5c47113961c24108825d13de02bc0568f730d8627ac39f878d0e2a1f9a266c833082511c601489db099a27ac2ba870708e209744f7856b138e350c41986d90f761d8c41283cf07fe2cba36cc08f011a022c12e89ef022e20cc77c8d430e7e1d0440689e71b863bea2b5c25d13de00a44ed84cd13d615d42f2808d0116023c0e7869f0d3a18ec2b5873f0e82279c3cb8737105a0f3c67389c3161642f44e7456b8052276c26689eb0aea073c2f2870706f21a7431d825d13de11c43dd8763105a0f3c597802913b613344f58575039e1794383869d0c7609744f787bb0ec620b41e7840919ce270a266c25d13de20bc26640db90f6036a266c25d13de1e3405780ad0fd21cfc61789ce88e309744f78221099a272c23886ed0e061b64371447184ba27bc46889bf06ce00a44ed84cd1396179411080af015a310c37586e3091e311c38b89b7044a08a402284d509a615ac2b78471160e048c0e78c7f138e1cfc41b87e8960f25ac04f892501ce038c5834c7f8052276c4b5809f124a07140e58f03160931e62888671216a183a623c4cd139600a44ed85e513d615d41108c430dd6123c267847d139d311682e8782988709744f784cd139600a44ed87630f1a1e5c4f589e70aea2c8e3a087ba91a32c8c047808d011609744f78ef911a23d2c4e74be798fe08da591c9b7044209744f78b23138e2de61ff8c249647023c046808b1df209744f788d1099a272c01489db0bca08840e78b2306aa03846d5811e964700a44ed83cf08123ae44e148d186ae0dec1bc89b7138e0ffc6c844cd844223444df802913b609744f785e7099a2c8c0708355079e10241ff89c319ce271a266c25d13de13344f580af01522de2468c8d104ba27bc11084cd13d603ac4e984b30dce1bac37687190ec61e5c4db89e70e823652468c36711a12de6375879713ce0d1c6778c869647123c25985ad13a5242623684f491a309744f78221099a27ac3648f9f067e0f3c4e788d10e0224244e984b30dce1bac38c87630f2e26dc4f3825715eb1d043de490983e200a44ed85db12d6027c4928cd504b219246a080c71716083c11c48d184ba27bc26689eb0052276c2f3885b13ce1e5c41686eb0c76123c2598d8713a5216e3808cc2899b1e345bc425d811a022c0478ef904ba1bb437884cd13c626cc6218b2304ba13344d98af5137e1c044f5870713961bc44f18709136e1bb405780ad01520804657827d044231e407589d3178612cc3c2834709e50976047808d01163be412e88d1136d09763f989c304aa023c046808b1df2216c4d9837304ba271c05680ab078624244df8be7188a115441e89eb188e36ae06989ce99d7084c159832c988f311c4e74ce98ada1dcc3dd4c47811e02340458ef910b626cc1b983310426007c832802913b6179c12e896b013e249476588b5188e031c184856d0ee61f02623cd570eea36bc3de87c10d16400a622c08f011a022c77c837320ca045c01489db04ba271c4b580ad0152027c49283cf0872))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1854306818702d134be05f81689a3300a44138c39104533be5488ced8e0611f42eb8d5299cf1bcc3778a9499cb034c4fb4cdf805200447cb4cdd94823f2c51e4ccf8d9e1bd43778a26998b154c2948590998709041a64cc183d607b40c48cbd809a04fa657c029053e368a645c40f18f131fe33c8c7b8f3a208a63cc79f1049314e17b87a8989b19e468e4c47893e3512621c4f109e614c42454c3983722c9a61bc04d050530d6026828098670bd41de4bc1821616ea1dec02907792e7e014867b1c6a004c0088ff1007e00f41aa436f86de3d2a5cac36121992d5e1ad8b6c8f4f1d247e247a58f4a026c3d34b2f9caa3922585c703195501be012806e925b00944964b078dfe33f24f7c0391f8527ae0518f0e93cf256c73d49e38b96314a4efc36916ad276e3828f5493a7175c73849cf8dea264a230c4611c8d272e2b28e1e938f1e448274955814e25524e1c0391f4526fe3cb86ea93770df480849b785da3b1a4d9c55b1f4125de05f8fa492d700a40098011002a2462493c0290026004400a8976924b2e542d948cd817e249a2d9c0290022005400989ae87cf00a45e043bd80263a521a3c04904c900a601489de84bb19142d4412787ce0cf208bc3590659031e0e38c7a815b031419840a988120d3204fc5cd187d023e081837f069d023600c816881171264267868b187d01b61ee8fda80d70adc159825e80d308845cf402984ba27bc09380c7136601b404f89bf0ffa33b41a38069020600a44e94069811a01ac1a78351103a10240544029824e09744f7806d018e26cc67683470052276c4e785d91002027c4df8117011a022c034808f01c203ec6968cd51ca618ec307860d02d2143c85a8fb28157173c69640a99d8e1cda04fc9bb04ba27bc0938833138e02b41e889c3079e20bc4f5809f136e0c1c1b1833500da2cbc06389b3015602a404582111ee6097c4ac833113ce088411683ab0186278c09c81430f2e1bac68c85b3022102b604f89b704ba27bc0938833138e0d8c03680c7136602ac054808d0116023c77c8211067e34e4198409f937609744f781271066271c0568221013e0d8c03680c7136602ac054834101c2050409c834701861c9458389ce815b027c4e1806d015a02a4046808b011e09e410083bd079e3be44c388cd12b10ef605480ad00da09e4100825d13de049c41989c706c6031c4d980ab067e038409c80c3066226ea04fc25d13de049c41989c706c601b405680a91a5e0cf411082790402313c4dd406d84ba27bc0938833138e031c4d9802913b602ac054808d0116023c1ab806d1386027c4df83d1067e03841de89b71df20eb4620832f039a030c09d89cf186630dc4e543bd84aa0e1204fc0c713660234045808f07023be44d589b680db0d5c597825d13de049c41989c7105e27ac06389b30052276c4b5809f011a022c492808f00da26fc1c084091df226dc10883071ee6097c4f3822106aa038408189d30b9e273c66a8d5b0b5a18ec32480cd105a1e5c4f1811b044e3f0a036c06d137502be82a83bc80db0cd41c68357165e09744f781271066271c41789eb015e02a41c28255139e3a6c61a8c37139601b438c89e318722c2c3608b0708da1d9461ecbbf09d930e612e89ef024e20cc4e38b2f1d3620bc4f580c7136625ac05580a9013e24943a0874b0e9a2c1c4308c570186033409d80e106823edc119876f109a098e24e86ce80db02bc054806d04c530de01489db0bb2049c12e89ef105e27ac59780c7013e249423e857509ae30bc75d8046986b09744f781271066271c59783571d3600a44ed85d9066a0e1412a882f13d6031c04f8925068e1c945838b0b0e961d3459e8857008e30cc5ee89ca986709744f781271066271c01489db1f1a33125aec2a10e6d2cbe12e8c3713dd049e12e89ef186e049a36cc0e1171d15ae0818350824f0234045808f022e1b644e58ef9024e26dc10889cf0ad62cbc4df8959075631c44064b2f818e26cc12e89ef06fe30d22b5c08f011a022c77c856b13d609744f78c3d0422031c4d989c7165e0c1c4d589bf04be270c110840906aa209c070810319b9049e06389b3024e0e0c1c089bf139e2cbe12e89ef011e02340458ef9187a00a44ed856b13d6271c08b896b013e01ac03489250bb23a6c597880d07560f344ac832f071a084c0668b0b125a1d043a58c570b3a18644384b2f9d3601ac036873f0ec21c94585832f075a2c1a585c02913b617644b5809f124a03345858efd0b392c2e2cd86c0960f3a6c01489db0bb2097404f89251c56167c311861907332194433412784ba27bc047808d01163be461e81170732049c58349d7847a0d32093c25d13de030c047808d01163be406389b30052276c4e78ced0bb217bc09389d306a2167c11082450c32278c4eb8d76960f030c047808d01163be405680a900d20cc4100828304f21c6412988fb802e037a1ccc08f011a022c77c802913b6045c06389b3015602a46e7814301c2170c2f789d304b216ac696863b0c92394c1cc90b702210e6612e89ef187a00a44ed856b13d6045c61a8823104e271c3b183cf07323a4c3de84d119c91b6601489db0bc615ac4f58575018e027c046808b124a023c4e78ef908fa135c617874d16b6084402388571d0e16722b5c25d13de02bc056808d0116023c2b589e316ba1e3438b87e9136e) (ReplayFast.packedGroup 6 0x6c28582a4a15b00a4283807b0c5e05643074149967a2124065814901712e1638c8b849e8704241aa4dab8f4620b2697c6b70d7217ac2c74c17836634ba5a8c7ef148507b60f68b510252290c3f88a370a1a3ba25a8c1ed0252290c5a88c170ac61cd47744c1796a204a45218c17146a42b45208dab0ec61d9c39a8a3e9b573d0c51b812914860f3c40c8dab0c8e18b451c50ad96a207b40948a430fde3f8c51f4c179e8628dc5a881ed013204a4521866f182e18541cf873b1dd12d460948a4316a200a440381291486184c3f987ef145a28fc0af8b1c9b5704a452183cf10321fc431d8daa96a31fc451b41ed83da28c45198a3b20d242d439f90ad146604a452186170c322d4451b50ada15a42d651981ed146230bc51d50ad9e8628dc51c812914861cfc3168b519b0e3be417b8b509b0f06f46c34b5185de2d427a1c1291ad31fc45214b7d8bba1c1c6b44b518e6e3ba20f6cf43146a2df45a88a390252290c3f88a3705ee3be40f681b50c5a183a5becf43146a2d4451c812914861fc451b862d16fa1fbc51f873705de3be40f68d86a13720ec3f14b7d8252290c7748029101204a45218f43146a1fc451b8b51147218b458e87f3145a2df4841c15f074d2d460948a43079e1fc451b864710321fcc3f78763145a28fc80c8b7d0e6e1cf44048b51074d2df6177839f16fa3be280cc029100e2d247e1c2990e6d3d0e80c85eb14723f0c2f78f4313e53f0e014812914860f3c499897905a60bdc17982ef1d9e28f43f78a3f0e6e1cfc51d86f10d861d4c58e8a4102da1db440c87bd0f7619341588f289e8740642f58ef9037a06e42e084db091e12cc2708a3d1e861d8c36786f114753d0e7e18a390252290c1e787ef147e28ec4c18a410ea61f8c3f3883d05f63d0c5175019a1063be40de9018a10704a452182f705e60bbc7678a3d0fde28fc39b812914860f3c3f78a3f14761d4c520876d13062064247863b0b6d41563788a3ca03306e42dd50118eee28fa61ac71b18693f0e1bc8367145e0ff45154f6186ce28aa6c3c1b50c1d07b60de8d86828f210483f41298252051c33a8a3703da0d0e3fa8a3e83db04a40a38679146a19d451b866b1bb628e42ae85610a7e026c410863b079e26e449989790e7a1cd44d1873f03da387c37586ed044207f44db840907f228ac1278a2f15ce1c5c38c8343148228c40798ca91e2e186c1828fa283db04a40a38675146e07b45158409188d07b609481470cf228d433a8a370cd6376c29f863b079e07b457383f9188f1fe451641ed947a26e44998979188e16a20a3c129037a3be41778821028e28fc39e87370a5e1cfc8278a2b081628b47878ae707ce0f3c4dc893312f228cc51d8f6103da1bac51e86c10ff211dc51b86710cc228d46ed8fa1971235120f6c63b091e11a428886710cc228d46ed85a8828f04a40de9018825328cc51d8fc3147a1bc4094904f14563c3c5178ae71f4207b451f8823106220bc51c8a41028e33743a08fab8ada1eea7d0c129209e28ac573901103db3f0c51e8a3b0de204a48278a2b14660f3c4dc893312f21d8c17b86cf1df2123c0dc90830b8228d45c48c4682533f0c51d8a330a7e2dc482a8a2f2136208c3fe8fab028e1cd42ad8128828f290451e89b9126625e451f8cdd028d04a6014809b013241547d5833508262dc4519909b104620c451c8fa10ffe20043fe8a3b0e6a1cdc58d8cc518561404285839f05320a8451b807b123a18642ce859f08fa030c5188195018207b4094812d09d93eae84d88230ffe28ac2048a2d0fee28fc58d8faaa13741545178b71148214fc51d8fc3147a28cc4dc893312f21d8c3ce8a3f028e28ac2049016a107170c2e485b71469051e3a086f1160e321c23f847d08ee1b0c3de884f0d9e0ac417f8215112e227446a885f1666219425180f3028e417606580b8a0ab20cc1fc8823145a1e747e5c7f7147d3f0e7e18a2f1066100c20088230f423be27e1cfc31f960bdc3cb8ef9147e103480b504f8822103c77c4fcb9f86404451f88230ffe3f2c80ccef90816405e3fb8a2ca023208c3ff87fd0e6e0bbc77c8fcb836a10343078fab14593f0e51d8d59148228cc1e7809b0f42208c3fe883114723e847e58a3f0e6a1cdc6da855b146e1b84375861903fa167423e8a310e32093c2048fc314593f2e5198a3b0e0214fc20d89b9126625e442d8c630e8228c425886e10dd61c641108e3f141e0c1c5fd8d8f040a10b43b581c71db13f0e6da8fab8ff228da7d2c22d046608522b8c57108f6133a7d1cc572032217a7d0ca390b86179c6ed85e30b7627cc2db8a31020212bc77c4f8d809a17d27b9c79310453d8637686f11c3e28f27acc71b0fd93d5602684ec99a7334c1aa431186221fa2787c40308023be2781c31d08b13bfe1e18efd8fe628b2774c7ef147d3b1e0de86b89d77420c4064e9580521f943f1831d0b1230745cd880c9d17041c0484e7b8aa63bfa07cc0f9012139c60dd81bd069d392615e83209c8f09046124e1f837a1b8c3708dc38ac20f9a6d5c60d146d36560fc9017043d2d46014816702be059428685070a1e3be403d891d053a2d4439b82f71c4e0b2c1d04b518052143c283815f02ce01ec5a880929b0f197c77c4d778eee432a379c4990de61b3a6a9c52d0a25350e2e2863d0d2d34ee5348211142534e60dc84129a6f)) (q (ReplayFast.packedGroup 6 0x21043f4519ba3362a9a8e7d1cf23bb06f40da8610a39f005c8e751db8822103c00951d9830605a28ebc13f0282062406f5175958a29ac53f9175147947563b28b06a3a72a945208c491415474627284d90b6d17462e880991856005c00d848b00ee473e0b48612a39b084451251c5959e1ddc56645d18ba2006c23686ed091630ac24480790e2a1c6c8e251c3a386290a8e2d0610c2618341cf863b0cea47148e5c21f03fd47263628ad2a38b0f3c11081ed238647148e48ca5159d472640c8777238f342451251c59446342456651c39452342456951bba3762ab28e0cac50c8e2aba8dfcadf1566191c56451bd95ae126454a51b9944e2b447c88a408ba3174400d846d091630ac244807709ca139c8dc51bb8c8e2b0a8dcd061002e1834309866f0cbe0e6c57191b7101a037c0f68843087e10e420d81431e03312478051b7953e2a8c6438aa4a36b410450c51b3955a2acc6438ab09e033c048d8ca09190e28122e8c01b0cea46c22e5d1b30b9627f42e88a9c8b9717142e58a02a3672aac54c85db13fd46c630684ff091546be53b8a8314e629fc6fc8a80a35b28f451a8a41147e37e451851ab948228fc6438a3aa3530f1c03d51a786ae0d741a88ff0a34b2c2419e51a380f646862838e20a33f06cc05f8110a33b1bc4368519b8bb21724565865d156946661f183e51609465e115877b0da146563348665229f004c8a74f8f90823e3a8c9c5310a6e1af28c8c313231f0fec22b518d863e1c5c140507b96920f24319862d13160fcc0b2845108aa0dfc0f44b83845a1b442a6907b06820cf443484a303462e0a5cbc58b172d462e33c867b1fe1041e08385c0a3131e5c5e151698b6e16ec25d810119bd236e0e681cf11b5231e42b804687e3231c1f84e6f86ee39ba899c4b32265459e61584eea29319ec33c83bca27703ec1c54f43836e0ea408e82c105491b7e36f86791e86207c40d8b9f225309341aa91670b6a38927a1c6df0cf219ec7a18825081e16ca7a7c9ab122d3d0e36f86790f4620845cf46df8dbe44a4411878d1e9d1b7e00b91490dbe103c208913c8dbf452441686df1e8544a6894882d22d236348b585c0a253103c208881d227644f42d980952252461e1a586ea9e9f2f1c603882722f638fc1e78409081e104482790cb2276004449389151e9e00728c2c16512d5460e081918186fe0d4a8bfc7951d8545f61208354a2f7103c2088014a2f309041a9516f870245ba879c71921e545de335902ea253005425a9128a2eb3ae450351738bc231f2082c411020a0d52879c7a121e545c61228b84a2df10448b6c0ff06a545ae25c8040a2d3042c8965167928a0d547a1912d22ba00f28b2c5e10bba27ea4a2c4111289458e25d8d85080a101c2d9516182160ff41aa515f970221828aec4b90dd5456e1be8c08a2b30fcc1d14f1f9e3e20328aac24506fa1c5c8aa5157973620328aacc391861454e6248a0ca2a30ba43f4514f802200544b6514d8aca06f417b8012a29740541808264a29304242e051478f361e6466f51458f1e1e4466f5143913621828a0c67b02161b7c2e0513f8a1e433289ec4b909760044020513b8496004c3d08446a2730054008801312fd0c96140827f058a0c9289bc79d105944d61628322a2671c643725131849a44be207834ca25b1e843d18cdea257014c2f9813ea25338d42e04cb58bb232d2856c6632159449e2d48aaca24b0b9c191512386fe2f32890c7171fd51f563ef87d505a1447e307860d02be4476283807a916f0f1445b511b9062366288cd11913f20d8c4fa511986f20d9c523511794120de45404fb58d7a3ed435951158fee1fd45325113860e3d12888c29d0025443e21a88210d7144363f78ab08fbb1f7435b43c187820efc03d510b878e0f1403d51098fea2ac2883c3f3069942ce15d90b2a02b0adc80a510586be08948055103873e42f2880c7890f16004287fc7350e760bc43c48eeea0fb41f451086ff159941f63788709144500a6014907ca0b300a482c4c2180523082005c02900153e5e0148f969d6700a47594e238052388a718c0291c6138860148e20802700a400940118052004200ac029002938d60148e349b0b00a46c24c1d805230726d1c0291b4509a60148268983f00a460f4bb980522ee25cdc02917352d260148b48969700a45a5404f8052013a028c02900a12c9e0148b2680f700a403d4b4d80522d3258ec02916392d560148b54a1fb00a41d083a30532057c03d50fb865a0cc436281790a46218287cc6f104261b0c87bc2bb065943d638a878f21e712c437250f180520ef400880150026010437250ef8de21b0266dc38119b534fe2e98d3ea1db0b2c10e50eb870239b2874c36b1f35439e4ef8b3ca1cb20946198354a1c72b7c1ee8a829a73199c6cc882305ee104c69c81af0b7e137435d50e18052199c6cc8823081a2c9c2db50df80522c7439b50dd8b6e17042f7810ca1b700a403d8b490a061832490c029078e0f141cd807b1692141c30847c78f8e2482777c029002a3bba61cc02906a21b9c61c86e2a1b3157c86bc615171e183486ac187182d04760de811ca1a7006400b848b00f20872868c3dd1031433639d873505e20a8a7a0c3051e81432e01480130022005448950c9971243161e890bf86c6351285ec2ef054542ee2ad84690a2142de317860ea16b) (ReplayFast.packedGroup 6 0x12245e8807709ca139c38c900d182e07ac09d8e3f23562b8c8e99297153e31245025297990e2a8c7a58a24a52b1cd4178873aa5270d741b989f4a5231fcc5345285a50a01ea947d28b0eda4a363f98a6ea5171fcc53552899836122c615807700f2184c708801721994a1e04b87ad24d54a163cf928385261cda940c163012149fe7cb8af184820d341aa838115e149f63d182430dd549ee416860d0abe217293cc7f30fbd49de38d8488a4eb0f742145205983648142458c2b00ee18343098f110e6a4404708527394ba0f745225271a2221cda937c2970e7549ae0ac816324d601ea936c1b302c60d540fe8090a2770d541a6913b007902f630680bd0c2549ae7518090a40b48148ff40bd836e02f292ec49f0b51493e615860ca48327fc2e989faa47b09341aa4f9780223e5c1de8354a40b023460d906f22fe30ac33b867524093c0600881688fa30f4453e45d18ba21db43b38ad48ba32b5c3bb8ada811b174492e808d08ce1cec8f08aff073e18540de923c811b023429b848d09ca47d43e8925d08ca119c2e8861708da4904927926b0f4a3c04933926d07ea00543378566a4db2d241e2841705de16dc30383a69e0310147809266a4d7497c9335269990e2a8a927d24f24cf46dc8ee91b2a49f493c2db5265881619d400a526194a60d7451d47d1a4ba119c2e8808d16921f443eac2990e751f462e8808d16920f143168537091a1c6c27291f524ba1194233801b0c2e11b492087d507ea490c00a8565043618541cf87d08fab0f1493286ed0faa4984571859d1b511f5617782e905a208048e486c523cd1f463ea82d122a21f442b38014a4cb102c20680150cea1e4c2b35241837a4902931c9770b7d49867808417037206f42df4f01880e16dc33780131e01497e33885b6a4bb306c046525ba3c20a6439b873b0a1a1eb292ad255227149660dc8cdea4af0a641685255a3ba25ea929c6050e6a15943d64915923224544b9925186ca2d9a91dc0190a1e48ea317c62f00f5493e0de866f07ce005417b86ea9d333a6453052478132491a926cae304461674530524b83fe024a924c5e10b9227fa91ec565002917462e8808d247a181491981bd1836006c4e580149c17382c534523da47a02328a8c2f722a1491e04d8418a48b16fc60b8614a48302640da885d0c291746046846d1856306c00c85d10c2a1bb492091fea4870c749015241837a18b45a486170ce219d400a82ef05d2202c168820115c61b1491fc59d153d48f660d8c2b003248ee2e88614a3bb17242ce45d1830e06d40b4408d8ba20234615873b073e184a2e8c08d0ba2477291cc7f3229d48de91a87f3065e28b291ac32f1485477661591dd246648d44e5860ca46b30ac902523385ee1cd290ccb7b24321832918c0110aba4272917d14f245b1fcc865522b8ba6172454345c78b8e2a9a76ecedd148548a6535876d14dd3eb65268fad1435489e3f98a628b8f2a5c2e38ab497db2a5c55a8c3f15b124ae5f6892aa44b298c6f389f6a447088c5385221875a40da90ec7ef1501486e04d8412a43321742338094a42734ec5165011a02228f2905ca5b06ba290a780c66f002a004470d4e0b945a34ec3624af1817e043a3efca6d14d2321c53744e389c614c42c6408d811a30ac30691eb103e2bc48ee85d108da1f7c8db921308360fcc905883f087e07b430981671bd2382c00a866f233e2b8c780813d09ca17ca705c4891c16139470d52138c1a47ac40f91dd1086197c90947df811a30ac30691eb103e18ec57891dd0ba220f43e687df1076105c90c845b002a184c337839f0736057c6f481eb03da486c242871b00f6086c168521b8f6247cc1e7846d0dda12342f985152436487490fc84b0fde2a4c56a809f156148765718967150a2ad456c8a9706da47bc6c4521b8dda1c5c3758053069604ec8e18e3f0fde28945518acf1e973d2c504521998561224272861302ce485e70d8e0aa3d747ac406521580220072909c015002247b64a88917190e0072578c08d185647748f985d1079e11b404d82f705e60fd420584050c2618340b3839b0c76024c22d880d1bd207b43758af1242247a442191ed236e1c7435186a9233e139c3f7813b1562295c7eb8a08a42318ec8f9846d0dda1ec441d8685240e03844a985bd0b861394246851523df3e4c90691ef10321fbc8e28aa315021b04109920f9d3639f2906c03515a62a9c56e8acb150a1b143d38fd30416315c59980b30b412bc65738af0a40f481c3f7833f14ad481e19f8a5a811b023490391fea41710e4218880ca41320f490184331019481e61591dd163248163098bd1802a00445e8848aa40720f43f4408d9856184c306808d23fd48060c28c16a3ff47648fec7f323f71fbc53651d99e6229c2046c0970802207c4068d7d030a023424540bd817a47628fcca930bba2a8a8fbc489091a00645e851f589c614c424651f389b2119424451f1860e29f28e7c29b03fd472e205840d002517468e785d1003611b42458c2b091201e430681bd00260f9c8e581bd0026102c14d83e70c7641841e786ed03fe080410f871b23d247be36291c5103147b632e861310860e6c40651eb8736184a8f4cad315ba321c56f51cb85361c648e551e78fde2b3a8f2ca4b16ce28628f1ca61206e27da8f0c2f705de1cda8e7c01b091630ac03b91cea3bf))) (q (q (ReplayFast.packedGroup 6 0x234236807b091a0aac1e284c5101a0e8414880150a7e1594337865f15c647bc8db9267108647a411e86c90e321bac12791b3253a300c66a80e10b52448c25292a51d0e235a11ec71f0dda08f494c91b319ae42c28f7c7150b8f1ec411d84670db63c4422d808d08da1bb496f8515090a1c8490683ab0786487c00a85c70d0a47bc8be90eb01c2381497d9306a3df18ec57491ef13da259c4d68add154e2b4c5218a85159647248cd8fd30f4e082c4308f81065d47be57487ef147e257c54091f914ae0f748f792068b8f18ec32e91c70fde171a90fc63b0cde197c90f8a9715b2022c565520d84764b7c242851500f2119c36d8613028a3c4400d808d101a0e84152809b10761a1441e8721241a42c487580e11c0a4bec5538a43150a2b2c63e8a0ca5f71fbc908ca3f15462a045638c7d1411483641d883d0c76116c23686ed15d248443f789ed12ce26b45538ad314862a1456591c9233648347e987a704162184640884ca42320f451f8add1502295c1ee9210a5bf08ec23386db091311b4376848d0e361222960d27d0e4549ee1d582d0a4ef0a4496052699fae27e290cc24105f1474e2ee8a8ca38f2a4c56a8ab123f230fa7f6c2911fda0b42747c0150642246e2ab85650fd11b6e7889079252a00522e3c5c717d914ae3a092de847708ec869852b0db63a3c11d92fb20f2246c97287351036203248dc08d21a6246c97d4e8f9d1e434c11d852b89b214ac8854e8f84762034245852b1c11246e30583a289b3184c1ce873a847708ec93b84d890bb30fc55a44d990ba11b43768489a3861fbc56791c7147d08ee36d871f10ba434c244808d08da1bb448d863b1d1e3c4411d880d0742367c4c391cf0cde197c57191e91086309494c823d8ba246cc40c85ab0fde0cec3688ad48477434c04686db0912217448d8e8f0c26057c00b871d1e22037c1e1839d0756136427384e50f4a1c7c23691d303d608f48f6866f0b7a004c4bb823b1b4209cc8e751ed95c646c211ec23d069a09cc0ff51d3802e037c32f865d002649fc11d919f05f209d48eb924903ce46c242ed1d321a621740b28489011a47b433a917f002547b6046927aa3a7434c42e815f02ca122400b86db011a11b438f871d09ca139c26c925f123619d4330801305360e841d5903f03d6037c571927f2363467c8d5813b23a649a481b91b092374c1414a83c50741122686992191d1e42744a8930121a6023490c8e8f213a47b4309815f012a00ec01e8f110c7619c4330897f105e203487283c3091225ec06f89731fae07ac272891aa3db4864747909d23d94c1e5218aa7206e2832982c60d0c1e14ac0af807aa607295c1ee8a80a6031fbc4b652fd807a00fc1ab835d06a625ca36dd0d3011a1b6c6da8f6b25fa0a8400992ff82ca0ea297ed0d30dda4bf438c8488a5fb11b448e8c2b21394bee306852b09151b6e36d871509114be65678a3f144a295c1088958a5ef15842b286eaa3db11b48f646dba1a60234236848b091230ac8f9807700f213942738719213a3c4430680df043e1b6c8f692f5236e197c2b286eb196e367c1d583c303d60e140a191ab25ee40dc50452f78fde47a297ad1cf0492004a36dc67523da473c36d89aea5e70a540ff52f194b241045084fed84ce0be248ec91d1fda245a977d04112a1438e8718a58a5db29fc1ee8a54923704ec48d52eb85420ea2713c013239e389c17387e8a5d3004c12391ce9aef2abc50d8ab11aee2932973caa114322a8c6bb8a4aa39f473c00952758fde2a0493a8a56a5cb1cd494a87aca5c717742d052e1849a0d3296fd1bd15654b765078cfd1455345e94a90791a2d4b6e5668a2314fe26ac51e52d9864e0b4296bca7f07a2295296ac7f715454b4e53a91dd14ed022e55385d9156a022c8ee52d18fe6299a967c1a31609490692085e90baa2a22966c3bd19be0d4a965c65d0c194b2605f803c9d6f3adc53852c787ba2972962c7f314c14b0e0ca807aa0f3143483c52c1861e0b4295fd11124954af601e803f001941de2869076a577299c3238a62a573290c1b68a849d4b3a9454152b78d161f02900c65d0c1e48042df528781324a1c339860ea56b4acc33192870c1d4ace286865f0c19492e39b8c3324961eb2958ca6f255f1fdc56d485d8c1e184c33a885ca55b2ac46688a08a5571fdc53152a994ce1fdc5634b21943e2b245908a7aa54f1f0415a87baa54b2a7451c8c49140549269248a990baa27f2942c01102ba4a12951cb1f123d439e8738b0490ef061443b52a184d6113a94fcaa115322a7404f8a86854701d40ae809305454a7672a89d8a52f114422a83831b81478e8f18a2ca287450c10a528995060f4452c5205a40a292a93cc5a102f616728f8d1f1144126be2d98e25135d434e60d90d301323c4442e85070915493e91287f3156a2a9c52d8fd7141948969128a44a1a7493c86940bb817600f2927cc1b18564a24306520587a229d2869cc1b249e434c33091fea1a7306c9279205011a49e438e871f09ca139c2458c2b00ee184c05e91ff182e05a423686750ce23c048698ae3253a20cc189882505ea09e41c187df252e46aa94ecae303d64a6e8d5813b0fbe4a5e8e9929724d349a454f529798921fdc5045279a40a11b494b927923d14a665298a57190e296294bcc1b249e481433a867110ba184c05e846d0916) (ReplayFast.packedGroup 6 0xe9c0b28eee841f1bb499e93330c764ca439287b1041e273454e864b0c9a2c1447f8223146646dc5308f911de24cac29182ab0e9d34160e785e71e7e1a7c28d90ee841f1bb499886ed267a4ccc31d9329098a3414155820f1de211dc9a186470c9619346a08b8109464cea9a1c2232656299a682c63b26521bb42628d051f631fcc7d85341916e2d2299ac755011a4cd299fc5790d3d341699e93331722191c325864d263e34146a0533d84561dfc368533b90221b3a99cc5250d814cde14c807aa66b1d54283862b0a794cce01c80370da54cc64dc83711ed94cbe31d920f0e424ca4996822314d14cb63a9932b05320f1459890ab122e37742438d23074e06d4009532b9692447a994c7530c5a20ec2c5880d21a61acc0c585f10c1e18340d585071736079a993c5070a794c960a98c809a0b2e0411344898dda11b46828488a6472cf40578e9f16094c8685989cea63f193476c4227800e089c25186d2a63b178408f531b9d0e4c660e6869e8a93152427c4b97908207945cb520f8f621bb43f789e5134a257c5678ad5147e28947c882110e7e1b142918aa302362a0441e88fd05563a145a48a6d1f030f0c40648fd86e21d3c480886501aa0cc208dc21106e21b147c8852302363e043be88fd07c242cc90748fd86e2217c47e90f90e9d3e0610883710d8a11dc7c88f3d13be43ec7c08330a62f03541dc8332a62b17c4989c1ab262306040f3530f8b1617ac359530d80ce3e644698480a2cb288467e8a528bd345944fe85e9150d4c2e52f85dd14c14c266c383e6a60f29645088e6f148d4c163f78a2514ae33f456a45b98cba17ac2dc530181f600f283bd07709c3170427085baa0ef0424085803d257e143483b8d36a5f70c243e052f394620d7452452df94660d7452552a582ba183a951c37106f627ca94dc3c122b14a6639883a6a4f711ac0495277a4622dea92acff112d64944777524d8cea3dca922c3a30c0e41ba90fc7930fd148361d482f902ca004a903c7ef15a947de287846b0e6a158c97251f5a0c20a840ff850d0e6e0bd43d651d3895611aa8d8c60f0c1a057c281807aa3030b748c043bf877e367c979518180160e8a869c6b909d21ada589cb13012943360098015002244e42e9891e9fdb0a647f1c62f223d366e8f08d9a8c5f18ac3174d23a3c2348a6b3c9b30b81348e3c58cae8a13005466f8d22890f14347f1448587e6460211dc3f504751196101822703ed0c462848014843712142ec91d2811b1224188821b0a6e185c046846d08ca37c4837848d23a2499a233c01502ca1852232c489043614dc24687190c5a121c86984650c660c442338615182e00640b48ba32361121e10d8b4909120c4429b861708da121c615848d0faa139438a85b724cd2c361128eaa8acf16dc2f68d668913086c188808d161a30ac10d853709160c4430a86330032123427284870c2e11b4244924502d202642b392e524cd159e615821b0a6e0c4431984890c5a121c24684e5248a185c246871b21991226615821b0a6e122c1888615169247d4243808d078a1f540b284890e3e1e942b38015061a3fb2244cc2b043614dc5a487d50911139e3f784e69b7736ec54c4e159c2a3ada8f6ca9d0aea2a1a5a9cb531561419e00992549e971ab422a438988aa11440f2838896a747745514affa54644e2273c64715610e961e083a48623139c1888671011a086c3038b4915fe3d2a188c21b0622139c30b846d24cd2bfe70891ff09c70f145a943118622086c5a484e70c0e023457f4311843618b45a48f4b0cea19dc41784e3002a1e541884aff85ba47fa273cf4b0036006410d86050c7614dc0468aff166241dc94a8bd11c22005433b81bb0362419c27392e5091a1c648d8c617219b11b492644e7a19a01d43c2848d01be1394273871b027609441aa924ea0cf0a645a44f4b9836086a708c66f0ce60052639c5650f552f4632f86630029206e1d082e508a11f765128a3f1e962a8a3e8c3c124ee01ea11dc31708a9086e11d8467043618322e3c7dd0d69086e11d846508ce0064046846d0436184c78886db017a38445968181101a47dc27284e70b8e47fc33a86710cc220cc40d8bd10fa21bac12691ed23561f7c1d68a7d1502321c54147d195c61c7c93f919f2535171e41791fe890b2a1c2f18a9c84df292c63989fc847b1f44534421b8476119c309815f0032037c36d8f1108ca006c046846d047a19d43388661002a45fc13787a3201a49f43758fc70e46086c17682e7049a1394273848523da49ec03d426fa2fe1c7438f848500f60f14186880d10363fb211ec23b08ce184c36d8f1108ca006c046846d047a01e424285c70e3a419c1d583c3241a09ba702c7410ece2c2a137c15f1f8e18ec391871d0032037c137866f002a090c3758763236248f487580e11c0a4bec8f451b1a3d2481c94c426f8e461c743428ae30be64bdc122826f23614836046823b0036119423386db047a01e430984850b8e1c7483383c308da18ec3918f110cbe197400a824323d22bc437592990ec6481e3f791efa1a22a02833c3a1054a3a3e17682f10dd5171e11d823d00f2119c8fa86db1e22119400d808d0b8e1c5c8338e8f0f221bac17388010fd13a3e1e188011d1d46de51982111431419e40687cd20ce1baa11ec23b08ce184c0af86db1e2218ec232845b0036)) (q (ReplayFast.packedGroup 6 0x332c54b871b1452470c108919708ee490498b8c57167a00bc46a8b3311d2474c3248226a4831de4367854b267509a63a9826926962d24920860902ce49bc4b6529f94864ae4834832d152e084438d8a2884d32dec039896d054237741d381b502be09a49aa524185320e9a2fbc62d221620242c4808d22a214f430583a905e20b943f445c78b8e17da74bc1bd1d2d468e406934517711f5e316880d0fae468c5dc5209a106057c8fcc2ef0745468e3169358a3430a441d051018ea6121c880880d0c263c4426c929507963c02880c7530a0e455a3e7c75f079220322fbd3350ea601ec40681850c1d171e3af880d078a01d43078c17058201cc99484870e6e12fc3e7878b0b821ae43598f0103b617da1cdc0151f5d046e2e3811b0736479c38d86ed0f6218ec5e887ef1722279455191f9238e32fc617865d057244021cdc5c723ce171c1cd91fea2032b1c4e9874f1996240431288648737046c38d85c723421c6c3d886ed17a20e6c3f791009f2711f47c95101972227945638aa3197e30bc15c91010c4a188c73e439b90764d145dc860f101a05941d583c322160e6c2c486b90d6607040f3812d21622ba493a51a18c2e18b48f3821b0fde2a4c6658aa2a2032f443f790691545343e42b935297a31fbc54945c78b8e046c9208d0f25221d4c0468e1117a201dc03c93270f9e468a708cb490c0a1f52687c71b265a343c548928b12b6278439287b10dda4db45628aa113a64da2687c7250e3609543d88d0f0fe624ec4e0930b14be4dac5304d0f8dda4cb43a9808d26da086c999929d23424a7c33993551a1e48243c591011c2225ea687c0770a0e343c84e897aa4131cd4287897b24620a7c88590aaa3434db47d886ed17221d4c39287b11c8a4da48d08819079e48243e6880d09b2141c8d45209a35222dc03b91a2a3431d8c3be877f241201dc8d052098ea61ec48d48735037a143428793550b1a48249b15369a0d230bc5ad862526d14d8e0de8a3126c6247c53990f91d3648c459e8405116a2c14524830b18bd4db63a9883b266a4d26885880ca65b1d4c30b8b490c0a1f549b652418b8e046c99686ed0e361c943d88aeb04362e4494e87f31f624d2452f8a6108fa30bc65f89d324814d2638d9348a6df30fc48f536d8fe64d9e52f906914c1171e08d85c70c764cb69969290a19b0eb41b684268b8f18ec38d86ed26ce171c376871b26ce18ec8668aeb23814336376863b0e4a1c6c3d88b9115d643349b288111f622c7c54c847d197e30bc7229241a4f24da2866ca890c8e2a32575c7530e3618b441d9335101a121c9a4860f030a01ec1608b4d0f9e1e2c35c81ab1e01171e2e1924115d618b441d93350b8e1acc0f081db0f9e160c03d90cd0526437a9b3c63b26ce1c943d88b9126921fcc52f8a6113824dae23e8cbf20d230bc93c852526d30ae473e53498ea64d2c99583c506360a6414b9349215625ea9b3c5c3043618b49598073097e16da9b2c0a70142274424c84d4a6c728c41b692f314e64d861f983c121f94d7e24984628a8b15342a28b7ca66b162499a535d965608da9adc0950a254d6635c81810c1d4d56243935500254d5e2fc85b6a27f006c89f53558f1649c2687c50f08d6343c710429784320a5c1685353808e135a9a8c38303ca11629a7c50720c14d361058ed8a697143c2438d2308cd4d2616890ab0402086465f891ea68b057c307534396920c7483d533b9fa64cbe34b8b3d0a8223a48e9520f8c5a20ec2c586b9101a1acc0c585f10c1e05940f340d181a2047a65cc067167a23b465c504d8efa413265ccb050af232e28e9cb050af2071c34d4e098a1e474a497ca2d1f22284a107c0a3014a10b208dd20f0e4a1ec408d89e112b6288c5668aa1041e2b142ec8e45147a08441b88f91065a0aec47e420f8ea618b441d880d147a0eac67b411b841e483c39084c50f621bb43a9808d268e046c4ab89dd153e24bc56187f314d223fc5e8d10b0ea620343e690fd090e38246cd932d1b0e49c42879231122d23fe2ec86170b3a1a5c28d934311fd24be3a9808d268e18b441d858b26522034331865f17364cbc3c5910117a2004c48b411b8ea602349a386ed2676046c50c8a1f0bb21fcc7228a13141e24bc50a8b9b21fa121c6cd83f7214f0044777492f8bb226d44ba892f0ea61c943d88fd306da43e443289010e9e43bc361892d016203345b0832f0c2e0eac87e84871b36361c777411ba6761d4c04693470e4a13143d886ed0fe6046c4e6894714c228cc8db8d2906e229d45cd90fd079e0fcc5b38a4a9a533e441bb832d13be34a4778411b9f621d4c39287b10bb22e4472291850236429c30b88ff0d2e4d0e3be933d8a821b3a853c7b1268a2e4471f8a2f21f2084447e8f9091ff185c5a4859f0d321a5c15590a682374cf499985d91c8a2e443f9872506ee046c7e988ff079e4d0a9a3c7530a0e161c318853ca68b20f48ab5343945a46a687e88b723514cee3a986ed0c5a20ec2c59329101a4cd4331865f17364cbc3b1878b220230cc40c86d117a2004c77783cf045a44ec4b9532f8fd21cdc17282c7064132565c18c94a30b4a744e685d913b123fe3f9881926421df4991420fa41e1c8431d932f041e4a2c3a9932b05320f142438d9b230a0e9a107c63b041e23fc998c7f3142523fe3a9932b05320f1485584871b36) (ReplayFast.packedGroup 6 0x1db416382cb17223dbc6c989830442123c13c920107021fcc52e8a2d14c62914826849f07ba2d3c6b74f07817641dc0458f071a2e4a348d1c50722153c1e5aa928c817741dc04580bb1086203439f8b1d02da099c946928b18e3022c38e84c50e3e0954376876d0d8600948778f6f0f7a1eec9998d9313060ac416b851b1b92150422e8c5710c22cf445088d51666217c44d88b5046e128c077821506122d061ee8d6e84cf057c5a09082817741dc045871d0e3e468c1338c7101761cfc78391c3a5164536045871d0be21c7c02690fb8eda1bb43dd8569216d3c1e0f080750be2013488f865f0cc63c1a85bc6ed0eda122461e429d8282428466f840521f902ee63881e100ee17c402686ed011a20348fb92b3256a3c1c05d835707024a2c3b686cf0fe6123c52e8a4509da0f7486886a5067e089c2d38a62817705040a18cdf01ba02ec14e924a9e0f01dc90490fd19be2bec20b4c71963a02348fb92b31a2e141c03d92b524d60b4414c82932459099e045871f20ee468c38e85f1009a1bb4100898704ce09cc87d8075043a31c47834e7386da39ca783c1e10286060c03a87370e7642dc2af87ad215a19748a68f07214143ee1008b1d1662345c83c90df0a0e1d8c3d6807b1b3647841558219069a024c57480b1174a3dbc3f9898114d628b45308a450d8643ec3628477109e21328d1c6ed15ae2a0c52084892346470c03b920f0e7e1b0c8778213251a078403a816d12c627a434485fb02be447c0ca865d01862acc55285c908fe2e0c2cf520fa3ee41e43f992b514de47d46cd9214a3872c7468b87f30a0e29bc03d829924d60b428d1ca410dda08044c38271189e1b0c537873f21562cc400e9083052e4d3c03d507781161c7438f86ed169218b415591c320ee0f14163928d241e0d5c1c08ba5251e468a907c04d241e09e2929ca7f06da28f2907d28d1e4a4a2a83bd1c3011618b45a4875b055618cc38e871f009a1bb48e9928d241e49ac14b82d120ee09e41ab8381174a468e7b787f3130229ac5338a5d14c2291436883dd109e434411a91a2a0ef022c8e98b490eb602348fb862d0e3a1c7c3768221007e0bb4129925320ee03ec85883cf0da2470440c526b8eb6248c18690df0e76157c3d6520f8eda4a2a8e9cb490eb618c492d91a8a387022c3168b490eb60aac319871f0dda261c13382730596437c39d87630abe18243d683a705a647841a68ae9174a4a343f98f6f130229ac5338a5d148a29841ee884f21a2468e5ea931ea1b7161499350858b2213b283dc7ef15b540ae62b8b3d10be23a43b885770f753d5e0448f2911764bea713cac50b9e2aba5f6c65d044d2e0e0338aeb91ea189a4e9c98704f1217615081fe8faf13742db45f786da27ca232c815067d09a635984dd044f17ac2db411b8fe627da045c6ed02362b4c045863b044e1c6c134831f107a2a9c8cd8bed0cba19bc339914f051229c45658a9712ce27b43d88c2f0e7e119428a8c8f0b1a2b743c5920288cb1fdc9b4428987860fd494b83a284d3046c54282270e362a5c12a808b0c762b4c56c89ad12ce27b43768aa7233611f41348acb197e30bc7e989d30572315c43088591486082c2d080cd01a64212134d19b0c76197442e422782362b4c56c89ad12ce27b43d886ed0e4228a42628227107a2a9c1448a42844f046c045872104d2488c08d8a8501161c841348acb14520ddc3768aa715a62b64244896713da1ec452191c304223e4429182270e4a119447e83cf2641089e51486ed06ee4ca41134465a68e46a2134c4c5145218ec5698ad90dda20ec32e865f0cc6162c5218ab5229e0dc48cd84651bda2a1439f831723be45445538c3319a609a2232c65f0cc6453c521883b0c5a37b44d5873f14e217dc406408b82362b4c045883d154e1f5c56585d908ca1c6c54b847d17062bac88091fe9c1b20f4406845903be2ee2575caa71596176430b8aea97072a9c41e83c32056468a232c11b01162a9c521883d15a62b644d6896713da1ec4376872114521314144c21106e237b4362873f08fe11dc1348b8314e239ac7ab88fd051211925c1c3c307e620341d08b49057a41ea134cad31452084456c86c508ee26b44b389ed04d11f5e045883d0c5a1f5c2e383c323fd2bae2ce8aa68f9b2b4c56c8ded145109a652d8b831c19022e08d8ad3011609a41d58a4319ee28a4376871b152e259c4f687b1154e47fc3928aeb1596474c311936884d3022c08d8ad922161d741e383c521b62d245bd896d269e023495c8a8515a62a9c9968acb078e0f1486d8b4916f625b4885875d10761624907800b0a7a2a5c0b284ff197e0804713408b82362a145698ad90dda4c5c5658269266a183c3068aa72572488c996871b0ea601cc2438507152e26cc406847d01161f342e0873724d6305c88882a2a66b046c569861723a54a7e62b8b3d10be23a40e3933ea3a72a9c5388a8514860eb494f4269a62e046c5658a8515b209a48e992b9265b290c3768ad315ba1e9c4d6896713da2a9c64785d9044e189462b93290e362a5c23e8cbf04161684066860d166613dc9af532994862b4c51491c30422401a113c5d915ba1bb45698c8f14861e9c4d6896713da1ec4113531790761f5a8e9c11b15ba2a145698ad9135a259c4f687b10dda185c5a4862d154e0aac56585d9191e290c95c822796c2)))) (q (q (q (ReplayFast.packedGroup 6 0x17ac406910b1ec52d66045871d0b46002c3eb8843101a0eac68b850715c3442c77e87f313ee29843d280d3246d1f5e0468e0921b619742f592b50c1e4c443eb86b492df27f42ec8a02923328e42f389f28f4b28b41b989f68d630a6485545a38c5a185c005808b23a6046c3f98efd14ce39fc53044e58fe6478a1e6c2ed03fa094a0c1c6c3125a03c4628400b81161c7c38e800b079a28f490380bb158a2b5c1c1841b02261bb42d185c309d213942f78aa123822abc2d586b101c21e9439f8759163a05b40ef8dcf0186060c2d089a113c21fcc3618a6b125a4a6c0788a548f4b4c9c5cd9079251643f46cd83f712d5168e05d8ac5070601342d191c1155e389c24485ab01c216a40a0848f03823042358c95b0c2e2d2455082ab11fd168e05d8383009a168c3ac8b1d0c66077c0a1814103062eac35845a381762b141c1804d011a38242d187a5017b0f0c5cd83cb0a0e184c05e8c17027d1e9668b90790a0e4a1c4b58d9b2515168e1c186170c622d245508b9b0632176414b891901fa2b8409f43cd8b460f343b6808b0e3e1c7400580bb0706013437687a517223dbc6c9898312fe08845ac8741158e2ac43238c51209a127c40c80e1169e0f3c0068a568f4b02ec02685ef0f4a1db420d82550dda2c0c2ec90fb0e9a2e447b78d93130642dc24785690b6e1f0431d82d706121a5c74388b48f4b2b1c3a090fa8b470f34045871f0e3a002c05d8383009a1bb42d185c309d213942f78d9304422d6439f87a5173618c499347a58dda25fc6c9822117221e944b74b598eda328c361496fa64e47dc83c880d0dda364c110898326661db47b78b910706106c12a8fb112de01ec0b681df16822d644c3911104f2065c0ac82fb0c1e1f043de863b0ada1d3440c82df1ead2d660ff873704e21eb417b844e9683087413c8313087a1eb48d48f0c92df1db41c1841b02260aac18c829704f2261c39b896f0f5a128447f864718a20b4c74392cf10311e961c1841b0226185c5a482ab0eb60c6414b8279130e2cc44b787a512ff033c96247a591fe1e924b7c97f2156489a47fc64718a240cc34c8173165d1e964b790ab25a1168e1e6808b0e3e1c7402685a30e7e43ea358c5910c26183c6158b588b47168c1e6808b0e3e1c7400580bb009a023468b8cc51d0613b22d1c3cd01161c7c38e800b01760e0c026863116921d6c18c8d93216e0884662859104f215644c38738879b022c38f871d001641ec1e68b9b005218c4283808d0a7a15ee2bd92e4879b258c4f480bb0dda0f342d185c30bde46fc55985ab0d9e127c25087f301c229bc3688221169e121452c45a3879a02ec5648383009a1bb42d18759163a077c0a181410306038455284890d9e31442478ab309da2eac2c845a38dda02342d18d17198a30f22d1c63116920c6436886cf0442123c13c84ed130e33142c885590e710f3605d8ac9148226a44b189e9098a1bb43b1877d0efe0f342e184e909ca17bc55291bf156623fc7228c510fe629bc2d1873f163a1b0c877816d042624b459e80ef1609168e99391f70e6e41e44c390fd1b3647d41fb9214879b1dfc3be876301762b245208383009a0f342d18b1d03be05040708aa518a22acc66d88131ade29622d1c6ed011a47dc68b873720f23314283898709da123c84386d3250e08848888279003a0c4c00843cd935227a4262861716922a943ad8ea30bb202341e680e118a22acc70480fd00390f3609f8141018607042d186990d3e11fc3268de081770e0c026862d107e07942f88bf121a63d7432f86632142464466f400b8016481c05d880901160f3442180bb0e3e1c74005804d0ba241ec8ce82210fe61ac43f785d1009a2b1c5518a6d0f4a17bc558864718a2206407083cf21624c0a3d2d10b1306123c04685d10f4a1bb485b8569198a15ec3e091eb213a184c306846b05f60e7490692168d6318c45a0910b0e8229b21e6c00b240e022c38e85f101761c7c005907b009a45343a090b70fe616148858a6c8177002c903800b243a022c38f86ed0e3a002c83d80bb10860f3439f85d1009a1ef417d86c30402364c110827907020d5c63880611dd21ac41dc817724e92d0630b8b4905563ba45a086b1a1f6467459485c30bde00dc01286b0879b41ec40686170c622d2415583cd13c2268453f8ac5147a2b54550836d0e8217645b08c8716523a6c49643cda0f6013477483cd168326144e2893f14ea29ec54085d910b63b9c2ce43cd8ba21bb48ce803717220f342e185ef0d631fbc5638aa31562191c49889351fa620641ef8f28879b43ec85b87410ad216442ab8ac7154634742ec8931156102ee00580bb240e1cfc045800b229a41ea05dc62d00162034903808b0e3e1c74005907b0be218b40268983216e123c35886a50c1e16dc6f4814302760e048cf400b81763c1c5a0800b0e7e2d54945808b0e3a1c7c3768d1f0eda013437690fb09d21ef46c991c31b89002e0458b411e0e02ec83b871d0e3e013483c8d17198a141c885928b23863c9490083cd031606140c7800b1b42373c0dd85ef0d09480616582c704f1470e3b6804d070242dc3f985ef14ba299c5228a630c8e43425a0cf0701762d0439f8b5523852d06045871d0be23c1c05d90770e3e0134376808d21b6442c9459201079a07840c7814302760e0407087f314ba28b45a08a44a403) (ReplayFast.packedGroup 6 0x2745658ad315b2022c56f871d0e3e1bb4542884301762b743a0876514864ae46438b29233a1eec23682010416084c11085690ada1ef468a82fb05fe123c2448aa68d4b228442f8c6d046d12264d6896713da131412a85d91db2346c506804d04f213b41c085ef14b631b455a40bb950a2b4c56c8adf135a27b43768a432572122405d873f163a099c59490ef02da29c41d69235154e09a6066892c8177290c5658ad312ce27b42628255017628342f38d1b154d02ee0268aa715be2b64521872515962b4c4d6896713da17ec2ec80bb101a0eac68b84f7198a141c8858a71246a3a7462780cd21f224b42bd820b0e96315c46f8b330392118c55a848f0bde13b205dca43135a27b430b91d316c229c474e8c4f125a167204ec00b15a62b640458adf135a259c4f6871d0e3e1bb42fd86890d4a02ec41f8a0d04d2290c55a83730baa2a9c0698cd9013a007c3eb8add0e821d9468a8b37117a1ef40be82d71f3627ba3ebc6890dda17ec570873f163a05b445e46a580162b4c56c808b15be1c7438f82550d4a2b743b28741150a1a244d689ed098a1bb45538a431652321c8ce87bb041611fc23b87bd1a2a0bfc2a0857711ce228446a885f046e31b425146a580162a145698ad901162b7c4d6896713da1c7437685fb0e4a1a9439f8b1d02da290c95c8b29042643bc553857b08fe0334033832f075a21ba352ca85154e290c95c87d7141a1a940698a71075a48d23ebcadf150a2b6452192b9154e1a2456989ad12ce27b437685fb022625fc53883ad189e3a7487c9235019a15ec496874b167a019c44888f50c4e477455a8fff14b631047f4829d8336074a005c00b23ce002c045871f0e3a0a745618acd15a21db412a86ed11fe281451d87d715d62d0439f8759163a1d6c674929102da1cfc3de841b06e626744ee895702be447c94d863b14a641946ab8f5705660ac44ac4b4181161c7c005871d053a2b0c47f87d715d60234948805ba3ee016c68b4aeb940a28ec30b8e7f153d23fe005808b159a2b443b688ff0eb61d6457588190fe60f3c8d48a6895d718ec995929091ff022c38f871d00162b4414e8ac30fae23fc3eb8acd15a21db457588190fe60f3c53483c3187a43f2575c63b00e6183402d929091ff106c08989570c2e18c45a48a9f17360aac3ad8319052e176404688ff155a382448b86b125211f5e42187f314d2099c8e9880d2346136214ed1e7053a1f5a570c83f0c5a023486d91568faf1fcc53482670d4b18b404690db0fae442c35291f720f2130a14ecad1159a18b43b6804d0be202ec53e87f314d225fc3ac8b1d0eb62d540f0911f0c76197432f866321a20a741c08a5292ff18b404690db22161a9487e91f720f24ad46cd84171ffe130a134c62d0bd609a2133cb1d0c66099a2bdc6c3125a1b0202dc5070af500ae08484e10c0e0302005c05b240e016c015800b15c22c743f9826714d522f62f0818396521b041098aea80b71bb4045871f0e3a1314005802b0e7e2d64774907b0ba209540c1805b12fe189458142698cba09a202dcb4100c2015402d80630d8643bc3de87bb2666260c6c9820b05ae15042bb845d11ce23b445088d510be22f411b84a306120d8c1ed8d4496b31bb4045871f0e3a1314015873f04aa2c740b68b5917da060e3b68b4117221b0c8778f6f0f7a1eec79b93331306364c105821305ae15b4033886508ba234c46e88a70902128c0c1823697db022c005802b15c22c74946826796aa099a5a0c76d17221b0c8778f6f0f76260c109851b16812bae23f892d00ce2bac5b04b598dda290476f89b912662d6451c86c30f7a3a4c6c982b11b92450a5acc93313721314376868914661b0c87787bd0f76260c23f82b1168315047ad4ae18c2e2d243ad897e8057002c045871d0dda00ac5a0920716b23ba483d8bed08361fbc2e88f6f172228245638aa306e63a4c57086250fe640dc87c905697db210c8228bec96b33ba45ac83ab17db139481b8b0296b3203441f84c520f61a243f78a81141227944d2895f1546445c4c185e101a6123c7158bed156241346248c5508fe33fc74d86bf20552d06015800b0c2e25fe4bf8ee895c333c4272497f89ca33c458145a38bce178454e44e58fde2822015c08d0016022c38e802b147a168c272928b221643f48f08d8720f225aa3ebc08d18221f5a2d1ca070c2e33c4550402b811a022c38e85a309ca1bb4045871d0e3e002c04685a316b200ac5cd880d23ee492441f8b910af64a343b689831b2625fc7b78fb11dfa1fcc4fb8a630f4a034c3238c51013a007c40c80e505be27ba2bdd079173643f41fb8b40805700ac272c5070af64c9a015c02b108620341d58ae08057492401583ab22161392015d333172247dc83c92b509861a9408d928d0eda260c6c98f6f04423bf41b9802b249e1fcc9178a6323c2334a015c7f30a9629745318a61219624d466c8c490b4e034c169885f0a42321401546a5a3ee4ad483c880d21fa366c92d801324ee4cac01d86a30d4a13b25acc5a30016022c38e871f16b2309461ec5071a2d30960468c111c121bb4943907916824a343f9876d1dfa24ec4c089c113ee299c53087a521961784069919d05a647841108c250b3e168467f90f9148a189435f906519d23ab25a0cb9b101a43f46cd843907ce496c009927700762d02608c83f21b6)) (q (ReplayFast.packedGroup 6 0x309431d86750cee19844b691850722131438d8aff005e2b345108a7d15862ab451d91970b562e244e7861718d648c462ac013002a245a4e7ca9f1fa626744ab923f0d321a5c0cd851b21cd00be3d8866112da18ec57f8e3f0cee19d4017861718d648c477c8013002a3bbc108897b200e2472017d185139e302c01789a1147a2a8453f8ac512d61e9c64782d3267616a2017ce3f181646149998c55191e16ac81991dd17123bac23b884b0d321a5c0b9819b0af200bc4748a0f0f4e2cf262aca75153a28cc8db8a190d321a5c3d38ef1039a146c98649cf955e2a64555894b132229dc50d8c8f1fa6465c4e79241253d2bfe8c28acf15aa28fc4af8a81144a084469443918dda002c3028c250cc225b433b86750a12171c57f8c6b104a004c1c84c258b8e1814612871b001641bc1e7840b08121034926801124a930f693c8b82984b002c30285090b8e1bb4837840d249a2bfc4114b53959e2b545638aa315262ac48e3849908fa2df43458b528a1319c461e8508939f1d244e74b41984a2a3a3e2c0190a25171e1c9800b0c0a171c330862d0f89171e0058605072625b45a084c50e36315431d86710dda1ec46338e3f230a29a449d898114d629b452e8a6714c629842e38a13145a382c7e98c8f17121d248cb8d5b0b364a7a638c9ab14313156005860516e22d0461e83930f8a2d24155871b0dda25b4411906f0ec61e541e78c5518cf1fdc51f8a81144a26ac5674c559c7e24ec4c08a6b138229b452e8a6714c6432c5308a13145a409c0cb8b89232e3cf47554c3d81ca1384926906f0f2a49625a0c00b0c0a25b41c98509168218ec5f6cbed238d30965668c3f155930467738c4e97db1fdc5358a63187e297a57fc7630f2a25ac0098011002a2bfa5a0c00b0c0a0e4c3e2861716812d666dd8aa08f8b4934411906f0f8a1e544068d7d0c1a361c188851296832d043fb8acf154641a45494b41a6ce29a2284c67101ca49348378795122a1422575c40f104925b62e18ae324be19c468c85ba922b19c40dc81b5122a1852497c59b0d8924562708d6687271d4c1c9490983c61ae2437c38308ad1f5e2058e310125171e4978a6888930a8c0b4439388920e4c38d800b0f0e18142e3924d1046209433b93550fae203439b82c121791f5e5a48631063616343f445c78016198431685c68db71e1c41146a18a1e1b6a302c82f001511261c9871b00162d8c417878708161034224935504360e42224c7870cc2208a1c9c00b0e4211243028787106e02ec9aa86a1227e31749268825079e10041c946a18f0e20dc05d93551f16160462e8825079e100400a83928c0b2424005444980161e1c224860516922d8c39b8d8726aa42f2302c4490e420234005882f268e2d249a4444980161e1c03a8ea3089220bc9268823104a19dc3508605101a0b045a646a1a4663be400a89270022432c7a790fe8893002c3c38fc28727004448a4391881a0394411924d0c764994008913926de25aa072c671104502ee20186771051027620691cb002a00444bd408b81fa00f2015c81f22061852005c08b00162b6438f82550dda027456580bb083600ac5538adf15ba1d945698741135a259c4f685d910b6016c8f487bd166e11dc158830903e222cc45a8b3311323a1c5b08214805702ec20d800b013a2b2c5698ad901162b7c4d6896713da1c74262871f04aa1bb42fd8725148600ac39f8b1d02da2a9c361820b042643bc2bd847f08ee2cf403388a3116a235c437805b06121ef43e1876f1e52053464080ef01da128c35040bd809a0e0c2f791d680b71dc436882d70f7900ae046800b148602ec04e8acb01162b4c4d6896713da1c74262871f04aa1bb455385d9005628340698373017a016c5389235076a0ecc67f8ecb0402215c8fb90791a2e012c283812115c215ec05880e512da2ad494392be817b290c506905f154d00ae04680bb013a002c045871d0e3e00ac02d80bd101a30f45cd40bd805602f490590791bde453c8f08e46817b290c538802b0706013456586ed154e17640468ad315b226b44b389ed1d3a02f436190ef0af6080423b8269016248d41c78393190203848fb907923ae25b495f85ef1bde2ad47d08a5a817b2b2c3768aa7148629c4569802b070601342ec808d15be1d2c57080c3017a0e445cd8449264e13a40a14391956a030c1c1804d15be2b6468b90790a0e0e4403d81df027206548cf80ff19be478493f4391954e290c06680c315962b4c87c89ed12ce3a7462b88df0bb21c944d685fb06320a5c3eb83910b36082c0e4c1c9166502f61c1804d1c1217bc05e8143027e077c22680fd182e25b4309829722392b8619884898d7e1682015c3830dda023456f8ad90c622d245cd82ab06320a5c2448a710056116422881d923c247dc8a7841912da143407d89a318ce0d42015cacb0dda2a9c2ec8a430c2e2d84089808d08362b4c4d6896713da1f5c905859d0b3e11dc06180d500562ad45c488ff1c8a15ec59e8c570c9222f45998b0512ff08c436848ff965e16aa45ec7710f663cec582402b9c1200ac4b647d794862b2c55385d916c22b4c4d6896713da3a742bd874b2006315c06183910d7e16721c8ca43070601345538ad3135a259c8e4832d08ee0e4459981f7044208cc13c8a5b130e2cc44b680fb1e8e373a244c2990d622cc44b640bb8016) (ReplayFast.packedGroup 6 0x3a8e8f0841498ab004462a4d29a022290a63ed1c515a531362e48aa49823208c60888268177389c05d4c119b8a314a5b4c60d21aa18525a9c0732502183a578c0d504d1227e44f8214843303c419f4129805e002c10c828d025125b63fb8a80922b4844270c7f706950e4651f8c4f15010e3e3fb8a248697299c5308a2d14ba31f44fb42af8abe144a153cab116da2822146d02f0c5a20c41574129805e1c7410c800b054e0a34419891515c604a4157c60d0abe314c4134129906634c430b926712da209c62981290a7e1fdc0138acf15aa27944d28aa315620e3c52b428d805e08641538e270e3e095438e86ed06960e44307860d028a13dc2af8b6915c62ba414682ae87230d2c0178219054e389c38e800b0dda185c5a486310c660aac7518dc516a50d2e0178219054e389c38f82550e3a002c1c8860f0c1a157c62987a915e2183430783350dda138408180e1182e01dc28984ab24be170c90887f7069628b21c8c335054e00bc38f82550e3a086400586ed0c2e3134571926707221fdc0138acf13ca269451f8aa318222a02626c7ff122911265648aa51506290463e8a0a854f00bc38e821900161bb4411882d10661ffc1e781291b0e183c30684f7054e2f9c5b48ae308920aba5b4c4e1182e02fc03b90dd0956144a153c00b10461ffc306860f105a361c09483cf106600bc38f825504321c74376833515ea0c441538ae3069611263fb8acf15b62b544f289a512be2b1c5518a81156211241b68c4f20d62e2417f8ea126990d2e534893b14d629bc4e08a6714c229b41c887410f4e216c59b8e8700b6082c5b442a7825213840818d2901c204241a58c17007a313403a85c3054e07fc10092111dde313c541885b14f93bbe534885b14dd3586540836314ad0abe5348a6b14de29b43a08c8710b61d946b082af0e553b66557876515653a8e57192671ac21fdc0138acf15aa27944d28aa315022ac452b8477219135860138a69130229ac53789c114ce29845368a4514c61d0423b8765109e016c59b8b891db22d3c32485aa9963166c197428d8fee3f2c5408a5707a20a325f3c09924352d4e2708cb10bde35840864af5881e20b24b6c02714d2260453789c114c229b45168ee710b5207651d8cdd15ea2902224ca3f219a2a021c8ca69127626045358a6f14ce29845368a2d0eca17643a0885b00b61674105919d16c211dc5f34219805e086438f42d59df2249c62790ca843300bc005871d043220c431690d3205e1e743cf8b530c1d0866017871d00161bb422487630f3a1e7c10c88331a6225b448a8827079e100c0948c330022004c00a8cdf12d63ebc86591391fe2469c47c891712f600c4464919d109e08d46b790f91d3a03cc5c48eaa8433002c224879f0f3a00bc38e82550e4a1bb41c8860f00e618340a285070e5a1ccc40e8ae91d4634a457182d51b0e08644008826843305640b1807b0432024216acef9115e0b52694c4e11a52337a751c80f0bf63a8a40eceef1866004466f8b2d06aa20744064eef9b0e06cc858439180161e7c3ce802f0e3a1bb430b8b490ffe201c40582ab12da245441383cf025248ec7778ae91e722e9478683909e731d8c534893b130229ac53789c114ce29848658a450bb2065c8ce8233046a1b3c76c856d0a961a5a777c8270822413c8ed8011124e3bbc8654f0da19a0eb462782fb04020b4414287331e720e5a783ca51149628ac73f89f48893002c411882d0ffe1ff4791860f00e62c6c6c387370a0e4a1493884489167148499c48af924e0f447f842d5974a0a3453e8a7f130a27145238a7514f629dc493839121f20cfc5c482d31d0e22ba146c3ad219a0a3416a8396872329f453f8985138a291c7868a74851b2e941078f07202a0a3451d8a3d12f228e45198a35145639145c4902707220cfa457c0f316090a3680a820f219a0eb4214832f072e05cc0f9828d116222bc4558865113622cc10b830b0e961b0423f84751542263454c90c914953c3653b92d317120e3a783c20f189e28ec51e8979146628d451586c5171211dc85f4f0185fe3aaa777cc4f20ce245c47c803111923b9c4bd4ecb95060eb45204ea394d224ec53589c114ce29845168a5d0ff617641b68e4521f23a6c4284e8395b628947dc8a809c4f026404b87a89c1722440e94e09907240b26f0c3ad072d37162b190d89b7702fc6b086150a5a183a6b3c4af24bd351628689a2829305245824915904e0bdc48a84e1164e436466f41af835e06e40a0414982921d3436182b10f7934a630781b309c10e3e23b8ee706ba0cb41c78d449a3f1ea44164cb189c2497c60b84ab1961086610c81ff04d60a5a651c3b51e51318618c844e835b06b41a74c258b863d549244b53835606047804aff834a196a4e7c4ff00f51b6e296861486cb3eb450d8365149918161bb8c4f1d0a3a8474e82031d5514263a991e0872720bc36d402f80160e4c0178509159e20dc3fb860514d11426005802f0a12198441b93170c5a2e6c817906f0b12443a284c00b005e20dc284860587f20f0c9228c6110491426005802f106e25b42848393249a18144e7867711fa10048bf49cf905641bc20188fd8fee432a302c7b113ca257c5518ac716a629b451f871b1c8a28947c882111d0a23f22e3c9e126ca27221c8c0f3167d00be00586050a12171c1c987b10dda))) (q (q (ReplayFast.packedGroup 6 0x45ae342916b26c90b7616e83a8a7030bac17386e2a6ff2a9c56f8add15a6318c54b537d85da0bc4371537b94764de65568a5316ae28129bad37514814dde7d68ab2a6eb2a945688a0b06de289a6ffcdff15494dce23e8a8919b227ea137c26f15311d5e14c87570e6d1b6e0b386db16f54dc624d8b32a6df14343cc8b38a6db18c45a4910b1a570a541d346db8db634aa9b5d36507ce2c9c371403f807e01043735367958e2b6c9b38ace962312dc5885369802a004c99f52ff81360264188860c9d8b2a9c5218ec5145137fe3b38aa284931b8c12481fd25fe43c23eeca811bfe1f72585ca5114922c2c529536799da2a4a9b2c6e718661b829b1c55f0ab61b829afc6e30ac61b9a8d8c9292362105a37dc6fb19994d66281853ca4d329dc9348a468fbb1f74567534f859a08729a6d1a100f546c617487ea85232dec14d82912362024a233c0970132119a9a5c3f9104d4a1e18b83fb250d4d1e4af89a513ca2cfa9a2c957133a277459f533f808200f42e0435b86b633fa99dc31504820a028fcd1f9074d4ce63f687e305d60c8299ac9f9142a29f41b78a2ea65b042c66f52c78442080413e4e039c06175c2f289fca53716dc2dd89b3253514c627984f10a621642731c33f1cc64b1a994ca67153a29ec501922114714c8e44b8216a51f4a3c3f9927310314c865618ac9151a318c563531f94ea4b94519531b877a0c926a9c6151aa6183a98cc74123ea363c50b531792b627845628a7f140e28f468dc5db1a35330e2028cc2a6230d641af8a0ea5e328ac9788a56a61b295c5298a5514a229648fa8a48a08b2a0c8228a7ca5f73e6c52052e586b20cfa969ca5314ae1d0452c52cf95b22b4c5658adf152e47d456e52bf9456291c528917313e94ad694287ef26054a6e4bb8614843f0b2c10f529785d60a0284ec8052216141c84e528b807a00fc1a8528788ae11440c581e88d031a0439a52858ba2206237cc11d082d1b5e37c86d6a5033e642525275877a337c6ba8ff0a4db0edc794402b80561cf216ec2dd054949ae1838a28a4cb0f6417f842ca4bb15d467187c090ab127c367420d90aa315c024820d04c9496e33b9255881a209a927c625249b072c34c524b8f820bfc921864d0c962c1498d8ce2a487490c34e5245838e1a72921c81908421f02920d319167948fe24c8ceca477073c0218122a46f0f741ac91a48faf0bfc3de446f8fae059c2374f578816472c20680151ead48d6205840d124d119e28784668faf1e7c14f87d70a1e1cf21cfc39f0e711a9637786cf0da248cc25086a511950276205809ca4671bbc58f86cf1d26127c2404f418b8a1bbc2d484a11faa426449a885f1e82315a918c40b0f3e32ba917d06b18ad48b6578832ca4370a0c13f82e704a5485e5a78b36a41f31b47ed85a9046627ba906c38122f14806284917e9efb29f47be8a04a3ef29b463c90ca9a0f1fac68387e498f3100463c51c9802200548e451f58eca40aa8f5c011002a004c48f51d39fba322c50451c9802625ea8e2cb610af536ce2f881db0d6d1efe2a785430f7d2f4e2f8858b1b65161e2c38bd2992f035464b501f9c8a3f1480f8b3c9f8b1d347e251c38b923b9a8d1ccdf234536566ca821c91b7028c46d5129881e44a27a1c1bd1e853cee3d88f3aa3831e5c0728efb178e208c33d85b305de1cf48f0852f07ce42ec37551a5867e03cc07891a49f473f9c7d14d1b86d6346a8d3c20f264523fe2e288fe9973395465c4ee7804e3b9a69cc5eb1a710a261898288a3470ef48d34d95930e365202dc6ef00b5159e25c856690370fd440d5197836a49b246dc02111b544a63d19128a32b1c346544f43812e3d0a5cfc679173d3f562e28fd4a32318cc9a245718e0615c26a1c6191a85435e33890d69d2b210474a514d86da1342880c83d22011f5e3cf87d6a27f19b47044f3b8d923cea88ec40b22fd0a8e0af82a2a22f1d7c9215111a47601ca69ac37d232117362e68d349d6709347594e15871a38523e7c83d0f9d1526330902e8a3314642a4510f8cce465285ac09b216913e628c84f8a0a706ac8295059859e4162881cb3d18ae2c144bf8b32986f0e0c61b50ff98ae3aac599864924b943ee79b8482a1cf1f04347842ca1b70ac415c8c750d1e1f0a74fc3d51d3d4366627836d1d421bdc1d6832f01aa03344c889d1129642dc131caad0dee43e42bd820b0e963aac62b876f04c62cca86ac0d50c4a40ca869c0a3014a10ba864c649217b071c34c497f8ee225fa85bc77112721b42472c76f160909a623185a90c8a13f20e4c0cd1c8a43e4105826900ce315c47281c8a0df41bc87c800301de3aaa84cc3df0efe2062843c6f11c8a43e45c48c5710be42063bd9077846a1b42837c6f11c8a419e87c8e7d0af541965668ac515ae2b548158a909cc3123c84045cb8b962acc50591bf1cc1417e54c8a7513fa0d84525504594f62a04539902b8e822c2a808cbe7105932664fc83d113e90d861b08c989feb123c2b484ea9f97080484c4fc3882244e2157c011002a34dc15780770a5a3fd26b1c0d31ac53ebe6f481389f5b2ab451a8fa1943641045584f9b94761d0451f4f8b9476283c6c78a2e9ec72a8c5588c51158d3d5e00889169eab11f454a4f4f85e6094a7a3caa7156a33645064f3b8ba21d9456e4f3980264852786c47d152d18ae283862b0c19) (ReplayFast.packedGroup 6 0x1e9c643838d1ebe16a466a8af1109643544968c5701de22ac46f8ead05161da49344249931a2a7454c8a75153e2a843a08ded10b6321c3b2820b0d49083610681110ce20922271c7f714d10926958863b15c646143d1852b0b8e0924264d017147d0926169824912be26945588a81159e29b41c890d50b520db41d6820b0426391462b8b3d1d420cbc58280cd26e1092616982490e32090c372848f0b524aaa124ce3f0492255c4ce8aad14d229f45108fe51d4239ac3028f290ed23ee2124c85b0fee34ea106c40b0f4604443388ae30cee19d431d820d0dda09249c78bd705da1b9424793830e02449a106c7a3022213143388ae305a618ec8c2820d154a26a44b18ac915b62a0c5208ad12706391464b836d0f4e123c997829b165a289a106c63b0ce22b8c8c287a30222138c29585c7041a2ac45408a3f159e16a424784c9144a2cb638c900889930db414dc211125e356a106c63b0ce214ac312840b0f4619dc33a820d04924e3c0588bd705da1b94247829b0b5246ca14dc5a91659083631d86710a56189431187a3098a1c6414d8e3f2366321c60585ab0b52267451d8a2123e21684070848f1f7e083406180cd0992059c06044c99c4a2474375845b04422ccc101825e8537102c3d1882508da102c40084c91bd6137414d45c795560c3438c82430b52123c372452b8f462a8c5198a9f2082411c50c44e38c7619c4571918508161e8c08886770cea499c2718249271e02c45eb82ed0dca123c29585c70d322fb42d48ab097db167c2d48173165b264451a8aad0e1724b442d45c793322b1c5618aab1472470c42d452b8b522a62271c1110f46102c412867115c6499c236863b0e320c3434b85690993138c3fe93fc861b2b1c5618a392082287a088c67115c618ec2958bed0ce218ec088861704de1bb49dd870a84df2b8c9339321230a1a5c733816909920c3413744c9952a13249c1430d8e824ec2137c2c31a2209bc51842c3952a09de6178ad084df4ec46888e570d86470c5444169a3da2a92088c52b022209dc40f86750ce219dc96084bd08d200643098169165a362c40641118ce24eec02986770f4614ac2f98ae30c761b8c9cd86e10442093400c848f02220e148eb93750fba419413742778cea19c433b93930f4614ac2f98e1915c618ec391824305860234375848f097a4ef42349359061a09d413b861300f644c40c085c7214241969c292930e824e0a161c72304861e8c31d873f1b163f1c2e382f905530b0c15445c78e461bb42f982fb04ea09dc89890a115d24ee49499225276e1b041d6905f065e166c9b9452b85a619c431d840b24121d8c3d182f1071a2b8c2fd83a10756442c57290650a2a4c842e391af235a4f1c3688d3d0d9e0db47ec8b2b17221e9c7e98c571156237c145852b24d31cac9ee86c0a413102c41284e324d24822271cb490c0e138a904d3fb0ce238642058ae30c76182c3fe920915ca14f423691b3235e471c5a093c31fb2321c4c78a94a4d34fe4205882526fa20041d0426f9c7e09bc93493b518c64e4442d53f98816209470c93f9011a4ff6904853d0c164fee40091f89fb32a645528a871fb22a82990d321153948268859208a7f3102c3fe8824a7ef025c04d936b1be14fd62e7869ca7e7048c4d8495d92ba11529f8d3e30c294fbe206882ca7db090c9f5c04d04f94fa638a802ea7cf1e3438a86e4848f103c1238354a7cb0e04026933a9edb26e47b689b4a4330c5490c4fbd809a3ef29bcc709144d4a4e9bc8a3a84f70e1c13d517d881e45f27b0d2931ec227ca9f1c55b08d2354a6efc3831bbd37ae20591a085230a446f553e18e022b3a9efd0bf0eca21520e2c1c51e514f762a384f8a7b7004c86593d98fee25429ebc5210a361a5a823c719208d4f56256846aa6f3294c11e9378a7a729043808a3aa69b1c7c02784eea41348249a653d18e3209ea9e7c765166e1ef41588fa482c7058c30a53cd80e6183c25f81b3171d4f2e2ba92a70dae467474986cf05ae315c24b885ea7932aac3798ac29a7b2b345478d3d15594f1e5588a930de62b3a9e2c6f10dfa2a3a9e1c5c712b626845488ad5155e2b1456b8acd0aea1d046888f1716461f0c34e88b30ed249ee0e38ce2853719d433b829b081647e40b383a30742182c93d82a4a7830c6c14182cd0fcd0a6e009829b23960e82960d2c126c94efe3868a8ea75302649d45039813206d42088d530c2a006c2349038a77b006423486dd0c260be40b4807505514eee3d1904696232c4400a53b9950629ec6548a72a76f28e45208ca9146146060b291809a07076468153b5951e2b0c72f8a20a7670c1c6548f9114614ec65478d1115854ebe4d58a1aa75b2da42898d5300ee305a9cdc6750cee4e6a9d5c1cf14094ea641681b51aa6185423486e0a0231e848084325848a0c929d3c8cd06a94e9633a867700294e8e008801500754e86008801500394c6e45790caa52f4c6c6199296a5b74b6c535539f8cea2f129cec79b208d4e6e25e9364a733143c69b5269a4d229d29cbc79b0e794e5619e8a5885bb059420682dca727006c00984bd0f4638929c8ca17042228c2124c01323961e8c124538f8f46024c25686e0a71b102c6d545378f4212dc37042dd812e0b72246c53709194e2e15e82a4a71316a452653878ac215943705385a6ce2a8a9c1c5a91565)) (q (ReplayFast.packedGroup 6 0x38060588eeb0126168423689a699bb33540708039066a0b4c56b9253147a0eb49108ea1065e281c775920d108a288c2b6854d1f712c8666a80e100720cd48c282d3158a28e4250836d075a4ca41979037241a3bac590819b108930ee8c293830b522abc4a589911556098e51a8fd306da0eb46278ea1065e0334131418d805e19c4571838f022218ec23791850e4a0b4c40785fb14ce24ec4c08a5d14d6298c0c68a2d0b563f4c250836d19b90e5631d802f08de19c48c2872505a6203c2fd8c671c0200e480b8a7b14ee24fc5238a7f19aa334407880f30942127c4f78b4f160a291c49f8ae9145e469486a839513d607dc7858c3aa02f38042fd880f0c7619c4169802f0e4a11bc8c28c67202e258c5598ad714b24a24250849f06c6469280bc5fb101e18ec33882d3005e1c94237918518ce405c5578aab21b3436451a5017807217ec407863b0ce20b4c017872508de46146338ba71fc2405c836c4a1093e431466a8ae914560eb481b832f1d423bac42250178c763f4c66a8ba705a629541b183d1067a03c40798a3d1ccb00e41d6906b1cca2cac8368eaa9fc300e45628a510942127c8624e018bf6203c31d867105a600bc392846f230a319c9c185a927122abc4a58991155629dc1b183d1067a3f4c1198a3507a20d8c750906b1d561dbc3674c67930229ac5318a450b5216ac25080f3184f24445824111805e19c41c78ae3153a2a8431d82d30ce22a642378a6114ea04444e6894714660db41d68c4f065e3a8477589ef04162a7a5a0ca75139a251c525920506c60cf419f823301e203cc4f785a8871f0e3c900802e871f0e3c017867115c61e7c237863b16822a0c5379383091e26fc7848221251229641b19394968300bc3388ae30f3e11bc31d8b41081e0bcc4df848f0b5206349c48aab18ce29da5a0c02f0ce22b8c3cf846f1df62d045558a7714c6319c526824d184e1baa633c67106c60f4419e8221137e309e371848f155a33b454483878e320e1a5a0c02f0f3e18ec2d4848f137e0bb43fe8736908f284c9098fe0871f00bc2378a61108e123c1c7484794ea1e7c4df8f090442292c90284df86c60cf21c7c67115c619c4088cfc1153100be3388111156200bc1c792aa822300bc200917f005e0e3c958802f022218ec169867115c60aa45728cd501c2137c8c285a91ebe2e9c5a08ac715aa2b3c52b8b891c8a3f6431288470b3d2d06017811101c2137c1c78ae50ce22b8c25344df9066100433b867521c9129e3fb8a6b093e2d021c7c83308020f0c1d082f110490aa620d8a9d15462a945508aed03131d9454f874110b6321c3de8b3724660ac412b84a706110446806802f822219c40c4802f09be0aa46138a9914c629dc5578795105e2bac51a8a4d075a0f4481b925113fe0e3c0268c4f1fb60c549634c27831219c4154811115c61e54169863b105e38645758c2712be27945408ad514da28fc52b8cd507a203c49074c278c7604443388ae303120aa470c84df098a1ec48c28e251196449c2d484a11ebe2e9c16990171fa61fdc53486f1191e1e9c0338b3d11da2c142bc92448f8b4f1454887071599137e0888189005e1e5433a882f1a0e0ba48bf42cd8fee2982154d11d0221062608886710c7606249f4911d05521e5463382cc870f4ebc51a42cd831a123c70e42a9984e1e5418a8243165a0b349f6827d27a20e1c26f840f24320aa43f342cd8f2a261c10e82f9059a207c3f2418d95c616a45314189822246b488e8189081e45fa0c4cc7123660e140c487f70fb9062602986710be619dc33a90a103d606040c48077031a44ac30987c51c0146ce53491af94be484c65f4c7194ea298454f8c71146546b638b93baa2bf410453e5131a3ea3f4c68a8b231d261d0423b856d0f7a128c182915e9fb3127c07980f1220627bc3a682090d852d065358a451712485a44fca9d154629d45528aa1153e1d0442d8c870eca2cdc9198ccd0f7a37244698305113d25868c29321235e2d049e191c717223f642d48cd51fa6323c5c491bd093e1d043b28b37199a1ef46e48b4f060a2582893c7f714b93aa62ba8495195249ec34e48cb8fee299a106c49f09420d647db823318da232c4f790fb1d510446338820d0222131431d85fb197141962508fe518da03c44f78b0503ee081c804ce87167a39ce81486969cd74aac5584e6795aa38963fb8a6a9c334b545304cdd90e2219c04490c90346188c9174cb995c60b4c572881d25620726264918519722a8c4af89a5158e2ac45408acf15aa29b41c890d506da0eb40e4832e9973461412484e30e82216c64390410f4e3f9c65c899114c629dc5788e729973082c7af8cd523864aa464b87f71d0e24b453588a301e208dc59b481da30a0b4c2058605154a26a44b18ac915662b6c5418a4115a22b5c9c190d51c8a16ac5c4836d0f4e4cbc65c80e118ae0a6c505885f144e48346368a588c0b46143028a33147e25e44998a3919ba3e6c5178a3d147628d440e86d11d2621543678fd3094233541828ce31b92315c0778b328c0b0e348c2880f0c0a2a8c4af8ac715622b3c86a8bed9f8a39141cc4605a30a09242e38957155a2b342d48cd5166e128424f80e1169e08841aa8a528b8f1d0464387a7191e3f9c23b852b155e2aac76c8a771a2a2c8c7e9856d18ae2354251452b90b6082c3a08fe7191e) (ReplayFast.packedGroup 6 0x2e247af8ba705a632e43248b050fee29a480f8a2c97af19244298b0511a643ec8ee868b254e3a1a40ecf1524b9043e088840b08de106c2d2830315c60b4c04b809b0bf62b945d38f5f18761d8c61982f117ae207444f8b890d9e123c4b0884b113a02a41aa83a9021e49fc099812f0e3e14c48de93191a7925864f28ac715b62b3c51f8649203e2c1244ec41b15d22e9c7af889f0da22c7c3678b891096192444e89e912c12276324841b15d23d7c5d38f6f01122c1444e8cdd14a6407c5154cdd9ede169c7af8ba723aa213c64d820d1475326e42d901f21b6085244fc9e115aa2b34647889e9877102c4c2c02f1059258652c8ad11482254e86a9086913f2b545628acd147a192432287a721aa2cfa40ec5a505a62584262881c82230c0c1698a9d1542044453a8401031a45fc5518aed03122a92088c02f02221a963ca8b5e871f2154862411186062bb41c78a61005e04a420d8a9d022219144e682d3131a19246a088591542251c2d28ae301362a7c154879f15ea292c82f920506c6266c1b090c523ca011c22d8c9b09862a1c0268677105a0bbc39e4677998a459a1c7c2d3060600bc237840b071e0aa2148c2911bd62d22154caa115462a943b28aed08362a744c689cd153e227c42d87412082082c35290ee82230c0c169811114ea10040c6917f0551044633b83031542169457182d3005e106c0888af50f3e386233bc303154200bc205838f15da2a942378aa30eca1b3c205838f154a27344a385a515c62cdc110867119a6292a338c49f0942416a1c7c795105e20a2181c5a515c60b4c04b809b005e203c3648dab271a1e8c6ac900d05e60bbc1c7891d0ce229f453d89c5130a24fc52e8a830e02391433b848f097a16a4324864501122c1448587f70f062a049fb873721be1c6439f816d142a1ef41818b3c8cef26fc4b646718b4a1e8c0178dab05e6025c9c6891d071e3564571867112a619da590ce45075d254e3228649081e0f3c80682d30bf6254c05882ad14b229144be8937137a294c5828e4515d20ebe8138b86855b19143248363174e3d7c813820f10c62c1442f888d02a22c8419e82ad06c221ec62b42ad875e109c156839690f7218c43d80650c46167c76980d703e2313a5c3c20f19c62cf41d78426964329bc53487011c8a2cf486d874d0d85254e04d85a50f460bcc20783cf0d920b4c04b80930dd64dac0f79393091e1bb42629047211200d44a98b21148a26f45299307160a391481283af16792c8601a836301e203ac813820f01122c146a088a710b2012419e823922963a1c769491d803219d437546778b4a00bc5718dab05e61e8c5c386ea8ce316940178dab081e0bbc17983cf0f46208c6ac938d15c629445648363067e03cc338848f0b5219dc4658ac70e6e1efe86f8803254919de017938d1b560bcc33889d913320bbc3d186c905a6025c04d880f26d61bb433a84bd1196411c5638a1f0e6e0c1c39f87bf188a1ef233ac4691a6d19c64df92a8871f16940178dab081e0bbc17983cf201a35643d1938d0d922b8c169880f139a263454e8a61154a29d45258363153e1c041c786710c9219146a08089067a2e2c4858dc90472363c3fb87828ce316a424789bf25a90e3e39f87410e6e2a8a1a3c307068d01be2e286f71a2216747cc93d70b3e33542d48cd11dd61a6407984a102e627ac123897f001100be01786750cee01bc4b58013274a004447c88c900620e6c66f83bd0ce244e48e4863b071e0cd493a90cb1df20e5449383ff06a90e562e28fe506da0eb474f9037065e33542d480cd0942211407a83d310fe41ac804438f8cea19dc8e486712272171400993a5002223e446480310c763fc41c78ef906ba325c66a80f101e631543788e45210e419a1c7c6750cee472433891390b8a004c9d2801111f22324018863b19aa16a462a8ef9192e091e07884a1093e03cc58486f70b8a39147ec87710da101be01786750cee0e6c9d286770cea004400983bd008226fc4a8806f066a49d447e406fa74a19dc33a801100260ef402089bf12a223f433b8675274a004400983bd008226fc4a8803b048e0074037892710660fe462a8ef9104a1c043a087630f763e44643902b0ad2429c23691eb04c71c642774247877a004c008804123924f9c3c691eb21e2315423e86ed0e2e2472037c6770cea19c489c8ff1239218ec2e2836319aa03cc7e993a50022004c1de8041137e254447c803100de1d8c62a87010e82323c59187bd0ada0c147d1406f9fe2335407890f10dda315442d8c63191e321c8f58f990e3201bc85340e9806a2112017c02f01d206364198c7882232a645a08a6081d300bc900838f15ca04440178671071e2b8c169863b230a0e5419a840f031a098c53d8a77130a24fc53f8a2f0b523354250848f01c2091c88e8e0101d22c1442289ef19e233fc1038e8681d3335407090d50b5212844c7893f130a0b4c0cd80e91e1627e49068a151d0a2cf487f885704063afa131c02f072a18ec338918505a630ec01c8b21155e252c555826315652c862478039081e0cd48c2846f05a62e9c66a80e1048e2c8466e84a11c02447480b8a411d963a8481b8844a23b0d5c8bc8e3ea02f3f4c19a82d3223a3a8480b511d960a211467081cf0c463a1c67183af085d405e07081c707aa03a434e842d13e61ee43db920d1f15)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xb443069083139d14de20691cb0022005477c92ef214d0e16087871912490c468e48aa314ea2a945258a9f10b628cc8db8fdb044243ca029ce01081a00bc6ac810f00a61d8c3d0826f80222bba029c26f1c0210341e7802f1ab22b8c0878ee3208a014c5648ad1152a2904574847d0e0e32fc93385a10422084c195862308521a5446d84d680a732e40178d5904de2c2c0878e01079e10348228ae326423dbc72b805318aa2ab45678957151e28ec29f914d06062072029c02f1ab232e4571810f1c020f3c2068ee32642395c57480530e4609bc18880b116f61c2c30b9266862310340178d59021e1234577426f84de380420683cf005e35640878ee30622014e65c810f005e356470083cf081a3b8c8788a1703d617cc57193211cae14dc029838521421f7250bc15f0c664d8c30847dd99721f7499a937b0e82318c9d98a168a6f2ba420690f10a6e0f3c6ac8f15162a0254307861527c602c430b86e524ce08843858a5314fa3f6c51d4b15847e4d7a137c02f1ab2380420683cf021e3b8c137831195b61c9c161426f821e00bc6ac8e01079e10343768ee30e462b8c78a860f0c2a4db430b8b490c620c4493382ab0a264d6c0138b150a7e02c4574826f1cae1c2c55689dd159e29f454790270c921dac23c8b3e8e1711f45498a73139228c4813870a9e2b10340b38f15091b208c2468095047e1bac2ad8b118ffe1832246d2ff091a2c4278ac40d239600547ab91eb18c62542771c947139a263454e8a9923922a8c53a8aa514962a7c5438a330a7e1d04643914d232a11ec6368ce29d973afc9bc8ad09d7f1c3c7c34e019c0200bc41687a10db63564087918104c52d2e7cd8f8a84c71e843b18927169600540098c552746254400e8741190e363c38087bb08da429c2b482629c0300bc41687a10ec6356401786db021e2bbc0b2860f0c2e2d241558e011ccb32e45688707152938069338e01154a3d545684e0195c6499c58a8027032e36ec822826f161638040e0868f037e1eec80d80e11ade4bea585d2d3161538065738e570d3e49942ba8f29151243545184dbb954647b45918a9e962b2a7458a8ac295df0e6c00a801323d631544a8902b00391efe00c8aee852329842ec8a66821f00bc14886a5021e1e7c41187bf012e026c48ec7fd24e11efe3df891c99bb30ac66286771f1a13aa3dfc79f105a208c17787bf23c1247604b9399012519d65398ced14f913865188ced147504c65308a6714d233b452f410f85224ac404d802f0522043c0988cdd123a304441984e115aa1bdc56a8af50ec61b3c2478b8f01c2040c90844e1813600bc148810f02622bd43b18cdd123a30444198e250dee1b3c2478b8f01c2040c270413185224ac4148810f005e24746088833012e026c0988ac714da2a046b08a5707a20cfc0708b8f0b7619d425f85ef14123ae451f41318522043c48e81310db31bdc7124131805e304441981310fee1b6233ac0190ce91b665358a5d0db22912098cc1110660f3c41687f70ec604a404b809b14d6291468a8b07091e284c5c785b71b7604340988133252d37ae5338a5107a229ea36cc3630db133762e1821b24be16ec25593ac8db3345419f848f0db124760878291012e026c0178dab0f460bcc48e93ad171e123c25992b11c3231a49c24cb98e024efa634c7f71875319e5398c6314f930ee52f8c6314d1043e148810f1cd50a46205802f104e200414845c78dee17643a08c63164615ec2e3868b16c12bbe25590dc92db42243668340894f323c3d390d5167911be5d3902518ae0aec77143038c92412a0c6c36315dd04464b68a5c821f11bc01786a5021e04445418a6f031a4aba088c5a515c60c0c088846f005e1a945728f5f021e0b4c253879f031a2bd453f8a5d14f629f45c48a47138a2e9c5178ae9203e2c148cc8c68894f00bc2538c3b1501129e7af8ba705a600bc4658e2517121d946fc8d15166e3dbc42a821517ae29f42d58d31094d30ee200903a88df00bc18186a5021e044416985fb08de30ec54185a515c62b941234c3b881640ea123cba71ebe227c5c4884b164227945678a81147e258469890d50b5616a41238a5696433d7c5d387651bf22cdc42a8f6f042a29f45eb85ab1a624984529833b234908567b7885b0e82323c0f887bd04ae0ac41848b3b116a435444c8214913f3d7c5d389e115aa2b3451e889f0a55043e08883030b4a043c57182d3005e203c2fd8ae5174e3d7c61d879f15ea2bfc59089e915ae29bc52c8363194e0ab433885a8964317ec40782d30b4a2b8c1818111021e2b940178c3b0f3e2bd43928b20855b19141e890c5000a0ab2134c47704d10ebe5d383af16092bfe7af8ba7158a27645338fe10b5242245c48afe96432e9c10c8cb918ce2c8405189b9137a31044e04b218c8a192420d8ae91ebe2e9c0448b0510ce337451d8b21145533765828e9d189e407c86d8a531d5608cc6534c679ebe106c2d2929d0b5241b46334cb988362ba47af8ba713b2299c5618a3914a23f8474e83d10d9e060c3da90cc8433106c57489e1158a29ac52a8a3d07a2329c6368e9d04320ab473285a89877043c95883030222043c20d85fb1cce30ec5638acf247e32e2590c3d1164132e62d28ae315ca2e247af8ba705a6258465c4c3b82220c0c08785fb0836399c95485a515c62b943b28f6f1bf2) (ReplayFast.packedGroup 6 0x3dbc3d4853f0abe0e342fd8b37044202a41aa835701c2302c12482a719aa14dc37b9333166e3dbc7cd8a3b0df6016c6e4823d160914de37b9333048e21547b790d5041a1d0c8818c57110e1812124ca3304922a7c1ccc74100b50aa63d8810f005e3fec3d4855f0ec62a845628ad514fe28f415383990551129e15f82a487331ec457242a9a1aa26844ad824705362b32153d0c90c2e2c620c6c05315c600bc0c682a71546257c4d289e5158e2ac45408a5715b6358456a8a3f21aa09741548a6d194e3fa4567823520dd0aa65518a3f21aa2b544f2895f101e17ec1c685c71c8a43e41cc42a7831a043c01782a715664aac417925b16e244e2153c18d00a62b8c25382a70552232c7128ae9174e14dc18187f7138228b48938e9b210e29a2253c18d021e00bc2538a59105e496c5b88ff0894f2ba4017810f00a606341938ae30552212c29b84a70de22b942e3d08d16e23d5a253c25d06062e9c84085c7138a2c1451784a714f9171e12e8303174e171c36888550db242341e7820f23491b661c685fb13d22c145a78b0911122904302d0d52649171e3b18b5f13d2290412e8303174e43544b687290b8e08cc19d906b1d55171e5d386d30b4e4192193cad7105e496c5b8896a855300bc55282cd211a2dc404e418d80a62b8c0c68aa312be26944f28ac715622a0452b8d6115aa1bdc181825d055229b41e8838f06c20cf48628869204e0c9c002887a84bb128412e42a9871a2b545408ac7101e17ec154852b846a0f6419e42a9860627944d28c26831b014c571818d25560aa436c82d91196389415384c98eca3dbc5c48855166e37e45d38303046a2d3c5828cd511322f5c3a0885b203e4f3a154c7b1128e27344c68a9d1542298453a8a4b15da1d941c780870c8a2d020c6c053031a293455786f7166e08d451a8a770f623b645578aab15320d8c4c889d10bf63a6c2e38aac848f0c143a287bc847b226464d420d9ede2e9c3de87bb2052338a0c6cae30f62014c01785fb15ca0aa41068a7f048e0634523420d95d214dc2fd884b1816043c01784c90a7e08f41e7852b1ede18145668a53147637e468a8855166e0f645a7820c8c0b1ec43a08c630f7a0bfc44e86048a570b8c3b2889e847b083c11e8acd27be294a11ec20f204e0e3442d8c8f047a405404186490a56469a264c7b10f524fbc7f88c5512d63be418187a70eca435414d42a98f622b945508a7514960aa40c6c76520ed014e087802f00a620cc4138bc507f2100c1374053805e3564029818d25610ebe20891db22f648521c8cf290f8106360298111031a043c017839106f20db41d78411147e28cc71f8ef9147613246318a30875f0d5c41687a1259a38fc38589f287230634029802f15c6043c1c8826f032e10444168763075e4b543fb8acf147e26ac9108a2514121c2e122916e8a6f00e401a85ad1321138e07a8258875f2984533893b130227045368a690e021d046478b230f7a15b46718c9714590e46029802f1ab21b2429f87a1105a0f3c1d792d515c6083c29f92a90fee257c4d28acf147e0e44813820b1d4241ac78090cc8993091487943af95c6083c5308a67127626045318a6d14d21f7c7778e45204e08f46318477202a019c32488dd094a16a21c2c85f166603c412c418d80a600bc6ac92b100a600bc6ac818c864f0f444348bf5075d0a9e3fb8a44847b216c80a87010e823f9c647820f204e0a6c59e876b17ea2c120c6c02f2022043c5748ba51c320c9c3b1818d04de065c264823d14da2a041d692f90e320a9a11ed1271d3608f48358384854f04445748ba51d3608f4835838514da295c1538391219a0cf4026820105f642ba1c2c8cb070a1c04271438585b2138c14dc741164642443de423d9bd608f438082d9053629b41e88a5685b300e401a9089132108f611e8a5285371d0459187a70f7a0b64794426f802200549ed418d9c320a6c585826f032e06341e88c3b14d90c9e087802f105a0f3c2098197031a40e438c93a8831b2b8c70c8cb926420a6c0c68311946246ac23e8a3a8537319c540418d95d2395c1078c69156229b49b38acf1526433424a8e4505fe0eba029c02f021e014c19a8ffb08121e848c0927480a73804206802f1ab2043c029818d0f420044131418d821e00bc6ac8e01079e10340298311098a0e345718385064e27a44d4896315922a0c56d8a5915a2289c4e7818d0e1214fc6479027142e1c2464787a71fb60a6c114929e864f00bc6ac8e01081a014c1c2870b079e4ddc193899d14a62b0c4ab8a7d144228ec8a689df1f723f6c636881c864f1c2c0178d591c021034029838525e2043c1e7831126ee3afc5718ae918060c3429b8f6f16960c0c7af832721aa4be45408a251d060cf41db881d84523ca2385c02f1ab238042068053070a1c2c40e4a17942e1d243ee4a17a34e02bc17e8426939f10348e593a0903b2b6c39391b88fbb4054361470b805e3564700840d00a60e1475f8ae3021e0f3c1888ae91eda0c343858c55155a26745298acf12ae29f45108a3b0a7e409c636876b13be2c3419e470b9d7e2ba47b683cf0a6e14fc1938ab125f22a0452b8a25147e409c63683b713b621a49a3432795d23564193885b190e0804236870b16f6059c30b859f01860304070833f149a25f48e18a2a8e1712c458986eb03fa208c3fe87ff1002)) (q (ReplayFast.packedGroup 6 0xac3ce802f0a1a3c8c4114105953a29d45198eb913f900ae0828a9900a600bc1c98ab3021e00ac0b18aaf0dee34c489c8411105a1d8c53b8aab0da208841aa80e101fe27fc8b98a34805700ac0828a63149a043c89c81971532014c017839315662aac4c889d112962b8c556812f02522abc0ff83cf08063f24888836514ee130c1b18ca702922a2466e861483ff0414556802f00a600ac555810f227229341c98ab3025e2abc5318a992076436453b41498e0233b423e86cd24f24f2a097ca631be21e5c201911114ee0d8c65382210dd61b8c1c384bc820b014c015812f04321d8c017810f02c634c41c98ae315ca09a416c8ba7020a0f3c1d784111ede432c1cd896b124e3154827825d1c8a0db475090d519c64332082cae300a600bc1c9810f025e058c5728269005608643b18129064e05242618385020a29a414d85070e661cb46988a7d104e0e4c3ff88011476183c1d68c4f036605647be8201069e01ec1c092d8820b1d8c698839315c61bcc3688221020a0d5404880e101fe17d41a58b69198a1ccc61581ff09d608045398c4f14610e160878f9682932efc0a44327805e043c0b1896b104e34c41938a6b14fe4b6c51e89d724420e0450343278ffe2d4a14dc61502b2465c58e873a84d32b8c029802f0726043c097816315ca00ac10c8763025234c454e91c9154229d420886d116b20884367848f04d20d541a680e101fe0d5c2fa89fd2476310a134c8270ffe01ca10cc02f021e058c0948393105a44441d791db0822130c008896b1a6e0e6c00891c92746245c33b923f23d5058e6f88797082216ca097c053064e1e5c3b1802f072600ac571810f15ca0e3c5d3812f20760f3c20191111e1e3fc40088013073625ac1ae8d6f067a23e412e8855169d04be029802f07260c9c3cb8ae5021e2b8c015838f05b204a43b18725101e17ec0978a4714a229545228ff114a6097437986d114921b3c247816307a60b5c1c24163805e2b8c029814914a2294c722819714b226f45d382d9160a350442f8b8b08de058c1bb821882c7284411b8cdd03de058c0484219860e363c217874d039a2cf20a4c0731a4e269a097cba7025e0c0c1348219138a2a0c53f8a7d04ba213c42a86d1046a2d3c722814884332e9c097826906060d8c1e8820f053608646d790cd1479086610c8ad684d30c0c4e08a6b14ba097442a8269217d0e3e3cb8763128e27344c68a611496472455086cf09420e3c53a8403207504be0978ac4870b43345154327930a00bc821810f0056104c16ec823055b1ffc6c342a98d1e1f0214dc36304ba2e9c134833d071e08d436682ad0b5109a61e883d9184d04be53d8deb15fe0d8c097402b80a6043c0178269054e00ac89c840d05350a9e3ce82a710450a6e83a882d209244e2134c335081241d445b91a924ea2d2428381650c2100ae02982690f3a1d8c14d802f0726043c015838d0e4a2b8c40785fb15ca0b64154840d064e25aa154c02f021e00ac1c68725101e17ec41382dd05520c9e1cd8ff100220054009825d060623e43688235184d0b764b582a988ce05949758091265642743584269805e4fbc029829b15c6043c5d382d903920e34392880f0bf620b441183cf05520a9c4938f5707363fc48e58011002a391412e88f910ce42fc471849f04d10aa69f7802b12d60a9e2868b192656200c14c87388537043c017829b0f3a027482491c8853700bc08793ef105a208c8e4850d16321854401839e805737c43cb840d104616cc286936f1a8a00aa124cc3703f2094a11eca4d06ba28d210aca5906ba29020c6c86118ae21341c280f11f3d0626208917b00224a2a097c235067902ee16e81650036354a029c10f005e04bc41981c900a64ac4411882708062dc41574053805e04bc0e48e6b021e2b8c029802f025e34c441987b101762b940e4818d0a7e04a420d8e6703122a8c5638a57159e48fc1818a93104e0f3c9288a251a62295c0e489e512be20cc610882319ba1d8c42a86d1161202c469b4189a6661ec43b28b37119606245d384c925a6294c02d82148313292c8408188839320cc9a5418da2723fc44b591c90736004c0088015266613244a8412f831a043c01781c9047a04bc559908d16e23f0a11ecadb211a2dc420891db22f600444a8412f80a606340e4802f04922dc495881c9031a00bc029824916e208f45718ffb0ec6158c2ac8ae508122c7c3688a95044202a41aa80e108920e0409781330e3e13ca124c02f021e092414d908d082223f214dc3af1a3d09267fd8409211a1ea2123caa5211a2dc420891c8847b043c0178ad5064e38920e4c23d1cd608f40888ae300a6063411e8e67066a00bc08782490a7e4aa415381c914da27945718ba70dee0b6451f836d075a0e543d890b712c107263fb8a2d0bf64aa45d382d90fee435437b8765048e29a43a0829b00b619240e442a7847a3862124c7b10f5220b420891db22f6432c00893d8847b0634029802f1ff610243b1823d146a2a645558a77155e1bdc368822101520d54070917313fe0e047d6423d821e063402987b1005e3fec3d4853f15c60aa4425823d14ea2a0437b8b21073229f211ecae300a606340178ffb10960aa43b186f71ede0e3440785fb047a2a8c51f90d512be1bdc5f68ace847b2b8c029818d021e10243d8802f1ff6212c15487630dee) (ReplayFast.packedGroup 6 0x2a9c8cd914f10b608048f481290966290c64782d30e8227b44b3841b0f4e4104514871906262cb461b8763141a1ef49278b3a8623106c31d8ae3230a0c443f78aa3158e295c5678ab11ec6355c7eb80f3147e3f544af90d506ca1d3459e934711223b921b2cce9268e0c9e1098b2886232b8c4d68a5b15ba2b4c5658aa7156a47a442d85ab01e2290c86a892c821f043c015809d15ca18ec01583110cba0b5495a863b00562b644b389ed14b6466c55a8f3b0d9e19c48ce43118c7600ac18892b514b50c46572863b00560c442d292b50c7600ac56c8aa712ce27b456e8a8515a62b2c8f4919b1e7644c2188cae3256a2b6455389ad15ba2b2c2648ab485bb29dc2e48a74821f00ac04e802b05aa1c04015810f05ab479c569410f821e198c32f865d0d121b2431d802b05aa2a8c4d289e515ba295c5408d61260647bc55881c90ec61dcc3ba85c916da409c2d585a901e6123c19e8d4104d22e2c5128239165a07c465f8a9285ab1fbc01585fb154e259c4d689ed14b62a148cd8a4306c61d0414b410f821e0b2601591fe84c747f456e410f8c7600ac0878aa315ba2b1c52b8a811ac22b3c98191ef147e17643b987751d3641ac7229347038e2f8c62f410f8056098c3a0863b0056321c594810f04020eac3f79185023a2a9c4d68a851596290c8cd81291fa63e444968a2901621c649c392f522d504c69f0870104c5043e0988aa3134a279452b8d61159e28fc0878958826304c4131c7ef15a504c65748b290fde461455389ad021e290a094caa71e1a2b4a04ed07b15bd00ae04e802b0cc204c463d8128848f0b24167845482530274098802b0cc215243168393048e209c157826300220a9c09489271a6e18ac39691568253106c392802b0cc2152431682470f2e209c1e782af0252098c86591c900263be420993a3075a0db481b91d305aa39bc2138201214e0bec1c0828284c7098c01542af84ce248440642ad8afe37ca153c0151e710a36814828d0f750a6e3cf8af4851b148c29291dc84df102441341c9802a0044009895082c704646bf87ba813b04c40b1802b0cc21524316882705362c9c04e8b8f2596157c66f409d8536058c0158661013a07241468ff704dd072604e829b0056198441383cf0a921d8c3168163039249dc153896b22720054009923524ea315447c88c900621bc436784a1093e42fa153c02b0cc218b45bb8548813b0a6c015854902c619849cf809d055d0a6e0158661104e098e3168d86813b00ac3308d59273e209c316854902c6496c04e81c9139e49dc8e5801518aa098c4a88c63123d0a5e74d818284d30c1c1148f2d0859091e01586610a920bdc41342199b320bdc4114163805619842a486a50f460a32098c8310055043e578832e821b0d7487c90d51c8a09741818b3e820b076443740fd8f2a2baa072c469097900f68a08944805f1b8411f8722805700f4015802f16e2043c072879d0a1a31fc5d58b1b20ea0a9c82190d7028a185c5a48803079e3f2424784af09760aac39c821b15ca0a1409880fd04d208646f084e1148103f654e824714ea2a7c0b48a8718e21a7c26a857104aa236a072c03d005600bc5b880fd01ca34c40828c111622156c5c785b701c2040c2e18914820b00bc072803d0812058c7fd40e581fa00f4015802f16e2026408780e51b8a30442668dc681cb03f401e8099005600bc082810d095e2e3c86e897716f618543ff855f01c904362fc929a820b00f401581050bde359a082c02f007a00ac5b880fd15ca4c340868297079e04145c780e11ade0c42082c02f16e24c8410d848f0ab64e14082860d1a2a185c54a8ccb15a10a5e01e802b005e371c0b1c8270abe2c42086cae515462a8455287651b7503f601e802b1f5212ec3d08b8f230e00ac017803d09762e3c9cf88330132043c80880fd021a1ffc5bd4107a63e292a07ec4bb0b6e2e3c3d08b71013203f42f7848d0e461b8205dc5a312dd00f6017802b021e07fc05d8163007a444414d81b9171e12fc1c7848f0822100c1c98ae5020e1d8c1c24107805e043c01581ff05ba00f60158dc70ec600bc05d903b05360e4c08781ff15ca00f40858b8f091e0ab419384c5071e0d3c1aa838b0442095436a93171599041656b8cef159900f614d80bb005e0e4c572802b1b8e209c1b287632076043c0b181ff032e0e5408390d7174616dc2878cc51856038408081b3007a170c2fc91190c1e4d345a4880505560a5c5d2932908920d2c17d87c1070e04141c292bf00720cfc6488341046a32646518a2e820b48140824395853602ec017839315ca00ac6e387632076043c0b181ff091e0c9c1c2838f8202408a1c2c3850d9e0e1e96b9174870b1b3c535432785360c9c05d43658e5a3c82193c02b005e209c08781ff0ffe4f32156c6cf15410a6e017810f005602ec0ff8df1055a4702134ca7b0cea2a0a10ccac320d22a32098c13114dd02ee017802b021e07fc05d81b9036a4fc45c740bb821e00ac6e3802f211a1ea43b180bb04324eb45c7848f096609a43fb938484d3299c5368a6f14d240ac52f4219821e00ac6e3802f211a1ea441381ff09722e8c0d987ff0c1d07fe008936882c74cac3ad8299078a42ac59881631bba4cfa05dc02b021e00bc36d80bb26d1058e20691cb002a4cfa0a4d22d0b3904be3b8907680a707f4127402b80a6))) (q (q (ReplayFast.packedGroup 6 0xa8c4b9400f801e453c00a801300221fcc48983c3002a0044009872f0736003c8a7806f12a20a8c7f8808d0fe6244c4878041077a123448581c9123e0d140e5886d2271072e0098011002a00741518ff10e5e0e6c007914f083609544a888f911920ef45c2933f007e47ac31d86ed17c215d46ab891703964a9c3e08e931675247e007914f002a004c008800b139e206431d932b0632247a4e7c00f079e43f44b6c5070eb218c48808d1692cb18ec32381ff2271247e4b6897a9217003c3f7914e891b003c8a78013002a004402083bd0ec612340e487770ece25ac15387170dc91236007914f002a0044009806f0fe6244c4878763002a004c00889cf20324402046cef905463fc40088013002a00ec66f83bd1fba02341c183ab065a0cbc10080c304f2111409c42a3801e453c00a80130022259495e408d802600540088fdd07063be4037890f0e5e003c8a7803b077a242c5cc87f312260e841d182a3123e2d24152807b163a12341cc8719011a164c993490b8022004c00a806f121e1cbc1cd800f229e25441e7890b0c9a04c440c87ef0d32072430b9101139f253400e490b801e0f3c0088013002a1cbc1cd914f1216206431d8647128b4cfc89c490b801e453c3f78951067a3f741c1801100260054037890f11f200ec01883bd102221a44e78089128a242c2d486cd129a1e024e7c00f229e0054009801100760ef43be877312d64634153494590d20cf419f82551c9a350400180b317160cc411c82010d92002c13f491f86320afc13c406f923e003e3978013002a004402083bd001e2614153806f12d61bc462a400f877a00ac7298013002a0044020800f12d602f64df87f5039101be18f93e7106e1c5c3c68d06801f003c4a291eb0056394c397839b00260054008806f1fba25ec7408ef880df337c0158e530e5e0e6c00a8013002200ec6ef8383027217bc061913912f61864819400f928a47ac66f83bd001e1cbc0e089cf1fba00540098011128a47ac77c8cdf077a003c7f8872f0736254447c88c90062245c03780bd12f61c6c89c810d025e00724e7cff10056394c1cd895100260054008804120e244e486e863b194225ea037c6c919be0ef40078ff10056394c397839b08360054009801111f223240188249017a0c7c4bd9139003a186403749458056394c397839b12a2004c00a801112f618642ce847d18a91cbe3978015002600443f887ef0fe6243c0e48913107e0f0c1338bea8b73004c00a80110082337c2f585b9128a16fa4d3c58b0e3613ca397c72f229d26160098015002201041de86ed0dee1b9c4b5472f8056394c41c8015002600443fc87f5122607241fc83c3104a40fc45b872f183a20324b7c31f0e3636b21a2c717068925b600a8013002200ec1de828104fa0d5c1c182011df233fc7ee435387fe0d4a4b0c3cf1fb525460098011002a170c70d80130022005489c85c912f5251672987f1221d247e3f8914e922b13ec30148fd80ea0a6486f48cb8fde0722447c0150026004448b802b229e249c7f883dd0c7625ec40c894d0056453c31d83630fde072480585d91c8a0f7440c88691fa6004c00a801111f2232401882a7111e3be48358c57167a39f445088b50d821b0c6e48f9104720c2c578877d18be3ab244fc3c30896203244ecc5f24ca49b4217489987ba0cfc40c80e10c762ecc367487b8bd612cc2df486f930e248c13c48458b6a06ec9b2481da70e4d940dd85bc900b2bf476a81012289200e0158a4f14f22afc55e878718b91ffe4ea802b13d91d16323863d0e87296c0158a4e8e731fc452d4729a1ea337a385c3a7074206d449446fb9d6e385493946db9bfa2aa236cc58926711b5652783dd14f11ac670a833c8d4b4e0460c468598a2298a33fc24116f119d65378a69130629aa330d0e3150629049728a588c0b1fbc3f88abc8bbf1d2c86745c781a6177c2d0455b8c3a49322acc45d0945152636187bd1b920ac412b91428a6f39e41a8834f0cd219941f344eb88d213369b18512899306ec22444c390a623742d585a9108a001425244bd8b422a9a246c28104fe0c6410e446f809a0e0c1ca831f231a30dc1de81d908de0b2c41e845888df013418f8383231a30dc11f821c88cf20cc201845284930e0c02682490501112633f802b0d090ebe33c85b6873f077c6d043998056002a1cac24306260a02037c63d00dd0e4630c83878c7a0e1a056c37301590e1e2e48d791aaa1a5c2368e60870b15642b286ba86cb16ec08081fe862324b42d042638472228c45388490112191424d85a883070c0c55a4131833a066c19f410f821e00ac0c18131013a00ac16a8ae5083618ec13185d10fde2a8c4af89a513ca2b1c52b8ad50bb22c1c097928507d628fc7498fc5192e2cec1c8426395ca00ac56c89ad14b62b7456592cf154e466c79d8b070e82131436784c910b62c8c2b6805b23d21ef423b82b10612365c25141838056027408786630cbe1974344863b030620fc3f78aa314ae2ac40e485c923fa4ab41e183f503ca0e841728454830700ac2fd8967135a27b456e8ad3154e466c9058a4323d21d04380885b03062bc46374131821e00ac04e802b02620d9401583110cde19cc3f78aa304c607241e183f5070e12cc1c243939f2228921c3d367091e0e1674783a086cb00ac188866f0ce618ec56e8ad31596) (ReplayFast.packedGroup 6 0x104005896b077a02f200ec015002600444a08011002a004c00e8ef90076429c48b82110e120dc447c88c9071a00c2046c00b12d6004c00a801100821e144d7406f86620cb40bc82bb20ad00c619686c30d8a0cc40bc82bb1189007662a88cb00220ef4009801519be002c4b5806f0076429c1bb841b12a223e44648709006247ac4bd8137011a1fc431d8965121e0e6c43d9139204e19540e48785003a33347dc828d21663d6a0e4c08d12ca1b341cd413780260054008800b12d601043b189ae80630044009801512f600ec85387091196106c005896b12a20054009801111f2232423e80310ec61e14046801d0fe241a44b28ccd0e961d3461e4031801616cc4b5400b8062453c0058815026e00fc018808d229d04de00580311026453a005c0150022004c0e58973007600fc018914f0d92337c3f781c90fe21fcc4878913001644e47e681ff1c3618ec40c87630eda0a9c3a98e110e6a141c305838b22160e9c09b813505324b0a005c03b214e1bfc018914f002a004c008897b0016263c4088b1e8017004c00a80110b4a00c48a787f312261fc448787ef039247ac005839b0892191c40c876311fa4caa005c6c9006200440098015229e1fc4487800b0fe6244c01d803f0fde072431682170ea620ec2c5880d078a4ce210bc013002a0044018914f0fe2243c01f87ef03921b2400e87ad04e5072e01d90a7007e249c1bb80312186453a01fc031229e00ec85386ff1df20dc401f8ff119fa204c5b3403f8022004c00a8031229e1fc448781cb007e244c364896d26c1072e01888cb229d00fe91c8031802a004c00889170056394c01d90a70dfe23e4464803112f63be41b882111de22d6c3fc84771226325493a403b80260054008897b1df22544007892704ea0d8c01f914f0056394c01d86190736188430f81cb04aa0054009801111f223240188fdb1ade41ac430889b05460cc42d081f1042e24b423e80f123d616e489c42a3807e453c0158e530076188400a80130022232447c861f0396003c493827506c641ac59e88b5112235bc30c839b1062185c12a80d30b360a74214842d07560cac6d7880d06161cfc4c286c7122d09d601f914f0056394c00a8013002209d201dc03f229e00ac72980150026004401d8275a4ea25a201dcef9001e249c01d803f229e00ac72981cb12a2004c00a8011008223e446483bd0fea07244df896b16c216746788fdd1fb608d49079139002a004c0088e1b122e17bc23e91ea807700fc8a781cb001e249c4a880150026004401d8cdf04ea25cc93a89131df20db41d690370b3e3f7406183811fde04e213ac27512a2003c49383630396109c17d8429033e00fc8a7802b1ca6167c0b98013002a004402088f90076232401883bd0fea0cf419f8daf039202cc4df896b04663be4835832d1da608042a5854f1ae209f213ac951001e249c1b1803f229e00ac729859f0026005400881cb008223e44648031077a05e413a87f5067a0cfc0e481a5016626fc4b5823504663b4c327854b0a9e18fc89c86cf07361bf42dc91ea84eb003c49383b71df1072e0098015002225ec0078927007e453c13a927506c6072c89c83cf223625440158ef9002a004c008839b1ca623240188e9b0c320a8c20f841d0d321a7c31d889d211a0a9a151c03f229e00ac729800f124e09d493a8363039644e41e7911b12a23be41cd86190b3e0054009801111f200c40a48c5484eb003c1e78cdf077a0d5498d41cb9df200fc8a78013002a00440158e530b4a0f3c007892712a2010447c88c9077a072c489927507b61fd40e489bf12d62d8c00e898504ea20c41cd84491aaa18f43388db084eb00fc8a78013002200545b1801d130a003c493836d12a201041de89bf12d649d447c88c9006220944bd89170ec63a6c1468fc510aa213c0c641cb801e0f3c66f83bd06aa22ba01fc01300220054151801d03960e6c007803f0fde07243f8890f04e7004c00a801100820ef4375896b0eda1b3201fc01300220054151848d12e6072c1cd800f101e337c1de87630f561eb43f9808d122618ec3f8803f121e0d54604862d124209d413982af0ffa495c88f42a3891a072c1cd800f101e337c00a8013077a004441d886d05461cbc3b187af0fe602341a289130c761fc4487862d055d21b64b983cf06a91cbe0e5839b001e249c40782a30fde07243a98ef906da21b2246c1cb0736003c493880f066a0d8c1ee8417091a25ac3f781c90e5e0a9c3a983450ec621b684a883b0c5a002c40687e50756424a1a2c015002600441a2472f924e0f741b180150026004447c80310eda1bdc046833f0fe2069436786d10a96169c11a8872891b003c0e5839b054612342d946cd802a004c00887f3011a244c31d88fd1fc512364078335082e005400980110ec61eac1a2c7f3011a244c31d87f1121e22dc7f142a3802600540088041077a0d1446541cb8396204c0078927091a0d8c19e83350fde07240088013002a1fc448782a312a201041de894d054e0d144b586cd111e16a44a2448d8fde07240088013002a1fc448781cb1026203c007892705461d8c4a88041077a25cc375896b00161db4153875325160d5c1c08fdd039e10b4703869c854720440e5c00f12ca02364938cdf002a004c1de8011103201be1e783dd06aa25ca007c0150026004477c800f06ba)) (q (ReplayFast.packedGroup 6 0x88437549a7a73a2f32317c62f134d05760ae80909ae716ec2e085eb097d35c68fc800a9acf07942f886b4979b002c3cc8924817f0fcc81e898b0786206c228845310ee16e415e807b179a275c05f8091054a414c3ac93410d41347e2d286890c7a347c8df4d538f2e2ddc49243e987d221a440c4d4591aa129269bc0c31fe5349e174913482eb05d40be82ae8a6f040c29b4d1f80562afa68bc083010a1e02677c1bd26d533a65628ecd1595339e0e6869c99bf1bfc3724cc1945e0f74521474594a21d145264ca395122ab45558ab11c0a2aca650c4b90dc1326e54087ef150932665a88a3e992b103400547a9881209bc41285651c4e1ea463ed0e505e23ecc1d483c7017e05aa63dc60515ba1fd45604c718cce208a634c775254d08667018e7f0b3a08645024c638fea2b6a62ac6791ee530f653a8a7b1cfe27e261dc79d0f3e002a613cac3158e1d045644c1198c62a2a5a0ca41168228ea4a6c94d154d2fb611f8b8497d7299453089f71d0228b2072c2ef1e1203949cb4be39fee0a345bd4bd798fa45922e3c47d0b8d1aae3558b18977f18d45cd4317862e480a5d9cd73001506268ed81888c7301e403a86390f9d2ebe04c80970f5d2eae7fb8b7b01fa0a325c7ca7907ae2992060c0c101212dee8bf866d21192dde41281bd10452da688a8a6d0ff22af2422c56510891c4618387b114621c449db4b419462318c5194b1b904e100c0054b1383ca210422c466b812e4a1a07dc3170802115a047c66b141e0dcc4f88e3f1c7a0d5c58d80fb1426088c1ff8b13011e286a589c3ff0b4a2c4c69840fb8cd6287c71e8e3f07e60d5c507837313e239b450d85cf01f6287489180e11a5903ee3358a0f06e627c471f8e3d06ae00ac1118a1307e603ec335802b1c7a38fc507822314260fcc58d8b4116ee45640af8bb916d22dea5bbc66b005638fc11183c314252d06335802b1c7a38fc1118a13163620f49a14b1b8cd6283c1b989f11c7e38f41ab8b1b168200ac1118a130786262c0af816716f622dc5a48b7696f700ac5148b798fde28925bbcb1d16d3377435092fc96832c6c7368b1b16b2088c50983c316812d664198d311bde2d2e50b88249683262c5a0905301f703ec1a7466b941e38fc1ab8e3d06e620fc3354b41889e2d0415e83a096830c8c17283a08cd727c40f2866b1636115c22982c7224a0d3458dc3ff07e64cc4514466b93e207943358b1996823072335c1e516322c6c00585830d72197c3358a1d0fe228a25a0c3c91e052c86406843312352c6e0f283fd0d9a18d42c48e710d712c6618b918e9613301c89f8b08962b0ffc698913f104a19ac175800a962731743c984c9069d2c460f28b0d8be21af210cc21913f9071634c81c50d2d2c2e41f880c961319ac00548d998fe322c46c800a95ff28d472086470056290a57ac1bd08912bbe3d881690f752bb61e791128cdb19ac3364a178aca1122336c66d001527ee2b089cf8376002a2eac2450e2e27ec4e78381141a0d5407086e70dc6123c37f810b156a17542d649fb8e5e091438b86e70dc636148ff49cf848a1c5c61c8d90936f0e048b649af8f121e2c00549a7a15a3c4237ac6f510c23b047e7436986d2356a056c5e101a61d342d080d306e6007c35f80ad066605f47e749858dde1dbc99e87ba84e70264139497b909211d459e49738e3609ea4b6c7370abe1cea223c799088d25ae39b873d0a5e14424b4c823104a31ac4b2c1bd001525862028d9c8e0b0c1c382825e92a3026404d8414929b186456045498dde3f143a68548928b2a544828ad0836b0e9c1d081b5082d2506206840b001519ee33d800a924f29044f98a39145e28c401dc575007524860398b7b0121247e15083a692132104484403f8806100401f491784422582489c4b9121f16dc33288458b7a21142db481d903a16da485d38726c905560aa8ab891f306ec85048cb8ff22982464c3f7074123163cc88af8f36002a44dc3f7001509c61388458911f01ec31c831926a120062e085bb096617e20aac701157d025641f81dd1d8e114a049cab9157a216c55f409181220254049800a80831d4c3c2871700821f9418a831b0fc61cdc39a85290aa601ec0058f950dc226dc85d910b023a4642020c72f14b61c5c3c2883d0ea62a1439b8735138e3e543709363044208fc23480410016055403c89b702c220041b18d130745055638b87530f0a1cdc39a8f950dc208fc4e3936300160554110872f14b620f4542836300f623f46538a7082ab11a4020807700ea055485d89b70c6642745bf47558f0a1d543f385290e6921b63aa85890fc51eb61e083f708a91e460f285f11bbd1cbe12287171f291bfe3c8878f00151b3641f8b9b08a512c62588e1c8c3f16ac2d480f5010a1292305c36f1559179641c8ffc84f74fac13d45b9857a0c8a2d9c5f1009a269a2a7c20b0006007c19681791cb114c63f987f9091b2a140158a788737013473c810319b606c466041cba31619ec33c81ca868b00d401b834112f90aee1c18bae855f173c34c42a7801619ac63d42a3991631fc88d828d8822002a13aca791e9a2872139c09b082d086623e89fa842f20643f8876d157d072667386d0826f38cc29840bd94ae318c529403b839e179434f40158cce0862009ca8f0e822a4a008cdf7153d002e00e914f0056394c00980150022) (ReplayFast.packedGroup 6 0x28b440791ff107e29741b68a690c3e183c41d8a6f1d360c9c38092b30d421a2449d89c113021fc414b874b15c2177c5c180cd01a641a42ce8fcf13ee297c0f785f102ba2d4c96485bb00f6432c531829305a61cdc3b1879b126a29ac826885e8c3f1fcc41f8a5d06da20ec5378e9b064e1c04344893b138226043f88e3b0c761aa432e86a30582298c52285c919aa0a5c070874b15c22e0c77580d320d227dc30f8a5f15f6284a160ca671c7618b440791ff08360f7440c876312de20ec3a9880d0d420eac6be8a610e6e478c160807b0c5e06140c793550182022c342496f87ba20643b1841b11de1fc419a8a6f251e29a4805822102e21b8c5308a130e32297c3ef906891df0d7451640eb9c76173c0158a7114d20c0c380893b138216a44778d810a822fd434b8e93254e05dc59e889101d523be19a802b0b9e29a45388d57060623bc26285a9091e16ac0788b9f23fa1c0449d89c113022c146a08b8118ba117424f86c514d636d44b790cb24261e6c5964c5d894a21243b6884e91df29a4380802b14e217ec2e789c11302297c6888f1720c61f7c459885f11de18a25cfc73f005629c42e78a6923fa355c380893b138226045cf8b1d022605b462e8a5f0aea34448318be10f8627ac4598ce298bb05b42e7802b14e2355c380893b138226042628a611efe33547ea8c5d02c72fd40b14c5d8e0235045c086c11fb24a025cfccd113ed25be52285cf1aae24ec4c0819712de185c5a489310d322984155903302e63ca24b7cf11148a169434487b102e229845098f7f091e1c6466e40eb8b56434407581d08fbf297c2ee8a690e0611f493c86c114d21d2c3a68a5f138224ec5c185d70aea2cf442b8a690e0611f426b8b5b145a084437acc49008d003e18f858b0e3625bc3f6875f1772307c48481e30aca3a5c22a82f7001d1a1666b8a6286bf19a4080887a864f1d3419341898ce6432a046ca67148a29845348a2d0bb206240468a132426391464b83710e121b0c49d89c121ee39f439282c9222902365378a6114ce17645168a69011a29c4015882f14ca18641af859f01a627dc4828a5f0d0a1c6c026838714c50d7e07e8c5d06fa0ffc6038793069e06ec007408d94de299c516835f0f4a0db452e831f22aa1fc45328399011a1bd48758a6286bf299c537835f06fa20f418f91550fe229941cc808d14c61bd4875834f08a2115c08583cb03d11bd641e83fb07fa1fbc0058a6d0ea636f2046ca610fe229941be8c510fde038453689bb069e1d4c1fe848701190d7e5308a6704aa28b4534893b1382297437a8a6306be0e044fb8d1b08fa3efa1afca610bb231440708647145a29a464b89c11302302453586f117121fbc84c835e8deb299c4078a610bb228b4534868508fa167462486170c3227dc5328381020643ac1a8895126111a1652e825514ce24ec4e08a5f1a3627dc2b5c381064b17bc1cd418994ce291437a818914ce1bd45098a2d148a1e941b68a5d064a29c433f83ff1066301c5cf8b58864b28b41b68a5d0f4a0d5c5308a69064a03840818684864b456c1a88f2514d506265308a69145a176464b8e4514261ec449d89c1130206241098851117e15ac0668b61065e2b8430c83bb185e299420d8d1b14be00ac4fb91ff14e20c947038a6b14c61db43238f408ad727045308a690e0228b42ec8c97127639140c4821318ae082c3d8898116663f3c2ce87df0d82321c62486170c321cfc4fb8a6510e20e0483c856b14d630246c880ff23c2432a2b5c76d1b262154110856b14c506265348701145a298449d89c113022ca436285df08ee22ac1478b33003e0624672428f819a0cc20c4ca6914c232fc52f804d07022ca43a6873f10b629b438087b1145a24ec4e0803108360c94535897f051e07dc110834d06a221bc8f080ff0e6e10543ce8188864b01341c08719273a0c9237aca6114d217645168a45127627044c0821106e2380c5388c9706de38445318d5b0c8e033430fc9db06e208443808f91197e1b143a685df08ee1bd443e88d50c3d384653482110e021ec41b789f71c0e2d6c52f4e07820617bc75a85bd1c0b123c33a4e03945a0dc48208a6d14c2276c5228255127627044c0802b14ca0a9c53382910c32325c7408ccb0b3a2d847008a630dbe29ac6e386f49c0334b431e82af03362ca407a887d0bbd0a9e41882a7191619b44134847a3ee1e748bb417184aa484c5348b29145a298412a921306e20cc40668ebf1c0205e453489db127627044c0806f0e9a211c11281709c03484c4ac8a2c97cf3bec5f38cef1ac925ee36186c1041625ea6feca530e0229626fbc7f3148937ce2f5890e899717b473c44c7898e132c2ce435f974241ba134c35f04d137ae9999102821b1724086454980ca1522377c6ef203d1ea601587a88d630cd43584b238e022c8a36fc3350dbd37862ee8f5297c3178c5f0425d8b8a09722edc5db249d371e3778fc482cf1e14710412f8dde04ba0adc7970e6902460ad809082c3058404841098212024206ec0dd0121037e0b38090816302c404840198032037a0b5c01902d5005e00b816a989317846244dc58cce16da6ddc61921792c2641c8c8b16112bee0268afa9b63194c6d6c0f319a936760f18f749983330451544119c6a16da17cc29f05f10a9e6458411054d365e3b68cfc9a4f116469384529aff)))) (q (q (q (ReplayFast.packedGroup 6 0x29a4383847d0b3a31242d080cd054630bc3f887ef0fbe39f2151c0650a4a14744bd8e911a1d09ee2f68536839728b45348a6100d2297c23e80d525c506263be8b8c82e30dfc589406980d20624535871514de1c6450981710c55062603486c90732299400a81ca811b162c7f5800f9012003a034c18914c601a4535893b1382260400a81cb14ce02345168a6914c22994477810d005629c432383e8831301a4535893b1382260400a8a67011a23bc0c4841b14d21bc45168a61052243e43548031192e2194100921311820eec8f1832f0bde30dc1c1804d018603340a481430af6185c22684451ecd06260348a6b0546005404683350df6297453384c514d206242f78a6113ee24ec4e08a2d24a2346a0c4c06914d60a8c5388015011a297453486f10fde29b43f88a65066a1bec47788990ec61db45378753145a1cdc2438fdb1ade49444c3822101c2284c13d85bb05ca062215dc1e510820aea29bc37f0a6d0d9e3a9909a854700540158a6503970234533893b138226045168a6914c20a441ae86f10c3216742cf8b610fea11fc06a8af10af643e44328fcf1cfa22c4119897f215100fe01f81cb104d01a603482a314ce19442f7836714e200ac5f54651978612cc4228b1686cf01a4151808d178612cc37382f5044217bc4fb836702ba38ec1a08bcd01c22e8a151c4b31be501a600a806881d740cc2ce8b611fa101a60348a710c56298c53385cf0c8e03ac53785a9091e3a340ae40eb94e2299c531864701d501a6315806914c60a8c533865102b90a8e41c85e5054501a6531833514ba0d8c0ae801514ce194453886fb2016191c03488188ca300ac3cb8a650dc218be2478d548c570054046461f8aba2bd22ebc3db038610b21bac375008a0c1c0e781250ca2267c7c2832b015d1736326924489171c0c2ba8ce324ba1f0c3ba848a8b2f1c0c2ba85d70c8e418c2d492430d3a3aa43ba81c70917217c2ef44138966375a164ca5f0b9a298a160c1e506fe115a151c66d178a44fc86542978e362c3a00ac01502bb0b245b4401594d2057430b8a61052e29741608a71106228b41538a4506b213d4537906914be3a6c3518cf113ee3074155893b1382260434481711426005453185c918da1aa462b8b3d1122074c932885f171229ac38c8be6802b20c4333911b002a0e3c209415d858229c4418829714ba28b41538a4506b205744e08981101a0eac5348a61054625641978af1029247749858b2714c50b060ae8e3b058229843508a2d14d2187c31542c182ba38ec316829714ba1fc44e08981101a28b41d58a6906da29844b7832f0546298c32e848b02910a5e0ae883f052e29c471d862d256620345cd83c90a0e18bc94a90ca852f20fc392859682bb1c943a9875b163a1d6460e815d107e078c5168a61052e29141ae82c114e2165e89f8846858338ec3f892b312de298c32e8d2e852f05743ad8c1d107e28b458e81e314d21cfc1538a711c764acc3178f91219634d4509415d94ba0a5c1538a711c7629a453082a3145a0db40ae8cf114c63ffc4fb429794c229144778a690ea629bc344873f163a05b435182c110620a5c1e7833d04421d6c8398b29242628b43608201138226041518c2f2386297c5318d3904f50b065378a5d0d822ca452289c1130229c437d82c11cc6405453081a5023211fc7d142978e7e29a43518a4511de1d4c5378a5d0d822ca458e816d138226045168213052e29c477d8d9914d6298c4c28c6d1f4611fc530429794de24ec4e089810d121fc41608a610c76122c14b44f597561e1c3a98b6323c22ddc20942a38c2e24ec4e089810d122e7c3c88b5314c611f42cb859b14be28b427a89f723c61e9467f817d056e0c445c187f10c0229c405c88310546038c52244f589ea38ec53888310cce005463f8db3219513d6516802b0cba13d45384b9f8d4622ca5a9c6a30f22298c5cf85dd197e1684516832b23c617b45a94b9f8f22298c30b8a5f145a2c9e62489f7164e20fc4188a5d14e2187c24584f4964f17ac5938a711c7619747ae8bbb0c1e078460b4b278bd6199c88d902f1b662c9c2db4b53927627044c0868902f60334362821304162e0c62b8b330fe217fc2318a71091e37123c8c6a3127627044c086890b921e4493c85a10d8a1b0415c8b8318ae1fc42fe8a710b523bac418848f145a484c1058b331e66127c52f8a6b24fa1c646a947918c2e11f42cd8a5f145a2d4c1b8835d06da1e945098a4514ba17c40f2883f0f221adc35e8d35037615fc8d14b538b9227044c0896f0b8e0cc43f885fd062229c466a80f1054e29124b7c5c90b8e24ec4e0868914ca00ac8ff8a690d461aa40ae8b830426401c362415d8b9200ac8ff862d14d21a8c53885c7138226048198b610b3a052449683ab0d861cfc406861f0c560572354c8b31c851a8e37687010de21c1c5378a6b14be20ec3a98bf68b8f035463744f58fe629a427a85eb0bda297c2e389f689eb203c8ff8e3b0c5618b430784f5182e060435b87fd02b913d65dd8e3a8917106c71d880f23fe18b403987f314c2170c2f0930b0b9227dc5318f491ffe18ac5358399148a1bec928848b1426013427a84f10b163812350c7f31c7628b4530883f10762974537836d14d21c0430f815d0b86178498585c913ee298c7a48fff14d62914342c76d1131057671d862d0fe6) (ReplayFast.packedGroup 6 0xd741b989b5137a26c418f83ff0581120e2418e6909491da62ec8b610ed216725e0c0df074d2eee1b88a28974715b431f8696929b04a42ce4769992e3f3a158ce4f14e1053656f870115962ca4360814d0562290c4f689ad1dce2a9a158c625154d053656f87010d82053423f8aa6829b2b7c38086c108da2ca405c841b159627b44b389ad14860844105821314520ac462b8861167a15a42ba856d11aa216454b804b154e11dc578892d0b3e186434586950ed22ad4251814d15b21c6425984ef009a28341b98124829b228402d8d150da6217c4388237029a466407681a88ed316a42d580ef094a016c75644d9823a06fa192c6431b75099e2b68769164502e605c8acb1486488c95c8aa714e22a141d69037141a0cbc0668ad3150a29c47508e9d189e176412a83ad15be27b44b389ad0e020c9c105892d23d2167430b86231d0e253462b88a316661b0439f826717462b6426c838106492e8e85b88e50d9e127475544d984aa2a143648d91064b296c35889390471099e6c38ea28173210c565826701722a9c2ec859d15962a1452192b91d362b4c2ec8b6113da26b4496832d07564ae45658adf14862b4c19385d916c21c0456e838d13da259c4d690690d521674678859f192e052454b8af1141a036c62b8fcf165228a4438873f0bf6366c26c833507020c945d144d994b606d41428987124607dc110823327d61c6456c40b995a62a1456f8a430e821c944f689ad06da321c5948c7b01720cbc5788aa681730e3405c8aa684cf2b7c30b8ad3071a2a144a68aa714864ae426c880d04ce2b748f480b9196113661d5910b09b232c48f440db84221c3c1b880db068f219443088c110b20d1c1dd4ba396c22b044f689671c022ad226cc5070eb218c426c4b7f82060d54126800b15db17b459349698fe629920c7c2cb031e01ea2e2cd790b8a11b434b8ff50b511c2e493870a928b0e8438581b505e61b8a493c3a1080e101400549198136025c3434767904a387c411452f957e1d9c55e44eb8c322512209cf3b15b1051671486f100822b62087c10f23f2183c309855d0015043e0b28b7e817300ac094847f08fa11b43a087250f62106c1d589ed12ce26b452183b707723e4405c8b2918ae28a427b892d1156104c48c8acb1086331456c85d91a361c645b08a0d0c2e013440684ef0a5e13aa05cc02b025211fc23e87410e4a1ec420d83ab13da259c4d683b707723e445148b29065624b44938acb1086176468d8b61141a185c4068d8b0c1a184c7e3810f028a37a41c080b901c2373a493c02b13da259c2fd86890c5a4b2c5c190331569104e34487410e4a00ac4f689670bf60ee462b8b83165222ac19589192066167c56c8ab50b86104a48cc7411e7646740fa872a85b71c6461442b18f761f0c15882db1675123631e864709191c4638c8bca8baf126453942fd8bce18f46968115055d036e3a68b28808b28ac5078045147a036c660925081b7036c51b8a0f008a28f44f98a2b05fa28cc3b18a0f147a28bc4cd8a2d0bae20c45b445d7945e283c51c861919c218ec5af882d15da290217ecb071455036e0228a3d141e00ac66092511455011602289f3145e28ac06d8a3506c228b46b482fd14720dd64188b690f421e8c180c66d24aa002a17ed0711469036e02289f3145628bc9888a0f137224cc4bc80db14820c1c38782fd060228e448c81cf22260f6c1ec83d1133e0dd42eb871102f218742cf8a328e2302bc7948f3f1ad5175e259870f00d60adc11089bf147e216c51d437593e628bc51c81cf148226e44998a310e22249c79f861d06e90c0641891c106850bf66b4804481b701146b4878d105e2f1c8e0896902b9011651b8045145627cc0158a43172a28ba022ca0f145628bc9888a370056290c5d18763198227cc4dc893312f228d488285d7177628e448c91131e8a29041808ed5146201140e78f45024604942148d6d05fa038c073817910c63b2406d45d7941e28bc51b802b148607b451a8a2b26222e8c3b18cc10d9227cc4dc89790b862f043928bcd14620114389914b0bae29045f381cf1e8a048c6b682fd01ce30b25f3ca37146a1d8c0158a43147219743a987371fda3bf22ebca2f146e00ac52189b9126625e418387730eea39bc81885d710be0eac62b8efd0a2a43f25e6ced50bd629048898a38978328dc0158c98977734945dd4ba3901e33043f887f3193228dc51688190c764cac47e8299078a1c2a472c77111c92e7e17b925896d32094411840b0cd92d8e8bb8b7715d6002a5a9ca0101a62a6a593c66917812c5e36982e10d9d2bd668c85b68cf717bc02693e519e6076473c8e33001519e633c867a94cf210418f89818b163d624b7c83518d623be336882291a31c1c26b48bd8cca19a400548998e2e09143724847880e337a422c837243d1f7e339866f00151e963f28dbd0f5d1e461c086e68e0716f42db810112151636299858c8dcf040c60446c787f60ff400546a38cda20a2350c7150b021f8a328c8370f1a23420b5c16b0366005a0b5d2c9036605aa315c31b1eb1031e34b86990a3e031a29bc76f0f66490445e451d98ae177c10986c6839730e41a6406980d2297c53085dd14d211f42ce851d039629c40158a650c320054533451d80d2297c5308a2d14d2084c65f41cb9302270449d806914be29842ee81cb145a)) (q (ReplayFast.packedGroup 6 0x2944f4809102ba27b405389c515da0f3c093878d13b9049e046853b21a60eac1cd83cd0741029e4f6805700b201f403f808100aa4d140468221106e19441fc89e71a1a4672048c53b011a08841cd89bd012227040938bcc812314ec0468221073626f4689805700b201f403f808100aa4d1404682210122279c8ce8763073638c46578252812302944f487850122271410789dd13d902460468221073626f429d80911382049c19e89ed079e20dc5d4409199ba26d438b831f0eaa3a343c2808d047e090c3ab83c100f6029c4ec86e313a2328489e809107ee075c74584d8814f21040f187eb0f5a1ffa052c05700b201f403f808100aa4d1405280a712de1f0c3b1873f0e8227944ea89e113ba27b4409853b073626f45ff808c93bb023466e89b5048608841cd89bd0a76344c0468825105a20c48a489d90dc627424eac05700b201f403f808100aa4d144b78763011a0e6c36483cd0e6d26c665389c08fff160c005408d811a27246ad87fe908b2c9440c47ff93ba02344e4884513991b8e2e78cf2811b1b8c4ec808d13c233744da8b8513a2173c57d929c8dc71ffc4f486e30ec627744b7c7011edd23be10789ec8dc733744da808d13c21c6437147ff80ae020402c807f00aa01f466e89b5011a278438c8f95268e33bc2c58719106a1e3458788ee811b02344e2896f13b2083c3ff89cd0146029c2ec8d0e841f0e6c4de853b041d25be4e2839b137a14ec4b789ed041f0f74107496f938a275429d89b116f50c0641a896f18d61e4c18049d5938a27a44ea86f7073626f405280a715da0f441ee89c113da20c43e0876316d127564f486f7138a0e6c4de80a5014e2bb41e783dd13da1f043b189d5105926e618f8b36811b0294040807f00fa016402a80a700ae26e49a286f1011a27a43e087630eda27b44118c2d13ab18ec8c2408d80ae016403e807f010201544e689b919ba26d405180a70e3602344ec85d90d3e185c30c89d50ffe440467249b9907a20cc4f489b913d92f363ff87f91381003e0078a66966f0e0c61a49b9814a029c4dc4aed8a76083a4dcc76d0dee1f0233dc09100f50e6e29d80a5014619ec4e289b9085a0f3c1cd8cdd136a0284051834d06aa0e045e3439b87362bb44f4439b80fa01fc02b808100aa016466e89b5048a279c11089b9073620ec5d589ed139a4d14378919d194a1d8c4f28d7d06cf1c6c2c5836695db01f403f80570102015402c8cdd136a09144f3822113720e6c37b8d39166e361a4dccd1917f20e6c33d89c50a7633744da810315da132c332800b241a26c61e7820e873719ec66e89b513b226e42e185e70bc6173c4d889c913a20e041cd49b98cf627144dc853b19ba26d405280a10146395457d89d1085a0f3c8758bcc978f03849f9467b8cf62f1c6708d199a4a2742670ccdd136a43ac5fcc9b10bc227325e3c3f307fe362a33dc05700b201f403f808100aa4d145e389ed0cf627645fc83f31a312fe64dc853b17f233844f44bf999ba26d405080a318722f3668e89b0978f19ec4ec8cdd136a19fe33f866d1a6119ee5e3853b0142028c053867b01c2048c4d8810313a234b45e687fe8cf72f1c66e89b506fa020403f807d00b2015402b8c0913ce1bc433d8bf913d919ee69c867b13d12f1e2ec89cc8cf7028c0538d2f13622f1c33d869c9a5f26e429d80a10146179c68ec12501a62732679ce5515f718f432387fe91a3199468e48458142029c23e88d08a7735b442289e915f620cc4f6853b1aa633866cc8d388a7714ec4ec8cdd136a170c2f385cf0bc626c44e889b913920d7402689bd19e6040c73c8af703b226ec2b0800a95f726e4670853b13b233744da837306ba26c44de8bc71caa170c2e785e313a2272408190eb08762bea670cd531a5e14ec4ec80a3014e2f1c67093f513a134e66d98f6e99c314ec4ec8bc7108a27a40518ce11cf217bc5f089c899c333744da853b1a7227b466e89b5020626ec3ef8ce09a730ffc6988825020a159450b8c332305211629d89d913720dcc4d8835d137a21145e3c08100fe01f402c8055014e015c31d8d3113da191c4e889cd020639e42e085ef268a123c5be89c8908b395433dccdd136a178c33d871b139119ee66e89b50b9e178c4e8867b139114ee5e38d5281f7162442080fb080619b400586b90a7621125e3cbc71a5f34bc4d84bc79a7233744da89b906da27140f28bc713d236647b787631b6627b441c83ff1a6a1a8a6d9c76319ba26d405080a70eda278412286eb1796123c38c84d51391366638089dc978f26e41b689c519ba26d442082bb178e0fcc6c5cd1913d9361e4f682a713c935f64e487071f2534e669c8d6d938a0db44dc4d399a7227246adc5dd139934e669c8d53937a0d744dc4d399a4a274466e89b51a5e26c40268f649a5f0dcc4dc4d258b92273268cc7f31381343e30c869e99df1fbc4f64ce58fde4d1a670c7f113a933764dc837100ae020402c807f00aa01f49a282110e123ac2212c0a501460f442124cd78216451a668c6eb228e0d420a2c1450e022b7a374c6e90d3131be56585d9154d317618c807a962743bc56c47c783ca2c4c2c18dbd0fd636fc82c87c698730c7c42082c0986f20e463c8839185a44fc3ce800a985b209441184010cd92fde9c38cee97d744fc4d78c7911dd2f9e38b907e979b191c34e4bc786e2) (ReplayFast.packedGroup 6 0x4c42144cef8f6a2394672c427033a10ba671c73f185e2ae2670c53b1c1533761b1832f20d635bc6f185b901663c6a655ca070ad62a42477c0e711dd227634a842f02fa2272652c79f0cf10abe31e82ae992b0e0c6ec4c77a22e307262bc31f26a11f7637890b30fb9313651f80d314113116059833e8db301e436c4c358e6e39243f44c1983b603fc0a04bf98032022a5fbcb41147d2fce42c85b8827b070409e4be9a25219e25ebc8271ce22d2a0b7c0b502de053a2cccef10b320da25e6c16107452f1e23f8f50978340c4176c57700ce23b2029c2ed00a52e1e2048e3097071a3c21749ef93de2b220c2c18502d52dee4be842e8ed3033406a876880ff0c7c38b807f0dc12d3e2018104967f2df43d98c2e967b2a0c1b18a58951b2a349e48ac4876b28045328373076926f616f81a313792cee25a8db684c300ac130439f87060e7a59bcf2f11021d9a162c1ab0366050213fc27f058a0a02599ce33099211240d8814096630e046d04b2591ca3ee2589c7730f592c3e1fb89ae96172c2c6b2461f904a187c39a4b0b97ee3bea09dc767171608da07cc1db01f204ea582cb9b16152bee0de8dc295e31944480875095db1d0453e49ef9a3e2aca4f6c08911760c2a1a4c349018127ae045813a851b103c14649e98eaa3dc24f2c5550b8127860e3897c93bb026c1be86c717d127665898ad293ab2f5c56649d1947e0d7452b47478e8e01ba4e6cad3233a2b623cec7710fad0b2e817911b0f3e1e7464a42bf857e2cc416589271782143493749c9909e219436749c59576270e61f8a8a8ed31f9c26c46cb8eaa136202ac6cb1f4a1b12019c03300aa1da24e0c0551c95036e02a80da868f01541a342a380660154151453780aa00cc29b451d80aa1472063c03300aa031a075c055006603aa472c03300aa2392245c03300aa122a2cbc0550066165a4bdc055006625ea4dec03300aa2fca2a4c0550a9102b601980550159177e02a85de936b00cc02a91c48a9f01542a741c580660712018c055006126c602a803318892276019889c898700cc02a84c2935b00cc02a8fce84c700cc02a826286230154019831080df015403749a980aa450a338c0550ce1063601980550319269e0198b868cb700cc02a865a84d301540198268829301540198148934b01540198ea8821b00cc02a810c841b00cc10649a180aa4692074c05501d11bbe02a86ee933b01546f54009806600224ccc0551675265602a80332495264602a8e7c931b00cc02a8f409313015491b4953806601544a9497d80660154671497980aa00cc578497580aa2e0a2bdc055006615ea4b8c0551a3521ce02a803310e525be02a80331f4502be02a80ae925b00cc02a892c92ab015401991c292a300cc4aa48ef80aa00cc7db48af80aa270a432c05513dd218e02a8e8690c300cc02a8eaa90bf01540198eac90a700cc4f5485180663ca2426c03300aa3932424c03300aa3bca415c03310911ffe019884c8fcf00cc59947ad806601545824767806601546a0475580aa00cc42f47138066015442947038066015443140898066015404446e380aa2142328c05510c9019e02a80668b730154430453b80aa2cf226cc05518ad0fbe019805507dd12a602a8b4e891b29ec2468a76884b1594343439b8fd24544190414d829a2b4a1a2c3451d1e014a1a2c73d0aba1a0c4b580970036093a172c719134d0b6622388ae806f20dc62a803685631fcc0344229845208d4511426196022ada121c2e50b71083e6268ab283af1fbc55e40599c760ac201cc7f914e100de415800a806b1c346554033933a263401c897100b225d410789a1006e00d416c8033131245c463b897c8073263410789a100b225d416c841513122674019c5dd006600e41cd405980b226b40eb870f13521c4c4c4898d041e268416c90050fde26920ebc24304c225e202cc97900b225d40eb8991041e26841b886df0689016602c8999131a00ac4ca861912f2075c4c8820f134233c44b8879112fa0d741a2405983ae26444c6820f134200cc01c86671e9226242ee80590dda3b5c4ce4059931a075c4c88979041e26843338f49131201644b88373084901662f693bb00b110962ee8033006a3e0a20ac719096617bc381439b8e0e3b5a129c8251046478433c40fd81fa19e2121c37112f108fe66387e6841f4ccc378899c83af00d401c90891319049e38a8c1905d22ea2072ca4b0b922932053ca990c322aaa052c951082a0bdc07240a3a4562a242ee8a9881432bfc51c409185420a640b081570a0a01ea046c0970132249c0da40818e3641fa03fcd070aaa1faa03ec7452711016633c9168804301540108e770095015e02a802100662cfa02ac08d13b2015c02c807d00fe020402a934501221bc44f08707139214ec05080a30dc6274425989cd0bb2395431d85b70b8217bc5e3408d80ae016403e807f010201549a280910e0e272438089e90b16023466e89b50de2278411f82430dda0e6c41d800f138a029c3f187530eba12a405281270ece2512093c05700b201f403f808100aa4d14048870113d220ec66e89b50e0e272400789c5011a08841cd89bd0a7626c2052c39b137a14ec1d5910b0149029e02b805900fa01fc0408055268a024438089e90de227843c688ee814b10944e0409180ae016403e807f0102015404893470fde))) (q (q (ReplayFast.packedGroup 6 0x2eac1f9888a8867210451b835d06e20dcc5278a1d140230e40f2843b0d8e2c841c4c841176a2c1215ecab908660af455f83891082111428084410d4e1f6c22a4501888a0af455f8841086628dc63b880d0e7e2ee40f18455063e3e4450e4445857a2afc4208a3707562e6c2c4875d0fd20c7c67b8a1c871321041c48b9b0c6a16243ae86b9088a1fa21c4c841071211045dc87db1be911062c488411d2a2c143f08f4a8713210463b880d12122ee215ec83f057a30b463d42bd907e30b45608969107e2a6c15e87b108660f0c65788fd07463074406889b163a18ec45e81e310ee2aa422a8cd51bf60df41c186da85830a7c14c80910016140485a867a857b20fc616843315820af4355883f0ad21ec42a9845503c61ab403d880d0eb62af42978b2315710af63d88569107e0af43d8856905820e241898b9b088215f2351c3c312d10e2641f843312d20f0c15e8388858320fc2b487b1086628dc1608a1d16c62b044b483c30aa62ae415e904108aa2af40f188b700f50b06160883f08660df4366858500a2223c351857d1581223e1be86cd00f20c4c1208d9504f11b3641f8b9b0d9a11440f18c5c8afb20fc2b487b1086615f42c285350a52002c54581dd0e1a1cd422b852f1d110b0641f843306fe07941608453162a0f0c445c969158110ce51b843306ba293c1ff83f300b110ee41f8637183a18d41e4888e886710dc219843b11622afc44591de916310ec21b8ac1079e1ec43558e4f002a18141f983f5149e23f460e889b067a18ec110821725ee2aea44dc83f101a1ae40f18b1c8d570f0c02c443b886e2b04219843b07ea01622a9c6350a6a20321fac3f5113510ee41f85830afe154c2aa857d15162e6c3f78abd15722a6c4d1873508fa01ec39f90ef03c62aec59a8458886f20e46164433887a30b456084370ad210cc21e82bd0fc21f6c74a42bd85f62afc0aa87c30f821cfc297880d0e6e0af460e4437887610cc21b82e9087a0f3c35588b1185a2b02458c7ef157a37ec18c8c1d0d72025431d800b042e158455d86eb04d61b82355c6ab05d219b4219843d18ee2034445c75318f51aae21d8437087a1aec35586b890eb2aa45278de71401179641c85e5227e30b43d0800a8ea32a6c5ad8a8a8d0b161458843d3917a132a1e8c0f110c90ed61ed87ac872f372419e42758dee1a1212bc1f30f821b3c2a087ac81b30cd450e8b53070243ac6c88aa915761db4368904d01b1061617882f512c20e840c2835483331594122879b139e0d520a8c831054e2da43d488270f4619b206cc1f1027502d61c6841b016a2e3c56083d1149e0f4c1ea83cf189e0db41d6832f04ae1ec44a7815d054e2adc0aa80d9085e31d41838a1d1572082c0a8863b17c209d40cc8a8a82a337c40a88aba84eb3cd46894199956e2b8c2f3856b1401054650e8a4f129e20b414d91370ec6002c3688221027608dc4db898511420ed42ef40d9816a10841b683ad065e05cc1c6841b171e2b041e88a4f02ba0a9c55b87f707a60f541e78c4f04ae05445458275071a106c05a8b8f15820f44527815d054e2adc0e78a0103820db41d6832f01860e04598856b1b9e170c55480e101b216aa0a8c94f195215d415c87c10ec620b431d8d110a4a136437186510eaa23cc480854d0c522df43a840b5989e0db41d6832f04ae41ac214842705fe1fdc55c8173075a253c105870110ea3e241cb8199016a0544445888d110e1ffc37185df08ea1b0243ac701129e22c445586510bbe1b0423f8a9a909310545004257871a016455f838d04ae18ec4e18ab70cce27b45544257957e0eb41c6836d10922dc452783d113da33cc627832f194e324483584271272095c0598115117121266208b71149d07ce3e087bd0572147c29d40d98b4a18ec53283ad06da2adc5718e371d3e19144f68abf01b20f3c1e98849105a1d8c0f9842f0d1a1a3c0aa901a83e729941e9836d075a2adc4f68abf1d3e16945718305084207cc86a8a9a83e72afc4a788510d3e218c54d40d986da0eb41978c4f09a241ac2138eb905fe022445880d9016a0e5c3fb8f8881b31c0c446875510ea253c06c815110c207cc1cb49ed94ca0eb41b687b11a1a18ec02c8b711ab235b45278abb156e0f44679852b24a2191483589ed084d35b6532883b083613d46b64d0d94ca106c4e187f3156e2b0441d84f502b9270e5328d7d13861fcc6868ac09afb16946be4d87882a2aea6beca65075a0db43d88c4f065e1fcc7508ac11a1a293c1e88ca7192241ac2138eb904ae24e405988b981ee0c2c45c888293871a241d68a4f07a20d8c20d894f15522b8c74f8c4f065e329c21382011dd608840f8825712720bec50e826312e6270a686c82f1a1a20943c3815c9a1b28dc14683cf105e29941b683ad084e0bec68687531adb1fdc55e4b71a11a2dc41464c6b88123b0c2048689211a13262048793142e13240db8c6a9ab7102431d908c9aa71c243788a1d0e5e2aea6a0cf49151534e620f86e89a5f2b640158aba9a4b2ae40158ad29a3f03cc19f8915834e33523fdc9150ff534762d0927901ad346e14f800a87e302241f84d198fea295a689c8510d39343e1938850980f014c39b4b4b9696301a686c91b16e1332662a8d0c98d73d0c664835498ab3154635800b0cf24952686c7530f0e187c4114d07943a00ac5144cf387b6) (ReplayFast.packedGroup 6 0xf845c7910b1572055451b851501b20bcc0cc81ff029240ca179d27901aa1afc19840d9953603ec53c8115155217244a781630d861d5406c4173953603ec53c811515520f3c2e487b1003a253c179880d104e1cfc56086d507be0f8455c815502c61d5451b86c301b3084406c817285e70f3c00e82f285a70f3c00e82d305e7307441383cf01f62b045c788b718f50b4e55480fb14f2045454d82d323ba10741d583cf0b921ec400e8689101a1cfc4138ac107be0f8455c815508fa11fc0b189e90f850b4e1e7801d05a60bae4138ac085a70eac30b880d0e7e03ec53c841d15362aa408a85c9204a1ec4344894f07be0f8455c815502c61f0c3aa9029146e07fc28e411581f62afc08a8a4f1536007453c8689129e20ec5d58ac1057a18143f78a3715723a6c6a982691552132c5008b530bc233c471586a912e909a674d85c90d5206640ff903312aa052436183b7132107fe2cd8e2b12e906662ce86c5042625d20b9c5c9206638ac2d085211d3613620b8c10b0b81045651b80fb14f20d8c55f8a9b0d12253c05a8a6510762ae41808ac107ba05c454585dd19c611f483581151d7505c607d8a79016a29941808ac107ba2ae441d8363066a2a6c00e894f0b1605c4972906b01c22ef455486db0be21acc30b8c1d100e03ac3159105143905c62c5883b153600742e185c90bc235243598aa9140207840ed880b11a216ec0ff816b23f1045697283ab221610a41978cf30a2a04540b98ce0824f29e452783630dee1b543b690d10d9e0cfc13a85a7155100761a382f3149e03ec53c82d3158205c40cc8aa9024e007431d8ab9153628dc7bf848f05d60d9c54589c508fa09a46848a1c86cf05c407d82d3158220ec0cc8919003a162c3f78abd0ea60d9c61a434783320d1c55442f383322aa417983478b922a6a179c2d3158203ec53c83dd06c60664554801d0c7616a419e848f108a08843758aba82e305c456082d3824e00744a44171957e18ec07d8a7902e22aec3b690d1149e0cd40b88abb03322aa431d8abf0eda2fbc37b80fb14f21a2454d85c90d9e16ac25086d1213224d438982bd11da0b4c0018eeb0276167c2d08fb90a4215da169c4a1066a253c074886503e233fc51b42699efe335424780e10dc21bac858822100da293a0b8c0fb14f205c455f86c901f629e40cc8aa9003a18ec3448a9b0b923dfc66a848f05a6293c36a8d5721a22db40799035204e1d9c381900b1716225413481d3047210b40f887b516522ae2169c6eb0442091455c8a37143a0844382419981f629e43338ac1117a049c00e8a37016a299465781d6824f007431d80fb14f20f3c0de819901360bcc177812705a62b043438347149e434410b852f157645744b542d38332102c169440f937e0572169c0fb14f20a5e0c28a64824f06641e78417103e103c52782d31516162c14b8127143a494455d42d3803a066420b881f0cce2aa455c840b14ca103c52780fb14f20d8c17482d3079e18ec4a784c50e0e174c64880f301e210942198a1d0e2e2712219c0fb14f229944d58a36884b3ccc3f2873f072e1ffc8098766882f066456085090c090d1e2028968833306f41e7801d01f619b47298d7b1582105c2ae856103322afc3f78db915790bae38486f1143a226455d419981f629e41c6801d0c761ec415e815503310af607d81e382e229e20ccc7b11582253c3f78217157a2aec3758221048a1cd450e873f163a35ac737816d157201ac3608f910a3602ba00ec56503c61d8c31d801d1582199c33687950f461e7c55d8abd157e1bdc07d8a791552253c55c87411bf2363c5458a1d030a29940a88a4f190e2c8c8ce86cf08da15a42478c250ce1061605a8a36803b1d8c00e8a1d030a2afc55c870f01f629e41bb880f129e393c51b83271f72333484f82110a3e2a6c06980d516b60d1c1964185943a03ec53c87630c76253c0c28ab90c0a1e143c589af146e206454d8abb117a065c84f83df1e7a1b3c55480cd10c9061650e87091571007671d80fb0ec618ec00e86d5103100762b287630c0a06140cc8ab9003a2aec8ce81bb1bc905c61b68a3681f70af407d83c9107e05c20f1c2f712c905c60b882bd01f6078c21281b7176201620f1c1e302e203ec15e88bd05d61aac22a41e382e20af407d856503ba002c178903d00b105c607d82bd104219b4178879f157a05c41d087f714c905c61e1911481f703ec56082bd1072382461d934b02b903ee41f81e301f62afc15e8a3702e228744b483c3101a2ae460e9041157a22dc3ea855f07e905c651b84330c2e10ec0b84433907e078c40683c31c75078e21981e3163a1812219c73f107e03ec55f82bd0ec610cc35c856902aa1eea219c637163a075a07dc2bd01f61f243e588410eba2ee45cd863703c6115435c83c985ee06f42b2800a82e32a6c6788a0081f728dc07d8a8b14ce28742c5884102e2203458883ab14023cac54d417181f62a2c5338a1d0b16210430b8c1d15360f2418e87ed0dda1c5455d8a37057a1d8c6788cfd140205c452740fb946e2ae438380fb143a08445ad8a9a8863396c40640fb88662ae44208a370a0220341d580fb05762d4c19740fb90822ae4280880d07862c1418f82bd05ee11042228389086203ec0de84188a0328dc30b843b1536358c5004445857a0bdc0ee89af00161e4c63d44419082)) (q (ReplayFast.packedGroup 6 0xd743f98701042600c2205c85113821a720ebc00d15760dec56087f314ca0f0c81e83a30c0a3774160893c8377003455d837b1582075c52787f314ca06ec63d41d7946e003455d837b158200741f78a1d0446299481081d687df003455d802d1c75095e0068abb0c760dec12b8c7a86f720cc8068bc51635095e31d800d15760dec560825712d10dee4198d6486a7007455b82eb8bb22a6a169c245088e1b1c6184257801a2aec00e8ab71c7218ec51b81bb149e00b48108a1d03af2d4c84f8ab883770f0c0068abb146e0d7404881bb097612e40b541bb86ba1704070834104421bac6ea82d882d737741d183a102c20a7c7294091879e0fd401fcbff088d003651b801d156e253c0068a9b0bb2024401f83cf07f20fcc1fa8ac1149e14fc1ae9251143a1fbc6b7833d157a0384119823502d6193464b886121f22ae20b5c3f5079e206410b8763107a0c7c3a992031236279201fc091001a00fc63d8833104a4d2c33c82f1207d00fe54d801d156e05ac55f86f701221764006838d146e106c4a7803f15821db40dd82170da2325c16f8ab91b8e3a4c32888c1077640dc5009021149e0fac67e89591332095a0ddcac1157e2ae40d5c63b0eda2a6c00e8ab70dee17644a7818513062a2c24785b70b8217bc0708a0116a60dcc08f868d0d1e400c3dd416b8122003401b8ac1107a0f0c3f78abd0ea637744068ab907460e840c386f1058205ac39a8763135e1b3c08e8bde8123024400e800d037608a471b8aa9153628dc4a783cf07e60fd4527853f06ba3dfc24f89a08123007400681bb04520f0c04883a3074206ac6ee89af058236e20d5c1d71581024600683c30746024400e800d037608a431c883d078606ac0ab845508a62ee403d889f0a5a1cd463d4091803a2adc00681bb045238dc41e8aa9153617641e186c9175e1d4c6ee880d07460e8430b8091168e0582114c83d07860fe4114908c8377007455f800d03760b2c5608e37042d0b2e1e1883307f24d2c114c825142e06dc5b241bb95362aa400e8ab704ba1bdc2ec800d071a28dc20d894f02e60fbc55c86d10dde0b7c3d6400d95362ae4006847d003a2adc2f186f1146e253c5ad82130376215c431859c83771bc45ad821108fa1bd43788b5b0416084c617847d0bc6135c269851f09261da42d0418588fa178c3788575197e43bc10882130b3a135c0568863118d003655c86f1146e007455b894f153617640c28aa91c762b0441982290dde2e2414b8a4f07fe34c45a58825032e06ec3b187ad0da208ac110800d14390a5e097810c845328dc5328ab9003a2adc54d81851c762b044198aa9222a2af454586c90836253c55f88030ea61e1c1ae810d01020f8c114833c830b445455e8059007f20cc0c28c7f18f200fa137d2a70611078e3df808a806f20dc01b86790f2a3fe201bc837205a00da0c2c83311b1049e7d98ffb053e19e208ac11517d2049c53c83ff10663bec55e801d10660ffc5a581b713164452093c127030a007408a8be915c62aa431d8cd2824f091450e8221030a049c51b8c9f157e1c3c183825f04222ae20c2c409052d049e08a8be9003a0d5c0938a1d048a078c1ff883306a606ec5a54127803a0ddc1bd8a7914020ffc5ac4115822a2994698818514f1045600e8ab7129e4e34204826f1ff61e843c6800b157e065c01e8aa915c60454054835506ae03840d980ff179228041d5844314f2073c8858a370a2a09646428b7a822b28dc7fd878d157e091450e84091be203ee55e8093a0822ae200eca3701f629e408a80b514ca049c0498a9b003a0b2c4188abd21c22ae42f58c10824f03ec53c8a9b146e0db4049801d024e293c175840b15760b4c2658bbd038228045a980e12639102e1758093003a3d22169c40b01260bac2f58ac1024e293c1698115153628dc00e8689129e1db42658a0119e2312430b85210d6a25d42b492a6881703ec53c8a3706cf0d1c54d42eb946e2a6c07d8a7905d60d1e1b68e9a85d72a6c5458115146e0b4c344894f157206261938346824f2b0416980fb14f2045451b836d012616943d88689066a0f7419f80e105d62aec093852b042e17ac0d28a8b031221ca175c093003a3d241758a8a868f177423e8c490b42353c06682a312e90bae54d8a37012600742dd8ab90bda11f46248a0085a7024c08a801d0dee1c346a08aba8127024c51b42bd8d8630bc80a82ec81b323f460e409395720af40498a4f01f629e41b68a9b01b2045455485c9204e02d4344894f064e13644ba91dd206633644aa847d01862d4c196885b1516036c43885f1143a40d41c08b31009a04fc0e080e1085a335432b897c857b2a6c08a8aa90b921ec455c81550d51024e54d80fb14f20454554836d0b92024c06c92e501e2409c3d88ab902aa1d2c2bd4093953603ec53c811515520db406c906b25ca03c45ab8c6d0b92409c3d8801d0d12253c29d8975112240cc0e9842d085249944be832b206a2fd4560883102aa024c4e48d65157505ce0d1891481b328dc07d8a7902e620c456083e107be0f7454d811515520af42e48689129e2ae406c83270e960bcc29d897510fe1eb466c8b6109c5036651b80fb02e620c45608a7907c20f7c36a8115057a0f3c3d88ab902aa03620b9c2bd079e0074175817305a62a6c07d8a79022a2aa41e785c90f621a244a786d507be) (ReplayFast.packedGroup 6 0x29e41458a4f0e5e15ac55d8e3721310a2e02c8ac1146e003453c836d003a0fa42958d871c6d09b650e871b0f6228dc0068a7906da007455b832d132e08040e78a01009a09b421382fb06160a0c6d78381149d09b60068a79003a2adc0e78a01038e016463d8ac10daa0f7c3978d530ad61d5455d904d1551099e1dc84d1065e205479a415b80b22b043f78a37003a2adc4a781151535046618d82d0822b1c1c64b8e45185e11f465f90690572312410888631322215c2ba935280b328dc0068a79003a2adc05a8a65129e2ae408a8abf105e016454d8c55157a17645548e4502b60464545870708fa32fc24887a70b42082c3b4415b801a29e400e8ab7146e02d45328115157e20bc62a8aa91536176402c8abd15720db44a785ad0b52069431d8d5b1ab2293c4a98aba8233003453c801d156e28dc05a8a65022a2afc4178c5515522a6c2ec8059157a2ae41b6894f091e31ac5278c6d12a62aec64f891727cd045655c8a37001a29e41b6801d156e02d44a783270e02056c64387411652082c207811905160d9c26c835304ce09b43aa8765038e2aec34e81150f6e317c5274367946e410450e800d14f2007455b8c870e023a4c2b988b308f64f5c3b28e1715162b8c4248aba851728dc006836714f109b645588df051613e43954119801a29e451b8ab90e02056c3a0840f1652082c6438327016a046413684030ec622ac46f828b0a321caa08ccab90e02003453c8a3702b61d0408c863b081e2ca41059041190e0c9c05a8a650f5a022445688e1114e0a2c28c872b0ec61d947fd8239149e34cc7ed440f8ed61f5a201cab90e02003453c8a3706da0c9c00e8ab7129e069c13684d10ec63a4c26c415b95721c044078a37001a29e41b6801d156e02d44a788711222056c55d84030bbe0ee426881cd065e42dc2178cef02f61ee436788af0d35100e0ad8abb129e007455b800d14f228dc1b68ab9101e02d44388911157a0c9c02d81b10f5a065c0e38c3b04da0bac1a2cf0b0d3213640bd8c8284db28dc0068a79016a299431d81a5034e3fec9728a4e82b7253c00e8ab7001a29e451b836d1572203c05a8871081a287443388e312222af43808327022a293c136834508062a2c27b85e302b60d2439f85190d8110361088f91213e0cb40bc85de88070454527880f001a29e400e8ab7146e02d44888871157a2ae4380836d064e253c13683451516178c1a4863b1be20f3c26884d90bbe22cc23d852686931a5c67388b309b10d163cb8a37001a29e400e80b514ca1c6417291890dc210345548ae3091e3f046f8426d946e003453c836d003a2adc4a7856d0aea15cc54584d905ca13440cb83d90f5909ae18386f7216e10bc67281cd10a22c9212bc3ab221610bc28a81cd09b1075e29d90a4837748c400541b18dee1dbc7d540c78d2e16a42a080c682c31bc41b6801f0416372487c8f350d8a148c4c84135820639e42e084b922c639b41aa8d8d026a0d240b08eb282d712bc005404999961ba4024842304c9024e9eb8480812317647e9857a80b320bc664400d801a2aec00e81bb01262aa407d80590136383a02cc00d157606ec0498aa901f628dc00e8ab900b22afc41e80910d061bfc0b58a1d0e1208447c8873f0d421d420b5c31f0e2e36fa048c83d001a2aec0dd8093155203ec5608091063e1a8c74b4091801a2aec0dd8093155203ec00e82230806299202ccab9001a2aec0dd8093155203ec5608a37003a1ec40488a1d12d20f0c8208abd00b21a0c25d85650aba4bdc6fd8735068a2c741f9898b03021ff422a40918f62003455d81bb01262aa407d8ac104ae28dc0eb87630a5e0b4c527835d0fe629941e180911bba09ac04c81b104da05aa135c00d15761ec400e8ab70d0644f4172890b25ee2a2c59a826b1b9a2f820ebc00d157606ec0498aa901f62b043f78abd03ae01660498aa9001a2aec0dd80fb00b2100e1e1811c87df185c0198a9a84db12e43758ca104da4a820ebc01d156e1a0c17285650aba2a2c39a873f006903ee8068678812706ec12b800d157600742d2867d106603ec1e78ba9104a3bec55f8763142e2af40498ab90e82075c0aa87bc83af28740068abb022a0bec5a78874812700740dd85a50cfa20cc0068abb01f60f3c77d8abd17522afc0498a3681f728dc00e800d157606ec2d2867d022a293c1ae833d044203ec1fc84030892158420740fb83ae28dc00e800d157606ec2d2867d10662ea477d80fb157d0f2686a88fe83af003455d801d0376169433e8115146e293c6b786db1066095c50e838303ae209477d8a1703b2119c1e1815c83af003455d801d0b4a19f408a8a4f146e2adc2e7835d067a08846b780f316ae106c4a78403079211242b090f315721b944df8a8b0dda1c5c55e8abf190e1e9c78b8be127ae27020ddc00d157628dc1bd8ac103ae06ec1b883ef143906ee51b800d1576075c1bd8ac10836253c0dd8abf1c760e340168a1d0e1e2ae420bc211006106ee54d800d157606ec554837b04ae3dfc2478c7b03ae003455d837b003a1cbc3c287531b72088c65b873714ca0b044c541d783762aa40068abb06f62b0412b8a37149e0d743f98a65082e075c54d83cf07ee3dfc19e86ff1e25105e55f8257146e003455d835306ba0dec56083e903762aa400e8ab70606106c4a78a9b1faa3f5c86a840b1572))))) (q (q (q (q (ReplayFast.packedGroup 6 0x130423d8cc321d606f421d401d80b201cc1b68e3f15d22dc495c847b0fde2a043a990610fe200344908b49057e007209cc02b0d9218ec039836d091a2ba41b989f9020638fc2e089b3091e016453d8a730dfa2dc495c8cad0c822a040068753073218345a486310636397411f405980e60db453d802b14e6178c37e86c906e627e471f825515d22a0c2ba8059020604e431d85c114ea123c4d984d5008e216444981eb0d3e067c64b81d083d7185c0ad81818c1a003209ccae900e60db41b989f9005629cc5418059020629ec2ba85e30dfa1b2471f835717c234440e086170302123c4d984d50086336c09c85b11bd2056c0c5c61100190606039836d005629cc5418e3f06e601644fc810f95d2111421d405994f61bf453b848d1b122c7c78b8be10ee21dbc0cd885280571b24039836d06e627e471f8ae90ad629dc246802b07321c6c0068a8314fa371c53d893f14ea056c1e4402b9c7e2ba4039836d06e627e42b5844706a20884039836d1c7e2ba41b989f90ad629dc0268a7b14ea043c2358a85005601640ad8386821f0e740398e3f15d216041b6837313f215ac53b804d06ae026453a848d15c629ec29885a914ba123c277846d1af2168430b815b0186003409c81eb0302062c087439d86a238fc5748241077a01cc1b6837313f215ac24686c906ae119c1ce834e88f714c452e446b95061bdc3648ea50da10e7657483cf051a101c1ce92b888cf0b14039435180e60db41b989f906ae2ba471f83510ad6111e57180e1091a16ac53b44258e32302413f933b0e5101ce2128ae9146a01cc0508ae306ae16ac0708350884b28bc1bc89f31c7e2ba42b58a31084a38fc574822106ae28bc1bc89f30206302492986fd15f211120dec1bd0ac20ef2222ce3f15d2090408185c122921f7c0df92b8884b2ba471f8a2f06f210ec4f940739c7e2ba4110824524a601cc51886fd179d01ce71f8ae9048a494c1108a2f06f227cc0398af3084a4ae476f86d0884b169401580591c7e28bc1bc89f3009a28e457183571a5a03845198619206634dc15742db8c2a0032162c36d058a00ac02c82530fea2a02162cae906da0dcc4fc80ff012e0d5c95c87f1001a1fcc52e87ef05b62a020dfc7f1001906be38d93e5009a111453d856b15c629dc599848d084a15a42c0869d0016070407f81af058a06fa212c04d0e3610942798099091e348479344458e364f940268c190b162f4c41d8447001501ce5748e3f0e364f940268357088a01cc60c858b17a620ec77c84478ac615843f193c1183e1aca039c35715d238fc22284472572013438d8a390ad6376c57f8a3516661fbc51f8a330fe216a42e2800d091e185c0398c42888f1c6c9f2804d17c615ac5998b70888b38fc026871b0be217bc51c8a3514661114521802b07220162222cee90bde28d42f880a10b862ba471f871b27ca0d5c77e87f1001a16ac07082db8ea6121c0058407069d09fe12282db04fe41cc6c84443899622f4120843a888317042aa84db097d10ee081838106a10e763f992291031022e045839c886702ec2b5821a84a71d4c41784330f0e2d7c129861e8867103c41a830109e90bbe0158d65037a19b41f382ef137e4e5c234896a884b1c6c7de440f906a2faa201c71926f9052e04b809b081200ac63e908e80ab08d4119840307a2128424f87130eaa234c47688970aee1eec95385df00aa052c82e8480880704bc4e443ef8e6e0b0439a439d81ba03021b3c71312190d6630c8cfa82ab055456143539f422ab207dc0fb06f50cc65eb882706620d3417a86788663208c575867885d7277c428401380262a52168c02b00b109c69d58a7c84db07344f041fb83f6129a10bc2711a4d06ae50a915f1501056e53a861914f5055651c8a9d143e0dbc50140a795562ab454c80a7120a2a2208cc1c707c210a205ac97d06b210bc93283b70d9500761e282990231003600e8ab705d62ae400e8ab7001a29e451b836d00b22b041338c7b016a29944a7815b15160a2c1368abf108605541688211143a0cc40d58a9b04160db472280330c2e20341d583c7169a32c43b186c1132a1a2c34a90c08357003402c801d157e31ec5608a3714f202d45328b5507420f3c04682e51576085c0d58e36866328dc1058155001a016455f8a79051631ec56080b514ca0a8419883530e7e1cc43608a9b08da24b4058846b27aa123c4c18aba86a7016463d800d14f2007455b8a37016a2994150884315820db44a7880d0756442c1ce8a9b065e14543b480c316a6116c06080e1011631445544331801a29e451b828b003a2adc4a783ee85a3003402c801d10862afc53c8a3705162a2c63d8ab7016a29941b6894f065a0cc459483ab0e7e1d2c406861715362d4c069803301b6287402681b5050a248c4c381f7044221bc13e83810e32293c1198aba836b366c39d8737036a157c493426d801a29e451b828b003a2adc1368e4515350a2e1b6900e84db1ec40ad8a8b003a2adc0068a79146e0db402c8ac104ce1fbc4a7899109b219440338f91117623b447a8a1d04da0d4c500828b05a20f8436a841f0eaa15ac6c08aa886a7073c4b886290dd10b4600e8ab7001a29e451b836d00b22b04133894f09b21ec4545828b05a2075c2e6875485a30164560801d156e192c40c8bf50efa361c554428b80b231ec560801d001a) (ReplayFast.packedGroup 6 0x6e029824f0e6e1cf400d87590aba129a022c073041228c419d80ff0d12007438c84b30dbe28ac022834315f90d26039820914620cec07f8689003a1c6431d8aff09661b7c51580450bde16fc1a1c0e102020d048968d7e86770b441a18073041228c4168879723121b843178a348537150425288d711ba238444280f5016e180c3fa851709f50826168834300e6082431d81ed1be108261298a4105a2344430c8a32829740c421b40cb8aea178c5f0829b19ce071c24b4073880228e451d82d100e607445194073896e0384065876300e5032e16887f9145a100451c8a3b147a1bc4499919d0d9e0884065863d0b9e19c46ba8a2a80e70b443fc8a2d080228e40a58253148228ec0398a3d0de224cc3b78771041218ec321863d0bfa3fec3b380cb145628cc369833b046632d42ec859d08ee31143ff420985a2100451c814b04a6290451d80ff145e01cc51e8933097e173c6aa849f0412024c0cd81a317c9024e3b8876f0de223943aa8539012643bc3a687b3069108266aa849f0b9e1dc465a8d43064a3f4c77587b310a223944158209165112fe0a58253148228f43b8876f080228e407f8a2f05a228cc65a85d90c320c946808b36896f0b443fc84011472052c1298a41147603fc5178725147a1bc440780ab01961b3c58b87630ede28cc65a8619096e17642ce847708fe0c9431d88e50e062224470816f0ff512de16880730ff228b44168ffb079e0cfc51540cb85a212dc2008a390296094c5208a3b147a03fc517893314661bc465a85d90c32167423b8325094612c446e88d501961c4c2ef805a896f100451c814b04a629041688a330bb218645d144b18946235c46e882b12fe1c4a24bc755086f177c654440185a2311c418814b03da209c918866c80e7052c07f8ae9054e01ca07ec82f01fa2dc21a8c779171909b62ba85e31f721eec3e082ff06a2125c14d86430ece2164200826d039e3cdc9a944018d3e3cfc30e897c86a315d43e082ff254e3ee42f184d5099e3cdc46d8be10d3e190c31f861d00ad0a6e2ba869d0c3609b20a5c139147d04467b082bb1c7903fe08880ff148104461688253068503fe4198111145a0fe441288270aca03fc4c5814b036e002a07fc111145a0fe44198827104a0b4407f87f5147e329416541af84422eb209cc7f505a104463fc82d081ff07b43d8911b0222179451a93d301fe28f496e8763086d044616888391052382461d834281ff28ac336863b062604441c180fe822319b420088390c76115c0f280ff9bce27ca052c7bd0a3e1f02015ca2f003a2ba471f837313f204e400e8ae91c7e00ac517837313f202941ab80ff14e617c40d740ff803a2ba45738a2f06e20dcc0158a7f014a38fc4fc80ff02222a142e986fd187e34fc83181a50da62c5c09d800301d104461298301022103fe247908b0b66175c53b40a5945e0dcc4fc802b14fe2ba400e80ff14e602942478499211629da052ca2f06e627e471f8ae9003a029409cc44314ed0296517801d15d20dcc0158a7f01fe29cc09c8a830dee0294851863b05362ff4542413995061bdc4fc83d314ee2c7c3b1876d02722a1207fcae9005600741a880ff096e12c454244b794fe2a0c37b866d198e12c45428ffb08f512c653f8a7d13062a0a1a8ca8315d20074517837313f20d5c71f802b14fe1bdc247908b05ba29d42988a5d02a22a1475286d104420a8c23685a106521b1453e42a38be2013427685850afe21bc885892680bf017c15140618c8e0d4202ec06100b90fbe5ae83ee845300dc11441518812054200bc5fb002d129e2fd8510801b184c00644a18c1e003206fc0df00191246319800c890f1824006415982b20032237c6070019057e0af800c82cb0594006446b8a060032233c6310019111e339800c888b198c00644338cbe0032212c65d00190fee316800c87a3143400643c98cde00321dec4ff00190e76287800c8733141c00643879742254a151c52105450d463b6898c80bb01742a440018002153a0a4c149065d07ce01281f286973f9c4bd431b81760d2a174c0f307a10b1642087c680ef01dc6ce42c186fe2eca0c9c19316e90afe2198ae28047008c3b4408d91920232156c83f16310a8638c846e804f009c4d6427f804a26a2120c5f1055900260138008847f0fec7234229860208a20a8c30102a1003e41f800e83d71e3c25841d18c3224120dfc5eb11a106f615082c0827320c45b1404184a6010207fcae91c7e28bc1b989f9048201340158357225e4ae41a682e905020e640df40a58056494c37b8d15150100ae517837313f2007471f8ae906ae00ac0528a72805701342f88c19005502961ab8ae91c7e28bc1b989f9014a03fc60440a586ae2ba471f8a2f0272326c1ab837313f21b9c2628139048a029452e8d911986302466891a31b0a3ddc25b8b39260102961c680a51b2104e612281bc805709140268424803b38fc574835700e60db41b98a7b13f2007453f82450056016453985e30dce123409c8a85037b02a423d41398dce29dc12287ef1502302407080ff228e30042d7410f8fe6297202cc04d0e3209fa015cae91c7e01cc1b6801d14fe1abc16286fe803b01cc1b6801d005629dc039836d06e627e40878e3e805704e4039836d14f600ac04f8a72803b01cc1b6802b0d920dcc4fc8e3f15d20d5c4d9801d0ac2)) (q (ReplayFast.packedGroup 6 0x2c3f8843282ef0f3c0bb419d80324bcc5158a510282482c93087ef0bc624dc08a8a4a82ef15d42f18707083620546888be1038205dc0ce844f05f61f0c3e0874d0e961dd4205414180324bcc93082d1028229440e88a4a82832ba441981431ec20d5c0f2845307f205020d1cf6106ae050c5748e3d063e068c706423d873206020d1d2610c2e0064979906925bd063e4208b9b07960f0c5dc8bbf0b12491c8a889650711050e57483c3028329143fc87f30e8504462f685ba80f3050447c86b68033063c10a8f6100322944088920b1c7a013403c81c1028610542f78a550dee1db411e846d0d9e123c0d184ec847b292c7b08e3d0286105452a801914a2063c10a92610dee28ac2ec86c5065216820d1cf610bde15a496f85d917b216da0a1cf6100321d1411e8ae315d201e40ec81c1031e08545288111241638f420d92610fde1a744e8856d096e1db46c987f3034616aa03cc18f042a3d8400c811124162ba420d807914aa1bdc3b6926102862b8c11e87450b561fcc6c9904d034726f440c414383463d8471e804d15d20d5c2f78ddf028623ec5fc40799ec2006471e841515c601e4247807c80f304447b080191c7a1054571818f14a2482c11e8719009a0d5c96f807904f231420d1c18f1ec200645288111241638f4026835725be17640d18719082a08f403e807918a2123c13cc4ef01c211b46498dce834704447b0801914a22ba471e92df0bb2063c10a920b24c237f40b6804d14560dcc49b841b06ae295439c876d1b8e260c6c984911d26123c13c823d0e8a16ac40c81a305be102a13cc5ef028637a40068c2b198a13b2124c3d10e69085e37b8fde83f31fbc4e8418f95d238f47b083570e3626e4026831f050607e4876934f031d06e64dc871b063e0bd4124878f0541063e4dc804d063e1c6c14181f90f62106c7828b9908b202047a781d90dfd04467b08e3d009a2ba41ab8111063e1c6c4dc8837169e30341418c3303f24d3c83f41119ec204440e08215003229449308dfd14960b4457485d90c321a64157863b09820dec52a4111803229441688111018632d496f41118032294471e83571b42373c2f780e1015608f200cce3d15d20d5c088818f00321614366418f9ec2044400c8e3d15d20d5c2f881e5031e0c640c8c83f183a1af20c7c83f08ad00662f883571c7a013457481e502862fc40dc90a10986064427680190cca22f41f38313107e464c0c741919c7a2ba41ab85850afe002c18983e7031f0a0413c818f107e085a00cc5f1009a359c27681910032306a261ce3d009a17c41ab8ae903ca2fc40dc90a1095e16d400583e706260a0426e883f0d7504467b08e3d15d204445cb85b315f626e2260cf61047a17bc71e804d098a24dc51583570bb2371c26184c10d3e150c2b9859f01aa0ca44da80670d8a1ecc46e847709461b3a260c5d91ec20d5c26044c38bb21a64260c1c11ab912fe7b08e3d0d12007420d8113042a4b7c2e7809925e61fbc4e8876d17ea1dd409e8197060612de1728a548317057c006413d8b5216ac261876706ba03c443c8b812502347204ccfd50c8e173c38685751e2e2f8460590630b56066c4e08c6910a501e696f8e3d1ec21a242b48cc500f202642c885930a66013409e81b71a86003209ed2df1ec2173c2d284c1233e12fa03cc689198a15a496f82151ec20d5c2d284b700f2155c26485f325e616542998d4305a2062c9058de90c8e04f45f044c980f2155c2b48689198a12dc71e8f610b9e0134260d2df06ae350c168920b0c8e24c434e861703823ebc0c54079a5be15a43448cc5096e38f47b0801d06ae16942c885930016112403c8533009a0c4c62584e9027e37a425fcd43031512de2e785a50d12038425b835d0e8a16aa25bc5a501c22bfc2d5437186e2023a25ac3f507450d361fd818086434b84996834e85cf037c25042c78b161fa43f182c70e360c82095c83b0b16454417389810fd20bd409542e79076162c8a8831505ce04ae2c5883b06aa0d341c5812b161906ce0d98354894f002c37f8f088137026c2c1878f0fd21f8c16387170641125e2c1890888d311a478e403d816600f2244c2db094214b4266446f841212821c7c49103f5078e73c85bb071e078a21bc51f0a4a24c2200c82f16e2132484743ef8af21a5a1dfc3f30742441c40d84511b3e4e2a0fdc46700f5025e04b81fb01190dae41e83c304ae40f41d1849108ce261c0b2846f00f61f441df831d0016037c2288455096a07a409585c0869320f418f82890f490cee4e38405049a0e2c1a642ef82ca0e8a146c0d306d6122467f4257907a3e020bfc83d078605fc890880d0f1e1632127c80101c245ca104c4470792002a102c10b100105fe41e8be682eb07340e386ca81ff1fd456740b795062bb454040b3851a1e845f484bb230e1702039cab10e822ab2008c011154900f65f48fa9105a36ac01e800a808b01142008a3880a71e5c418917705de3bea022c0730d9203fc517893305a21a2400e8209146228ec19d86ed0e2a1c645208a0f060e0d240228a3515c634b46aa848f0fea28fc3cb89bf04422fec382820500a600147cc86c10ff21cfc51683ef180e0cd420483a30756095c672899f1dd9014e6aa805319ce35ac7dc85df17ea3512029cd551a5a15b42b984a511ae20ac29d80b3016e073430e817502fd) (ReplayFast.packedGroup 6 0x1a2427c835d1cca142447885dd08fa141c5d38de124f214ec2ef90151d4d07860c484ef1cca13cc0f087630a1b140c282c7f30029078634481e10a1a1414948450d9bee142c913450581461dd43b981df0a0a14263f98a5e8a0b0d7423e88f10a1247743f890270d52189a0f0c7630a0a2ab452987f111fa0fec0bb83c7172a078450245058ec614143f8819711fa0d340bb8433078e057c005829f074d142e32b8dac8a0b028c3ba877303be1d54282894314920d8c81386a90a01141600287550a0a142623e8755129649e42ef86c08a0f11f483486a924f2189a282cc0b204e177c61744f389e64b143b18a4b0a071fc427f45018bbe14ec80a8b2882ef2c740bb44ff91fa0d34222843300160a7c27dc4051b4513ce27992c509f31d8c47e84f78fe213d6212834c89e71db4550876315321fc496283fb11fa0d342228433172a002c4fe829f1ed6437c5aa81e183c203721a6c3fb069a0e641ce910b00f60b9c0af891e89df2a5455285dd12c61a247328ad108fa1fc483486a9197e0b0c93c82b912e913a60cb87f1084a0fec19c84a1059e0e640af800b163a4a0c03d44e39a3e21a41b3c3670f0112fe329819b19a90ce6212834c83131a240c442c99cca1b0c65f8012831339945fb829526fe1fc43f78c9b174a2b3c5498adb15463a6c0c4411f8ff20b2453540e39f622b2a062c0c501c6047a135c82b0fce09ac991426d8bc609b43b88575097e0ce426444e18ff229a226ec7f914dd134e20a8a2485d304bc17485aa899b058c36093d712dd00be4df8797005d13260ba869f0d3a187426444c389861a74264c53b0651130e30e9000893f1fd454941a7868a073c0d3869d0d9e1edc44e43458d321a5c5d1857302e9069e0e7855b0d3a0d14428854111dd024e2d4849f0126069c0e38be484b7177c3a5853709a207341dc825b203513061dc85de897f1d2c64e44b7839a187415744879db628ba229c7ef158d0bd634c8f0b05e9113e2828734801b0e6400682c5858a05944d7444d80560de42fb40598702016221fcc9b1cea326214ac36d005509ce3fc8014811b01ec8858295011a0e8421282730a26060221acf99053510663a48992821f043c54243e78fe22a5c55a84950c9e16a2046c2951a56023400b43cd8fe200e2149c9af1c42437c285829300150f063f88336877b18f43208ab4876b33a4546427d8e3a0f3413e43a595ea16ea1b2ca8506ee28a21aec3631bed0ce63b78b8c866f1fd456e41a7834e3532194c6430f590c661ec83b486270db42688cdc85eb18a4177c6e311e50b3e1e88180858b057c15d8e2301bd0aee1ce8734828f0fdc68141118e2e0c7c15d8147058a1bfc5cf86690221063e0c782ba854320f421a9247083220342c69150820307640804283853225b41fa428192da0852137c3cd13a5092641f81af177e2c442c28b9a842b0a643ea83f5090e0e920f6c3c303da3dac3cc83f505de002a0fdc6250c460eec37188be83f30a7c5a241ed9ed62d7439a83d1073a0e641fa800b07822f320efc775162506e63cc824882ef05dc39a41af907e4d4440683191839065639a875702ef0e6403d4141917a0d9200cc1b90101001600c835d032a085496f8e3d008a290c7b0800502ee28e40a087631dbe0a0c20a86e10287123c2704141828600641ae8ae91c7a011452187f3145a0f0c7b0835705061fc40a081af092203740fc41af835e01ea0a0c3c308ce07b41d1844f02ca0c4c0058209028106be574801906ba38f40228a430fe628b41e1835703da31820a1c195028600641ae93d282872ba41ab8e3d1ec2050c00c835d032a05dc51c92df0bb2011452182150fe628b41e181df089a001414181fb24c206bc62592f300862f720fdcae906ae38f47b0814300320d741e181df089a10fc10a81af168222dc4e841af809a105414081af1479077e0228a43101a07b422984510fe2077c18c81fa82ef00641ae80451486050c57487f3145a1fc41e18278800b065496f82830b4a085400c835d008a290c0a18ae90fe61fc451683c304f228e41508edf00320d741508a3d0bb21bb471e804514863d84089825515d2106c0bb8bd5103219345d686cf046a1d9c0448879170222ec13784a3000a117468e426f8aea09bc36b42a18bb21bb471e801906ba24cc7b0811304aa1c6493092f308fa3914617857509ae49e43a68bf3008d05de00c835d126638f40228a431ec2044c5748357066e2eb451e871924c205dc979428380320d740228a43032a4b7c0a18ae9146a1fcc3f88a2d078609e451c80a118a212fc19c881884f320fc1fd880c832b38f400c835d15d20d5c0ca81ed1731065600c835d008a290c77f8ae8828706547b04079863e2ee441e814280ef07942f6819d0eb601da014c1e5107e2c740148c95100e308c18988bd00f106760f2819c8347077c24880dc832b06540d1419d907e06743b085350321065600c835d15d22c7401481df032a09e424880dd145909e60228ee0832b01146b440dd82be247c0ca80dd073a003203bcc1d107e064403b853500f5068e00c835d008a2d444e84101820217bc6ef419d86320b3c9a84143879632520a0c3bd030102561e88433030100667b08ae9033a07940d182150282482c0a1801925e649843838e3d06ae20fc9a882fb06320c4c60e880d0e7e1f0c2b480950d72))) (q (q (ReplayFast.packedGroup 6 0x1c041938e9b0b720bbc4ba88810caa09646788b6121a203d21a6c19904ca03e400a84c50d12251c6d28a9f153228cc14a83270fe224d40f88aa1233a413442a898902760f7c17f87c1014a2f0209dc755081a04ec6e484c11655066613280f9002a1db41d48199069a2b320ccc7730eda131434487010fe2204440981f1155e256c76f92530b92409c1938f7f0d5206642dc847720a10ea6550834d8fe207c213aca19236e1c12132c0f90e4a1a244b18aa515a22acc52082950fe207c4572826883df10cc00540f982ba0054262868901f216941328add154e2b7c56987010e82290c7c891e9145211fc120841315b21eec367898503dd099600a80f90bd609941a680b700224bec14a907b0fde2b3c56a898304ea123c52b828d21162822146c5e105190d3600a80f904ca17ac262907b05e609542e88ae50b4a2c0c3f78a81159e2b5451f829516524674105805b0d82260c4c2827508ee128c11b88a911b909962f584b304823b2c17980b725f638fc83d87ef159e289418382110e0a099411080430dd61d8c7dc85691ba213b2179c7ef159e0e4c51f4241896617ac7a48bed0e3219a445e89130b7a2cb4964810905e224a41d441ef8ab215dc5c088ea81f3005434481ff00e603e456e8adf0e822b4a039c073156503e6344801503fe4bec14a8011016e13142e48c0320f6479c38087410e9603e41798ad50ba2413449a82ee81f3300c2e4838d002a131434487010e821d343a582f30fe20a344ba8199141203ac819814908da17c40f780c30756036c512871900b201341208945080613c43d58925095a03e20ffc34d12ce2a1456e8aa715be2b4c55a8a43257247a4594847f12f240cc3fa8e9b03fd0f5e0b99026869b443464d907b098a479c38083d7160617243de87bb126a0bfc814834c87af1c046058dff1dba172414a83270fe21aa42e386c30d820d3e4ba8954869b058c4f4434791ce13e2190c3fb067213d421284a1059e0e741e2829902ca002c06f83a105ee49c2143c02312ea167a0f8c3fb068d074e43e875507b203d20c4c1f3065900963798499167d00563448015031229c45698aa715be2a5c3fc870d0bba00920e4c36310d2347c4d84189802a04a45698aa715be2a5c2ee8189050e0724364834f079e074c1a68bc703e20c845218da318920a7c1e98a0c83e32a9c38685dd24f232242d28a8512ce296c1b183d907b6290c28e8c49019a21f445080f7197e0d040f882110471074e1a7812915a62a9c54b85dd150a259c3448ab5097a41a493c81730c2e0d1c5e38a4325720c9c7df83e70dc625f444a8cbf03a60cac217434f82522b4c54b83d7069d07265698adf152e17743868ad913b21b3c0e4874d0e9632fc24981f11912008c52143d7954e17741a68bc707ae290c6248a0d197e110c7dd43d7954e1c342ee927919121694542896714b60d8c6228a4325ca1474624887d01ee32fc1958cf2869b10941a6434f850e04a45698aa7152e177454289670d122ad425e906924f21bcc30b8ad9068e2f1c52192b9064e3efc3718895197e0cac21484bf03a50d1e1a783d6850f04a45698aa7152e177454289670e4a151428182e30a0e0a1c4ec874d0e962cfc24783470a760c6452d908b141a312452143478bba49e2143c763154e17743868a8512ce1c9436484f70f0613fc5218287178e0d1c28e450785c62a9c4b38ab524f205cc4d887550bbe43ba281ca9715a62a9c2ee8a851912290c95c8507197e0cac21344f7950a296c1b18763154e177438689670e4a1b2447e84f514862f1c1a3851d10d20a1c3c144f38ec61c9436483d71b6213be43489b087af23f41a68177088a10cc1e3815f1ae1005600a8a7314ea2a0c3448a7d03c31774386850e802b00541eb84ef03121a2473281e114c229a452f930b0a1d07861e784f303c10c863cd87990642002c5bf838b02163162279c8b709ed078673283dd07be0f5c1f083cf0146204c0f0850314d2298c49d84f314bd140e05186890a0614244a18a8f15121fc41fd834f15222e2451882951d36144635482ee8a13140c05188b7183a14443f88d3d069f1e6c3cc834f09d1140e28485031491142605185030a111446344850f8fe20092286c75512fa177c3de450994a6293449b84f388fa418c93c836d8eaa177c10641e1950e2a7c54c92c50de61fc40f08aa1069a1e6c3cc834f888a002a0f0ca9914c2292c55084ff1aa2425c24780e1166a0d3a00ac18903c200543f9881914d21fc431d83fb069a142469e4015831213bc0f084f31cca0db43f988190fe2005431d83fb0a130ce425082cf07320e740de815f01be442c58e870b16b90db634480a30fe21aa40128943151240d449a82ef204e0db451842ef841a25f43a682ed85da1f02012c6a908fa41a46178cbf24f2189c3a6802505dd13ce54f84f3258a20643f8863b07f60ce425082cf073206f40af816522160e8458e91e1001513ce5438a990de64b1440c87f1154218ec1a6c3fb09d223f41a644e98f361e641aec00b02ca12820f0c4ef03121d8c27981e106ba143427485088a1b0ddc1bc8363144228142218a528a1313bc0c484f303c20d7454781df0ec614144ab88fd09ea378451d834720d614ea1aec76306ba13a627485048a0f1ed4617435d8ec614341ae44f98bbe15dc4be87c286bb1dcc3ba81df0eaa) (ReplayFast.packedGroup 6 0x9a464c4259802a1c6c2c5883b07f606948d882410866002c18a85870fd6442c17883a084831acc35c93150941070e2828125002a1c542c5883b03d61a9400587f1034b0fec0b28445094104960518689024a259c5538a9715a604a456e8a4320d21c1c3d38c8f24f21fd44ba41259936001400a80f98f621a243f887ef19322e945498aa3159e2ac4383826880ab01344f5402b99e2283200ac0150056005402a80f906ee0de409281a506ca110c50641a584b21fcc509844313ed04960028014804309642824015802a2a1407c80550fe6096452e4015802a03e402a82870bd600840d281c3024a2b6412086cf091e00e4132c4250b6d09060d2801501f201540e1802114e217ac3b187f907f6109419c84a1164e0b3c73c85bb073a4c4c084891d0d6d049615181250f3622f20e1c01500aa00840d28a7114b6324407087f9084a2ef20d2c0210a0904961518cd710f5008600a80f900aa0a1c14e8689034a09944b38aa715a6090456c82b300421b3c2478a43211628342f0828d19e20b645e389850f761ef431090e9083a0af2010cad915a62a9c4b381a5071a0a1c26286890ede1dc452183271d3608340108a29060e0da44ed8ce501a6036a010c255088628342f081c301a604945e3802085b30a3467886210af50ace1328ad304822b6402a8aa712ce0054143829d0bd613143448a5b025e0acc4e686cf00ba123c5218e9b05ba08341ed82d885bb1b3c247884f0a82261424e87c10e96008c197841d05b30cfc07085bc85670994569801500aa0a1c14e824115b2296c0978aa712ce1314344876f05b208341ed813119e6137c19f842d056608cc07687b5004e43ba16ccaa71d36290a120c26515a62a9c00a80f900aa0a1c14e84b30482290c51482110e0a0884375876305b233341af828d14190a8e2598f09117a3d2214ecadf04ca1412143c5eb0dda2b94259890e84cb015407c82598fe206920e4c2110b31069627a875b064102be3768bc315c9016e2168e2f0851015602d92b900aa016c5698adf0e022ad455385c9150a03e400a8689015e06940b182590e9a1d2c06b822b1f7228a40e48b8915b108ae2a085431efd07265428059141a0a3452140d794e2172454289670df6296c813836101e214ec2dc889110f21fe414e89751882035c81941a581f2016c5698055015e29c456f8701156a2a9c2e48a8512ce005426286890392065c1ea9027034a28a41728ad9139a21543ee8a43075a1fe459586a9050d06963808d8f060e06920e4c7010b92259c262868904561442057cadf156a2a9c2e48a850e4a00545fa81c9015d08363aa819f00ca0d1a0e4c68914e2072456c8701156a2a9c2e48967041a0f5481387dd14860eb43fc86a912ea0522106c68903922b643b88701156a2a9c2e48bf512ce1c9426288e50eaa0834283847f068e08ae74e8a4283931d8c38881a19452053e4d58a42815f172454289670df6296c81381c91a3e21a43ee819e80ab016c95c838d00b62b4c56f8701156a2a9c2e48a8512ce03e43928015098a1a24057805514b6053c56c89cd171201741518a29060e08ac0d083d704c90a8e3808ab5154e172402e8b8914b60e344b384c50d12095452182a304ca1aa42e3853b09b2228c43882370ca6278c00f8cd5141a030c07085f1070232f2151c2ff12720ee40d0426587e2409c0cf414f95be1c0455385c9150a259c00a84c50d1207c41328bc7029e0bbc29f864f02c609647bf873f01c215047b58fb9001628a42038c58829f065c15182e524d5015600a80f900b62a1456f8ad3015e1c0455a8aa70b92259c2628689029e2b644e686cf10aa04bc4278b890ce201743548d1f031a196c2e38054829f0e3456f8701154e17245428967002a131434481f11b622f1c13282ef0c9e058c12c8f7f0bbe03c42a3849b110e1f9c521814f0416007c497860284cb07c455386212066035452140af871a2ad455385c90e4a13145fa826514b602bc56c8a430ee21c0455a8aa70b922fd44b383270b8e1aa40cf84d910e2194c1518cd50f6a03bc2bd40af8ec60e3438085c912ce1c9436481f10e222f1c5148307054626c417182e11d5e409c7378bfb042202ba151c173097e10b2132c7010b92259c34484f315b21dc43548d1f0eaa0d1c2e38a4283971c6412281ca841b409c2ef8c8d134d016e02d8504834b1d340d0c0a505d9067e3d687550a76177c23f8d4683330f7c17f90b720620294057405b871a03e4344805b127e29d45418a7d14ee0b7438087f103e229fc0158a2f1b8e00c42e386a9041625d4075405b81f21c941328199069a016c4ab8aad1476172414a87f1126a07c45728acd0b8e4134106808315e20edc45240838a4642e202dc34d0332099407c8015098a1a2438082a3129628d414a87f11d3607c455786cf233a016c04389850a9615042ef90d110323ee43e088a1083a4d7202dd19d0e021b3c02d808307c220640d081a5033e35bc640842d0af60c1c2ef88a111aa08dc00384a280b746741d4909900b6196447b85de87531c0409d887321a10a8e3808015098a1a242e48c0b0fe224d40f886a907520d5c2269253000a38fc367904d1b26123c177822124f211b415143a983e20fec3808c0b0b9200542628689075228f482682ef02da409c93c8b1d079e11b445b807b0b0a0e6429e43a98b92)) (q (ReplayFast.packedGroup 6 0x53e259814f0f361e643f8820902e2002a0d2ca410bb2258c87186611032038408a863b1da22a52092c0b9154a17644b1872513de2acc40c83cf21c6290466a8fe501c20d54722828b048a26447c88a268233020c55285d915a2258c01c8725002a02e43b18119024a053c54a81151481053e7678bc3096609341258eb51416360c10485c123a2042c0848b3b0015049600a8083154a17643b18ad112c600e436487250172438c59e812504420b843758ecf091e2a545be854504ee15bc1b390b30c9a3f4c4c84125967a438c9ca41198ec6020c55285d912c600e43648725002a02e44f78ab3023204ac09284370b523f4c00e848f13221bac15c82b50442091412f8a2682571bb45e58eca824b1d8c55285d915a2258c3648e450b522fd47e9848f0dd61b841108245144e1c8c1bb84c517f614ec46b8b6f0949046652c8b3d1efe02de2a684e281373f4c26c86231e31020e00a8fb10171018653a85d914f500e664d8015003a005405c80830ba22b945c9907b007216947d88da90bb21fbc5678ad5175a01743678e93147e3a6c0c286ef11ae01841f083df102a21449214061a50a2f54326897d0ab210b4346859c8073005405c808320f62b945c98ae30072114c3f78ab1159e2b543238fd300c1020e0ae8083071a005405c801d1606026c61392fb0232185c8f385d9016e41ec3a0874b12be0a345048267022a052400980db09a5046600a80831086046404d80b91606007461392fb101a0eac8f380b7173a176483d8741051a282419681150422134c00941198106005439f809b81720bcc581809b0176105410d409b85aa02e464c921d04aa026c3808fe71f621fbc08a897115261054504409b84aa2b244b182c3185e10544b88a0a8107005405c87f10072005405c81190c2e1244233807b0556479c57180b919321b2404d8c2700e6020c6bc893118064354323847d08ee08ac26c8d451efd026e04d8c9a823300e400a88430172049440683ab23ce2b8c00e8c9b017232645ce86c90136309c039811918a243540a7812b0fde2b6c2ef843f10fa033407a412b8c8e2e7408b806d07d203c4108820b04c5049601c801501721cfc64d91e7013702e464c812505e6095404d84c503fe0164495897109c9026e7328ca31fce026a092c0b915c63ba40028c9b181e0b54886809b03fe41ec72290d5064e1c043f7816314ae0c0c4b7409b95c64c847328bd120f6391486a8ced0c8e269201cc015160602e200ac03902562b4c5428aa7148600542e485e1024a2ad45068a710886096200ac09b02560054569814514864ae45538a8512ce1d4c392883b0f62076c5388e9d05160694041899083b7005404d812b25722b4c0a28a43154e2a144b387530e4a20ec3d88269178e03e40d281c3851626420d2c6c30d8226d44bc86171e3d049600a809b0ea6049460e880b053206d2092c7531a46170c41d8124829f034c8748311066504ae00a80d701350496406910b078e16247da86bd0d66076c45e89af058e028a06bc29d0a09026e06b8aa70072005404d85c30b92177455a8a970256057204dc15d01ae2b4c04d8ad90de22b745538a43191e1e9c3fa801514864ae45538a8512ce00e434481250252167474d89748137035c5698a85007200542ea8a290136053c538409b802a00e406b8add0fea026a095cb271076162c0df800b080a069435e812b177220246d341a5983a202c8d040d78fe2035a0d0c7a709b103e6310901c81af00e400a883b07f6035c21284a109964c4c35c858902ba0fec41d808d2691035e0ae83fb002a035c01c883b011a20348858125034203e45408a7d14fe29dc53987770de5068639086d8824b0fec41d808d101a442c2c481a5048210cc095800a81f316240d080f9052a494c51a8d29038604920d0c71b130209043f1831508661eba092cb1f1461035e01c801501ae057206fca2d14be3de44fb40d78fe2026e41d83fb034a1bfc357808d101a0f14885809b043e162436c92e9094e0e6c36e91f3227611ac29e408d834a0fec5dc880902be47e40f784a08073005406b808d000a037c09281a1150a296c56c803915a6290c55389670ea61c9441d87b11a4622f415980e121f23a6c97283cf116e3074987880d152e442c617851513210ace5538bbd0b7604a42f682a3989228320d0c01501ae079c06fc015034202360ae80d7002a037c56e808d0fea0492046c0df15ba035c3fa808c81bf005406b80df03cf1fc409241c3a0aa28ea092c83b07f6109419c84a1261e26cc13285c10bda25da06fc0d70fe2023600a883b07f610940d284a10ace057c06f808d0b121acc35c85ed03cd035e09280050d12070c37d8505150a2a9c5698ab514b6290c83592e5028a172435480d6838700540928005038609a41518967150a2a9c5698ab514b62b6452181450b9236c429586a91712171c87c86ca85470054092829d8fe209a63a9883b07f600349a441c3802a04940d0c1c30a0a2a140208ad3034229c212cc9ab1451070e3c2875310763dac3ab8c1d101a442c2c4886d0e2e30d2092c125002a070c4b38a85154e2b4c55a8a5b15ba17241b1815d04b22b6452186f1171231b464790810f4e171c36542598e2a162c41d81eb0d4a002c3fa81a48387057464d81c3000a1fc400a81250f621a2412c907d23ce2e4c9738d770fde) (ReplayFast.packedGroup 6 0xc9c8ce8983149608842478057213220641e783e102760d542b681030176490a02bc63b0c9619342e08b6b01c2040c4fe81cf190a048c4be805707be10b2032cfb115ca2e4c5528ad115ae29042ec919d00ca169408c8fd3213220640b086a907ba43e43288991114e04967c8823682331764367864b0d52045413390f90a76264446b80d18ab243ba032caa513de2acc84c904d00c9020e00a80b9007200ec00e8fb115ca1d8c77a80830eda2b340a787f10fe601b45354083802a02e401d8edf1dea1d8c01c801d1f622b945c98ad115ae1fc43be877f00ca1fcc0368a6e80cb17644f78ab3013e3f4c72290f903ae049201dc08300721c9400a80b9007624fc53a8a8314fa1764380806501a2007451781190fe604540188a73042245c450a41198e0224fc2468a77103231443f98031079e03841088c591429034600a803b007202e43b180d100762a0c00a80b90ec601940418a7514fa1c042ec893f091a29dc2d4848f0dd6091450a801d0fe6105c51740658106005401d8a75150629f401c80b9148e01943f887f314ba0074517811900da1e6c3cc800b0412059427482db08ce1cb4399910b036904663808e930bb224fc2468a771aae3f5c18190d50062084c20540658076291c00a803901721d8c03280d18fe629743f8806d91fa05dc24883c702be12848fc820880cb00ec541801501721dd43b9808314ea29f438085d9127e1b242468a770fe60c0c7eb8c511faa1d5404c80f1027a28bc86a8031125a147201dc119010600e400a80b9007601b403280d1003a050c65c8ecb22e22e146328a52828728ec3f98a690fe2050c0ef8209053e1e6c27d41df826a093c502414392ae176452983dd21a2050c31181699e6e1672068c06500da020c01d85d90232005405c87011d2605a45c880d101bb20649218fd307c20f7c2b6850c81a31c04749801d0bb22054326864b01ba1934325863b1dfa04d44f98487100210b407080d112f905a638085d903de05a4868881924863f4c51583e107be343a0b4c7011d26007440a81438c9a192c31d85d90286037664b80dc828728ac19f80e11002170457e814280cb005405c806d010600ec2ec811900ca026c4ab8aad237624d440c83cf07be28ec66a8fe501c20d541228ecb14420bac921409b8bb2005405c8701003a026c3808e93034a17640b488191fa60f841ef850c82d31c0474981a50bb2193457f812b84ce205406ec97d21cd019600a80b900ca294c8dd90d080cb176400a80b90e020074032809b8c9615b492140659d26069403288191fa60f841ef836c80cb19343a28aff07ba0192036c0830076176408c80390d92005442180b90ec601b419a812b003a05a42d280dd12ae28ec40887f314d2077c04d8305076e109c21783cf039e09c46d18135053e3bdc1ac820883bf1dd43b987551026071c6af85cc81bb1dd43b985d901ba1d343a587b30b9a077c5c881da81bb3f9c06e41698ec604ac0a787f314d223f43f8817709220f1c0af818b253220320a7c1a50eea1dcc2ec881102d21d340a74169834a037640888130eea1dcc2ec86a9165240540ff406d8232005405c87750ee61d8c041803b0bb205a406e8a5307ba0d8c51d806d20d613441108ecf0dd63994547848f0aea133c26a85cd08f2015a06ec01501721dd43b980830bb21c0406e8937003a28ac193881110261aa40ffc17517c903763ba877307ba0d8c06e874d0e961ed4216817503df303c49940dd86c60f7438087750ee61d8c2ec86c91fce0e5c06e88111fa61aa426f8b290d820cfc1109015004e3b3c0ba80ed016a28c20b4c119002a02e43ba8773010600ec2ec816914a62ab41ee836306063f54813934520d628ea0b4c1a5002a02e43ba8773010617640b4874d0e961ecc2e681df03b705d4431869e834b300c4a541698e02005405c8773010617643648fe702d2293403e87451faa3f4c2cb8a2b064e026c36088d51ca105a63808fe70eea1dcc2ec83dd06c60e5c4088fd316521b0419f9015004e026c0768754807704640418039002a02e454f8da500764b140a58a4b02e21fc40b4873f1ed606e4104800b026a08120b4d0c702d22bba0b8c94715c62a6432389351032490c1ef8e930ada007451987ad064e099c29d414b928e0f741b190d117aa19345198e9300cb134405a897d055100ee6d28a9f0232020c01c8015017201940a5803b149505a68b88a1880771dd43b98763128e05c410d8a8702d200ec2e6874d0e961ed4245817519ce1a7c40b817d085505c68b88ecf143208841bb827480771dd43b98763128e15d42f18e5f1952173450c830503be09143c888f10dd627f424781cf007615c45f084c30c52205c0be8bda8297005405c8039010601943ba87730ec6251c36483dd06c605c410d8a8702d217343aa814b0f6a0e5c06e417189663b3c62d822104e903761b187750ee615d42f18e5f0b9a02244538239201501963ba87730ec6251c5718a990c8e1fcc5308065149603745438711146646dc1938b29029f1d2c3d9812582ea1a7206ec76311fa191c3ba8773128e33e45f080cb0c2e07040e7817713fa0f1c06e40658ec6191c3f98a6111fa1dd43b9894707ba1fc41b1830302ee077c3aa816d0a02177c03284cc8233020c55285d915a2258c01c8725002a02e408c8125148206940a781151529)))) (q (q (q (ReplayFast.packedGroup 6 0x1a34797859e800707bc5668a55147a391400f833d067e325c835853b132221fc45189071f22009c05c881907d2345c0018238817318ec32684a11e5e32ca05bc0151096001c01c8753058a029400e81ef0f622a7c5258aa11466041c5b387dd0a56134404b82f5108a20640e381cf0b521d8c3be884d05762d7405840978de218ec32586470c9a025c381851511663414441910b01ee0b6c48f839d0161029600a801d0072001c04d92c50df607bc39287b11f621fcc5228a69145a007c08a8a63200a297a04dc00700721d4c3c2873507320aec1628f6b16ba065488583a3176e124417340978c96193406e4091874e1244233933680cb188c73940498fe231ba023caa30bb22b1a00fc6470a1620647bf8bf510d221141b34003800603da003c06515ba1fd40328aa7002a2b2c2ec8ad315ba2a144b380390f6202447e9801d1486001c56c86f1191e1e9c328853b1176007c0248a29004e28340238a5b0ad610ec54b8221185e1c9c4e64047945217643d890810616317c3d6877906a21b3c4278a97091e127438d85ef009a008c65d84f0804f17640698c8912e1007e55389670bb23f4c378809b10fa323c3d387b1156a33544c7825d152e075c34e81c7039e05d40248387141a1dec5148a5b01ea01348ce871b07023f2c147400780ca290c00a801d154e2a1456585d901223f4c56989670072001c00f87070e1202da00fcaa70bb22b4c7228967051614ec42b865111761ec40248a290baa296c00f8a0d008e105454b812920d232fc64484d706561a544cb401f8bb2073c0628cff125a3122003c6c900ca290c00a801d154e2a1456585d901223f4c5698add12ce00e455a8e450fee33547bf8a71091e0a2c26c88d5003e1bb471487070e12175454b897114b6060c0138007041612941968d81083e374c7ed402781e20a2c26c88ab0a76123c3fb86c9002a007401c818d01d6118424d86170f5a074c6d788691fb6109c11081f50756337c372872b012e1cfc4b987d31019007e55385d915a639147e98967156a0a2c26c88d51efe335436487b1009228a42ea8a5b03063f5c01380070416007c3628b5b0d86166c2528087018d009e55a80f112ce0a2c29d84d9154e0634013849b097a1b143d681d3065624e47ed409180ca2a9c00a8acb0bb22b4c56e8a8512ce00e43d8809115b21bc464787f7003a326464b87a70136194429d80491176215c51480a5152e25c450680b9156a15ac52d90810616317c3aa87791f3902e637885d9192e026c44387a7191e16e432480b902a61dec58b919d10aa169c1188c810ffd02e6324825d0e261eb40ba88ed10c61ba2048c06515a62b7400a8acb154e2a144b380390f6202442ea8e2906ca28a420c8a43009317647228c97213e084403385b901a61b1419688ed10b20122048c065154e005456585d915a63914542896700721ec452d83630122326464b828b00ce16e4476885901721c2484f821101a61b1419680498b36012205cc967014a02de54b8971100a2832052c5d90e0e11f48348c490d164d4a048c065150a296c1b18aa7002a2b2c2ec8ad31c8a259c55a81830c8a028464b828b09b214ec3aa83191b5e3f6c216822f0d1a03aa032c7f100c9020e30c85d903a20fba032d21d23ce005404180651606114c2ec8fd300721ec405287ef12be2b5437880910d5228fc08a828b152626446f68b7912e215ac5044091802a020c03280390f622c0c22987ef15aa4264378895f0bb23f4c5588f6304ba391451f828b13224d1c0778090814b2c0c0ae884b0fde17647e9895f159e35849818a5715aa391440c87dd07d21df492886510171019664d91e70106019458180b7007200543f981190fde29b4052844704121bfc126840506aa16d478441198bb2020c00a8fd300721ec40d287ef156205747b185a901c239142478a3f022a0a2c54989910e2a3e445128245108e316205bc0b70bb200e43d88fd30fde257c6b0930314ae20643b18a3f1c8a0a2c8058115132208845498f912266289205bc6c900721ec42ec87ef156235849818a570b5202dc40c40839936479c00a80390f620194041801d1b52191c40887ef12be28fc56a86f10231037604480b982ea22ec02d4083a3ce020c032863b0072005400e8b030bb21fcc05c81ef0fde28fc9818a57067e04540708a93100a200205cc0a501721e4475a91ae81732004070831a814b04d4400833b02161bfc0058ed509764d5a04dcc8f0341020e2738065802a3ec202ec467047900ee94c818a807300ec00a80b915ca00e449f8a7514f62a0c53e8ea514fe176400e8a2f1b26371c02b87f3103200c416f8c970dde082c10888a3116a0c2411b87c107d6214202bcdc71b261764325864d0fe600c464b820b033e00cc16b92b6807300ec57280390e4a005405c801d17263ec4041806500ae176402e8acd1476325c04d8819248642641f080dd0ada1eb4428897d03e621aa04dc5d9192e192c326881520d6026c17f879d014a2bc204dc7ad0136218c0b440dd8c4615cc80d409ba68a25f495383b71705017600a80b900721c9401d801d1f622b94041806500ae17645c98e930136169406e8e930bb22e4c325864d025619343258e930bb21fcc5c98a3d233a260c02e8199033e1eb438981db11ba15d42ac927880af00745c98a9f154228cc0b8814b1d26) (ReplayFast.packedGroup 6 0xf6c62f81a91876137c17d80e1044216f4257894105f2002a033c8cf016a23940d885510da21cfc247849d044212043ff86c50402217405881f90821014e25983430b7900fe1298725003a011416881ef007e2b9402980f900ce29f45618a5315a22b3430c8cb5064a2e8c2958b610b3a1c0c3d6888d0ff205bc057934510c20d142398de1046618f425886d2815f0edc196820721b620ac22f860280cf014c07c8ae5178e019c53d815b196a16744da897900fb14c40374067978e03e45728b010516186465a832500ce2d842ce803312f2240c23b86c30e9e2e8c4ce89e714aa0f6411784de80a72b9454e8a7514962a7c5508aa500a609b403e852b039a187425b84d107721a7c2178ba307b61edc3dc87670d9e43bc5c0855880fb14ac029807d17460d1432180970eaa214412d869f0f860d2c2108423188a0cba03ec05304da14ac45985fd09b2069c46a800100fa02bc0428c5f09921edc3dc80d10d9d02be29d885111ca1f0434e809b8842108c189407d85d2355201fc01d04a607bc02282d1013603e43fc8b010c322d842ce803f14fa2a0c4968701006100fe1688b010c3216743fc804501f21e5c36481ef04a60c9403e8a5315a229a45d18083155a02bc40787250d9213bc79b803f12fa02d418c841f0311020e30c8ba30b3a18f46aa8d4b1f320194241407d96020c9430c859d16c232d474087f901f21b240f78725178e04540a48477125a0a2c26c853b00ce008c43e88e9120601f42d280f7010629647838a4901b61054508408381820cfc5948d3880fb23545e3861901062e8c59484a5018201f2041c61913de2acc041822b0d2d0306392873f0e9e1cdc5d182850eaa08bc0fb40af815e32e204dc01d04a607bc1688a9d14ea292c54f8da50ff2298404d8a99007e0f3c6f892310cf100fe3cb8b43007e06ea04dc253154a1e5c168863d1aaa123c4df86e1044209d426f871907b22a1c24a80ca800f000c0128007008e0b42003c0c1004a000c02282d1018a001c5d380f9160205743fa861901362a0452b8acf15aa2d842ce8ae515b60c940298bc708ee2e8c4ce40c5803a372c5d38b010fea02dc5408a57159e2ac4295810c8183009400182d1008e009400e8003008a0b4406080070ff22c040ae87f50c32026c4af8acf15b641a42cf8a93189a0354069859d082a052423f80db144903063648025003a000c02282d11b9602de58087f50c32257c5408acf156241a42cf91dd16c218f406a847f08ee24b47bf832d076e350c2dc822b20a1014e10983b7022d00960018025054e05440ae402580060b4402980250b86000c41880b70173199c1d240b7804a000c16880a59b961724884402580060b44012805384e620c49188b690cda495461d402582ba000c012911b079e20c4638866700a6011414a82d101362504572853f0ac62e4c6e580f90fea2b6c52b8acf15aa0c9c19f812f033e038407385bf0bda2822012c0530006011434482d1004a0c040ae402595ca2e4c6e580f90fea2b6c52b8acf15622b540128db1025e2dcc1068a8080a7000c029837502b9026e4178c54812f18fc19440478fea011a045c11d0891022653f8aaf064a012202dc48d14ee16ac34c819b009318642ce859f0c7a35540558d4305fa3e64263829a802b186452e8a6314de0c9431e8d550156350c6a582fd0869001e55181390007000c00a8049000d00e654e8a391586287c0e48ac4800f00540018039000e016c5538acb148618642ce8cb501f22a144b387250f622b4c0a28bc712f2070c361405b8fe2000e0038039000600340878039000e000c00687250f62005402d8967154e2b2c5698c6f14e2051400e8a4305163a6c1d6832f019a15ec722899080b700e40038003056200363a982c500b6119c006405b92c2442c1d183a7080e0a64005807b07a212440c5401f80ba1284248807a800700540018c6f00c2007c3f98290803f0054001802718de0f7400f402794961764528401f802a000c637801f0bb23ec200fc0150072001c00e8753058a000c10d8ae3200a31bc05d87b1128e2a7454f8a4b154228cc295833f16ce43e404b88190ec60aec5ae808b0329000e003872500721ec400a800312ce2a145538acb15a6296c0a28363003e2b6401386fb14e21f74358899b0466022402d83ad0d520524658899121dd016e722805a811307341d8842880b709fc4c88470804f0d8c0a289670e4a0e345218c9721f2219c3548650803f001c01c80150082026c9114003800e1c9401c87b1002a029400186fb258a11ec00e81ef1f621fcc5228a69145a29ac00f833d067e2d9c37887dd1c8a325c2958233004e2644019881921de15ec2cd877d01da217a001c0a5002a00740f780070e4a00e43d8838d000629d453d8a7d145e29fc37890f900621aa464b820b132200cc87781fb1961000e0528015003a07bc003872500721ec442580031026205497683df07ba33045258a53192e43e403286f1233a14ec4c88dc911460492001c0151096001c01c8753058a029400e81ef0e4a1ec405b800300b6294c51586f11c8a1f7464b899121de26d465886170756348c2508bb70745016e00380390ea60b1439287b1003e2d9c19f852b01c2009c40c876305762d7406080c30b3e185c173800d22160e8c8fc86f8804f192c32687030112220c45d805b039e)) (q (ReplayFast.packedGroup 6 0x2c7436086c302da084c1a7405f94962a8477a87f3160e016e53080cf143101665728005172628f476f8a2b1b262e2442a84a908ca16aa025cae5000a2e4c3448001154a2b445208ad721f21fc428285c7078609e439f86c1136a11fc4ba401d802a2b94000883f0d1200745538ab515a62b6456e8a430096014e56f80010fee41045388a2906fa02fa025ca4315a62b7c56e874112ce00143fa91e9191e2ca46e38052803b005400e907b23ce000441f80010fe61fbc56a8a6d1b260fcc4c580bf04420dfc9d3403d833a092200ec015013a32648f380051c262b945c98b030fde2b5455885c71b8e4134097850b033d0056000883f002a007456f8ab514860164025803d06ae2eec1b98245039630c450683fd0d8e07944628cd10ac215547bb86b91346307201ecad3154e09cc01e404b80020fcc45b8c1d000220fc4c580bf00960dfc466403d80021c045218967107e1a241fd81f1007229c401e8e9d1a0e08444ed8e8512ea477402a86c280b32b7c5698a4300022b743fb904114e200b4514401d8fe20072025c00122b620fc1e183f3116e203491e8323004b37d458e401d800220fc00a801d06ae02fc282401d803a479c0f89290803b0074012403d86fa09148ad8c31047e334436389fb059d009601287011722005464c800108361fbc3f98505006200b48e640258fde007456d40158002106c00280150c2e0fec60e82ab004a259c5538ab515a6290c81991dd01aa11fc0a4865111821fe41dd4025802a1fc41fd4015800a000441f8015007a012c0128aa714b62ad45698a43028a016413983c3007e2034172873f1a1628a202cc14512ce131434481f114e23a7401c82e51a0e08444ed8e8506b625d42dc80eb044a216475e40398072000202ac73f0d7e10c2012c025009700f40028001107e1a240258967154e2b7455a8ad314861d0438091e91652323c3d387f500a7171c1a7404ba3ce384c00281ef02ba1c04000841b071a0f0c406873f0fde2a8c5588a3f0a161aa401885c70d82082c1098477031900f656f87ef15b61fc401e403f80020f0c1fb880d0746055c58e403d83e24a3201cc44500ba1284582815916390056000883f0d12399400a8967154e2b7c55a8ad3148604a454b859d0b423efc0bd80cd00be1b0439f874d101a25d41e18272802b0054012c7f1003b07c42824015a6fe027434487ef15462b3c0f08a928013190c0988698800721fc3d680f71f3d00060128003008a0074000800901762b8c03082bf01fa040c36f80390bb22a7c8db8a19154a313c3828291044235d2004c025003a000c02282d1002a00f45d380f9001229ec0ad8a7d14fe39145b0859d0de226d4496807c8013000c1688025003a005401e8001008a00fc004825301fd00261688ac31d02281430c859d16c20c9465a8acd174e0cd45688ae50ff229a42048009155a040c8758355144247c411089df0da6097c22e8203065609aa004c6191746167431e80ab013e3e6403280e912fe002201fc03d004a007400a800100060114168803f0006094c07e840102b900fe5e380f9174e0cd45728b010c323a0419281d116c216744968477189e1fd414581490d8626445d180db133a288c6558088807b00940008003007a094c07e8aa308020b3201eca9f002a2a84378802514ea2a7400e8001066a000c02282d1101e2a9401e81cd0c3a13441dc8699174642dc32187f907e100f60018045004a00740008015153a29d45528a9f05a2251c55086f1064e09b401e8a991b96232c025853b007e065c61d8ffb170e049c33c83ab16aa442c196844f236e04248be404b8a2a3a4c8858763024d00fe2048a7510ae2394368822101520d54070810313fa0e2c0e7812304aa012a01eca9f15421bc44a382d10c7a02ac04980e10da208846ba88ca802b000419a80250006011416886c9007e005453e8ac3196a034c502832500922ab43c886de802b00fc00180010d92009400e804505a2005412980fd016d00563648335008a0b4401e801514f6056c61e81d114e63ad402d40158f2e1c9402282d101f22f1c5d386c9066a203c029832709b21b8c44388df0ff22c0430c8cb5064a16745d1816f08ee1fec31d8ffb1be202cc00a40538d920cd41688ac909d60c9438880490dbe2aca01ec2d1007a2a040ad8a8318ce06ac02c8c3c807b0b443648335007a2c0430c8e81196a0c942ce89790092216c1648ab11d6a282201ec6c9066a0b445648325007a0124559403f8002009454f801d14ea000c01f8aa5105e094c3c6908f1c3100fe54e82d1000e00fc4df848f1aaa2a640598be91be100fe110824504e9001e6e582d08003009400182d1000e00fc01380010bb22c02000c06104a6369400e80450b8602ec571821b00a62a842958aa5153e0c9c54e89470b460b4446580670136025c031816d039a0ee40008959065e08048db80c900aa18fc2b6869a80ab030c2d287ad0ece20ac440845b1e5e0d04110885d03c63f1c02a409b85a2190c0e383db18be1a6c97287b701c21b3c24785bc812f14ac5528327153a251c26285a5012e14543a58e931652261487788e5040246dc3b3846d08ea0d2c0268b8109461b4c110885d016212ac59d9084812f214429d809711ca1a6c04d87c080cf0c9c26285c305a222cc30085ff0bfa1a4c348861d0a7616e40008067032e) (ReplayFast.packedGroup 6 0xf669d8030805300a41c680131c5a000420d803d12c62b4456d8a27148246e41088746807b004c01480010096479c64c87ef144a0dbc5044029802601dc01f8015002605543238029014246ec54c8a1b06de27fa014c01500260554716892b071a000420d80750052281451d8a211e5600f467f402980263b2c716892b071a000420d806700ea00fc00a801302aa1904716892b071a00a40214075807e005400981550c8228640148ef5160e2a8201fc01326ea004c7168ecb12560e34000841b00ee00fc03a807d00ce281203ecfd71436182c51a407794a6292c51589f506de284203ac01500263b2c0aa87f11c5a24ac000838d083600fc01480650086019e4f9841713e10196566876d22c9010e021836f00a73b7c5838a3c8087000420d8a23141e43e481b81fb1cfd00fe495800108362a7c51991b70061004e01f91fd007e005405d8001071a033c7d880530c8e41ec88680150176001401f838d0002033c7d880530c76004c3f881ef0fde32644088acf00861c04031c00108362b3c02b8ad48087001405d871909662004070897705b619dc02187ef141231340904053a0f607bc002800108361fbc52b8a09147e0fa481b8cff0bb60adc0fd81c4807f00ec00a800503de000420d92d10fe629a45378a2d14c227dc8f18701006200f673f82b703f500ee00a801f80020f0c3f8801d807600f46cd801d0412047450b801f11fa05da00ec2cf06b9004e01f815d000200543f8803f17ee07bc99085f90836033c033806300ca2fdc029801d0c76004a033d3210b962f4465180bd0c8e3f5c04c4063802a2fdc990806300cb185c10c406397ee07bc990801d002618ec25089771001004e009907b0fde344456780ad141100763f7801d159d01862db85bb136625dc16d403f802a1fc4028803f0561014e0c084a11366498a01fc001078600ec01e880d03da00fc21c843d07ea09bc4b6403f8e3a00041e18ddd116e40f410e921b089609f200fc001078601d40af818b003e0f44045403d807600043fe8b1d051200fc0c583d1001500ee000849108ce2c7403d8299050100a600080290922119c403807b03720852014c00103da1ff401f88c500d9005601d801500022a9c2f085c9141a2ad413d803b002a2a9c2e48ab50002178450685dd152e07942e1883f005206fc0a0803d177e3074403830f23c2115201ec00103ca00f441f86b704e61092014c03b002a170c55385e1141a177454b80291452290c5698adf20822b72014c001070601341248029033900ee01d80150002014c030827b0bd206fc02c82b080c30054000883f24920dfc05f8e990b92489a02dc001047e22f202ad2a3011d00ee02a8021007500f6000883f00b219941c280d90d6d00ee0318ae50ba24c1400a85c3000200f401d83c30a0900f600a803d1606178408d405580c62b9400a800100c20154072820f00b617245578d971435018e0298021000200542e180a324920794158800100b21e642bf88fd0321014e00a80610b861fc4029404b80962a7a030c015014649243f891fd00020f0c0f2883f07f609e43428b110ec215fc1fa824680b3000441f83f5116e40f460e806680ab00042e180a32492013412483830051014e000883f07f60ce421282650d6614a4234403d8b8600041e180cf0bc2139401dc001033a06ba012c5c30002028c01e9248802b000441f80150076019403e8aa715a6290c0318ad900b209ec0298a0d01a632cc012805480b301f4569806315b2000401d8a4315be2a9c4b3801500ca20fc20d800500b22f1c13987f91b8e03e41e18651118201841dd857b1ed20522031c07d000200ec00a806304f60b4c7624063802a00ec031800104e601dc60e8807050622da03bc07d154e005401d80630002290c032800501f22b4c5e38a5b15be259c41f838d078600fc406873f00ee28a4108835b065a3a9c06d4077954e000452182e500ee0226094915280fb0054010803a804b000441f83c307e602fc81e880d06fa090c0124067807e346a02cc001107e0fec19c842500b212841cc839d1ef625dc6b9405b94962a8477a8cfd0fe6016a032c2871cc9018e00083fb0672109402c83991e92163c5cd889a80a72eec1b98065141900ee01d8ad315ba018c000883f00a6290a032c1e51a6a0f4a031c6890076259c5538adf15a62b743808741000a290c8f48c8f16521e9c4bc832f0fea167c0be89748077479c01d8ae520f62c0c2e880150d121fbc56a86cf091e1fc40f08425044e2a4a01dc03b23cd0186000841b019a0a3c19782b70775012e5518a33019e46d201dc505160600543f880010786109413c87ef1e921cfc00ecc2f15250056000883f002a2b9400e803b154e2b7c55a8ad315b2290c030804b00aa2eec1b9823f141a37bc005827300b10156000883f04e60fec01c8059001608fc68382111bda015436240619486259c52d80051b8e171c0978b89033e03cc0b98d6e8077007400a803b000220fc025850480b30fec04a404b80020f0c1f9898b017e40f46ee837f06fa0a7c12893a68077000402587f125220fec1e18279163a057c01d404b8002012c5728b930836016454c8a4d146a2abc3f8812f0fe61aa43b68dc714c633f41e182790e7e2c7410b816d13310166000804b15ca2e4c02c805f0fe2000434487f30d5201a41e182790e7e))) (q (q (ReplayFast.packedGroup 6 0x1d8c02282d11612236464582cb058200245618a9f1d022812004c0090bea013c38f8ccf091e04dc08f815480132b145508e81140d001e0008013000634c441983ff104a15948068efb001606dc4c592b10026011400a80010bca03ec57180031a6220cc1ff88250aca403400581971df61b2419a82d1061a0d4c02480068007004c16880030012318c00080130006179400482d10022029400f40118026000c00480010bca20cc7d3866718e2007c6108c530b860eba001c01305a2006c63180110005006e0088003004900460098045002a0004168841b0d9203ec1bd8ae30c76006c0168c2725a601cc6f38c0b0022325c63186190156020c3a68b2e805b03fc3fa8392803700041bd900d10660b443cb8b7700364bdc00540158002004c00a867f000220cc1be83ff0661005600982d1002a318c012c013000220cc168802d00120b2c26e40158002004c41980150006002400f85c30172009200fc01300060024000804505a2007c01780f90fea2b3c52b8ab115aa2f1c5b98db11b8e04bc9a3402f8096232a00fc00900023e9c1fc815c801330dc000400395ca004c168801f1726000c0238013003e00145728b93000601141688dcb0c3232d42ce87f901fe000420d89790061000e0028001008a20cc168841b005a2b8c16588cb09c23a0430c8bc70292000c526805514a9000e30c8ba316c23a0464b8009005e0abc55786ef000500be42989c1025e0ecc535402d98fe31e433c8b1a803f0984009401584aa004c000804505a2106c2f280fb06f618ec5808015003e1c645808d1915c61fd45518ab1255a01341c8401f800a2b8c0f780a7093e15d430d8f171a862a7c525801100690056000837b01f640342f288330f2e2c2c1658b770e32002c2b0802f1395004e009801515be2b4c637803f00262b7c5698701002a290c4b380010836007c0168a28803f004c56f8ad3002a2b2c5538c6f0002007c01d837f0226290c4b3841b0086014c54b803d03962ad456c814d0e7e015430b8def047e002c1e88681059d0156380825d1b8e391486a8b610b3a23fc23b86491339014e39289670229010e1bf811312ce106c0e880f90c322a5c01e81cb156a0ef456c8dc711fd00ee00a80131596290c5068aa706e6179c56f8ad312ce00ea01fcadd0e82053200fc01315be2b4c00a801f15ba1d04637814c803f004c56f8ad30e02290c00a800512ce000420d803f003e28a201fc01500262b4c01f8c6f154e010c089872515be1c045218a5b000a2b2c4b3800108360e0c00e8a711d3a045454b804d00a62ad40c182971c8a2b6438c839500aa015c39f874d0bbe06e44e08ae10016360406181d90eaa373c0708f9e80af058c27787bc80ab095417d8daf18960aac4cc4053809a29c474e838315be2b4c56589670bde105456c814d21f204bc3a5853b15c2030c6d0813f00a6070407086171ade1a644a8869e80a701341c18113083604fc1cf80e1182e35bc25083e50c76102a021c01315be1c045218015000a2b2c4b3800108362a9c63780f9196a1864066859d125a1fe4018403f802a004c5658a0d0bce2b7c5698a43000a259c553803b829a034c0569002806b15d438080350f8621a46758998805b088c1b88416803f088c20b4013803e41ec00f80130fe600ec537402980020fcc81e401f8052479c3f987010052007c64c83710045007e0148001002600b40ae8029003e004c00a800120421fbc56a8f631b2603841108484805b00b48fd402980524a4401d801280531fcc014403d8206010c08089bb02d500a600a8013003e1c04014803b00020dfc20d893b145a00fc1b8803c807f2984148893b066a00fc33a8a6b091e1db40c28d9314be1bbc46180432576298c40c817305be0fb2021c5ef15ed00fe53081130f22072c531809914bd00ee3f8803a803f004c00a801f1586281451d8a9f01a632d43f98a6923ce00ee00083f3131622dc81e829f037a00ea00fc0150e02007c01f80550446008a01fc015003e004c0ae803380020df41e183f31316370481e89dd18c2275c152401f802a004c000801f044600cc1f9898b116e40f414f81bd0fe200ee0b2815f00162c7403d87350aca0172019c05524263a644fb8cff1459007e00a87010026000420d8fb100662e4c00f87f323c627dc5168a6114d639fc6e381fa80670df405d802d03961fcc06f8a60805300547d840138562004c83d801315a200544b1838d0002106c0028a410fe200747658417144d004e01491e70052004c380838d000a008e5c8800108361fbc64c91cd0061004e0148013000a384c00a838d1f6200043808b910fe2033c2ec83830226106c3f78c990d52045464b80311526082c109804d0066185c0fd832f1962008c03385d9002a325c26c88df0e02000427e8463091e00ec2e88ad500c6010a01dc71918b60e5433b8c73030100a6029803b1d96004c3f88029007e0192029c00500761c041c6800108362e440298a11082e28aa029c015002600ec7d88701071a044c000841b17221fc4014803f00be176435480530062325c02b821300cf0214043864b0815014e0298a0e80af17643808001083600c464b82110426288c3b68057008704bc0cf83eb103100fe58e81ed000100a600083c30345007600083c30039004e00980151d9600a471680010836088c534893b145a) (ReplayFast.packedGroup 6 0x1c000841b01c6004c5698967148628a47148aa715ba08443fb8e45001d004e0048007001a0b4411191e7000e004c3848b788027001400380228023000c00682d1000e0044005800100da2c3c0094011801a0b440048005000e000420d801115a6259c5218a291c522a9c56e82110fee323c0074011800e002400682d10006000441e822300d20f0c008801307ea0f2425d8c0503d616dc2e085f9025a04cc22c831d0fb20e3c12b401380020f0c1b583a302be2ee2008c005000e41f401189d4801b000c0008011160200340008009000a001c20d87f115a62ad44b38a43145238a455382110c3247741e6847f071a003e03786c2801b000c00d8b01001a003c637821b0bb24014581400f801a2c04001801b0fe22a9c19b8619200a2532006cb010006006c3d88009000a001c83e83c10e4a00342ec8027128e28cc54f8a1915423e448db822d19ea427c4ac852300d605e44c8400d80120014001801b07821c94003907d0f622e4c3f88ad3148628a45538ad901f22f1c6f690f9132100260008003107a001c00980fd001a003c1e183f3131600a481080091b82261c11d8455063a0a946cf9161239e005c0c982570e7e1f646028d690fe21f32009c001000620f4006800f07860fcc4c5802900420dfc4668dc106aa08ec22a81fd063a0a92007c15d001b0004001800704a61d4c00683cd07860fcc4c5802904ae37740de81871b72059c4d78071036500360018253000e0034005c22300d10026000883d07860fcc4c5802102be05941bf8bb903d2095c22a831d071d001e01280030002001c016800b0012007419b40098002003c20780090029002e0018007005a0b44017803323b1001e01680010006001c0058ab5002308a4129815c8017000c01680110016004c0008019003b08a40ae40198022000c016800b066e004e000883d000e094c0208753154e290c5658ad90c320ef47a3898f00322a5a005c011005a0004001831f107a0b4469289671596296c0028a43154e007456e91d90512002c00f801315b1007e08686f1210100761688003154e290c5658967008200746978a71021a08d41f1833c802300b40018031003e0574000831f107a094c0088aa714862b2c4d7861907fa041401540318006007c01682d114e23cc4000837d063e20f400889af07fa39c4228805d173500b60018031005a1fc4019c0010786023413c402d805a0572004c001107a0022018c003006200b4000831f107a001c0ae828900662abc00580138f1e07ac03f400b80020f0c00983f503aa002a019c00100060094016803102ba033c1e1831f240e1c5c42587ef0c8e295c7bf8fd7091e282437081470dfd00c63f8802d0d92001c407800302ba00cc38d8031221900ce00083c3063e20f41a48bb9100e062c0af8c13096900c6364880f076a191c3f791c6805b000c06b802c805f00043a983fb04f21f3c01c83cb135e05da016c7f1003a0ac2012c003003e0574001800106fa0c7c41e8011135e0ff40d68456802300443a98001063e20f43f480811cf636e200fc00106fa0f0c1f98b98801307940c78c56800f0024001801b000220f40128079003e00b40038aa70252086c000859d0c2e095c0ae4007803e2c0c0048001000620f40128079005a001c00f821b1f62479c3e28b9300361fbc64c8115152500b601e8018803f009400480070006006c016801f005e2b2c5698a9703a22a9a017c003000e002401287f1003f00b4000838300f2006c18f883d003a007c104805d1736383464a845917320e3c0ec82a1052626bc08184412405009600480070006006c000841b01760094016802f0e7e2ee40b6803115ba2b2c4b38a4315a62a9c5068ad906e6034c37889b50f4e0cbc3fb81fa8063000c00d800700120094016802f17721d7c000883d0fe20e3c0ae800102be0a24237402f80020c7c38d883d0b0e2e6c04087a5101a2ebc17b895c805b000418f871b107a161c5cd875301023fac4d78c151d2e136a012c0030036005400485f9000e000c01287f1005a000441e837d006619ac10485bb0b6e26cc0c082db0922305a016c00700120004001883d00c20824144815c804b00242fc800700061fc400f82090b7616dc030810b136626bc6dc401f8ea600043c592951cf60c5a004c003001200040f28079070617b41568f8f160900260018001001e006c0048014803700dc00040098036000c000800f000e0c7c41e801f06fa016c00487f107f60ce425089b30b8208fc0108c17092e002a010c00107860efa00fc00703ce000a00dc0030002003c2078021002b290c5538129054500460008753063e20f41be823f001226bc0058583240500260ee83fd08ad001e00880030e2e000418f883d000e105425985871736002437f87eb165a16040054009982a3a5c4004007802200040018007001201e40bf815c8013000418f87170012001c07d85f90782001c38b89c7103a082425c880112ee1222008c00101f6004455380cf0a0900460018001001e00542f480fb002202245214015800201e41c181108023000c38b89c7180a22f400587f10021004e00083c307ea1152008c00103ba0fec250838902b22ee2004c37d0f2201446144007800220f43c2875317cd000e00980011066000c00380090f520572004c015000e000400980031a6220cc1ff88250aca)) (q (ReplayFast.packedGroup 1 0x14003803302b9001e3f8800500021fd456e822904e500160018007001a0b44002800b0ea600041e182c50122095a002c01115c600341688009000a) (ReplayFast.packedGroup 0 0x6001c002802f04e600043a9825700b230743c488fc800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2173255 : (runProg 6 (evenMask 217) (s2173255,get4 s2173255 0) p2173255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h58 h59 h60 h61 h64 h122 h125 h126 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2173255 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u126 (R u122 Z3197 122) 126),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z4023,Z845,Z845⟩,Z1569,(R u61 Z2286 61)⟩,⟨⟨(R u7 Z287 7),Z3425,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z4097,Z1002,Z1002⟩,Z1715,Z2431⟩,⟨⟨Z507,Z3816,Z507,Z507⟩,Z1174,Z1881,(R u60 Z2658 60)⟩,⟨⟨(R u70 Z661 70),Z3951,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1409,Z2043,Z2829⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3257,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,(R Z4041 u114 114),Z898,Z898⟩,Z1595,Z2336⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3498,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,(R Z4117 u106 106),Z1048,Z1048⟩,Z1763,Z2462⟩,⟨⟨(R Z551 u140 140),Z3897,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1210,(R u6 Z1923 6),(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u7 Z701 7),Z3967,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R Z2141 u41 41) u58 58) u170 170),Z2849⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3310,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z929,(R Z4059 u90 90),Z929,Z929⟩,Z1624,Z2385⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3603,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1091 70),Z4139,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1797,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨Z578,Z3914,Z578,Z578⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u7 Z1965 7),Z2754⟩,⟨⟨Z739,Z3987,Z739,Z739⟩,Z1510,(R (R Z2222 u105 105) u123 123),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3375,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z975 u148 148),(R Z4079 u106 106),(R Z975 u148 148),(R Z975 u148 148)⟩,(R u1 Z1653 1),Z2411⟩,⟨⟨Z474,Z3663,Z474,Z474⟩,(R u7 Z1129 7),Z1833,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z618,Z3930,Z618,Z618⟩,Z1381,(R u71 Z2002 71),(R Z2802 u114 114)⟩,⟨⟨Z778,Z4003,Z778,Z778⟩,Z1544,(R u60 Z2239 60),Z2904⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u126 (R u122 Z3202 122) 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z852,Z4027,Z852,Z852⟩,Z1573,Z2311⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3443,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,Z4103,Z1022,Z1022⟩,(R (R Z1743 u106 106) u114 114),Z2435⟩,⟨⟨Z516,Z3823,Z516,Z516⟩,Z1184,Z1889,(R u60 Z2662 60)⟩,⟨⟨(R u70 Z670 70),Z3955,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1425 u90 90) u124 124),Z2051,Z2835⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3261 u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z903,Z4047,Z903,Z903⟩,(R (R Z1610 u64 64) u160 160),(R Z2354 u62 62)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3506,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1055 u69 69),Z4123,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1773,Z2471⟩,⟨⟨Z558,Z3902,Z558,Z558⟩,Z1283,(R u70 Z1935 70),(R u61 Z2715 61)⟩,⟨⟨(R Z709 u143 143),Z3971,(R Z709 u143 143),(R Z709 u143 143)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2191 u41 41) u59 59) u171 171),Z2855⟩⟩,⟨⟨⟨Z163,Z3319,Z163,Z163⟩,⟨Z937,Z4065,Z937,Z937⟩,Z1629,Z2389⟩,⟨⟨Z427,Z3613,Z427,Z427⟩,⟨(R u70 Z1099 70),Z4143,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1801,Z2594⟩,⟨⟨Z586,(R Z3918 u106 106),Z586,Z586⟩,Z1356,(R u7 Z1973 7),Z2760⟩,⟨⟨Z751,Z3991,Z751,Z751⟩,(R u126 Z1522 126),(R u60 Z2226 60),Z2888⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3382,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z982,(R Z4083 u114 114),Z982,Z982⟩,(R u65 Z1679 65),Z2415⟩,⟨⟨Z481,Z3690,Z481,Z481⟩,(R u71 Z1144 71),Z1842,(R Z2645 u123 123)⟩,⟨⟨(R Z627 u69 69),Z3938,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1386,Z2011,Z2809⟩,⟨⟨Z787,Z4007,Z787,Z787⟩,Z1552,(R u60 Z2243 60),Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u61 Z3225 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z4033,Z860,Z860⟩,Z1579,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z308 71),Z3470,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z4107,Z1032,Z1032⟩,Z1748,Z2446⟩,⟨⟨Z526,Z3865,Z526,Z526⟩,Z1193,(R Z1900 u69 69),Z2666⟩,⟨⟨(R u70 Z677 70),Z3959,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u61 Z1437 61),Z2061,Z2839⟩⟩,⟨⟨⟨Z88,(R u126 Z3293 126),Z88,Z88⟩,⟨Z911,(R Z4051 u90 90),Z911,Z911⟩,Z1614,(R u126 Z2363 126)⟩,⟨⟨Z368,Z3524,Z368,Z368⟩,⟨(R u6 Z1069 6),Z4127,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1778,Z2481⟩,⟨⟨Z562,Z3906,Z562,Z562⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u70 Z1944 70),Z2736⟩,⟨⟨(R u71 Z721 71),Z3979,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1484,Z2201,Z2859⟩⟩,⟨⟨⟨Z189,Z3327,Z189,Z189⟩,⟨Z947,Z4069,Z947,Z947⟩,Z1635,Z2394⟩,⟨⟨Z434,Z3639,Z434,Z434⟩,⟨Z1105,(R Z4149 u114 114),Z1105,Z1105⟩,(R Z1821 u164 164),(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨(R Z602 u5 5),Z3922,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1372 u89 89) u123 123),(R Z1979 u167 167),(R Z2778 u62 62)⟩,⟨⟨Z760,Z3995,Z760,Z760⟩,Z1535,Z2230,Z2892⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3388,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z990,Z4089,Z990,Z990⟩,Z1696,Z2420⟩,⟨⟨Z490,Z3743,Z490,Z490⟩,(R u71 Z1152 71),Z1849,(R u60 Z2649 60)⟩,⟨⟨(R u6 Z642 6),Z3943,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u60 Z1390 60),Z2023,Z2813⟩,⟨⟨(R u1 Z795 1),Z4015,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1560,Z2267,(R u61 (R u57 Z3117 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,(R Z4037 u106 106),Z872,Z872⟩,Z1586,Z2330⟩,⟨⟨(R u71 Z312 71),Z3489,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,(R Z4113 u106 106),Z1039,Z1039⟩,Z1754,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z532,Z3870,Z532,Z532⟩,Z1200,(R u6 Z1912 6),Z2683⟩,⟨⟨(R u7 Z688 7),Z3963,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1456,Z2132,Z2844⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3300,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z921,(R Z4055 u90 90),Z921,Z921⟩,Z1620,(R Z2377 u106 106)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3548,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R u6 Z1076 6),(R Z4133 u114 114),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1786,Z2485⟩,⟨⟨Z574,Z3910,Z574,Z574⟩,Z1328,(R u70 Z1950 70),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z729 71),(R Z3983 u90 90),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1493,(R Z2218 u105 105),Z2875⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3353,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z957,Z4073,Z957,Z957⟩,Z1639,Z2404⟩,⟨⟨Z443,Z3645,Z443,Z443⟩,⟨(R u7 Z1118 7),Z4157,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1828,Z2626⟩,⟨⟨Z610,(R Z3926 u114 114),Z610,Z610⟩,Z1376,(R u71 Z1994 71),(R u126 Z2787 126)⟩,⟨⟨Z771,Z3999,Z771,Z771⟩,Z1539,(R u60 Z2235 60),Z2898⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3415,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z4093,Z998,Z998⟩,Z1704,Z2425⟩,⟨⟨Z501,Z3756,Z501,Z501⟩,Z1158,(R Z1874 u5 5),Z2653⟩,⟨⟨(R u6 Z650 6),(R Z3947 u90 90),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u60 Z1394 60),Z2034,Z2818⟩,⟨⟨(R u65 Z821 65),Z4019,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1564,(R (R Z2275 u106 106) u124 124),(R u61 (R u57 Z3124 57) 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u126 Z3198 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z4024,Z847,Z847⟩,Z1570,(R (R Z2298 u41 41) u173 173)⟩,⟨⟨(R u7 Z295 7),Z3427,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z4098,Z1003,Z1003⟩,Z1716,Z2432⟩,⟨⟨Z510,Z3817,Z510,Z510⟩,Z1176,Z1883,Z2659⟩,⟨⟨(R u70 Z664 70),Z3952,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1418,Z2045,Z2832⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3258 u123 123) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z899,Z4042,Z899,Z899⟩,Z1601,Z2340⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3500,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),(R Z4118 u106 106),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1768,Z2467⟩,⟨⟨(R Z552 u140 140),Z3898,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1212,(R u6 Z1924 6),(R (R Z2699 u114 114) u124 124)⟩,⟨⟨(R u7 Z703 7),Z3968,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2143 u58 58) u170 170),Z2850⟩⟩,⟨⟨⟨Z141,(R Z3315 u124 124),Z141,Z141⟩,⟨Z931,(R Z4062 u90 90),Z931,Z931⟩,Z1626,Z2386⟩,⟨⟨Z421,Z3608,Z421,Z421⟩,⟨(R u70 Z1093 70),(R Z4140 u114 114),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1798,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨Z579,Z3915,Z579,Z579⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1967 7),Z2756⟩,⟨⟨Z745,Z3988,Z745,Z745⟩,(R u126 Z1511 126),Z2223,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3376,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z976 u148 148),Z4080,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2412⟩,⟨⟨Z477,Z3668,Z477,Z477⟩,(R u7 Z1130 7),Z1837,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z619,Z3931,Z619,Z619⟩,(R u60 Z1382 60),(R u71 Z2003 71),Z2806⟩,⟨⟨Z781,Z4004,Z781,Z781⟩,Z1545,(R u60 Z2240 60),Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 (R u122 Z3203 122) 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z4028,Z854,Z854⟩,Z1575,Z2317⟩,⟨⟨(R u71 Z301 71),Z3445,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z4104,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1744 u106 106) u114 114),Z2437⟩,⟨⟨Z519,Z3824,Z519,Z519⟩,Z1186,Z1890,Z2663⟩,⟨⟨(R u70 Z673 70),Z3956,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1427 u90 90) u124 124),Z2054,Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3262 u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,(R Z4048 u90 90),Z905,Z905⟩,(R (R Z1611 u64 64) u160 160),Z2357⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3517,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z4124,Z1057,Z1057⟩,Z1774,Z2474⟩,⟨⟨Z559,Z3903,Z559,Z559⟩,Z1286,(R u70 Z1938 70),(R (R Z2723 u49 49) u181 181)⟩,⟨⟨(R u71 Z714 71),Z3972,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,(R (R (R Z2193 u41 41) u59 59) u171 171),Z2856⟩⟩,⟨⟨⟨Z164,Z3320,Z164,Z164⟩,⟨Z939,(R Z4066 u106 106),Z939,Z939⟩,Z1631,Z2390⟩,⟨⟨Z428,Z3632,Z428,Z428⟩,⟨(R u70 Z1100 70),Z4146,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1804,Z2604⟩,⟨⟨Z587,Z3919,Z587,Z587⟩,Z1365,(R u7 Z1976 7),Z2765⟩,⟨⟨Z752,Z3992,Z752,Z752⟩,(R u126 Z1523 126),Z2227,Z2889⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3384,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z984,Z4084,Z984,Z984⟩,(R (R Z1687 u105 105) u113 113),Z2416⟩,⟨⟨Z484,Z3691,Z484,Z484⟩,(R u71 Z1146 71),Z1846,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z628 u69 69),Z3940,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1387,Z2016,Z2810⟩,⟨⟨Z789,Z4008,Z789,Z789⟩,Z1553,Z2254,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u61 Z3226 61),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z4034,Z863,Z863⟩,Z1581,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z309 71),Z3471,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z4108,Z1034,Z1034⟩,Z1749,Z2448⟩,⟨⟨Z527,Z3866,Z527,Z527⟩,Z1194,(R Z1901 u69 69),(R u60 Z2667 60)⟩,⟨⟨(R u70 Z679 70),Z3960,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u61 Z1438 61),Z2062,Z2840⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u126 Z3294 126),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,(R (R Z4052 u90 90) u106 106),Z913,Z913⟩,Z1615,(R u126 Z2365 126)⟩,⟨⟨(R u1 Z370 1),Z3545,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z4128,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1780,Z2482⟩,⟨⟨Z563,(R Z3907 u90 90),Z563,Z563⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1946 70),Z2742⟩,⟨⟨(R u71 Z723 71),Z3980,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,Z2205,Z2862⟩⟩,⟨⟨⟨Z190,Z3328,Z190,Z190⟩,⟨Z950,(R Z4070 u114 114),Z950,Z950⟩,Z1636,Z2395⟩,⟨⟨Z437,Z3641,Z437,Z437⟩,⟨Z1110,(R Z4152 u114 114),Z1110,Z1110⟩,(R Z1823 u164 164),(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨(R Z604 u5 5),Z3923,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1373 u123 123),(R u71 Z1988 71),(R u126 Z2781 126)⟩,⟨⟨Z761,Z3996,Z761,Z761⟩,Z1536,(R u60 Z2231 60),Z2894⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3390,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,Z4090,Z992,Z992⟩,Z1698,Z2421⟩,⟨⟨Z493,Z3746,Z493,Z493⟩,(R u71 Z1153 71),Z1850,Z2650⟩,⟨⟨(R u6 Z644 6),Z3944,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u60 Z1391 60),Z2025,Z2814⟩,⟨⟨(R u1 Z798 1),(R Z4016 u90 90),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1561,(R (R Z2270 u106 106) u124 124),(R u61 (R u57 Z3118 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3245,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z895 u90 90) u114 114),Z4038,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1587,Z2331⟩,⟨⟨(R u71 Z313 71),Z3491,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,(R Z4114 u106 106),Z1041,Z1041⟩,Z1757,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z534,Z3871,Z534,Z534⟩,Z1202,(R u6 Z1918 6),Z2692⟩,⟨⟨(R u7 Z691 7),Z3964,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,Z2135,Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u126 Z3304 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z925,(R (R Z4056 u90 90) u114 114),Z925,Z925⟩,Z1621,Z2382⟩,⟨⟨(R u65 Z396 65),Z3550,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z4134,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1789,Z2486⟩,⟨⟨Z575,Z3911,Z575,Z575⟩,Z1339,(R u70 Z1951 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z730 71),(R Z3984 u90 90),(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1505 u62 62),(R (R Z2219 u105 105) u123 123),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3355,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z958,Z4076,Z958,Z958⟩,Z1640,Z2406⟩,⟨⟨Z446,Z3647,Z446,Z446⟩,⟨(R u7 Z1120 7),Z4158,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1830,Z2627⟩,⟨⟨Z612,Z3927,Z612,Z612⟩,Z1378,(R u71 Z1997 71),(R u126 Z2788 126)⟩,⟨⟨Z772,Z4000,Z772,Z772⟩,Z1540,Z2236,Z2901⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3417,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z4094,Z999,Z999⟩,Z1705,Z2427⟩,⟨⟨Z503,Z3757,Z503,Z503⟩,Z1163,(R Z1875 u5 5),Z2654⟩,⟨⟨(R u6 Z651 6),(R Z3948 u90 90),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u60 Z1395 60),Z2038,Z2819⟩,⟨⟨(R u65 Z824 65),Z4020,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1565,Z2276,(R (R u61 Z3129 61) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u126 Z3200 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,(R Z4025 u114 114),Z849,Z849⟩,Z1571,Z2304⟩,⟨⟨(R u7 Z296 7),Z3430,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z4101,Z1004,Z1004⟩,Z1720,Z2433⟩,⟨⟨Z512,Z3818,Z512,Z512⟩,Z1178,Z1884,Z2660⟩,⟨⟨(R u70 Z667 70),Z3953,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1423 u90 90) u124 124),Z2048,Z2833⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3259 u123 123) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z900,Z4043,Z900,Z900⟩,(R Z1608 u160 160),Z2342⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3501,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),(R Z4119 u106 106),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1769,Z2469⟩,⟨⟨(R Z553 u140 140),Z3900,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1213,(R u6 Z1925 6),Z2700⟩,⟨⟨(R u7 Z704 7),Z3969,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),Z2170,Z2853⟩⟩,⟨⟨⟨Z161,Z3317,Z161,Z161⟩,⟨Z933,Z4063,Z933,Z933⟩,Z1627,Z2387⟩,⟨⟨Z424,Z3610,Z424,Z424⟩,⟨(R u70 Z1095 70),Z4141,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1799,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨Z580,Z3916,Z580,Z580⟩,Z1353,(R u7 Z1968 7),Z2757⟩,⟨⟨Z746,Z3989,Z746,Z746⟩,(R u126 Z1516 126),Z2224,Z2886⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3378,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z977 u148 148),Z4081,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u65 Z1670 65),Z2413⟩,⟨⟨Z478,Z3670,Z478,Z478⟩,(R u71 Z1139 71),Z1839,(R Z2643 u113 113)⟩,⟨⟨Z622,Z3932,Z622,Z622⟩,(R u60 Z1384 60),(R u71 Z2004 71),Z2807⟩,⟨⟨Z784,Z4005,Z784,Z784⟩,Z1546,Z2241,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 (R Z3208 u125 125) 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z4031,Z856,Z856⟩,Z1576,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z302 71),Z3446,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z4105,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1745 u106 106) u114 114),Z2439⟩,⟨⟨Z521,Z3825,Z521,Z521⟩,Z1190,Z1892,(R u60 Z2664 60)⟩,⟨⟨(R u70 Z674 70),(R Z3957 u106 106),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,Z2059,Z2837⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3263 u123 123) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z907,(R Z4049 u90 90),Z907,Z907⟩,(R (R Z1612 u64 64) u160 160),(R u126 Z2358 126)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3519,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),(R Z4125 u114 114),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1775,Z2476⟩,⟨⟨Z560,Z3904,Z560,Z560⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u70 Z1940 70),Z2729⟩,⟨⟨(R u71 Z717 71),Z3977,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1482,(R (R (R Z2194 u41 41) u59 59) u171 171),Z2857⟩⟩,⟨⟨⟨Z187,Z3321,Z187,Z187⟩,⟨Z942,Z4067,Z942,Z942⟩,Z1633,Z2392⟩,⟨⟨Z431,Z3633,Z431,Z431⟩,⟨(R u70 Z1102 70),(R Z4147 u114 114),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1812,Z2613⟩,⟨⟨Z592,Z3920,Z592,Z592⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1977 7),Z2766⟩,⟨⟨Z755,(R Z3993 u106 106),Z755,Z755⟩,(R Z1528 u90 90),Z2228,Z2890⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3385,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z986,Z4085,Z986,Z986⟩,Z1693,Z2418⟩,⟨⟨Z486,Z3696,Z486,Z486⟩,(R u71 Z1148 71),Z1847,Z2647⟩,⟨⟨Z633,Z3941,Z633,Z633⟩,(R u60 Z1388 60),Z2019,Z2811⟩,⟨⟨Z790,Z4013,Z790,Z790⟩,Z1555,Z2256,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u61 Z3227 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z4035,Z866,Z866⟩,Z1584,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z310 71),Z3472,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z4109,Z1035,Z1035⟩,Z1751,Z2450⟩,⟨⟨Z528,Z3867,Z528,Z528⟩,Z1196,Z1905,Z2679⟩,⟨⟨Z682,Z3961,Z682,Z682⟩,(R u61 Z1443 61),Z2063,Z2841⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3298,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,(R Z4053 u90 90),Z916,Z916⟩,Z1616,(R u126 Z2369 126)⟩,⟨⟨(R u1 Z373 1),Z3546,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z4131,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1783,Z2483⟩,⟨⟨Z569,(R Z3908 u90 90),Z569,Z569⟩,Z1322,(R u70 Z1947 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3981,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,Z2214,Z2863⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3351,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z4071,Z951,Z951⟩,Z1637,Z2399⟩,⟨⟨Z440,Z3642,Z440,Z440⟩,⟨(R u7 Z1113 7),Z4153,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1824 u164 164),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z607,Z3924,Z607,Z607⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1991 71),Z2782⟩,⟨⟨Z763,Z3997,Z763,Z763⟩,Z1537,(R u60 Z2233 60),Z2896⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3412,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z995,(R Z4091 u106 106),Z995,Z995⟩,Z1699,Z2422⟩,⟨⟨Z495,Z3749,Z495,Z495⟩,(R u71 Z1155 71),Z1851,Z2651⟩,⟨⟨(R u6 Z647 6),Z3945,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1392,Z2028,Z2815⟩,⟨⟨(R u1 Z804 1),Z4017,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1562,(R (R Z2272 u106 106) u124 124),(R u61 (R u57 Z3122 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3246,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z896 u90 90) u114 114),Z4039,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1589,Z2333⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3495,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,(R Z4115 u106 106),Z1043,Z1043⟩,Z1758,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z538,Z3872,Z538,Z538⟩,Z1204,(R u6 Z1920 6),(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R u7 Z694 7),(R Z3965 u114 114),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,(R (R (R Z2138 u41 41) u58 58) u170 170),Z2846⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u126 Z3305 126),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,(R Z4057 u90 90),Z926,Z926⟩,Z1622,Z2383⟩,⟨⟨(R u65 Z399 65),Z3551,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z4135,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1794,Z2487⟩,⟨⟨Z576,Z3912,Z576,Z576⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),Z1952,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3985,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1506 u62 62),(R (R Z2220 u105 105) u123 123),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3372,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z963,Z4077,Z963,Z963⟩,(R u1 Z1644 1),Z2409⟩,⟨⟨Z448,Z3651,Z448,Z448⟩,⟨(R u7 Z1122 7),Z4161,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1831,Z2630⟩,⟨⟨Z613,Z3928,Z613,Z613⟩,(R u60 Z1379 60),(R u71 Z1999 71),(R u126 Z2793 126)⟩,⟨⟨Z775,(R Z4001 u114 114),Z775,Z775⟩,Z1541,(R u60 Z2237 60),Z2902⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3422,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,(R Z4095 u114 114),Z1000,Z1000⟩,Z1707,Z2429⟩,⟨⟨Z504,Z3810,Z504,Z504⟩,Z1168,(R Z1876 u5 5),(R u60 Z2655 60)⟩,⟨⟨(R u6 Z653 6),Z3949,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1406,Z2039,Z2823⟩,⟨⟨(R u65 Z830 65),(R Z4021 u106 106),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1566,(R u61 Z2279 61),(R u126 (R u122 Z3195 122) 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u126 (R u122 Z3201 122) 126),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z850,Z4026,Z850,Z850⟩,Z1572,Z2306⟩,⟨⟨(R u7 Z297 7),Z3441,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1005,(R Z4102 u106 106),Z1005,Z1005⟩,(R Z1742 u114 114),Z2434⟩,⟨⟨Z513,Z3820,Z513,Z513⟩,Z1181,Z1886,(R u60 Z2661 60)⟩,⟨⟨(R u70 Z668 70),Z3954,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1424 u90 90) u124 124),Z2049,Z2834⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3260 u123 123) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z4044,Z902,Z902⟩,(R (R Z1609 u64 64) u160 160),(R Z2353 u62 62)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3505,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1054 u69 69),(R Z4122 u106 106),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1772,Z2470⟩,⟨⟨Z557,Z3901,Z557,Z557⟩,Z1214,(R Z1926 u166 166),(R u61 Z2702 61)⟩,⟨⟨(R u7 Z706 7),Z3970,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1479 u89 89) u125 125),Z2188,Z2854⟩⟩,⟨⟨⟨Z162,Z3318,Z162,Z162⟩,⟨Z935,Z4064,Z935,Z935⟩,Z1628,Z2388⟩,⟨⟨Z425,Z3611,Z425,Z425⟩,⟨(R u70 Z1097 70),Z4142,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1800,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z581,(R Z3917 u106 106),Z581,Z581⟩,Z1354,(R u7 Z1971 7),Z2759⟩,⟨⟨Z749,Z3990,Z749,Z749⟩,(R u126 Z1517 126),Z2225,Z2887⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3380,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,Z4082,Z981,Z981⟩,(R u65 Z1673 65),Z2414⟩,⟨⟨Z480,Z3689,Z480,Z480⟩,(R u71 Z1142 71),Z1841,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z625,Z3937,Z625,Z625⟩,(R u60 Z1385 60),Z2005,Z2808⟩,⟨⟨Z786,Z4006,Z786,Z786⟩,Z1547,(R u60 Z2242 60),Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,(R Z4032 u90 90),Z858,Z858⟩,Z1578,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z303 71),Z3469,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1028 u5 5),(R Z4106 u114 114),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1746,Z2444⟩,⟨⟨Z522,Z3854,Z522,Z522⟩,Z1191,Z1895,(R u60 Z2665 60)⟩,⟨⟨(R u70 Z676 70),(R Z3958 u106 106),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u61 Z1432 61),Z2060,Z2838⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u126 Z3292 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z909,(R Z4050 u90 90),Z909,Z909⟩,(R (R Z1613 u64 64) u160 160),Z2359⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3521,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4126,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1777,Z2478⟩,⟨⟨Z561,Z3905,Z561,Z561⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u70 Z1941 70),Z2730⟩,⟨⟨(R u71 Z720 71),Z3978,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1483,(R (R Z2195 u59 59) u171 171),Z2858⟩⟩,⟨⟨⟨Z188,Z3322,Z188,Z188⟩,⟨Z945,Z4068,Z945,Z945⟩,Z1634,Z2393⟩,⟨⟨Z433,Z3635,Z433,Z433⟩,⟨(R u70 Z1103 70),(R Z4148 u114 114),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1820 u164 164),(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R Z601 u5 5),Z3921,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1978 7),(R Z2777 u62 62)⟩,⟨⟨Z758,(R Z3994 u106 106),Z758,Z758⟩,Z1534,(R u60 Z2229 60),Z2891⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3386,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z987,Z4086,Z987,Z987⟩,Z1695,Z2419⟩,⟨⟨Z487,Z3742,Z487,Z487⟩,(R u71 Z1150 71),Z1848,Z2648⟩,⟨⟨(R u6 Z638 6),Z3942,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1389,Z2022,Z2812⟩,⟨⟨Z792,Z4014,Z792,Z792⟩,Z1558,Z2258,(R u61 (R u57 Z3116 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3231,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z4036,Z868,Z868⟩,Z1585,Z2329⟩,⟨⟨(R u71 Z311 71),Z3488,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z4112,Z1037,Z1037⟩,Z1752,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z530,Z3868,Z530,Z530⟩,Z1198,(R u6 Z1909 6),Z2680⟩,⟨⟨Z686,Z3962,Z686,Z686⟩,(R (R Z1449 u25 25) u157 157),Z2128,Z2843⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3299,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z919,(R Z4054 u90 90),Z919,Z919⟩,Z1618,(R u126 Z2371 126)⟩,⟨⟨(R u1 Z379 1),Z3547,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z4132,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1784,Z2484⟩,⟨⟨Z572,Z3909,Z572,Z572⟩,Z1327,(R u70 Z1949 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3982,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1492,(R (R Z2217 u105 105) u123 123),Z2869⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3352,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z4072,Z952,Z952⟩,Z1638,Z2401⟩,⟨⟨Z442,Z3644,Z442,Z442⟩,⟨(R u7 Z1116 7),Z4154,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1825 u164 164),(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨Z609,(R Z3925 u114 114),Z609,Z609⟩,Z1375,(R u71 Z1993 71),Z2783⟩,⟨⟨Z768,Z3998,Z768,Z768⟩,Z1538,Z2234,Z2897⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3413,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z996,Z4092,Z996,Z996⟩,Z1701,Z2424⟩,⟨⟨Z496,Z3750,Z496,Z496⟩,(R u71 Z1156 71),Z1852,(R u60 Z2652 60)⟩,⟨⟨(R u6 Z648 6),Z3946,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u60 Z1393 60),Z2033,Z2817⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4018,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1563,(R (R Z2273 u106 106) u124 124),(R u61 (R u57 Z3123 57) 61)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3247,Z35,Z35⟩,⟨(R (R Z897 u90 90) u114 114),Z4040,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1590,Z2334⟩,⟨⟨Z315,Z3496,Z315,Z315⟩,⟨Z1045,(R (R Z4116 u106 106) u114 114),Z1045,Z1045⟩,Z1760,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z550 u140 140),Z3896,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1207,(R u6 Z1921 6),(R (R Z2695 u114 114) u124 124)⟩,⟨⟨(R u7 Z695 7),(R Z3966 u114 114),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,(R (R (R Z2140 u41 41) u58 58) u170 170),Z2847⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u126 Z3306 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,(R Z4058 u90 90),Z928,Z928⟩,Z1623,Z2384⟩,⟨⟨(R u65 Z405 65),Z3602,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4136,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1795,Z2560⟩,⟨⟨Z577,Z3913,Z577,Z577⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),Z1958,Z2753⟩,⟨⟨Z735,Z3986,Z735,Z735⟩,Z1509,(R Z2221 u123 123),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3373,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z973 u148 148),Z4078,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u1 Z1647 1),Z2410⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3661,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u7 Z1127 7),Z4164,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1832,Z2639⟩,⟨⟨Z616,Z3929,Z616,Z616⟩,Z1380,(R u71 Z2000 71),(R u126 Z2794 126)⟩,⟨⟨Z777,(R Z4002 u114 114),Z777,Z777⟩,Z1543,Z2238,Z2903⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3424,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z4096,Z1001,Z1001⟩,Z1710,Z2430⟩,⟨⟨Z506,Z3811,Z506,Z506⟩,Z1172,Z1880,(R u60 Z2656 60)⟩,⟨⟨(R Z656 u142 142),Z3950,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1407,Z2042,Z2824⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4022,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1567,(R u61 Z2284 61),(R u126 (R u122 Z3196 122) 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2173255 ok2173255)
