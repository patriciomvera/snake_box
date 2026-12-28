import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2026607 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 15033172008) (lf 548883) (lf 548883)) (lf 66524279136309) (lf 1826911) (lf 3227907)) (node (node (lf 270353) (lf 125359358771296) (lf 270353) (lf 270353)) (lf 15235375299) (lf 195719848296484) (lf 3342661)) (node (lf 120409073901723) (lf 129207314768067) (lf 13429734148749316948012) (lf 3162491)) (node (lf 10920724715757726105608) (lf 135804250415255) (lf 16712130775) (lf 15033171975))) (node (node (node (lf 565253) (lf 131953475846196) (lf 565253) (lf 565253)) (lf 66524279021593) (lf 123710025162959) (lf 3293453)) (node (node (lf 29139004497941) (lf 136355146301546) (lf 29139004497941) (lf 29139004497941)) (lf 56629748359235) (lf 1612349146650951718) (lf 3473751)) (node (lf 14832345237) (lf 15906513101) (lf 69826572574827) (lf 10201636888)) (node (lf 1417261) (lf 66526963769369) (lf 136904835801273) (lf 327697))) (node (node (node (lf 79791760605864921497911300) (lf 119859250413626) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094074909) (lf 9371950412022486253726) (lf 3391773)) (node (lf 47830836371475) (lf 127008023109831) (lf 136904835915977) (lf 3424613)) (node (lf 2214830105) (lf 14966972615) (lf 140203907735783) (lf 15033475168)) (node (lf 11879702699) (lf 136904298930377) (lf 1933532) (lf 15301640209))) (node (node (node (lf 253969) (lf 139651399532616) (lf 253969) (lf 253969)) (lf 139650795946142) (lf 9445746396616225063072) (lf 3424567)) (node (lf 84628054252200188107194376) (lf 119310502125765) (lf 130307900334251) (lf 3342703)) (node (lf 55528894308389) (lf 14564237461) (lf 1657386792662171728) (lf 10200743943)) (node (lf 1387141674337476644) (lf 53332555816989) (lf 1148553160883421374) (lf 109961363914776)))) (node (node (node (node (lf 1597573) (lf 16107044904) (lf 1597573) (lf 1597573)) (lf 31339772715033) (lf 53332690034719) (lf 3482023)) (node (node (lf 1319057) (lf 136354475212896) (lf 1319057) (lf 1319057)) (lf 55530505150531) (lf 130307766132933) (lf 3375433)) (node (lf 981886983818403986) (lf 5436448837) (lf 132507057873069) (lf 3277179)) (node (lf 10994520702001000833058) (lf 1108007568621101206) (lf 2039929) (lf 15435874311))) (node (node (node (lf 73735) (lf 13422362678) (lf 73735) (lf 73735)) (lf 16644513944) (lf 140202833862815) (lf 3244303)) (node (node (lf 10537312403) (lf 139654620758136) (lf 10537312403) (lf 10537312403)) (lf 56630687883331) (lf 131407143297191) (lf 3391835)) (node (lf 6375612447) (lf 1695823) (lf 62129856897103) (lf 12080685108)) (node (lf 4094009381) (lf 16711885015) (lf 1121531562716496056) (lf 442385))) (node (node (node (lf 368657) (lf 128655343566906) (lf 368657) (lf 368657)) (lf 4228341807) (lf 12986944728738600517712) (lf 3424553)) (node (lf 118207768879251) (lf 8486466157489704943750) (lf 136905372803273) (lf 3359079)) (node (lf 123705863938201) (lf 53331750412361) (lf 140203773485263) (lf 15436128358)) (node (lf 12819226791) (lf 6376104027) (lf 69826438225983) (lf 15704342545))) (node (node (node (lf 1302673) (lf 126458199326806) (lf 1302673) (lf 1302673)) (lf 1441185969646010416) (lf 15369789603) (lf 3195197)) (node (lf 6789122479188201341064) (lf 8560226109437932765320) (lf 1071986469458690250) (lf 3457393)) (node (lf 56627600613411) (lf 14497120404) (lf 1657386792527724592) (lf 12080021511)) (node (lf 12349513876) (lf 15101305051) (lf 141304358969585) (lf 125354526933016)))) (node (node (node (node (lf 1335443) (lf 102266661453876) (lf 1335443) (lf 1335443)) (lf 3825639449) (lf 69825498701903) (lf 3178761)) (node (node (lf 1543675923) (lf 131956697071716) (lf 1543675923) (lf 1543675923)) (lf 13758931139) (lf 129757741859012) (lf 3539273)) (node (lf 6241361941) (lf 7315497029) (lf 16175177957) (lf 3441023)) (node (lf 129204227498147) (lf 53332287348809) (lf 206716306915384) (lf 16107044871))) (node (node (node (lf 1122439) (lf 15301640246) (lf 1122439) (lf 1122439)) (lf 12752216218) (lf 140202699612319) (lf 3227925)) (node (lf 12147990677) (lf 113812943986883) (lf 9076843046387410583718) (lf 3375457)) (node (lf 10671579287) (lf 7449731143) (lf 69826438324327) (lf 12483338298)) (node (lf 15906218155) (lf 119311441666201) (lf 876635) (lf 13422362641))) (node (node (node (lf 1417361) (lf 117661166649416) (lf 1417361) (lf 1417361)) (lf 4228309023) (lf 12986944727638820388896) (lf 3326251)) (node (lf 963857191877664902) (lf 44535120453641) (lf 1117024664621465800) (lf 3506535)) (node (lf 2617548835) (lf 62128917192781) (lf 8855513644349823500462) (lf 16107217008)) (node (lf 3288703017) (lf 122610379350171) (lf 141304358953151) (lf 16643981329))) (node (node (node (lf 1433735) (lf 139652339056726) (lf 1433735) (lf 1433735)) (lf 1597507) (lf 15772442819) (lf 3408193)) (node (lf 7969822190145161560200) (lf 1663051) (lf 1071985919098699946) (lf 3252619)) (node (lf 56628540137507) (lf 48934106488855) (lf 8892402629997261095088) (lf 12482723847)) (node (lf 1396149973103861798) (lf 14832853149) (lf 17249018081) (lf 136349643374616)))) (node (node (node (node (lf 1089541) (lf 123157382692916) (lf 1089541) (lf 1089541)) (lf 66524279119897) (lf 69825364418639) (lf 3178765)) (node (node (lf 10403111059) (lf 131956831289446) (lf 10403111059) (lf 10403111059)) (lf 15369609413) (lf 196819964190790) (lf 3342673)) (node (lf 10537361557) (lf 14832738507) (lf 15906676909) (lf 1187845)) (node (lf 129205167055019) (lf 48934106505241) (lf 136905775456441) (lf 17046683655))) (node (node (node (lf 1122313) (lf 16643981366) (lf 1122313) (lf 1122313)) (lf 4094124085) (lf 8265145767599913156766) (lf 3408153)) (node (lf 47830433718291) (lf 127008023060679) (lf 136904835916005) (lf 3514795)) (node (lf 14966579351) (lf 14966989007) (lf 132507192090855) (lf 14362386518)) (node (lf 4228259887) (lf 15101272217) (lf 17248919773) (lf 14630469649))) (node (node (node (lf 1417373) (lf 126457259802696) (lf 1417373) (lf 1417373)) (lf 69823216672815) (lf 9445746397716005191888) (lf 3473717)) (node (lf 31338296188937) (lf 12101460473106039095364) (lf 13355938164705535279146) (lf 3309933)) (node (lf 55528088969251) (lf 132506252353737) (lf 1974385) (lf 17046741118)) (node (lf 97318457409680) (lf 120960977551514) (lf 140203773386943) (lf 10200875032))) (node (node (node (lf 1695919) (lf 128657491050586) (lf 1695919) (lf 1695919)) (lf 13624713411) (lf 59930162274341) (lf 3547567)) (node (lf 120407060603027) (lf 129207314784459) (lf 62129722712109) (lf 3449251)) (node (lf 126455515504774) (lf 1540279456911376406) (lf 2023651) (lf 14362001415)) (node (lf 1515577) (lf 15101305037) (lf 3162371) (lf 12482723880))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640232) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3825655849) (lf 53332690034775) (lf 3350935)) (node (node (lf 401425) (lf 126458870415456) (lf 401425) (lf 401425)) (lf 1017924579749298371) (lf 130307766132963) (lf 3162439)) (node (lf 120409073868947) (lf 981897982156300482) (lf 13429720636300764741676) (lf 3187075)) (node (lf 10920724719606218145800) (lf 122609976533143) (lf 17114783975) (lf 15033491552))) (node (node (node (lf 1122437) (lf 136351522422836) (lf 1122437) (lf 1122437)) (lf 136901614280857) (lf 140202833862871) (lf 3326221)) (node (node (lf 10182728842672787832836) (lf 139653681234026) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 47834058006599) (lf 131407277777123) (lf 3490135)) (node (lf 990879889489084564) (lf 14832738501) (lf 62129856929871) (lf 327685)) (node (lf 3288703013) (lf 66526426767385) (lf 1153058410315186392) (lf 1187880))) (node (node (node (lf 684626317392527492) (lf 123157785346106) (lf 684626317392527492) (lf 684626317392527492)) (lf 11658617006051033448476) (lf 1843297) (lf 3490077)) (node (lf 47832446984211) (lf 7896134315035445444742) (lf 136905372803301) (lf 3457381)) (node (lf 53328528777241) (lf 16040714439) (lf 140203907735727) (lf 15301640197)) (node (lf 11745452199) (lf 136903761928345) (lf 17181802716) (lf 15302008932))) (node (node (node (lf 385041) (lf 119861129461846) (lf 385041) (lf 385041)) (lf 4228358193) (lf 15504023779) (lf 3473719)) (node (lf 101715631349909) (lf 128107668906183) (lf 130307900137643) (lf 3375473)) (node (lf 55528894341157) (lf 14832672917) (lf 1657386792662171696) (lf 10201653272)) (node (lf 1387141674337476628) (lf 1567303803656044572) (lf 17249067257) (lf 117657945423896)))) (node (node (node (node (lf 1204359) (lf 16643981352) (lf 1204359) (lf 1204359)) (lf 66524279136297) (lf 53332690001999) (lf 3514795)) (node (node (lf 1450129) (lf 139653010145376) (lf 1450129) (lf 1450129)) (lf 55530505183301) (lf 1062977070778040516) (lf 3424585)) (node (lf 4093911069) (lf 6241787981) (lf 15906726117) (lf 3416479)) (node (lf 102816082665643) (lf 1108004270018969750) (lf 25233924184) (lf 15436144742))) (node (node (node (lf 188423) (lf 14362001462) (lf 188423) (lf 188423)) (lf 1531963) (lf 140202699612375) (lf 3293455)) (node (lf 12147925139) (lf 56630687948871) (lf 9076870068535266394310) (lf 3277149)) (node (lf 4228112407) (lf 5436465223) (lf 62129856897071) (lf 442373)) (node (lf 7315234853) (lf 14564384921) (lf 1040491) (lf 1187894))) (node (node (node (lf 630801) (lf 131953878499386) (lf 630801) (lf 630801)) (lf 4228341791) (lf 12986944728738600517664) (lf 3457321)) (node (lf 118208171548823) (lf 1646665) (lf 9150666052579048063176) (lf 3408231)) (node (lf 1008894837821505680) (lf 62128917192783) (lf 140203773485231) (lf 15704342533)) (node (lf 16040452263) (lf 6376087579) (lf 1720444884026638398) (lf 15704662122))) (node (node (node (lf 1433745) (lf 128657222615126) (lf 1433745) (lf 1433745)) (lf 1441185969646010400) (lf 15772475619) (lf 3277117)) (node (lf 7969714099905612644488) (lf 8560262138234951729288) (lf 1071986469458690218) (lf 3482023)) (node (lf 30239724216359) (lf 14765555860) (lf 132507192107241) (lf 12080701492)) (node (lf 12349513876) (lf 123709890977949) (lf 141304358969569) (lf 126454038577176)))) (node (node (node (node (lf 1597587) (lf 109963242962996) (lf 1597587) (lf 1597587)) (lf 8120639541) (lf 52232909938767) (lf 3227913)) (node (node (lf 1812127763) (lf 136354743648356) (lf 1812127763) (lf 1812127763)) (lf 15369543875) (lf 129757943210180) (lf 3162443)) (node (lf 6241624093) (lf 7315628109) (lf 16175177933) (lf 3473791)) (node (lf 129205167038635) (lf 66526963769431) (lf 206716306915384) (lf 16107233392))) (node (node (node (lf 1237127) (lf 15435874358) (lf 1237127) (lf 1237127)) (lf 104466155389082) (lf 140202699579599) (lf 3277077)) (node (lf 6641530511650192507012) (lf 127007083520195) (lf 9076870068535266164902) (lf 3440993)) (node (lf 12819095707) (lf 7449862223) (lf 110620845065368920025317422) (lf 13422362629)) (node (lf 129754184655018) (lf 136903762043033) (lf 876603) (lf 13422960712))) (node (node (node (lf 1679505) (lf 119860189937736) (lf 1679505) (lf 1679505)) (lf 8523341879) (lf 141302345490653) (lf 3260721)) (node (lf 963857191810515078) (lf 48933166964745) (lf 1117024664621449416) (lf 3539303)) (node (lf 11476983971) (lf 62128917192777) (lf 9372026984762365821102) (lf 16643981317)) (node (lf 7583703085) (lf 122610245001371) (lf 141304358887647) (lf 16644186232))) (node (node (node (lf 1695879) (lf 123159932829786) (lf 1695879) (lf 1695879)) (lf 4765294659) (lf 15772442787) (lf 3440961)) (node (lf 1269787) (lf 12175256455500821782594) (lf 1941613) (lf 3375481)) (node (lf 56628540203047) (lf 52232641372183) (lf 9445818464107209818288) (lf 12483354682)) (node (lf 1396149973103861782) (lf 14832853197) (lf 17248952545) (lf 139648178307096)))) (node (node (node (node (lf 73733) (lf 125356405981236) (lf 73733) (lf 73733)) (lf 3825541145) (lf 123710025195735) (lf 3195149)) (node (node (lf 84672462880915) (lf 136354877866086) (lf 84672462880915) (lf 84672462880915)) (lf 8412634141899923931268) (lf 196819964190758) (lf 3359063)) (node (lf 14832345243) (lf 15906480331) (lf 8855504637150434525356) (lf 1089553)) (node (lf 129205167022243) (lf 66526426882073) (lf 141303956185305) (lf 17046757502))) (node (node (node (lf 40134926082057) (lf 17046683702) (lf 40134926082057) (lf 40134926082057)) (lf 4094124077) (lf 9371954918371161194654) (lf 3424537)) (node (lf 30238650343447) (lf 118211393151171) (lf 128108608659657) (lf 3539297)) (node (lf 14966841503) (lf 13893198023) (lf 140203907735787) (lf 14630469637)) (node (lf 4228243495) (lf 16711885001) (lf 17181802716) (lf 14630920282))) (node (node (node (lf 1679517) (lf 128656283091016) (lf 1679517) (lf 1679517)) (lf 140200551866543) (lf 8302034753247350751392) (lf 3522869)) (node (lf 84628054252200188107210772) (lf 12101460469257547055112) (lf 131407546245323) (lf 3342701)) (node (lf 55528894275619) (lf 8855378520966094717072) (lf 62129856946257) (lf 1187847)) (node (lf 131953275027600) (lf 122060489179290) (lf 1153061708850118878) (lf 98966247473176))) (node (node (node (lf 927837191354318982) (lf 131956025983066) (lf 927837191354318982) (lf 927837191354318982)) (lf 15235326147) (lf 195720318328900) (lf 3359043)) (node (lf 120409073885339) (lf 120410416439491) (lf 59930565189677) (lf 3473785)) (node (lf 26940786663461) (lf 12617996333166656798742) (lf 2015458) (lf 14362402902)) (node (lf 3825655861) (lf 15101304989) (lf 3187075) (lf 13422362664))))) (node (node (node (node (node (lf 1204357) (lf 15435874344) (lf 1204357) (lf 1204357)) (lf 3825655833) (lf 53332690034767) (lf 3416479)) (node (node (lf 663569) (lf 128657893703776) (lf 663569) (lf 663569)) (lf 1613893) (lf 128108474425541) (lf 3211591)) (node (lf 837756402579759250) (lf 1053955576194228418) (lf 132507057873125) (lf 3195259)) (node (lf 10920724719606218129416) (lf 1108007568621101254) (lf 17114783959) (lf 15301640199))) (node (node (node (lf 1220741) (lf 139650057355316) (lf 1220741) (lf 1220741)) (lf 12416614552) (lf 123710025162911) (lf 3162383)) (node (node (lf 99516071190675) (lf 136355548954736) (lf 99516071190675) (lf 99516071190675)) (lf 56630151028807) (lf 128108608643271) (lf 3539287)) (node (lf 2214846487) (lf 15906480325) (lf 62129856929839) (lf 1089576)) (node (lf 4094042157) (lf 15101272279) (lf 1153058410315186360) (lf 12080021521))) (node (node (node (lf 900799099506311300) (lf 125356808634426) (lf 900799099506311300) (lf 900799099506311300)) (lf 1564735) (lf 53332689952801) (lf 3375401)) (node (lf 47832447049751) (lf 8486430125394151096454) (lf 132506789388489) (lf 3506533)) (node (lf 6509830173) (lf 16040845519) (lf 140203773485287) (lf 15301910628)) (node (lf 12819226795) (lf 9150593986187843141784) (lf 2089087) (lf 15435874321))) (node (node (node (lf 647185) (lf 123159664394326) (lf 647185) (lf 647185)) (lf 4228358177) (lf 15772459235) (lf 3506487)) (node (lf 101715094446217) (lf 128107668906181) (lf 131407411962027) (lf 3408241)) (node (lf 1368103) (lf 14765719748) (lf 13577312605488510795824) (lf 327687)) (node (lf 1387139475112755220) (lf 15101305051) (lf 17249067249) (lf 119856968712216)))) (node (node (node (node (lf 1335431) (lf 17046683688) (lf 1335431) (lf 1335431)) (lf 66524279136281) (lf 69825498701911) (lf 3547567)) (node (node (lf 1712273) (lf 126459138850916) (lf 1712273) (lf 1712273)) (lf 11953832472922519257092) (lf 129757943210210) (lf 3457353)) (node (lf 6241394717) (lf 7315529805) (lf 15906726093) (lf 3359103)) (node (lf 129204361732267) (lf 1108007568553853078) (lf 25233924152) (lf 15704342535))) (node (node (node (lf 319495) (lf 14630469686) (lf 319495) (lf 319495)) (lf 105015911211163) (lf 122610245099679) (lf 3326223)) (node (lf 10537345173) (lf 98530627489893313900199942) (lf 9076870068535266394278) (lf 3342685)) (node (lf 10805829787) (lf 7449747535) (lf 69826572574799) (lf 1089590)) (node (lf 7315365933) (lf 136904298930391) (lf 1040475) (lf 12482723857))) (node (node (node (lf 9887797121271134814212) (lf 136351925076026) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8523341883) (lf 12986944728738600452128) (lf 3506473)) (node (lf 118208171532435) (lf 44535120453701) (lf 1117024664621465828) (lf 3424615)) (node (lf 1008894837821472912) (lf 53331750395977) (lf 140203773452495) (lf 15704563818)) (node (lf 16040583343) (lf 12765570287955624935450) (lf 141304358953199) (lf 16107044881))) (node (node (node (lf 1695889) (lf 131955757547606) (lf 1695889) (lf 1695889)) (lf 1441185969377509408) (lf 15504007363) (lf 3350935)) (node (lf 7969822186296669536392) (lf 8560262142083443769480) (lf 1071986469458493610) (lf 3506545)) (node (lf 56628003282983) (lf 120960776175764) (lf 141303419347177) (lf 442375)) (node (lf 1482900) (lf 14832853197) (lf 141304358904033) (lf 128653061865496)))) (node (node (node (node (lf 1597603) (lf 117659824472116) (lf 1597603) (lf 1597603)) (lf 31339638497305) (lf 69825364451415) (lf 3260681)) (node (node (lf 10134659219) (lf 139653278580836) (lf 10134659219) (lf 10134659219)) (lf 13758963909) (lf 1892455) (lf 3178833)) (node (lf 85837127663781805736280084) (lf 14027432139) (lf 16175177901) (lf 1105925)) (node (lf 102816082649251) (lf 53332287348761) (lf 141303956299993) (lf 16643981319))) (node (node (node (lf 1368199) (lf 15704342582) (lf 1368199) (lf 1368199)) (lf 12550750362) (lf 140202699579551) (lf 3277079)) (node (lf 1237015) (lf 118211393167559) (lf 9076870067985174806694) (lf 3473761)) (node (lf 14966579355) (lf 14027448523) (lf 110621361578709332567638062) (lf 13422862408)) (node (lf 1433647) (lf 15101272265) (lf 745531) (lf 14362001425))) (node (node (node (lf 1286277) (lf 123158724870216) (lf 1286277) (lf 1286277)) (lf 8523341871) (lf 123710025179345) (lf 3375413)) (node (lf 1253401) (lf 44535120437257) (lf 1925227) (lf 3359083)) (node (lf 15235113123) (lf 101553310987325458780586000) (lf 9372026984762097385646) (lf 16644087928)) (node (lf 7583703081) (lf 122060556427466) (lf 141304358756543) (lf 17046683665))) (node (node (node (lf 1433759) (lf 125358956118106) (lf 1433759) (lf 1433759)) (lf 1450199766641705027) (lf 8634112179769926238370) (lf 3473729)) (node (lf 120407194837147) (lf 12175328513094859710530) (lf 62129722712165) (lf 3408249)) (node (lf 127005338427555) (lf 1540282755513507910) (lf 9445818464106941382832) (lf 13422362631)) (node (lf 1396146674501730326) (lf 14832853149) (lf 141303956250849) (lf 12080021544)))) (node (node (node (node (lf 172037) (lf 126455917625396) (lf 172037) (lf 172037)) (lf 8120639529) (lf 140202833862875) (lf 3244301)) (node (node (lf 1220629) (lf 139653412798566) (lf 1220629) (lf 1220629)) (lf 1630279) (lf 196819494158374) (lf 3408215)) (node (lf 10805813397) (lf 14027432133) (lf 1957999) (lf 1187973)) (node (lf 1053937981860438178) (lf 66526963769417) (lf 141303956185273) (lf 10200743953))) (node (node (node (lf 79790579942186610048679940) (lf 109963645616186) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094124061) (lf 9371954918371161129118) (lf 3490073)) (node (lf 47830836387863) (lf 127007486173379) (lf 136905372803303) (lf 3375461)) (node (lf 1318945) (lf 14966972619) (lf 132507192090831) (lf 14630821978)) (node (lf 7449468967) (lf 14564270233) (lf 2097388) (lf 15033171985))) (node (node (node (lf 1679533) (lf 131954818023496) (lf 1679533) (lf 1679533)) (lf 140200551866527) (lf 9445746397716005126304) (lf 3359031)) (node (lf 84628054252196339615170568) (lf 12101460473106039095304) (lf 131407546245291) (lf 3285391)) (node (lf 29140078370853) (lf 8855446076609906966672) (lf 62129856716849) (lf 1105937)) (node (lf 1482805) (lf 1810525) (lf 1153061708850118846) (lf 10200989720))) (node (node (node (lf 1187857) (lf 136354072559706) (lf 1187857) (lf 1187857)) (lf 13624729795) (lf 195720318328868) (lf 3178821)) (node (lf 102815008776339) (lf 129206509461699) (lf 62129722662989) (lf 3506553)) (node (lf 22542605918217) (lf 1540282755446259734) (lf 17114800375) (lf 14630469639)) (node (lf 31339772813353) (lf 1810637) (lf 3195139) (lf 14362001448))))) (node (node (node (node (node (lf 1335429) (lf 15704342568) (lf 1335429) (lf 1335429)) (lf 8120639543) (lf 69825498701915) (lf 3449251)) (node (node (lf 1187977) (lf 131956428636256) (lf 1187977) (lf 1187977)) (lf 55530236715075) (lf 130307497681093) (lf 3227975)) (node (lf 981871590655615122) (lf 1679437) (lf 16175177963) (lf 3219847)) (node (lf 1400875) (lf 999917878962077846) (lf 16577781975) (lf 15301927012))) (node (node (node (lf 1613957) (lf 12482723894) (lf 1613957) (lf 1613957)) (lf 16644513972) (lf 140202833862863) (lf 3211535)) (node (node (lf 10268876947) (lf 139654083887216) (lf 10268876947) (lf 10268876947)) (lf 56630687899719) (lf 131407277777095) (lf 3359067)) (node (lf 4228128799) (lf 15906611405) (lf 69826572574823) (lf 12080021509)) (node (lf 7315267629) (lf 14564384969) (lf 1153058410315055288) (lf 12080783412))) (node (node (node (lf 237585) (lf 126456320278586) (lf 237585) (lf 237585)) (lf 4228341815) (lf 53332555735073) (lf 3408169)) (node (lf 84023517438318590189256710) (lf 8486466157489772093574) (lf 136904835899593) (lf 3539301)) (node (lf 6509830169) (lf 1712209) (lf 131407411994799) (lf 15435874309)) (node (lf 16040452267) (lf 1794139) (lf 8523604031) (lf 15436226662))) (node (node (node (lf 9961593105864873607174) (lf 125358687682646) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228259873) (lf 15369789635) (lf 3522871)) (node (lf 119309428007061) (lf 7969930299079227113608) (lf 129207851638955) (lf 3441009)) (node (lf 30239321546787) (lf 14765719700) (lf 1657386792661942320) (lf 1105960)) (node (lf 1507509) (lf 123709890977997) (lf 17249067233) (lf 123155503644696)))) (node (node (node (node (lf 1597575) (lf 12080037940) (lf 1597575) (lf 1597575)) (lf 3825639465) (lf 53332690001951) (lf 3383707)) (node (node (lf 1204243) (lf 128658162139236) (lf 1204243) (lf 1204243)) (lf 13490495683) (lf 127558718603460) (lf 3490121)) (node (lf 4093878293) (lf 6241755205) (lf 15906726061) (lf 3383707)) (node (lf 102815948431523) (lf 1777753) (lf 206716306915384) (lf 15704580202))) (node (node (node (lf 581639) (lf 15033172022) (lf 581639) (lf 581639)) (lf 12752216234) (lf 140202699612367) (lf 3178773)) (node (lf 12147957909) (lf 98531217785703672605851654) (lf 8781695141208057757862) (lf 3318163)) (node (lf 12819112095) (lf 6375989319) (lf 69826572574767) (lf 12482723845)) (node (lf 11879686315) (lf 136903762043081) (lf 1040443) (lf 12483436602))) (node (node (node (lf 1286289) (lf 139650460008506) (lf 1286289) (lf 1286289)) (lf 4228309039) (lf 12986944728738332016672) (lf 3522857)) (node (lf 711652314142883974) (lf 40136939708425) (lf 1080992019110461640) (lf 3457383)) (node (lf 1335331) (lf 62127843418185) (lf 140203773452463) (lf 16107044869)) (node (lf 7583703087) (lf 122610379350219) (lf 141304358953183) (lf 16107315312))) (node (node (node (lf 1302663) (lf 136353804124246) (lf 1302663) (lf 1302663)) (lf 1441184869865881632) (lf 15504007331) (lf 3375425)) (node (lf 7969822190145161576584) (lf 8560262142083443753096) (lf 1062978719843958954) (lf 3539313)) (node (lf 56628540153895) (lf 1761367) (lf 9445818464107210014896) (lf 1105974)) (node (lf 34638307581975) (lf 1810651) (lf 17249018097) (lf 131951596797976)))) (node (node (node (node (lf 873787397950718084) (lf 119858847760436) (lf 873787397950718084) (lf 873787397950718084)) (lf 66524279119913) (lf 52232909938719) (lf 3326217)) (node (node (lf 10403094675) (lf 128658296356966) (lf 10403094675) (lf 10403094675)) (lf 15369576645) (lf 61029808136231) (lf 3211601)) (node (lf 10805813403) (lf 13758980293) (lf 15906676941) (lf 1089543)) (node (lf 129204361715875) (lf 66526426882121) (lf 141303956299961) (lf 16644104312))) (node (node (node (lf 1630343) (lf 16107044918) (lf 1630343) (lf 1630343)) (lf 104466155389082) (lf 9371954918371161194702) (lf 3375385)) (node (lf 30238247673875) (lf 127007486189767) (lf 132506789404901) (lf 3490145)) (node (lf 12819095703) (lf 14027448519) (lf 110621361574202983892762670) (lf 14362001413)) (node (lf 3288719399) (lf 16711950553) (lf 1702429935492874298) (lf 14362484822))) (node (node (node (lf 1417349) (lf 125357748158536) (lf 1417349) (lf 1417349)) (lf 8523341855) (lf 141302345490649) (lf 3391797)) (node (lf 48932092846103) (lf 48933166948361) (lf 7449976939) (lf 3195245)) (node (lf 124256223805603) (lf 101553901283135817486237712) (lf 9372022478413690945710) (lf 17046683653)) (node (lf 91882494582086001678942224) (lf 122060556427418) (lf 140204310257855) (lf 17046839422))) (node (node (node (lf 1695903) (lf 126458467762266) (lf 1695903) (lf 1695903)) (lf 13356277955) (lf 1876069) (lf 3522881)) (node (lf 102814874558611) (lf 120410416455883) (lf 62129722712141) (lf 3424633)) (node (lf 95668720124038) (lf 1540282755513507862) (lf 9445818463007429755056) (lf 13422878792)) (node (lf 11437260579666835849238) (lf 1843421) (lf 1157564758855909600) (lf 442408)))) (node (node (node (node (lf 303109) (lf 128654940913716) (lf 303109) (lf 303109)) (lf 8120639513) (lf 123710025195679) (lf 3260685)) (node (node (lf 29138736029715) (lf 131957099724906) (lf 29138736029715) (lf 29138736029715)) (lf 47833655337027) (lf 1612349146650951718) (lf 3424599)) (node (lf 14832378013) (lf 14832771277) (lf 62129856929895) (lf 10200743941)) (node (lf 1053944579064430763) (lf 53332287234073) (lf 141303956054201) (lf 10201735192))) (node (node (node (lf 79791760533807327459983364) (lf 117660227125306) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094074925) (lf 9371954918370892693662) (lf 3522841)) (node (lf 47832447000599) (lf 127008023044291) (lf 132506789404873) (lf 3391845)) (node (lf 6509830175) (lf 16040714443) (lf 132507192090799) (lf 15033171973)) (node (lf 7449600047) (lf 16711884953) (lf 2097372) (lf 15033573472))) (node (node (node (lf 918828892453732484) (lf 136352864600136) (lf 918828892453732484) (lf 918828892453732484)) (lf 105015844126878) (lf 9445746397715736690848) (lf 3408183)) (node (lf 84628054252200188107210760) (lf 12101460473106039078920) (lf 130307900334283) (lf 3309935)) (node (lf 55528357437477) (lf 14832836757) (lf 62129722499121) (lf 1187975)) (node (lf 33538661720085) (lf 53332555817037) (lf 1153061708849987774) (lf 102264782405656))) (node (node (node (lf 139273) (lf 139652607492186) (lf 139273) (lf 139273)) (lf 15235342531) (lf 1603340847750348836) (lf 3195205)) (node (lf 120407194820755) (lf 129207314800843) (lf 62129722662957) (lf 3539321)) (node (lf 10920724719606218145828) (lf 119311441649815) (lf 16712130791) (lf 14630838362)) (node (lf 31339772813337) (lf 1810589) (lf 3219847) (lf 14630469672))))))
set_option maxRecDepth 524288 in
private def p2026607 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x183c379858c92d3094c395464f8c1a193a4b3c6f90c91259620885ca92c72574399838f12c30ae41c5495f8e46007c00d816f03e219743078645030125761cf890b92161cfa4adc021003e120249dc2970915144e289893a92b3149c24c4957927a191a4aac43312a715342ed4951803e00740f2494f857212aa4a6c1c900f5252e22889498c0e1aca4a3c4bd0b45251633889438e16195a4a0c41b071124fe0f28726927b1c2c35f493b8a2a017a49cc6fd126f1ae431e4935852e123a250c531094124ce14a836492631974387866e925f181c37b492d8dee1be433949118b0a0e84488492b8bce178c39f83a10ea52446488873e9253160447049278df61b0c24d464b8c12192a492c3f70bce16fa491c5ad0e760fa420d83d69243146402f491f8b0a244248ec5410bb9246e1d485a892330ea42d349178b020eb4211838891f723ec3254915885a0e32489c51d0959244621183a50711243e1f283d68cb7183432d490d8dea1c2c32b81e48cb319ec32c490b874a0e24211841b0eae16b439d49098de6241e387870c920b239437949038042007c24088cd0b21240637b88ff8df21b9a47ec2a5093123ee37586fa91f302fc39548f7852e0bba47ac4b90b451a3e305868e91e7142c2de48f18776168a477c69f0df21c42343c6f10d0d23b62c388ec8827104c155837491db0ae4475c3a7071523a62a085749197232c32b48e783fa05bc0f2849d0caa239638786c883d302bc11181e891c70bcc055836691ab0c6446a48e187520e22468c34311a1237e2bf857a91a3073403d462788de005a0a7c31b0362017a079c0f3110a16c443988d1029e03cc442862711a216c41eb88728c4f03cc44285b110e6189c468814f829e1702313c0f3110a16ac44585b110e61e0c3df862704b608c246ec51f1105236e0fd81d502de058424d817f11b31b2446bc70f0c89235618d85ba91a7062c11948d181e622142d883ef10e5233e234857a919b1afc465c70b0de922fe06280c30d4d22f60f8849b116b198c361c6eb0d9d1a9e0b8817309c722f400142f18b0a097421a85e081e70bc407981930f7e1d04271831907fe017a271c0f305e2138c2e04699846204ec1eb46958df611ec33dc6090d85175e05f81f287e705bc0f842f181e606640c987bf0f061d0417885d7111616b44398101020603ec03d82f3118e017c27483f3068a0f522ebc2f10f7e1d042eb85c10b7e13cc463850b0bc604644408889105e081c2c686f50c0a1afc23d85f9850a0daa2ebc2f101e6064c3df874102361942178c7bf01e60bc41ed88730b5a222c2eb87410bf20ffc46345f98bf21e0c3df80f305e20f6c43985ad1116175c0c9874109d216f42bc82f30bc617844448245105e081c2c686f30c1e19740f980b501360484328c3fd00bd17e63c187bf05e20f6c43985ad111617e412e82308baf08c42df85d10b8213842bd42f181e6064c17888730b5a222c2eb84e10b7a175411845d78462175c2bd42f18f7e1d041ec82f107ea017a313c431085e01ea30dc5830bff11ac2bd42f187e60f6213ac3f300bd03ce11a80f30f7e1e0c3a087bd0f021cfc328808f0206026407b809701fa21cc11785ad048a1a54445825b118e20bc03d861b09d60ca419d833d05e215e4232846b071a17042de8881110621941ee85e31112081c45a86f30c1e197433d86a703e207cc1e6817102e6031405f837300ce1f9c31385ff0bfa000c13a8287050a232c42a46518f7e1e0c3a082f30ca203ec1178695118e13aa328c8bf11121d043c182f30d32005c1178245105e081c2c686f30c1e197432881f08d3323343a0878305e608bc34a869909e1233643985ad1116097411748cb877a0da245fc7410f060bcc3df822f02661a542788699002e22fc17f807b0392055a45fc873020e16b408d888b0dab178c2df46998f7e1e0c18082fd10e601ec2d6825b11151a5609987bf0f061d040e6807b0a920cfc445861b0b5a21cc07d88c68ca305940ab461b8f7e1e0c3a084ef09da11c42398017020603f443985ad111617e62a5854900f513663138355809a17fc30d43078a3e126a17bc5f900050bce2388473002d0a460f882718de6061e387865c829f16ac44580fb0206040427983c70f7e1e0c3a087bd029e01ec2df825b0bca178c443888905ee0f54200842b0b9e219445a86f30dee183c303869b0daa1b9c11781870316065402f857b002e0c1c148846d04e20d94441838f0a3e0dd426c856105560a9c17983550d261c0c34a42f78f7e1e0c080807b04b603ec3a0831b00be06c411741898d9212620a7c7bf0f061d043de832911960bc417f833d05f60bdc44283d70b5616cc4458843020603ec00b805f029e063c0d0822f0b7e170412285d10bca178c2798519105e15ec4438889110222fc237858d11061bcc37a86f70a3e183c30286070cba1b2436a86bf0dce07c424c84d908f615840b9818906120b3432883550c061a62465c7bf0e820f641ea842f111616bc2d58843110a232607d85c1118f143c286805e918b0bfc461c42f07a9230615c8384917f07e410081e7103122f603385fd0e0e189a45dc62700cd22e613d827909d122de05581ec916b1634103882e916702bc1b448b1840e164a0f5c0af03d522be4578865073a2142457c393072e2152456c1f903ce22ae1038213101d) (ReplayFast.packedGroup 6 0x16141d485a30b4e1f3c21187bf0802182c3e388d70f86131c3d9835303f2178c0ea89ed0dc61b9c374860f0c0e182432e86c90c921ad422487ab02de270c0f882d3048a277c24f48d78f8e178c2d381f90f9e27bc3d3816103aa1eac0b7817f11ae279a4f7c4770bc61d7c02980510e3a16f428d857b116e0bca305c5e30b0a0ea42d187cf08461efc20089db0972182a4f1c09d13c5182e3d983530bc607544f686e50dce1ba430286070c121afc32486b5089207543e187b30b4e07e4305879f12821e9c0b0818505ae16f4279847e8c171ecc1a98147073e16f422884f30c161ada4f6c5e30ad227ae27985bc93cf197436481f1093609144efc51d0bb90eb61d686388caf02bc3cf43ad884617944dd84f30a221f0c4ef87d3075a1efc20083dd011a022404389e713d21e7c07780f1016a0e0c04e8363015e0b9c3d587a70f66081c1ce858f0de61bd437b860f0c0a181c32e86570d6607cc0f18265089527a61d089c6875b0e3c1d689b093cf14443e189df03f21f4c279858d0dea181435f847b050a0da44f2c227015e08a24efc5e5137616141d485a30ad6277a4f1c28506d1277e2c285a3097a1f1c26187c30f4613242d381f9011a022c034875f0ae6177427982450f5605bc4ef838b016a07dc32e860f0d7a27843d38941019e272e4e5857a93c3058423e49df80da1d7c162827f0af524fe49f865c93bb05842404575811a022c2f784bd0ae9276e0468087057213041d782ec93b3051c22549d78f4627560b7849a93a70d4c22446618df219824e8c6f90d99273e23584e88c17268c30586ec939b1a8c35c86649397004400984748c4f1d7c38e846d0c4d2726044808703f2087c077879e938f087c4e2c1470b1e112c4a4c9490ded270e25c84c30f8e1f3c0b789c183aa060a4dfc92b0de526f605f837693770234045853b0a0e15ca4dcc1d50ac526d62d587ca93530fbc2df460d875a1f2c4d4879f071e0efc057835f0fa61e9c4b486f50c0a1afc23e84f309ea1f3c306898e9363258c23e49a993520eb41c789b513621f4c10f8593136f233423e49b18bc626c24dac98f0f9526ce4cf837693630d7c2df49af87d216fa4d6c147119126ae10f858e93531f2c27984f50f9e18e44c7c5ab0fad19de18283da8c7317942de460d8bca16ea2d0c60d0ced0eb64c789a10fa6168430289a70f4e088c3cf87ab0f4607e431c83ad0f6e02fc4d4838f01ba036c01d81470f660f043df43ad8b4218144d087d3134e1e9c111879f0f4607e431c838f075a0ebc3df87b3028e00ec07089a9813a07b24d3c1610f4526961a9856093470d4c2b449a1871e168430286f50b22266e10387aa932b14c424d463d83e205ec13445a18f4605843d385a112b61e7a2d0c7a302c21e9c0f685a10fa60e3c4ca87a3131e07e42c886fd0c1618f404e899b133f02fc3d5499d851611ea4cdc1f9071e037406d803b0f660ed40a387be9333091c0f949978be616ea4cac7b70756263c2d082288bf30f742fc499389e617024c8c16f0939263e3d1816111d3079c3d345a18f4605843d386bf11d216840f349758cba1c3c31b45a18f96167c2d0847b11ff023404584f309ea25d2474c8e907761eca474c3a90f6e1e8c0b087a7071e0edc1df87bf0f3e00ec47f87cf03ce07e42d087ab017e051c06f86370c1e19740fa81f302de094c3e388e90fad23fe3d183bf0f3e00ec1db87bf07521edc23c81610f4e0e3c1a981e7028e07e43d580bf03aa037c2b4863b91fe18ea4c6c4f508f505060a080a101b517f638385fc9317051426cc4d900cd26260d481a304dd261e39f82d883131c3c0c44985827e09441364983847209aa4c0c21304720782474c08d0116179447446198c3201324bfc54109321f1a4bcc401080e25e24bec5710f9d25ee1d287b692f30f543dd45fb876a1eca17bc5fb05ed25de153837492eb15dc3e746938e061a4a4b9c5bf0b7a0ffc289497182ea12c24b7c3a910e109d61fa827492db0eac1c549698426163a4b1c8cd0b151a36375868c921b007c00e890d0b1d257e231848e92bb24342c6495b815e07b24a0c2230b4d24fe38786bc91df23bc1ba469f8df21a7a495c70f0d35248e0ea818491f3239435e40d791f2035a334c7070cd1242e1fb85be92070a9c24c470d88ca15ea06bc70d0ea6035c106872a81af1cdc386875301ae02d448585850eae240c2d685ab0e861cec3a589178a1624461f785c09217163c00e801b0dfa182c31e80e1028e242a316c36303d907be010801b03dd180e03386030c591c3647c870c91c709b42ae844e91930d4c227473f8d921c3c344470d81ae02d439b870d0b02232439f83ad122e1d5c2d689410e7523860a380e09193160438a801f003a006c00c814701c218e431d86050c0e195c35f86b303ca1c9c1d488e10716100422583dd06ca0d9c13b80ab002e15ec234873392b61d0a386c2050e55195613b82c483df0d4c16f40d791f202d438c80190e6e035c3a983a112221cfc3ab89230b5e16b42d5872f0e761d2c1f788c881af02d439b858112c61d1c4ae873301ae0e3c00f801b0caa168c38684c70e561c8c3a181ef0302255c4ad470d92be1caa32ac92b0eae25a42c089630e8e0e3c38a801f003a00642d685ab0e761d2c2f7874f0712149c20085cb0e1a0fbc2bd860f11c6195449f496b8e1a)) (q (ReplayFast.packedGroup 6 0x25262f1894893f315f42f485a293eb13cc4f7c1d50ad113960468087053a0a9c27249c383aa159a4a4c57d0bb523060cd82348df30eec4ff46c18df21b02345c6f90d151b3e1d388c08d9b118c2bd46678cf2199a313c0b50719139e27382368c1f149c29087c708d61f2a1d6c5870af508661f7804e81b3147c3e5404f809e1eec0468089010e0f741fb87bf04321f4c36687cf01b21edc20183930c0e162c4a487b30de61e7c387869b06ea0ddc14e80b51385036616987bb009e03642d687d70e3a014c2c289fb07120eb43e388c1057e0a6c1b480950c4e15ea1d6c2d3009e1eec1fb87bf04321f4c36687cf0b5a1f5c4fd829d0b0a0eb42c686fb0dd61b3c24c851d0c1d23062c388c0934317942a089a093af0234043875f00da0bb4177828f05911b363dd86cd0b5a1f5c4dd89ee8d9b17944fc456b811a022c28e85310ae6141c3e5421981b2013c169821913ea1f5c2be85a30bb61b342b585bc8d9b15f42ed8a030a3a27ac3e387cf0f461b3437c86e713711b3636689d70f55280e02880530a8a146c2de49478afe251a1afc35f0ac508663dd85e30431274e1c889d29403161c2ff49ff898e23da4fcc7d713eb16b43dd460f8c1e178247bc08d010e23da37bc6f90dee08742c9455385ce0a741ba40d981b21eec2a989ee91eb1bac374455380da014c285846509d20c0c13c849081b3013c035806d13ea27fc06c87d30aa623d42aa84b9091923d62f185bc8aa701ac03685b90a16154c2a8858311e903664fa89ff0f9e147402787bb05a60234044808700d601b41ee89f909e616e4285845f0aa21efc06c8a010f6612ec1774a01873a0d4c2b086e70dd21be437586f70d6a164c30583ad08061eda06cc089010e0f74142829706c61ecc1ce83530ac21b9c37486f90dd61a2c37b86b505be164c22880d903f203c43cf49ff80d601b423284630aa127e63dd89f904310b5616a818493f327e43e389fd8b0615ea4fcc06d13ea01ac24a85550f9e013c3dd82d30ebe0f741fb87bf13f2279c3d984910caa27ec3db8403054e182c358837493f716141c249f987261edc4fbc5850af527d63dd89f50a76086249dc4c5127527d63dd89ef8b621f2a4ecc5110c71271e2c285da936713d423e49ab817e08144de8253139a07ca4bfc1f3117e07c2314c62900cd013e1fb804e8703027405a80e886bf07543d1404f871e1eec1698089010e0f743df835f009e0e0407483ab077a0efc0fc87b70f661f4c20185ad0fae164c37b86f30df21c3c359869b0c160dd43e782a70bca25fc3e389a18b06176a1c0c7bf009e0f741c087d307521edc20183a90f6e0e3c4f787aa92ff14742a087c712970a9c251c3750d421bac367849887031e7c3df838f07ba0e043e7894b09460e9c3db8403138d252e1c786f712921be43db86b3074e1ecc1a988ff828e11421c0c3810fae1e7c3df838f05a6179447f86fb0dd61b3c4a487b70b0a0e342ed829d0a3a25fa4a4c6f30e1e1a6c49fc403136523fe3cf838f1355128e2c4838f078a0eb42c9438187ba1efc3cf838f09461be4359838089471bdc4d54381880e2762027c04f043316b43eb40d184321642027c0b5071e0b4c1ee804f0f5e03441d383ab07520e043d9879f0fa60eb44a484050812252c2ef85db048a15ec4fa87c70946151423187cb0f8623fc4d087ab08fa24fc0f9494b8bca164c3e786f706a6051c4a549f58bbe176c122851d016a1d6c03e80690ebe1c643d580cf011e07cc33186eb0d9e126c24c82a10d4d25264e2879e8d6f25242c943ad875a1eaa068c7b7080602d41c780690ebe1eac06883bf06ee1f4c35186b90cca091c10381f2809f0b4c034875f0d6e013c2ef858501a627c604c82308d6f02d41c780690ebe1eac35b87b701a2100c1df83770fa61a6c103870f0de6163a35bc7ab048a02d41c783ab07521e7c3e9820503e609c6138858e8cbb1ae435b460f8f56081c12282d30b1a1bcc307865d0d3627c43db8389016a07ca4f8c3dd011a02240438393080627a41bb83750c0e1e7c05a829d13861eca33bc013020619da272c2e70f650bce11784e50af5013e2f282f30af21734117823107de01b4035806900a6014402781070022004c0ce83030b7213a2179c2d300d601a4028804f0bc208bc11882f3020e00444f8857a85e7040c2bd806d00d61d7c38e862705e615424f9c585071127c6272819c8c131a8430486cf093927be1df83b70f3e1efc4f6c147137a1ac422549c3938603aa4f3c2970921266e4cd858c8d6324ac35849df8d9e182433181f09233081c2c642d385a601b403483ef07ee10e21c1c58112310b4e16983828c931c3c37146058aaa13a21d6c089010e07e4100820d0f4e1e7c1d580af01e10e0e036806907de0fdc21e42d3875a1f3c21187bf08020f7416987d30c0e1ecc3028649074e0234044808701de03c41c189c386c60b9a35fc51f0931181e1ce860b1292162a302c1f908461efc1d687cf07ba0b4c3e984010b1a1bdc30386b30c161ecc1d383dd0802108c3df83ad05a61f4c302864993d21e7a302c3dd0802108c3df83ad0f9e0b4c3e981f90b1a1bdc30386b30c161ecc37a86050d7e161404680870ebe1c7432488eb05ce03241428297051e005c3e1898d0f96235e239857a8c930224043838313ca03aa305c353073a1122169c7a30bc6) (q (ReplayFast.packedGroup 6 0x13dc2b04aa780760b6a552c13507b10c2e227830b08952a8e08c809701652a860b78291852216324a7c4bb129d2a7e28585c0953b142c2484a9b8f4e002c007800d0de12a661a482a305b92a5e00686ae952b0034383490d921a1caa06ec09106ed035e1a4844e803b007400d80d701b92a4e14b849295230b7c3d84a8f852e0d92049c09306ed2a36465858e95170cc41ba4a898afe12d2543c8210a4e2072542c81f0a422082541c3dd0b7d2a062df85bd0a3209d253fc16f101d29f6323817e92c30ec44b04a7b80fe020c0c2463d8de61bfc0c385a10c7929e64488521111d0f0e1e18a4694ef11cc0c884ea94eb08e409f826a94e726a45214035801e002c01a45338dbe15642994a7180760b7a537c16108fd18c605186310c511b6e19e8a028cb319640f2404d8a02013436d4a6d8f8a1e2426c4a638e7a20ea4f1c93d128612044f181e482db12dc531416982da05a42714a6b87560d92531c46314c5299e1ef8a6694d322ac2c64a67869a1122532c2130b19298e288848c82bb05740f04a6183aa1c724cac16f1329297e44f835310b52976232850b0919296e261848c94b30754107826894af118c25c857f095529564308a5383aa268a528c8ab0b1d293e231848a949b085c2c645a5897a1692523c57f148d292e46385bc9493091c41d4a478982168a522c0850102113a3ddc7bb001e002c00686a2948716bc2da887e9483205c20188148e8b08e43a24a3f8b5e16b44204a3d947a28fc439841510c928fe203840d10c528f64458871080621fa0c6c18d09d90ce619c834105d928ee40083930ff928e61a8834b09b11f663ec87f704421f723ecc20d04161f6246ec135020d22fe036806908791f9e0ba84b48f3700dc019838a8f2f0d041644793826a04122aac60d0f85129e23d86b888770d4c01d82dc886f10dc1a2843d00ea04e42aa84a7071510de21d8077086d1e3e039806f087d1e2e238857a8f0f1e1c3c5839d07461f9a3c5c85507421f823c3c8890fe20e7c42f47638ed61d8a3c1c46d09551dfe46e8884808b021c022477b8ef61fdc10287d88ef7086c10187dc8eef1f9405f882c8ed71dac432839b0fcd1dce1b4812106c91dbe0d784ea8ed70e4c1d087e28ecf1c241c9871485c712b425a82e309a51d8e444886f072a1fc23afc819102a0e4c411475d806e00d425a43cf86020be41e7875585360d923a6c3bb098216a23a2c20f02c2078239ec247040609a2141c30105051cc61dd84c70b511c9627481b109e11c760a3821b04dd005e3a880168e2b1ce43af470b8e5a1d72384c7410e291c1e3aa870a8e0b1d6438447038e9a1c1a380c7350e091bc639487028dbb1c8438046d78e921bc235cc7450db91abe39286d68d531cc435c46a38e7a1aba336c71d0d5101ee38d86a28063008c0184019803219b2022c0230089010e0118042807f01fc01f403d80fe00f2020c07f008100fe014803e807b00a401e404180520102007c00f00f50036006807a8017002c03d40178f26005a3afc77b002d1d763b780168e2b1e0c00b470b8f2e005a384c79b002d1c1e3c780168e0b1ddc00b47038ed6005a380c763002d1bc63c580168dbb1e1c00b46d78ece005a35cc773002d1abe3bf80168d531d7c00b46a38eba005a038c071002d01be0378016806f00dc00b4035806a005a018c031002d19b638a801680e701cc00b40338066005a026c66d0099185e336861680cf1abc03346018dba1802329c6dd0ca5185636e861480071bc400146318de218c2309c6f10c2518ae383862a8cf31c1c36b46238e06188a08ac70b0229190e38586a88c7f19e431f461f8d72187a320c6b90d4516de38485b68c571c142db46238e0216da08ac6410229187e321811480cf18ac033404d8c46013230ec61d0099180630f804c8007180400146a7805622fa108c02d0d4d05061088140946f147c481491d8b0624724b8c46f12e12436100890c83df0e740f74969872625a2063c02b018d075e04181d68147007405142ad805e0ab2157c02f055d0a36010828c807f006c01f403d803600f21abc08506ad010600d80408cab00dc32a49bb8bca26ea164c03705910b0e01b82c2858f00dc16342c5806e0b12022c03100890d76046835c86b702341ad40b3804a02ca0ecc08b03b1076e04581da829b02240a640438062010a468c03711a1033e01980ce82f300d40bc4177806a05da069c03301a5052e044814a8537009c14d4a03862e280a51ac147042209aa4a7c587129d28ce09a82309463064c11746258c4a019a517c1b1033928b62c284230bbd28ae24b81f08dd706fc0de81f08c43013435786208dd31ba437586b48bfb17f400141b9837206dc0f8467f8e0e19fa514c347053a0bb2513c3dd089505c60b8849a944b066c1174a238b0216a2387c29d0e1d2886482858a8e1f0d1c17346c98ac2192632486c885fb0bf4141469b8de61c3c34d8376943f019c3128610943b13cc2b446838e061a0a50dc05b00b2146a1bdc58b137e0dea50cc0bf07320de2328c3ff0ca10fe61fc83fb00bd285e2c68905093928561018a13848e07c245ec16f117928460b789df93be12624a6c0351299283e2a18a0d84b61772505c025004e0da2504c3a906cd281e3cb807a940b04dc1c646258e061892501c279060923e624c88f908f527fe012802706d5) (ReplayFast.packedGroup 6 0xd641da845895331eac006800b001e1c2a23fc021003e11fa540c58d119a2632525cb1307ad1b763cf800d001e002c36e49c583f607c2340c51f103d185e0e984d886e709cc1ba42cf850a2af413983a10b261bf449b81470eb61c6406d80e106e602e416789c5061e0a3433e868105ee185c0ac804094170a141b5809d01c22aec16787b2800b00145744921800a24824dfc005149525ce0028a80806b001401a4071800a01c23c7c0050f1d01be002806e806700140194073800a01ca3cdc0050f3500de00280368ebb00143ae4651800a19421fcc00507f1231e00289728a2700142894275800a09d20a7c005029d017e002805e84670014463411b823608ca3a0c32505351ce656a86fa8e6b0ef4059472d862e0c0a394c11b020d1c86235858309691c6e05881ec8e2f161c25a463384a61c2a30ac40d08910de62f385ba865f0de419783768bd702fc06d454788d6151c590455f8a8a177226ec40306e90db6162838c83a307440af817e83770edc2f585a68373100c1bb415d87aa0d14274412f837606dc134412d88ca2a7202bc55f04dd00962f78946800b0014394802503d901560ea802786a6159a002c005004e1c841df8a0a804708fc0ae400984b608ba003c23f03c2068c134400583ba089c09782450046001400480070e5a26fc39c80570e821c1c1c981fb0b1e1bcc495837708062cd4351402380ae0014004800703721aa4013872100aa009401180b501d2052c0968230825f1cb44df873900ae1d040048007000a1c1c1c981fb0b1e1bfc2d086f3030e009c39081dd00aa009401181f3016a089c074813d029604bc096836c83731cb44df873900ae1d04013872103f61c6c38b8009000e0014123823914160e3c1df83bd0e0e1cd42c787510dea1bec37986ff028a04fc4a1868d030e16840f081e303e207cc134809102f606e4051862f0c66189430a803d15310db63968009000e001426e836c944f0eac1b449ff955a00f24dfc0270e420eac5054983839a098246ec19904b608da3acc1fb04a203140f947518b1e24b4135441988320a8c1ba4749937e25da26ec1fb048e260a1b6c2310d51015e013836d0e41009e02b87410012001c0028027004a137435183e506d513762d6875900ae24943a040578012001c00280570e0e1cb40fd83a1028e034437986ff030e168426e81f104da1abc0ea816f0ea21d2459a89ff0d460f744f48401080e26843ac44dd800a001c00480570e0e0e8439680d10dfa19740a3824504a61d6458f89e908a2100459a86a308061c542c28a0b0bbe0e9c2f2873506a6005a205c40b01ad015e0048007000a015c38a83a91415015e5988741028e1cb40fd805700aa0024003800506de0e5405f8b350d46100c4d583770eb21a9434f857d0bc6199c35981f3048a091c2ef85dd0d520d1446e8439046e01d40ce84dd144e16ea59cc2250b4d2cde0bb84b4966b009c0128b3387de0daa335c6010cd50db61dc836c96630edc1b64b2f830e07d2596c38d074e0b1253ac16f0416249e493858c92cb092c53a452d8a5a2592595c26d021609a2594c5e70bb52c9e37e865d0df623d42b3826708a12c960e786eb0ac5274e20189d29647058c11f81e0964306642754b1f87ba27fa58ec25303e12c6e0a18450936f05844db858c963304ec09a8232962f07540bf473d83aa1cf258ac16f0d5d2c4e19e83d8962308842c74b0f874a0d9a586c16308f92c2e30483788e7f1cfc16e40df82de02fc153803b14321a84352864b0c7e199c0c180df04ce07da584c2a90556138a583c5b111452c161ac82ec960709dc1644b018ac224042c64aff846208d40e28a2e95fb26e457dc93d0dc92be60f98aeb04a2189257bcadd07ca2a8c1eb83cf07b12bd607985b510852bce079884295e31efc006800b0e112bbe09880ce95db11b4237870295d707cc0dd81f495d30034007803295cf0e2c1a0865495cb0e8c1cc886e86870d0c32a4ae3850a0d92548c08500fe2a42570c5f30b7d232e46581e295bf09dc14d4add87ca0d9a56dc27d06760b0a56cc3fb0b7d2b5e4e88902936705844d94ad591ea1582569c0850106159a22ec089011a086422e49218a2e248222fca7b02c21f02169c2d308bd0db6012802707ee0db2169c089011a0b4c2304ad187ee0d9a22fc089011a117a567c2970976257a4a7c463129d2b361da8acb87ca2a3a31ec63d0b5e2092564c57f097a16a2563c21b028e09b2562c365158709e418b829a94e72a8c1b54a438afe17fa31ec5af14e618f4521888a94c70a9c16c4a43901a17bc45381d50472290c44a8a630e892ab6309861c948720342f788a703aa08e45318aad071e2034107823903c6027455a8a42955b20342f788a703aa08e45568a63928619c45314aad901a17bc453820f0472078c04e8aad07de290a35dc5a10d752b062d988a2955b07541b58367077e1fcc38e86730d162ab2094c44902521142188c3510622158231ec5af101a22a410b82390b1a1bd44a189811076091c31e429f853e0dd255fc1450222112a55ec09d06d52aee1d383649573118c2684aad850a0a5c5568860956f0eac1b34ab587de0d9a559c3130ac12ac61a987fa955f021451c474d8afe1d3252cc23914b12ab61a98a7095570eec5474aa5954a0f5251ac239146904361c8835313a604342274aa9869e)))) (q (q (ReplayFast.packedGroup 6 0x40c512866c8aef141c2dd4571839e185a199c3331515155e08183d68aab00ec10d8922811b022c2bd404f809e17c43e985e70119139e12985d689bf0c041ea404f8b7e0fa4027408d811a1f5a0b3c1870bad0236046838f0b161bcc0c387ab040e094c0f983b90f3e02fc4bd408d84320234044806b00d201b422d81670f6e132e20d8b3a86db09fc162435f84fe0b22045c21906da0d9c2aa87d30f46022c33d86fb0b1a085c11086570f4d022e1af828501161f0c10c8b3c88bb162c20ac8cd09010db604582190f8615543e9835f050a0e3c5a0435f811608643e1808d010e01b41b583650c1a11ac238836d06be0ba455d82c886bf10543df835f011608641b587c306ca183423984710cda029c3cf85550fa601b41c7858b0dfa197404a87b3078a1d5420088bf137626b43e7441581161f0c2aa87d304320d941c7836b0c1a11ac3e3858b0de624ac23984710cda029c3cf83b5074a1ecc3db82a714321eaa1b6c08b0f8608641b583650c1a11ac2aa836d076a132c283899686db01a4035806d06be1eec045821906d61f0c1b2860d08e611c433680a70f3e15543e9838f0b161bcc49580950f7e0db43aa893f0f6d0db61af808b0f8608641b583650c1a11ac2aa806900da22fc21c89bb1576132a1afc08b04320dac3e183650c1a11cc238866d012e0f6426f891085a70e5c5108a3681170b4c1ee87490dce118c3e384650f96239c04587cf0a3e1704279835e85a71d24388846308ca239c04587cf05a610543df87b70d6615543e9836d0802182c4f487b30f3e0ec447b436d85a61edc23188e708ce15e4036836d070a23dc162436d8e921c44231846511ce022c3e782d3043210543df87b70f8e1f2c28f86b30aaa1f4c23484670cda0234043806d071e0db42c5879f0df6051c361845109320d4c14e87b30b82121c174441588ca1f2c2b8821908ba105427342d388c61194473808b0f9e15543e987c70f96155c3df857705a60e3c2c586fb0d8628dc2fd457788ca1f2c2b8c5e7131d155e231846700da0dbc164846511ce022c3e785550fa61f1c3e5808d010e0e4c2c586fb0d8628dc3d9829705d1022e046808b00d601b428885710aee17942ab48e78432120e24185c089cf100427387d68e9315543e984630f8e11943e5808d010e274449788e7090a162c1c782190e92131417387cf053a1afa473c92f13a215543e984630f8e11943e5808d0116021c2c5838f04321d2417782ed090e0a7424c851d0a3e25f21b6c579076203241b6475588e211ac2bc8b2c8e931ecc2aa87d300a60e8c3cf836506ce029c13d852f08d219b236ac7490b151a5e05383c486af1a5c1ab45558aaa1a6e3eb860f84321b522aac5550f8611944da45558c1e0864035806900da014c23b87550f8e0ea41dd869b0f6e1ecc04e8555054e11cc238866d01562a6c3d1816111ce1eaa3aac4770c1e0864029846b0aaa1a6e1dd852f06d5183e10c836504f61d543e1860f0f9e0d9c14284e500d601a4036897908e619b40558a9b0bc61f5c34d84e70e221b044d3497989ca1f2c2d585e30fad1d5630787cf04320d9413d83670af20234044806b00d201b4029846308ca11a455587c7058a1f2c182866d0f66147c04b80a7012a0f643cf838b0f761edc216840108062b2a307c5ef09c9139e30785ab0f9616bc27387ae8d3715e4046808900d601a4036805308022d0c22d87b70f7e0e141c4840712f209fc3dd830507ae11cc04c866c89cf11cc238866d00d601a403685cb0b5a09143dd810309ce0f622a9c10307b114be13d829a89cb08642df441984f61d0220ac7b7084611720b3c4150f8e059c1cb87b309ca1f0c10c8b3082cf1eac20a87c70eaa272425b87cf0f461a6c2a987b30eb601f438c80c50186082c2c986f3120e061c4958167133e0a7c20c852f09c5267e3aa84150f8e272425b87cf0aa61ecc4cf8b4282cf082c0b3452f84b214bc2e5416782ce2c7220cc92b0831272610c8b130dea24f44ee47558aa610543e380531392118c23682190ea9272634d80b51392164c37a893d13ae08644eec7c306ca0a1459e49d7891a142c4da44b38af212ca0f5c1eb0f3d267e1ee804f07ca1efc20686068d3708645a1869b1625154e10c8b4316261bcc495837713ae2c4c379892b0dea24f405a87a304322d0c3e1808d0112021c4cf879f01d62774142855293bb01ac034806d015e277454d4b43811a0224200840d1597116c3df49d7882a1f1c272c4bb11ed105620a8b130de62b2c4eb8b1f09ca1eca58fc92b12ed275e10c8b4289cb12541b789d7098a0a5c3e784e50a4e0622565c5c506de0234044806900da0e4c1cb87bf0f662c7c3e18acb0882013c22d4415811a0224035806900da100420a840d0f761efc1f2845a96871f0c58f87bf07262d0a58fcb1f05a52d0e3e18ae31683162c59fc6f5127a2cf64c9847a967716b43dd4b3196260e6c3cf8b310f4e2cd6057836696631bd449e8365050a269e4d38480963f2c4c2c48b1e96430bb458182ee963f1bec361808d010e17cc3e78959053a0a9c3d982ed092a11dc2f984cc96270224043806b00d201b42c6858b03f20e6c3cf80f1015e084c54d455f8b06157a574c6030dc12b561118042929707542c689010ac510b61cc894a81ff10b407f83d6957b0ea41b243fb8b7e0fec28985bc88b3) (ReplayFast.packedGroup 6 0x2c00787049377003c005800d0e2926de466807d094a0e3211ec23d155d24b61d0892d12fd26d602d811d06b6116a4d5c54d0a9e0012496c92d0b251d6e20f875a934f0f5c1ea80fb05f2017a4a2c269128a07824cfc58107520e124cdc5e71459263e2d985b11081262e1dd84c913f125fe0ea8ac692fb065c006437987ee0de24bdc54f0bb925e648985c092e708d4099810692c316c443549558bca231a4a6c5e50b7d24fe0f389e503d90fee2f983fa9247041c02f8133031e08ba490c0a70d3500fe01f8ad487f700fc1fd4913807e248247bc03f137d23a601f8972801b00fc006400b807e002a007c03f001d194601f8650918f00fc4634513807e144a0a7c03f029d234601f88d080bf00fc02f4233807e08ca394c235045e04cc39448e782c611f40d681e0919b00fc01a800b001e003401b84ae917f141c2764275807e09d245ec40312ed1f9e01f800f15291f5e01f842f0862281a3e9c57912691f3e01f823309d51f2e01f800f152d1f1e04a80ce8f8704ec519465b83fa05bc0b084810d7a1b1c0c3864f0cb607c40bf826303c10fe601f83f88f7f0e444bb47b784a6172a3d9c40d13551ebe01f800d0016003c35447ab840e25fa3d1c03f0b7e0ffc4df479f8da219041c8840d12ed1d7619d827d06051d6e01f82f900be0fac07a83d68e93153c2f04721896e12b215ac2b507091c6603b807904c11be64558822869f0d3c14582d8819b03340374043807e010a0d7c1af03b11bde09f8aae8d0314c4334467b86320c12335c1fb1331001601f800b00091846410868110390cd60ca822e862b0cd418a835c8c1b10cc2a485da8397072c01ac03f0069037e1cc80de89cf081427341ff83fe175a27dc4fb161912ce01f811900bd12be25984ae81bf080c06f44e5805e2c220b4c02d02d106961cb81a4885b147c2164419842e26da205c74714d90e061c8840a8047083c011437f8b0a2552167c58712c10a4623787e6837715f40dd42198a8a1c820f5c3a515a1077619d860c81b3121c20c408d81322bba045c46b15d9022601f800d0016003c36b407d807e002c007800d0eb9013e01f894c806b003401a403f809e02343d9803f0f86022c03e84c7098a12ec3e987a311561f3c3e381d50b1a022437d407d811a1ecc01f807d0f85021e4a181e0809f1e8c02782030f5501f60458934809f01f40278086811323d404489e680fb00fc3e1808d00f9013e04687b3007e1f0c02786f90fa5013e02787bf074219ec3cf4087807e1f0c04687b3052e1f4c0458491007e1f0c04687b3052e022c04387cf091e12ec2c987a30f8e1bec0ea88f5011313cc04480d90ac50236046808703b9023604681dd843217020b5c13f131502363e784f302d602343e941a5946e0a9c4c3408d809e1efc1ce808d0f4505ae044897881e324042c9408d811a1bdc373408d809e294c3df4089807e142c3e14087807e14443e1407d8df21eca036c1a9034a05fa035c165122501a604e893701c1014e25c857f0b5100fe167803f0f5501461c981b8807f00fc47482910fae139402882470f5e09142f287cf0f4607543e98207007e266c37d864b0dea250c49e808d0f3e022c044808700d205844d9817f03ca1f2c0b2816f013a1f1c07480f10b06151425a89f106fe034a028c7a30fa6081c01f899b0de6061c37a8943011a1e7c044808700d601a40368051153605840f9838103c9014601f808d03d500fe3e982910fae13944cd86f3030e17943e7821903f200fc3d787ab048e07c43d187ab03f21bfc2d086fb11ea013c3df875b00fa1c6439e81d502d608ec11e89850b8228e44fa403f8f5608ac0fc87d305221f5c272899b0dfe168437d864b11ea17943e784770432023402787bf0eb601f4028805303ba1e8c2e081d509e6146c2b48563134613541968351130a19ac3a4862502de184401f81828cd70a443eb84e50bca1f3c0ea86ff0b421bec325807d0e32093c0b5826916560744121c66b048507760ee82268f4f287c01e469b877a0d9a33dc38f04322cd2307c6fb0b190236046867b0df60a443eb804f0f7e1a6c30787d28d370e842c5408d811a1f4c167c2910d35023610f804f0f7e02343e383a10b161bf449b86fb0d8608640a3899308fa11ec14282cf093a0dac04e80e102fa1e8a167c04f0f7e051c1d082cf14161eda3aac15302ed023614887d70b0602320a8c15108f91d263ad807d15d214da371c4f5136119be49e847a830b00ec10d814703aa0d4c22786b30d6a259c34588f5030a29c423c89a28bf7069c0d6826e88230c4c186845081af104406b4575843a1632148c7ab0f46080c14886690f8e15d43e9858d0de6241c2fd466d89fe1862334c2030caf094c45e45758aea195c3e745758aea14e44da465785221e8c3d58253009e1efc0ea86570cea19bc47a89070ace172c1a9840d0f66276c3db46578f46075414882190f56080c129804f0f7e1d6c03e8b2b04da09a409f85c109e6158c37386e30b5e1b04330890708fa2c74296815f02c205ac121866911750a4614887c70116237c02782190b8a195c2fb85be8caf08642d587cb0ad7141c2e042918f561e8c10182530a4e05bc3e7856b0bde0a443e946178b0215ea306c27d058917ee3d5825300d61714034826100da172c2d585af0b5a10043e587af0f7608641ea83d70602)) (q (ReplayFast.packedGroup 6 0xf5c2448bbc9833016c1824c17823207b260ac86b0bae1fb2609c885028e1fb2608c4670af5303e1f78bec981b21a428f886c9817286c2e04bbd977a0d92604c2470bad301e17c84e886270c3c1894c05848e2a62601c07700ea1542600c847109620f441f82d310912ffe48c8a9897fb15442f04bfb8b0a0ad25fcc31907b52fde1eb836b02662c22519cae90bca16fc51982748e4b0bfc39246398a0e18e25e6c7c5179a1ec23b5c95b0ed52fd6006800f0d712fce0a385ea97e308e4109857297df096c512807097db0f5c584836a976f01645db4beb8856271a5f4c0c900652f9e056869a836f1b0c47a852b093606dc2b141298a56156c09488ba97cb04d41b543f584660fd42df4be186ce2f841b24be395460d9a5f0caa314592f7e40c83a10fb52f761de836495bb02b456e4bdb842620725ecc35d05cd2ba65748bc397861332392c725134d2f5e10081f297ab11cc0ab4bd3877a2cd25e8c1c504612bc60078af0979f09d41e8819304692f36042807f0f6a0a9c16e403d807a0b7a4d3c275134d2f2e040808304d91f2e00587ca978f08c411780fb178d2f2637e865d0dea24f40a383a108221144184847a95e716bc579428388e20a0a189c31308f52f1e0c9805e978b00bc016849c97870fbc463856d0b812f060a28450977b0dac1de8aa295d312240968ae8977702ac1b54ae9927e2ba45dd88a7101a0754454889d1146147c4128a650df623d42b184f317792efe44f888514be15825dec5c111d20fa42fb4ae9891224444898519176e24445dd850b15d214c453486fb0d8616ac403883513aa225a5ddc511122122ce1de88b297730e3c4598762976f02c45db4489891224425cdcb9b1151230e13a83d685f70bec461499582de265445a8b1c976f09d41b54bb5820208c25d9c2750e6b0dac39a83648fcf002c3f343eb801a003c00589bb072e1c021f3c3e707d52ec61b2836b015e0f1217dc2fb00e52ebe17d800e975b08c411a81c503392eae007810107b52cc6598889481d309345244045808a03a25d4c7fd10d227544154ba790b60e744424ba5806e00cc1c34ba3913a2034451883b109e2d1445a8a14974320f43fd8859142a20a25cfc42f0862003c4bdc58312f52e7612388449737094c41c49038afa177a3cfc79f12051e3e3cd878e97330f541eb831701f6017a5cbc25310692e560808236882b058410b84149727225440688250cb620ea357c0170d5e1c0c28e89dc92ef25dc4154b918c5a1702073c1ed01ce079a531ca6310712e3e09a8366971b149c3344b8b8a4e127a302c7f513aa203a0e3c135145a280c03b8b0882bb071c0ae86049713178c4d44a1582de28525b1c63d109d2b965b18ae5073621425c3c3b916692e161a082c4949329244274ac7958e22a25c1c0ad06cd057617f815c9703024415282a104212dfe43489bd0fd52df643589bd0fd9069e2b381a70ac1298e4148837106620d4169882a92a325443934485905220bc415835314c5089e242857a81d3089c0744991854e26424bbc82912ee20ca531c82914c620ca522ca450f792dee0ea88029197232c2c64b79812a00ca5bbc5ab1069071e27481c709dd2dd65ba85270b5e212a5bac5af108d06362a5818c943f160c50f4b7394ee017a5b8cb4315192d2e5b38b4a96df094c4134b6d88e625f42754b6b82de249a20ac4150b1904d61ea813507b12da6123883896cf28b455a8135826a2c225b2c2a906e92d8e3f183970fc12d8641e839d10852d7e561829b06460f525a5c3d5169601dc50145318a62149c29088968a632264298889e96bb161c1c24b5b84b610bc0074b59832613ba09bc13700092a861058aa087d70fac02f4b57824207b25aac29709a12bb65768820925b087c496496392c611ea5a5c3d507ae2b0c5848b4a96a7155c5a883d4950b2a14412471f910e220c442882f168a200200ec01d0e3d2d46501827900e52d3e41d820110492d3613b82c296970b941b34b49909221144268a8110952d1e0058016968b05bc1834b43842607ec41c4ac195822d062d785ab10912b06560884e9613025c5844b3b84b609740064b378fb21632545c8951146229c545883a966316ac4474b2d8aea2032589c1cd038a13aa574cae911512c2608c810495df22bc42f886f0722222212fc07900ee097a0d2c35303492bb640e8815103e28dc4094ae98b56228256ac8a710da103444348df88de237a216c42d10e12b2e44e85ab112d10b643088a71146227421687f282f305e40ab4ac790de10344444a9790122244452841910412636433886d131a21aa54ac65f0dea162c41c87f103fe21ba546ca8d1045254e2c18952951b203c410881f10362a2e1038a8094db161c1c54a53842207c2069c26104610266098809901a506060b0820f030128e621284210e0b00343824461863a0c8c2304a338a2a16f2516ca4b14060f622b9c36b06ca02741c78a8d03c506be2b981c1035d2886201839306e9287e2a285e09433118c59b4a0b843a07540784a0787562cd24ffc9fb07120b04065800493eb05140a389fe93e302bc51346f78dee09b2078c39d01e2268a4f3c4b5095e118c26949e58d9e23b421a8433000927764d984f515f9276e120826e856b0e9c15a49d786d21dcc059445388ae114c1b249c993c61bd24dfc2bf09690d6e1ad84608e0b) (q (ReplayFast.packedGroup 6 0x29c59987410b81072e03e8431085e00842c182c30396315413b8be480fb0fbc5c4841d15de160c21784310522008403e8c5f15e22c4c00580170e060d4c19682fb18b20f461b58135060a0c6c2e0432d97121f5c21784310a3a174c19688e917e90cb627a87390b1501f62c1842f08620a4420e8021171227f4236846318b22d2c038869706d500862c1802108d6151446e82fb0e4a287c12e807c85f7160c217843100f900861f7894d0b061b3401081779712134a0afc8191042268c40940218b060084366815f0e922d7c56182bd1755057e0108583085e10c436d8153169a072c23680d907de154c03888cd0ba616ea010c58300421d240af85410bc2097446682bd02ed074e1ea855703a505de466817708de15ea0bbc07302060f6c19d8177095d0af62c1846d0579057e01085830d9a057c3a483e5121e0f542ab8101175e074c18285e711a9074e2c181d282bf00843a4858317120fbc1eb83d50aae2ec40808baf02be074e628846f05f5057e2c18153119a2ac45fa40218b062e242178431083a054c4af80210a82283446685d502be0dac1b283c5014e2efa0afc27507a2234a010c989171210741e283ef17620fbc2c1842f0862054c1b580a7004228342ec86ae8043160c2e98bbf1199007e54b815f0042007a0afc89310ae220450588028043318c010880b0fee1c8c3d088070fea081c2b98a8104820c3c1f186ab047e1802010c1d50d821b9c4d1885f0832204a00fc021065a007c6318b9f03a61b040af86e70dc6268c42f432d91422214303885a8043224c42b86071101007e631832d0042007c22e875298c7222440c841910010cb61968b9f9016181c3fd432d83aa1b0435986e7148a112422589b913460cb41a8813f028a1dd426c46c18d8224bc23e8a6902c2208a2d1c5e30b450b0e2178431058509ae0a2826a8d5f2e7c2ee86b90d5e1bc2506ca0d119931862f185a69853051c3f447838bc204cc33d83db04fa1e0a613c54d185116962be85e90b492efe0388b7b88da15ea558c7cb1536147438189dd002d158e5df85610ac6309c5bd89b315622002581cb030639317e2178431001d317644c89ef1009047e0a5811d023e0d9a49ac4651269301660287ae97c7230c13a8be298b71ac42274c19958613b456180d909e119263248054850322043f48831108a25d443340b386d604d405982811831316606c891091e3131c478443b872a10ea629c4bd18a50b0e16181ca98af17c42d14c5598a209f40e54c538a822332148c015001a0b0c2a7829082a711bc0068b3b0a9e054a3a4c25b0e910af62a682bd095530de1a0834509552fe6433883103fe1fa25cac871104a20ec0ff87f294f3064c28484ea91df29e444a4677820619dc2ab48d1831e08d233bcbf90ced013e0e5804f11a212b20bac3d507ae04040e5827d006d00ce236846f0065054e256817502a62e5446644b1881a23bc61b41cb8962072c2554c51867e0cec255499595361f2c0078089153226543814beb80ea01dc5f547c98e961e343e484d8989f1d0c3c287c109b100ce01b803307192f465e88234863b0bb4175831d06b93086610884a8cd31fe4334882696eb2dd42d78b6f0b9531364c9847c8cf70f6c33d83d6989322146098a5f089d30f62988c3d0e221c4c4e888f50932312444b4c4b910a227c42d87ed030a201a624c899100a13d44dc4c4783f6080c3fa4c4583f607ca621c831106a13d441b4c3d987a16ac5cb4c418c922d1261fc38503ba0f521fac3f50b7918363068bd8987b14c42e54c3b847e2aba61cc24f039e09b260dc353183530de20687b6983715c42b34c178552126221dc2a708752fbe12e85de8287050c2254be78e221b9c359844f0b96099c2b34bc197820d524edc14513b52bf657e89e08d93147c1a986c9146d23765f3810311b92fae1808baa97cf152c0cc8bef08e20c042784975828e081460489750bd52f664dc864913a92d9e44a850b11452d6e3f989bd10752c4e005800f001a1c02190c32106b92c3627f8b0c8ea30e4c3a84109802204224a5c21d129506161cf8184921717c44854a5387de2d9a4fac08113e926d62c389b48c1b15645ad455f8b0a183225ac54517d611ac2af837f0b0a176c21a807d038a13c4589831b009e1d7425a40c583e603140618a5296972d2c1b2492380622f62084c92302112ef61f78bbc932b083c4ca4b6796ce26224fac01b13e927fe23789fc936f161c4ff49b5800a26da090c1211369071e1b181c68f670e543d94add87722b721f8c3f117cd2d6e24a8c1a95cb04ec5ad48bd872222f23a4c5830e9103a611580e8947311a460b498987de0d92396c58915c911162118a3884f309e439641a3834606ac4c484450ad11d46125813f0ea130d6207813f089530ce295812f093530c629488ba985f05cc24d4b7f96fe20ca616c5c10636146a498ca35126207fa615c4f30ac130a612f85e0982330441824c09840a3022340c88b10022214340882e946728cc4d483ef0b360d9c1eb83650232244411981c6984f26e43fa4c258be226ba5ecc03700e62f6260dc5310a3e228a5a3c00d168d1cfe39f849897eb002c5fa40cf8026033a60bc51909212f0e19f8304946728cc5e183ef07ae134460d85c1182e244a611cbb712f1308644c8c1f906e28544044c1d912e20d450a88069837) (ReplayFast.packedGroup 6 0x16cc381405b80b622dc0ba4177838e07b20aac1550af505d6073801f1352294c2e78175051e28b417282e100e225c40bb41759712007c02d89a90b9e039c215836b026a2f4c18a817502af055c13e879682eb045c2bd40b3861e0c24224405b81ce10ac00f8b8900b624843b180b3050a10ac5c482fb151a1bd4379893d030e2cf40b5c831173a2fe2059c013085e0f4202dc0e700b605d4516405b885e007c02d835d01ce2e241b2836b077a04d4059830504fa27f40abc4cd00860ba202dc05b052a1cd2073c431085e10ac00f80e718be2bc4005800d13762fd454c80170e061d9c27a858b0dea1bf449e8937094e0a140ab8bd306d61b7404e820d17e5055e1428431085e002c00f873500b6055a08bc46d08de01c2073c5c11712286c49f80e681eb20bc47087dc81cf096c218842f003e039c07a83050aa6065403840f5852a0c6c5de83d881cf004c1478bb3177a234a051c19108e605e2010ca7307ad007e08b8021014628cc00f83ef07ae039c07a81538466170208bc01f014604364d380ff87de143c2e040e787de303c26f8a5d16bd028e4aa8b89085610745778021085e0b1c200801f0146217c3eb8889113621bc45288dd0a960a9c1a980f905b20a1407340f9963e1a22073c3ef166626241418135078a0be405380ad00e208cc5b940a387de16fc1f7841d171210ac5778021086210bc200801f09aa17141e3809901462ec414280f901ce162c37981871742162c37d868d179a1bf432e86f5127a1b5439b877910ca26ec43688670c1606d41a9847b189a0c4c16c844f03560a940b540e78f121f1442c88691106226404481b501cd03e62448a5c81cf0d4c303858b0df61bf447a868d0cba0b64086844f054604fc30186ad0dc20f8c29b8ab28147007c04c83ef083a10c4217842b080200845c480a301ce0f1454f83ce81cf007c5c48021080210ac2178431083a174c04c80a305f20c041f780e7153e2b0a073c3ef1666029c056823300be29dc0cf40a387de2bbc5c783c507de04d4599828501aa039c07c885d0eea1ec44288855102620f4589858b042608e40da86f30dfa1d44465892b0cba2afc06e80a30c5e189429482ab031103e61f7813516660a1406a80e70b161bec3468bcd0dfe168437981870dea250c455895101f21b54432886d107e2054335835312ca091c11c82d9138a2e0446540f9890a20da073c7890f8a21644348883113220744238bdb01120d4c11c8969036a181c3a888cb0df61bcc088868d12560b6406e82a30c6102662ea83ef178e14342e0401f8396026400f802117120fbc4d485e507ae0f540ee82bd10be226c45288a10a3e22241a983ef0fa21e54577886f01fe0a9c51b84f909ee1cfc36889d10d1e197437382d9004e015414281cf13ea2ec4599844f07022a8c20780d50f4d02661f7895501310366234848c8133008400f83d503ba0f5c15e8b89003e0f5c1ea802101b228cc07c81a5038e2ad41e2809912f2045c073804481f32b0c0a940d9803e26a45c48aef07ae0f5401080fb029e08bc2e8857b0b82036427989131762162c53186fb11ea1b0c1618a9701f2147c148414f829e170215ec585187e0e341d5808c8523216444b88831132223427a835318b9074e09f8570803f255400f41a597620dac1b283c5014e123c2338469033f1aa45f886f082af10bc07d83d917a2317c18240f9912e21ac42d8991100d007e1f78157003e2e24215841d15de008452983c5034a0a1407c885f10de228444488a511360a9c1a98987146d03e65c4842b083a007c0ab8a53078a0694149828511d2173c01080f9119e067a07ccb890856107400f815714a60f140d28a2d01f225e20cfc703002e1c240cf8714834b04c41b54195801a065459d822e82af007c20e842b00422e2447485cf119e055c14286db0526154c38180170e121c54383819f8e02069436b415786d60d941e28131815a25e200fc3ef003e00840ab8a2d026205de4e5817598161e4a0abc01f083a10ac0108b8902a72ec457781530b16300437d86c317e22bb200fc3ef003e04c62e785be803f2e2401081310af6055c00f827b066a11d200fc0210af6055c0da8b89083a10ac20083c7003d055e218842f18be003423a41539142229444984f501fd007e5d88aef0b8213cc00f4131886210bc2158ae504b62cec3eb80891376002c589870305a6005a07fc85f10de228444488a50d92226a010c61b004101f62c186cc8043160c36680208067160c613402192aa0fbc03e854f02a60084215858307aa0f5c5618bed01fe04c40198915057e00dc2548bc300ba067c0ab407d82a600840bb842b00fa05d415e8b5f181d05d6215807d136a0fbc1484153804205dc215858303a6153433b803307de160c1eb81750202054a0e9c42b0e920bc446683ef03a5008630d85830d9a008217dc7d90b1d00861f7802080fb160c03b8782804301f401083d51586160c4d08c0f185a01dc02e8b7b06090b0e54b82c314a22284449880b13ba208a161c6f50df624f447a856285230f5403c807514062fb20e5c5e7135101f64aa807d05220fbc0e542918b06118c4af82930585072e03e8b89083a2bbc2c1842f08620a440e5846d05f61074218842f15e22c4c466800b002e1c0c1a9832c85f72e2420e802114a60f1421781cb08da160c218829100e2))))) (q (q (q (ReplayFast.packedGroup 6 0x3c005803700620f341ac830707d50d661ac82e6879b1eec1c7800d001e002c1e686dd07360c1c4dd43cd87ee0a143dd838f001e00340058b3515360f341f584c50d7210543e543cd871e0034007800b060f2e942d6844485d31f9c174800f001a002c589839d15e20fac1c78ba509961112174c7e7071e0034007800b006e00c400282eb05da0d643b38ba5052e23ac2c283da84430034007800b006e00c41f5876706b212fc17640e7801e002c00687050b5e1aa413085ad178e1a8a00cc06f00e601c400c8acd0f7624942d6870480330a5c00c84c50a22124a00cc07300e201bc5788297079a26ec00c83dd07de0ff43dd892308060eec1de87e713d21b7200cc019052e00dc039803101ce0d7424182e880330a5c00c807b8a2e124200cc07300de01c414b83cd1376005c578803700f600c400c835d12460ba41c783bb077a12ec3f386dd01120b1c3e582210f76164c37d86f30d8624ac51081b908260aa405c80bd02d20c1c54e81aa879b2aec1d383fd12450bd617a83cc87eb01640c987ce87e3007c382825315310f6e382843d0fce2ffc007800d00161ae414286f5127a11ec2d585af09e606ac3548bcf0b810f4e4c28c39187609ba0cfc25303e6172c05a8401033e0a741c343d186d20c8c50443cf88d614e453c4381848a25fa1b0c7b9003e1f5219ac40d080620ec00f882c841b22b4106432f8b5a20ea170c2e10875009e0ea83530076051c22886b30d6a259c34588f513820b7424b8026865b091411780e9949203a45b743298eee218a18fc2531059025604a87c681a72f44069431597a20982187c1390f8d0c262d585ad10f10c161d4858115ce24a204ac077027219544cf40138b020da44eb8095002624a45c2838a85f702fc1ca81b885e313f433642e58b7e143c1fc42e18d1224ac45e42a185420a9427142ad863e2aaa0a1c3e1028509ce13982ac85a710e400f843e858f007c57442c3898e1f4a15ec5f308b10a4623183ac85032b3c409420d873a164a102c205003e23a41f785f708ae114c5298a2d01f625e2102c01f040a229c2d5889e840b08141f285bf07ca100400f8453050a08345bb82810b562284141c91912121eda140c20d16ee23bc29088a1167e2462106ca8b1151081600f85f71351074e284876f0add072e0078b46838f0d1c4f741ab801e002c0068702834b160c2a785da833f12644828918832f19244ea4195820219ea0c8c52b185d062630e8619000606240618aea83172cac37b41898c4a0bdc061832e82ef2e74418416b93ea0b7a0abc4630e41053636f8534826b2aa460d412385520aac3538376820b2bec4d140ff86a60a8c4d181d3089d028e4428881103226cc400405b843a1f2a00fc955003d00ce3d2845f0f41007e0e58177020a00cc217805b0862002c46e842b0146007c5c483ef1242048c14b876307de0a1407f41239112208c426886f0fe220e4123893081ff264c07f405b80b604161f783d70146007c14a8297050a00cc5c4809900b203ec1f88be30b8213cc1d3876301fe208c426889316d204d207fc58b0dea1bcc49e818708f605ac40d409981fe017a02dcb890856007c01980a3086210bc1f7805b020a02642e985be81330fbc142829701320d9c091815281331d8c04e82810b8213cc04c4123851e0a5c14283610ec6048c411884d11261c1c41c8b6d048e13cc09ac66f1529048e2c588ab0de6061c09189bb0dba30142eb8a9882470534038819708e613c41e981228133258c04c4105803e00cc1f882331221028e1f781350066007c46284df07aa0f5c17c815717a62edc5dd836515760dac02f838f013a04140c48bed17ee01bc50f80a283132e2408081910fcd041603a88dd0209055e09a818a829f2d0c37c4135885600cc00f8b8907de262459983bd00b604d430d8a9f02ad0266444884d107221bc4ba87f080b702641fa4033839605dc5c4814f0312007c0ca8297029e071c1428b8907de2ad434d838f074e00cc2c586f316e22a340c38b4902d630845408c1c8067065402d83ef07aa280c0a78032832b0fbc02d818b803e2f740104177971224fa0a7cb89127e016c00f814f052e0fbc0c5414f80b605dc0a7418b87ae155c07d8734829f2e2444988231142229427a87d10ea6007c1f783d7177a0f5407d828516a6280c0a7832917f608bc43789ff10722d0c122889b08f6147c35e88f9030e0aa4062417787de05da004c18b001105de02d83d5003e155c1eb80fb0e6a2d4c50189ff17f60ca45cc818f050a22ac11785c10b1a091427986f50df61bcc49e86c3030e11ec4c6888f11221d0c3e08785106222343d5851f182d05d60a382050bd5016e1f7805b02ee05d20c8caf113761b7454c820d028e22c449c85ea82ef007c14b8c2282eb016c00f829706d62a3c1de8aa307b210bc47485cf1822039e28b85c080b70fbc0c886db003e0a3c0738b8900b605d40bb419187de039c02d8b8908562ee40c8888882af0c540ab419197120dac04e801f11661fc45c4842b10de10040a38839040a17ac31b892b1379039e1f78b8900b6039c00f828f0db606440bac431085e154c0ba40e787de016c07381919712062645085b3109905e62ae826e81cf016c0734175832a1c1a073cb890fae096c00f8bbd07b2234c616405b87de10c421780e700b6317c005800d0f5e) (ReplayFast.packedGroup 6 0x39c05581e9002201e408380190086079c0ed814907de0d8c51e810d0b7a06cc2cb8154821b1254279850f1662045c61e870f0219052624a85bf0b82292c2ce84f30a1e28f45988117187a28a408641179746229a086c49516ea14c438887130cd2198447a8561183d039e328805f01ce1702083c1ed01620ac40f380eb851e004401f82eb0b3a23dc56040d387120ebc1b64035806a172a008c8b7002102261ca89ec806b16b4293887a802300d42e08011002f1c6c4894011802e00d404480110b8217bc069851b01cf0c941b240d3846602c41b3408b816208ca044c0110b3e079a02dc7eb1132220c4d68858806f0d941b383250965005e01a85c109e600442f785e30be207a402e80590a1e06c428c81e7045e08d400b80430b3a167c2cb8101011a2624130857b0a5e01e408b8b03063a2cc4494829d080230f441d88a7101a183444e4035802217bc2f185f103d216e41f787290ca20ffc1fe8193031e010c0f3862d003216742cf85970062124c2bd80770f8609fc236835d133e0b9c5988a3d1596312c3408309114e21c443084f50d9100462df801107de00d2008c5bd0b7e00445ab88f715fe025c0f640358b7a16fc39481b10ca100c608380d2803301cc038806f0061005e4b9822e801f0ce418e400d828e0e7c228400b90ae13d442d4005806a0014382800d001e002c01b801701d60222002c019002e0224235800b001a003c2e280050a3a16b4351808b01cd001600c80310fce1f2c10e80050de6241c007800d001616bc02d85ad0d52100408686a2803316ac0d5400580621f9c0028592802f003c006800b0e1600c43f387cb043a001400b87050b261bcc0c3816f1639005e01887e7000a00642c880170de900663e58031043a1f9a00bc943001e003400580170d7200c43f387cb000a006454d82170b2205840f086fb0de6192c0c38a9902de2714131817e803300c449f40178f9600c43f38005043a164c37d86c31532005c47981ab168a231c0e54017801e002c00687cb00621f9c002821d0b261bcc54c892b0df61b0c00c8b13003e1eec2f385e515e2005c45e8b45137606ac077c5850e1903b617285bc81171434603405b801e003400586330b9500c6018890b15e100c6071800d001e002c01b80310886022c589805b01121304077831c80b71254076805b08860b4c07185e312921e8c2a8411d82c2278a077c08b07762c4a076c05b0e0a110c169800f001a002c2d685ab0b5e1a8c0d5810d0d51022e02d89bb001a002c00780e3002e022c04480ed0e0a149c3cf40ed801a002c00780e3002e022c044835300b6110c16989bb000a007c3dd8403117a1a8434f88f50d6611241ee85e3129216ec28e8c2a811703b4045870481db003c006800b006e00d4075c01f04320ba43dd408b801615fc2d5808b0af5016e006800b001e016a071c5ef118d016e2c083a90f3500961e08148800b06ec36e80e30396002c006800f071e016c07589bb15320014382857d18a6262c2f489f91282022458984c30f962a6c0b782a70d7212740b086cb0da624f4327848105ae0602002c00b001a003c1c7805b01d626ec54c81bb0dba038c0e58037006200141118a9b0f9603b45788391162613241758285052e1ae407181cb00b60e3c32d8025011103b602d800503761b74111800b001a0e3c07181cb0bea251c110400583761b7407181cb00b60e3c007800d001600c40028ac901de03b4057811d029617cc110c3f70aee26520ddc0e30396002c006800f071e016c07589bb006e00c41cc83951626052457840e380160034007838f00b603ac4dd81bb1626038c1c885f115e103ae2c0879a81c7038c0dd8b1300b60e3c007800d001600c400285a70afe15f42c08a9901121c144dd82a70a4e0e6436e80ed015e2a6c12981fb162a277a071c1bb1626156402d838f044203ac2c089bb07220e6457880e30db903ae11081bb16260e3c007800d001600c4002879b13760e441cc8af10dba03ac4d483f70f7616ec11982e98b6206aa071c3f715a20d94071846106b508860dd8b1300b60e3c007800d0016165c3cd89bb07222bc42f8805a8377156402d838f001a003c0058037006206ec17482210b3a315c18e422184422494110838f00b6291c044800f001a002c2ac81bb05d223c435c87cb000a00dc47589bb15e20b4c1ca89490dba14741118a9911b62a6a110c38f00b6291c04482210f950ba602d838f001a003c005803700621664485831c8377003c006800b03761c2a110c2e9153106ee02d874d01121f2c10181d502de088436e81bb05d32e3438242c785861cc20ddc05b001a003c0058037000a15f40dd88eb15e20e544dd422180b60e3c007800d001600c400280ef01da04f408e814b03761c1458e82530cc219cc136414989922c12075c0ad029203aa02dc7e700b60034005800f0442005c1c78037000a0b1c5d28a6d0f36100404485850e0a149c007800d0016163437985ad120e1a8c1f885ca858f1f9c006800b001e26ec1f5876707361b7417482c715350ba61fb8bd2858f1f9c4dd839b0dba0034007800b0ece016c1c78ad1013a02b446582390d520fdc49285c104c208cc517822e84431f9c1c7800d001e002c01b8005058e29b411042c785d21f9c1c7800f001a002c16383070ece2e943cd858508790c1e3dd838f001a)) (q (ReplayFast.packedGroup 6 0x212c1f482c3107a017441f82a711e6212428f8a11048a2494169405d884e0efc1f482c3107a15f4071882700ba142c2af878b058a27ec1c583e7086a2fa42a58b6c80bb211c3fc884b07d2212428f819700ba210a213c3e9058620f42be87f9104e211c3ef80df107e0ea459c42c3858623c220ec3a9144501be233806e881f1ac445e43e981c6103c2f1884710961e8c1f4440f81c6212c423884f0a4e19a21f4c8490a3e211427a87f917b2209a1cac20f0cad034e0698249872a0922069c3f701a6213c2f3840f0b85034e2078a3f07d2034c426841d0be6087a20ec40f147e0fa42e1440f8a0e0fc4426840f082b179c076440f843e213a1f8c5f101d9067e293819e843f16bc2e28ac1147e0fbc1f888430b820fbc279850b0a1e08cc422811915ba1f7c10f858d0dea24f423d828513122fb422b89ae87e31714560858908860fae2fb87a287cf10cc21a87ae87b71a541064395803e2b02038c47d08f6056c038418b83aa2614595818b0c4a0bc44f740f9872203e2013c31d004d0e161ca838486db07ec1b642d381c60b4a0aec01f02b90f361ce88c882eb0e540ba42bd87ee0af2055c545139d01be055806e81ef03dc03740fd81fa01ba053c0a700dd0296052806e8207040c0374097812e01ba047c08f00dd097612e880e8787131c49a43c182ca1c5a18ec31d107904661f3811886bf0dbc221840306be2b5212cc2590dd6172a1c0c683055d042e085811301610d7e00f887a86b707f408e4341877e00841f78ab501b302b40a940c981b212940648a6c866b0eb4235802085db2974010404f8276013a164c145089d09761298824834b20bc19a882a82ff222c52a880c81b311b4237806e804305fc00f8ac101c600441f789a90be203cc12e838f07520efc2cd83bb034a0b242d588a712de2274216886108021b241ea8557004213cc5a880d915850b2644f88a310d6225c42d8a5f0a62103456b8be684bb05fc00f8ac107de00440718365156a0a14516809d01f625e40e5825d111e201c0b08481041e196212ec1cb0b5620344538895041e13d40b0865908f5072e40f85ab104906960bf801f15820fbc0088be102fe007c56088df0afe26a42f883ef075206945bd806e834b007c081855714961a6421f417f84920e6407185e302fe0d6c0d2825d12f608d40798381049216c41cc81cb0bc605fc0d2825d12f608d420080e30782223c62583bb148d072e12483990bc605fc0d2825d12f608d4071835b0b62072c43580f30afa177428e83c310b6201c54182ec84bb09241cc85e302fe06940e580e306b60044122825d04b617640028235068203cc52b83cd0b62207c41a888f03f60b241e18a5f100e05842de84f306be27ba164c86b0fda0b2460a43cd84920e642f1817f034a096c11a80f301c60d6c1c0c38110f106964818953034a09740024385889e1ac44de43818ffe004440b83c110ea26cc36385a10bc615f41c287e513ba14741c085dc8783178c1d743858ffe004440b83c310a604141d78874820b075427a8105136505fe1c28897106a0924008881f0732038c1ad85e30afa0ebc447880703aa05bc0fd817e870b242c12480110b62205c1cc857d01c6178c416835b10ee147c07987ff070a236c478887482ff058446d817f0a3a19142ee8187048a0fca1d7c5bf0ca214642de43998612228c2d8887e870b16c428f88530ffe310402a436d84a625121afcafb08f90d6e43d83598b62227a1a2c5490a9600121a1c881110a13d444341dd8a1611940ee812d068613a219cc385071604e421b843d067a13a2192c5810e19072e2f181ca863b1f7c1cf8842863716ac4354307904a16b440b409b813601ba125c5150ca109264c788490b6a21e20afc1d50ab2057a11ec3f7132d08ee124824b047608f2176c9d30dd20152174cb5907ea0cfc13c405d8bc60172172c8151482103400f8824801f003c1c2402790861f7c3fc883d0ef6009a16bc5e700b908d6213823485a7178c48185dd18060d1416942c9939a0bea158c4650a0a296a11ac429000908c629e853f000904663ad8aa481a717c42dd40718bfa0a241aa40318062290c0384031806207b2046c4eb09e20c6c181403197a20664117808d04b601d42c08097023200c41d4878b1252106c46b878e80e3079c2c08235033607b42bd847100de2de404b82310562001409d80d300e10ac62c080770562098211ac581045e08d41318133011a0014158c4330abe167c1c4427f8bb61774507813b0009098e11a822f0266098212fc3190eb9088e32f869d16ca03120e5c37f0396088612e825b0009072e1bf890312f606ee21a8004835720843ed881902aa204a0c7c88b114e05561a9800c815302a4037414b913a20ec4068a15109d0526396886f0fe20e6442f411788d60c6c3ae811680e72154203886080e304ec502406f80de01cc0388004822f136c255410d901e1fd4455816f142d041e2c4893e81d702bc1dc8ad081cf00ac01681f50ed902c61c9844a80bb16f456c8912803307a424a8011003215f42f185bd0b7e010c19381ed06c615ec02e835d06be0b9a02ec25f0bba0d142ef4019802207b400c80771612041a00cc1e7092a07b405580b101ce01741ae810d003200fc0758b2104fe16642bd410d83d20054164804303ce0b9c17683630b3a16fa083c1ed0162) (q (ReplayFast.packedGroup 6 0x12f43e6846b00fe021409c864d12ce1a3c37382dd053a2a2428e8ad2827302bc3e884c1097a1f34024804b00c2018c03280470232313c53d81ed0f6211ac041807f0102021404e813915220b7423c829d151207a428e879d0aca18ec0704139813a01fc04086910c7e04e2057c58d0df6192c08c803303da0464019817f02961ed4057879d07461ec4476830f0d9d05fe04e807f0102164437e89370273038409c414b873604e6057879c823312e425b84bb0fa21ec42ff85870f521ed410583970f9a1f44235808300fe02142c986fb11ea1a3416f8285143a124207cca77023225f2029c0fb00a5013e61b804e81d3209400c880d042e22a206cc0191151029e1a58405089101be03783eb114501be2fb84d513520e6202ec5af108100c605383688033017410d80e300ba0eec44a8069113a203400c8825114e075409c883a803301a4485888b101a07a43f98019029603a4330867301c625fc4534019803207a40188020803301741dd889d1216038c00c405d81b21fcc485888b10c2017440680e3114e01bc44a8185147a229c1f7899302fd01be07180211216229c0378825002203643f9886111162034232850b091a063c25c8665029501be010880d01b21fcc10a88610076242c445805d10e20e4407c80e30a16229c03781470d2218fc32785a101c215540ef8a6080df03643f9890b1116218402e88710722203415888a706a610ec538806f113903e640680d90fe62184485889502c203e20bfc861111620340d6817e81f3222c07188a70aaa063c32640d981c6242c41d81e9104a20341df805d111621844388391114e00841a981d500d222741538139112a1194285849112220a1451e80f905b1033e06c836680bb20ec02e81e9104a0ecc485880d01c6229c01081d509aa0cd444e8139112a2d9c48880ce827305bc0fe816106b629f2067ca5d0972119428580e30b02077419c405d84ba0ea42c0805d019e267c1c581390f8e0f42067c05d101a1fcc41d820910c200ec48580cf07fa2af2067c29d111621843f9839f050a0c8c16d8a090d22027431f88e080bb033c02e83dd15be2af2067c3a90b02267c1c58139019d017640687f310c200ec485888b073e0a7407188a706a60b7434686b500b90976192802084370f0c01040e5898e0a5c20e80e5144d06b60c786ec80df0a14037418f843600ec0a3839f06a624dc347865d01c229c40aa809d0bf1057e42d888502aa1fb209bc225123504362d7802681bf21ec290887881a72234447851f112101be25c8a4e80bb063c430405380a62f441eb83d9067a0012029c1010d3100fe14b84c707760bbc1758337007d00960f6865107fe244c1b18024802f0ebc00b86510b722e440f68025892228e40374017802e1702007c80f0fea00944118053103a003c12e8aa0801f034c40b87f5004a208c029881d00861f6c4078c47026e1474492881917be164437d86f30dfa1bfc47a81871256197450a82fb102220542c2815f0bca184402e80df074e1334007829d0219057e2c289c70bba096c0dd413796d6203a06fc8f30bca04b45aa8a5c81a7014c40e802510461fd400f825d1542203a029c0df00a6009441187db101e034c40a8c09102207dc2c181371032179c156854d0a9e08d45f78004826f205405f839b0372190437e8a5081a7014c01288230fb6203c62387f50f4a1c9c3b482711042075413f813710322f7c0a3892d14a2094412782470df61bf437f88f50c9619742d0871d00ba057c0d680d3028506b61218aaf082227ba0afc2b900da06b40d481651372086428e881f129e1b8c40d405d8fb620640a388210f4a1c9c409815f035610441f0805c826f161c2f3899b08460dfc5948137123d09fe0fb805284e3014c0fb85870a8217941bf84b504fe092206fc0251046199c37f831c80a7009441187db101e311c40b8053073609c440787db003e139c4124053902e205400f8a010395009611280250afe014c40a80df104a0b4c16285ff150907de2d6882481bf0ea42bf8c6080a7203c3ed874d1026014c00f890b0b4a205c40c88210806051c1a9838480a71f6c407874d104a1ecc40c85ad076e205c0298af7058500963fa880f103a05bc02182250fb6311c06f83bb058e15f42c0882504ba205405f87b303ee206433186c3093a126c14e8025150d0b1e2d485a7099220845c685e31049037e40787f5188e0894163881d0fb6204c06f88150b020ea42d485a7099e15b42f48911060d0b1e40e816f0fb60b1c409803b01be20541d48013083a0c1426180b5104227045978644863b246440742d380420b4c235861685a7203c62385c504ba1fd440e8605116a0fca162c22507522b22067c7c7019e0a6c1b442c38b56207a0e6c52b186104de0e68136855b17742ed825b046902f620b80bd06ed06f624e81bd093106ee21981ba832f0b0431341298a52156c5e0812881a710043674027804e01a62bf85ff0041017610d803b03aa051c31f864f0b4203842aa871d0bf6077c121403f852e0c84249402787d2211c071884b00ba034c01383bb058e0a5c263803f05de0bac19b82ad06b9009e42187f9104e080c0b7883d03d2009c18e87df07ba00ec06f8147138220fc32680691411017642387f901c6212c413881100ba213c293839480bb178c2be87f9104e20440fe884701c6) (ReplayFast.packedGroup 6 0x4e07283a9005e004c113813681cb038c485803f01ca010a09ac145027e04d211dc43317f506160c2882e844716e45c18232836717040d9865084370d7c4364185906220dc3ee87f7034a06144144053901e014c40a40e581ca00fa10ac4911572124a108c80d0b5e1fe2107c4c51525082e14b812c840b1b9c35983cd032a268a0cec60b073a1ada0cac13f03b1030609c80c102d1040614a8aba80ef08bc42040758fd60e6c434401580ee01d408083ef00420f5c10280150a2a170203bc07517d60c04552827503262c6203ac101003e01d403b88c3032601fa03bc13b176901d603b87c30329005600a8075033a2c62101c19b17a906b6444886f158e100c00f887c806f05c40d68498805f038c2be8581006e242c51e802f003215fc5798a3f0b5a004443b8863102e21ec293831f04061edc388866113a231141b889588407149c39d831f03f61edc258871105520aac33080c48253090413540338272039a014c033005204a20e6c02900660732038c033005201c20c5c0330052062a0fcc029047507b601982f083d300cc11141df805200cc15041dd80520f4a091c033024506260148033031103fe019802901fd04d601480330269031601980c4809b00cc02641d9805200cc2b841d38066090a0e0c03300522be20d6c03309c906060148aae82ff00a42fe40038052000a0b4c02905ed057601480331175052e01480330c5104e601980290c49046601480330c05019e014803300cd045e0198600821b00cc310410780660d52073c0330c3102660198168811700cc108406987de17040458ab480a71ecc3ed4037806e0eec03480210afa00640868053013101a61f68932806f008448b857f0af2038c01083ef135216544c48ac302ba0f642878036805f15f400c810d0afa0064034802f00a70fbc029406980d2039c2be802f0031039e071857f0af200841f7823302b901a62be8019005e008417c8098805f16b4416402d8f460c22015c421084a0012014c0290f2a00b4015876d040e07d43b280290f2a199c37f8574805300a4034878880532f143698667005e00a40838779070607e4073402f8f2a00bc08b402980521e543b682070052045e3ca858d0df61b0c5e2402f843a1d92014c02f0052045a017c1190ed100a601485e30f3100a608c87690eca00b4017820f00521e4409c84a105621e3209cc7650ed2083c369866701cd00a60168029005e149c24f88d9138104662f180110f3216bc3b8410782321df4016802b005e041c3ca81390c120df209cc40312161e0208cc02b005e007c3cc81190f2a04e43c08393081a0dea09cc3e502321e54016802f093a1b0c37d858b07361d845c38769149a1d9208ccc25003e1e6408c86a10d8604e40718790827300b40178b8a8233007c3cc8781081a00ac017837c822f00b4017849d0da6193c3c2802d005206043b24107805a00bc083849d0d861bec5344107805a00ac0178b0b0736256c3b040f98922021623484670061020e1728818810319442e0407f80ea098a032c87b01c621f2031c4f1022e13aa020c1bb136d006e019801b155a0102030c033003600a426c403380661e82025c51f1601012651585ca808f192c3074033810a1f44030806300920194023804b0066102c041807f043a020404287d10c961bec2ba4085810a1f54057c021014b178c3d1408580c2018c0248065008e012c019840b01c61f342938ad30dce27444ea87a88103060c0b787a880d70a3c1b2403381f21e9405787d1042e0124032804b00c6011c03080330f92020c03f8085014a01ac3e6810708c612ec3d8858d0df623d4325868d0306059408c82dd15220a74142849109e6159428e85210102279a08cc0af0fa203e43d28217014a01ac3e6804900ca012c031804700c200cc3e4810709761ec41cb82910f69029605287cd00d7085c02480650096018c023806102da313c0b0806a814b085c02480650096018c023806100661f24052810780ca018c030804b008e0124627845f12ae26ca052c463014903e608387d1015f00cc010406b80d61632052c083010a163437d848d11ea2872040c5830fa900ce057803314ba1f02035c8fb14f500ce09c80a50fa215fc08c87cd01060204019801107e21eb43de806b04da093407c836080d702bc235808300fe19cc33a896711ea060c0358ad281f300443d680830102021407c84f30ad21bbc2d0826d048e1ea207cc0110f5a020404285c10b7a0f742f18019080e093422686bb179500ce05780a50fa215fc08c87cd08ee11ac04180850f4a00cc323896712861b9c3a2856915a61eb4279851d07ea170425584e904ea097a052c58902321f3423b80af08d6020c03f8085043a163437d88f50c9615a45698033030613cc28e85bd02ca13a427585c1095a12bc18c858303ce09f43ae833b03da17dc11480f90149046605780e30fa2052c2f287d5043a020c040858d02321bfa0a5c46b0a72141c275856f03a607040ec40af815e04e610187a88233168413682530f5102be08c80af0fa213043d883f10f7a0e4450087b4823302bc3e884bd0f9a04640418081027200cc326864b12ce197433a86e7029504e605787d1097a1f34041807f027205940c1864d0c96259c32e86750dce020c040814b8f46178c2f8826d15a629142e48018827302bc3e884c10f62)))) (q (q (ReplayFast.packedGroup 6 0x286419d875d04f201ea016c4630b062684027802c80f3170411781930ca101de032887d0802171c1c380b517ae20b2035c9b30ffd01761ff8108805b179448e402b805a00ac416403583aa29bc0b082d513dd00ae1fb85ab10f2054c015871b102d00ae032887d04a60174103858d0de6241c2d58879030e0fdc2ac80350056311405a815300d20ca41d2819f161e0e1c43b82c1024101a61dc80ce80bb0fec43d404380d6010a01ac06510fa20b410383b500ba21ec2c686fb0dfe23d42d087ff006a00b202ec02b057900d60ea806510fa0fdc416820700560c7c136813d0b82116c27981c680570fec015802d924a21fa015c06510fa00ac43b840110f6149c141882c805702540ab86f30b5621e42d7884100d211ac1fa83f90056218c0768457105a0c7c0b380cf0fc900ae01585f3084600b443f402b884621fc02e882d045600ac03c8035038601da01ac42310fe094c210802b00d2100404686f3120e1edc01a819901bd0236032891910f901e6034840100ca21f4122813b02f601e40e481c507f6249443f8441105a081c4b580358f6e00d406f887708d6161c4df808c82f704ec11a826080d31474034887f046a150c2a5887910f6019443e82d710ea13d44a587fe80d301a4076830880d3019443e80690ba621fc28e840102ae1bcc48387b71059055e032858d10f9054605d8138825f09440ae40ef82a207c2071c065127d001e00382471059001e05486ff0b42001c52c87fe818f2b3c429400790f608ac00340a980ca299443e4007800e21cc2f980ed0491001e42080a900ca21f4109836f0b1a019443e88410472084c2ac86f50de61bfc4a181870b4226040f18965105a091c5098999000e09a451a817b025e024406381d70ca618d2054c06510fa08e44168247040e218c4b486f50de61bfc4a181870b422604509826902f61ffa04ac06510fa01a610e87fe80c70bd42db404386ca0d9c14a80a900bd00fe00f80251059004600f882d002200962d88834802714940ae40118fee0e3c0088839002620c423280250a761414275893b043620a4021883300c6161441582a7007e1f741e2803b0bda2c4437d868d05ba0d1c0d7403f80c6161441580131062009429d84650a0a13ac10d80431066004441c893b1052007c41683b9105e00fc45e4063802620c4012853b08ca1414275821b008620cc0088839127620a4031882b00d20694417803f0f7d01a62f685db08aa06ba031c01301de20c2021c58302ad009600988310a16004c418820b1052004441c8465071e00941dc83a50fba1f64415858f0df61a34021883309a20a9c2458285154d010e232801f0022160c2a280ab09d6086c4f3821505321d72012c013106220dc1058829002220e4232838f105e0d4c01283ab0fba1f642c986fb0d1a29c41428214804b004441c882f10520694012803f8c821bf41064025803e20ac4168011107228844bb829d0b06151415089e68027007c416838f002220e43958955106e22b42c686f50df61bcc37e86ff127a23d4495865d0b42004c1de83b5074e1f74114882f105606940a3897f017a050c4f4844f07ba170427981e71372203c0df8b0d0301004e008883912aa20dc456858d0de624ac37e8477003e20b441484d3002620cc01284f306f220bc45e882b031e0eac3ee4025802220e4456858d0df623d40ea89a3082a20ba009c01f0b06151423582e30436018a008c011015e20ea008c5c500220cbc4164011802220cc07188370a4e004c41887f707de008401283bb00d2203c57e84f31221009607188371216004c008827f012a0612009c011106609fc02187f70fba038c4858837105e00fc4148225003e20b4170882b012a0094009403f9216038c01f4225921620bc071883710520d4c13f87dd073e1fdc01d8011106620ec29380210e7e0c94153882a830b156413f81848023242c13f802f04fa13043a683bb0b46089441d80110b5e209a13ec0e3106e1fdc156882f04fe1f74017882904fa17fc62142ad89720bb2143c28708f509fe15685e304fd0ab63d180208543086c275428f82620d9a13fc32f0682019213ec353031e1bb44f74085877a0212027c4b7009d09d60b9824f03e1049e134812704dd09c605d81c083bb111c137811303b909ae2a581ba8163100c058426386a20f7c47f425f874e2a3a12ec30309d909360ae80b50282041a121c01f08d6151425684ab056e0acc046821b83861d520dbc21b110d03062c586fd0cba1bec4b181b701660a34060867c842f0aec17e4201912a228c54088a683670e3c2c488af0ec608041c982170366220210bc201072616243b5875f14760e3c0ed809d156a085a084c3fd0ca20fbc08488d0810b0a5c042893a842f2bd443941db842e076a100c5890ec622bc1c7820112b61d7a100c82b040206cc43387fd02c207f64e4858c83b705844ae41b3852e1dcc04289130921062e0e689c280cb00840528065121621ca032c0190ffe1624032818b10ee2e34416418b947e038c01087a3031619442dc81930a8e076c0d9418b8b120194121882d0ffe21d439d8a3f0022205c18f816103fa07541b6823f0b8213cc23e86bd0d8e24f448381870b421b942968b250315025655e80951411090e010802f0e19089e62d87be812b025418241378b5e0062086c40f13a5039608686d90a05) (q (ReplayFast.packedGroup 6 0x206c04d80150b1a1bfc2d086fd0cba1bcc49586f5127a2074393819b07262884154802d024a04ac471402d8a5614a40e681390cfe023423d84ff0ab600b20ccc813003e16d440880831032011c04d80150b1a1bcc49580510331069600f809b002a1634379892b0106206402888150b0a061c2f0824503e6203a0cfc01f0b6a2044409819b808e066640a81958b0a08ec1d380ed91ae0884518802a817b04e405cc1ed1345026604d838d11d625b420088130fb6051c1e640838bce03b4023c03d003d006600f80190c7200f62d8881e8033006416b881880430d4c1ce89c30ac2159c0e78047054a00e4204814b0c2601b40108147062200f2036c45108220f840ec404786a6159c0e781a713860e7416e82d9062227d41e68451081210141f0806080730d4c2278a670041006600f80391026207404d882111560e742c986f3125622f440a85850df623d400c870d0c2100e6036809b10421fd401c88ab103a29fc02389c080db065404d8821088622ac1c785930dfe168437e865d0de624ac37d864b103a1c9c00f87f503aa0e9c40a8083144206e420982a9077a1f6c0a3892d0e3a02f40a180b9089e0c2c0fc809900da074a0cac09b052e22ac2c68821103a1bec47a86c3032a0d1c173829d0d7e04b440f41958fea20844e1812d0c21063e1e38302800f0f64003418b87aa001a0c2c3d7000d03ee07d800682f70fbc0034167883e001a0b1c41b000d058617f800680b7044402d4157822231220a7c391044d01c623f807081eb1dec07a407580ea2dfa0a4ca8b01b104f62c18242827711c410b4137921a03e2080c3fd020101d603a805c82672e9c075413196c2013a093c1ef01f1005600a814e824300540d6406f802a01ba08fc0150291046e00a8b9a823300545774111802a1e1a087c0150ec5040e00a880a81fb005444440f9802a1d4a07bc0150bed03ae00a88a081c7005441c40d7802a2292057c01510bd02a600a83c4814b0054437409b802a208a04bc0150fe1021600a84d080bb005444d4055802a224a01bc88118521142017c191006d009e29a81190dc1008e00a893e802f008c45387f301b2005c44a8027104a00bc04e81db101900be01188a70fe62adc125802e808b2cb406c402f8fe62adc32883ab156a289c017827b05d20e62017c7f3156e0174513828507fa008c4538027002e2fa414d88ed17262272013ca070c5a27c200bc0170756015400a8511010a0fec1d58ab7144e0a4c02e8be9013603f408f8044804700543f980d90ab2009c5a78023112a00bc0374055815a244c2e0836301f100be0f583f70261009e00a80eb00dd008e00a84770ab21fcc01183f700dd008e1d580d9156e0d94056828502a60802005c00b10b9007e00f8022804305140ca4015802a009c0578136802b008402a8015005e0bca02fc86713a6215a02ac05503261944017857b00aa13842e04055802a289401780550f16025c11b405580be0154193831909d9015600a805f0236015202fc02f06ce0dac1dd870d1831015600a8a3100bd00560178015045a04cc3c580550206025c07b870d0152035c052823307fa1c6412e40d786ce0dac1dd8c1880ab00bc46b4019902601543fa4015814a005400385ad003102a61a28982802b005400f831480f726cc3fd406583b207ec1378c39047e00ca027c0271099010e0b0821080571944021400780ca21f4015887301c6205c10980a90dea008c1cc8007071e0e741d088530fca1e8c2fb8223010a21d403d89e2800f008c1cc80e3102e001c420804f10ea035c0c98651153d035e01183990a16119427784eb067e09e4096404f81c6205c027807b00ca008c01585f701c6205c05486f5127a27ac23e404f809e214c01183990a0e17041ee80d7021e008c015887300ca21f41d383bd147a27a43f2410f81c6205c032887d042607f206bc0e3102e01ee0b087fe80ef084c591406b848204a40f185c7157d013e011887f0b560e64071881701521bfc2d086fd0cba019443e802b10e6084c39d87a30bee1564283806b0516170432880770342013a03bc06510fa038c03d881680d7008c015806507321cec43e887301c6205c05486f5127a1bec346887f0b561e8c2fb85590dfe168437e865d0de6061c109848108f6058c0278313069a003430a844905b21f94431829d075601da027c04d0a0204a40a286d904ae095406b8066804704840118875009e038c40b80a90dea24f403540c78616112c07381110482078a027c73b00ca21f40718817042602a437a8943004621d42e280070c461ffc0b0841903b6078408781ec805b1124164831301cd008e2e280e3102e001c420802d09aa18e428586230c5621ec011804f10ed008e28584650ffe038c40b80a90dfe168437d86c311ea1bd44a1806510fa00ac43980071082084c39d80230b82031c12080e706a2270c28e83f50ca1031e0ea8c3304de049c0a28181031500b643c802d10ee1ffc063812192aa21ea063c0e3102e02a437d86c3168a20b2016c879005a21ec41687ff01c6205c05486ff0b421bec47a86f51286019443e8213005621cc39d802303aa261406384d70a4a27bc4ed8180818f038c40b80a90df623d4015887300aa031a084c3530095037e0838356812b2fa44b6408d81660a3203dc4190ffd013e23185830a8a02ac2a384eb0336) (ReplayFast.packedGroup 6 0x22ac043817b00d210040e580f30b561d2c42d888f0266083437a86fd0dfe250c32e85a100ee01ac0708c13015a2ada070c44b061605c2054c0ad06cd01a6034818503160eac5518ac306d5021e01180070152038441280d901d2213c44a888b10e225a411c86f50086021a070c5ad015209240bd856b00b102a602c8007004602a40bd865101c2046c41280d91116218443889690de624ac45e83cf11390386054817b160e046c054c0590ad6038445185b1015102b6056808a81c316b4054c007011603ec070836b06ca02b40544059800e01bc02c811b8b5a05ea02cc13d000f2494003400f81960362003c00f000e0ee41fb8367015a0692007c00f000e036402c80ca817b16bc027409b958614bc277400f801e01640034069958a062a02cc3f700d1003e00383b907ee0a3c00383b9004600541fb858d0dea24f40078ae30291003e00383b907ee0d9414285ab111e066c23d400787ee2b840078023002a001c07180d900b202f405240598136025c1da83f709ce197c4a185ab01d62b4404e80590246078a003c00f076a008c00a83f7000e07ac0b1809d023601642d681988237008c12f8abb050a00542d68200800f046c00783b500460fdc59b86f3030e001c0d1805906cd001e59b86f30b5a001a02ccaa302a6230402c802a800f061c08d800f076a0fdc0118ad11546001c0c2816102ce00145e881b08237003c1da8023033a0fdc1b28ad1006b2a8c070400f87ee2b84011800f0236036401a80bd8b5a058a01ac0230136038c04b83f7014a07fc32f85ad128616ac0758a9f0046026c1fb81530f4604940d3804f013a08e405e400f87ee047c0df8a9f166e1bd437d893d11ea192c01180150b8213cc00785ad112a21844538035101906664128199109d06fe08f819d8b5a2c1a08fc3f7033a2a7c0ce8023002a058c08f85930de6061c1fb85bf02a604940d8c21f0345049609280fb1586114c0c2419d833a008c0b1811f002a0fdc2df85c1122606c407d85930de6061c5a081a2836306140708452833b008c0b183f70b7e06742e0416387ee07ac0b18aa3030906760ce831b10e106760ce851b03620cb459b86f3030e06fc40f87ed106a228c05f8b9717ad06fe2d58b948377007c201872f1096011c41e41af8692101422741a38fe620ec4278c0910e105d63f6817510d5038600386db0309022e2df81a30b8101ce0d68448803b02d44f9400d8222164c37e8937003a19742038409080a01cc3f9883b113a051c00680db01c202dc168808b142d06b6201840710e1060e42b889118520f32025c183110a215444388830d7e0b3402541ab92c622520d3c5e701b20fdc2d68ad106d6115c561818a801308ec0048221037627945fe41a58a2608f20d1c51301ed067e29488fc833b06745518007030a0c5c229419d86ce0dac22b83170315066e1fb8992833308e4465412f88120572030c24f025d002e00f81110306164c37a893d001601841ac400b90ae002c23d4183910a2204540888680c3018444b888d09ea0f6a030c1110b261bec346835305b20b7c37e8937003a1bfc2d0865d11ea0084152851f01a614ac01c8c1302be117423d840908220f840d180608103146c040417f8b6203aa0b9c435037608ec1d3818d04d62db401541598b5a05620b8c3e3022e1aaa0acc17b0b8a04f607b85be826b05c424d849902e6077a095c20d12022692092c0fb000d00ee01d82090305048e11c804e822b032c06c810b81d616c400f40ff87e6040a065c5ab01d503260bd85c0817b026c00a81e2817311bc1d64033828a04fc019409192861d14081408d982613d4041c7ef028e221a01ec21b0431006600c80831031006600c849501361c9c00f84431156023440980b9103600f425f858d10421fd437a86fb0de61bf449e88f50c9624ac32e80cb017a20540d98a21053a16c440f846b0a8a08640b281d1162e0564048837308f613cc15040919442024416489ef138607b41998380812328840dc834b06a20abc342817f020e0244049814507c2042c08a40bd80320234409803d013622ac2c686f3030e0ae4407800f0762032405e82ce819700640468813007a026c455858d0de6061c20082e50572203c00783b101920e1c05ec0b5019607d44d583c0807b007c00c808d102604f401e40b9803202341404099873a0d4c1648098811b007c046803c8133081429189a4802713e427b8145026a041c009408d811a0b9400c846b13ed023631c809b1156208400c846b0e4e011c4fb8814808f0e742c986fd0cba06741ee83530592007c53386f312561bec47a8a21132603fa01cc353073a0f3401c82c9027e02f200cc0831032011c31c88210032206c04d80150b1a1bf432e86f3030e1bec34688f5103a1c9c00f808d00420e741a9851d0a52026405a81a5101e10040e08039059202e204cc0470c72208400c881b013600542c686f31256007c0418819103a023445e88150b0a1c9c37d868d11ea1bf432e80210a5614a41a9839d0596026414e834f05ba048c20083c913e60eac0d5412386a60e741e68039059204fc4d184ff00c102360cc808d003e020c40c809b002a1634379892b0df61b0c40e8727124e12640cf84030726048c407408d9026007c2da881101062064023808d032a0b92046c813003e16d440880831032011c31c88210032))) (q (ReplayFast.packedGroup 6 0xe1a98585003e100420484050006178428e812b0ace023403640038b0a0914110819717ad00060068023000e000402a801500220e3c087800300ba042c3d1822301c600bc32f8079048a03fa017c02301e60062001c00d0002000a008c0070002048400680a501fa00bc00f800300ba042c01a80e30d3a104c3d180f903d20bec1228011012d00d6003800d005e0004052800300aa017409080e3004600644aa80d7127a2c3400380fd003e03e401a84dd09461a9434f852b0a52199c3598759009205741ef83e1020d00d6011801912aa035c49e8b0d01fa03e400f82ab006a025c1de80f2806b02244de80bf07be0f8435280e70cce0702001c61b02150006017800d12aa008c00c801f000e22ac0d9858f0dea1bec37986fd0dfe24f44a186c3030e19742d08001006a000c433886d161a258430d886910561cdc13a804907ba006c3f183bd019d006e02481470036113c24c855d03b901262258449014e0d44019401b828e050c22780c703020cac1384003800e008c006802f1156000401a81b30b1e1bcc49581870dea250c00f85b112a20124001888d111e20c43d183750552104c17d80c50fd20914008c3bd044601e2001c04d001a01240118007036622ac2c786f500061bcc4958001003200bc01a80530046001c455858f0de624ac006801f06ea0aa420986f5128625442d880510dfa197449b81870df61b0c321893d059608ac00c85c500862c340168011023a278c0ad80c109fa07b408b801b0d2605a406e809301ea018c1ee80ce80a701d41de811d1009013600680490046001c0d988ab0b1e1bd44a18951003e16c40018019005e000401a86f3125601441ba86fd0cba061c37d86c3127a0b2c44b82a9005a0092024c00d003e16c400381b3004622ac2c786f31256000400c802f0dea186c41a888f16fa0ef408e88068007001c0d980231156163c379892b001a007c0008019005e00d437a8943059625543a788910b6201dc44f861b1132104c04387ef077a04744044001800e06cc01188ab0b1e1bec361802f001a255400c801f036e00d42018409080a219c2d883c910d6186c4348001032220aa000c58f0dea24f458687370dfe168437e865d0df61b0c165813902ba052c33e8687009226c423d815b04e6126450b851d02ca080c0018001051201c4019824102f21142001c73705960a340018263011e1f8c23883bd07ea00aa024c6ff0b421bf432e81ed09fa00a409481450482015c593403595ea007a017c00d12aa008c00c801f000e046401780f9015e015407e80a501ae048401a805d0b62186c075403586a622f4153810d029e1a7425183df127a14ac2948b0d006500be0248023000e22ac00689550b1a1bd44a18951003e2bd4017885710ce011c448402f8092008c00388ab001a25542c686f51286254400f8af50b621bf432e86fb0d1a23d408c801900ee00bc428886d10d6299c30383cd07c204fc083861b10d20734010402f8b1a1bd44a180770dfa1974379892b030e1bec361893d0232255400f8a2100a2010c01a804710b6186c42c82a9105200b63ac80c3005a00ba01ac85d053e299c1518107009a20dc03080ef006901260118007115600344aa858d0dea250c4a8801f15ea16c437e865d0df61a3447a893d023200640db83c90806102402f885110d601dc1a98451028a186c4348021039a041c022c4fd1339010e0a283e1016100d63ac8188801b003401a8023000e2d8a01ac023006a003402780070c7900d62d68069001b0034003804901b201bc4458043002e00d402283dd0ca227a420085b100a6228a022c04901b2001c4458043002e0e840068abb0b820a1427981aa806b02b401a40438046001c0248895008a1bf432e89370de624ac37a8943127a01bc2ac888b01b2209400681b3008616c403988a2810f1bf432e814701ee050c06f844e80e706b443880d914421d5c1658b5b077a033c03b83dd016201cc0a2832b01be02cc186847a808721c406c80070366222c3ab8023104a05ec02180870fe620ec0a380bf00ee05040704035874e008c0bd808700690126003804900ff16b405640498092032a029c19300a601fc1184053832604041fa88bf0af211c415a818e809316b40068007004605ec056808700920e9c01acabb006a0d9a024c007001a02b4021804900a5021e1de80a88093008c00388ab0366163c379892b030e241c2d5886b106a2e5c1ba875904b2172c0ac80490662019c2994053810e05ec0118053077a033c0e54087800e2bca021c17b0802061407d808a801b008c0068087104a03644278895008a1bd44a180431301021e2d6800d017a0034034c17b049215ac10f400d810e008c003806901722094074801702260032013c40108120e3414e8499037a009a006c8a301b2222c1d08861028e034437e865d035e1bcc0c386f5128601bc2ac88950eae20ec03b8a01113a09d407b800d01ab031c0a881c0801b0e8406886f5127a0354204815d0cf2041c28080a107c20a1c00641138b6201a207bc3df179103ce08e8102817316b4034406b8b0e2d741c482bf01722fa2034c0870046001c0bd8069080202b403588a3104a03643ab80e9002e225444583a101a227a40a386f50dfa24f432e84fb01c22afc08988ca80d7001c056806b019502b60bd87a30ad603da035c023000e) (q (ReplayFast.packedGroup 6 0x264aa8585001100360058001000a000c1d78023000e22ac2dc825f0366164437e8937052e007c547836b077a027401f85b102e9002e000800512aa000c5678007110e220c3bf880114ea20ba001c001000a0034002801f002a000401180071156001400c8011001600941ce85910b8219440d083dd12aa1bec47a86f312561bf432e8017030e1a3400f801b0b0a004c00181270042181c28e851f0802178441a815f048a0eac00e8c44800725540014013873a164437e865d0de6061c37d88f5003e1d1c44c889706a6181c0aa80a708a2100420487eb00260eac07889f31066099c05a8c4480370e7400d873710d221b443584f700520082012c01f002a0ebc28c85b909e625541ce85910de624ac00b801b0b0a233c012836b14d62a8c5d64025890e27da00dc86910da04244354017803e100c45e8747008e2262008c00500fa0002005c0050002002c006c465075e2a7c32883f50b9a1c32005c00700460004455800500fa25542c686fb0d861c7a002c0050046001c00585ad16c5001600080590a22083c005800d00b215640028023000e22ac008801b0b1a1bec37986fd0d86061c49b865d004a1d5c430889d002e0e740a381af004e20ec13a802b005a094405d8c44805b019c0a681348057027c05b80da804f16c400540258b5a002a00dc1b30b221bcc495801b0b5a218445e8870803716b444e40118016001c57a400d804607dc005c00100b214440644005800205b402c4001801a255400280d7000a008c00680190002013c00586710472038c39e81028017008c0068019000a0004027809100a900160008005004a22340bb88311542200a002c0010046009400388ab001a006400f800b0b0a00443c5858d0dea1bec37986fd127a250c36181870cba1ccc03b8af5127a18e400f85b5104e211c4258275000a20f4098801a800b007c08083a70476009c0c7802b0a1e05cc0c689f3019a0012013c58511ad006e1a98045033e006a005c0010046009400388ab001a006400f81b30b1e04dc37a86fb0de61bf449e86c30cba004431c8af5004e16d44958187003e20fc41381bb108e100c51081b90596002a013c5b510950096008861b00190046000824880170aa4016400386b2007a000c00d0002161400183a7047603b40054003801a00042c280250f46235c30d80030756088c00880270caa09dc2198be913e5009e1d58585012a27ec13588b8803700cc228844f07c2006a008c3ab0b0a235c53580310ca204ec1108a30800700344aa80250c36000c02e800701fa035c057835301f2008c00c801f0222025c0a380e3004e1af436286c711ca19742d0819f02aa004422783df08120192013c0e300aa017401384f3005e1acc4b3810302de075401d402f82aa0f742e0402793c2040a012c003015e00344aa80d7000e03f402a8023003203ac08281028037041c0974003801a00040018195001704042c2895500120202001c0070002003400f80030016044400d85b10265000e00689550046001c455858d0dea24f400187330dfe168437e865d0df61a3447a80010032007c42b8881111a224401080d3003600bc418401187c22c6a005c0030046001c4558001001a255400c801f0016006c008801480370eac2c287a311ae088c067865107fa064c518809b044204ec01840118b1a1bd449e87330dfe168437e865d0df61b0c34688f500220d64586804506a600d4010819f0a56147c01c8033106a1024012845080230d0c025400b801a255401180071156163437a893d00061ccc37f85a10dfa197437981870df61b0c4a180010032007c00584d50022215442e88290fc22164586814701ee064400d8409080a01941f0824101420f2c30f40118b1a1bd449e87330dfa197437d86c30d1a23d42c2801f0b8a004457a802710661f74010819f02aa14ac1e48038804f0d4c2c686f5127a2c3437e865d0df61b0c47a8027033e0644022803900660f2422840278b1a1bfc2d086fd0cba016c3f58409080a051c0aa8c3904c60f8420540118b1a1bf432e89370de6061c37d86c30dea250c49e8887106e020c3f7889904ea06bc07b88e701aa102412680268017003400f80150046003400c8007115625542c686f51286007c49e80030e6601dc00586ff0b421bf432e86fb0d1a23d449780010b0a0a2c1ac8af5002210042048405006a008428e851f0bc20914094852b0f9100d62d888968007008c00388ab001a25542c686ff0b421bf432e86f3030e1bec34686f51286000400c801f000620c442b888111220d4c1ce802f075601ac2008607079a299c1ee836706ca027414281e511960b7c0d4826513ea05f44e2402f90ae22041ce889106a61d0c6148183006e06bc20483df004b0f8403240038046001c4558001001a000c1c781110082096c4bd80250446151a012c9550b1a1bd449e8019026600941ce807b10b9009605188868007003430d8023001a006409b8007115625542c686fd0cba1bd44a18001003e000c1d5806b008210040da8077004a215442e885b00922a041ee828514d500962c686f5128601dc37e865d0df61a3449e835901460d4c30383cd14ce0f7455b8a6b013a0a140ed816a8007007c00180158b62216a001c01f026e0d642c686fd0cba1bcc0c386fb11ea1bd449e892f008a2bd40088003004900460ab84f50131) (ReplayFast.packedGroup 3 0x2000c0028297025a0452002c001000a002c23289f70006001c000800513b2035c005800900ba02bc00f80fd014a04341ee8a9e8013142c004400b800a007c001817e800b001c002800300fe0362002c00f000700040028297025a000a002c0050002000c0058639010a2972005c0010006142c0028009852211942a284eb01562b6c01e4003849200040018297025a00340058001000a25540018acf0046007c00388ab08ee17041ee8651034200240d985910df61b0c01a801110d630345d440118b221bf432e86f312561bec47a8403008630d4209844906b20d442d8874b100e1f24072852b1371))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2026607 : (runProg 6 (evenMask 217) (s2026607,get4 s2026607 0) p2026607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h52 h59 h61 h64 h82 h84 h89 h91 h94 h96 h105 h106 h122 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2026607 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4040 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1379,Z2382,Z3321⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4140,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u65 Z1685 65),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3641⟩,⟨Z622,Z1895,(R Z2777 u62 62),Z3865⟩,⟨(R Z975 u52 52),Z2206,(R u121 Z3028 121),Z3963⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4059,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1395,Z2413,Z3378⟩,⟨⟨Z433,Z4159,Z433,Z433⟩,Z1749,(R (R Z2620 u49 49) u59 59),Z3721⟩,⟨(R u70 Z677 70),(R u70 Z1947 70),Z2808,Z3904⟩,⟨Z1057,Z2242,Z3098,(R Z3981 u84 84)⟩⟩,⟨⟨⟨Z164,Z4081,Z164,Z164⟩,(R u32 Z1493 32),Z2434,Z3452⟩,⟨Z487,Z1789,Z2681,Z3778⟩,⟨(R u32 Z751 32),(R u71 Z2002 71),Z2837,Z3924⟩,⟨(R u71 Z1139 71),Z2266,(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126),Z4001⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4112,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1585 u91 91) u96 96),Z2487,Z3575⟩,⟨Z553,Z1827,Z2733,Z3825⟩,⟨Z860,(R u106 Z2158 106),(R (R Z2880 u52 52) u64 64),Z3943⟩,⟨(R (R Z1291 u25 25) u58 58),Z2333,(R Z3263 u125 125),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4044 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1383,Z2386,Z3335⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4144,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1699,Z2579,Z3652⟩,⟨(R Z631 u69 69),(R u6 Z1918 6),Z2783,Z3870⟩,⟨(R Z1025 u5 5),(R Z2219 u105 105),Z3052,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4065 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),Z2418,Z3385⟩,⟨⟨(R u106 Z454 106),Z4166,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1760,Z2639,Z3735⟩,⟨(R u7 Z695 7),Z1958,Z2812,Z3908⟩,⟨(R u6 Z1074 6),(R u106 Z2252 106),(R Z3102 u122 122),(R Z3985 u91 91)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4085,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u32 Z1536 32),(R Z2456 u64 64),Z3510⟩,⟨Z504,Z1798,Z2690,Z3784⟩,⟨Z778,Z2016,Z2846,Z3928⟩,⟨(R u71 Z1153 71),(R u61 Z2279 61),Z3231,Z4005⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4126,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R u32 Z1609 32) u64 64),(R u121 Z2523 121),Z3599⟩,⟨Z574,Z1848,(R Z2747 u125 125),Z3829⟩,⟨Z902,(R (R u106 (R Z2167 u105 105) 106) u122 122),(R (R Z2885 u52 52) u64 64),Z3947⟩,⟨(R (R (R Z1318 u89 89) u94 94) u122 122),(R u126 Z2358 126),Z3295,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4049,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1387 32),Z2390,Z3351⟩,⟨⟨(R u1 Z370 1),Z4149,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u106 Z1724 106),(R (R Z2592 u82 82) u122 122),Z3660⟩,⟨(R u6 Z651 6),(R u6 Z1924 6),(R u126 Z2790 126),Z3883⟩,⟨Z1037,Z2228,(R (R (R Z3076 u52 52) u58 58) u59 59),Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4070 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),Z2424,Z3415⟩,⟨(R u106 Z466 106),Z1773,Z2644,Z3758⟩,⟨(R u71 Z723 71),(R u7 Z1977 7),Z2817,Z3912⟩,⟨(R u70 Z1093 70),Z2258,(R u61 (R u57 Z3122 57) 61),Z3991⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4103,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u32 Z1540 32),(R Z2461 u64 64),Z3525⟩,⟨(R Z525 u91 91),Z1806,(R Z2698 u84 84),Z3791⟩,⟨(R u1 Z795 1),Z2025,Z2855,Z3932⟩,⟨(R u32 Z1174 32),Z2306,Z3244,Z4009⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4131,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1640,(R u121 Z2531 121),Z3615⟩,⟨Z579,Z1852,(R Z2752 u125 125),Z3854⟩,⟨Z913,Z2179,Z2908,Z3951⟩,⟨(R (R Z1344 u25 25) u59 59),(R u106 Z2362 106),(R u126 Z3302 126),Z4029⟩⟩⟩,⟨⟨⟨⟨Z35,Z4055,Z35,Z35⟩,Z1391,Z2399,Z3372⟩,⟨⟨(R u65 Z405 65),Z4154,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u106 Z1736 106),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3696⟩,⟨(R u70 Z664 70),(R u70 Z1940 70),(R u126 Z2797 126),Z3900⟩,⟨Z1045,Z2232,Z3087,Z3977⟩⟩,⟨⟨⟨Z141,(R Z4074 u91 91),Z141,Z141⟩,(R u32 Z1482 32),Z2430,Z3433⟩,⟨Z478,Z1780,Z2675,Z3763⟩,⟨(R u71 Z730 71),(R u71 Z1993 71),Z2833,Z3920⟩,⟨(R u7 Z1118 7),(R u106 Z2262 106),(R u126 Z3198 126),Z3997⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4107,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1552,Z2482,Z3568⟩,⟨Z544,(R Z1820 u52 52),(R Z2723 u49 49),Z3816⟩,⟨Z849,Z2054,Z2859,Z3938⟩,⟨(R (R Z1210 u84 84) u96 96),(R (R Z2327 u105 105) u125 125),Z3257,(R Z4015 u84 84)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4135,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u65 Z1673 65),Z2560,Z3620⟩,⟨Z613,Z1886,Z2757,Z3861⟩,⟨(R (R Z949 u84 84) u91 91),(R (R Z2194 u41 41) u59 59),(R u121 Z2936 121),Z3959⟩,⟨Z1375,(R u126 Z2369 126),Z3317,(R Z4034 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4041 u84 84),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u32 Z1380 32),Z2383,Z3328⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4141,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1687 u105 105),Z2568,Z3642⟩,⟨Z625,(R Z1900 u69 69),(R Z2778 u62 62),Z3866⟩,⟨(R Z976 u52 52),Z2214,(R u121 Z3036 121),Z3964⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4060,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1417,Z2414,Z3380⟩,⟨⟨(R Z443 u42 42),Z4161,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1751,Z2621,Z3722⟩,⟨(R Z682 u94 94),(R u70 Z1949 70),Z2809,(R Z3905 u84 84)⟩,⟨(R u6 Z1069 6),Z2243,(R Z3099 u122 122),(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4082,(R Z188 u84 84),(R Z188 u84 84)⟩,(R Z1506 u62 62),Z2435,Z3456⟩,⟨Z490,Z1794,Z2684,Z3780⟩,⟨Z752,(R u71 Z2003 71),Z2841,Z3925⟩,⟨(R u71 Z1148 71),Z2269,(R u126 (R (R Z3210 u94 94) u122 122) 126),Z4002⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4123,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 Z1589 32),(R u121 Z2516 121),Z3577⟩,⟨Z565,Z1833,Z2736,Z3826⟩,⟨Z863,(R u106 Z2161 106),(R (R Z2881 u52 52) u64 64),Z3944⟩,⟨(R (R Z1292 u25 25) u58 58),(R (R Z2354 u42 42) u62 62),(R u126 Z3291 126),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4045 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1384,Z2387,Z3337⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4146,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1705,(R Z2588 u122 122),Z3654⟩,⟨(R u6 Z647 6),(R u6 Z1920 6),(R u126 Z2784 126),Z3875⟩,⟨Z1032,(R Z2220 u105 105),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),Z3968⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4067 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1428,Z2420,Z3388⟩,⟨(R u106 Z457 106),Z1763,Z2641,Z3746⟩,⟨(R u7 Z703 7),(R u7 Z1965 7),Z2813,(R Z3909 u91 91)⟩,⟨(R u6 Z1076 6),(R u106 Z2253 106),(R u61 (R u57 Z3116 57) 61),(R Z3986 u91 91)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4086,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1537 32),(R Z2458 u64 64),Z3512⟩,⟨Z507,Z1799,Z2694,Z3786⟩,⟨(R Z789 u96 96),Z2019,Z2847,Z3929⟩,⟨(R u71 Z1155 71),(R u61 Z2292 61),(R (R Z3236 u59 59) u64 64),Z4006⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4127,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R u32 Z1610 32) u64 64),(R u121 Z2525 121),Z3602⟩,⟨Z575,Z1849,(R Z2748 u125 125),Z3830⟩,⟨Z903,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2886,Z3948⟩,⟨(R (R (R Z1319 u82 82) u89 89) u122 122),Z2359,Z3296,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4051,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1388 32),Z2393,Z3353⟩,⟨⟨(R u1 Z379 1),Z4150,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u106 Z1727 106),(R (R Z2593 u82 82) u122 122),Z3661⟩,⟨(R u6 Z653 6),(R u6 Z1925 6),(R u126 Z2793 126),Z3884⟩,⟨Z1039,Z2229,(R (R (R Z3077 u52 52) u59 59) u64 64),Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4071 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1478 u94 94) u125 125),Z2425,Z3417⟩,⟨Z468,Z1775,Z2645,Z3760⟩,⟨(R u71 Z726 71),(R u7 Z1978 7),Z2829,Z3915⟩,⟨(R (R Z1105 u82 82) u94 94),Z2259,(R u61 (R u57 Z3123 57) 61),Z3992⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4104,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u32 Z1541 32),Z2464,Z3548⟩,⟨(R Z526 u91 91),Z1808,(R Z2699 u84 84),Z3792⟩,⟨(R u65 Z830 65),Z2028,Z2856,Z3933⟩,⟨(R u32 Z1178 32),Z2317,Z3245,Z4010⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4132,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u1 Z1644 1),(R u121 Z2532 121),Z3616⟩,⟨Z580,(R Z1874 u5 5),Z2753,Z3858⟩,⟨Z916,Z2188,Z2909,Z3952⟩,⟨(R (R Z1345 u25 25) u59 59),(R u126 Z2363 126),(R u126 Z3304 126),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4056,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u32 Z1392 32),Z2409,Z3373⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4155,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1742,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3716⟩,⟨(R u70 Z668 70),(R u70 Z1941 70),Z2802,Z3901⟩,⟨Z1048,Z2233,Z3095,Z3978⟩⟩,⟨⟨⟨Z161,(R Z4076 u91 91),Z161,Z161⟩,(R u32 Z1483 32),Z2431,Z3434⟩,⟨Z480,Z1783,Z2676,Z3764⟩,⟨(R u71 Z732 71),(R u71 Z1997 71),Z2834,Z3921⟩,⟨(R u7 Z1127 7),(R u106 Z2263 106),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z3998⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4108,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1575,Z2483,Z3570⟩,⟨Z550,(R Z1823 u52 52),Z2729,Z3817⟩,⟨Z854,Z2060,Z2862,Z3940⟩,⟨(R (R Z1214 u84 84) u96 96),(R (R Z2328 u105 105) u125 125),(R Z3258 u125 125),Z4016⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4136,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u65 Z1676 65),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3621⟩,⟨Z616,Z1889,Z2760,Z3862⟩,⟨Z952,(R Z2195 u59 59),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125),Z3960⟩,⟨(R u32 Z1376 32),(R u126 Z2371 126),Z3318,(R Z4036 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4042 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u32 Z1381 32),Z2384,Z3331⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4142,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1693,Z2570,Z3644⟩,⟨(R Z627 u69 69),(R Z1901 u69 69),Z2780,Z3867⟩,⟨(R Z977 u52 52),(R Z2217 u105 105),(R u121 Z3037 121),Z3965⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4062,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),Z2415,Z3382⟩,⟨⟨Z450,Z4162,Z450,Z450⟩,Z1752,Z2623,Z3724⟩,⟨(R u7 Z691 7),(R u70 Z1950 70),Z2810,(R Z3906 u84 84)⟩,⟨(R u6 Z1071 6),(R u106 Z2250 106),(R Z3100 u122 122),Z3983⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4083,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1534,Z2444,Z3508⟩,⟨Z493,Z1795,Z2685,Z3782⟩,⟨(R u32 Z755 32),(R u71 Z2004 71),Z2843,Z3926⟩,⟨(R u71 Z1150 71),Z2274,Z3211,Z4003⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4124,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u32 Z1590 32),(R u121 Z2519 121),Z3578⟩,⟨Z567,Z1839,Z2739,Z3827⟩,⟨Z898,(R (R u106 (R Z2164 u105 105) 106) u122 122),(R Z2882 u52 52),(R Z3945 u84 84)⟩,⟨(R (R Z1293 u25 25) u58 58),(R u106 Z2356 106),(R u126 Z3292 126),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4047 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1385,Z2388,Z3339⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4147,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1715 u42 42),(R (R Z2589 u82 82) u122 122),Z3656⟩,⟨(R u6 Z648 6),(R u6 Z1921 6),(R u126 Z2787 126),Z3880⟩,⟨Z1034,(R Z2222 u105 105),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4068 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1468,Z2421,Z3390⟩,⟨(R u106 Z460 106),Z1768,Z2642,Z3749⟩,⟨(R u71 Z714 71),(R u7 Z1968 7),Z2814,(R Z3910 u91 91)⟩,⟨(R u6 Z1077 6),Z2255,(R u61 (R u57 Z3117 57) 61),Z3987⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4087,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1538 32),(R Z2459 u64 64),Z3514⟩,⟨Z513,Z1800,(R Z2695 u84 84),Z3787⟩,⟨(R Z790 u96 96),Z2022,Z2849,Z3930⟩,⟨(R u71 Z1156 71),(R Z2298 u41 41),Z3242,Z4007⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4128,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R u32 Z1612 32) u64 64),(R u121 Z2528 121),Z3613⟩,⟨Z577,Z1850,(R Z2750 u125 125),Z3831⟩,⟨Z905,(R (R u106 Z2169 106) u122 122),Z2896,(R Z3949 u91 91)⟩,⟨(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),(R u106 Z2360 106),Z3298,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4053,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1389,Z2394,Z3355⟩,⟨⟨(R u65 Z396 65),Z4152,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u106 Z1730 106),Z2594,Z3689⟩,⟨Z656,(R u70 Z1935 70),(R u126 Z2794 126),Z3896⟩,⟨Z1041,Z2230,Z3084,Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4072 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),Z2427,Z3427⟩,⟨Z474,Z1777,Z2646,Z3761⟩,⟨(R u71 Z727 71),(R u71 Z1988 71),Z2830,Z3916⟩,⟨Z1110,(R u106 Z2260 106),(R u61 (R u57 Z3124 57) 61),Z3995⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4105,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u32 Z1543 32),Z2466,Z3563⟩,⟨Z527,Z1812,Z2700,Z3801⟩,⟨(R u65 Z837 65),Z2033,Z2857,Z3934⟩,⟨(R u32 Z1181 32),(R (R Z2323 u105 105) u125 125),Z3247,Z4013⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4133,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1661 u41 41) u49 49),Z2537,Z3617⟩,⟨Z610,(R Z1875 u5 5),Z2754,Z3859⟩,⟨Z937,(R (R Z2191 u41 41) u59 59),Z2910,Z3955⟩,⟨(R (R Z1346 u25 25) u59 59),(R u126 Z2365 126),Z3307,(R Z4032 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4057,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u32 Z1393 32),Z2411,Z3375⟩,⟨⟨Z421,Z4157,Z421,Z421⟩,Z1746,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3718⟩,⟨(R u70 Z670 70),(R u70 Z1944 70),Z2806,Z3902⟩,⟨(R Z1053 u69 69),Z2240,Z3096,Z3979⟩⟩,⟨⟨⟨Z162,Z4078,Z162,Z162⟩,(R u32 Z1484 32),Z2432,Z3437⟩,⟨Z481,Z1784,Z2678,Z3775⟩,⟨Z739,(R u71 Z1999 71),Z2835,Z3922⟩,⟨(R u7 Z1129 7),(R u106 Z2264 106),(R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126),Z3999⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4109,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1576,Z2485,Z3572⟩,⟨Z551,(R Z1824 u52 52),Z2730,Z3823⟩,⟨Z856,Z2061,Z2869,Z3941⟩,⟨Z1269,Z2329,(R Z3259 u125 125),(R Z4017 u91 91)⟩⟩,⟨⟨⟨Z315,Z4137,Z315,Z315⟩,(R u65 Z1679 65),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3632⟩,⟨Z618,Z1890,Z2765,Z3863⟩,⟨Z954,(R (R Z2196 u41 41) u59 59),(R u121 Z3026 121),Z3961⟩,⟨Z1377,(R u126 (R u106 Z2372 106) 126),Z3319,(R Z4038 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4043 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1382 32),Z2385,Z3333⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4143,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1696,Z2573,Z3645⟩,⟨(R Z628 u69 69),Z1905,(R u126 Z2781 126),Z3868⟩,⟨Z1004,(R Z2218 u105 105),(R u121 Z3039 121),Z3966⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4063 u91 91),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),Z2416,Z3384⟩,⟨⟨(R u106 Z451 106),Z4164,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1754,Z2626,Z3733⟩,⟨(R u7 Z694 7),(R u70 Z1951 70),Z2811,Z3907⟩,⟨(R u6 Z1073 6),(R u106 Z2251 106),(R Z3101 u122 122),Z3984⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4084,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u32 Z1535 32),Z2450,Z3509⟩,⟨Z496,Z1797,Z2687,Z3783⟩,⟨(R u32 Z758 32),Z2011,Z2845,Z3927⟩,⟨(R u71 Z1152 71),Z2276,(R u61 Z3227 61),Z4004⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4125,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 Z1595 32),(R u121 Z2522 121),Z3579⟩,⟨Z569,Z1847,Z2745,Z3828⟩,⟨Z900,(R (R u106 (R Z2166 u105 105) 106) u122 122),(R (R Z2884 u52 52) u64 64),(R Z3946 u84 84)⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2357,(R u126 Z3293 126),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4048 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1386 32),Z2389,Z3341⟩,⟨⟨Z368,Z4148,Z368,Z368⟩,(R u106 Z1721 106),(R (R Z2591 u82 82) u122 122),Z3658⟩,⟨(R u6 Z650 6),(R u6 Z1923 6),(R u126 Z2788 126),Z3881⟩,⟨Z1035,Z2223,(R (R (R Z3075 u58 58) u59 59) u64 64),Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4069 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),Z2422,Z3412⟩,⟨(R u106 Z463 106),Z1769,Z2643,Z3756⟩,⟨(R u71 Z720 71),(R u7 Z1976 7),Z2815,Z3911⟩,⟨(R u70 Z1086 70),Z2257,(R u61 (R u57 Z3118 57) 61),Z3988⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4089,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 Z1539 32),(R Z2460 u64 64),Z3515⟩,⟨(R Z521 u91 91),Z1803,(R Z2696 u84 84),Z3789⟩,⟨Z792,Z2023,Z2850,Z3931⟩,⟨(R u32 Z1172 32),Z2304,Z3243,Z4008⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4129,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R u32 Z1613 32) u64 64),(R u121 Z2529 121),Z3614⟩,⟨Z578,Z1851,(R Z2751 u125 125),Z3832⟩,⟨Z907,Z2170,Z2907,(R Z3950 u91 91)⟩,⟨Z1339,(R u126 (R u106 Z2361 106) 126),(R u126 Z3301 126),Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4054,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1390,Z2395,Z3359⟩,⟨⟨(R u65 Z399 65),Z4153,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u106 Z1733 106),Z2613,Z3690⟩,⟨(R u70 Z661 70),(R u70 Z1938 70),(R u126 Z2796 126),Z3897⟩,⟨Z1043,Z2231,Z3085,Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4073 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1480 u89 89) u125 125),Z2429,Z3432⟩,⟨Z477,Z1778,Z2674,Z3762⟩,⟨(R u71 Z729 71),(R u71 Z1991 71),Z2832,Z3919⟩,⟨(R u7 Z1116 7),(R u106 Z2261 106),(R (R u61 Z3129 61) u62 62),Z3996⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4106,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u32 Z1544 32),Z2467,Z3564⟩,⟨Z537,Z1814,(R u61 Z2702 61),Z3811⟩,⟨(R (R Z840 u82 82) u89 89),Z2034,Z2858,Z3937⟩,⟨Z1186,(R (R Z2325 u105 105) u125 125),Z3256,Z4014⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4134,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u65 Z1670 65),Z2541,Z3619⟩,⟨Z612,Z1880,Z2756,Z3860⟩,⟨(R (R Z945 u84 84) u91 91),(R (R Z2193 u41 41) u59 59),Z2911,Z3956⟩,⟨(R Z1347 u59 59),(R u126 (R u106 Z2367 106) 126),(R Z3315 u96 96),(R (R Z4033 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4058,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u32 Z1394 32),Z2412,Z3376⟩,⟨⟨Z424,Z4158,Z424,Z424⟩,Z1748,(R (R Z2619 u52 52) u59 59),Z3719⟩,⟨(R u70 Z674 70),(R u70 Z1946 70),Z2807,Z3903⟩,⟨(R Z1054 u69 69),Z2241,Z3097,Z3980⟩⟩,⟨⟨⟨Z163,Z4080,Z163,Z163⟩,(R u32 Z1492 32),Z2433,Z3439⟩,⟨Z484,Z1786,Z2679,Z3776⟩,⟨(R u32 Z749 32),(R u71 Z2000 71),Z2836,Z3923⟩,⟨(R u7 Z1130 7),(R u106 Z2265 106),(R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126),Z4000⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4110,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1581 u91 91) u96 96),Z2486,Z3574⟩,⟨Z552,(R Z1825 u52 52),Z2732,Z3824⟩,⟨Z858,(R u106 Z2156 106),Z2875,Z3942⟩,⟨Z1286,Z2331,(R Z3260 u125 125),Z4018⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4139,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u65 Z1682 65),(R (R Z2564 u49 49) u52 52),Z3633⟩,⟨Z619,Z1892,Z2766,Z3864⟩,⟨(R Z973 u52 52),Z2205,(R u121 Z3027 121),Z3962⟩,⟨Z1378,(R u126 (R u106 Z2374 106) 126),Z3320,(R Z4039 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2026607 ok2026607)
