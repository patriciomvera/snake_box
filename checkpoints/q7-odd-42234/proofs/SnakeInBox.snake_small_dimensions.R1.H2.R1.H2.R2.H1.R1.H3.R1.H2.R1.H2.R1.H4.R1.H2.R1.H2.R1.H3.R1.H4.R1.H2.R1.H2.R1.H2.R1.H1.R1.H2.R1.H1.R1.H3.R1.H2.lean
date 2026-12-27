import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2474025 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 7315365933) (lf 15301640209) (lf 7315365933) (lf 7315365933)) (lf 119311039013061) (lf 106993846205060452603936802)) (node (node (lf 139273) (lf 3440955) (lf 139273) (lf 139273)) (node (lf 11363464596172608782356) (lf 131954818023496) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449731147) (lf 1925227)) (node (node (lf 14832378013) (lf 3473761) (lf 14832378013) (lf 14832378013)) (lf 12685107357) (lf 120960776315028) (lf 7584211023)) (node (node (lf 1324083581899038754) (lf 139269) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 46734143692867) (lf 139103322218709) (lf 25233924152))) (node (node (node (lf 172037) (lf 3326223) (lf 172037) (lf 172037)) (node (lf 7449485359) (lf 116559507521576) (lf 7449485359) (lf 7449485359)) (lf 58829979607107) (lf 129757943210148)) (node (node (lf 99516339626131) (lf 3260741) (lf 99516339626131) (lf 99516339626131)) (node (lf 12752191671) (lf 136354072559706) (lf 12752191671) (lf 12752191671)) (lf 1712209) (lf 1941613)) (node (node (lf 15100813471) (lf 3506535) (lf 15100813471) (lf 15100813471)) (lf 12819325087) (lf 136354476007624) (lf 131407411994799)) (node (node (lf 26940786663461) (lf 14630469637) (lf 26940786663461) (lf 26940786663461)) (lf 117111747289283) (lf 794719) (lf 1794235))) (node (node (node (lf 368657) (lf 3522851) (lf 368657) (lf 368657)) (node (lf 16040583343) (lf 126455917625396) (lf 16040583343) (lf 16040583343)) (lf 1053962173398221003) (lf 131407143297191)) (node (node (lf 1261038684136964104) (lf 3457357) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 16711622837) (lf 138553901154406) (lf 16711622837) (lf 16711622837)) (lf 132506252353743) (lf 68726792429613)) (node (node (lf 11476983971) (lf 3408241) (lf 11476983971) (lf 11476983971)) (lf 12685090993) (lf 14698504347) (lf 1657386792527724592)) (node (node (lf 128104984289445) (lf 1105937) (lf 128104984289445) (lf 128104984289445)) (lf 5302198343) (lf 1585320401457348688) (lf 1153060608667254972))) (node (node (node (lf 918828892453732484) (lf 3260715) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3959857203) (lf 109963645616186) (lf 3959857203) (lf 3959857203)) (lf 14832738507) (lf 136905372803301)) (node (node (lf 2214830107) (lf 3424599) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051482) (lf 1744981) (lf 139104396091597)) (node (node (lf 125905692565667) (lf 3449251) (lf 125905692565667) (lf 125905692565667)) (lf 1597507) (lf 68725987057693) (lf 141303419314353)) (node (node (lf 96218878664867) (lf 11274616849) (lf 96218878664867) (lf 96218878664867)) (lf 40136939708425) (lf 123709622460577) (lf 17249018081)))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1204357) (lf 1204357)) (node (lf 12684992683) (lf 15704342545) (lf 12684992683) (lf 12684992683)) (lf 128107668971721) (lf 55531981545509)) (node (node (lf 1187977) (lf 3162431) (lf 1187977) (lf 1187977)) (node (lf 103916265447589) (lf 123159530176596) (lf 103916265447589) (lf 103916265447589)) (lf 100949364644900102929465414) (lf 59930565173291)) (node (node (lf 8117414157133615939732) (lf 3309923) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685058221) (lf 6376022087) (lf 61030076833839)) (node (node (lf 127004935774371) (lf 11274616837) (lf 127004935774371) (lf 127004935774371)) (lf 55531042021443) (lf 139103053717709) (lf 141303956054201))) (node (node (node (lf 1220741) (lf 3473689) (lf 1220741) (lf 1220741)) (node (lf 4228243495) (lf 126455112319016) (lf 4228243495) (lf 4228243495)) (lf 12175328519691929477186) (lf 1892455)) (node (node (lf 810733704834072708) (lf 3342663) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 128657893703776) (lf 1515577) (lf 1515577)) (lf 53331750395977) (lf 62129722712109)) (node (node (lf 2617548835) (lf 3457387) (lf 2617548835) (lf 2617548835)) (lf 105015911309471) (lf 51133398278171) (lf 1080995317645164718)) (node (node (lf 10920724719606218145828) (lf 15301640197) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 125907840344261) (lf 6376087631) (lf 208915598770268))) (node (node (node (lf 630789) (lf 3211559) (lf 630789) (lf 630789)) (node (lf 62125695672361) (lf 138550545711156) (lf 62125695672361) (lf 62125695672361)) (lf 5167996997) (lf 127558852591782)) (node (node (lf 155037179543579) (lf 3178833) (lf 155037179543579) (lf 155037179543579)) (node (lf 1531963) (lf 136355548954736) (lf 1531963) (lf 1531963)) (lf 132506252353737) (lf 132507057873125)) (node (node (lf 55528088969251) (lf 3506545) (lf 55528088969251) (lf 55528088969251)) (lf 17248526513) (lf 53332555817037) (lf 132507192107185)) (node (node (lf 8560081976655523119240) (lf 1491079) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6912860231) (lf 1585320401323032608) (lf 770110))) (node (node (node (lf 148439304618000) (lf 3211569) (lf 148439304618000) (lf 148439304618000)) (node (lf 1482805) (lf 125356808634426) (lf 1482805) (lf 1482805)) (lf 15906513101) (lf 136904835899561)) (node (node (lf 2214830101) (lf 3391835) (lf 2214830101) (lf 2214830101)) (lf 1548349) (lf 51132995510293) (lf 9298240007368016167116)) (node (node (lf 125906229469349) (lf 3187075) (lf 125906229469349) (lf 125906229469349)) (lf 6644342851) (lf 105181121531399715726983196) (lf 8892402629997261095088)) (node (node (lf 1053937981860438178) (lf 1490961) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12101424440460528091144) (lf 9445746397716005126304) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 3260685) (lf 1335431) (lf 1335431)) (node (lf 12684992677) (lf 16643981329) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443769480) (lf 1603336999258325028)) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 103366442524836) (lf 131955623329876) (lf 103366442524836) (lf 103366442524836)) (lf 16040730831) (lf 58830516477995)) (node (node (lf 12819095707) (lf 3424613) (lf 12819095707) (lf 12819095707)) (lf 16980091037) (lf 188022797254726) (lf 7449927727)) (node (node (lf 127005338427555) (lf 1490949) (lf 127005338427555) (lf 127005338427555)) (lf 55531042086981) (lf 9298167940976811344028) (lf 140754200232120))) (node (node (node (lf 1368199) (lf 3195163) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 138549740404776) (lf 11879702695) (lf 11879702695)) (lf 120410282221763) (lf 1612349146651181094)) (node (node (lf 270357) (lf 3457353) (lf 270357) (lf 270357)) (node (lf 8120639529) (lf 126459138850916) (lf 8120639529) (lf 8120639529)) (lf 101553310987325458780586000) (lf 68726792478797)) (node (node (lf 2886000675) (lf 3309933) (lf 2886000675) (lf 2886000675)) (lf 12819341473) (lf 12765570287955625000986) (lf 62129856946225)) (node (node (lf 10920724719606218129416) (lf 15704342533) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 8412634141899923931268) (lf 123160269373646) (lf 17249050861))) (node (node (node (lf 1286289) (lf 3408169) (lf 1286289) (lf 1286289)) (node (lf 11879702697) (lf 14631223386) (lf 11879702697) (lf 11879702697)) (lf 6241787981) (lf 128108608659657)) (node (node (lf 102814874558611) (lf 3375445) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487979) (lf 8855446076609906933904) (lf 139104127639781)) (node (node (lf 55528894308389) (lf 3424627) (lf 55528894308389) (lf 55528894308389)) (lf 17248493729) (lf 68725718605909) (lf 132507191877809)) (node (node (lf 1400875) (lf 14630838362) (lf 1400875) (lf 1400875)) (lf 127007486189767) (lf 123710025113761) (lf 141304224751857))) (node (node (node (lf 1302663) (lf 3375413) (lf 1302663) (lf 1302663)) (node (lf 33538661834789) (lf 136351925076026) (lf 33538661834789) (lf 33538661834789)) (lf 8707854109071898132676) (lf 132506789159081)) (node (node (lf 6241361941) (lf 3195229) (lf 6241361941) (lf 6241361941)) (lf 68723570860077) (lf 12544200348022960848916) (lf 9298226494919463764140)) (node (node (lf 8412526037914533249156) (lf 3416479) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 6644392003) (lf 123709890978005) (lf 811091)) (node (node (lf 3020251173) (lf 13422362641) (lf 3020251173) (lf 3020251173)) (lf 1477224663142137864) (lf 7181475939) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 3211535) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 98967321215016) (lf 1433647) (lf 1433647)) (lf 58829040083011) (lf 130307766132901)) (node (node (lf 5704491029) (lf 3457347) (lf 5704491029) (lf 5704491029)) (node (lf 846777897163456660) (lf 125358956118106) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966972615) (lf 13355938164155175485482)) (node (node (lf 1318945) (lf 3359079) (lf 1318945) (lf 1318945)) (lf 4228341807) (lf 136904298930377) (lf 132507192090799)) (node (node (lf 8486285992611741450374) (lf 13422362629) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 97926681115943859833552900) (lf 1826911) (lf 2072795))) (node (node (node (lf 9740205152083120300036) (lf 3244321) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12819226795) (lf 116560312827956) (lf 12819226795) (lf 12819226795)) (lf 129206509461699) (lf 13208364209366475784230)) (node (node (lf 466977) (lf 3195211) (lf 466977) (lf 466977)) (node (lf 12416639145) (lf 138553766936676) (lf 12416639145) (lf 12416639145)) (lf 123709085573325) (lf 62129722662957)) (node (node (lf 6644129827) (lf 3285391) (lf 6644129827) (lf 6644129827)) (lf 17248542905) (lf 14832853195) (lf 1657386792662171696)) (node (node (lf 128104447402149) (lf 16643981317) (lf 128104447402149) (lf 128104447402149)) (lf 1630279) (lf 1843297) (lf 16980484285))) (node (node (node (lf 1679493) (lf 3522857) (lf 1679493) (lf 1679493)) (node (lf 132503030833321) (lf 15704965226) (lf 132503030833321) (lf 132503030833321)) (lf 7315628109) (lf 132506789404841)) (node (node (lf 837756402579759250) (lf 3490133) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576115739) (lf 5704933443) (lf 139104127639725)) (node (node (lf 88255274414894044026257412) (lf 3252619) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1153025970829459616) (lf 53332555767885) (lf 141303419347153)) (node (node (lf 58827831861283) (lf 15704580202) (lf 58827831861283) (lf 58827831861283)) (lf 1035941177416278150) (lf 123709890961569) (lf 17249050865))) (node (node (node (lf 1695903) (lf 3506485) (lf 1695903) (lf 1695903)) (node (lf 31339638464533) (lf 123158724870216) (lf 31339638464533) (lf 31339638464533)) (lf 6376005711) (lf 8855486620552901755048)) (node (node (lf 12684861595) (lf 3318163) (lf 12684861595) (lf 12684861595)) (lf 11658617006051033448476) (lf 119311307415701) (lf 62129856929871)) (node (node (lf 25841275035683) (lf 3539325) (lf 25841275035683) (lf 25841275035683)) (lf 13624729795) (lf 121510733455565) (lf 2039929)) (node (node (lf 4094042157) (lf 14630469649) (lf 4094042157) (lf 4094042157)) (lf 119311039013063) (lf 6913024067) (lf 3350935))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (node (lf 90673421238059478307651620) (lf 15302008932) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128107132035269) (lf 1876069)) (node (node (lf 270353) (lf 3506491) (lf 270353) (lf 270353)) (node (lf 11363446580124630417428) (lf 136352864600136) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6375989319) (lf 61030211084387)) (node (node (lf 12684861589) (lf 3490145) (lf 12684861589) (lf 12684861589)) (lf 16980091067) (lf 118761551593620) (lf 7584210991)) (node (node (lf 1324114368224616482) (lf 1187845) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 55530236715075) (lf 123709890928797) (lf 25233924152))) (node (node (node (lf 303109) (lf 3227925) (lf 303109) (lf 303109)) (node (lf 3154468903) (lf 119858042454056) (lf 3154468903) (lf 3154468903)) (lf 12175256455500821782594) (lf 1062977070777794724)) (node (node (lf 117108525670547) (lf 3293509) (lf 117108525670547) (lf 117108525670547)) (node (lf 12349530278) (lf 138553095848026) (lf 12349530278) (lf 12349530278)) (lf 53331750412361) (lf 62129722712165)) (node (node (lf 15100813469) (lf 3359083) (lf 15100813469) (lf 15100813469)) (lf 12819292335) (lf 1794139) (lf 1080995317913796814)) (node (node (lf 22542605918217) (lf 14630821978) (lf 22542605918217) (lf 22542605918217)) (lf 125907840311491) (lf 6510338127) (lf 138554170359994))) (node (node (node (lf 630801) (lf 3178789) (lf 630801) (lf 630801)) (node (lf 8781505959783715651750) (lf 128654940913716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1053962173398212802) (lf 130857454854342)) (node (node (lf 1269787) (lf 3359055) (lf 1269787) (lf 1269787)) (node (lf 136901614280873) (lf 131957099724906) (lf 136901614280873) (lf 136901614280873)) (lf 123709085556937) (lf 110016824881924623630630956)) (node (node (lf 93469629776035) (lf 3441009) (lf 93469629776035) (lf 93469629776035)) (lf 12685090977) (lf 999920078253801626) (lf 132507192107241)) (node (node (lf 128105521225897) (lf 1187975) (lf 128105521225897) (lf 128105521225897)) (lf 56630151028807) (lf 1585320401457348640) (lf 7449862207))) (node (node (node (lf 385041) (lf 3309867) (lf 385041) (lf 385041)) (node (lf 3557187619) (lf 116560715481146) (lf 3557187619) (lf 3557187619)) (lf 15906480331) (lf 132506789388489)) (node (node (lf 1946378261) (lf 3473751) (lf 1946378261) (lf 1946378261)) (lf 11584825526706189451290) (lf 51132995625029) (lf 139104396091565)) (node (node (lf 125906229436579) (lf 3473785) (lf 125906229436579) (lf 125906229436579)) (lf 4765294659) (lf 68725718556749) (lf 132506789224625)) (node (node (lf 102816082665643) (lf 11275477032) (lf 102816082665643) (lf 102816082665643)) (lf 44535120453641) (lf 9445746397716005191888) (lf 17248952545)))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1335429) (lf 1335429)) (node (lf 11879686309) (lf 15704662122) (lf 11879686309) (lf 11879686309)) (lf 7969930299079227113608) (lf 59930162274341)) (node (node (lf 1319057) (lf 3211583) (lf 1319057) (lf 1319057)) (node (lf 103916265447573) (lf 125358553464916) (lf 103916265447573) (lf 103916265447573)) (lf 14027448523) (lf 59930564976683)) (node (node (lf 10805829787) (lf 3342691) (lf 10805829787) (lf 10805829787)) (lf 12685058205) (lf 778323) (lf 7449960527)) (node (node (lf 100617059377319) (lf 11275378728) (lf 100617059377319) (lf 100617059377319)) (lf 46734412161093) (lf 139103053717661) (lf 136904835801273))) (node (node (node (lf 1351813) (lf 3490073) (lf 1351813) (lf 1351813)) (node (lf 7449468967) (lf 128654135607336) (lf 7449468967) (lf 7449468967)) (lf 113813212455107) (lf 61029808365639)) (node (node (lf 954848892909928580) (lf 3375433) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825639465) (lf 131956428636256) (lf 3825639465) (lf 3825639465)) (lf 62127843418185) (lf 68726792478821)) (node (node (lf 2885984291) (lf 3506539) (lf 2885984291) (lf 2885984291)) (lf 860289795624386718) (lf 52232909905995) (lf 1076488969238724782)) (node (node (lf 10920688686960707141640) (lf 15301910628) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 125908377215173) (lf 778319) (lf 208915598770236))) (node (node (node (lf 368669) (lf 3227943) (lf 368669) (lf 368669)) (node (lf 11215841098488869093392) (lf 12483739706) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6241755211) (lf 130857387475110)) (node (node (lf 87421711769747) (lf 3211601) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638710399027) (lf 138554572243056) (lf 34638710399027) (lf 34638710399027)) (lf 8265082710607389065360) (lf 139104396091627)) (node (node (lf 55528894275619) (lf 3539313) (lf 55528894275619) (lf 55528894275619)) (lf 17248526497) (lf 68725987057755) (lf 141303419363561)) (node (node (lf 8560118005452542083208) (lf 12483354682) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12027736546106405347394) (lf 123710025212121) (lf 7382745150))) (node (node (node (lf 1302673) (lf 3244337) (lf 1302673) (lf 1302673)) (node (lf 33538930286643) (lf 126456320278586) (lf 33538930286643) (lf 33538930286643)) (lf 14832738501) (lf 128108474212521)) (node (node (lf 4093911069) (lf 3440987) (lf 4093911069) (lf 4093911069)) (lf 33539064504365) (lf 1531274456545771588) (lf 9298240007368016167084)) (node (node (lf 125906229502117) (lf 3219847) (lf 125906229502117) (lf 125906229502117)) (lf 5033746499) (lf 105181121531399715726917660) (lf 9445818464107209818288)) (node (node (lf 1053944579064430763) (lf 1491089) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12101424440460528091144) (lf 9445746397715736690848) (lf 3195139)))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 1597575) (lf 1597575)) (node (lf 15906218149) (lf 16644186232) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443753096) (lf 13134568224772871192612)) (node (node (lf 10335977619) (lf 3547567) (lf 10335977619) (lf 10335977619)) (node (lf 103366442524820) (lf 136353669906516) (lf 103366442524820) (lf 103366442524820)) (lf 13893198023) (lf 13355938164705535475786)) (node (node (lf 14966579355) (lf 3457381) (lf 14966579355) (lf 14966579355)) (lf 139100905971885) (lf 123709622493385) (lf 110620845065368920025317422)) (node (node (lf 127005875298467) (lf 1491077) (lf 127005875298467) (lf 127005875298467)) (lf 97926090784102505085681668) (lf 9298167940976811278492) (lf 136904768684216))) (node (node (node (lf 1630343) (lf 3277083) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 12215287860) (lf 12819243183) (lf 12819243183)) (lf 129206375243971) (lf 13208364209366475784230)) (node (node (lf 172041) (lf 3490121) (lf 172041) (lf 172041)) (node (lf 12416639157) (lf 128658162139236) (lf 12416639157) (lf 12416639157)) (lf 101553901283135817486237712) (lf 68726792478765)) (node (node (lf 3422871587) (lf 3342701) (lf 3422871587) (lf 3422871587)) (lf 17248542909) (lf 12765570287955624935450) (lf 62129856716849)) (node (node (lf 97318121824421) (lf 15704563818) (lf 97318121824421) (lf 97318121824421)) (lf 8412670170696942895236) (lf 123160269373598) (lf 17249050845))) (node (node (node (lf 1417361) (lf 3424553) (lf 1417361) (lf 1417361)) (node (lf 132503030849705) (lf 15033876576) (lf 132503030849705) (lf 132503030849705)) (lf 7315529805) (lf 128108608659625)) (node (node (lf 120407060603027) (lf 3391829) (lf 120407060603027) (lf 120407060603027)) (lf 33539064487963) (lf 8855446076609772716176) (lf 130307900350669)) (node (node (lf 55528894341157) (lf 3473779) (lf 55528894341157) (lf 55528894341157)) (lf 17248428193) (lf 51133398294557) (lf 141303419347177)) (node (node (lf 32438613270563) (lf 15033491552) (lf 32438613270563) (lf 32438613270563)) (lf 127007486173379) (lf 141302345490593) (lf 141304224751841))) (node (node (node (lf 1433735) (lf 3391797) (lf 1433735) (lf 1433735)) (node (lf 33538661834773) (lf 138550948364346) (lf 33538661834773) (lf 33538661834773)) (lf 1695823) (lf 136904835670185)) (node (node (lf 6241624093) (lf 3244381) (lf 6241624093) (lf 6241624093)) (lf 68723570860061) (lf 1531274456545656852) (lf 1957999)) (node (node (lf 8412526040113556504708) (lf 3441021) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 97322144410151951708749891) (lf 123709890977997) (lf 811059)) (node (node (lf 4094009387) (lf 13422960712) (lf 4094009387) (lf 4094009387)) (lf 114912455614661) (lf 6778806339) (lf 3260675)))) (node (node (node (node (lf 873787397950718084) (lf 3244303) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3288719403) (lf 12215189544) (lf 3288719403) (lf 3288719403)) (lf 58829979623499) (lf 128108474179749)) (node (node (lf 5704687637) (lf 3178821) (lf 5704687637) (lf 5704687637)) (node (lf 105015777091751) (lf 126458467762266) (lf 105015777091751) (lf 105015777091751)) (lf 16040714439) (lf 16040960235)) (node (node (lf 6509830173) (lf 3408231) (lf 6509830173) (lf 6509830173)) (lf 174826577149998) (lf 123159866671304) (lf 132507192058063)) (node (node (lf 8486322024707362447494) (lf 13422862408) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 112713432342723) (lf 6510338139) (lf 2072763))) (node (node (node (lf 756683911430455428) (lf 3277089) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16040452267) (lf 119858847760436) (lf 16040452267) (lf 16040452267)) (lf 129207314800843) (lf 131407277777095)) (node (node (lf 466953) (lf 3244363) (lf 466953) (lf 466953)) (node (lf 16711622839) (lf 128658296356966) (lf 16711622839) (lf 16711622839)) (lf 132505178595533) (lf 68727060930637)) (node (node (lf 87650737709102135901454371) (lf 3309935) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12819243169) (lf 14832853147) (lf 13577312605488510795824)) (node (node (lf 128104984289447) (lf 16644087928) (lf 128104984289447) (lf 128104984289447)) (lf 43435608825923) (lf 53332690051153) (lf 16980353213))) (node (node (node (lf 1417373) (lf 3162411) (lf 1417373) (lf 1417373)) (node (lf 16174686381) (lf 16107618416) (lf 16174686381) (lf 16174686381)) (lf 100344827939109294114947140) (lf 136904835915977)) (node (node (lf 981871590655615122) (lf 3539285) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576050203) (lf 745555) (lf 139104396091621)) (node (node (lf 99517145063587) (lf 3375481) (lf 99517145063587) (lf 99517145063587)) (lf 1153025970829394080) (lf 68725987057749) (lf 141303419347121)) (node (node (lf 10994520702001000833058) (lf 16107233392) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1035941177349128326) (lf 141302345474257) (lf 17249050849))) (node (node (node (lf 1695919) (lf 3522869) (lf 1695919) (lf 1695919)) (node (lf 33538661720085) (lf 125357748158536) (lf 33538661720085) (lf 33538661720085)) (lf 7449747535) (lf 9150634525732254580904)) (node (node (lf 14832345243) (lf 3375457) (lf 14832345243) (lf 14832345243)) (lf 11658900734477227884572) (lf 121510330671253) (lf 7584211047)) (node (node (lf 56627600613411) (lf 3383707) (lf 56627600613411) (lf 56627600613411)) (lf 111063963566275) (lf 139103053766869) (lf 3080313)) (node (node (lf 7315267629) (lf 14630920282) (lf 7315267629) (lf 7315267629)) (lf 114912455614601) (lf 6913024035) (lf 3416479))))) (node (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 11879686315) (lf 15435874321) (lf 11879686315) (lf 11879686315)) (lf 128107668906181) (lf 59930162520133)) (node (node (lf 401425) (lf 3522875) (lf 401425) (lf 401425)) (node (lf 11363464594523139899412) (lf 138551887888456) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449731143) (lf 61030211084363)) (node (node (lf 14832345237) (lf 3514795) (lf 14832345237) (lf 14832345237)) (lf 103916399665325) (lf 120960574849172) (lf 7449960551)) (node (node (lf 1324114368627269666) (lf 1089553) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 46734412128323) (lf 139103322218701) (lf 25233924152))) (node (node (node (lf 565253) (lf 3408153) (lf 565253) (lf 565253)) (node (lf 4228243499) (lf 123156577386536) (lf 4228243499) (lf 4228243499)) (lf 12175328513094859710530) (lf 127558718357668)) (node (node (lf 117110136283283) (lf 3342661) (lf 117110136283283) (lf 117110136283283)) (node (lf 104465954168998) (lf 125359358771296) (lf 104465954168998) (lf 104465954168998)) (lf 62127843434569) (lf 68727060930667)) (node (node (lf 1008894837821505680) (lf 3391851) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 12819292319) (lf 52233044189259) (lf 1080995317913796782)) (node (node (lf 31339370061863) (lf 15033171973) (lf 31339370061863) (lf 31339370061863)) (lf 125908377182403) (lf 6376087631) (lf 2072701))) (node (node (node (lf 237573) (lf 3227941) (lf 237573) (lf 237573)) (node (lf 1450033) (lf 131953475846196) (lf 1450033) (lf 1450033)) (lf 1679437) (lf 130857454854310)) (node (node (lf 50031738724379) (lf 3440975) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622825) (lf 136355146301546) (lf 16711622825) (lf 16711622825)) (lf 132505178579145) (lf 110016382146554406048989228)) (node (node (lf 1351717) (lf 3457393) (lf 1351717) (lf 1351717)) (lf 17248526521) (lf 1810525) (lf 141303419363565)) (node (node (lf 6789194545579406164104) (lf 11275395112) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6912811079) (lf 12986944728738600452128) (lf 901214))) (node (node (node (lf 647185) (lf 3440941) (lf 647185) (lf 647185)) (node (lf 3959840803) (lf 119859250413626) (lf 3959840803) (lf 3959840803)) (lf 14027432133) (lf 132506789388457)) (node (node (lf 4093878299) (lf 3490135) (lf 4093878299) (lf 4093878299)) (lf 11584834533905444192282) (lf 51132995624981) (lf 139104127590605)) (node (node (lf 99517413531813) (lf 3506553) (lf 99517413531813) (lf 99517413531813)) (lf 5033730115) (lf 68725718556701) (lf 9445818464107210014928)) (node (node (lf 129204227498147) (lf 12080021521) (lf 129204227498147) (lf 129204227498147)) (lf 44535120437257) (lf 8302034753247350751392) (lf 1157563659344281824)))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1597573) (lf 1597573)) (node (lf 12685025453) (lf 16107044881) (lf 12685025453) (lf 12685025453)) (lf 8560226109437932765320) (lf 1603340847750594628)) (node (node (lf 1450129) (lf 3277119) (lf 1450129) (lf 1450129)) (node (lf 101716973625493) (lf 126458065109076) (lf 101716973625493) (lf 101716973625493)) (lf 14027448519) (lf 61030076801099)) (node (node (lf 12819112095) (lf 3375461) (lf 12819112095) (lf 12819112095)) (lf 16980091061) (lf 680007) (lf 7449960495)) (node (node (lf 127005338443943) (lf 12080021509) (lf 127005338443943) (lf 127005338443943)) (lf 55530505183301) (lf 9298167940976811344076) (lf 140754200363224))) (node (node (node (lf 1613957) (lf 3522841) (lf 1613957) (lf 1613957)) (node (lf 7449600047) (lf 131952670539816) (lf 7449600047) (lf 7449600047)) (lf 120410416455883) (lf 61029808136231)) (node (node (lf 954862087049461892) (lf 3408201) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524279119913) (lf 136354475212896) (lf 66524279119913) (lf 66524279119913)) (lf 62128917192781) (lf 59930565189709)) (node (node (lf 3422855203) (lf 3178861) (lf 3422855203) (lf 3422855203)) (lf 12819341497) (lf 52232909905947) (lf 1974385)) (node (node (lf 10920724715757726105608) (lf 15435874309) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 125908377247941) (lf 123710025195727) (lf 208915598639164))) (node (node (node (lf 630829) (lf 3309863) (lf 630829) (lf 630829)) (node (lf 11216124826914795126800) (lf 13423263816) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7315497035) (lf 132506789404901)) (node (node (lf 102815008792731) (lf 3293521) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638710399019) (lf 138555109113976) (lf 34638710399019) (lf 34638710399019)) (lf 8855378520966094717072) (lf 132507057873101)) (node (node (lf 29140078370853) (lf 3359091) (lf 29140078370853) (lf 29140078370853)) (lf 12416589985) (lf 53332555816989) (lf 132507192074449)) (node (node (lf 8560118009301034123400) (lf 13422878792) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 113812943986883) (lf 123710025212113) (lf 7382745150))) (node (node (node (lf 1433745) (lf 3309873) (lf 1433745) (lf 1433745)) (node (lf 31339638579237) (lf 128655343566906) (lf 31339638579237) (lf 31339638579237)) (lf 15906480325) (lf 136905372803273)) (node (node (lf 6241394717) (lf 3490139) (lf 6241394717) (lf 6241394717)) (lf 33539064504349) (lf 1531274456545771540) (lf 8855504637150434525356)) (node (node (lf 6641602578041397330052) (lf 3375485) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6644359235) (lf 105181121517887267174711324) (lf 9445818464106941382832)) (node (node (lf 1053944579064422562) (lf 12482723857) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1477220814650114056) (lf 9445746396616225063072) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 3326221) (lf 1335443) (lf 1335443)) (node (lf 15906349229) (lf 16912449553) (lf 15906349229) (lf 15906349229)) (lf 1663051) (lf 1603340847750348836)) (node (node (lf 1220629) (lf 3359043) (lf 1220629) (lf 1220629)) (node (lf 101167217803412) (lf 138552693194836) (lf 101167217803412) (lf 101167217803412)) (lf 14966972619) (lf 13355938164705535475754)) (node (node (lf 14966841503) (lf 3506533) (lf 14966841503) (lf 14966841503)) (lf 9298010295745849426076) (lf 136904298930389) (lf 132507192090855)) (node (node (lf 127005875364007) (lf 12482723845) (lf 127005875364007) (lf 127005875364007)) (lf 97926681079912863791333380) (lf 9298154428528259072156) (lf 1153058409375531192))) (node (node (node (lf 1122313) (lf 3178785) (lf 1122313) (lf 1122313)) (node (lf 16040468655) (lf 102266661453876) (lf 16040468655) (lf 16040468655)) (lf 129207314784459) (lf 1612345298024710182)) (node (node (lf 466965) (lf 3539273) (lf 466965) (lf 466965)) (node (lf 101717107974313) (lf 131956697071716) (lf 101717107974313) (lf 101717107974313)) (lf 101553901350691461298487312) (lf 68727060930661)) (node (node (lf 6644097059) (lf 3162479) (lf 6644097059) (lf 6644097059)) (lf 12819308721) (lf 12765570287405265141786) (lf 62129722499121)) (node (node (lf 101716168335525) (lf 16107044869) (lf 101716168335525) (lf 101716168335525)) (lf 8412670172895966150788) (lf 123160269275294) (lf 17249050813))) (node (node (node (lf 1679505) (lf 3457321) (lf 1679505) (lf 1679505)) (node (lf 16174686383) (lf 15302312036) (lf 16174686383) (lf 16174686383)) (lf 6241755205) (lf 136905372803303)) (node (node (lf 102815008776339) (lf 3424597) (lf 102815008776339) (lf 102815008776339)) (lf 33539064422427) (lf 696403) (lf 130307900350637)) (node (node (lf 88253503491431971867082756) (lf 3506547) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 855787295642878112) (lf 68725718605901) (lf 132507057856721)) (node (node (lf 58827831877675) (lf 15301927012) (lf 58827831877675) (lf 58827831877675)) (lf 927851487757353094) (lf 123709890961617) (lf 17249050873))) (node (node (node (lf 1695879) (lf 3424565) (lf 1695879) (lf 1695879)) (node (lf 29140480991253) (lf 116561655005256) (lf 29140480991253) (lf 29140480991253)) (lf 5436465227) (lf 9150666052579048063176)) (node (node (lf 10805813403) (lf 3277149) (lf 10805813403) (lf 10805813403)) (lf 68723570810925) (lf 121510599237829) (lf 62129856929895)) (node (node (lf 8412526040113757855876) (lf 3473789) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13356277955) (lf 139103322218715) (lf 679987)) (node (node (lf 7315234859) (lf 14227767313) (lf 7315234859) (lf 7315234859)) (lf 119310502125765) (lf 6778806307) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3260687) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 102265856147496) (lf 3288719399) (lf 3288719399)) (lf 50033081278531) (lf 130307497435301)) (node (node (lf 46732801187861) (lf 3195205) (lf 46732801187861) (lf 46732801187861)) (node (lf 104465954168998) (lf 128657491050586) (lf 104465954168998) (lf 104465954168998)) (lf 16040845519) (lf 15906726059)) (node (node (lf 1297089471455658000) (lf 3424615) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 12819325111) (lf 136354476007636) (lf 132507192058031)) (node (node (lf 8486322024707295297670) (lf 14227767301) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 117111478853827) (lf 6510338139) (lf 1925339))) (node (node (node (lf 900799099506311300) (lf 3391779) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226791) (lf 123157382692916) (lf 12819226791) (lf 12819226791)) (lf 981897982156300482) (lf 131407277777063)) (node (node (lf 2214764553) (lf 3260747) (lf 2214764553) (lf 2214764553)) (node (lf 136901614297257) (lf 131956831289446) (lf 136901614297257) (lf 136901614297257)) (lf 123709085573321) (lf 68727060930605)) (node (node (lf 11208532131) (lf 3342703) (lf 11208532131) (lf 11208532131)) (lf 17248542897) (lf 14967070923) (lf 13577312605488510795824)) (node (node (lf 128105521160359) (lf 16912449541) (lf 128105521160359) (lf 128105521160359)) (lf 4899528771) (lf 53332690051105) (lf 141304224653533))) (node (node (node (lf 1679517) (lf 3195179) (lf 1679517) (lf 1679517)) (node (lf 16174686377) (lf 16644489336) (lf 16174686377) (lf 16174686377)) (lf 14027432139) (lf 136904835915945)) (node (node (lf 981886983952629915) (lf 3359063) (lf 981886983952629915) (lf 981886983952629915)) (lf 32439015923739) (lf 680003) (lf 132507057823949)) (node (node (lf 125905424130211) (lf 3408249) (lf 125905424130211) (lf 125905424130211)) (lf 1153025970560958624) (lf 53332555767837) (lf 132507057660081)) (node (node (lf 10994736874783114616866) (lf 16644104312) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1646665) (lf 123709890896033) (lf 141303956250849))) (node (node (node (lf 927837191354318982) (lf 3359035) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 93089501971846011145191444) (lf 126457259802696) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5302214727) (lf 9150666052579047833768)) (node (node (lf 10805813397) (lf 3408225) (lf 10805813397) (lf 10805813397)) (lf 12685107381) (lf 120960776315076) (lf 62129856897103)) (node (node (lf 56628003282983) (lf 1105925) (lf 56628003282983) (lf 56628003282983)) (lf 1613893) (lf 121510733455517) (lf 25233924152)) (node (node (lf 4094009381) (lf 15033171985) (lf 4094009381) (lf 4094009381)) (lf 128107668906183) (lf 7181459523) (lf 3449251))))) (node (node (node (node (node (lf 141841429446660) (lf 3211529) (lf 141841429446660) (lf 141841429446660)) (node (lf 11611234469) (lf 15436226662) (lf 11611234469) (lf 11611234469)) (lf 128106595131529) (lf 59930162520101)) (node (node (lf 663569) (lf 3277117) (lf 663569) (lf 663569)) (node (lf 11363464596172608667668) (lf 119860995244116) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449862223) (lf 61030211084331)) (node (node (lf 14832607389) (lf 3195235) (lf 14832607389) (lf 14832607389)) (lf 103916399665309) (lf 990910679573102740) (lf 61030076833871)) (node (node (lf 100616656707747) (lf 1187973) (lf 100616656707747) (lf 100616656707747)) (lf 55530505150531) (lf 139103322218653) (lf 141303956185305))) (node (node (node (lf 1122437) (lf 3424537) (lf 1122437) (lf 1122437)) (node (lf 7449468971) (lf 125355600674856) (lf 7449468971) (lf 7449468971)) (lf 12175328519692063703115) (lf 129757741613220)) (node (node (lf 117110136348821) (lf 3227975) (lf 117110136348821) (lf 117110136348821)) (node (lf 12752183462) (lf 126458870415456) (lf 12752183462) (lf 12752183462)) (lf 62128917192783) (lf 62129722712141)) (node (node (lf 1335331) (lf 3441003) (lf 1335331) (lf 1335331)) (lf 105015911309487) (lf 52233044189211) (lf 1080995317913600174)) (node (node (lf 89462576903014139050622984) (lf 15033475168) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 117111747322053) (lf 778331) (lf 68726792364093))) (node (node (node (lf 368645) (lf 3309861) (lf 368645) (lf 368645)) (node (lf 62125695688745) (lf 136351522422836) (lf 62125695688745) (lf 62125695688745)) (lf 5436448843) (lf 1071984270166769830)) (node (node (lf 155035032059931) (lf 3457359) (lf 155035032059931) (lf 155035032059931)) (node (lf 1116994424628740264) (lf 138554169589866) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 132506252353741) (lf 110016824881924623630434348)) (node (node (lf 29139809902627) (lf 3482023) (lf 29139809902627) (lf 29139809902627)) (lf 12685025441) (lf 53332555817045) (lf 132507192107217)) (node (node (lf 8560118009301034123428) (lf 12080701492) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6912794691) (lf 1585320401457250336) (lf 901182))) (node (node (node (lf 647215) (lf 3178801) (lf 647215) (lf 647215)) (node (lf 1378133375302656034) (lf 123157785346106) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 14832771277) (lf 136904835899593)) (node (node (lf 6241361947) (lf 3359067) (lf 6241361947) (lf 6241361947)) (lf 855787295844155546) (lf 46734814781461) (lf 139104127590573)) (node (node (lf 125905692598437) (lf 3539321) (lf 125905692598437) (lf 125905692598437)) (lf 5570601027) (lf 105180088500219139439820828) (lf 9445818464107210014896)) (node (node (lf 837765199746654370) (lf 12080783412) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477224663142154308) (lf 9445746397716005191840) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 1204359) (lf 1204359)) (node (lf 15906250925) (lf 16107315312) (lf 15906250925) (lf 15906250925)) (lf 8560262138234951729288) (lf 1603340847750594596)) (node (node (lf 1712273) (lf 3309887) (lf 1712273) (lf 1712273)) (node (lf 103915996881045) (lf 128657088397396) (lf 103915996881045) (lf 103915996881045)) (lf 14966989007) (lf 61030076801067)) (node (node (lf 14966595743) (lf 3391845) (lf 14966595743) (lf 14966595743)) (lf 16980091053) (lf 778311) (lf 7449927759)) (node (node (lf 127005875314855) (lf 12080685108) (lf 127005875314855) (lf 127005875314855)) (lf 55531042054213) (lf 8265136760400524181660) (lf 140754200363192))) (node (node (node (lf 1122439) (lf 3162395) (lf 1122439) (lf 1122439)) (node (lf 11879702699) (lf 136350717116456) (lf 11879702699) (lf 11879702699)) (lf 129206509478091) (lf 1612349146651181126)) (node (node (lf 954862087519248516) (lf 3424585) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8120639541) (lf 138553498501216) (lf 8120639541) (lf 8120639541)) (lf 62128917192777) (lf 59930565189677)) (node (node (lf 6644080675) (lf 3244397) (lf 6644080675) (lf 6644080675)) (lf 12819341489) (lf 12765570287955625001034) (lf 62129856946257)) (node (node (lf 10920724719606218145800) (lf 15436128358) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 7822338331541218279556) (lf 123710025195679) (lf 1711436585126035516))) (node (node (node (lf 9887797121271134814212) (lf 3375401) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11216124826914660876304) (lf 14228570196) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 5436448837) (lf 136904835916005)) (node (node (lf 120407194837147) (lf 3342673) (lf 120407194837147) (lf 120407194837147)) (lf 34638710399003) (lf 8855446076609906966672) (lf 132507057873069)) (node (node (lf 55528357437477) (lf 3391859) (lf 55528357437477) (lf 55528357437477)) (lf 17248493745) (lf 51133398294605) (lf 132507192074417)) (node (node (lf 8560118009301034107016) (lf 14228185172) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007083520195) (lf 123710025179297) (lf 7382745150))) (node (node (node (lf 1695889) (lf 3309875) (lf 1695889) (lf 1695889)) (node (lf 31339638579221) (lf 131953878499386) (lf 31339638579221) (lf 31339638579221)) (lf 15906611405) (lf 136905372803241)) (node (node (lf 4093878293) (lf 3178845) (lf 4093878293) (lf 4093878293)) (lf 68723570860085) (lf 1531270608053633044) (lf 9298240007368015970476)) (node (node (lf 8412490009117514285188) (lf 3391869) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5570650179) (lf 105181121531399715324264476) (lf 9445818463007429755056)) (node (node (lf 1417261) (lf 12483436602) (lf 1417261) (lf 1417261)) (lf 1477224663142154248) (lf 6913040483) (lf 3227907)))) (node (node (node (node (lf 1597587) (lf 3162383) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 16912621692) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 50032947060803) (lf 130307766132933)) (node (node (lf 3557007381) (lf 3424579) (lf 3557007381) (lf 3557007381)) (node (lf 103366241058964) (lf 123159932829786) (lf 103366241058964) (lf 103366241058964)) (lf 16040714443) (lf 13355938164705535279146)) (node (node (lf 999903581619609754) (lf 3539301) (lf 999903581619609754) (lf 999903581619609754)) (lf 1564735) (lf 136903762026697) (lf 132507192090831)) (node (node (lf 6715398561535624495238) (lf 12483338298) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 97926681115941660810297348) (lf 9298167940976408625308) (lf 2072811))) (node (node (node (lf 4899282953) (lf 3211553) (lf 4899282953) (lf 4899282953)) (node (lf 11745452199) (lf 109963242962996) (lf 11745452199) (lf 11745452199)) (lf 120410416439491) (lf 1612349146650951718)) (node (node (lf 270345) (lf 3162443) (lf 270345) (lf 270345)) (node (lf 136901614297269) (lf 136354743648356) (lf 136901614297269) (lf 136901614297269)) (lf 114912858317001) (lf 62129722662989)) (node (node (lf 3422904355) (lf 3211631) (lf 3422904355) (lf 3422904355)) (lf 12819308705) (lf 14967087323) (lf 1657386792662171728)) (node (node (lf 92919941079177) (lf 16107217008) (lf 92919941079177) (lf 92919941079177)) (lf 8412670172896167501956) (lf 122610177917086) (lf 16980484317))) (node (node (node (lf 1417349) (lf 3506473) (lf 1417349) (lf 1417349)) (node (lf 11879686313) (lf 15436529766) (lf 11879686313) (lf 11879686313)) (lf 7315497029) (lf 132506789404873)) (node (node (lf 120407194820755) (lf 3473749) (lf 120407194820755) (lf 120407194820755)) (lf 34638576115755) (lf 6107603027) (lf 139104127639757)) (node (node (lf 88255274378863047984037892) (lf 3539315) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1153025970829459632) (lf 68725718605853) (lf 132507057856689)) (node (node (lf 58827831894059) (lf 15436144742) (lf 58827831894059) (lf 58827831894059)) (lf 1035937878814244998) (lf 141302345474265) (lf 141304224686305))) (node (node (node (lf 1433759) (lf 3473717) (lf 1433759) (lf 1433759)) (node (lf 33538930286629) (lf 119860189937736) (lf 33538930286629) (lf 33538930286629)) (lf 5436465223) (lf 9150666052579048063144)) (node (node (lf 10537361557) (lf 3342685) (lf 10537361557) (lf 10537361557)) (lf 68723570810909) (lf 121510599237781) (lf 7584211051)) (node (node (lf 1368103) (lf 3506557) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 123709890977949) (lf 203416228479026)) (node (node (lf 3288703013) (lf 14228267092) (lf 3288703013) (lf 3288703013)) (lf 128106595147973) (lf 7181492323) (lf 3326211)))) (node (node (node (node (lf 73733) (lf 3293455) (lf 73733) (lf 73733)) (node (lf 4228259887) (lf 109962437656616) (lf 4228259887) (lf 4228259887)) (lf 58829979639883) (lf 129757943210180)) (node (node (lf 10182981059645553156100) (lf 3227973) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 104465954168998) (lf 131956025983066) (lf 104465954168998) (lf 104465954168998)) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (node (lf 10805829789) (lf 3457383) (lf 10805829789) (lf 10805829789)) (lf 12819325103) (lf 136354006204616) (lf 131407411994831)) (node (node (lf 1384489) (lf 14228168788) (lf 1384489) (lf 1384489)) (lf 125907571876035) (lf 6510338127) (lf 1925307))) (node (node (node (lf 237585) (lf 3457315) (lf 237585) (lf 237585)) (node (lf 16040452263) (lf 125356405981236) (lf 16040452263) (lf 16040452263)) (lf 1053955576194228418) (lf 128108608413863)) (node (node (lf 3825475605) (lf 3342667) (lf 3825475605) (lf 3825475605)) (node (lf 12416622761) (lf 136354877866086) (lf 12416622761) (lf 12416622761)) (lf 132505178595529) (lf 68726792429645)) (node (node (lf 11476967587) (lf 3375473) (lf 11476967587) (lf 11476967587)) (lf 17248542881) (lf 14967070875) (lf 1657386792661942320)) (node (node (lf 101716705222821) (lf 16912523388) (lf 101716705222821) (lf 101716705222821)) (lf 56629748359235) (lf 53332555735073) (lf 139104127525053))) (node (node (node (lf 1679533) (lf 3244331) (lf 1679533) (lf 1679533)) (node (lf 8855234388183685070992) (lf 16912924796) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13758980293) (lf 128108608430249)) (node (node (lf 1286173) (lf 3408215) (lf 1286173) (lf 1286173)) (lf 11584834534455804051498) (lf 6107586627) (lf 132507057823917)) (node (node (lf 99517413499043) (lf 3424633) (lf 99517413499043) (lf 99517413499043)) (lf 1153024871049330848) (lf 68725987057741) (lf 141303419314385)) (node (node (lf 10994736881380318609451) (lf 16912539772) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 44535120453701) (lf 141302345441489) (lf 17249018097))) (node (node (node (lf 1187857) (lf 3391803) (lf 1187857) (lf 1187857)) (node (lf 11363464596172608782372) (lf 128656283091016) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6375989323) (lf 9150666052578913616040)) (node (node (lf 12684894365) (lf 3440993) (lf 12684894365) (lf 12684894365)) (lf 12685107373) (lf 990910679573102740) (lf 62129856897071)) (node (node (lf 56628003266595) (lf 1106053) (lf 56628003266595) (lf 56628003266595)) (lf 42336097181763) (lf 123709890928845) (lf 25233924152)) (node (node (lf 7315234853) (lf 15033573472) (lf 7315234853) (lf 7315234853)) (lf 119310502125705) (lf 7181459491) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p2474025 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f1a5e0c069019220645dec96b1061000605c800102322ef44d28bc117d30c5c5f14be7804a008c00f8bc70f22267428b81ad133226241f683c5176226b25f2c6b5164d2f8e2d087c897c30e94215837a978326445e089b917b30aec1504bc1932226945e0804517b2031c41887ed111616843e48bdd8f8a08b418d4bd997b226f25e0cbdd17aa26345e08bdf804600845c84bdd808a260401180210fb21dfc4da895d0b421fec43987c90f8a08b4380806910322e6c3f6898d10620a0c14382cb018d2ef608c8045130216e408e88350fd220bc06380c9177a2f6e2d38bd1862e1f225dec991004600845e889b905761f845dd8359131a0ba45de828697b3008c5cd898d16762cb25ebc7010f892f465e8899097ab0c34159835897a709741ae4bd1804600845cd898d04c22e425e7c1a713112f3615e82a0979706b44c44bc98b4e1f225e3c02500422efa5e0c26117812f161f68989078a063c4d64bc3875a01825e0c79b13292ef6012802110f2200446c8bbd13120af43c88515133a2efe26a84ee977b21cc3fd88510046007c0d64bbb856e0a825dcc7ff10a92ede3bb887112f625325dac3a109f92ece3738060976319745d7c2c50f1d2eb62ad84f2975704fc0f44ba98f5a2e9e4ae8ba592e225ba5d1c7fb12de1eb25d0c7e10f192cfe0128021167d2e7e160878e973b16743e44b9b85660a825ccc023003e10a621481ac959f2b3c42a4b9793021f243e3848717312cf612e835e853b2cec13f404792ba1dfa000c0b9008e26444c48177000226e40c1c2bd054500060c18991131205dc0228001062e08a40c088490fda20c406382d9059e2cf44c682b50539060e4c8898902ee01140008b971736060c42487ed171e20c44c68261018d2e6e5cb87750f02256c402891911ba1dcc5a0804513022e3c4c68261018e20c43f687c710322e663888068972f008c0108b8f1722263243dc80310f52e56162825d03992e4e187806097231e044ae897110e60a0a5c7c2b505452e362778b8b900223625c4c7d50f212e1e3088b8589de2e0e489894711ad2e062778b7f85062df646c8b7b920a21e25bcc8ad16ef25c44694b7585861e4a5b9cafb10ed2dc637d87c696df05a41484b6d8d6a26a25b5c62f16d32cac4ad4b6792be2d964b0894296c7152c3d64b61878618ba5adc5ef0c212cc64588acf928e258a45ec2bb0545212e18b82a6864f256442542d58faa09f615d878e808f0b540bb80b9008a2604011801f1322011c4dc827d036221443fd8873117a2654063832710620a9c23987ed062e2064034822b0f8d22f659b898d0feb008c01085a584c20a0a13ec17713222d6c10e8b37131a01144c085a500d220643f68831018e09845ab827d0fe30b7c37ec80510f90c9e19382a68b4b11cc4c1897d05760a94192832300f9011e05c8023003e011c0d8842990aa1ffc5a64327930625f4194832700f9011e10e80b9008a2604000804700d2205c40c881b0fd21fb43f888351062212c3c280c9030a256c40288dd09b601144c0811d0b36144431687c4808f1694023880512b61e02024c2b30545011e10e8049008e01144c080031186237448c8b39019220bc41888330fd21fb43fa883510ce212445e811d049a2cc437e8429159d169610e80450002061442487ed10621e14064895b09b6169440288dd16bf144424287c496bb0aec3c84b5b862e2d6615d82a496af091408c82e905de26f415d87d506bd2d563318b538756104a5a8c3ed1692215a5a7c64f0f192d364b1878096970fb45a4c80111652d1e28b878c96830f2428884870c5d2cbe16088618fbe1e3a16ec81b12b2229a16ac223165e0b5416e82db02ee02e402380451302000443080c91322136c5a0827d100a23744a68b3900d220643f6885d03ba17dc3bb4b4593320f141f64b3989b616941e4851084fb008c010887112b609f459c898c96870acc5994b4184462604000818510961fc440d80690b4a1f2259fc4d709dd2cf6011802104fa2cee3c08b05960a21ca599c30d06bd218611181770172011c4c08001106220cc3f687f510322124430806903ba2ccc4c6899116622464402895b16732cdc3c289b8966f0adc1514b358fba1e32599c0b90046008413e8871100a2464598c001030a0f242fb87070c5d2cbe02380450002031c0ed883312722182596c26105de09fa595c97b12312ca61c78610964f17bc3074b258d761af40274b23875a13e414b830b16430c240304b1f89ae1dda58ec3650892108c1ca8b1b916e25a444d4b198c4a188423686df00c12c5e312862108da0eba586c49b16192c562f886a30d292c4e0c4865d0c912c462f886ab0d252c3e4bd8922961b090403e4b0b8be21a62584c6f5154d2c1e4878b0592e22572581c09b14792c064a3891e95b32b640034aff812a13b257ec3890c192bee3ff891295f30e3c2754af795ee2372573c14b15cd1fae3f5800695ef20144684af581360a02573c00702a62b9a579c96b106d2bc640c8aef809e2bb63f6880c95d71bd431847e78fd21f9c0034ae9800e2b9e02787e712d2202a572c007119225a43f34ae195c2205a571c8b715c325a44644adf923218ba36cc6d90dae018256ec38f14f12b6e21b837a95b301a43f5896b10312b5e40c806895ab1ea4569c7fd12e52b460c78648959f0f242cf84a70911) (ReplayFast.packedGroup 6 0x224037806d138619c43b681c9081a073c379817707720aa43198919100a256c3be8a1319730af40ce801907b532de2d087c4996b063c1534cb39016013a658c2a915e932be4f182b913d532b656a895e99570734654c18f13d5329e26a8ca5813613b2651c38f0c193286157877e993f2e143064c9d87720df42064c9b862e0ba41ad4c99878a144264acc9512c9325e3b78a0e992b2e2c2764c93871e32463068b8309d524ee0348713103e23e449d4c8f83aa0764298852f018a108420d8ae8916f25a445b4c8d86ee117c1da4c8b8bde17c455f8715158930de2638c3699130ae4643c18f03992e4e1888b92990b11a4232861e99071c740c8864499030ae414f4c7f8246161c2f34c7d88de01842c386f098f7033c2a14c7988d60eba63bc46b076931d638e876c98e7014c02a808f0de21dba638c2ab18df00dc0604c6d8f3231ae2ce8aa08a571ebc4b6880512462534349852b0eed31a6186829298cf0f443214c0b8b321f22439cc0b10e531960bb81ac98c71e0461c8bc698c309741ab4c5f960e1dea62ec76f046a1d9262dcbef0ef522c64a388b098b31a8430f4c5393621aac4d44c3996ee2572617c1770c892d2e5a5862e984b05dc1514c23900a23742884c1d900a246431a4c0b92e221425e7c96111c12e6657b8510972f25ec46e4af39656243242ac6550cc2011657989ac800300044dc8991008a0ac4157898910aa2632579cc45135121565c78b9b031e0c5c61c482b80d20c6c40e8939111901164c88001008a26e2400caf311e10116010801f0efe25744b287fb100221cc41580c1008a26343fa8995183e0c7415c8b99054d01163bf89630ffe215402289810046007c5cd82b3062e0a8c3e487c717c605dc2d5811d106a1fa440b8b9700d226b4110818f179d30062fb8be7878a18ba5ccc17717312f4e23c8c00972f2e5c18b82a7054205dc15a8b99973226225e2c2bf17a52cf615f8b3c975b00940108bac90fb0bf41484821857e09741aa47f980d21fe441040019322000415480b910fa2f144c682ab13120094011878f18462ec433488ad135a26a43fd85ef121e18425e2c99100020aa405c887d0f222e044d28519133214544ce8bbb062e009400f8bc711a61fec4568c5a97032fa45dd4b5785de0b8243ec2a9004600845ab887d131a1f843ea87df183e26944de89b5132a168413082ef18160a144ce88730a2e1fec4cc88fd095e171a5abc2a90f2621f44c682ab13121f843ef865d134a26d44d68b458b4222ce37d87c490fb2eec18b8c1c8b4b24644bd88aa8003007c01089910002314c15d8c1f132a169406088b310fa26324bec4d5170121f615d8c1f132a09840118021003e0a0c438887310f220143fd880110fa214445688d917ce30940bb8989054a06c418b8b5705c122ce4c8800118a6316415d878f003e008c5cd8b37168a0c5c1918177100a24646178989035a215c40088b312fa26b432d8c5d133116960118021104a20a43fd87ff10e621544588bc50b4a263262ec025003e215c40088b318b71f2428783ec98b32d744c84c5398a61f844d24c5797d22e6a62acbe90541314e4c887d5057626f460f85a1132a314c627898c98a7008c13082ef165a21c4402887d05c2314618b82a0989f2f445cd4c4d862e2eea625c8d312e223f2624cc0d115d311e38787c4987b0adc3c948598dba0182401c80310b130d6364876890a7258442942d3970a2ca2000c00113220b4c4dc8c3d062e30d41578b9b13193116012802316b5310e0bb82a698830eac30f4c3d986a0ac41578989187a263261fc6e10dc603f40304c3d971e063c61ccc39135930ee370876e98731f1c3e487050b4e26c43ce89a0986f1b743b74bf78dc22fda61ac021003e30ce0608c31905620044b2877e85a72644169831717b1309e569887496972d2c4904c0b8ab6302c5e34b5195a62352169c00113220b4c1548c1d184e201448c8b51131a0aac4c48c2f8f1e2ec4339866f0cd226b44cc89b513520f14616c6fb183717bc3174b51966e2eec603817706461e3c6168989185e26b432d8999004a008c00f87c91836143c5a881aa985f26240bb8023003e25f4459880110ae306c0d54c2d82ee063c3398669135a26644d48c2b878a30a62f78634984f0aa44558b45131a0aac4c48c2598461e3a5a2c90d1156213c0128023003e2cdc5dd8c0702ee0c8c3c78c23131206ac4be89ad0cb6193c32a8999135226d41f887350c2925f64be8025003e00743148199002a04f41488295061602ac28b8b449847009400f8bb10ce62d144d64c21978e2672609c5ef0df618c2169c01f0042030441487ff10aa22c460e8bc5131a304c41287fb10e6008c15d8c1f132a0b4c1414c1f863a0a825e5c18f0c892f160128023003e2cdc15b81770f1e2f2c0d68bc5133130763f08be31349306e02289810f921f1c2d585a704422f0260ccbf910a1305e24d876c982b063c5c74c138046008400f80c1050e30465fe8824981f08f403e4c0d8ffa23fa605c8d90f5a20044bb4c098caa1e32603c2b70f2130160bb8b369807168c2e38c0188f61f125e5c023003e19cc5e54bff85821e425fec97110e52fee4568bf992e2243a5fbc6e300c12fd6482882a97e719b43c646398e0a18e25f8c3a709f92fbe3fe895e905f25a44174bed8ce62dd25f5c7c9090e)) (q (ReplayFast.packedGroup 6 0x1ea2639c66d18e627ca64bc4d509d51d0e50587430a3227fc64b866d1a2932760468089057a321a64bc7430a3227fc50585a11a5e1d0c28c89ff0b42145c4fb84d50342282c2f8808f0112325c67088d111ae20143ff88dd1226144464e861299c3145c4fb851913fe34942ad854719c2285a3a1c9f3141606843a189f70a2a27fc68a851513fe343c2d089eb17a20a82667ca0b011e0234037806d0d42325c3c38cce9a1f023c04687890f163462671c2bb13d5060e0c78182992f1aac64b87d1142d1d0e2f884d5071e0b4a37cc0950342338c3a18d2b0df2284a67fc2c30f1d243e2d085c08df3282c2f881a119fe27fc50b805500a6180c378808f011a183c486890f122220143fd87fd123225044b98cdd0f5203cc2ad855f13ee145c4f98d310f0e343c4c1807f0df134c6505898300fe31cc50786f9895e340439b822103f21be23f4c7e9102e01a2639c05500a6180c3788a0b0be2023c0468c730ed619543798be7140d34ae50585f118bf317c3074cab811a02241548caa99a7195468f8a069247064c59b47439416068404a8ce31a6234cc2f88cd31a6e27fc3cc89fb0b3a34ac3cd89ef1a6a27dc27c87c100de01542208d3d121a201446e8923129a282c4e1898709b614443bb83b904c227ac1bd89e7014a006c6a087431a86281c3828d390d29350e0c9864a9a83023c046806f00da1db43958d3f8326192269eca0b034234ee2f8860e9a730b5c3e74d358be2135c2a38d349a5701540288d2a9a6f3384047808b00de01ac2918d3709ee16dc2f44d378a460254047808b00de01ac4fb84d70b6e17a42a28d3589da235c3ff89130c1d34ce6988a0b19a60254301898300fe01540298a0f0dda1bdc3e0879b0f32151427b89ef13f627dc26b84ed11a220144738923162a169c6474d3194161e644fd8d310fb627fa698c59d0fb234be5078d2d8dee1f12695c4f70b1d34a63bf895d0ff6243c3074ce394161aac3518a17141e1f6466986a114161aac50b86a3141e023c046806f00da325c3b587c10e5613dc32b86550a3d334e5058ce30d56285c1868cd29a4f27dc692c4d509d9334e6698a1305d202540d08d2499c7334c50982e9012a06846718d2593ce0abc68dcb3b050d338e1748a0b0be2183c48887fd12e6338a689cca3071e2e12669c2e91416344c68d86a10d46334a68dc0950342282c2f88d1b19fe27fa691cb3713d5346e1748d131416345c68d4d21921a183a68dc1a1141617c468d860f121a201448c8d2113e6347c50386551a2934863c5806d138601444c385170ce6196c055801503320a8c4f54d1b8342282c2f8860f12261ffc43b8d1b0f1d347e1e28d1d8e0a18ba68dc2e9012a0aa4145828713cd3466685876c9a2f1f4468ac633141d344e0d08a0b0be2285c3558cdd12e634463fe89110c1d343e5078d0d8ed2342e3798cb699ff146428a89f313ee13541c78b850c25330e5a887ae95d7330c4f341a199fe284c0d082c50582278c0a889e68343282c67f8a1303421e3c3f089ff0c661f7c50746338dee32da0d0ca0b028a17c431987fb123633fc5098aeb13c605444f38603011a022c02a80530f0e0d7c1ae830d142e1bc40d08655141e342637b8cc0834333fc50987870c661fec4a0891b1416023c046806f00da06846648a0e8343281c35589e30be21bd431881a10e712bae0468089038a073c0bb866f0cba283c5758a0695a72b4c4884d0785d2341615b82909a0712bc39b4d01895e1d0267fc6330ff633f64ae877a99f70234044818f038933e6382863099ef0acc1af4ce785621e12319c63313c605444f38ce719eb0acc4f54cf38a8a1412678c38d0c1933be1c183bd07d933b626e87e699d71e6c50b4ce78c66278c0a889e7028a339c1484ce98d561eba673c2e90c66278c0a889e712de338e1868ce299cb17a43cc85b699c7282c66e8a1699c31e644fd4cdf8c7a0a9a66ec6ab0f55336e26c8ae899b317c435683910c19334e6698a0e99af025414a4c97811e023435086a3192d33564c1807f01322ba2669c08f011a01bc03687d10ede333e3b586550e55330e15b89ea96cb2d944134cb98be22bc6351860c8fdb1a8c50746338c66281c0a2808d011227ac0c782b903891be637c8ade8fd71fb41c487ea95bf2bc40344633941617c43198a0f0d461bd448781450c1a2b7c509877b12b6201448c86310252330a56fc37d0c5232e44f9838f13ee14544ff83c5095e1cdc49f897b15bd32e6047808d011201bc03689c30ce607240e78cb90819330e4c1877b12b6257c40287fd1232250c318862f0e6e1ce41b18477197e087403f8ad68c67051450585f10c66330c3c48a130ef6256c4028919199e279c0a5870513060234044807f0c6218bc0bb81c90ce227cc1df83c30f8e08a456c4cd18d321a542268422999f282c6618ccd856a27aa661c5f1011a02240e281cf02ee1e1c3388a1313e61dec4ad88051232330a665c2c3039d18ce314808f011a01bc03686330d423326395876a998f025c1404cbd81362efa319c90f141617c43068633197a0aa4662c08d01160d74660c3170f8d32f63828a0a8c67282c2f8814506fa18cc4f98cbd14261df44ad880512320e0c5f38cc119870f1431a4cc18e1204a40cf89830302212465fc7ed0fd532f604680890cde073c65dc2bd13d518ce314808f011a) (ReplayFast.packedGroup 6 0x23c04686a10ed61dbc38a864d14161aac50147fb814a0a4a3dec5ef0d6a328a3dbcda7140d1656695808f0116014402a87fb0f6e163c2ca87b30bd51ede4fd8545123e16044ff87b714261ef4507859d1b2a18a426d859d1a9201fc3e2877b0e061c044ae895b12e225ec47488dd00d2206c4ac88a70a2214bc1b583ca8f7f054414147bd8f6e284c48f858113fe34bc4fd859b0f7a195c4f9877b12be25843df47bd923e16044ff89fb0b3635343de4db98a2218bc6dbcb0111c536c60478089138601bc2088413073a0f6a697cdb1140e247c2c089ff13f616743e28cc9811e023437987050ed61b2c50547b79b62247c2c089ff0ff627ec2ce87970f6e282c697808f011a01b40378c09199136d6046808b062e338c1ae4db399c61e426d8c7b3123f1fec695808f0116014402a85930bd6367448f8a030ff6014402a85931a56023c04585eb0fc6283c50b85451b5f1ad45b548e18f5223844b94dad811e023435086ab0ed21c545054dab8fc6283a6d4cbef0f09369e37d862e9b4b2e9c3be4da3806e06b26d0c6f30f8d367e18b829e9b07193c322491f9a56023c3fd808b00a201546c185930bd6247c6cec7e11425247e02880551b06164c695808f0ff6022c2f587e31b0627ec50b84db0b4e1514507891f0ef6282c4ae897112de23a43d685310f921e7c16789ee91c3258447085109b37199c5a94d959166281a6c3c4db1931360e3d98d871426360c3fd89fb1a56023c045805100aa15142f589ff0b1e35dc5078d9516a627cc2ce8d4896a7023c0448b529aef023c0468d769b2b3654503865113e6023c04585eb13fe02342ce8d4111fe25844af87850f920aa418b835c9b2b023c04585eb13fe364e37d8ce49b0f1fec4fd8d2b011e022c6c08a0f0f2e282c6c9864f140e1bd46ca8d869b331cfc6cbc947128936563e985ea9b271fec3d9878c9b230f1425783e69b07360c3cb806d00de1c9a6c7c59b1a8136363bd8d8b987213aa6c4c6511881360e37987fb13f634ac047808b1b06361e67289fe9b0b198c6204d838fae17aa6c0c6db011e02343e88d7f8cc21dba672c59d0f892dee0b488d98ca6189240bc8d916f60a023fdc81700a201543fd8a130a2a16546728a030f2e1be26bec6a31a7533963fd8a1300aa014440b85150b2a14644f989f713f6136c2eb85450b4e339459989e699cb026c6928ce511a225ec46e851107720f145038d4d0c852cce046808b05822cca3fdc9fb0b4e1fea6bdc6630edd357e40d806896d732b43bd4b25878a2dac3bd491f9aea20c65d3877a8ff7205c4fd84db0bae01fc4c18545123e1dfc4ae895b12e225ec469896f11d2253c46e852f0a621f143e48511045a12141b58069103225ac418880d1172357c4fb8581142e1fec3d487ad141e03945924d5f9a4a13ac0718449018e109416c868d0eed343e326861e923f0aa440b85d71abd205e4fd805100aa163c2c989ff102e284c28b89f309b6166c6bd8d0f0fa2023c0468a07078a14444718947123e35343de876b0cc21b2c5018a0b0bde334a687c7d10caa343c3c74d7b8b36283c69687971415201632788051405205e2a288169af319944f147bf811e0234045854511fe35043e287c9141e1bcc18b87d90f7d205e4ff87790a420f746bc896111fe205a6bcc95f0ef5205e5f1859d0f8a08b426d807f0b822f4c0348819102e25ac4b488b9119235e44ae895b12e225ec47488dd0a5e1444223836b096634b42124d7993d602340458be319420c5c4f3830d05660d523dfc7bf0ed535de36d876a99570ac465589e2920724144814d758d4a1ea26b9c40b13e535c66b485c29adf1a843104d6d85d21eb26b5c2ef0f5935a65cb88fa9acf2ea43bf4d658cae198c50385ef14051fee047808d0efa25743fd896f0f8a1ea437986a10ed5356e047808d1ab5358e3be86b519593586595896c927f25ec49f4d5f811a022c6aecbd106b9356e6a6876c9ab30c744f74d57974a23f26aac6f50bee18ba6a8c0951aa1354e05282969aa30df42814d4f82a22c9a3dec08f011a1db43de87689a9b1bcc3e24d4b8d42183216ec2dd00d135266a08d47981a1dea6a2c09b0505350625785c0923b258448e4d3d82a209fc5b98b289a73026c69bcc950f012d0e046808b00da01ac5a1832b06b52d0e046808b168534d61dc8c229a67199c28d4d3191be25c44a74af789aa0f141c7851115ee13aa695c06f00d614dc2db47bf8f7e0d6a606cc0d12bd339626a86670c9e27cc50383c517332e6469247ff82a20a1a3fec15116b51e265cb895a8e87025404d829313cd1be640287430df2068450585f1011e022c67289ff0a3214544f989f7013613541c78b2913ce244448987fd0ffe25cc46b84eb0a8a34c450786f71a5616642f487890fa60a4c50b82e919b934c6047808d01161f743b685e90de61664695c7cf062e34665dd89ea99cb282c4028603011e02342d08d2d141e3464047808d00aa014c3e887c50de2333e379876898e70ba413f48058342282c2f8880513fe16846968a0f0cda333c4f9860f15e6334a402c8050f0e068450585f1011e022c037806b0a3214544f989f709aa0e3c59489130ffe235c275854519c920165058787034217c4047808b142e1aac307890d122220143fe891912e631cc68a8a0f13fe1bdc3e287a90b3215142f44ce18ab6))) (q (q (ReplayFast.packedGroup 6 0x2c360198b0c833700c40cd41978062065a1d7c02d075d02be01480ae82eb00ac0ba419d806206720ccc03103310ed601683b4876300b41d843b7805a0eda0b9c02b02e505be015816e82e300ac0b8416d805605b2709c08b1c25373e22f8dce991b00b46464e5d8cd21e4a72dc6d30c41396628f85e29caf048c1af4e55893a123c3b644918ece12443b74929928e24a24b7c96f0efd394e0db840c9c8b059c0e7487592c221d2492c9711249206607a8358901b39243858069103225ac4068e450d661ac4027496f92de2572728c4c70bd1393e36686cf00c1393607887ac9c970fbc1f88363073139262b08e4785ee1eb2722c7ab0f520bdc17a855f009d390e04b82f70501390607882809027013c47c88129c7f169c71ec4db0a2138ee3b8860c9c731a843134e378d4a1eaa71ac54b150d38ce2f0876e9c630d5c1ac824502321d042e38945928a251c4804e2f821e0d72457c961115e0fba716c12306b538ae2f78a8a914723e44514e2984962bb60278aed10d1227e4ac889e913b25ac44e4e0d9c1a293a713c6a3151d38963798e238772190a710c54b0f51387e0a28177038d25be4b8896f0f55387623186ee9c371c143e24e1989662b8657080689c2f16643e24e1582d221f2709c10b01ea0492708cb690ef5383e334878e927f0ba43d54919927e2462706c2b9183d382e21c837a9c13136c5434e078fc613243b64e058e721eac701cba5128138061d4861e9bff05dc1524dfd85fa0d5242cc6a10e811bae36f88588dd31ba402f86ea9bf7183c30a85f3072537e60c7829e8ddb017402d86ec9bef0f443244df592e623fc2b087ad01d6170a6f9c3d5091a126c3b44df185ce1e7c11d81e89bdf162c2c480609bdb16142c380609bd711dc2884de9895e1bd46f3c6a50e6d37963be8b690c69378e14a8291020602aa58bcb171bc300b43124ddf88d2132a6eec66f19fd324626b8c90929f253c3bb4ddb82ba18825fdcbfb07d9303e0188c0e9bb300a401685029baf298c5308a6515f3135c57c4dd584c2292a58fc38f163e183457d89529ba305446e88d4e9ba717bc2f88aba9ba32dcc13f4dcf86ee10fa698caa10a2e29da579c62f15e618324afc7771a621442405ca071b7a285c09b8a13140616542a2880b13fe15c44fb84d50ef636344ae838f12e227cc4b787a90d6a283c49ac6571b59202e6de8a17026e284c501807f130615142d0877b12ba257c4b8896112de23fc3d687a90b82170c65b8be301d6080435a86ab0d7e2f4c116804f0e26202c4b489349b9b098413f4dcb89d637265c186109b8f36dc2884b79871e0f9c5bc84ea826f36f409b4d5b89da334e05885c2900b170c2ebc0b11a4904de2eb8a0f0b2a04dc2b889ff100a334c3308a030f3a1be2669c7df1ab520162eb8a0f0a8a165440281370ae227fc6698661140e023c04685a11b8e35343b44dc78d92282c697c705196d334e6e289f3142e281c047808d00da014c0378055140617bc3ce8a0b0de21cac35587691a5e334a6e2c66d1b61335635587a88baf16544028a0719aa285c2ca85450bae246c4b8896f1b89175e4028a070bae27cc1e28dc70b29175e2a28805140e285c09b85d71a2e280c2f786b51b9235cc1be8ad58c1a244656a89109b93201450385ef0c5e246c4b8896f1b9135ce047808907720f146b94dc98a8a285c6e28594922722ac469c03707dd175e4028a07026e145c4f983c50b2a15c44ff84af0a8a175c1e28dc88baf24644bd88fb11560fbc05b85c8826f285c4028a070b2a34ac047808b00a201542a289f70b2e13542eb85eb0a3227cc1e28913140604dc50788d31b9333546e3c62f0bee247a6e1c09b12ee2e2c6924cd58dea247a469c4d500da270c48d897111a613b404a809b13ce27ac59b82b70f1e0a543348163033104de50384d5078a244c501808f011a19843b7876d0d421b243798a0b0bee04dc4b8891b0c5d04de469896f124a253c27584ed0f5e1a543bb838b070204dc0f98cd49227023c04685ef071e13ac46888d311ae25ec4b88947123222b4489862f07da1ef43798037141e278c337876c8baf2014503808f0112270c03785450bae1f745078dc313e6371c50185ef0d6a36543d483b912e6102c4b0837d122218326e3c667082610441cf83da9b8720145038a0f0df616542a283c51b8625ec4b68dc59aea247a6e1c9190c6e1f1c0bb8317054e27aa6cdc193054d30d6047808d0e2a30d268bc5171b35345635a838f19271ea45a884ea91ab258446a48058b2a1e742ca854514162014327865d0caa196c50189e3141e27cc2f886a31a2a15ec4fb84d51925345635185f1142e16542a287a912e625bc4b08971122222bc47e860d071e27dc2b889ff095e3504575c0371037143c1f74805900a1e343ef8a0b0b2a206c4fb85711a2a27fa40dca0b100a206c02a805109c21f842cb481b8b2a15d44ff8d170f192016402881b0fbe2baa6e0c7a113dd206e6de881b15d536fe4b0891095d701540298dbd0dde01b4028806f0e4e190c6df859709ea2baa6dfc9c300de14641ea837515d7187c37c8a0290371e3c50b85950a8a206c6ad89ff0ae227dc26a87a912e6258446a84ed01362baa6adc5a11ab536f63cc8594904f25844134dbb8fbe2ffa6cac6b5185a34be6b087a8923f1e7450548dd92e6229e4b088ae9037) (ReplayFast.packedGroup 6 0x26c1418b7d1a490dc6743837114ce298c4f68a3514ca151c26b877b19ca25744b28b77118e240c69285310a5e1f242e0809d1d390dc67438e8b06e20aa43bf895d12b625945bb8bfd172e240c3e483191d2609843fa8ea3144a289c51089e11446136c74d4ea38f8a2ff45bb8ea3151627d454384db0a2223942428e978be63a5a751c09b050605445528a990a8e3492750c2eb15d10dc61b88a931376284c5568a2f14222adc5508a71159a3a245234e9f91aa3292744c4d70a8e054415587c91d3e23fc47e8875118e3a246e64e9f8f920c6413085c10b862f4c08c8ad706b222e41748b931b9a11144388893112e14bc2f985f108490dc61b88a6714c627b4532854709ae1dec672895d12ca2ddc463890309da14c429787c90b82170c0748e9d818e11d41168e99977a2b5a1b8c3711d3228945138a211432288c13084db131227843e483190ef63a6e2a3895d12ca231c47289030a5e17cc2fa85c108ea2b6274cc2ad0ef625744b28b7712063a4a1b8c77f12ba256c4b28b7717fa231c5cb89030f921f1418c8e9304c21fd41b88a25144e28844f08a2309b614442a3852f11ca121427583651d2f17d456c4e93947228f451d854709ae356a1b8c77f12b61f2418c87c512ca240c5cb895d118e09847498a8b14022a9454c84db0a22151c472852f090a17041b8868d088e3a5656b88b908493a4e3bf895d17fa09844b18bb902a209fc1748e9186ae09146ff81a89d1f1dfc746ca1b055a28ca745c7c9149e294c50d8a3314aa294426a82ad04c205442a3877f12ba2ff4463827f1d130b3c2984e878b42169c54b4c6d98da2ab2742caad0a962a82741c48f09321042740c9b9155a284456485c30b82046c253c4ad094e2b7a73fcba719b939f60538e7b86160a4a73cc2b1143539de52c86ab14a939d61588037036139ce08781249ce31bac03083ad0c4d39be0c8864a9cdb2adc66e8ac49cd7195c3214443892a110a6f0c49907b533e62fb8cf896132aa42a58a9c93bf296c6968a5893bb1bd434949db9ba61aac30649d98be218324e6c9cd15861aac55a49d7805637822d9c02b00520a522d8c5b300f216c24eac07500e216d24e9c3a7081527461ce840a939f2c2455449cd8d4a1ad455949c994aa2704519495792ae27243d449cb8a06041427e49c98f560bbc51e854b147525fe00a897e938f0bbc35a89c1184e1eaa4e2c05d01b1270e01980310c95256609f8958938305445964987923a2f3c1e285110ee218d40bb82a514b525fe052897b852a0a4c108816e92e30ec427e495792ae1ea24b5c5170cb61e4a4b4c51712c3199c3c94959840e05b24abca670a9629924aac14f164d25162e289450e81006e4db801a92a7267c4a94951932625424a7c9bf129d25364d3894c928f26ec4a34939936624e2485c99b121524264c78908920f26bc48349059356241247cc98b11f123c64cb88f091db268c476407d930e01f2474c98711d122464c28890805f009c017403b804e00ea01ec027007900e6040803880fb25fc03e4013802601f2008c01100f9003e007807c8037276c00d4953939e006a4a8c9c90035253e4ef801a929b274c00d494793ba006a49cc9d90035242e4e6801a9213271c00d490793ae006a482c9d5003523e64e2801a91e3272c00d48ed93a2006a474c9c3003522464e0801a80e701cc00d407180e2006a019c033003500c6018801a805f00bc00d407580ea006a027c891009d001e448800680d323e403448cd91f22332408c93910211fde49c87f68fe724e43f948a1927222823f7c9590fdd21164ac884490472564411480992b22022300c96b0c01239e4b588f0917325ac45c485d92d62172444c9691111216e4b4885a9133258444c483d92c220f2472c971129d20764b8881c918f25c4474487f92e221fa44bc97b112d21064bd8840903f25ec40f489392f6239a40ac893102922164498884905b224c41648c5920a23b2461c90511c912264a3848888b7251c22d4373928e0dca09dc94702751dde4ab8776918325543bb489992a21dda44bc94d0eed22564a987768c03241c300486f92161802432c9090c01122646384889083230c244483f918a122222dc8c108b50dce44c8372907b225c1b9481f912a0dca133c86f04cd080e4328202827720fc09d481d907a04ea40ac841027501a640f806890232074034404f902a013a407c80f009d1fde408804e800f1fdc00347f38fe6001a3f7c7ef000d39a62f88b1e964700b45914af38bde2bca733c77f155937ce0198df29ccb0abc69c4de58bde37925a1c30d1685371628b8dc49cc71bd460046398bee18e26fbc6511bed39863348bae98ff1f6c63f424d810a0932127c085049d0476041811c813f008404f424b810a092a0acc02302b10556011815482af008c0ab4395804a0e5258ec02516390e4e0128392873300941cc4397804a0e5a258c087096112d604384b48967021c2594039803e00e272fc2c110f9385615f8e1496671f545994ddf811e377a61ac64d186931e60168c78993b197464e4c77805a31da268c08f09a10f6e01983da87ab00cc1ea43d780660f5a1ecc03307b10ece01683b289a7023c26944cb811e132a267c08f099d133604784cc815300a405440ad805202b2055c0290155097e046825e807700bc01d403d805e00f2092c08b0249)) (q (ReplayFast.packedGroup 6 0x9f45294ecd8cce1e3275dc64f0cce29f26c0ce871b023b3275cc64f0f1e0aec5284d819b021e5c5158e1b1452193c3c782bb1435360675c8ebb0c9e275c3c6878f1df21b6c6c0861f075a3bda77dc49b07a93be634082bb13bd3bd61dc8d4d1ddd3bce15d8a5a9d773aec2fb89af140e34b455e86db0cc2187c1d68ef70f193ae626d8eb91dea1b6c6c086610c3e275c1d68ef318123bde27a8b930f813bce33086db0c3e0eac1d2837d1de60f5c77b83c50a22238c45883e70f8a128437987649def3bc428b8d170756199c01d840e9de31e5c53f4eb98f8a3ae437d8ef31dd7193c13e4ebb89b609844af88e5112e23041dc88fd10e223143e487c500023aec37981451dde3bc47758ef30df63bd63cb8ac29de71e5c55d4ef19a5a1c147758abc9ddf193c3214eeb8db619843104ed181c23a1c7688aa3155e29245668a311c63136c13082ad0efe25745fe88c71c622392768ced1147a28ec3cb8a431dd62914776c6f719c93bae4c789e70f2e290c77186db0c42187c1d68b930f8233946f786f304161d9a771cce50dee1c14522864d14813b6e1238ade9da33a1c7718edb1da13ba65f78ca09da31f143798797145617dc6968a291da228b276dce871db63b8a770c3a506f53b6e77088c717fa1dc43e286f31db60ab477487970efe2a744ad85f71a5a2e5c54d8a9f0a2219347114ee9855a1fd43e483190f8a38c44fe8797155217f42ff870b15b138c615687f50f920c643e287710efe256c4b28b971206144475a836d090a38c2771c2611dc628bc5118ee789b63b964728cfc9dc7098477088e509b613744d089f915420ab43bf89630f921f1418c86f30f2e2a7469687050e162a7c54d8d5f0c9a1fbc322814703b205dc09d4ee192ba3b6476dc7c50de63b4c696870515922afc768c6db0c9a187c3b2864307560eb4762c48d0995038674380e1157228fc54c8ec51da22ada76ac2470e7d3b463e28a5505761e5c3c78ab31a5a1c1455a865515613b1626d8261154a280451389a91db225744ad896517fa231c4728b97120614443e487c5090a0db418c8e319abe3aec0a387ee81c30b240708e871c623b145518aaf14922b344de8a3109b63b640a88ed49d9f183c56b86ad15dd3b167438ecf147a26344f28a471476136c762877b19ca25744ad88c711ca2e5c13285110f92121418c82d91abe14d41b587ee9d9f3a1c1308ecf1da23b6c4d089f914462a840a882ad1db225743cb8bf917fa2a74307827f1dbf1f243e2870b0d5a1abc1768edd86322b7a76dc26109b6225c4ad8edb0ef628ba76dc26109b6225c4ad81511db226e413084db0f922304462889710e223ec75d895e9db30ab43bf4ed19d9e3a1c2f88ed11daf1e5c54e4ed18be23b4475f4ed592ba256c4b28bfd118e2e5c48185111d761f22769c79715893b460a885f10ee21e5c3e48ac513620ab43bf895d12b625945fe88c7172e240c75d85109d9f09845128a97155a136c156877f0f2e257455485f111c938c67438e3115463b363cb8ec99d922a72765caed04993b263e28d2d14a21c1454f82bb15363ace32a878e9c63136c7598be91c623a82763c7c51a5a1c14522865514813b162f88ead8f2e290a718ce311d593afe3cb8a2a9c632f8c0a8826109b638c444b88c112be23ec43888c500023aee75a83190f8a12143f48ebf0a9a152465982eb1d7938c60a884db0bde17cc2fa8ebb142a26f45608a5f05761e3c4b58655150a2b2c25782ab006e3b0c5fe88c71b9a0ba417582cf1c621f9c176853108b232ca761c85111fa06c42e38ec1848a04641ae4ebf8a620b3c75ec2ab1b993aee2f88bd91d731e5c52c4eb78a2e0f2e32d878c85bb0c643e2848505ba0f2a75ac0870106171a759caaf147a09843cb8aa90be2257c6968aab14a63ac615d87910f1e145c53c83c50caa2a9a070c0e1062e0dc274cc17d02f62b624fdc9fb0026003c00888ec9baf098447243719d0e1f22070c0e106e10f8e4498b0f191e1a52070ce8707c6299c53189ed14d228d4532854709ae03845bb88c71a4a14c4297809d0f921f14240822d11533a6406340e194c6299c53284d70a8e27b446f88fd0a2217042e187c90f8a11dc11687f9102222a4467883301c214c447588d51bae13ac75883dd07221bec25940e181c2031a758ca6314ca135c53385471bae13ac1ee838907950f8e1f18ea197b228ca1f1c3e31d413abe3cb8a8e9d432f6452743e39d0e0f8c5138aa51532151c753854710a223f42e1811914aa0aec1ae82ab016e0a941228177035d0f8e1f18ea11d5b2f6450d4ea19d0e3a845ec8a529d531e5c5544ea189ae151c75488df11fa14442e080010556021c23b815109ae3ab42f985f51d46234446d889310f614c42978dcd018a111c7504ea38bea17cc2f784eb071e3a8a756c4d704c23aae4608b8b194d3aa62a38ea796ee329a752c47d1d470f2c00388a887c73a1c54b8a2315460aac26a815113f6268c4fc89a11d46214446f88fd0a221f243e28a510632121415d87f9054a233c0bb81a9035a09141ae835702322e4c2e384450e660f8c2594ea384c22ddc5fe88e5050637342f985f5013a0bac3f38cb31d3b156474dc39109d53a263f788ba86e33a1c1b88a93155a28bc55b8aa1159a3a245234e9391aa329a744ca7104c2151c0a88a11142626ec74482a91d17) (q (ReplayFast.packedGroup 6 0xda416f827b09dd3e467c884d909d63e4e1b488e49f231fcc3f788331abe032411382e49f1f1dfc4ae8bfd1eea2ddc3e287c70b460c647c6c7e91abe2b5c6598f470fde0e1626c838509d53e2e1be86269f132f4c2e04f879efa07727c2c2e11eae0b7a7c1c38f0c293e0655a86f715653dfe1c784f29efb13647bdc5fd11313de604d82849eef135444c4f7584c20bb404e82809d8717cc3f740e981c23b0c3cc80e8821f043c1ad4f6d8026003c01840e98b4203a278dc28101c60b8276fc037035d12b634a844d0d3103a65188acd1dbe03a455c44a98c4a187c09e8f1a81d328c4156877f0f920c643e2895d17fa3d144b2890312c622c45dc8d9710fe148c50a82611eda12b413f8281028e025407484a9158e3dcc56b8c470e022b047b38aca9ee72ef442e8f7183ba3d9606482e289532a544de8a150e163d9456b857d15de12a428240e98f920c643e28a1501be03c407180e91eca0b8c2e281dd17a63dbe42e8ad6895b297c3e4831905d20bb42564f6d946205147b086f3142a34b4382870b15962b043f4864d10ce19141268177035112b63e483170f8a12b462387010e162b045658ac71ecf1b247b144ad952a26f450a852315ae2bbc7b38f6d158e12a431386a10d9215b45658119095a0d6c1228740895312a454a4f6d8de626fc69687051eca2b2c56080a30c9a19143128193074a00c27b5c6d50c4d3d9e54a8f670a0a12a61be83ab150a12a47b4c03707e13d9e2be8f611ecb285c4df8d2d0e0a2b2c56086eb1ec719343104edf959a26f450a8edf1ec31e745634f5f8be21ab434a4f3382a217bc6a787111e653b3e2f8870d1d9d3d760a88b3b1b993d6e0a886149d87038429187990b423b0c7838ab89eb32b2c37d8ac09d8728c41558a31152a05441308be3062e297c15d87910a2e2a1401b8ec3050621dc5dc8dff03593b0e54a8a5f05761e4428b8a85006e3c245f1831702a226f450a80971eb20ba46e6887717fa2ee44588ec3035a33bc5e984af1d322b2c32a8ac09eb30d641ab8119048a06c4428885717fa240c6e682eb0adb26f450a85c30b8e114402788f70ad93d5e1138bc09eab34ec5474f518bfe32fc7a88ad69ea7135c3bf895d16ee231c275852f0f921f1422484811db93d4618c8f4f8e1a1f1a7a6c7150c853bde77b87c50c9e19847a5caa70df62aaa7a4c37d09dd3d1e2ae855915dd3d161568f1384c23c4a7a1c2831e831dc427386109e7f051c0a68cda9e7b22c44144f3b8a8e135c13082ab0136329446888db112621ec29882cf05013ce61558b7f81362dfc6524f3789b21f9a79acd2d145a286c32a827c9e67184456b845715dd35465fe8283012a231c2808d510a8a1dc42984f318d8e013c4994edf82a217c4156877d12ba2fe45fe860f1dbe3732797c4af0dee1cda796ca0515bd35465fc8bfd0c223544141413b92ba04ec4b14f2b8bfa3ca626f88e482772c0413085f711ca137c74c86310e12357c3f781d9028e04ea793c7e911353c962a48f2389521702790c1450c413c7e312861f1e37084c0b64f19990a132a789c2eb029a09fa771c1b1035e04a40c24ebb89be2b6274fc2bb1499360656184af14fd34d601080230505038674380e11b0234d454a8aa3155e292451884d50a8e297c74f8acd055a34e274fce9f04f934d675d8e871dc61e5c69a8f1314853c5e5f78ce69e271f146968a330de61c145228f17148134d67438ebb1dc61e5c78c84db1a6a28945568aa9055a386c7338f13154d3c665438a2315422a7426a82ad1c361dfc54d8f1392b62e5c2888f0f9c4a1f1277ac6f30c8534d626d8d350c52386c7894d3589b61f143798f0f1a5a3bd478c85471e3634d436d87650c3e12841be85c11897312c2754d358f8a1bcc69a8a2c9e3b308c4ad4f1b94ba3c5c5644f19949e2a4478bc6db0ece1914310825b032605b277acabf1dea28a455e82ad0a8e1b6c3b2877f0942259478ac9030b813c3e3e286f314562b1455d8d35855a1dfc3218d3512b53b8e7878a3d14763b8c7564f0f84c23c5426d8f0f155a1dec4ae895b11ca2e5c28887c50c561e5c5538aa90c9a34b45554f15950e2a8426a877b12ba256c4728b970a221f14315879715362a743268d2d153d3c3e26d8f0f0c52386c3cb8f139dea3c345624f0f89b61f143cb8f0f0c9a3c442a38f150ca21bdc7894f158a8e39945644f13958a29fc6a48ac29e232a3c6968a909e1f136c55f8ef51e1b151c7324ec9910223ac64782de9d773a1c75d8ec91e053bd65468e1b151d3b263cb8e871d923bdc3cb8e871dea386c782c27d14b13bd626d8e871dea237c5bb827d1da2293a77acf0509b63bd42884f0b832e006409e8b169e0b09f452b4ebb8cc2199c75d8a39147a28ec7828a45146e13542a385111ad335a46a04ebb8c9e198475d8a9f11662a6a75dc64f0cc23a7c55588b3154d3a7e26d86670cc23a7c7858ebb0a213c2e46f8b770f8a1bec5488ed18136151c2764ebb878a22cc5404e9f89b6193c3308a8d1d762af42a38d411d3e23fa6c0c0e11d0e3b446c08f079e0e3c2613e8a5e9e0f19843278f01959622cc5604d819d0e360451d84db1e013c16327866714820f1451b4f018f2e290c7808f0384fa28ca780c6610c9e199c5228a41146e3bfe37b8efd8bee3be61e28db89b033a1c6c087971552386c553864f1def) (ReplayFast.packedGroup 6 0x3c8a79ac5a113c20984804881100d22b5c419884710c63cd472188751be93cd64c489e104c20bbc806897312da36fc43a86fd1b9a0324171812b03e2055c0ee8aef071a1a0479a89daa01b26244f082ef1ad61eac2af900b15dd40262d090090f89402e35e86c1145a198451350098e021c3c51686551451401e29182af200b26244f0831904c20bbc3bf895d174a2ff443f8d6b1c921eac6e6855f03fe168457787f71966204c3e28ad71066216c498880d0e02032436282e30296077220ccd3301c20aac20c4fff95a61eaa7f9c66104f93fbe12d876e9bff1c1455f441987760c5c20c8081010a27a415d85a11d6a23fc4298dff035d10662918fff017b0bbc13088750502390c6e681471e2634d44298319200a25d44b6897712521bf448184190f8a02f47ed8cb305c6216c7f987e8817b1f1418c826105de157c1c285c30b8201a456b80bd094e21344368fef1ee5106618c826105de168c3e18d5f15ae1fbc5778f7308321ac42fe8692a00b0bbc13088751c8627047898d35063235ac3d5855f1966204c3f489310b461f1440687010d89400e34481dc9fff148c44088ff12e63fa443b8871177200042d087c5172e0bbc3d58d6b0abe392418c8523101a3fec5e984850e02171c7ff90018f3a29627ffc319062e0bbc7ff814d03f602dc62181a69fff09846598813101e20bc4368931049a1b140a88511016e137406481a70fde04c41714ffd8f3a2a3a7fdc31910222b5c4198d6b0abe0bbc3d58e4904c23fe65778ff783ea3d927f4c97304c234d47f243bb9fd225cc5f783bb0efe28421ddcfe912e621d44bb890312da1bf45f788a710a60eea7fac3ab0c453fce38581dc8777098472182ef1b9a051c13082811e26148c7f985450abe0eea7f9c31904c20bbc1c2806915ae21344368f730b42170c3e28d2d017a3fbe382824d030a06ba7f4cd6b1c9215142af8fef1fd221d44538bef07753fc62808a9287773fbc1308d351e260bbc140809515de270418c877f15262adc56b850506fa0eac54184a3006e3f841dd83e89fdf09841778a1113ea3d745008fed8102021c3bf895d12c62ff44588281012a14141be83ab1fd70fc44f84fe980020c642918fe510f6259c3bf8cb7101a3f9e3ce8ac49fcb22046b5855f1c920c6413082ef1b9a3c4c7ed814715de204c1718ad710c6168c0ee880d0f893f8e1d584fc9fc337347898fdf828e2ba27eec3a509f93f6e78987f7106603227ebcb3b1e8934ce0708d3317c63f445128fd705561f1c7ecc26105de1c0c388822715562a9c16f86551102221443a89791b9a27043d581451ade2a927ebca2513fa269429182ab1fab2fac7e9c26105de20443f488331fa635ac3d585630aca32cc3f8cf1303ea1fc44384fd384c225cc4b688750dfa3f2c1704fd1944a09841778aad055a399c4ae8ba510fe1eac16f87c70d0e3f3e3ce8aa89f9b02741424ee98b46156c6b5897317de3ba46508a2e9dd3148c7744fcb9eea0322774c55b1ad625cc43a88d504c20bbc5d680e9055a284456b8bbd0192027414284ed028e1362074c55b1ad625cc46a8bad12ee240c5f7887505de1dfc6e68f751e2628440a380e89a6703847748fc5144a294c1558d329f932c0444a4d338576138413082ef01360a04438887910f62e2c4bc87ab0d42135444b84ef06fa1814552861f1a661e425afc5ab16bd3f1e2d58c469f8b156c7e0cdc31ad53ba67e08a25145e156c6b58ee912e53f0618c85231f8226944fe8aad055a399c7b8c2ad04c20bbc4ae895b174a2ff443f8d6b0f563d146e68f75050211640a384e51966203c3f78897105e216c2fe8f709f8707741714fc185563efe2ad8f899ad625cc43a826105de2bd2074c0e9070b168c7c440e98fd20e1456b40e181c203a43cc8a489f7b129c2e04fbb99663ee61c487e69f6f17c45214fb5948a1bec5204fb394861bdc5224fb18b4228f27d7c7e915ae3d1c7d784d91a6d3ebe04c838599660e1465f4fad890a14423f5cfa9112e184413287ea9f5317d42f98cbe81d303840748799155d3e363828aa89d831154277482995561bdc55440e981c203a47d48a311f1a2b3404d82ab137a28541308829050221c443c86fd17163b040a88147029a2ae478385a31f322b5c18c82df044e1f1a7cccf47194a136626c8cbe9d83026c13082ab1f1a2b34414828110f22fd443b8bb917c60c5c52f82bb055609f47cc8a85006e31c476081b09f33196c3368f8f95822d145654e9190f22fd45c5887711622bec04d8037071e3e6463885bf07e120a604d82e91d22054455c882914be09f4330864f1b332b2c5b88ac090530c5c52f82bb04fa0d5c1ac86670cc2193c1228119150a2b2c5608c71095e1bec6cc88289d230aac04d8261050621dc5dc82e917c60c5c52f82bb1d213e3604d82ab137a28541308523194225745fe8f751e260a0c0a38f911f1e0c647c6870b1ec13eae0a081e69f531e640704fa7850617c45db4fa5902e34927d1c8e5115a246c1f781a30c693e8644b8d209f3f0e3c2774f9d92ba2ff46a24f9b810202140d84f99871e13ac3b88b289f2f088411581a89f2b2394277836910c93e363bf895d16ee3e327c8c77f0f92168c3e3895d17fa3dd443f8b77028e008c1308f9110fe2ddc0a6814702a2008c13085591e8e3cfc4098ad711ca1c34388822710ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2bbc2a48ed69d9f03dc04880a89c8309847204e3582a23b3a0e9c1d3155e38d45564e818fb22aac6968ea89c6b28941568a8904c202e404d8ed912ba2ddc5fe8283028a054455287990f622a5c31384d71e9130361308f84977b3b1c7c8845115dd074e05c8bbd1c6a074c5118a2f1442135c78641d38f920c643e282ab03a62a544ce89f515262a1c65087d901c225744b28a9117fa240c3808cc71d8e2bbc25385490b81074e3e48f3b03a62a842ae8559181938d62ce89f914462a1c71a8aa0977b02e42918e810b421f243e283191e7e28c44f08989145e28843ec8a2d0e022b5c5de8f47055e328458282eb04c21dfc6e68fcb12ba07c443f82e29e7f3cfc3cc8a949e7f15742ac8c0d159a1f645648d2d1fcd303604d82ab0f920c643e28261194203844ae896516ee2ff448187f505063ad40a88147181a204c623870b1e7e3e52720c2ed1c813e667a38ad69f231f0c763873708b22bba79ccad71e2f21740ee4e9787720fba71ac5a3181a0c6471a4e818a46098405c85a10f920c647408a3113c226245178a21055e328404d87d912ba25945168bfd12063dd414085c105d6129a740c7c906320aac0e98a95133a27d45498ca101c21f644ae896515222ff44818cc71f79074e15587c906321f14130809b19a63a5c56689b90fb22b243808ec7177a3a04175814d1e263ce443884d90dfa074c171804b01913a064dc82ab0136334c74088ff11aa21d47cc8f03828e0a0a74bc2ab0136334c6508c0d12ca240c1c24cc784c20bb46634e3581360aac1308ca112ba2ff47c8828299a7021c04180810b92030441388fe981b026c1558261194203844ae8b7717fa1fd414181471f5d255e156877f160a3dd2070c2ad1fad02e607080b919a6303451e8a3b0b3a152c4f2898d05921f243e28f0314660c648128a3f09b63a5c4ab87ad1c6a0bcc8184c0d9432291c6068ef79e2e25ca606ca3d14761674523854b13ca26343d682f305621df4606902e9dab1c0c76a4ec786322b5a669c0b91dee28f42d08f031d8e334a81acbd3090a0fba818c9e5131a1b0435a9030a0671b044aa503195de291456b8655188e290277bc0b9148e03844f2898d147a2864158877f12ba25945f78ba5120616843e48df5063240bc2af8ef715ae2bbc17887ab0d66334a817c7c906321eb43d485c1070a0bc42298ade9d2f25cc4b688930a6214bc16c84811d2e2262813c45d0995409613e86610c9e3ed280ec9e7001e004c00889089def1f143858cd29c6b1afc35d8a3f1fe62912669c79d1485106620b852e8173106407080bd19a62894511854b0b3a35ac4bb89030172170a669c2ab0179308e2ad8e34817b106413080e105de02f45128a230a9616746b5897312ee21d44818cd3050102f620c80e1017a308c1b84eb192ba21fc17085270f91308e54b8a531e363fa45448e8709b63bdc55289c713822aac4388eb118453fa613082ef0aa2409278dcaad16762ab46d282ef04c23c4c5568f5d152e0c644fe89a50592255c6b584590aae2bbc4098ad7126216a40238fe11e562f5c36240bd8832038405e8b9d13f2268478d8f570f9102f681382c9063240bc3bc80bd10ee21ec458897912ae35ac72484590a9626844fc8a5105761e44698803710e62bbc80e40bd863209841778d351b9a3c4c0a380bd0a9635ac4b689771126240c804859d1d6a40aa05ec9f9017a3fa2817c31904c20bbc814854b1ad625cc4b6897710ea2fbc44989031a6a373478981470efe2844816d009205716741c285c115ae2bbc65f844709be14ba814caa11b4a27e44d08b3b1b523f92813c26105de409c5ce89a113f22a1c2ad8d6b12da1bf416f87c717d6089c7e94c6b8ab635ac4b98bef0efe31ac3e4502781d23efc5438a4f0a9616746b5897310ea27043e28a8b04fa193c3308a8d0df62a42812cd6b204725cc43a8af481d303a45438a932043152c80f40e9863203a280fcda51ad5407656b901989460f041f7439986ce0e627ecc4a307820fa2699c59f15ad1066699852301c21064512901905562f064fe89a504c20bbc8098aad203625cc4b688750dfa0a0417087c717d6038c7ec8bc0a03709841778d6b0f5611643f8901501ce03c4170828110ea220280cc2ab14a60c6454489fd134a09848098aad057609f43c8851714f200dc80b897310ea229c78989c11c862a9477b864f0cc216ac5538aab15ae0f1457784ab07dd405e13082ef1ad61eac22c8873202a03b40788e431822030280ac5670fee23d2439c14d1e2607ec43981b0a027369417789fd134a09846b587ab1b522204806901181e2403e59d8280a01b116413082ef1fef159c47788f7105e3fdc027441988322f8a805c011128d3c6e13082ef1c9225cc4b688750dfa3c6a804ce49184e390a7abc5a304c20bbc804896d0dfa0b8416f8f570f8d40262d182ef1ad61eac2af87f115de204c56b89310f8e0984177870d044e1c0c16f86c5110221d44e047f184c21fc2803c9f5133a148c54982ad0efe3cd613082ef12ba2e945fe887f1ad63924170855f1fb51066699852301c20c6420c8a211436401c51782bb04fa1e4428b8a1f0b423cd480485611c92046c4bb89030b8540264f0900915ae16844c4826105de40344b9897512ee21d46cb89031e462bbc80580b5050a054c0fb8a271a0219845164f238abe) (ReplayFast.packedGroup 6 0x88411581aea0a71fa46af8867064e414477143998f9228f42d08398a0a309340fd904d85e21eaa1ccc72d148e28f450c904d131a27943bd896512062fbc6fa895b12ba2e94817855b1e461f145cb8963116200dc7c28ec720a23b7444e82f1078a1eac28883ed0d820e62826ca190f8a291c158904ca0a31dec4ae896517de2e944818df5205e157c827504d946e291c51e877d12ca240c4ae8ba517de27944c68df5205e157c2ad8a39209a1c3c76e82f10f561a843608d85147d41364c689e50efa25944818bef1bea25745d2902f0abe258c5dc86f306321cb45208657209e300c826864502ee02dc0d681f71d95413e18c87f91dba24f417887130d661eaa826c6f3180619140bb80b7035d412e32786209d5b03a451e80b914921f6452285a11d5941262fd817b0c613ab66968eaca08f0ddc22f83b0a08b2274577814f1bf5410e1e283e6901320244075007a00e0f9a820c09b1f170a0c27981451f1540fe26b84eaa04b0ef4812503d812a14127e9c21f035d334e2bd85009783227c1c941d38bfe1fba074c0b901d21f7c0e980b901d21f545578a2513fa26945558cd317822a245f587c70e060bbc13082ab15ea21ec4bc8d6b0aa23f4a801c13920052f061558bc0a0773ea43074bc18f9213845e085231d0d40e6130902b85de2bd27fdc81310c60bbc1308ffa9e2f0bbc43d89790f8a35ac3d587010ac6159435e8edc99a703a40e98a5305763144529498795ae1bdc78b41d381d202e40e9898719a628842ad8d6b12e625dc5e789030fbe28b42d087c51a821bcc37d8a1f1452196c802d0050c854026125874099a7261c07480b90fbe074c2d08a2d14360aec6698d6b12ee240c3e28d410df6287c4b58a2899a7152c5118a2d1a5a1e74515498783a603a405c89872056334a7abc6210c4e199c1d74cd385de09843e4903919a5309e6138d6a99a70aac669826120122e744ce8f56a073156c6b5903792e621d457ac2ab15e940ae3ef85a1205540d6613828099a727d42ad809b19a540ae18c82ef04c20aac804903512e625b44bb88750dfa224c4818f15165a0a0478987c5028e026c4fa8a911a5a1c047638edd1ee61554815503584c20aac80482ef1ad61eac2af855b133a27d454886bd20632f5c76e4ffb965a3f6c7fd502d8756140a812c4dd0a21261e2d089869fb3092435e87389e2b00840118284930f074c07480b9130e1f7c81287c90f8a34b4380831904c20aac8048fd910ea000478984a71e2a152c6b58d570b813c564fc8f14a0530a046b580950a8a1402812c261055640244da8a0d153e152c5ce8d6b063225cc4b6897710ea224c4818b2d1e26051c81550218e060774431881320271e7450444a7810e129a803cb9711553fee171814703b93f961778d6b1c921eac2af86c11965261e29180e901721f7c0e987c50f92261c52d899113d234b43808f1510ea3f624c3c2bb0556098480487c90f8a401c3798987138e34b438086fb1fb221d445380011e2a021c0408a0513e2280474b8eee9e2b0aac59681471e260bbc130831920123b1c2538f251ee6157c78a88829fb30c6413082ab20120bbc47f89731d6a35ac3d587e90abe1af40008cb2930f0aac13090090f921f1480386f3062e26d45068a81006e3fec7f28875114e2f3c4c38b2d13822af40a28147156a3bbc31283b906fa14447ec84dd1e693f9650689b51fc93fee50689b50f920c5c3e28fe510ea261c4e08abd0c9e2ad27f2c88112e63f9443b88b1206a3fea803c51712d6258480389c70df62ac2803c2ef04c226d45068abd156a311c6e88ec70d7e1b0457741d381d202e43ea81d2a00b0ee47ebc4d50a213f4637d873683a716843e4831714be074c1504f258556331c7898aee9e373c9456f4ee98a2e3f8a0e9c2bb0faa297a074c1d31e3628bc15580e898d71b2430f40e9955a28bc17782611fa203a45498c6b0ab635ac4b686fd05c20b7c3e38ee90f913f4650889b9155a28bc130902515423a145ce8d6b063225cc4b6897710ea224c4818b2d1e26051c8164f35997e3b1a78dc1d31e6a26944fe8a25055a3c6c2918fd71512399c7e883191ee13c6e78d83709faf1384156852320253cd61578f349dd3089c7744f3583a63cd47eb902114453f5e291900517c53cd60e98fbf1e6a03a45ce9007150d3efe2ad901e87772e9c6b540e981d23efc1dd4f3583a63f5c2ce902520521dfc4d089f91e69409627083bb17c53f5e27087c9077640848144fcb8f322b32786c64d0db61882244c54d1e1910765778cb315ae1f9c380841d09113ef656285f1156d3ebe76c8acc9f2b13f47f1837d0ffa2ada740c4af1a8203b42e341d383a62abc79f8e808d4f12ac35387369e7f1e647434e819d0202e2786c0c50a6138c6298844b0a69074e2d081d3159a02e43ec8ac90adb34b476941d39e1a28c42d081d30ada38c4551456d94620ab4650895d17fa331c270896512060384291856d12b62e5c3e487c5055a2ff44de8a1504c21e74563870b1d8e02c479f4f91806e0fb271ac70b1c693c362d08f0d01721f6475fca2d1a5a3afa7c2c03720693d260ca864a9e8f2ff479fc283028e3cee65f84dd11ca0db42884f0d8b421e6405c8f0d1c621f6454f42dd8c560b72786c2ad194225745fe8cc70fea259448180e10f8a1f2469687011d6a0c642538ec70b82)) (q (ReplayFast.packedGroup 6 0x3c4c13082ef1a6a390c85984db205225cc4b68bef11261e0c5088d5f1dba1fbc2aa8418a05309841779028a1670c6455089f90f063b1c4ae887f1ee540b656482ef04c240b45488ed912ba2ff457a502da16640b43e450b3855a2cea816c2ad05de3d7455a8a0d136a0984140809520ea2a7c827902d1501413e26d82ad0efa25744ad8ba5172e35ac28887c501e215541e282dd8782413a09ac2dd026942c627790ad97162302855c2a90f2115b626a8a2085bb001c75082dd0ad93c4624584cc85bb0b747888aca9e7b0fdc1ba83b09e231f8479e8f10a0eb15c42804f3d937a28542dc85150a322a54542809b0b56428456b881110763cf443c8b8b17ea329c6388fa381da047279ec09b05563dd4792811d09560e2c6388f3d1ed10b7616e8fa32156146428a85ab0b4e0aac2dc90750dee42b443b887915f6365c5c58bf51afa428c8508a8b14f62b5c04d8ca70d4e239c63880ed0ad542b61308d350dee42843e390ad02a235f46e690af921a0b345878b14a15b28045458a7b15ae3c9478389430d4d41fe5478a7f09aa3e7e04d8f9e9f470aac85585190a2a1f842d585a720ea41fc37b827d0c9e42b448d8bfd1f461f1a856c79914ee300454d4fa3a12a41d43cc82611a6a3c4c53b8a871536331c26a809b0bee0f1476e828309563e8a855c7e116ba169c83fc79914a13c1e26a809b0556098446a8875113213bc1418cc71e260e2c1b48fde9d9b179c2f6848f099915b600382611d4215b47668f071572054481d85150a322a544be8a84a0771f847884f078fc23c1a788cb5d14bd3b36766903b0f2e3c420e9cf7d09aa074c44c4d7d82a235f2788c7e104c234b44ef8ab314fe2d740a885151e2225f6155809b071e25f283ccb7d09dd40ee3f0879713be3bac75f4ecd8fc214641e587971d7f1f1469686fb157522863f085191d9915b656587e10f2e2b0c2b68a8104c241fc4508ab502a217c444b890d13be2ca415d8a910a2a1e42450c7e10f2e2b0c70d8abd0c9e09f452d456d8fc214645ae8a5a800f001c09aca311d7e28c42d387991445001e00388a1026a41e45664135826a15b481d50a9859a1f1a853cafb112942966cb8736a147021c042873ea1430c6484fc7030f8d2ece3728bb2a13b3e6c0a88a008adb1e6415687830b4e42544ae8bfd04c234d44b188b11b2e206c53b4135826a15b284dc38b07cd422e368802b005a189a695cd2b2115423e014802d133e16042834d2b8116023c69585ec826b0ab43c1895b0f8a1c043e483191a5a09844ae8bfd1a6a2e5c4b188b117721e5c53f8a090269228656582dd15920ab43be895b172e257413087c5150228344da907f0a2223941de84850f2e3d445614007800e423c450903b159942664a08736a077169c3cc8aa091433a84156878312ba258c5fc8b7717fa40ec4508ea0a117022c04785ea9d5f160428048a1855a09843c1895d17fa34d44b18bb917f20f742dc85a72116135447288a102a221bc2f985f51f363aba450c2ad0f06257413084d511ca2ff47ba85a716ee228284ac79913f1228626a809b194e13bc1b48455072a15ac45088f4a1170ab43c1895d17fa098484a908b2125425e2278edca117144c2c0879921162a6284ad09121271e6454350918a2616047f1508f85ba2b2a846c1b11f5f06b410e824c903b17dc47242dd8b4e41f2003c2dd000e28545668faf12ba256c5cb87c90f8a0c6437986fb0e022b5c40e8ac0a10b013c467506f8a6a14bc062854f15d13f3613082ed1f993abe7898f7515d121be1c886b71eb5001e750856d05561e0c4ae896317f22ff45dc87c90f8a34b437d8701210a3abc1558bfd198e098469a8f1316ee001c4374eaf8556331c1308d351e2605447cd906f1d8d21be5458a010136329c26a8ec11db9001e1558bfd1a6a2ddc3018eaf0136135414184ef11ca051c1b4800710dd421613085130b023f8c842908b82a242261419087812a1402842c79715650b765648acb05ba1f22841cbef1db10b7616e908192ba3b6216ec3dd141a098476c895b172e1f1483f851111ca0db416e507f89b641f63cc8a9ea0f33ebc542895d12c62ff46cb88b120f20ab44de8a15103541ee5e9848307dd206e66380371e2616ac83d87c70e062b5c79284ab103541ee3e18edd09561cdc22b8f68a0f33ebc4ad8b9712c622c45dc895d150a2b2c56689bd142a1f243e283190e0204d656b8bfd055a098401b8f2509560fbc79d850d028e239409a81aca0eb1e6476b503ba0ea2fac3e38703207541ce09881dca0770ab466389bd142a16e42d387f915ae23dc792903b157241cc22a8cbd0ad141de04d84eea0eb2ff47a28d9716ee2fe415689bd142a331c2d58ec7177a3b7481d8ab920e7169c5518ca7152a41c628985711fc541be81d8edc903b2ff45fc89bd142a3c9481d8ab90ca21914321817707722ff415682610a221dc479d8147103a0b3413f503b82a21adc81d506d8c5e1dc42884ea181d228f42d08ea0a0d741748338cb320d3157c35d87a8a0cf1584832c2f30f59418e7408f2315bd3a860748ea1017141861248740a0bf23fc6fa8f2319654176178905b8d7a1eaa750cea10f9141662e185d791aa175a82bc6a10c3e0df464b4ea1862e3a82402c8d512062012756c5c10733355c3d440b99d5a1e940748a3d01721f942d08398a0ab) (ReplayFast.packedGroup 6 0x1af40fb8e0483a7135404d831905de098478b828517ae357c03490bb12e623545e781d3113213bc288812f071e0da41e28864844f28bc20c8a2d055e0bbc1308227204626244f090be844f36944c489e105de16e46b587ab20ba1aec11387f0883328bc51682af0831206e0978156883336944c489e105de35ac3d5905d0f8a1aec3808edd044f1df45828e40827304d475085b906fe10641138139130e145428c8001055609841778c11103640dc7c349878556261a79cc2ef04c22e9443f8d6b0f56417485e82e10d76039c80a49879ef63ce400082ef04c23df44c38f3900023e1e6b5855120413df603385a91fa93ce60008f391ef7271c5008b71140a1f845a74f3985de09842dc8beb130e3ce209cc227083216e409c85150a320aac13082ef1822000440d85ab207221ec4bc90ba903709841778c1114ea169c01b901712e625d443a88a71b2e206a09cc419044e04e41778261206e40b47e190be82730aac09c4f718fc2178a09cc419044e0bbc1308881027225cc43a8281012a41d42d388dd8776294209cd02d1f860c6417782610b7235ac3d5905d0d761a943f88e4101ce21c437e82e30b563b1c42e81dd0272142e285889691030eec52747f1a02a16a476e4227883226d450688dd0fe214541138a908fe328344da8f71044f0aac17782610fe225cc4b688750dfa2cb478982df0f8e2fac0a382271abe01a43f788631f0d1fc617782611ad61eac2b185650fe2204c577893111021b144e088710dfa0b7c3e38beb044e2b5a440c261083a21d47be8fe0883b220420e4f7185562a4450689b505de09842dc8f7112e625b443a86fd165a0a0478982df05c21f1c5f58147012a089c6af80690fde41d44318a9f03ba14b47bd4f71941a26d479cc5a72035237650689b508320bbc13085b90632237428a851915222a0457a809b0b563c1c43c87e912e62fd441a8d6b18e2159408e44198832145428c8fdb0f920aac13082ef1822271c0008f3912e621d43e286fb15ea2a2c5278a8d0fc23baa608c08313ea30444f84f3985de1eac35286bb20ba35ac79c8f71133a40c27edc2ef04c226d45068a9115020aac57a84d51e0e00dc43b8871112e25cc5dc8b970f921f1428883190c561214829441988321f2275dc6b50e81106646e82ab06320bbc1308fc3205a3f6c4b9896d10ea1bf44498b2d05023c4c3e28d2d028e1c0456b885d03ba0b8c0718aef1ee632fc2aa8ebb083140b61dd89e89fb70bbc3d586a50d7635ac82e8fc31e7240c27e1c3bb13213dc66b5905d17ae42e279cc31904c23904073887710e22ee437e82e30f8a1c043988f39028e04c40d448dd94b60eee3f08b5c86ff04d475083bb1ee23f6c2d382ab06fd149e6b5905d0aca158c85b437f8a4e237450889b91f8625cc43a9021165a42845f58a93028e0dfc56b4fc38a4e40b446ec5a705560bbc13090b312e621d459681471f8616ac46e50b3942226e485990bf8b5642ea608c09b15ea304463850b3942226e42dc8a930a262a0c01b90169fb70aac7ed8f710a4e28444dc82ef04c242cc2d490bd130f25cc4b688750dfa2cb478982df21421f1c0a38986a17b16a46b5905d0aaa155c85bcaef21422b5a859cf710a4e28444dc82ef04c22a84859897310ea40841408a93012a41d2859cf710a4e40b650889b90b72406c810d0a11fa93f6e1558fda9ff71ad439b4fdb9ee2149c50889b905de3f6c43d89791ad61eac82e86a51fce2a842d490289fb7149c17785a704c20a0404a8aa120ea3f0e57a8a928a4f0bbc13082ad0f0625744b18ba517fa21fc6cb8d6b0f56417478a827f2142390435d86a5028e149c16f82e10f8e3ac47ed902113f1149e720826105de3c543e190a319663fec42d85271f853dc617782610b722b244da8a0d055a3d7476c80e112ba2e945fe887f1ad61eac7208459102624c43628417083b0b7c34387c6882f25745d28d6b05de1eac22c8bfd055a390443f83191dba16a47b8900c877704d4750841d217a1f2415583bb216e2cb40a3841717ae237618c8a111d8e0dfe6af8a1113720bbc2898a831e4a1fbc35d84ab06fe1eac46e8f6887770bbc13082ad0f063d7485b895d174a35ac3e487c51a5a42842a286fb205a28048598fed077542f61778ac9136a28341568f5d1db203844ae8ba517fa35ac3d587c90f8a390422c8edd10261c2c49886c49ea70c6415680e11db2255c7b885511ea540b63808f1304c234d4177878312ba2e946b587ab1c821aec76e441d9d4204d481682ab083942ee6b5905d217315942b18edca05315542ab8edc883b42dc81487c9082f42e426d8417077728444fa87830aa20eea20bc7c50e022cb40a38f1304c234d44e38ec7083a1e0c5498f750aa23b7465f8d6b082e18064b688930a5d10763e287011d8e1bec696831904c20bbc69a895d12c62e944728d6b0f5618041b68e410aaa1cbc20e50b986321f1469690bb0df642ce59681471e2628448598783030a257485c8848a1771f143808d2d06322cb40a38f131d8e42e44ae878320722a4a442c88512f142e613082ef174a21fc6b58e411ee542de177887b12f2259c3e487c51a5a35ac3d5905d0f061c0456286bb1372284476e8557216b1e74550502985de0984140809520ea40a43e450b3810202145088783159e06ba814c7c50e0234b418c8b2d028e))) (q (q (ReplayFast.packedGroup 6 0x7dc037806d0e5635da0fbc311061e1b6c313802d0f2e1e6413082e917fa331c69a8b931ce211144fa8a87151e3cac7f0413b86321cb4130813b142a26f456682ad1db203844ae896316ee2ff44928bb91162331c4d18a95013638140fb8283059a2ae40a38ca71ef6255c7aa4ec18b563b027aac1451ec63f1c56049578d421b244ab8ac6934726f450a83190a262a1401b8397078a0f046af8069064e21b41268ee2872f0fbc1f68bd3212d04ee18b826102760e5c7c38a92872f1f5c2c08ed30f321f0455084db0d421b6c55b81510be23e8209dc3970275255e38587c508fe1a5a1cbc317072e17642ba85950a8a1f5c1ad825b1bda268c26b8e64872f1cb418c80e103ee255c15682611db225745fe8d3516ee1f5c3e087990f2e1b6c54c8ab31402280c26b809b1c0a239427683970bfe16a47bd4e358bb238d27a3c6a10d963d5209dc7d7062e04ec2c085d90aea16544cf8e3586b6116e12d8dec827704ec3eb87c10f321e5c35082ad04c23b644ae8bfd1a6a256c5cb845b1eba09fc5008a991ebe051c361c9870f89116e1568ed912ba2ff4663892517f2038413082cf059a116c7af81510c2a1b0c141856986fa40f222dc2ad1db225745fe8cc704c234d44ad8b9712c62ee44638bf901c21f1422d81510c2a0a0c7cd837d012a38d42828a8e88b7280422d8a9882771f5c18b86db0f8216042ba8595133e04ec7a341d3862e04d41308ea103a615a44dd8a13159a1f5c7c38b930b0a131c37085e30bda16641a38f3a9f0f026c15587990f2e2a8456284d71f0e2adc0a88fa69f0f284c3cc8aa10f2e2b1479c864d157e3df62d38e1a8ad30984156856905d238123f5c4c70bd915a615682611c0a0ab418c872d05da0bac0fb856915723b644ae896516ee2ff45fa8ca70a8a1faa760c7c5188e1bcc7608ac09ef73b74763845509b213ba760c64d0c861d9431184c9098e0dd41d747eb862e026c1308283028e05143f18a17137e149c7b18ac10fd61f142cc85e30bce132408c8c7115091fae4de8a1504c21c3c76e8ec709b23b047c545278fc6149c37545698e5a0c6417581f70ad1149e091852683ef0ab413081510efa25744b1895b17f22ff45dc8d3505063d043f588e5109221a42fa85ef03ed15a63eb8d2b072e15a43cc8f5f8b4e2a622b4c2ad21021f5c36d87c10a8a09842b44f398fae1b6c3e089d71bda096c1ad85dd0edd38c612d835a8ad32ff45bb9040872f0ab476c87d7059e0bac176831704c225745fe88c71a6a1f141cb85450aea1eec54c86db0ad11eee26b85308ad3268c7a343978f821e643cb86db15322acc50084d70e1638c476e41d3862e04d475081d31376284c5668a9314ba1f5c2c08501072e2e4c26385ed06860a821cbc7d70f8215a45fb41d3826a3a8415681d30b320e5c54a89f7133e1f5c63f8bf71e723d74545813b0f762e4c26385e29e732a5415682e905da0bac166813b15161df44ae89250d8726744fa87c30f321e5c5438a8f0b523d7c76e413b8fae267c4fb899d13ea0ab418b87970f322a3c54387c10b5237b412d835b0bba1dbc326877d02762a321cbc2ad0d8609843be895d17fa0a0404a85a7072d1b0e156831904c20bb417586c302a21df44ae8bfd05060254757826117fa0a0c04a9075187f169c55146c385d21664156872d0b721b0c50a8a17157200ec5aa8a85006e1df44b18965177222c45fa907b102201a441d886d023a0934060827b1ce91b0e3eb8581211e3abc69585e7187e1f020e9c2ad026a098475081d3142a27d43eb85810f3227e43618f389aa31b6c3e046c3855a098417482cf0f821b6c50081511aa2011a0e9c2ad062e04d475081d31eba1b0c54a89f7133e293c54587d70db61e5c7a3830f172637b426385ed0bc60d0c1a3829f186e1dac31e823f093a1caa7a3c7d70f8237b412d835b0bba3cee6a6876a8d871b0c7504f398b02140478bc095201d1b0e13086c31db20ab4130895d12b62ff45cb828104fe1f1404a8147130e0e5a5efc25b0ed52d562648b54930f136c2888f3b090a3b1a0e9c2610d86420c0e946c3855a2f7a2b4c0fd0a4f0d6c3ae85ec83a73b643e288eb059e0bac176895b172e074c22dc4db0a2214d4298848508963b720fbc185049a06a20e9c2eb05da0ab413081d31d8e116c04a839703ed116e4ad8b971e8e25720e9c95b172e258c45887c50e5a1c2c23d8481090a3e1428884dd03a607de8498a9483a725745fe8963055a16e40e981f7050602541cbc501044f16042b88aa283ef051c0a887ef0fce24bc407889b0d860e5c22d41d392ba2ff42a2856911de1f9c0a39088826b0984750813505de04e44f08989145a074c11381f721421f1c5f586f7013601a4293886312e625b443a86fd050a2c1416f41f7931227842dc8a210a2a07dc517422793c20bbc13082270f9242843e38beb0dee28ac4c3897312da21d437e82df05c22044034883310c62c147e685a70191381604d900e844f27841778261044e28bc3e490a10f8e2fac37b8a2b130e25cc4b688750dfa0b7c0348863160a2cb41548c118fc21e42582c12b03e207724c3c98913c242f4432c79d1445106605a8284844f26244f085b903ef1f2479c895d1941074e516898913c20bbc1308a1b044e0eec28a85191442287c04d81d30f8616ac85d897311aa21d465382852172) (ReplayFast.packedGroup 6 0x98475085b90556381404d8af5142621ec01d89791ad61eac2a286a10a4e2edc54141d183a604d43968ea103a20e5c4664987855a3d72466c2ef063209842dc82ab1e72144c78389c11e2a3c4c1408ab7140229ec76c803712ba105c5d2904f202d0e5e17782610b720aac1cb8a9313ea267476c80e1082e25744ad8ba517fa21fc5cb8d6b0f56331c59687c5201a051c4c3439785561f8c17785b90a261fc45418037072e21ec4bc87ab10e62332498c7150c89233643d89791ad60bbc3d584590d4221c45cb8a111372180c18b872d04c21a3c55f8f631346025c80a8ec109b6225a347cd6b006e0aac71a9016872f00dc50889b905560bbc1308cc7165a3c4c1408145028e02544668d6b12e625b44538397142626ec37585830d1d233613082ef050202545968147028a3c4c50889b90a8a228c3d5897312da229c34783979ec62afc1e283968d1f1bf45088a13137626e43f183170d921bac562812306b604243ae80c30bd20b8c2cc87c50e161a3c763889709ba32fa451cf13142226e435084591ec63b747e38abe8fe30aac30182ef06321cb41308ed901c225744b18ba517fa22c46b587ab1e2a331c59686a108b205147b187f1006e228c3e2907b04c20bbc76c895d17fa2e946b587ab08b2151478a80e11fda3b72451c0371f0a3cb438286c51262228c46684b51c951fc64f88a7d1dba1fc462341d183a226fe750813503a60bbc18c872d05563ce469e89bf1e0f0aac177826110ee21c443d8bb90dfa25e44b38d6b0f5611643c289b914222a0c55b803702a2337436081ad03624144433886910b62bbc073907305c526fe17782ab1e7209842dc89c11e2a3c4c1408ab7140229ec04a8785006e41d44df8417209d34f669e8f070a8a25cc6b54f3995263d745454f07855621d45f789c10efe2ada69ec4c905561f8c17785e30b3234f443b887b15f625e44b387c50f561bcc35087650cae1df47ca8abe9a7b0aac177875584c2421c14041d183a60aac0e88029005a26ec4cf85070a8a407a0e8c2ab03a221ec4b387550efe2a4a3aacea1026a1f8c695803b03a6074443d89791ad6151417787ab0d42149c4b382ab1a7a1d52760c45910261fc449887c50d061b1269ec2ef10f625e43d58d3d1ad538d659c90289a7b15142dc9087176f21ec4b38ed914220aac43c8bf5000200dc22c8c7101da047441b887315dd268e43d896710f22fd476c8c7114ba04641ad8d9b04b605b23aac77f1505149e3f18d2b0992198c20885ed0ede1d94310849b0242095412d801102d9074675081350fc634ac01d82ab03a60bbc18b82610b722cb478a8f13050205140a380950eaa14b483a81d10a4e3d8c28085451ad625b41308b97112e268c01b89bf16e7169c28883c5077a0f045028f34937f0aac55089f91b4a405a4d1ca7713e229f42fc8b391e69149e3f18d2b0dd6160c293452d85562a4c4fa8a75006e1dfc4ae8963082e2e9445887c51ad6405c7c2902883a31f8c69582ef04c241d428085450b0615fc6b586eb00c225cc4b6825b17de1bf41ad82170bba07443b582e30de61df43e2852d15411d563f18d2b062e13243318b5513ea188435086c90dd6149c3aa87ab151e15dc091854512e625b454385eb1132224c2cc85fd0a5e1f142408f508eab27d43f18d2b062e1b243758527151e15dc0918a870bd6137c2cc8cbf0f8a1c2c76341d3826a0984750813b0fba074c52f81f7152a1d5417489a30a322a1404d8af509aa21e45c584ef071e3fcc55c49a38fba2d724abc5ef11bb0aac69e475583a61f7452f81f7152a0aec50b89bd137e285418b826106b20d5c15581190246096c030844501362d7428c8a851e0e13546388927104a2ddc5fe84ef15ea3c94141838f059a3b1c0a28ab912ae3b020fbc51516b9074e13081d303ee1d5417487dd062e36d446e899304fa2bd426a86610caa21c444b89ab0bde26ba46ec51905d22e4c3cb88dd15ea21c443c8b8b09c2268c26a88970be241fa4d1cbd914a923763ee86610f1e0d0461b41f783a61f740fb8d77211e23724bec37d09f923763ee8d2b1726131c2f683430f21074e13081d30eaa14643ee83171b6a23744d189ab133605444be49a38a321f744d18e350f81268e3ee87970f3223743508bf702460d6415d8e9f14aa29447348a5891bb198479c488185062dcc5ad47558fba30245ae8a570f321e5c46e8f7d14b1074e3ee81d303ef1454527879904fa1e5c5438655151e169c70d8a8c83a71f74695908f11023abc2c087c117ee1e3407e87550bd904ee09a872d04c23a840e9813b05d207dc56682ad1346381454a49a39db2258c4588bb912ba2ff407082ad198e268a0fbc2e904c21f5c0fb89bb14262e4c26386e1176e2a4c7c38ab719172bd404d887110f22e2c26a889709de17bc645838f157e1d9432b8a829f0f2a4c3cc879715422b1426b8af5013621c443c8897171617dc2778abf1da70df46874bb78dc2098476987991542136c15585a71c362afc7bd8ab702a217c45db8dcc9ef70eb468741f785d209841568ed912ba2ff4140809b03ed1b0e04380811fd507de17482ad04c23b644ae8bfd04fe051c69a895b172e3d740fb8a010f322a647af86c283ef0ba415682611db225745fe827f028a1f5c0fb4f558b521f126bbc5810b0a15d42ca899f172507de36d8f630f2e)) (q (ReplayFast.packedGroup 6 0x3f7a860c5ab0782144285fc6f70f8d42f632e8792a17732fc22d4fa581363e92748c09b1d2142de3ef866d0f293f560a88fd4a16b40d43d550b38cde3fca853c6f71629425e0cb864aa1271c2c3f4508f97a612c2844c6bf1eb6421e22a87a8a0b70bd482d500988a24022841c99f0012003400588ed09ae41fe2a28e64a02f00b40149016910f026c4c2801d1cca13bc079845505f70bec3fb8886a0f7182447250798fb23182003c00d001600240038908a0e7158c3d45053852a0cb414b505186ca108a17cc7f7110e0be2827c77d112e256a822c029005641061868296a07b16cc4c74e05855e381281cc4d709d940de2278451192d40c607980ef1a4940b62d58bd6a04704740605021855e242280fc2ef12dd406e0c583230549405e2bd85049ff32e947fc87a8a01b13a41414ff996ee239430284ea9fe7009c0158ff29fef05446944ff384ba073a7f6c6c90c4d3fae3f08bfe9fc3192438e819690df05444c2801d10de3f0c5944fdb8be617d43f34e9182a23a441414fd5871e2ca4141877120f11ff6006800b0012195433789070ffa23e27cacf9500353f0e2f985f515d13eee1e280370136135443b887110f222c45cb8b8b17ea0fbc64c84ed18e212842cc854502323e9e2f487870bc93e5629689068e6b1cd40d84d6989aa35a464c4f8b871e05446e54399873235027c3ce990c693df635a801a9ee719cc3c94f5387223eea7a8c89712d93d1e2fb8db89e73084c1484d3b82a634ea79ac6d50da6018278ac05d00b61bc26dbcdb70c693c1e1e280370c6a3b062d283ee9cdb19b42094e4b878e0f2456c4e3589aa026c40bc81709dd3896264841087b70dd41ed4d958e6e34f65b3877c991705a43104c7f97f225025e1c5f1214e35f25dbc4b1208a232a5becdbf10ea2dce3078b558ee609fa590c449072526fe853860c934705a436a86d305220a540818060929b27fc008800f129925e62fa826311312466612863491cf304c466c7c7114705dc6cf483d85ea1b043d547558bea098c472452d8d6a17bc37d87c70a5a1d543178af31b2a246c48e802508aa2fe45d28943164e1eac851873701e607f46598bd30fd11d5637d87c70a5a0c5c3e285ef0d6a1d544a189411b7e24745f78ba5164e18346228c130f521eac0bb845501e607f434785090ef62264508827113d227943f8c2b7053d1d5637d87c509060f143e3852d0bde1ad485187370fd223243aa860d15f625d43d484510b7612c23aac483089e1684258468f95de116a296c6fb0d6a08a410f8c1312321ce2293c28116fa13b222dc48315ad105e0c782bd03950e5e3ef8ff285bb140428181071785089e73e8b2083a7186430d847083a31f8c1558261099207440e9809b044e0544141887910f62e2c4b387c90b32178c2a28ed909da2b3426b85751541089e3f18d2b157226ac3e487c70b321bcc2f18c7f1bda2fdc5ef41d389921f8c69582ab03a62a54549899f151605443be895d17f23d1c3e487c70b321bcc2f1845b0ed5074e3f184c90f9216642f185a7044d074626487e31a56198c5aa841306fa00b41d481d1159a2a5404d8ed912ba2ddc27987c90a8a16642f141d18fc61b6c5c987c108b61dba070c1d3026a3a843f181d105ba1cb40708ab705de0c6413082ab119a270443d8c8b1e0d038617785b9130e3b6407089a91402105c7a988cc85bb1f8c1cb8a1113720bbc13085b905ba026c57a887110f221ec37e8b8b17ea25e46b587ab0aa2158c2b286a1176e2a0c638811d106a20dc4178ff885bb0aac50889b905de0c6413085b91526144c541803705ba25cc4b68875114e2f3c37e8b2d1e260a046638147012a1d5455085710a0a0df429383e917a63b1c76e8f73197e111c26e85fd1079149e1de83c11e690b7650889b905de0c6439682611ad61eac22c852710e221e437e8b9717ea14b463880970d1e136c3aa85a7112e14442fd82dd0f891a3e22c8ff68a5b03b408e8835106e1fa447385ab078238f42b3452785de1eac6b582ab165a331c0a288a2872f0bbc76c895d174a1eac350826117fa3c5407082ad0b72381429684c90a26198c3b289f50de6105c3e241d183a2074c4d189be83a304d475081d30fc634ac177831904c216e4155803b03a2381404d8af5142221c443c887b172e2fd44bc8d6b072e15142b28a8318e2046408e85e7106a16643f483c11fad074609a8ea103a607443f18d2b00760aac17782610a4e2a4c5aa8a830d1e25cc43a8bcf165a0a040a380950fe121ce2d48c468fe341d455089b90eab136c2d38b730f8a14443268e248d1f2a4c3aa8871172e0bbc3d586a10fc634ac01d8a9316aa2a0c01b8a5d142226e415583170b721fc455f88730d1d1fc67b182111b3605b23aacd6b05de151415587548a4f04d475081d30b72149c296c7f101c226742964527826a3a843f18d2b00760aac6d2839785de04d47508d6b0f561514350852683a3074c1778319026a1cb41308ea103a20e5c1558e0515ea34f455b887b1e0e1f8c645c97909921eac3508c8a9a7b138417782610556381404d8af510e221e443d8b8b12f235ac3d585630d42147c5dbc7e31422180c1ee84c90cc61d9426a86f309de225c3e28369072a16ac44e8ec6872f07440e9839713470bbc13082ab1c0a2bd443d89791ad639b42a890b4872f07440e982ef026a) (q (ReplayFast.packedGroup 6 0x34822890913260c8c03e84bd0bc616042ba90828f7b16645e8802c817b08c41ae40298f7a267c00389ab13360e3c006800b001202f44a388e70f0a25745bb84d509de00a4015809b136d1ff61ac83550ec21f923dec00d0016002405e89470b66242427088e70f0a25745fe8ba5000e26ac4c98985003a307c1508997062e331c5e488ed17c6405c4a7883d05de1eb46ec901e817b02f44cd88e71326003400580090b6624244c587bd12a61ff460f80e9132d1ff6006800b0012436485989071232006a3dec9a7000e26ac0058009001a16cc484838f0f7a23e426a87fd122a2e2c27585470ab623b43cc894e8ffb001c4d5838f001a002c00487fd07c23d6c00d809d0d7221ba3dec00713560e3c4d3800b0012003486c90b3120e006c2f784af0f7a001c4d5838f122a2d24821498b800e26ac0058009001a16cc484899b13261f840fb899f071e026c4c5891517162efa4c5c00d0012002c2d9890913261f840fb899f0136001c4d5838f0ffa006c1f0898b21b2241c2f787bd8f7a437a1f0c1511faa1dcc59440bd817a26ec430800900160034871894f000e26ac2d9890907c223e44738993003626be4e390ee87c30034005800921b242cc483801b13ae1e3a05ec99b11ce001c4d58993004e00340058009005602f44c581cb031e05dc48383c51bc902f6014802b136e266c87588e7000e26ac3c2896311622ee44ae8bf9001a002c004815121e202f4593860f135e17c46d18938817b001c4d5815104d2067c4cd8993001a002c00486a121ee26cc355894f0fb20f844d782a104d2264c18e8323064a265c03e871b21d202f21f0c0071356264c1f08177053e43ee18b90f98e0a1f1a87bc009001a002c00389ab1336067c4c98da3120e43dc14f817707c337941f081aca1ef1de44c9831d06460c944cb807d01721c5c3f190e89b47266c38a864502ee368a87ac0ef15d143c600389ab02a2003400580091eb618445ad86a10be226bc49c87151e9a19141dc817707ce06a425082450ed143ae473800713561e144ae8bf9001a002c004801b0b6624246be90f10d6a43aa879c3830be61842875c009001a002c87550f1801a002c00480071356006c473878512ba2fe42d9890902a2258c5dc8d9717fa261400e86150c1e0e0c1c6877304fe0a0c07790f1196607e40d883e50e8143c600389ab02a22fe430785f5003a1f9a877cc1f11e143b635a90eb92721e5c4a750e989821d92873cbd30969422e3ba8ca4a04331445e44dd98d7e4052473c00d0016002447389531bb2251c15485b3204137661548993001a002c00485b312120aac4c590d92166241c00d89d703ee246600389ab0bde002c004800d1326269c6ec851713360f14845894f202e23b426d859b0a22238c5808918a117001c29689aa93af001c4d5800d001600243ea852d129d239e0058009001a0aa44eb897317de1dec4dd85b31212264c48e800711ce26aa4ebc2a9000e26ac4c9800d0016002484589bb0b6624244eb891b11cf0aac4c590d92166241c00d86fb11cd43862ad8c9693af275c0058009001a0aa484589bb0b66242400389ab13260c744cb90e1129e0bbc6b58cdd0aa224e4872c79d11d943860058009001a0aa42d989090faa1e3c87082ab11f1438e3ea878ea1c3001c4d5800d0012002c86c89070bde2fe433786730036266c3de838f21bf253c30686a321bb1e5c49c50d99326009c01584178cba105a4ebc9d71325422e154802900560abc4db49d785520a824dbc295131d23662ad8ca480b3026c8634057847a0662016c2a11325001e0058009001a001c4dd8059121200b401588d913ae19a447c813911e2015c31348d9800e26ec016802b0cc2189202cc993005200ac15b8294800f00b401589b7135e189c312864d11b21de40148057132e01643d287b9052e001a02cc00d0016002402c894e988706541534059988600b401586270d420034005800911b223e486c896e80af015c02c879f0f361bba621c9b7135e00ac01686250ca2266c006800b0012193431388d911f200a417482971212310c49c908b129e0bbc3cf88f09887002c004800d005200ac174829712121a8400d90d900ae016434086ef0f0a258c4b28d9717722fd437b87390e6e091425789a70fb63304174899306b6046401b80c104f6310c0d650cf8dee1ce27f6c3c71d3138e60cc82a6936f0034005800911b223e486c90dd12121df44b18b0121be412471c89b712ba24945d2802d0056189c3128fed0d421b6c33189b3129e266c2fb87a912de18bc34982f505ee0efc22590cea1bf38e44db8fed0e0a26ca86bcc430c6138e6006800b0012236447c90d921ba24243c189631b2e1cb4016802b0df604e486f90d71c72365286fc00d0016002446c88f9005a00ac1238e390e7143764c9802900560acc14a50d985520ab481e50d7930a1f1c5e9882a91b300b4006800b001200ac46c890721b2006c3bd89631b2e2c044eb866b13360f1431386a113260ae4013802b21ae07140bb86fb0c6d436e09085e4a1b3264c15c86651fe5435e12286fb0e71435615a8294a1a708a43e350d18136267a867c985003a2ba246cc02d0056236223bc477096943362e484790965432e1c78ca30ee213ba7f6c02d00563fb2864c5510f59431e26b855109d943163ee8c08a18721140ab4fdf829a) (ReplayFast.packedGroup 6 0x1dec4ae8bf917de17bc03f806d00d6260c037860d0c2207fc89b89fb0f32285c65b8df50d7e3f1c89751378ef6256c5cb895d0bde01fc4c184db179233944728511045a04b4725513580da01ac03789f709aa14446b9837d09d6156c2a38a1722671e644fd51318b4201fc4c1877b12ba2fbc5d28df50f5232dc7e386c10d7e44be3888adea25b18443b9828287b710441ed8412a2571f6c3f19129942e14b45074dfd811a022c6fe4bab863a0acc02d912701ee03f417383550f3e08bc5d58290a24f0acc149512584ba1d9a891c66f057a1e3a890c6a30d25447e1518057054144760828c792237005c0555115852a0a440819114a2330c141838060a22f0a5414886210c4a040c2369115842a018284fc21f213d444e32e8b74a2231ea43d686bb05e632ca7c3cb2b172e41b4288870f0ee213747c3506d96562e5c836510f858600ea886c03b0819442e120832b00f21c9a884c6a31945441e237810700c1441626f87eea207150c3d0810b01ea0362880c8c70a5e1eec3e4848101c608b44088d5f15ae20cc3f78fa9018e09944724e198b3a1dec4b28ce51b1a240c1c8838f0f920e142e0822d1c3122a629a852f01ce22a287fc7c10a0a187414b50fd83ae1a6287bc4c90a26178a878c65921df06343224cf18d7e33c2876c7df21d60d6408f8060a1d71f7c12d8356a1bf0bbc17a88898636222465944a39e4617042e184a301d62b7a86ec9eb0022003c00989509db736547ec87390d4e129476d50d98fb209743b750d189921f8c2f650bb804a008c30a50b38c8a190c1e781930065429602789330d892d563038b54a1071df45838cb88deb1bd45214227880a31e2003c007044d2ece0038bb29e6b001c79a49a3800e268a16ec00705b93db60038f6c9ce3001c7384073800e01ca038c00700e101d600380748063001c0184033800e00ca4e1c007138537be0038dee8dd7001c3754ded800e37b2727c0071c9d378e0038de298fb001c63e4bf7800e2fda5c9c00717252c660038b1880c3001c03046d9800e1b6283dd0a512c541162d387c493ab001c4ea503d81f2036280bc1ed042d3fce10381e6984f0c3419b8c269fab03f41ad4f958f360caa6ecc1010249368e08280aa985f05bc1484c2781fa0a4a5dfc47915ad2b9e1498297058605ba4ebc6730a3526ee1c8838915cd26de3b987c50f8e18bc3188363026608a485d426780d2099a4d9c7150c8d26be26486570819267e5938955133d26ae0be8f970c61269e0a7899f82922ba24cdc4d509de05444c7838905060a1c3b990310c1e1fbc100880e93270ae418e8df8931f052c131828291f319b43de43cb8a320f2a473cc3909dd221e04d898a83ef146485b40278cde1e5200ec7e103ed00363378b348017309c5964007804e264c00382b3131d002601b8f6908ee0fb2003c01d110e25cc00389ab1326009c473800d0016002415d82b9128e23e43c2895d17fa3d14478879b107a253a443c02711ce264c006800b00122fbc15d8886932f169c69649858e8e17a2443c77f128d00ae32c8bca803b239c006800b0012009c4c982bb128e001c4d582b911f21e144b18bb912ba2ff45fc8151110e261400e89970506025c01587710c1e184422b836715de203c434889f072600dc73a81ad043a09346be90ec8057239c006800b0012009c4c982bb128e1e144ae802b11ca0024005800d129e001c4d585f121b900ae473800d0016002401389930576251c00389ab057223e43c2895d17fa2e945fc8151130a0074015860f0bea17cc8448ae8932f239c006800b0012009c4c982bb128e001c4d582b911f21e144ae8bfd17f205443b982610c1e23c4015800b001a00244cb4887800e26ac01388e713260034005800901360aec15c894711f205443c2895d17f22ddc5fe8283050e1dcc3ba82610c1e13b410087a7110d265e3cd894e93170e3c5c283e092331e6447649098de630ba437c7d30f7b14643c645b389b6166c28844bd89b6169c64c437f878a07461c78f9083771bec39f413b84c23742016c5570f5900ae00389ab001a002c00489c10d5623c43cf893880530bdc04b8286804f001c4d580270052239c006800b001200b409d89470efe258c580802b0ce2197c7ca413b800e26ac006800b001243648598f9480fb14b400d402d804e001c4d588e713260034005800911f200b400d85b3135e2422016c00d0016002447c8993001a002c00490ef004e00a4473800d0016002401689bb0b6642dc48485170a320984177899f134e156c7d2402d804e001c4d588e70efe25745fe89c12079009e01488e7000e26ac013800d001600244a79045121200b487189470efe25744b18bfd160206ec4cb8261005623e41bf8ea102a204ec0e882830a264342015c0071356264c013800d0016002401581cb1fe6063c0bb807d003506ee60f899280fb304c483402d801600240069045121200a44c9802d137619b433988f9027243ba016c00b001200348228029132601f40168317063a265c75086710cbe006c5b8890680fb1f6c473878512ba001c4d5800b001200348228909132601f41928121053e0d641ae82e9060606ec4cb8f5d11f101f6006800900162ff45bb800713564114484802911ce264c03e8513133e135404d8c1f09de265c130907b050501f601489930f7a0a843ed800b0012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dc2f485991166281c64e82c11ab932764f5806f00da01ac80e808d0116327415d81351ab20d7205acd9d0ef6256c4b18d9712ba2e943bc9141142e02d42b1856509aa13842dc807f13061f8c507817916be147c1ee914d0e062b5c3f48aef11921af484787ab229f07e43a0514d92c6365c4ae8ba52282285c2dc8dab1f5b1af43d581f90e7136ae4b18d9700fe260c0278aef119e2b5c847909f0e7d121e2438fac96bf2e5c5af47b782c60a5a05acdab016a1dec6ce47358d4a247a05ac4d52282285c270807f130625744b18b77174a2ee44588b0109da13ac65387ad0f5202641be845713ce080435086b5009e280c45286270c3e05140b489e30f6e0f7405a83c5140e193c509851f02f102d601b83ef016a1cd23dbca0313e60e54328836906c61eda8a5c7a918b30df462c4b5196a2431a8a4c0ab052d451e23c84870e6d45063ed914095a3194c56851458c9a1e5c39551418f324504047808b228717a4035806f0b6d45062ba8594a27f0e3c89d513d854e06f4150513b8ef62c1c3084e119c22398a89cc5210a0544de4b1877aa26b1aac30741df930601fc40781df1c9b05ec3f7481597fa2e9417b8e4d050d077e03f8983101e32cc3f7885b04c6077c40a512b8a5e1a143e24f038a4213f256ac6b515a9324e3528c929b6337a42ad8941174a35d26b9c3c515e5334e2cc8b9719312d4e2ad87bf871e2b523a1c4d51df114361578dcc8a0f030c04944ff84c235644f5447b87723d320bccd73140e2d4c4f98cd308f6194c32689e3141e0ac43c2895d12ca2ddc4618179204a36c43a184fe82f3334c6b98a0708f6194c4f182b10f0a258c4588bb90c9a283c5a989f300fe01b4035898300de143404a80370e862f5c3df8327226a1fbc80e8179012e026c3f48ee313ee0924895850719660df42558f688f7f14343df874399a635cc503847b0ca6278c158878512ba2e945bb89eb0c9a283c5a989f300da01ac03785a70b4236c44fd89ff0a8a44ac2ba89f7142e329c3d689e705d20acc3a1450d99a635cc503847b0ca6278c158878512ba2ddc3268a0f16a627cc2868cd31ae6281c23d865313c60ac43c2895d17fa01b4035898300de1efc89a901d1a4e1fba0bcc24702f206ba693c2631e051efe6b98a0719a611ec32989e305622d4c4f98d73140e334c23d864d141e2f5c32989e300fe1e144b18bb9006e357c38182470f9a08a40d7450d9b6213fe2a2912b1a4d11ee89d850d09ba1dd43b88d73140e334c501877b101636c45a9895d17f227cc5bb8963116244dc4fb87c90f8a08b45fe806d00d601bc4f59139203a44f423d870107ce283c1be865909fe278c04a87bea27b01fc4c18ad7197e052c30882af06fa263c04a84fea27735cc501877b12b6202c6d88b5312ba27cc5cb87c90f8a08b403f806d00d6260c03790c10a22357c1de89eb227240743aa87eea27335cc4058db1189d44de1c78cbd13ce44d662789eaa00b0c5c5cd4cd396a627cc6b98a0719561dfc4ad8b9712c622c45dc895d16ee01bc6698a03101636c480289f70f8a1bcc32183d506ea13f2802c07f130613541c7851109d613bc1dc83bd01e202cc4f583f108a219240bb818f13c6269c0d64cd396a635cc5038cab0efe256c5cb8cd31b621f1437990051fba01bc869c3d50c85401680289f699a7334c50b8b5313e635cc5038cab0efe25745d28b77011e023403f89830a8a1ea43d686a10402434c3e487c50de608b43b48a0f0e0244ac35d8ad713ee40c457750d399a6285c6b98a0719561dfc4ad895d174a15143d486a10b2a2e5c2d0850f13fe15c44fb90d3225f0df430f4cd380da01ac0378cd30da21b6c5058a0f1a5a169c2d08db113f615d44ff4cd396a635cc5038cab0efe258c5dc895d17fa2ddc036806b00de187c310837d028a44bc80e8cbd13ee334c04a828304c244c63cd89eea25f18840a2861f195627cc02a8c8b02c6278c89783af06ea00dc0d681770c9144be1d288e9014a334e2808cd30b2944ae2a285950ae227fc6a4c5a11a911efe15687be96a735cc5a9912b0ef625745fc8a07101636c4501808f011227ac898912f081544c631f8bd1054d44be32b8a0f1a5a282c1be87c500fe260c381870115ae3ea430686b50f2e285a895cd7316a6202c6d88a03140e023c046808900fe260c208841307720df4655877f12ba256c5fc8b970a221dc426e87c50f921bcc18b822d13d60a9c0c789e30c1a184435081490ed232fc507870115ad36c6047808b0b3216842f289fe96a735cc503808f011219445a98411082627dc1dc837d21a6230c4b28db0a1a713546b98a07011e022c28885990b4227fc2f2854509d62ddc4ae8db199561dfa6b9c08f0112434c3bd896312b62c045cb8db11af227cc6b989f709aa14441dc84110cc622cc5074d79972e023c046807f13060f1464c906d0ee2137437986fb0e0a1c3c31a8a0f14161b2474c8d790ed136c6501912f225615146de89ff2262285a6b9c6291b62198c1d58a0f1ae61bec83650d38ef6256c59585a113fe01ac036806f0b4e27ec0458599011e17942b889f709aa15d450b85450b5601fc4c1877b1b1a25741be8b77174a35cc27687a90f5a03bc22b820115de2b5c38890d30c6d44be501912b13fe1684501912f225744ac695512f94061dec4ad8b9712ba2ddc4ff913512fa) (ReplayFast.packedGroup 6 0x2d44ff896316022e9403f89831c9220f43aa8cb30fce0d8c31788898e1e3cca0efc97112ba2fe4037806d00d6068480e87ed13c6353c0a8839914262d6c22b896317722c0415785ef135602d40748bfd12ce1dd41b3827f05060ba4100809703be13fc3558a168fdb25c44b18b0112ba2e94037806d00d6068480e80b513fe01fc4c187ed111225f44f58cc9142e3f9464e87e899930ae4046808b198a1f243e283170df60d743ec8a0e998b02d42d089fe92fb281c4f589710fda22240d0895d17f2180c046808900fe014c4c182b9191233ec32f8659028a05cc4f98a0f21e6049c8508ad8911302d44ff808d0112168c62387c5140e27ac3808c890cb2283a3f6c06f00da01ac0d0901d016a27fc4b88965120625745d2807f130627bc4be8a171c9220f43f6806717d60e142af88888fdb0e64509806f00da01ac0d0901d016a27fc4b8895d174a25f450b883d1c92258c580807f13061fb435f8aef13d60ae418e8df9140e2b5c64ec7110f8e08a48aa47ed855e25bc17487ec92fb0c0c3f6c9eb0df3023404582b9063a0d520d0c399142633f43f68a17016a27fc036806b00de1be42a589fb0f3a1fb450b8a0b0d5617c464e89f70df215145fc83991426317c30681a112f91be65d287ed142e1eb41748cf5016a27fc046808b0df1327664e89eb056637f264ec0b50fda285c4ff855b13de02d44ff807f130625c44ae8965174a240c83385a1205d25c61cc8d588fdb0234045830d0fda33d41aa47ed8fda0e64509830d1b7a1f043cb87d90672282c50782910be21a8c0a28c5e8fdb1e6c3d88b4289ff36f435087c10f2e1f643f68a0a8733332466289f7026e180c0288055073225c4280915701520b0405a89ff011a022c27f86f997d20d5227fc3331a310e6664e82c1073202d44ff808d011645621ccc6f909fe32745998a171b5a02d44ff85a1199227cc036806b00de1f7c50783990f3a152c4fd4c9d816a27fc2d084ff199227cc036806b00de32743ea87df142e283c6d683990a961be43ce89fa993b13fc37c8c9d011e023432a87150ed913fe6648cc513ee04dc301808d0116014c0288055140e17bc6e28db30df213fc00b83b10a0a02943cf879713d60c5415d835e89ff13fc05a89ff011a022c160915997d20d7227fc06b140e02d44ff85a113e60f1403785b5026e0234045806d00a2015480e80a90a0a0ec41bb89eb0576307c1ae80d909fe150c4af84db13f536ce6e28db2a2af2ffc0544971802e25c2894c017015137163ea87df2251332666289f70a2e33245038dc5141e14b450b87d51b65332666289f719c625aa662c0b513fe33145038cc9142e36b482cc55b0f5225cc4bb89030b424162664ccc5140e1f54664865519c61e3a664ccc5140e1f545d8806f00da01ac599901d011a022c671835f060604d44f74cc5998a285c3ea8db519921f1a662ccc90a5a283c3ef8ce3198933262f780b513fe023c04686f30df633245078a170fbe1dac3b686a10cda2d4c4f948e18b4213542ad88e0a2ab17bc318515399ca27ea8a8c141054d45360b7813d166d36b635a8a0f0caa36b28a1c6ab0be2337430782e92283051414850b9827a05ba6d5c6b91965332637d8a0f0fa23322695c08d0112073c09e81cc995f1c0c39f4bbd811e023435086ab0ed21934501491f84562b5a39ac5570aaa2bba05ac0b50fc6283c036806b00de32bc2d389fb0e6a1f1c37b891e8e6b01ac036806f016a32bc2d389fb0b561f8450987e30ef637044b18d9712ba2e948a08a17141e01fc4c1831920ba1fa48888bbd01e61cd43d54caf816a1f8450987e3141e450450b877b12ba2e9403f806d00d6260c03787c50f922f5c3818caf13f61fa4034888f063641748149110995f02d43f18a0f1a5a247a2cac01501b102d62ca80b513ee450450b808f011a022c69585e90a2a16645098caf141e1dec4ae8ba50f8a1f2437983170ed60d6c350893e995f450450b808f011616542f490b9016a27dc6958515142616643bd87c9062e25945fa895d174a148c28989f30b72023403f89831b560d741ad82a905d21eac35d86bd202a03c407680c1006e32ba85cc08f0116450c2cac0b513ee15c42ca4dfd863a37f26d5c08d011625745d287ad19361f226cec4d51b1935962b287ac98b3158c1c584ea90170e5c4f542678c9e1e3a05ac0b51a5613548a08a1709c2023c046808b00fe260c62c8a0f101617a42cc87c90f8a1bcc116876b0eda1a846ce8a130a3e356432b8d650ce2198c4ae895b140e278c5018bf9174a23945af8c5f2066353c3d481492172099a6cec07f13061464330866f0caa27cc50189e3140e0dfc6aec3c51f0e22aa405c4e1016a34ac09b851f18b2283c26a9141142e202c6acc77b142526de18b8da090171514047808d00fe260c4ae896316ee2e9458084eb0f52202c3508a070ede1dac6b286f3136e239262ccd5918b2279a6acc4d52282285c6ac8a130ef6256c5af895d174a2ddc05a808f011601fc4c18ca720b615142b2856315de17a456b85990e061f1262cc4d52282285c6ac8a130ef6256c5af895d174a2ddc27080b51a56147c1ee85b9011e022c62c85990bd2151440587a90f5a281c35d820120621bec6d54c59811a022c3e4831713d60acc1ae480b8c52151440587a909d6194462c4d598e5a02d4047808d0116)) (q (ReplayFast.packedGroup 6 0x280a047c19f0f3627bc0288779016a02e2046c08f011a34643ec876e966717e41e3862e94170eac2824179827a0a8a028c1a11406014c4f980b513fe05e468b8b330cce27dc50b88e909aa23445cb8cc50a2201441dc8d0b0c8501460d08a0300a627cc0bc8b33142e199c02886a10c42058c665806d0332348a0bcc17913cf0684501805313e6194450380b513fe198c5a28a0e82f3284c02989f30342280c05a81791b5a0eac28e48e980a21a8402989f30342280c30f88e9075627da489cd19199a356450748e98342280c05a89ff00a2156c82b47cb802a058c6f14729878a3e4203fc665191501562d083c507ce41b445540539b4a01fc0d08a03011e023402986610fbe1dba029c07f016a27fc036806b00de283c0298a0b0dee015450b87d51b6a1e644fd859d0f950156352805080a701bc0368053140e283c37d80b513fe01ac3ce915280a701541ee87290342280c03f806d00a601bc327862111d200543cf8b7303ce1e74379843d0d3d23a60d08a030c9e33d447447299b4a02d44ff81a11406244c1d289f700fe0df4036806b00de1ca43ef87d5141e285c25780510ab61a94505879d13f6135c6258db28e5300640d08a0300fe244c036805300de279c5a18bbd0e52193c3c7862105822ec40b64bbd86ee006403680530d3e1e7c0f34b4380fe32ac4f3c1a11406023c0468d7e80ff01fc4f38d0d141e2ef43ec879b16852ef66868a0f016a27fc50b8c35141632dc02886f30e0a2ef45034c35942606845018d0d141e30d4503877b12b6258c5808cc51af136ce2ce854b0b8134366d98a1280ff284c03f8d0d1b7a283c6d9cdb30ef536f650b81a11406023c046806d00de1f643b591450edd36ce05a89ff12260df44b188b1095e0fc44b289030b4202dc2e34d598c66282a686c0b513fe1a8468c8ccd141e282c257877b0dee41ea4c1cb0117cd01fe05a89ff1426014403f89830ef625744b18ba51b2e39246868a0f095e1aec35e8bd719661fa4657d09f195d343605a89ff1a1a342c50989e3055a014435081a11406023c04687690c9a3562686c0b513fe014435081a11406023c04686651a19244e4898dad8342280c30f8da59a323334655ccab141533d60378019027a33d2655ca0f016a18cc4ff49139956284c0d08a030cc2283c33489e30c9e281c1e280b513fe12bc2d086fb20da244a655c0b507ba1de46554ccd8342280c35086d11999356650380b513fe068450185a10f0a258c4ad8b011af134ae00a80a89a33068450186a10db6333237fc6ff1f3133ee6f18015223d33360288a1697af168c5eb4cbb8ab604da028c05113ee02d482c89fe900b25cc40289769627198459748af95de2efa044c1a1140602340448653191104de6d287a881170bbc85a40518342280c5898a13011619a409b80510a0a0e9465d8d2b115e23a2028c08b1626284c6658051015232ec457c015016a27fc036808b1626284c0d08a030cd222bc0468089039a31540ce4ccb8342280c334808d0112332a589c0b513fe01b4035806f16264074650895d174a38844fd8ceb1b8132a62d18c4696270684501808b02d21dec4ae8ba50f560ba46668290915f022c0d08a03016a22bc6548017074a2dec589913900a202a2654c8af011632a40d08a030ca601bc67ac3d50c91332e0b48cca99d70bbc3d54b7582d20afc1484b138342280c037813716ea14141d288e907aa2c4a5bac1a1140601445ba84f916f602a25bac1a11406194c0288b75015132ae2908178915f022c0d08a030ca602d44ff807f00da01ac4c1806f1a2e0eac509862516f6051480e8cab194225745d288150f5232dc5f1896f0abe08b486f480b83fa07e40d4408b901627ac05a89ff1426278c046808b00fe260c45789ef19d61e7450580b90ef625745d287ab0f52419c17482f10abe2bbc1598355062e1f1c5f5870d15ad33ae05a89ff00da01ac03789fb0a963bdc3d448af816a27fc036806b00de1e844fd854b16d5202e4f188af140e202c1dc81a11406193c32186f316e5202e675880b141d33ae4f188af140e0684501864f016a27fc68b89f3006e01b403784af07de229c4a187370de63bbc32283d500320e940cb8b811e3d22be05a89ff0342280c68b89f3006e0f144058a0f095e22bc675480b8342202c5014ceb816a27fc25789431fa13326327879296e702d465b89fe96a717bc5a94b4d812a0a624d5c9730f5524d65bb8bf9126925f60c3829e92e32fe45fe8b7292cf005409e8de2926b38ec27547ed871e156c56a44ff95f62d321ccc5f50252183a0efc5f10d46317a0d0c97112c62ee44ae8bfd00de01b403581a1203a0e64509807f13060abc3f689e302a2077c3b887751fee44ec13f82831a8a080422b836705d2025c027881309fe22944368a1707261ad401b8faf1ce9077e0ef8a0700de01b403581a1203a1fb44f181510732284c15780b513fe25c44ae8ba517f201fc4c18967142e392441e90890eaa203c4be87731fee1fbc35a90f3141e24d44f9497d930601fc037806d00d6068480e80b513fe25c44ae8ba512ce285c41e8e4917f21fb44f19089101e1d5476188e492cf01bc036806b0342407405a87ed01d244c20efc06f00da01ac0d0901d016a1fb407489ef19d6077c4b8895d17f201bc036806b034240743f689e31a9e05445ad84570bde) (ReplayFast.packedGroup 6 0x47843828f46a3cb2af48f1ce1b1585478655e83c51501374e6e98ab30bee2ac28efc61514a9324e6498ac8939f273c8eecacb158e18cc55749cfa3ba1f1c5f189ce99272b145498c93155947765488ac91556156c6c651db8b422ab28ecc5f1141d475e2ad8a52a3ab168455251d38ab62a928e8c5f12275473e5658d2d158d47365528aa921062ab2649c55b1925472e4ae877b14b9472623283aea38f1ce439b87ab0f5212ac07991c583f240528e1c451202947062b891bf8fc643da03ec07d120946f626685e5087e440a8ddc6a30be226fa8dccac10aa22a6a8dbc3c509aa0f9c5a488c0a36b017402f8314a36745545b4877ca36305a415f8298a35f05f438486308fd71f8c3f54bbf8bee2efa8d6c6b518bd46ae12e865903993c5e78b8504a3530e6c206845d06f535e60ad8d78a34f144c8cf51a58ca619128d1c0c515d14686646840ca33f19447e8488585de33ac44282e0a33b0bbc71b519b807a07128ccc6b50f51465e0c7919585720a8a8c9c2330ed5464607e8124a31f0c940448048a31b2114407518b85d22d8a8c4c84d1dc5461e15a8df8a30b10ac24f846506f511de1f6847707e1460e56781a888530ac401b8428a30319140ca808ea2ff082c12f517d891a0f528bdc295052625ec0e9916ea2f305ac88a8626a2ef13544af51758462097a849c70d2125426e81b909aa2e7196486c4efd8e0a3bf28b8c18f05451d863b08753042d45be185830900c145b63398517057a1e4a8b5c2b5222945a632d90e282bb057431251678b06393a8b2c15b05213bee3228efb0c9140a628a8c108e6b25745d290a10e6a40a48b1c7011ea940a682e90290fd2444239ad0a112ba2e9482e8beb0fd22b5c39a9110a2c3155c56f515f8bee413a8aec193030e19f28adc75f0bcd0bfe18082ff00c14566328808ea2a7106c56f5145863a0a7a49dc7c717d624ea876c2a9052a3a32028c05121d9441e0289106a21f0144887511580a2445288bc051222d001e0288006976701445d94f3580a23cd24d1c05113450b7602882dc9ce30144738401180a20042007c051001d004e02880129bdf01446f746eb80a21baa6f6c0511bd9393e0288e4e98fb014463e4bf780a22fda5c9c05117252c8e0288b229633014458c403b80a200ea01ec05100792c360288b0c80c3014403046d980a21b6289cc20105f144d626a904ea267054c593820104fd44c632b871b07a2191a890cbc915454466028857d0af20182886c4db0b363262884c5f1226943c61088172a0170144009900aa1bf126424e8d42a16f1aac3df50b596e60a9a83dc0511bde1bba837c05102d2322c312846d222941662f385eb08ce133282bc0512231409e3bd8d5b92ca240c4ae8b770b4213542ad8d5aa037156c66a500780a2196c88649858e8a2612701ce030e6d400e11f81969fe71404282851307613f96028857f0b060182478c0510022003c00988f09fa301441d58fe30c3e18944e5846f04260182013c2c50fbe009a21ec49306f210f270ccce50a8e135c37d8e189f5f179c3ac85e49f5719343224f998aa21ea27bdc6510c893db63828a429e6709747034f2d8fc6449277bc85b19653b0e338876e9d5b17c48274ea584b60d7a751c1150bd130e661c87809d2301443b3876504b6131c6f68b930f8138ee35084a10ec937f63b6876709421a847564dc58916409a6e0c4d51a2936f609085e69b6b3a8451a4dad8a5a29126d2c0510ba2048c727876a9aff062c6404d798312072a6acc38f15e534ee0ca86449a471f8451e4d1d878a34663828af29a2f224c3e487c50a5e08b4240893a96b306545ac4d0d80a219b42648519216e178c162803b1cda10441ba8c7699eb0e3c6b94ce38b361702666c4d51471332e26a8cc59ea21ea2655ca6902a228724e4c9c91435319e02d8596989729bc35a8a68986b17bc30646f5948a1bd45204c2398462a242a88a96981f122c22e84ce977f3f246aa4bbd89aa0f141c784af200e32625dbc0510022004c007894e96e708fc037c05100dd2d0e26a8ea281c309a40704139833e04e24edc2ab1d2103a613480e88e4b1a044ed47238d5e34ea2c8c72300f61c922c6c58d00ba1642590c087176d285e26b906e94270bdc86f40e1833e03823dfc5ef0f7d269e01189a69377008c4dd413584d204d2507c2ad1fed281e4d68f2c940717c489049ff8dba3dea4fbc36b1d4927ce2fb8d1c93df17c488449eb8e3a43c24f1c087177d244e15c901a91d30d9459041f583ea400a37cc2371f55068609f8ff28173103c2468412816b0144008800f0026241a047cc67011b014400780130022270a044c051181d01be0088f6c80db156c6b3406b82da189a029c82d11b501460298a1319c602244f580531426068450189e300de01b40358051203a0e5c09c8c1f13dd02260d08a0300a6284c05a89ff13d60e5c0448a0f168a281a029c05313e6068450180b513fe023c4f1866b011a27dc48980b8811b023c4f180b513fe0684501805313e619ac37c8a17011a283c037806d00d627ac0448a070df6339489946f9816a27fc2ad88e912ba2e9437c89ea93cf05141be86228df301bc036806b00a240746b589ef1ada1be2474c06f00da01ac0288ca12039023e4f3808f142e2d0c4ae8b7711d12d0e037806d00d6014476c901c8173014c4f981a11882))) (q (q (ReplayFast.packedGroup 6 0x302c8cd528187ee49ea93fd235233549f632b927ca43701e490d519b8a7e0c5c03d8077048208f41198dcf0a86485c280840523364a0428a927ea503373c2a192170a02101494087870f16384c1af80f901b2005c1ea864b24a14a06202927ea3eb0afc149829505d205144e6926f12e636fc5f7861523e949fe33a927d8c9649ee1ba83d4a4f31e2c151519b8a7e01dc90b8501080a08cc11e824100f6138418b837d0a46466c2dc8515249a1f8c23285e10762005c1ba80d90c96037c07c867b167a49e2821c91515f62d244b187811506410c55f52799ba648043bd895d12c62fe45d288b116021b0c90791fd0c1a008c0ff92030e4a1afc5368a43202a35aa8cdc405062e0df484b876b240e1e1c199829323b219648fe8145233547667508a6d14d229cc5388a1d146a1aac8ec5277958e1c1456052218a021014290521994da29a4538908314dd425e2018465099514fe3d0853e9ee305c410b49c58cba425a3a5c00f003514fe3cc8f7124be4964646843b06fa4864088853f24c610144e2849f0e9619b432d85908e9714fc088832b242e1d2c2c8863d0cbe0a8c1549221056647746498ea1139a298c65d8a66938b004c00789c507691d2e19583170cae19c402b9277093e1d2c2f19267056645ea93bc72b240e0a8a90ccc8d243149ce1e29176a4cf195c933525b8fb21daa910c33924e5485e048921699272a4c56684d519253dc611e824100ee496418b87990c96488492d83231ee149d63c89273866e17b27b8cc0b24be32342a19263080a1f2452a8f7124e347748f5852d23d92bc655c8ac715e22b2a937c9cd0f5549b603b807b0b69496e91082410466497c3ef876aa443496411e82410c9608cc92f831706fa488433a8677080a101c92d8145038a0ce419b85ed24a149ae2968ac8a443496411e82410c9608cc03b925f062e48849268c0b191a150c93192678ce248da931c3b3076e005c4e2522186464884933525f880611941db52218b32497c92c823d0482192c18b837d2402498c15f8291028a48843bd52639ba60df49315269a2762952933c32324be496411e82410c9601dc646854324ca19c415f83b30526005c90b526586fa0c5c900925f1ba60904931c67b0806481c1488a5524c3051489d525f846609048b7833308ca1daa92ed1030bc949661fb8375076510ee3d0843aa2bb057c10b443b8876486c00882390112457430d8142a4a72a145638ac11c222b2a90dc1150222494c2a1515d8f3a01dc8ae843b002a373c90d8405246a496292dc31723f949662a192170a01486e21d8dcf00ee006400a921b076149564e692551571477e8ef8bf91282293452c8a531e5e296a92bc9cd0c2a1eac53482ef147d45763d0915ca4ab2b1c3518acaa443374c4ae8bf90c2247ec3e6515d8876488430d915d24a71e746e752518f921f1c8f586fb23d9493e7508a4aa44300641da8c8d237e4882926c7e30ed548d618b8c0aa2bb45748dfc1150222150a8aec011011208e40a1443b8f4210ec8ae840507ee0eac1d3879d00f201ec195831700f200542809217246a48f48df85ad232a48da8dfc501247a1e648ca91bf0cda0074925d23924933a845348a6b0a5a29ba8dfd1bf0ced46560c39194a37f19c48df9236a47b48c4053815f00c148d66a190df092e150a90bc0f701b1457603c87a100f60cac21d8317242e186c1d69231246a48f42d6879d22ba491e3308669248945768ae8665246d48f63ce807900f60cac91a8015247a4574334801d248b3a84921ca6b2483299c5a28a6ea47f290451e8b451489457633e915d232948f618b8665246e13043f185e922060cec91dc4970ed548e67508a72a46f3a8453590f914d948d603d8079002a1e740c9814321be07ac02d80d90a86124c24b8d42a42f01e43d08019002a0c5c1d8805d08be036490b521d95724874565523384c22d5a90eccb9158d47965208a431cc628da21dc7a100f601e400c831706fa487430d91e5085a10ec24584951eae0ebc20286510cd6198c19592310f3248ae4e7833f8bc60cfc2f248e791ce1dea914c5f70c61489e26a8a4ea4471354548521f951e17dc54651e5a43a186c3d0807b00f200641959227244619847ab82bb245216642d6879d0f32199c334866123ca487c1488ea114c229ac536922d1dfd488e3d0921d00f201ec19592270c360c5c1be9223245616b43ce92250cd60ea49188799139f273c750922ca46345bc917c2b3052148b626a8a62a44b00641d7915d244948ae913922980f2006400a879d0a86164406c805d075e0fdc201849ea44f186c03d80190f3a19440c983af244b050c02f81eaa4471e8490e80190cc60ebc03c9221802a486a90fc7cb2369474e8e98a8aa43b1e8403c8c8d002a00641da921b80ba036490cc317242f302c2a152159ba636fc48e8611241d484e6df891d241e48466e9920aa41f2acc5588a7b241b0f144f9520b8c221c94904ca4302a228aa903c339066a1daa902c6ab141d480e56390f91581480656290f9157d47fe8fd87c6a3fb374c3e391fb227637fe6ff8ac4a3f72acc3828ab0a3f3184452a51f78ef62afa8fac77b156d479e8f38acaa3e73afc68cc9cd157a2b0c55a91e11a3147c62d08aaea3df47b429691d4a3db168455351eb8b422aaa8f4c637078a29fa8f3caaf168a2b027a3cabd1586) (ReplayFast.packedGroup 6 0x96c3ef879117fe0cb47b844d39d4229b45348a730d56472a11ec23900ae11ac79e91bf223213ec2b8831706fa08f41ce84d324a249fc32f8ea122de1d84195910b0222414c049864b02be00c23b0d2190525134e8df823d0806015c235857b0ae208e427d86570ce247648b784d3065601e439592070525134e235831724ce45bc893423d80ae11ac79e91bf06fa15ec2b88239223213ec2a28317208e0ec400c87c903da08f484b84d300f21d8c19587610cb248048fe91ed0ef605144ae8217174a0ba487c87ad158d1d868cd91d8847b07b418b87c90a8a08f48f585a1155e2a946d78aac847b0c5c12d8da124c2127c046865924d2192a11cc05708d63cf48df857b223215c42a2831706fa01ec120823d047208cc84b8761073a192c93091ff0fbe2f7a930c3170cea47f45ef814525411d8602b91bf0ae201ec84b846b1e7a44642bd854506fa0ec43b0866d0cb64982954d24914bd498618b92508ec308e411e824106464a543b051cd8b4247323b0c31720ae195c5ef920114aa0ccc9308760a54f01ec19552958c96374a82bd29319fa495482b5293956e2b3456a8ac8a37f1e648df52918faa2d7292dc25b24b549d65458d9d156d49ae48a8afb1716258c932c77b192e2a4a8dfc317181646fa8ffd1dd24aa472a8dfc37d00ae11ac646925924be31dc1db84050a8a46fc932866d0cb616448ff849f23ba004c08687e10bd549962a291f900320c5c93292552396197c3e386f3093e192c0099269864a065a932c3170cae368424f8013062e472c1928e76a37f015c23583b724b20df42a28241047a192c8df866d23fe0c8c52f51ffa4aa0c5c8e5cdd3239546fe02b837d0a8a46fc8fcca951b3a2b328dfc0570482496411e864b1ba60df42a28317237e49548e5c7a912e636fc30691fea37f015c235824124b208f43258233076e497c18b86710ed60c8c3f1926524cd415e5fc8ba50f522bc202bc79d00ad366682b8296920f2adc566926b157d141e6df91f8887749a455b861117f2472a02bc7a100ad0cfe4a9893912162d5c48340578f3246fc02b861b08760cfc1d283ab075a141c3308d99065601ec0398dcf099a354c94885b50a2a1f8493a52918c9e1d34944c515248d36663278007003a491a283c3171816141a37aca71158a2b34564919d148d141e02b861b067e0eb421d83a5237e4a44283832b00e6354c1d5807b099a373c1198239062e150c06180d3252a0184329821725260cc419985e923cd141e18b8c0b0c360eb400383170a0e48046cc877b12ba2fbc3e38ba50dea22f455d86fb1585141e30d83ad000e0c8c1d291bf062e194c9158075254a4a2427c850725294a967508a6d217e29ba948c057067e186c18b86650c9a4a4460592a49aa745bc6a952a5a37e0cac03d8dcf062e1d342a184f90186414c4e75291862e302c94840078566001c14852a18666085a948c0570c9a199419f83ab237e186c18b837d252248d25a5cac515062afc51785f70e0a0f1401b8b4aa46b48043bd895d12c62fbc5d288b10f8e3db439490f9117a2b02394ca7f14561ca455d48bda1f229ac13082ef083a33aa19fc0570c3622f419f86610cd248d495047f59d421fd453952a38f5a156c5478e3715214a868df832b00f6373c2a19217253f414c94eca33026a292a442c2611109480e747928c9b632a4c5628db115990cfe02b88bd246a0cfa5abc4d51df90cfe8df832b00f6373c30d83170a86030c90b905325360cfc6e78543018619944e7d2011d1e257443f87c71eda37545258b57240522f619180570876273c3278669033222f2929c4d3093d48ae393808c939f48d419191bf00ae186c18b929125364a74915854301860cfe19f866b24024a4c929433f862e0df433e89cf080a100c19f522b862e0df46e7848b252e1014335922aa53b4a6c3318665246e1f8c72c84650982004c1d7529b8c9a194432992970a86030c94ad279252a1f1c3bd895d10fe3ecc919929994da1bdc537529788be0ddc1d75293a5261dec94aca71158a2b2452382610d4a2212949c95d0f8e21fc37a923314d61bec5375291a4620acc22f8295242e150a947c77b251b29c409a8a46a50745bc14b527994e604d45244db195062ab455f8db11591486e53686a514dd46fe03c8dcf237d1fd63fa813514c629b45308a6b14de36c453347f5948a290451b8a3d148636c451c453f8fea265202bc7a10f3214fc90d843b062e015c93c9283065549e691a9278a51732ac51a5279a4f2007494484050cfe465c33a5289a4361d346e7848b067d49e618b92510646486c944865b208e1d3493c806f0c7e18f424f846509a54a2693f92890e9a10148cb867ea5130df46e78377208e01d432f921912fe3a8293fca6d14ce18cc537521985520acc75092188e9b1d342a14f6d9eda290202bd21b00ae49fc1955287956e2b145668a83157e34763558d1c8e9b485c2804057862e302c29f8057003a0c8c3f1921b062e0df487b9047007a1d3433d825d05721f1c8fe86f3028a1dac0e284c100dd1d363f1874d0bd2440c19d800f0e3649323a6c74d098202328cdc2b312f5015e90d8057065601ec2da919a80af14fc21d83171816015a942c2ab138148863ef8b5c80af488433786550fbe015c93c8b5ca443486c18b9221242e150c6e78377208e01d40529266a507)) (q (ReplayFast.packedGroup 6 0x2fe45d288b10d8648748fa87a90f56495c079802303fa405296eccb50ce94b0633a9047257216642d785ad24564a040c68d4d0c954af66df92be95e32bc432f913d2567295c92eca5f24b329548e6c52d14b52bc657885990cea45ee65a89de95e319d4823853d0a42150c280874d012201e403b928100e21c9c0c4864a8a7b0ecc32f83b500ba0df429e8af119bf1664646d2ad0f892bc632f85911ba6101492c8c8d24be49541be92c70bca127c2a1925d02420d441a592b30122244c149843b14ba2bc455c8a9509aa26fa578d2bd0ef514f68ee8c93227a293c8138a528a77324c82b877b12ba2fe4578860d23a508260de805722f619fc202837d041214ec95890750a7a1d8615392648a7b19dc33f837d0a7a16bc2d6922b032a499229ec403080a4ae496385e51b9e048c1a8807b0152005415081968a7749fc104c67f22f60e9c20184050cee08249589075014e0294030853b0c7a14f495c85ad0e4e08ec039815f028514f624b8dce8a77100c1fb840513864b740af853d258e17941a8834b052108268bd867f07ee101433b837d19be151427d91190a761d84379863d041225ec15491cd0f8908260af814304120a5a3b0c09325261d8496d815f258147368e691ea99bf0df428080a5258a337c96dcd4313854b0687692c0a2f731dc96d86f322f649fc70b92e0a2f74b6c3798c8d18ee19fc96f8e170806101496385430bca49741a88015012245ea96fc67725b618f41be8c93054e4b0a96dcc770cfe0fdc33b837d0c964b6c93f92e10b5e16b4046819525bd4b8633f8403080a0df496385e506a20a8496fd2c3251949fe750927ea5b70ed402f86770cfe0fdc32590b9191a31dc201840506fa4b6c1a292dd0122150c2d785ad2456065496252dd938639bc92e85af0b5a00421a2c295052e0d141a185eca5b70df45cd92c319254b66174896e837b1e740de52d78b42294a96acdd906b54b4e09090d0a5a3029c052916f00c24574038527d9d4229c45348a1d251628d453582ad24f94b3e1778a32a59b0bbc171527d8efa2c1c5ad4f3ba42e0a5a6eacac119322a1221dcdd5146506f63cc805706fa06f421d927d080a100c3388f3b24c94b2e5628e1b157d3cee95885990fc6434479d834d054149f60de843b00ae0df493e92c4a5931c7412a924ca5834b043be52bd92ba2fe495f527d8b5a16bc93e913d0cf549f693e806f054d49f638e819524f910ee0de805706fa10ec33892bba576499652e92c113ab39e43be443b8b320df41d884450876196429bd2871ba61dec4ae896317de2fe445886c30f921f148fd913b0c1a008c0ff92770e4a29b455d8aa91f8e37d476e443b86fa19ec96283b30a4214dc28091d9014a366c4ea41bd86fa06f42358c7709f64ac41d892650cae374c8ec916f25060a4c0a282b3087506f602b837d257a1f8c96381bd25894b1e20284030bc54af61be92bd25894afe95f8a54a58b2974961c77b258325745fc8a5514be4afe52c8e7713b14af60de867125772e6c8ec52b98a861794085874ca56f28a453580e1148106f682383b10a86119415382a1037a19ec6cd863f0c7a0654018849f01ae003a95ac15114914ace00780d8a56315c463b52af956e2a2c8e98d9c80af1e8402b52ada55a1bec37b8abaa55b2af43828ac2a5570b0414952a78b5a127a952c6610cda0ec2950d26b25422a2c5488cb9151d4a8693592751b3a2b1465c8ac8a5272adc56285f125254a7e92a926b0c1a49d2934ca2b1ed229fa932c6650ce20ec290cc5a1155147965628a83157e2b245668d751ac3358473151cb94b21a9452d40578f3a015a5d4ca711ad6291a113cba90ef5015e02b8537044d46c62bb8060a02f2ddc64b423989aa2a52113c2390c36015c2a2831706fa089c00b839f074a1e6480b91cb0c9e19a48f29279212e325c46888d5165625cc8d89267117a29b28f2c9472431472e3cc861b0a8a0c5c1be91cb24ca48044188f3d23ca499e6b58a451aea290a932c54506fa194c930d28d246f3cf409a8d9d1471472e2a28947229247e46b6897311aa2fbc9325017844e015c00b879904720e9430d846b0a8a0c5c1be86650c9a19848e58577202e486490088311e7a297c6b58a32a43302ac8295017862e472c2bb80610a8a405a903ca9314e22b1455f8a4709aa325c8ffc5f704c242b280bc019062e480441891e50f5a0ba412d8323202d47966ce8a94a397165c91b8947820a251a113c23900ae089c8e58571062e479492851fd80f24a9a8f2c57109f6186c18b865320a64a928e5c057044e13ec11c85710c360c5c332864d20a648da8dfcd7514d946c68f28a44866f45bc8d842278472186c02b8c79044e0fdc20186510cd6198c3cc8336a3273a8479eca63245a363219bc46b1e7a4a7c0828597066e4a7419cd16f05210cde19b83390bd53cf62358f3d020a48c40574f3d8b220c8c1928f3ca12f298c09a8a389e7b14e4829849f11e204d480e4947820e0a5a11cc79d04711d864a38905129e36bc00d423980ae14dc11c44d3a2de0a6211ec241232508e602b91bf0af613ec2b8846b0a8a0c5c1be823d047219cc32d84d305820cb68b78292847308f411c805708d63cf48df84f50af6446427d85710a8a0c5c1be83b100320cb48ff81ed0cba1d8488589c48ec32d748cd833d06663dc2196c1ed0cde) (q (ReplayFast.packedGroup 6 0x29743bd896311621ca452b877b12c62c045abc9f310330f1452643518b323962036c0a901ae193433286630f3a186c03683ad06a248c47508a7114da29845338a6b0ef60f142d0870510310d4630d864d0cca0eb49188d5506fa198c32686650a46186c1d692310b7213843bd896311622c043618351246a223695b88118e0a17dc4f98cf90f8a08a42418811111a0c6c5f38a1f01c228da1a8c77b12c622c4361895d17fa2e944d88a6d158e2aec5158a7f14863d1415683c5203e35ac1f3845325e901b605480d70c9a198c3ce805706fa01b41d791db23da1dec4ae896316ee2c041a8833e875f0ebc8fb877b158a2a0c5ab8a92875f25745bb87c5067e1c145608a8d21c22a9a19fcac715524384547406d8152035c33183af08ca1934036879d0fc639642cc85ad067d35565388d53945e48040708a46867f0cfc12a8d359a9a493219fc011001e0cfa1a8c7050bee435a07ac06f0549035e036879d0152035c07a434594d633ac520419b8d4a1ce207ac0f5068a35548e380f50c3629742dc84e10a460d44983819a86a310ec90192791d1a0d4c63d895d12c61bdc5d28bfd1b2e34d4851854083370eb46a98b2322de1d340cd91bd091617941a88290868b03d46aa80f5252e186c1be8a5d068a07ac3bd895d174a277c2cc8543242e39bc14b4345a60e0df430d80f5075e119494b8543242e43b43be895d12c62ff46cb83450876425c93c926106a631ec9808d350d4a159437b90a314c23b6c50e43458a3e0d126aac65325d1066e2f18f110e9903d652e8651255a1dec3e289631602296c52b8a590a1e355206bc057227a035c036879d0152186c02b80f5075a001c1a98c7b0dee066c750930283371e7405480570c3601b406b80f5075a001c946867d033649e263dca6f026a29122a0c6a51c6e35d437b87390e6e03cc22891c486a729b409a8a4283370df46cd8c4305420a9c91582a90c7e18f4018877d12c6365c458819b094249a41a986f71bcd066e2d6849f0a82024c27c819b0bc50fde5a4894886a72a047b48a2c81eb0df407a8b9b03d7425c93c92611d42156c53340f5875e119433e8c4301ea48ac2d682a10a3e066e1a885e481eb310c91585ad1cb1035e036879d0152186c1be83ab0ca219ac1d485912462425c93c928d1b3a156c95687c50b32035c7508a6681af100c1fb840500ae035c96385430bca127c97180f506a20d2c1a9800f00c20a9411b821681af100c2028dcf00f6125496385e502460d441a5835300c2085c0f68141054901b63ce80a90c36015c1be807900ee373c03686630c9a199406b83ad03d6066c63d8a5d0ef6258c45887292617295c982c70525f131ee2d787e302424a0463d8763260907ae03c8dcf075a193433286630c36015c1be82a7054205dc154800703d64b6e7508a6d14ce34bc53541eba50212845a5878112c622c4580872919f229f47b48a2881af01e46e7807706fa0ebc02f846503d64b6c0cd814300e2035c2a1859926131f1452b92f78e0a296296dd28117362d2c7509193a3264a665398a670ab6298a940c7e30ff9042e28f85e480db1e74054805700da0eac0858653197744f4974410b8f3a015c054806d07560eb430d810b0c3632ec8e3d2d713bd436e4b188b11ed132ee03c83ab075a1334270837d0a4616e486d8b230876480c93c928d12ba258c73c8ba517fa365c4588d350d864c045368a6114de1bdc35291c68217001c33e807900ee1c9c6e7928125b6035c2a185990b5e1f14750929880db0df465d806d0ca619ac1d7846525ee4b9c649406d997601e46e7837d00da0ebc23292f702164c1e2cc89de8217150c649877b12ba2e943f2807700be097c0858e6f06b51ff62d787fd0a8501b665d80791b9e01dc30d8405080619441d4819b21b61f940368c7b0b32489657887c498f7150c63d80d702160184038835b040a050a65dd13d00ee186c65d83af244a017403880d701262e6c0574cbb8c36101420183a921b648c484b9279251a3a8451a8a6d143a299c53782ad0d4a32ea982c35d22de0b1a981ccb714cd4c0609a8a328ffb042c2f441c38ffa070c1ad52ff8062320297ec5a114cd4bee15a8290a5f332dc52952f78a3e436a97ace41202901b617483ab0cd60ea48b790971d424a3493c8a1d14ce28d4156806ca1b716bc86d52f394c2299c6c88a6aa5e328dc51e8d9114814bbe39f81fb0e6d4bb65448cbd1479077617182e1044a0772975c3c50c6d4ba652e92e7949a296c52b8e1114b134d669a898c903341b44ad40f981f22062972ca4d1932295a971c0d900ba03d41d792e1880a100c2f252df951a326453a4fd582063f5296eceb513f939be1748a5f2546294a054c799015105568c681549387239c0788d8c811b023473789c281531e7405452c18ab62a9a8fac2bf05292bc652b86fb14b501f60078bb7016a004403e453d952a32f4524453b864e0602283ca6f1ad62912203c6b519d5082692a853a837b2b4c67540a9837a015c1be82090152151423583b10cbe374c82b40a98a7a2bc48fa84050cbe140489e8cdf0cbe374c1d38403080e101492a837d25724b1c2f284151b9e048c1a8834b06a601ec030925701524ab400a819d038a051428389270d26296292bc165052147d62dc84e106fa148c1d88465258213e496e8a5d088a49543bd895d12c6) (ReplayFast.packedGroup 6 0x22343ce87a100ae273c69a86590a86030c1be928118861284232916f208629c45668ac5156e28bc52386ab01c22212821c77b12ba258c5fc88b124d24abc5138f6914f534d61be928108ca34d27a4d15b0bc934d633d8543019e018412c8799227a4a043f1835d09420aa406b9043257d273e2a187a1220634d2446c37d00ae480c00b801906ee0ebc3ce87a1073e0e8c32686650f32150c06191031a6a01dc0cc82a714ba310c8b789cf1d1e258c4588b010d86223452c4d35a07a310e3f1835b0ec617a21d7c7990f42480c02b837d0f3a0ebc69a8c431e9208261ce82089e93166433a917b0cfd310e69a879d0b3216b42d780131e92310c4ef4f498f3a19dc89e89de9a6b0e8c30d879d0b321d8432992f52462277a3b0c79d19190ebe3d092030ec234d41be879d075e0e6e32b867124fa0e741cd8dd3258a477c6bfc145246134d63b092030f421e741d780570f3a0df469a8d558cb24aea69ac79d06fa166460592870a6e035c3bd92b712ba2e943d684590f551d8690187a10f3a0ebc02b837d0b5a16bc0098d35080619c42d785ad0fc609543b58b730ec134d690187a10f3a0ebc02b85ad0b5e004c3ce837506fa34d432c8f489a6b19ec6bf92c4875f166402b837d073e0e941d1864d0cca0ebc95885af0026166412a8d550ba234d26aac5af0b324c148b78d550ef6258c4ad88b116022e5c36187c9111a4ba27a4c5ad00261c747a49264a60b1f8c2d6835b04aa004a97acc7b1a5a0d4a979ca3902a22882974d2e914fd4bc65628d2d1591347654a8a751a3a2a32974ca8f15764b8e26a8c9896a71aac5a952db82a228ba247c48f093a1daa968cab525832d1455252a5a54a2aea95eca290e0a28aa95bcdd30ef625744b1896517f222c458089030d86483c3e2860d22761c9411686c10f4e008c53f84a315514ad65628acd24022ada958c5990b5a0eba726ce4d101d4abe8e889d90d5646f2952cac3168a2aa28ded2b51461082610491bca5131bdc5654c6398c6267291bc7e31cb148d60548a90a457249434a5215972e4b92901c7a1076535765048a7f157626c45158d5d0e51035e5668ac1158e2a1406b877a9927156c5474209992608243bd85f112ba2ddc19f52018e4a2b4c66e51dfa37a184489d926b15262b342ad8aaca37b4abc55c4f57993a2b7a6d8c5af0a8525fe6d891e7075e1dec8f5895d16ee2e9471b833e87671e6419c805500ae0ecc7ab897f0caa19748de8bd914b6286c52f8a551466292c15589c6a37b196c82383b108d6017c32a865d06fa46f427c878b052a051485c87f10f3a49548ef51ef9e5e2aca8dec5010f3a495405282c11776297c4ef85990e9a440c03b825f06aa0ba48de497f9eae01541d9833900ae25fc33791ef0f3a4b6a8f9cd2f14d947be33692a500be19bc1be87df05821e4427c8293052a0ba40a290b90fe21e7452f921512e6374c52a861119ba24545a4872892ff3d5c19c837d12fe1e7468cd1e71a3247bc8f9497f9eae0ce402a867324960ecc1d380550ce60ce4160916f12fe480427d91190532057c03ec07300ea01c403e520187660e9c8b78055058210147ab80570a02029c0308291040e082c1aa92d1024947de2968a689eaf01541d98339256214547ab865b0caa411c1d884650f3a4ae42cc801d13bd475e09a8a3e832b065414f4f5780aa0ecc28a833906fa3d5c33787dd0f3a1e4415482c1003a297c95f891710f627245254f5780aa0ecc28a83391eae19e43f082c50f213d5e02a83b30ce63d5c00e929c9eaf0ecc02a84d38a2a3faa1d9c33900aa0ecc33686730cb6134c92584d300aa0ce41d986730cda10141dd929c89a7015419c83b30cb619b41da805709a60df42228bbb0f3a495452f92ad1eae49bc3d4929901e60bc44ef87c714a626444f485a31db946f63d58f57a57a25ca269c05506720ecc2028fea8673015430d8f57075a0ce427d84d30ae2193c92344d38582134a19ccf5700aa0ce43ce91bd0a02193c33092470fc23b3c66f91c58a86178c2458dcea37b193c94443399eae0eb402a861b05820ce2815c4cd00f2123c3a64f5780aa186c02b8f570f3a46f45ec86690cc24a727ddcfbb205546f602e8667252e31e4334864f0cc2186c1608295237a02ac04893070a8546f61608cfaa1db25cc43a89c8a1af250439c4f1180da2a326a4ca5f066f475c52740a99596156c555406da5822b0202ac79900da11ac054861b00aa19443298c7909f615c478880a900aa1934036865118f215c427d865308d6151430d92831d4229845338d4914dd0156036846b0152186c1be80550cc6199463c84fb0ae20cdc788ca7125063a8219bc5712232151419b4edb877227ca19bc1ef0ef625744b18965174a22c448186c325063a844ca8a6114e6299c53587ad196e168438884a280ab01b423580a906fa0cdc55f8ac90df63b6c63c8a830ae22ab42578aad00aa2a0a76dc61b0cd64a349188a5c866f01b4235854501520df47888c790cfa13ec2b8877b12ba258c19b8ba5116236443d68edb0a0d3c4623585450c360df41d5866b246e48c494180950ef625745bb84f3149d3b6e97882ef25e536465608acb155e3644542406d8f3201b2746c0371dc5379e5368a6114d6035e4b187050bee260a036c0a906fa1e7406b86630c9a19940368de69cdf295c9828a589bcf))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa4433824c8b2f1c146dc44cd88622542202d0f914b10ede02f8c668767204487c439b97be018219ccb5f140d03e655f89f31589015e07c846b00aa015c327865b0caa197420183b109f615c400c879d0f4249fc085c2c112f5015e3cc805501f211ac2a2805706fa1e743d083b307360ce42b88d5502150e6e00b846b0a8a0df430d864d0ca60e949308947185d0ce61be83b70cae4a82085d0570ee61dc4949810b23d647548dd8daf158d01563cc805501f211ac19c83b7076a165c339839b0032101402b87a10f3a323426689cf1fd64a722cbc055067203e42a2837d0f3a374c94f805501f211ac19c83b70ce21e746e987a106fa1fd42cb91d923be05144a347f586fa0ce402a879d01f2151423583b5076e47e43388019002e15dc055926b0fea25ec15992be8feb47e4935921124e90ce63cc888d0cd203e4235805507361e8419c839f0032005c30d80570f3a1fd42cb89cf16b230be8b7914896b319a494e49cf8fc20aec5ae829f0bb202f40cc47f58aee251c3fa488d8f321e8419c839f0c36015407c846b0a8a0df43ce888d23ca47e479e92e70ef648c44ae8ba524cd22363ce80550f420ce430d80f900ae19941be8545003211ac446857700c22d64174916f139e25cc5f7877b240d2d6612d87e306b6085c2ee81ed04762f7a446c46b111a251c2cb4b539c6201824e7c7ad23f1271654484af14e925fe2ee835a910b367454647fd958a3674547474da45247a22c8c4c1254d015607c85710af60df402a85910f3a1e841d9839d1a31015602a80f90ae213d433787a10fbe2d746dd924e8a6f17bc5f3405581f215c42bd854506fa16443ce87a100aa0e7494380d70ef625744b18ba516021ea490786bf0d56486429b4591874a480a201c64f0cb60eda1cdc6610cda0eda106ca7b23de2a920f5c1eb156508265308a6714c635a453541eba412372a0e1ca47159a29c417792b4821749548e78b6b25e103e602b9203002e00641bb837502161e743cc81eb0a861e840e180f904120e6c20186730cb6164492584cd041a01dc5a94403a4c601e403b87270806197433fcc8d099b49c48ea44038cf249fc5dd89c48737005c30d839f074622143fa42098f42150c8818fa708061194266925f00f201ec30d864f0cd2273c0cc82a7253903e60e1837700321e8400b910306ea0df41d2839d0742082461780f8841b036490b903d00b62b9a07cc67901f201e403b872717b2271207cc54301b21d343c3878b01f1082628a902b0bc9070e1bb80190f42150c00b910306fa1984336866f0caa083493183b724be01dc067805f033205bc153839b0cc219b433786550fbe19fc1608295229202541748a5f14aa08249008aa90b42070a33fd1b506b21e2c33f439b8fba1ff2106c3770032150c00b9103074219bc33087df07363b3c280878b01f20d641ae820d00c107ae3d081eb24061e74085805712fd1fd632786690fe925fe4bf859919762d6432d8cde96b3347433c8b5913bd32ee2cc864f1919324e160829092ff16646498cbb12fe2d4c68ec65d19192d4e68e91dd0032005c5a98de30cb606643f892489bc70df48ee9255076e49fc02e805f02de452417487ab12e636fc46a833f1a5a276455a4d1d803219a4327819916a61fc4923497f99260dd400c837d074a0e7465d8bd912fd32ee24e8726992716b42d780129887324c5544c2f8cba34625a9c37500322714646497f938a3462394c72913b2290a394c9d91eb628aa0f5c79903d50ebe12a835a873745bc16090eb185d07ae08580572406005c00c879d03d61e8432a866f0cda19841be87df075e0edc33f878b05421e2c02f816f14be378c2cc839a8cff2d745ff8a5f1d4229b45308a6b14ce29a45a98a62875f0ebc3c584f912f60a8492743af8f222d74160924e8737374c90989730f8a47ec104920b122a2e2c19f870520362a9a0f5c79924061e7402b810b0f4219543ee866f0cda19842cc8019002e0df41cd85cf075e3fac5ae81ea875f005c28080fd22ad0e6e32a87dd0cde19b4330859906fa0e6c92f83b70bda017c3c5816f1bc60a840f5ca5f087607aa1cdc7dd0a2a14042f687631faa455a104cd1d151d07ae6e981eb2416243448a889716921ca426a8d1c83d729ec54592731561070e26a84ef242a2342085d20300ae0df41d7879d0f320e6c08581c3073e08220e1c3770f32042c3ce801722060df40f586750cfe49543f2917b23b61dec4ae8bf9174a070c49f921c83d7042c1bb87990f3a1e842a1801722060df430d83a507461f9444281eb0ca6070c174897e910b45bc4e78297019e02aa085c01706ee440c970879d02160df43cc867f227a29743bd895d17f24afc90e410b86ee1e743d08543002e440c1d283a3110a310c03c84cd0215310e30d80d9139e037c3cc865324f20df4930928f2536425c4ae89630ac62ddc5d28d9711622f1c97a8c7b06a61b0c3e186a51c6e1ce439b909f03f222ba442ccbb0cf90e6e90183af0f321e743d0805706fa221462186630735310e3cc879d0f420df46218d5506fa1e6433d913d25864a1a737c2b5052534d612e82b906a9310e1bb879900321e743d08543002e186c1d2864d0cca22344e7807703320a9c73749cfa07a3cea446c37d1d42464c5384885a406005c1bb83af22063d2420283af2406005c1bb91030f32) (ReplayFast.packedGroup 6 0x470490c47fd97f22a3c5a58963160232748198ba516ee26c450487fd1fdb2fac747cad71c622bba3feca8f17f240cc5d28b770ffa38c62b290310f592d2e1c886bf0c191ff654789b114121f0c317868f0722158c3fe42d185960b445148ab116963a3c7188d609d1f25746734e31935a28145fc8ba522121c9466a8cdd029e11546cfc0f31966424c3e24b4b9562148c673895d169635863cc8ac0969726b45028bf9174a2494884872519aa33740fe845501e6013c65988bf111a424c588488d88fe4142168c2d105961c144468b4b0f8a1e644f0898914621dec6a9c95d12c62fe45d28b0122121c9466a8cdd13e632740fe845501e61a3a5a5cdd305622d2a68ccbf9174a450a5a5c7990efa43e44b18b0113e625745fc8c45174a1c148d987c5169627a450a82b322852d2e241892502fa01a4447831b0a122d2c4724b5785660a7a5a5c2d71d320dac585488d8596289c1588a0113521c146e9877d12c62c0444649d586061f02168c79905a123363eb87c0911b27cc3a6d1af2092392a168c2cb05a228545608ab9158e28c493b8a49055a1df43e291b312c605f4580888d13e50b46165867b05a21d345598a4314560ab43be895d17fa27043d08a6c917b22941c9489b8ae243da3a6cdd30e9a13846e983dd0a461c1445e8cfd17f22e94492920b2212311466a8cdd162211540fe80f311d2226c45288b7009e019482848bd8e0a28045138a3f055a1df43e28963160227cc8d7888da1f2120c070882a85a3374c1688a0913622acc5218a2b151e0ab450781510efa1b0435f895d17f2482c1c4913504c6205457442d19ba60b443a6ca291482481455842d18e9a374c38287a1117a2fe45d2892505a2223245ec91b12ba33e43be90f902ee0aa46cf42d18d56482c8848cd519ba1a54979928b05a2138c40e488d935228045138a8b0ef613544b1895b16be2c0467c8fed13e51d363d088bc895b05448844351a31e2e6a165c7990f421e741658a7106a212b43358a2f20862b322f2c70512e624744669228895b1e64165879d06a21e846ce867d1ac234640b4862714ba0ad497d90d522d6455c88384630a86485c192913c86a31e841658a710f3a36743328a5d1aa60acc8ab888d0f3a1e6416587a114e219943318a5d1aa60acc55f8ac5159a28444dc8a9306a22ab42ad87050bee1f143e385a3062e1d3448d8ba5124a12b43d6435185961e743d08a710cca198c3968abf1f8e2d2a165c79d1b3a0d44165866b0bca0afc0b4862705221a8417492e70ef61e643ce92ad12ba258c5d28b010f56347456083170e9917961a882cb0cd61e643d0879d0bca0ae4708877b0f321e74956895d12c62e945808d1d062e1d345608abb1482467455e42cb86a21e743d08799059627548028d1c87672af467c8ac286a3198c33287990f3a36741d98b570566455c8a4927706a2223673e8e7102c6447a1a8c79d0f423674332866307661cb45ab82b322ae1dec8a490fd12ca240c4b18bb912ba2e948bd8a05135a28a453e8abb151a1c343858e31154e1f8c446919306a21f2474787ad0f5615942b186b31db90d461a88aa6a3271f8c15984c70ec613048b7918f06ad45ee3ce87a10e5a2d5c15991570ef6452487e895b172e258c5dc895d174a1c143878711141228ac53f8a8f1c622aa48bd92e89c63156c67087ad0d4201a4178862710da0514718517b8b320acc3f1888d1cb245e6260915ba31e0a828abc05f22f145263ce8b57181b40143e3474d853e05dc3ce874c87671e643d0879d181a28541d98ac0a1fb29ac3828a6ca1d7029428250578aca158c6594d6195062b1455f8ac91ac21bd2821cac9158a2afc2fb86fb142226e43e390a11f8e40f448d90491c9603e281ecba5124a12b471b49a382d2268c3134fd38c321b4c88a49d594be292c7e989d4a017451c2418943123a27ca7e9d2ad12ba258c5d289251b2e323468e8a59132227a452d8a57239617dc71b9147095938465308a6b14de384453645e594961dec4ae8ba514be4b3c2f242cba55a19f463d927906a63f4c09a8ea1148241c484b9279251e13544ae87c7103a2e941658e369fa70d4c63d86a5255a26544f68a6b143a28d42fb82ad0efa36544ae89630f8e2e945808e371aea46bc2288a12985f029c6174f3b8ff2233c79d4f4985de098416f4f3d82fa3f4a79dc3ed07de113c25a4b4b8b72148c5418abf158a1c1460089211692246c49283c50bee28bc5088b4b006e0fbc22784b5119222dc3f4905121f912b617882f3059a12b476e4e8f85e60bc44d68a05062e1f0c76e8f23154e1f8c17482f105e60a441ac8a0702d6048c22280609c63093473a4de791723b1a5abc9d512c62c0452b8b5714b1367630b805487672b1c5188a49055a0ecc3be4c0d981a27945218a411432339c1d9c96316020eca606cca10a4625744b18bef174a2ff443f8b011bce35ac6ce8c0d13c20ecc5154c0d85de038415690f90f8e2fac7208a09181922f6747895d17de2e9452588bd146536765148d9d157522f652c88bd01c2286a6f1c91b1801367607088bc9aab1bec52b4d1da55a1f1a68cc59925e1337e5b48c00997729d42ad8a7898cf0f145424c2fa23214125acd2ff12a1179652d8e3714b10d2e2f1834b0bc9273e007900a928f048408b488d8ae646c21d7c31f075d20462b884fc8feb)) (q (ReplayFast.packedGroup 6 0x28344da8acb157a2aac8f585ef0ef625744b18bef174a421c5808df5237647947ab48af95822a9c35a85a30ef636bc4ae89630b76157c2b08ba51b2e1d0439b87ab044207e450348858a5a2aaa2a0c0d70596221455a8ab10df61f1444282cb01ae19d44838ab915622ad437d8a01135216e41ee8523115e28fc157877d12ba258c5d28d9711de13842a0879d156523be157877d12ba2e9482d89631b2e2ddc2d58a0113522a2c82187fd194e427c2b1873f15de232c84748af910a0b2c06b8675115e144c934881120ea295491e839d014a2412457cab5120e2ae43bd895d174a16ac3d08a6921424174821488581ae0b2c48386750cee304c4428abd0f3a3afa442cac1157a16e41ee819f0a461dec2d586b5135a28144ae8963174a365c3d487ab01e622bc38187e910ce23bc44284e10ace013480448858b5628144d686b512c6365c4ae8ba50f521eac45787030fd223245bb8a8d110a3a3c258914e915f03cc39c873703f2427c22888ae9827035c16589070cee31148a4877b15961bec4b18b010f9b304c3e6831702ee320452f514981ae0b2c483877b01ae311456589631602143c616456b809e23dc2b54c4581ae0b2c4838675188a45243bd5271855e29128a4c5ef24e1311606b82cb120e31143bd895d12c6256c5808b97193a1f24623852d136a28342f792230a2245244724c4581ae0b2c483877b01ae49cc2968a0d0596241c4ae896316ee2e948438b01193a4a6c4ae8ba50bde1f1c8dd8c44a53714b44da8a0d0bde1c3c8dd8e8ea5272ad4947d2c115614a1e8ea87c4a5032b2c37d91f10f8949fe4598ab4a4fb22cc565527581fa03fc1495273952214b454a4b2582962c92938c95d17f20154408526b82563d92087c115021d49a61d38810a4cb098444b526386620a82930c91314b9369612a87191b49497e159924f80be48c40af911ea493025469252158dc60c3c3e0494d80262532909c2ff063e0d6a7a1cbf917fa3d0c472520b802a02aa904c2bf02ca07128ecd1d914f9481e4fa838f0d85481604d8a4281af1e6406b40f9862e03e452e520394ce098451e4d9f8b4229e20dec0870106172207ccb93057241e206bc0f90f3a4b2c3ce80f9059606f433880d71b3e47ec3e24d9f9ba6480c50289ad14fa2aec3bd895d17f22e9467891bb19aa367c66e5203a3b20f143bd8963160227cc61487c902ee0c5c6408a58a3b3386c53f51bb8d82317c8a1c1fd0f5544fe3f4905ea09b021c04083c507dd3fb6678877118b1379e13a84ee9aa72e3c8dd41c38aca4192094c25d057e1f8c8b7835681f30b2c0de86710a4604a45088abf156e2a0c56685ef0f3a2b1435587051aa6291c3d08a71038633ac1c6838312e625d448e892901f21a4c3e384831bce108a6f1c72315a620f26a9cabf0e0a2b3454182bf19b734646f14b25819207720dcc4f309d6027466d4129859606f4338879d1ba604a455891fb164a29ea094c79d0596374c0de8671033e148c0948a1515822b1c54292770ef625744b18925160233e44f990f90452120c22d83bf1abe22e41938cd102620602094c1290f3a0b2c0de81b90ef50c1618292568373374c0dc434594860bbc53641b992ba2e9429187a103723fb4355834512ba2fe435590bb174a337449287051aa643e434a82cd13d93fb64ae8ba514da2e3c7f641b992ba2e945fc81b9057e450a0dcc25d03712e3e360904c837319c489f81b9171e29627f6c963160225745d28a0913622aec5368a43210e32747f6895d174a35ac84389b114122ff427085b9202a0abc720513f94fe2aec4b18b01007a0f146148177038a0ad452c4feda40a168c8ec41298f3a0b2c0de867102522ac48fd8a7b15660b4666f877a82531e741658dd3037a19c43bd895d12c63fb45fc8b01137a28545608ac7150a2a541688cf913e643e489f838f19b21abc0944fed9fda480a902caa7155226944fe8d529fdb25745fc8fed0d5642ec65189f11aa629f27f6c95d17f22d2c4b18b01174a2ddc50489b1157629fc64e913f1fda328a901ca8d151e27d44ce8d52825308a4094868f08b613644e14b4d828a2d328fcc7e316793fb60ff8feca3df299c6b58a3ca3d3026c279474d8fc6048459e42d195822a1454a838f186906f63cc82d10f3a0b2c55b8acd158a1aac5178abf0f4229c43a68a47037a353a3a6c9b914222afc5628a5d0e0a17bc1598d1912361d3407c51e58e1e0f2431751df80ee0664152515d97f240cc56f41e583ca45728ecce4915bd473e18b8356a383131423851bba0ce3b728d8c8c909653e5e7cb87c7043e08a40d44885951a0e442b18884a33b05f43889154a32711643064fed988a3fb28bdc6a10c1d45ae2b98470a10f2e945fc86bf210e30d2622c5ef12ba2fe45a58963160232746228ba516ee1f0c31784831d1d0b463ce82d0a0872e945bb8a8b140226a4747856324ea359622b87a88ffb0bdc6b242d1859619ec6e982d1156628ac3fe916b20861e645638abb0f8a1c4462389b1141225745f78bf9174a40cc02a8811155237d456f8d4b8abe1afc3d448118a26204202ac37d1a9601528b5ca2b1576374c3bd8a8f12b62e5c1588a091362311c3e487c50e2244d426a8511229301a4725888f04ca0c6a3fec2d115760b2c5598dd30cf61e6482187fd12b9410e6738a2a8ffb2b1c2cc8a2b0ffa) (ReplayFast.packedGroup 6 0x3eea104c0d7000e29ac0f58abd15821e7455d92ad0d4a2a3450289ad1562374c1048673058629f468c838f1282480456a86a70e6e03cc17884a51dba1f1a104c0d7000e07ac55e879d157608247018678841318cc55340d99f521832054cc4d24a1001e06b80a91b3a001c06c90a9248d036606b80a90cce001c0f580d914e62b2c54a8a85149209841e284d5177e3d8206cc00701ae02a433481eb253a07ac00380d70152199c33480d90576082466d8a449f9319a409a42098df6082266dca6f152228b466d8a809ab30fdc1f748119f922f9a104cc510f8d03667508c7b14ce4a642d082088153035c0f5800701520364339924b0e4b204402b879d0dd1036606b80a903d603645658ab9150a17bc1e28c2d12362d145fc8aaf00aa42a206cc0d903d6496206cc1eb1ad219e406b80a9000e0af43ce86e924aa015c85492a5247e179467540a9815216e406b87250ce607ac291879d01b235a492a92ad1ab22acc55a903d14f535662969273150247846ac40a981ae1c9433981eb015143ee19182a08e4b07ac0038724a16f14641dd472598f649e46b4852d23ad1bfe37d8aca8b3f1bec55a44cd8bde295206cc9bd142a2b2c55c8a95150a1bec13940a981522ae42cf8a94800f035c37f87251b3a19dc334800703d642dc87584fd0f161e1c8ab806101b2118c313816309990366881854301b201dc088825f06b942de06b87250dfe367488c82c122ad1c960f5925d000f1bfc06b87251b3a19a415b9157223243ac33b8061216e058c3138463000d42de15b911e8e4b035c37f81eb0f3a1ba402b90a90e4a479a854c5710a2a13f2392c72525a11d2e008874a9d833b0431746ff81ae1bfc33490a91f76297a854c79d01ae1bfc334866703d63eec5268a4b255a296c8e58a59207b17dc731891b174a249471b90a90d293eee15b87cb223d364687d8bba8dff1bfc6c88a95157207ac5658a15137a16e406b85230df609cc7018a8484e713541c785371ae6246c35c86b704e5364637f81eb01ae1e746e98d691b2226a455a8a01156647ec3f08fbb0ce6483c48d902d207a1f1a7ddc67914aa14646034d9183d61e746c891cc9c0714647f54d9181ae07ac3924bbd9c061ea237fc1eb1f764a022cfcaaf09aa17bc5658a15137a2a141c783c5095e2ef46c88b790b3e22b44558bf916562ca4306853703fe1bfa66bc14519ad3eee0f580d70f3a3eea6b4d1f714dd02a60548a7b156a2a2c55291d323aa35a2054d2730a5a02a454091eb15ed3eee79291cd0e4b0adc3924f25956a3936559863315491c962968725158507ae3ce81ea9abb0f1401b82ab1f0e243442788711156353c0d68f13198e0fbc2298e4c99b709847dd4bd9858245bc16947f18bde19bc1e2850b071e13547e387f11432215613090ad19791fc626a838f0bde0dfc45688ab17f22ddc6eb8b2b10aa33c464b89e5233a15948ae450b8bde26744fa8a2114724bcc13082ef05563734438850b1f0d0b4e1c78293052202540a282d28b4b04f4018456b8cda146c5ae41eb81ae1f7c06b866f03d615ac5358aa71d422e0452b456b83d6035c330866f0cda15ac53989bd142a2a1455c8a31155e49dc8f88a5f078a41b443888ab006e1f3c1f69019062e3b1c1c68bbb1e4a29222b5c0d70cda198433781eb0b4a15ac3f88a6d1552168462385a1078a28ac50489b11aba3e1c1c6896d1aa62f8a3f8c0d70cda07ac2b5870501ae198433781eb0b4a1fc49814007800e15e42a180d902222eea3f8c7051d420b0466d47259a32246c67c90f902ee0c5c3f845a59566475470d4591a0362b4c4ec456ba56e10166cf87c487af168457b427396ee10120f5c0d70cc20f5c6e9866d0ad607ac1398a6b15622aec5468a7d1582295c260838f0d56135415d8725137e327c48a8261012a2e2c5208293192e0cc42a28fa687af15c428a85011fd613f476791c483d7035c33786610cda15ac13981eb158e2a545428ab9146249dc60085a506fd07ae18b87c70982035c33686f303d615cc2168fa72206164400b83d68ad715ac5ec8a568ad72f642b5501d977629226bfcc2519f115ae6e992f7149a297c5f3891b17f24afc527838f14a91016275856b09dd09ce18b8dd304e6101452b427386460c948c788f1176e00440078013203a254c48589051272098426a838f0d5626fa0f5c0d723fa007426086611ba619bc33692b509aa47ec95b838f03d615142f4812306760184926925f0d4248444df8c9f15f625d47b682730f5507ae1c790b71b9635fc0f552b78e0a29fa95ac705151d4ac6105821106b54abe61c8d248ad703c42b552a784c22efa94fc09d1375332e2ad8ccaa53705ac31350d582d24352934ca4f194a28ca8c9c4552325499e51f85ef148146fe0b292faa37717e41ca514f8bf217ec65f8e4b1a6614424d1c2bf134527762fb89dca29327b417c4507a4ce46fc2834f7d801e00447be8904865b0afc196508f957a2ac47889198a087407417788f0a0130ab44e04e8f940a41344f84c4591de29ea617c3c70fdd304e6218ac691df2ac49718a8a915f29ac530922d19311f3609185e88cef016c61740d78f32035a2a0c5ef164e26ec30642cb855e28d206bc0d70596150494980d70596241c3bd82cb01ae19dc483854111de1f3429688af0ec11f364b18b01158247c437d87cc91df))) (q (q (ReplayFast.packedGroup 6 0x3f3e3cc8fcea0030aec87d4fcf84c21bd4036859904d2142c7e784d51182230c9718a850a3240ea7ddc66d1f75311626a88c112be230c1e28c45072e29327e7c2690b5a16642858fcf207a04d43399000a07b1f842cc8135058a1e5428c900184c213544af88b323c13f3e134850b04c240f426a88c111864b8c7e786610cda29ea7e7cfbb09aa257c1e2879d23b13eee28c84c9004e00ec1ed450b952a1f842858fbb212e19a413e8a4e8a17142c5458ddf872e293a285cddf0c0600f42858f118cde38ce1628e33004d377e3f0866d0a3243c43ca4c5d8fba19b42648c5c80db1bd403687991bbe2a345358f111581377e2fb87991bbe3f163ce8a6c9bbf17bc2fb8ddf25ea16647e78fc524f9377e13492d10f32377c717c397200116d63ef82c504ba39542da81151c5d377e55c91d31f8126ee3b68ddf0ecd01b637a859913762a9c54689ad14d613541308dd71132230447e8973171615743cc806d205e2b024ddc6f525e24bdc4dd85990f324a0497088b315554bde4dd92f58b3222cc54849bb93764bc65338a4b25cf0aec62a49bb84d21e6496892e7072e098426a92f113fa2abc552809b05de1ddc44b887b11a20a1465e8ca70aca26ea978c2610fbe16649709177078a2a14336827ca5cf294c52f92e189aa3d42968c7df149e4b3e8918ea092a7003c00989529217003c00980111215254e0088952899f11a4267491f89ba0f1c4af46f590c22afc965879910c229c41308a9309aa2b3444b896d123e1e7413486f4923f21845498a7104c2135444b887111a20bbc48f8ab7000e4b3c36489e7813632f44f38284a59f21845498a7104c2135444b896d157e28444dc8ac505de1eac3fe90f91f8e1acc3588edc923f21845388799123d4b364948894923f098455f8acd05de2a4c26a88e511be2254580889710e2234404d8cbd194e0a141c88565123d4b2e2fb8fe69f972a4c7e58a709877131461d455d813a157427652c58d72054c5934fcb955a13547a88fcaa203135c880514f8ee2453a406c70d1019444682e911096f313545bc52c38b7203a25d5c307175540be75a902ea2030084880499b978e266a92fceb515bd128e75a84a2933f42ec4cf4b21a1762c82719c7e31c6537ee85d8dfaa2930acc92f4f7d932a45223fac0850fe934363ef8d0c827309a409c4da580263df22e9c5d31b4946be2fb91ae99c7151c6714e918fc63a42045c2610115482612b9208a4b71b8c92d52c184c24b3295dc4d71da141ee237907a9a4f0ab469352158fb24852446c44911194ae61598c68a0a31124828511d89f64472883c215220d3d46130855b1ea235aa48fcb41142226e40a5815315de32cc3f383c70c6a247c31752a982d2447a952c76f0922132a430c79910c14a76140926510e149ce1c78a609c3b187c70e837aa4bf05a497d92118692073a430c00710c2484492cc7e1173d4846430921124b240149285259a4222bc2925c16925f5491e0b19116a4871bec97c5211800e2cbc43051f388d6187a430c00723e609f43f08861158247c470d8f6090c3001c43091f304fa1f841cb923f000e21848f9827d0fc20e5c921800710c247cc13e87e1072e48443ce8f11255a492c9234f119e223f02925c4d505de09847e08c430bee3d4471b5247996e2aaa908ca8d15122d1454852018f3a4a8a8f9c86123e6297c3ce8a4b14ae293c21d8a3309aa1f841778a590bee1ddc43d8af51cc2286a8f9d1f315e3294c5788cb6a3e71e7452b920123e6299a900c86123ef3a843ef8e60a39b0f1c31c51c582d20b0c88b51b7828a0a625a1c51b0f25252e401894a90c32d0c43080071e131f847844b4390c2001c3f08b4304fa29525a1c00710c21f8413e8a5710c21f84003827d1685423e15b878e96872d0c8e64e3b9f762a325a1c861000e1f745a190f10576343416082c514aa10ec71d908f148145763b7876d0d9e1caa881c5451f4943c615d8a4ea15b09f4525508f94fa28a4823c4d5110f0aac443503d81360bbc13084d5112e23444b68871197a33ac30582848a1729d41e2850a9c6709740e681cf027a43c40b9835f042638ca71dc5ef09aa239448d8e3b14992d0e43080070fba1e3a430c861207a21845a18885955e2a944428aa6a07b0b0416282bb25512d0e430903d14d62af45608a8d15623c4484786b512e625dc46a8bcf1206411c5208261135a47b426a8ccb0a220e145a147ed8fda1dc468a50478152295a81ec8612502218496891cd18a249427ddd2731515336e108806090c340f443082a9058a0aec5298cdb14be156c7dd4e3b89aa17bc44a8afb071e14dc8db860d0de638ea430c00710c140f60038b2e81ef024407b80aa95ff1dd457f8292a05717bc1c781ea87af29341eb8a549f8711bc233876e9f7710ec66d8ea1245a28d49458b7e9b3b3a845354cdb9d42298a5bcc3c5095e2de2104ca3f0d46290a003c799000d07ae85684ea800f07ac06b8007041236748548cda8e4b4ab465b41eb83d6001c10480d70e4a336e66d8aa68e4b15c428a90a90e4a411c02b846d20564ae266dc00703d62af43ce8633157508260038a8d041229040f5800714d6035c66d8fc91561336e0038ac114d607ac55e8a05135a035c35a8ceb12e636fc46a81350ce629f41c78f830c1a054c26a8dc118b215947e14209800e035c1048a570cd2) (ReplayFast.packedGroup 6 0x417482b911081ff03fc08b419d827a06729c2c2af14812dae92a8b6aa70717c47724207840e07a25c1ce9d170633628d2c18f23491aa635482490e714df69be8a6ca7030e3c473531b94b24c6c52a537f95060e3c55b4add95122b74552537d94c227bc53451a19632059c0304c0f981e46829bdc5f112bd4ade32792b6a6f30984702537786ae0d7417f916f042a03fc18a537595522a9451e8d7d144927164e28a909cc72a4453a8e6315194dce5538a8925c629e2968d2d1151134966928a88a6e3096c3b3536f84161da29b6c9e5213a27829b5cab918362b020aec66b02b94da61578a32a6cf1944989536582c6189a9b1cacb148a0bbc5374b1b91d22c6c828536188aa113c2e0535f958e17c455c535d879e0dea9adc03b081930ae5428c2b15713dae0b58f6aa6b31fa4835491f8bf2247a722c2571c89096612c8165039d333e2508cce82c3058431053578ef62c1c61a5311a2de4c429aacab91492283c5184dcf899a373c30f914b26294d4e30b8056a1df2b1455b86ab15993dc61bc864283db07b47b8509997f212bc84c4b478cce2d1a390c72121dd4d461ea92b6a69f1f4c3c6534d8dee370453f534b899a0de495b440380da100c02b53498d42187c92a53478fbe09f29a2cc8300214d0e162851b1cb931266248d40a683126424e8642880711b42014235846a08c43224237846e08ec322533f8aca2b7a99eca451522488c99dcab5145a221c540532ba6562a42996d10926594ce654086f714fd4cde35a8a54a66b4adc0448b0d0c894cce1e8900695b70f4c56d53318faa2ec2997ca79150218cc53f532d9f0629fa995c6f7151d4ade3248b730c851fc628d8b4e899b125c249864281eb191424d8648817b4adc53e406d81521de405e87a100da1fc43f082c1099a03d2994c5f70d294c9e2188470817b02a43bc80bd0f4201b43f88b1301e94c9671686ea9c6719bc01e8e32a64724545c58c96a08f2a5455c8a851492411c5184ebf842605ca430c0191e3d02f605487790f4201b443085ad0b5e1fc405e8ebea64329a45358a6f0a5a29ca75fc8610b32293c3ce8ebe9e8f0c5c3e74ebf89aa3afc7a347f18fe228d298fc0fd06bd4c7652c8a5b263727bc526531984ae059c98bc03d039d4c56989861f08c60182989c6250426187a988c16b052d36b65208a491b5a28fa95ad2b515194c3e4d88a0915bd4c364d48a0115bd4c1e16287df0cde1e3a129c25303160732982c775110d4c0e3558a42a5ef1eb43d58c130d56474a97ac25303994b8604d80c08ad719a4161856aa5a32a945558a7913de2aa2057c105015d383e15e8e0e8413082452252cb94aa29643518a5a806300c41515035a06a1eb2940c5ef05a549fe46a9268a4fb0c745dd5261813628da8ecc2bb183d2e6626a8b98a38b1b74700514b80ba016c37750fb80b605ac58c50f18cd24712800c62700ae18827f3c903121d3f2e3308c6a9f77448c529411b8236170a5e6c87b1a89254e18b8bcc81531de43d080a8899b1464333879481eb21842d785ad017a03d452b879924b903d643085af0b5a02f452b88610b5e16b405e84cd12a502f616087e10776463c14f85cf017a03d2266c8610b5a3f2c3cc85af0b3213325ecd16f06bd133626684d514be295486e8a4d04aa4b8c1c788df17b21d0c5fc805d098e1bcc95f8c459c9e49324a9c2c10fc2254c12a8a4f0776463c2e7835c8fe321842cc87f1188a3ed43e24c458c0628e452088610b5a16641cb8fbb0f3a10ec52185f718891fc64308a39148227944c685ad0b72148c51f87f1148a3ed42968273146e14641dd8a328fe328fc52087e10f323eec5248a3714661fc413e4fcb8cda3f2a7e7c79d14fd3f2e3ee851909921e5488783da9e2314644b04e2f8f3a2aea054c0a9155a2afc6978fe68ec3156c5bb8ba5229643822dac66b20dd15ae0b49247039e072c118819c8a1731343e443d79776297a054c50b10c216640548a570ec21f7c2b540a98b6a0f5c0548af107af1f7c2b5879914be2c4c7178b2f0cda294c2ad83d69c5f1f7c527856b8ad609f26b6c66d0a3516d64308599146a16d44598a448b6b3a8433785b48deb0b0c339878e8ba72ddc5d288e51ada2bfa285c6f500da2a4c55f8a710a1616bc2d689cf01ae174c2f785f7156e2b144789261026923c63f182550d921c643b345d381ae098455f8f77124e25cc3cc85af0b5a273c2cc8acd0ba622cc56445d385de13546eb88df25c62a0c48d8a1113721f8c12a84c91c0e1dbc37987190d421f3c56287af0d2a158c2b281d523ca3b72285c06d157e4b2c7e5806d8dea01b4478850b14d617dc7e2450b8b5a16bc2cc850b016a174c09a891314ad174e05a87e104aa295c15d83970646374c2e9835c8a171e643b982690bde17dc2858fcf1c5e4004788503d95ea28b281dc7e11cc140063f08e6102693c462f7927e9c5f38bc01e8269157229ec17792e311be2ff457a8f11144d3f3e3f085191f7604d46b0c2c50ce61e52478c6f500da16b42cc88f11ac21f8454684d514d6098444b887111822e2c1778fcf1f7629f404d8cbd15ea0a041c78a290552383c5584fcf94d60bbc130889712da28144d68abd19d61f143d687fd20b61f2422c87011db923c637a806d0b5a16bc2cc8fcf14c623c4134903b14c20f148bb9001087540ee7dd88b314dd)) (q (ReplayFast.packedGroup 6 0x13f41e9863f0c76196432e81c10dd214843ce869d00e6003c0908355062e0c9488740738486244c97f407180e201ca3a6c2bf00ea11b45bd846f08c61a849ae837b09fa00f41dc83d32752003c3a686e9279e14540c1879d1d0e294c52884db0a222f3c4b98e2114bd4f3e03a846d16f60afc231935d08de13f4148837b007a4ea41e9800f0e9a148409086e922e21e7434d864503664bfc1aa474da7aa1d342904075857e39f48b793ce80e701d4039800ea5ff0c5c887cbc914a10cb615f8293065a441c236850488bb1c5402f86cd0ed211743cf910f0d3d457636684c70ec944ae17f832106b5443e37c8930a1cb063c32c8930833b19bc891803d033a073286eca930aa22a82821c71d0e36003a814c5e90bce132428f4f338fb62e4c1ac4ee987a239aa102c20504bd3abe27e8501074e389e05380609c4b144c7f14da592ba231c8954bb793f6128a5acc13d032d2d1e26b8cc495c332fc26c836309dd27ee3e2822d0f91273e3358c40936712bc2a58bbc9143136c408488180da29449fe8a56903305442c08eaf09fa02541be888085131f4c52b82890f32295452887970bde296440c866d1142293c28a85811d5e1e441458ae6914329341448a5514ae1c142f7895090331e3428c8515244e20642cb42898fa6228433086db21f618843c78ded05121f02450c79914a2295c52d86fb0f2e22841608a59149a40a42fb8a4f12a3169c3a145978b4e165a4a7c2c1129b1f843ca49398cce25a41d58b47221e104c2ed8ee892330b045c4407d88da13f2037c2b7052500ce35a8e20802729ec3518a7e8023389c545400f8022004c007806f00fa00ca476c6b305ea1eaa05ac563011b1ac43d440338026003c00888ed016a00cc04687c685f70a0c13f80ef04020bea046c6f3011923b60378013001e00444a8884b11d9242e9b084ea920b00dc79d48ed8026003c00890f912722f24872489b8ee6098c3f78e991abe1c4431848918a2638923a5c6530c9101f64258950805f004c008800f12a200bc4a680130022003c5f492fe806309743388e06805f0044009800f005e253c5ac8918805f242c1ee85b90022004c0078033005e01bc3d2874b00fa2d6432f864711da1bcc3e285990b5600c4393825d0fc613244d7889b0ede11b41da40318026004400789050062273c3bd89631b2e00cc448806f1366006c6d28daf0e6e1ce422884b1213e2b8203ec02f00fa09743f184c90ce207340e4915d057e05ca3a5c90b0e9619ac01889cf0ef6258c6cb80110026003c49c9417048a097400d86f703351d2e485866b176e02d43ce89fb0b4e1f1445986f31e661d2a5dbc0110026003c01990dc92170044009800f0066242c5ac88ed283625743cc8bb72086437656890dca0872e94821865904ba505a821c0130022003c6d287ab12a230544c99042936719644d9541b80621dec4e74b598022004c0078bc9062e4bfc86e490b921600c44e780b516b227eca0cc4bd282b230c4b2877a96b302d401880130022003c017806f01ae2d643a5825d28292d6637d87c7062e2d62a0bc0130022003c017806f282b073415c90dca82733041534dc79b8e18daa08c8d5257500c601890dc972b19bc5ca540f8a2e2fca018c0130022003c15d8030a81b14643368e24a817130c4e954098992102aa03c4dd0bfa23920cec19d039d1196232846b0bd1440688087c4a80b2a1c54b8aa327761fb2a01ceef2007400c3245401855e0a029ffc2bd1cb91c1e20f87070d2535863f085191ac12c1e3c18b0722110c1615f8304a7fb169c4595353a6a642a2569c7a915a63d6a4d5cb7d135541d628a9074a7f71e8474353f98b3a2a8a869c19305453dc67b884cd21a54fde00c8efa95cf1f443e086e317ee1b84053850515ce00641d853f5871e293256eca8915ba13aa9f9c4d515114fc62d38fd6a7df1a843d553ed94aa4fae2f88a589cef39dc52f53e995322a8c3558a9ca7cf431c27793e5950a0e3c55c53e395322a1c54e8a770be2344a9f0c5a714a1382626a8e089fc30e7c1e78b7b1fc14f7e282910705254f7674387c4a7b7136c52853d9862e4f5e2d387ce98eb08d463a4fe19fc24e1a183c30705cd014e02980c0a7ab195459753d38f521eb422680e522714f46529859d14a14f3e92b80609b571adc6d553cd92b20b9a9e5c515269d4f260b58060a78f00649e2c13d1df54f0e36d8d84a783051414353bf82a21ad45be53bd877e0f0c56c4bf38fbe2fca08dc54d02354eee6118aa3155e151c54a53b98cba1e3a66bccd709dd4ede1fa83d486f30de49dac4cd087d072e0e681cb04ae05ca9d9cbcb15a22c361928b0ca7630f3c1cf840c9c0301845d98e00a75f17bc62f53ada41201829d5c3cd08154e8e26a93a309d94ea60c6825103994e9e0d98648a74b0f4425b840ca747308c2a38aa2a743056c0c381caa3530f3c8d44cd597f244240a58723174a17c466a8cdd232609c417b88e5101e441480a539f8ca2187a9cec2c11cf94e6e30f84910ede100478c53998aa23e929cbca6519d628ea9caca4b19d628ca9c9ca710116291a9c8c7d721ed4dfe9bf8a92a71f083c10a835a8e97004c3a54c8b8ca6322a744ce8920a14e3635886b3101d24e6009800f002224e2839c6bb20e54e2e32e8cfea7131b7c3b453878c9a190a888ca6f14d229cc94c8daea0af) (q (ReplayFast.packedGroup 6 0x18447898cc7049a0e345764ae785120aec3e88b5d0f321e34337840115ce0c3437687c11a0a5164a28914c9b4743f477c48c184c223026b6c3c51b6e3262144c78d0caa295c6b68d5d0f321e34336865508021e5c6e98a4d051229649e887051df12b9e3e8878d0cda1004160830d18d22b9c5ff4d6d8f361e3432a8a571d3e17bc21d8d5d0f321e343368a4d14a20f142d3895e975f13845d749dba4c6368c6b684e11aba1e34336866f13b5498e6b68e9e9b471e3427087990cde10043e882c1061a1bb43e0829305222ffca2c945102de00546d14d6d8fa21e349318b5d09c235b2931c2bb0f1a1f449318bf70f721d5c72b52638fa22d7415d94590f321e343e08b93098e498c7d382a1064a51142db54598bb23a92a2bc585172535763cc8d5d1c11515654d84d71519514602f805b0b1e48526aec78d0cda10043e8945116ba357495c830d15cd35763cc9451003a3a1c3cd878d0cda1954337840109b6137454c8a771446268451d89f914ca2a6c0a88d5c95cf13dc57354518f324f6a9cdca1f193228a274fc40114a92ebe52a89db9466286c527888714991e363e88baf0fa21e3c16087d10f1e100415d8a3314aa1e5c3e8878f05764fac3e8878d1d3e1e6428a8e870f1e0aec3cd843b0a2e0aa43cb872d143629645268a4b14a2054401b84db28a2276c44b895f10a24e6c48683c103620c64a29c7230fe951465fc8bfd0c22183c141837d0d4202542828def0b12096c952539b90a206b448487cea41b151c0f54e9f8fa22ebc200920d0f3238249cd87d10f1e0aec74f8a551466286c4438a4ea8631bcc3e7539ba41a1f443c6851b0f1e0adc9ea8288a41b1f443c782c10fa223e43c787970f361e642008e0905764fb421d88c1171629445198a532576293a83bc07900ee1caa7dbca1d04c2286263cc8711b992dfe515920d143d024e049807093b7295c5298a4d078a16844af45d59f6e28fa2d2ca3314aa286c5298a4d13b6293a200c6610fa21e3420086610db6188410581450c3e0df43e887990f2e1e6c589878f055206fc0b6801905760d0421d87c10a8a13d463c85a51c12293c0f58b7f148617dc52044018db619843e887970ede1d9c200871d048208fc3cc861f0c420df40a2879b16261e3c3c682a9273614542ea8e090f820ba4153843b146609fc4388879112e2e2c83b921e88031b6c3e8866109221d9c3b787970c3e1e34395840127361454a184231847e08c43b3544f946e27bc51c4f6f88fe3dbc0ed4d119a22250a8e2c6632389513685c82a2a8971da41a48764a89328ac3558a26a88f0abc50c4ea59bda0c3c75254458f820cbc2475443912e24344688b2904f309e427754418bf623940998634a87f0acc73e93cf0c363c0a466c5811199400e8018642a87b0ea401e44a7894e1702a1dc8c5125550e618694378fb61f02a1ac3dd0a354c7e1dc931ea8670df49a4531f8de63bba604c2c122d11bb61868bf70eae4c7c14945a58cc23d8c9cf8c09079610041fa939b0eca1924376820b0b4a05b2a18c7d128621fc24e2c72d138a36524c1c98312c547266f6816b0c4e447414b40a1814201c21f9c3f3239150c632a86db0c421f4413e8b2f260e3a441e5871d16b22182a17c3171736293aa16c375280550ae28d8cc884bf0d641af823304bd50a64628882982f0f548be8c169aaf355c6c754278a2e3f4204fc09f0181218607a86491df649ec43045a5803200542d2863d0c411c6638b8719001d42ce00a8d3f2166126c39346018c021ea21c3ccbf070e2bba139c65d0cde19a413987970a2a01b45268dd3149e294452b92ad12a109ce32e86690a2a01b42dc866f0f4a2eec18b8797255a1f3c2d392ad134227e45438a9f14ee2a6c1398a98a84b2a045428a7b0a5a29f2a02ca9f280a2a62a11ca8115f22ad2051c0a300e150865448a87138a36ca954c2b7248e4aa25a8cb511f31507e93a8124a2c325744b18ba5210e2c043d587ad193a1b048b0541d8e220c643e3541b8a96180471047cd8fc61f32a0bc79d087a1a7a794c5f91e5138467088a7082bb0eac0ae53cf8c42187c0b583ad00c14e9e109816ea5ff194c837510ba17626a2751cacb153e2a44661d0c70aa2330a376c1c1274d1a76190800e84a307041af40ab861a01cc15f86a10f6202ac634829101421b645fb91970f361a743768ea306ae09440d990eb8c8a03d43934ea3821a47f499a46ed86be0d640d9910b0c8902ae18682bf05261ec41868073015603f43cb8ea3167a194c3764ea3861a0afc3cb829320de02ac376927516791a7634e8169028a197c52e877b12ba2fe452a8c5f0c2a17c453f838f151d1b5e528854714a51a7632e921080e70afc03a846d08c611a42378b7b21d601cc37086d7061a0a440ad807126ba0dec27e803d07a61d3434e93a9001e3a8c78192118faa2e7a751c7db02423a8c1ac469d857e0c3414881450cba070429087990fb60d5c18b869ca21f1bdc564469d94ba2f2431dca99153a050e0ef8a9e80e701d4236846f21d62dec15f80730312056c0a1832d0d3a1ba2196c65904ba071a039c07305d201d4236846300e24d741bd832d07a60a3c01e874d221e1a8431d510f857e19749088b9e8e9b463c8c3463b94ba1dec4ae8ba50f56297a039c07508da2dec2378463057e0a4c14880a502b601c49ae837b0e9a) (ReplayFast.packedGroup 6 0x1f34091849d021e0d6c120802ea8c730dc36d8b931ec61f040b38deca8c31a8c2f88d28a8bf15946b2c0991a6d15ee3bf895d174a158c6b2857a9eaf421c7ab545d98961ea2a1fc653276632d2165c2cb14e13d0e3b887751e854f861448a6e870f3ea4307860d02960e1a9d1cf35279d4e461cf935ca64f04842f452a98196024a1efc3df09d535b62f78d6c80a7014c2765257955e12bc5654db79b6e290287ac4e127453f8601090f48b2f17dc2cb470780323f821a4c77901c103e614480f881b70d2406b40d58bee1c1a052c581272101c6052807081a3034403840cb819601c2056c0d500e102460488070802f005c06d4015802a02b2922c01501b54836518842915093f4e04d88e69aab135c2a7838b1b19348e9fe8aa6977b355454f49b3a7c2489237fca3b026a2992045c6c90dfe022c7e9801d0f3e4912045c6d11fa61b2404586d58f3e49e2045c6ff0da21e747e986d30d921a840458a4514763ed451c8f990f8e25d418b8d970e721f14122859d0576348c9bb408b8dfe1e7436486a101161b5490689b3177a2a7a906cbbd153526ce3ce89b29e231e7c53249b38df60aec78893dc8dab1bfc7e986c923b2425a045c6ff0f3a3f4c36a8f350da61b24350808b15222a3484b8a8714ea1bec4d98a8905761f8409182ff04bd022e350879d1fa6026c5a88a2305561e7c0454bbd8aa21ea44b988d500b11ef63f087bc91031e7474346ff8d92220488c86c90da63cd45de879d0da21a8437f4bbd8fc2160c28a81231d991bfe5de8ac115461bfc6728aae977b296c5298a4d177a152c6aacb4515352ef62578d551779022e51d808b14c944663339426a22b154452748819102296a7e9c79d0da61b241608fd3222a1e3c3f092a9223147765658ac127fa2a8a8dcd1b91519446674392249f1b0d7c7c683588e431c84047507d8ef622cc4ae85a3174a42849ac40d381a601c278ed24701420a4a6c5c4d51e3a1dfa497c4d516bd15ee26a8d8b0efd023e007871f011d006e5648773264e29141868291028a006c2bd87db28721a8452d91dd18be2ad22bdd327148a31a404a8aab0af62a44497895d16ee4cbc2a3907c925f1dec564457b95921dec83e895d118e2aac5649327148a0c3400d8c69014e1e5c5618291028a1dd43b9859d173a3394646857b0a6a1a1462f8ab517663624a1f89de8af70b64906401ba64e29141868291028a31a43d28ac90eea1dcc4da85450f3629bc1328a5b22322aaca2e85891bde15ec92b80a5247a07bc0b58a9f145a006c55a82b106c21dfc3f78c5f227624bc2ce84571b4a1b1a88ccc69012a4462a2eca91264e29146348545012a2b249978b7719f94ea61588a2ca65f1dd4276532784c248363cd8a6ea3bb0c343728bb302d2048c799835f064645fa88cc30d052215142c08ded1522059451682b1255d43863c48782a1af1dc43d484e30c1942f6237835906ae040410780609f1b08cc8bf4c4f983e313c63d4d7980e6322a648c5a10ab643845bb88d511fa25cc3e489fb1e46284c3d64c8795861e642f8920d153d2b6e18583549377045499a47fb8a8e0e3c6484349869219e233fcf8d154d13461a481730e0a134455387dd2246295a268c1730de60d2478985b9033b19bc16280270fbe097428b819d00f626ea1a4cf13069214543cc86e92152015c0b98793057a4aca1a4c1730f3219fa0d9c2c50f2505ce78987990cba42f428b8515007a05cc9ea8cff058635e492a86e9275216ec0d981cf028a059488c834905d20a3c282837d14be3c947ff861486931fec0b280710526446405384f900c22b6c268932683670d2487581b3052116ee643833d230d05ce78990bd0a2e00f432e82c50396063c32e8f13217a145c01e82c503960624983819f21ae073c0a2817303de1e6492a851523ba145428b932f14b6145452c86f7250e1bdc884890d15f62fe4587897512821f1c69690a724de1ea40cd86a70e6e428c11280f30b76269471450d79e2642f43cc93070a2a09148ee851521ae3ecc65b8a3ca1af1e6492a851509c2516c4148aab155226944fe8aa519aa435aa2dca590c66296a0e5d3f70395514682186469d7f3afc0b9805f2549513e32e82bd289d42f616290bc9e274c1c789544f882e321c1058172a88b14648625263830629628a9c7e117613c4e78987e100da060c8e34f13976201b26ecc35f06ae04346ec4ed1857a42f2569c38f0d6a2b4a74fca25110e2a926d1ca6314c228744438a689abb2a545428a491462221c55c4ca5994a2a523e8c7d115512bb65528aa90d462aaa573ca45289e28fa3e8c7d1151d276e2ce8e1a8fa32a7495d8a428f1b2a6c5538ed11481100620f915285131cb43e884010f1a19bc32a866d0f3235741448b5d15ce1e6c4ed87970a2a374c7438aed156229f45148a6b14822aec0a88037055609846eb926526f6214448683c1036206b4391821d0fe92bb63cc82890fa22d744ed85151d0e1e3432a879b0f2e10046e98ae71aba19b43378aed133229ec50f89f11de228dc53080bd24ca36e415587cf121a21c41e48f13198e353c3568edc95db19546e98db715da368a6dbcf6d1df12bb646088c31931276e4ed879b14c62b9c2008a8b0f1a19bc9798a390caa2a34510866d14ea27d44ce8d5d0e5a0aac01b82610bde375c44b88511236243443881b1233a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x51746c58df50a22522c96e877109ba1b0435f89a7009e22f489d53f1a7c227349ea9053281e526423087a526061e8426a88d927d223445cb93f08c83273426486570d421904a09c7e30ec9190637986412825528ea5186f30f8e529618b8cb4a94700ac4e654a18572063c01e91aaa3132acc3598a010c52273439687a52942258c5dc87c70f8a0c5c7af85ab0f4229a465a83192892407403487f5006e4622a50c7a50efe0aa48b8901ca6f30bbc9bc549f8ece1244395549d95621aac55d5499a58616e4a2e89cd0cde1a843e286f30fbe4492a48c9cd29321954a485499a93a1e94a4c8e76a93b1e94a4dc01d1ced526698187a500da4fa45588dd3139a0aec0fb924f23f62542029c03700a5525e342852e9e2701b49ea87a11e2652567508460a9271dfc5f793e129172acc35886b3140226a46fa8cb314022acc8498cb6a1d31f8c82190e9291552464e687e3174252441e5924ea9234c0c4e693d520a61e941ee8e33291a1ed4a47d1d91ced5236a2487a5203a135455986b10d6628044d482ef04c22bd47d2887110ea15945778b5f1d8e1072a45d043001e09543b3432d82b60cb2265c46709955226a2e93e10efe25945f789031bea3c8ca448385290d4f869f08aa4a91351743bf845912ca240c4b188b10ac2521c60180b72031521e4fd9485a8fa2acc360930ea8fb1acc355930ca8bb16848ea93e18d562aa29c5c6ab0d8228247ab8abaa6072a3c3558a8aa49f29fc3558a7aa4771f7c759518f86460c94007514d8ba6237a80ece77203a51241559053056243bc15492550d420cbe1978bbaa0a74c0c51f432f86460c9400787df1d660cbc910501d9cee0aa492a86a114620aac1588a4921de4f543ef8c07203a463c197d24f229a3414829923119f60cbc25d84f709f248ec238524fa7aa493a80ece7714620ac487782ab20394df63f1916f06b20d5c091825b00c14bc632b84bf0ec947a61598c1e876311ac1d850c590e6458285bc5550f5142b61c787712276328c0a9814b1e6e32cc22c91e8a01b194c06b4fe78ef62e9c3fe4b618e1e2d82165c46105953f1635087c09e5f096c9c7876e90331824806446190321184a3d92f09dd71f4c1e549cb8ec223f2230ca610f6a29bc2308a631f8a20644e58a670b42350447f88d5179e325c7eb838f077229a46858eee93971f84a3e846114c629849168a4b0f6a29bc7e288191a2a3bac534494d857625323dac7b510311fc63ef87f08b271454862446188c228d440c859305121f543cb8a6f1d6e2ec45368a61143a272c53486a31afa2fe44a08a4b003a3cbc53349cb9032164c3ea864f2159164e40c85930c9e2e8453389cb1496312668591a49397272c53788190b26193c5d08a6708c23f1450e803b187a29845258037095e2184487819311fe3c7c453837d07e130f632785170756103c20983d1216d2e8628a8ba093974f842c9c8190b2629bc3dac655268e292a2c9ca4b0e5a206415d801d12d6164a230c4611495164e5308a6f14ce12bc7e28a7328ba14e67f3897688c33f1440c82b727aa25ac537846106fa164c27c9113180e332450e8a690a7234143da8a7315aa17c4536879d139514e640c82b708c2164c27c896b27aa444c50e8c3d06fa29bc7e285390426015c4e5ca65003a272a29cc4610b2613e440c82b70a71272e5308a67095e16746248f688b27206415b896b007a118414982951246164c32e85bb2715164e108816f075a45ba29cd1131992248c0b7446188c214545c08a6688c320642818461124601c2230c819180e13f461e87b313962cdc31f837b0a72118400e85929f8b4df45318fc5003a292a7e2ca4b1f8a29bc40c94838caa4d1a7e2cfc514e6299c3cb863314d93f16533854b14ca18cc7e2547f867a0a7aa3cc13d02d951be2d085c6a6fb13849be85b90a8e51bc94c537d9032299ca3f937d0cb61464a3c537da8fe206453384e114c21f84160922d04ce29a49be8a730f2e0c3453694818be20b4a9beca670fc22064a3f82c104ce4f54270922d14de15446258a650f3a29a45308a6d26fa17c457d82d312ea24faa3fc4e1103228d4a3f864f0cba196c9168da2a8ff299c3f090aca8fb29cc1448a6f0f2e1e64536899714c951ee3f083caa8f330f452554778fba23e2920d1af1b25206640c924114de4f861cb8a4aa48329ac920806d27c1490640c8a6b149600741cb9240a8eb199c62053e1a7fa299259ac661166944fe209840f091a42de2678c409ae3166c6b8910c9b270f1445688df16723cea40cca4b14d220641448a7314d642dc4ca89ed003a4c1ca078a67143a29842d08037078a32dc6238f870e222434455903319de44fc6b4c91d1d3230a240cca6b1ad229cca378a6b1ad229cc6c98a6714d642dc28a8a6907763fac51a843b17120aa416288191439364e5358d9314dd42de0368a65216e299c2ce8a630a8e292c53584d714d217bc15d93e114c20e3c4598dcb14de05143ef912319f64a2a9f0d3fd14de1f7c336878ea16f292c0368a6514d642dc5318a6927c22982a39c8d109d951c62cd8551100a00ca9f0c5a70bde2bdc3a185510df64f84539546f8f322992437c66710dd51b60a58f430ea951ae8c983911b1951a67ed860ca8cf1ae40a78f82a8cb0ee42884c7d85720d5a017c25d099219c4018876f0d961b6c3718bf718fa) (ReplayFast.packedGroup 6 0x2bae62e8515004e00ec2c98a570e0a2bac6b9892106fa230c85484bd14a131763ef899113d2294c985865517623acc75b8b9f14360aa45268a3325ae00dc0a884ad122a245c4818803035a06c410e89ab17c63c8c5094c53806e246c9204aeb8e0a27cc60083b9281a29324e6cd2f14b126be3d0846091df126c39548d38f4e13aa115c635045618ba197c0572151072e3d281cb21de234c197905311de14549f09499291e1182477c7a5039643bc4e687df16ba39da197c7a51cee1e940e590ef058227343ef86a122460cba469c8d3249e2bac98187a5039643bc4d782c1009601b49f484d70aa20dbc6e9914d11dd234e3d281cb21de26bc4e687df0cda234a575c7a5039643bc981804b00da4fa42a8836f15ee52224d7d05326061e940e590ef009601b49f484d70aa20dbca448dd3139a1a844d793e115d65124629866d249e3e2c70d8ab298a71e940e590ef009601b49f4930306de27343ef86a10f8a1bcc3b284a11b66504447f4aeb8fbe19bc6a69124935f414c3d281cb21de27344d789d39ac238ca4d7d4490f4a072c87794912606012c03693e909ae27343ef86a10076221c927866d0992317428c8d0d0eca3a0c395436f8f4a072c877804b06de01b42d393e886df1e940e590ef0b42526c9f041cb83964f84a44804b1ba626bca2e877b12c62fbc5808df523ca521a0e5c6a1139a012c3f18aeb09921e944e0901d0f06256c01d81cb0b321de43e286f3249a1d945ef825501ae4fa41b793031fca144c2f692d30246003c030849913a52bae4e6924f1a3e09740e58599249e1e943e483170f8a1bcc68f89cd0fc61a8492685d115d527063f1825d1381072e4e687e30ef252240258dd30d421e940e59449203a1e0c4ae8963174a2c048f28d1f249e13246d1825b17be1dbc37980d70f8e18c49f4817d18a600fc2ab90651055368e4e681cb1a3e493c02587a5203a1e0c4b18b011ba652248f2895d28921f8c6d18c528d1f1acc70d868f13e5314e025948918a626bca42938b235e2aca6d1c9cd21ce3f9487b4d1f80961e9480e878312c62c046e9948923ca22c45dc9449139a1f8c3bc89af0d420f7401b867b1a3e091412d8e75035e05f46d187650de62f9a6d1c1ff0942131c7b480610c16037c9864d1f8f06258c580804b1ba61e94a4491e512ca2fd44e687e3135e1a843b78767293e131c10c82411cee52146d19053068b0acc9be41cb939a1f8c350825d2282048409181cb13820d1492749c189923b0a1a2c317139a09743d287e30ef252240258c530d420f7401e877b0f8e43e437991fb1412449492680d7098e13049f48061001e022418f9209068a43120e5c9cd04ba1e943f187792912012c6e989af0d42270415482af06ae414c174916f05fa131c0e5876f01ae19c49f4924f0ef625744b18ba516021eb45b0941d0aae52124e0d141024227343f194890096374c6299189098e13242608129249e00f400790530f0a25744b18b0123ca347c5048ab313820bdc9c549c192c62c040258dd30f4a52248f2877918a627344e080d722c24fa24e0c25d0d4208c44e081cc9c8f155c7235489809652728c4c9cd04ba1e943f1877900961a84926876f0de6035c82293e8a283273412e87e30f4a2bac18b89cd04ba1e9435087c70de64934260918f1ced0dbe26b8551135e27343d288930f8a27ec29786f3090200c4a42901d06dd3ba61308e9589b6413a575c35d13830ae473b48d3a11e39da025c7a5009639da3a8c1210fc61d44263912a86df00fc2ab8d6701ca14cc298836f09021a1474a464189ae0e3c2a88d8c839729b43558a6880971e9457590ef13821e944e68641039600ac80e94490096414c3c2896517ea258c45889af006e368ca4283c117a60fba025c9cd0c82072c01594490f4a40743c2896517ea258c4588bb9138226bc39682b311a652140258ee9028a1fd473a49c18f4a273432081cb00564074a248aeb21de27043c2896312ca2ee45fa8f97028a368c82982b31dd300dc77450e7a6061354a2f4ee985220a5417480951ace3a3607680c09b470bdc6b380ed01e231c2575d4831399270603189af0f0a27044b1905317723e5c01181ff02a232cc55990930f8e087c1148ede93831dfc4b18bb90566019c03189af13821acc355870d13521f1c76e821f045229a40d482fd228127063bf89fb12c622c4a4485b900c626bc4e6872d13622acc3608aef1196439c57549af8d7e1ac455948d387822f4c46948bd8aa22e623dac659031e191a0e5c1cb0de61ed20e5c9cd03964f5482986f30c821f742c9930309aa22f415e93b883971e944e686f30c820f7431490ef23121aac3608a090f8e41143e2831727d216ac3d08a6d0632357c19389af0cb2063c8c382b9007a072a4d7c3190f4a43bc3bd8963177227343969449203a1fd474648bda60651241ee8887291a368c3d08f5f0f89224638d8ee88f6b32dc9f04641a49e1904a51803b0f4a40744e68657117a414ca4587b521de27044d7889106fa4c0c26a809b187330e427749c18f4a528c80e9449194225745fe94930d5627045365493a7c21684a4947b5939a50343da949927c1522e4e686570f4a1e8432193e927e31bcc82248bd8566273415083170f8e1bcc73546418772493c3d294a3203a512432093e127e243bc3bf895b12ca2fbc5cb89030002)) (q (ReplayFast.packedGroup 6 0x3ecc04d87a515864ab437991d918f64d8c8d2925509a23a8a253c33f14b60cbc92c8c5710510fb6197833f174247ac4ef833f065e2e848f587c9062e2e6c19f832f174220a45618a0d136a3ecc1f6897310190fb619f92ad15863ecc52d8ef30de636fc5e783ed077238fc54f8c1f18f6469426843ed867e2b0c956832f0de6191c777818f1f0212b4516433f8dee0cfc55487e1065e3c1219fc6f707da2b1c38087030b720cfc7d984a711fe23f446a88a7174a392482d85071e361bdc1f68ac7255a1bcc350804b0e5e44fc7778d8906fa0ee41f393388a0f2b1c60987d10f42141a253c6f707da2b1c2dc84a72656304c2eb44a7867e3ecc2dc86f707da2b1c4d88703190e28ac01d82ab0e6249547c08151138e26ac23082f705ea168425387a116111cc67d986f714560aac1f68ac70b721c0438192ad0de63bbc61e83b91b064ce46c08177006e0fbc45688b5174a200c724905b035e1cc478dc7a90abe4c3a643c6f724c64ab219fc6f7255a0cbc19f803d173e0b046438a2b0b76296219fc32f05821e4c2dc86f707da2b1c28b932b1826175c47f88fd11aa2e9419f943319c1175e2d0890f0b861cbc2eb897319c1321e37b83ed158e28244d887010e064ce401b8c871162229c4a18cd7120216848314cd784921af46804c878dee360499c832f255a1bcc71183ee989f0ee471f43ed8dee0cbc3ea8f04865f4ab462783ed065e1f5432e8c870dee296415d801d0f3614e41a94c87a55a196c99c832f0c9e313c1f6865d145a462401b8f81158617c4385870d0faa296c15d85391f660544155879b08c2375c9328851121a514c0d84c4f865e1e6426d8ad3953e1bdc54e43eda6560fb4643932b07da0cbc5698fb30ee64ab43278f810cb64ce437b8c4f14b5327e5fc8b7719ae1842643d2ad0c9e3e0432d8a7f0cba28ac3b9832f110e3ecc52c8c4f856e2c7e18682d287db4cac956864f1f02196c32e832f0f322b4c7d98c4f158626c45048a9d145629fc1c783ed17f22ddc472946709de17cc2fa87ef09d602642a7880e87db4ab432e8a2b0cb629fc01b864f1f020e3c1978799153a2b0c3798851115a0fc41f687330e5e0ee458f929502ee06ac52c8145061a3412627d32b255a193c7c0865b0cba0cbc3cc86f70be226d45068a9f145a2a044728b1f006e0e3c45686af0d5a321c0f584770aa64212569d2ad0cba193c32d932b26761bdc5158f81110e29fa3c3c547284514e615090c5064a507a197c5390dee2b4c19787a114dd0cbe29c86f7229a2a04956865d145a00dc569864f1f024a2492a86e9059231ec3c3832f23d60b0462789de8f17245457d890312ea2f8c7918d528f0f1bdc50685f12656488c1c78c9f13b226fc48a8afb04ca2e2c5a4897518b233bc3d58b8f1fc114e6956864f15a63e0492a86e9229a19745618ac70e061c0429c8aa9065e4cac3d0846114fe28ac50489b10a170e3c6e085630aca1e1c4b98dbf0a16519c65947878fd2415a29ccac315a61c0438192ad0c9e2b1c32e8a2b229a29fc50489b10dd2015c92a85b91b0214e42a28c4309fa16843c58787176e1eac1748f1b1202365c6808be3048a473a78dc5c720c604640f7825e976f25d44bb8d971206340412490628a7314e43d44ad3a55a193c92a865d229a2edc5638a2b15862acc54e8a7f1e36290c0a882ab0e061c046ab89ab15520bdc17a916115a62a3c00e8a589e372b0c54e8a7f1aae2aa47f58515265615449a64d578a96355c3d44bb7976e4a22740c59b1d023c6a5dbd2ad0c9e495432e914d1f0217c437b870d0e162a045168a9f176e450457d88d7241215448c48a90a4132a048c48af92655462600e8a5aa28312b44ec8a45071e3fac28a8a90976f28344da8f8124aa20a42a58e210b3a2edc8a089771b7e053c4818cf102362b7a8b0c555261d453632d92aca28349545618acb1222442289fc64f0c3d2ede47f89730f5a1ea4100859d1a8226d45db4195a31e065400750e785d201ba501c6f7140543161868f8d05213d563f490931ea90b7614a816b05ba0a4a832c3ab0cce145c89f43139bde0c4c8324c25984a10a2832cdef02d6419414b50a7874a189a832cdef02d6162c5d984fb0c4d01ae02f86e500d5414e54f92bb14893e2e56590a7158d3c2e2ab880e9d87296c98d8a4e9d6f21c46a24e77a22a2942736c8cb0969398e090800e9b4749ec3124b8d8bde0e3c5c688c09b3b398c5474d1fa7ea2952683c2ab146506464308d0700f601dc0c89351256e0dd478f4d079e16218262ec09b150d0eee63d846124f204d44c689e51d420eec00e8a3920ae40b485087e88a1736fca3443bb88c231ec8eb8135143225cc6df8bcf214227944c683bb003a146451c8a3709aa37042b1946721824cfa202caeb003a4d1c98386550a1610145128ae39452230e6978a2a8a1747ec943440595d600749a386551ba6503c0e58405141226c455d8a7f155216841e28f87121a25b43078d4f0f5605146838a42880b2bac9a38655003a4c1ca07872d080a29f48f680370a160aec5208d9d02a212b4155831d122e0a7c4018c64880b374c0e584050e0a0f146b98cb718020e341c1891b124200dc49288c31d821a4c25e847508462b8c25a44058e0a1012575c1cb14aa296462e85930a2a295c013803b0e0a2bac52684c9281a39b41dc837d15e5) (ReplayFast.packedGroup 6 0x1eb42a28ceb0d42105c5fe82611b9a0a1404a82a912d214141d686610fbe4a9412e80e896c70e5c5284057974a0bbc3d6854519d611643508e4916c619a439684171d4e2ff413081cb0d02377c54c89a90fbe42940ff8285012a2954282805704f9377e5d282ef16c619a420b8ddf0fbe3bdc0a28151262e288a77bcbfd05de37341558a512246288a6efcba519d621963ce81ca8cd32e9417786690c06101c9378aab16c61e7454f4669974a0bbc3d68ceb08b21a8420b84e11d4e2ff413088651bbe2a9c4d28aa51556416c07486690c42051414280f127fa40526efc86505de2e945b18ddf1c5f2a7c55e91eb0f3a478a6efc2ef174a2d8c71b8b4513a738bc54d4865974a0bbc4e98b6310ca2a643ce926e90cb0b24134886518f6060c52d4865882e0bbc5fe8ba519d61a843278621028a37346438b631c6e0aac43291cb030628aa432c64f227e0e9477d88650f3a2942432c18f10c9274e5d28ceb0d422ff41778aa50c9e18840a28dcd055628940c18a52882f2ff45d282ef04c209a46ef841713a63bdc7e68aa519d61a84800814516060a127e6c55b1ad53de61cb8a529def377c5d28603082e0bbc3d28ef693a7105c6ef8ba505de1e9454489d30c063bde3ce92f693a72e941778ceb0d4201b45fe8a8b0c9e18840a28dcd0552099c3ef9200882f377c03682690fc2105c4e98a8b28f62ec4327827d0321274e20b8bfd174a09a430184071522274c658d3330556288220bcddf00da2e9420b840717fa32c43f0826105de1e3c32a865d2079105e3f08ddf00da2ff4658826705de098420b865d2411105e3f0826705de09843ca85191ef22bd401e8a55028a105c5134cb185de09846584ddf974a4adc6ef8bfd05de1f847e68ef705520b1415d8b2d028a4ccc98d864f0c4a0f2c58b801928594cce177826105022cb4134809b25e53bde5d28ddf1f9a1f8417782672636101c7598ba505de2a4470489b50aa23bda98dcba521922a2a7e6c7e117fa2a1c177826118ba2bd41408a2305524ee26efcbfd174a0bbc1308fcd1bbe2a1c54c92b70fc22bd45288e0f14454ade3d293bb1ad5377e7e68ba505de09a416492871516377c3d287ad212e40ec9dd528796ee0162904caf5144d3f365d282ef0f4a48244d68a8d153646e4a2a8ef78f5e1aac35f86c11d4e21fc5fe82ef04c2375c3aa85f30c0e468c0ee8fcd1ded482613085ef1c122392753cea713ea4a1c5088bfd26364adc5968145262e27840a89208a62f009c33782c504ba145c98b531ba50e284475389f5174a28344f4930b85de00744fe8b631c6e404c4fc5303a24627a295bd30705562782943cbfd05de0984943809528014a5635a9064a513196489252879d4e27d45d282ef0f5a1514280850506fa0abc3bf928712c627f445885130d854a1e3bf927f92ca240c2d08eb4a4c70254142814520013b061e287051d81493e7b192418f062cc4747520994020e5c4f44ea79d4e2ff42a889f926f2284404d82ef04c20a04270806d055627840c189e89037181c40d4f938756144c281436786ce3e4a8e7c45708aa1eba8cfc0371ed211dc22984510f5d46262ab8d66a2ff060c0365161a31e320216ec4fb09ea0b7206bc64d01ad453632c80d6a2830bb40ee50ff83fa269c0aa5085974a1ff2832c77b202f2d9c3a04fe18c3e4c4c3774ea38f8243fc0538bb29c0717d46c0c265112d332607580ef01811a3e358868e981f0844081806097ff1e7419f4ad58f8a1e7c19f49118d7e24445a5410b9c0611a408549b38f8a27ec3808ad7117226cc2248389084926ce7d48ad488d30b043ea8125061a4314148941f00ee45fa085c10b0cb60fe4234410b87f24844085846997fe4aca085c46907f20b0490889b30de6190c32283b912ce042c3ce80951d0e4eec3e48b99285d26ce44087c488d30fe490882c108d22e7c01d8fe1129e166496b89231736466c8c7833301ee2cdc1e882912172303c1db8542929f0cfc3e247319246042a234c06d1d450fe633383f9136611a43988ea30a32253a398c46907f24192234c66713660b04923886f07f201b4a3d8cc908d2500c1dc83f52692297c52988e1149d11a633382c1222e05ac80b939f0e6211a437749b3936601b43d08d8108c126ce1fc89b320cb51ec7f0c33f27b926ce4d987e107f23a8a779d05315553a8e7438c8c9367199c13e89b287f33f84045c6670582491c1fc808b0c42187c0b583a9073e45bc751806087f3199c160924719920fe4a0183cf07ea3bcc9cf43f98cce0b0488b816b24b2332480b939f0e620fe4267871f1ddd405e33382c1248e0ea41cf916f00c202840374d819d4236041e54fe18f3e118498086671b0209f2791c3a9082521be3cd8f2308c221bc7504f238cce48425ffcbbb05820a8c88f8967027a145c682833317fd3c6e37593ce9e0b19544984ecb843a1afc3608eca9de71b4c79a916f1d4702849554e83812a01ba6c9c3c510ee2ff4580822b1b252fee5fd8b5a9b0704848954d818fc23a821edc5191d0614641e583da990f25a4162803b20c904963ea82c1061a0d5c1af810d184e049261ec07b24f52c2615d87e10f1d1f4693f89728e630aec999918f05411cbe7eb901711bd141e28b919e89a3146c768433f867e296c197833f07da0b5456544a78f3631ea1f6c33f14b60fb4995833f094e))) (q (q (ReplayFast.packedGroup 6 0x254040808318652106327865113e21934420864f10c70ac45084841941a28440428081010e1e0c4b18d97177222c47cd83f1028a0df442c86269067020404383ef16621e0a40dd09f04951c5e71f8aa28d1349dc9b545298f562c9c86b82f305e2380c0aa450d8bde46b221fc0c92101107686685c2878704842ee82e18e32493212bc2bf10f9086e12b806083eb01847f28bf083bb1f4c3c7414d858a1f7c12e866f172a37740e7813d1d7d03a686d8ce681af144c86840c983ea008c07380271d4e21fc5fe8ba505de09840648ac9027233ac3d68717055e390c0ff845901ad03260a680c901d2067c38b8ba505de1eb4074819f19d611640fa81ff00463a9c43f8bfd04c20abc72180d78fee203c06b8833108a3374935815681af2e9467582ef0f5a11640fa81ff0046039c753887f17fa09841578e430fee204c852883310c62c92064cba5004e053467582ef0f5a11640fa81ff0d42008c0a28ea710fe09847428aad01ae3f347248a931026218c10d8a2f137609744728a5d0572073c01e8ff5156e052c66e80c903b9086e134819f1d4105360fa80e7004e3a9c17782610d12086c17083c31dee2e940a28151156e2ff457a8a9305560a0404a8f93150600dc721814d088a35bc3d785450aaa11445508ff10a0a0e949db841d158a10fc31086eb09ca2afc69f80d31b624d42272c5f71d8110763649000829b054455b814d0b72008c0a28ba51fbe107480a87af280e429220ecf291e562afc7b38ac48787009c170821b0d121e9413482c9145e29743f182b90a190b862dc8bfd174a0bbc3d682e1055e39041308ea703ea008c5d282ef0f5a33ac22c89bb11ca07fc2dc8bfd0502139438b901485c307d45d28ceb03fe0bbc3d684590046039c753887f17fa09848048349055a48cc1408e41214a0b842728528843716e40fa802301ce3a9c5fe8ba505de098410d8ceb0f5a11640ff83c320120d241568e410efa42945f7841c8e2f07d45d28ceb03fe0bbc3d6845900463a9c4e48f0a878707d45d28ceb03fe0bbc3d6845900463a9c5fe8261055e381472190151392203a10dc1f50046009c753887f174a2fe4177826101ae2a8410d8a2f0cca19c432c8ab715062afc0a9814b1e5217bc4728cf1220a468c42f880f03ba155c674421b804e07d406b8aa11d4e2ff45d282ef04c205441558ab71c86198c326871715062afc8e78555006e1ebc229844d04360f0c2d4870f108222ac1f5421b804e07d406b8bfd04c20bbc0a88ab7174a2a8475382ab1c861c5c01181470c9a2afc794887f0fce232465f8663150600dc8e785b901ce3b1c74c8efb1e92086c0d788571692467a06bc0d7229a4b6c55b4717804605447ef8ab70c9a3ca455f46898fc6130434485b91036009c239807903ea008c0738ea7174a0bbc67587ad0d4211640ff87171542155c76e8adf158a429438c81510ed60974517481b88e6009c5d28ceb0e2e219427081f5174a33ac0ff82ef0f5a11640118ea717fa09841578e430efa206c80a486583ea2e9467581ff05de1eb422c80231d4e2ff413082af1c0a390c3be8a8710373b74758471781ae2192344c4c10fc607d40a28027174a0bbc67587ad0d421514248876504b61c5c24e81cb0f9a1a24311806107523962344c4c10fc61a24248862304b60eb47f287cd00c11a2636f86eb1fca1f32294c5292029143612e918f06ba3eec09089c1001e00f41294419898212443b68e55220e2612170cba519d6009c43f826111ca03843448f4883eb2ff413082ef03e903263fb88330a520322073cbfd05de098407381f588323732073c0e710fe2e94177872d1c6e416c3d68ceb08b23a9c2ab80231026218c5828529108e098447281391035039e0fa84e1174a0bbc3d68ceb08b2416c7538bfd04d20b84286802301ce067c1568ea11c8216e480a40e785c214345d28ceb0d6a0bbc3d6905b1c6e21fc07342e1859209a45d280270e5a33ac35086b505de1eb42a281f509c2116482d8ea717fa09844dc8aa1156e4a344e7900d0c42498c0a28ff1050a03c480a85b90a4107d65d28ea7004e430c4dc8a9320ae216c41787fd207a0bbc3d68ceb10fe2ff413090ab050a13947b288e503ea0b82861d03d174a1cb467586b520b60bbc71b87ad10fe143409c80e7a156039c9608b050256430c42f50ab80462e9467582ef0f5a116482d8e371d4e21fc3fb88131066218c0648b049ecb2e943fe80c88a1b0bbc5fe850c83eb0c640fa8f64a07b2e9417780270e5a1eb4675845920b63a9c5fe85232192155c86e899d101e04e428689c9974a0bbc3d6855719d61164753887f04c2272481e4b0585de098417092c1044a2c1281ec9bb11c93eee1ab91b526ed3c86545855115313bee4dc8ad89def009c52e4e5d8cca449256fc02713723a9c43f8f492466075c0628ade9bbf136c40e49c98a52441409592c0937707fc8c6881a882f4d044dd4057858a3972013c41700ae00743f089c9004e09a473093009393377c02b87e1082e007428a8bfd04d21e4416289c89bbf015c3f084170a2a42aa013c057082e14545fe8269003a009c33489c9166b145459a466984d2341c50d4057882e2ff4177866900ae1f7c6ef8aa51dee37341558fbb14493bde0a28151262e28926efc6691ef2015e3348ba519d61a8402b86611e4219a402b8ba505de) (ReplayFast.packedGroup 6 0x2140438f9b10a2214c5fc8943221228541448a0d067e1a8c39d40f5808201940218063007e009c98781a7261a17c40458145010a021c07a8655141a0cfc3518d110e7503d615480410086018c032803f034e4c340458145004e4c3c3c787e113fa03d4428885717f2240c96e9109142a1e642ce89f881eb022c0a28085010206ac0bb80f5055627941a889e8834f022c0a28027010a0204043834513e20fcc508864f034e283419f845f035605dc32483b91ab2428a0d3c3f314220a249ea8a1513ca216459283f3142221640458145068a1c740d3485985521f7c13341a7a7aa193c0cf80850102069c0bb88608e3b215c4818b3087e70ac4596808a868b0fcc0cf808b10b2219432886491cd61bcc38e8b59142247141a2494997aa0d26958816c868b25243e285a713f21e844f687c7062e0d241a289e4929332dc4fe4865a88a3bbc68589fc90b305145068651010a0204324864302ee1bcc0d5845f9296428a1f9c08b028a067c1e883f310b20fe4508877b12c62ee422f48599b121a841f98a0d07a2022c0a28085010e117c42989430e81117e04280811f3606ac154817710ca27a21f9c3cf0ca2022c0cf845f142251149ea89fd0a0e342c32284a9027a18741f9936f02d9209e05085050e7b03ec049445f811647141e78145010a020422f89e502d6058c03080a1104e1dfc4b18bb9034e05dc39e4827855239ea39ec3cf1f561b0e954904288bf022c0a2808501020ab465089631772069c0bb8fab0de61f1c18b82a713d1022e02080650086018c01f8027261e022c4f2873d14221b0c50a882708be2802413c2ad02a212b460c8f9a88bf0104032804300c600fc013930f0e7a284404589e5055a1b0c50a845f141a19347b1862506fa1a8439e8a110116279415686c3142a209c4f883ab13ea1df44ae8ea713da04dc2a88b04904f021c074445f810a021c352845e8d87022c4f2873d14220ab402080650086018c01f8027261e0214040808710b2252450688270ca227c43c289631b2e2ee445881af02ee0fbc36183b906fa189c350873b0de6192a42cc859141a2526156804100ca010c031803f1e1a4c340a8886290b30ab402080650086018c01f8027261e2164413c06500c6010c01f8041261a427460c8d7c8e7b0104032804300c600fc013930f0e7a28541448a0d104e1a84351904b1401209e013873d142a0a2419f8a0d0116279404280810106021c4a4882713fa07749e582a913ea026c4e44949808201940218063007e009c9878085010e193c39d8c312619209e39e8a1505122834013879913f2273c4a489030b363ad239ec08b13ca1cf44fe8027182219544134c3198fe35f2608c9e50e7a27f4013882717e34d1c4f44827808201940218063007e4c3c3198a0c8e7b0104032804300c600fc013930f104e0aac0428087164a283419f873d128636fc46a8d7d1402193c3128ba106fa32f44fa4b258102020c2c989f5013603044128b771d4e431c592482780ca018c021803f0d42412ca3e408b8116284441382c105292e561868c92904f022c5088027104e273c9ea8a0c939f1cb419f90a2904f02540458a11008201940218063007e009c98780810106250c4a08827174a0304154829113d22e6c174830d066628541338cdd2619022e045809510830ac4618808101060ac4060408b8116410450a408b8562009c3bf895d174a0104032804300c600fc987829705d225bc71b86a10116072a0b8ce7f0ef5022e7b18a0c804f1e5c50a819f1082009c0458a110ef6258c4ad8d97172e05c41dc8e3f139d05c67a6864302e228325b2c085010e4a52045c085010e4f5492c8a0d166223fc48088a71b2e1d0435086b51402022c89f837d0d852cc64fe85a125b92cb60a2886290b3021404388630f0605144b186211b2e2162592c9ed160b1e844fc4865a31e0a7a22fd0170f0505c637990a2804f009c4f2819f0f3e04d44f64027804e05c47b38a0082e327943cb8a1502e205dc0ba88511d4e2c120bac151010a020415581a682e32104498402793ca21040cf806500c6010c01f8041028a2564432930d02e205d409e805f0426009c5068715282e191a013c797142a210404280870d6a117c50886450de61cec4a0802716092b7e364843d18d521964f2819f12b221940a2884108be284489f84a9159f1a6c3224865828a18743cb8a15108210f422f8a110f3a0aac4fc8a0d0f3e27b4596800b10ea15444f48973261627d222fc2ad10c510f638a879d0d3e117c21e8f4c90c71e0c5678f9a90831e5c43280410086018c032803f10824c340428a1510c627f41588a110caa196c50689f10d6a34044a08ba50066273e3ce89f890c7285443288630082010c0318065007e210498688650552021404386550cb6283435a87411286229c60889f10a2a481a432c8651422195450680410086018c032803f10824c340cf89cf26da214c4a18adf0f2e2852582c79f13d92b7e04280871d75273e4328a110caa2834020804300c6019401f8841261a02140408087139e05dc0d7885312861e5c75d8a14939f21945088b3713d1272639d8b6501812196020804300c6019401f8841261a067c04280810efa258c5dc88b126da06bc7cd8177028a272450689bb10ca0a5a4e4c081010e1c5432b864b1d2e27c24ddc085010e0c3494a8a1490cb)) (q (ReplayFast.packedGroup 6 0x1b40ce802713e241c43da873a804f17144fc808514221b14036819d21520df483a80950a2a018c0208065007e010c503802713c202040418087078a0fa445688b517f220b406082a913d24ffc3c9930d0bde01520cec08514221b142e289f900da018c0208065007e010c503802713c227f465b86f30df6067450645c590662854031804100ca00fc02186c5140e0214508802713c2020c04385230e3a27f42d0854b0b8a27a447f88fd1ae223545d289f122da27d43d692bb21ea0ba474189e48e3b20cc50a80630082019401f80430d8a281c0428a11004e27842d3871d0a2a14644fa89f1007a15441e293fd15ee2e645068a0101361f74707856b13c91ed60428a11004e21044f0471d8f6a1c72420c7dd26051ed60428a11004e278433787b48e3b02145088833142a018c0208065007e010c3628a07004e27844f482bd27fe1e5498687dd0e3920ce84a808514220a243daca0d00c60104032803f00861b149fe8a068e774c3438ec52d14191b1601389e10d8a45c44f446c5804e27840428a11057a27a22dac95d174a1eac64d87c687e71b6c5c988cc87d7130472a85e285c3130400741ab8afe1faa07ac6a31b2900be4e0802f0dc22e4a042c9e907d606ac07a89e5010a020404182e10f0625945fa80c1012a026c7c989f485c306ac01389e1010a27c41708a0515a20ee441942e1810a0f1441941ab810a1e0c1f989fd004e27844ae8963116206ac170919714090b8607a89e5063a27b40648a150fb60c5c01389e1057218a45b88a0d04ba0b843708bf71726395a170c02713c2270474741ab92ba0104021806300ca00fc986802713c20ae407a89e5035628545b282e10fc628320d5c5b5035628322dac02713c20ae483c8b93098e1b8489e90d885c30104021806300ca00fc9868085004e27845b280c9141a27b412e835706ba0ba417f812112de131c35082e103950fce07a89e50106021c6508965120651ba07ac0f507d727f493f80850efd03d601389e1056a03d41f585b514010fae01389e1056a021404080830efa25945fa80c1012a0a4c01389e1056a26ec1f58a0c84f70ad42da40f5804e278460a9241010b021407a8a14835706ac89b41bd82d206ea042c0850d8906ae6cb88b10355021601389e107e6283413d89fd16ca28040b482a9052245bc5b28a010ef2009c4f08085010e06f483289f90d4a403472d8a0881eb0fcc50682a9055e2794186829101ea009c4f0806500c6010c01f8041028a05a40ef930c835706ac85143f387e61b1615789e4837b152c0de43f3804e2784154827b13d20fcc50a89fd0ef201940318043007e0104362854b13f24534837930d0ef6257468c90128d8b09ec4fe81bd9a8e06f21f9c25d25720c343ec907906be0c948c8427b93d20aa415789e504f60fac1f9462d8dca50e21f9ca0d010a021c39f8c5b12850fae13d802713c20fac50a83f306de1dea287c71b0e990dbe3f1825d12ba2e943e387c5062e2f149be835702420ba438c87ab06de117e3328c3687e71f8c01389e107d6285412e827b0ef625745d287c7062e4df41ab84c705d24fbc3b5427b804e278413d8a0d0de600c44f88081010e1dec4b188b107de0ee43da8e8e87d71f8c12e81bb061a059467b83459bda048c5fb943884f706ac458913683571bcc01389e10102021c37d8a05031e192c5e583b90cbe0fbc4f840f58f2e2822013c0f514220ac4031804100ca00fc0218027140e03d4508877d12b62e5c042808112c62ee40d781ab0c5a38fc4fc8705202506ae031804100ca00fc0218027140e03d45088345035628543be896316022ccc3e2808501022ee40d7817b10c61cb44c088410a1e1f9c31789f3108624b42f786c502b209ec4b7434580c60104032803f0086009c50380f51422283437d8d3d214506ae02080650086018c01f81ab13ca1e5c9878027140e27a415981bb028a3e6c4278b2b1afd06ee186922e835703d4508826900c60104032803f0086067c3cc87970f3627e498789ed04c206ac7cd936d028a1b6c3108663249d06ae031804100ca00fc0218027140e377c42841758b3a323207ac0f5142a009c3cc89f900c60104032803f0086281c14493fd141903d6031804100ca00fc0218027140e067c07a8a0d02ea27940d581bb0a32042c2968939140106ee50680630082019401f8043140e27f40dd89f900da14b46438a008377021404180870a96166c4a285c50d421ad447e8a010cce51d43b089f4835703d450680630082019401f8043004e281c4f881ab168a27f20d5c0630082019401f8043140e0f1404080870df6428c822894313f2229c03690a906fa0faa0bac0f5141a018c0208065007e010c0138a07010a021c0ba8943037505d60138175114e3a3a0d3c09b18e105d63d2802702ea145c28c8b3113ea01b49dd8e9311fd05d607a8a0d02ea28044f482bb12c105d6031804100ca00fc0218027140e021404381510d6a2f9463f874081eb009c0d38e8f00c60104032803f008603d44f288ad116a032440189ed13d20aec1cb831d053e4c340bb8174834f19b45f840f593d21f7c031804100ca00fc0218027140e09f41cb866d261a27c42f78c05209a0f1460e88aa81170e7427e4027804e0fcc5084027804e0104021806300ca00fc0d3930d0116051407a804100ca010c031803f261e) (q (ReplayFast.packedGroup 6 0x1f2c54c8b7914ee1f5437a4e5b977a28ec72d8a7717da146454b87cb15323a1c7938a9b27aa2a7c402c6b5100a1ea2793c7cb153214b47934e5b9cb63c9e9838a9e9cb71f2c6e08a98977b026c3e58a990ef2396c53b8f7f11ae2bec5de8aa3010227bc76b4e5b8ce6396c55182c521c5396e6538bbd91aa25cc98389cb8f962a648cc8a9e8f971f2c3ea87df0fc22a8c54f8a971e4e2a1c9dd8bbd1396385451d8e87194e1f145bb85d791fa175a4e5c7cb1e4e1f7c1fc89ca977b3cec3e587e11e4e1f7c74389cb0216199c5ba816922de1f1472d833e93971f2c3f08e870faa3c9c9dd8a87152e1f7c54f8aa314ee2ef46a0864f13953cee23087cb0faa1f8479393bb150e2a8c7e08a3a9e4f1f2c3f08a970fbe3c9c3278bbc9e4f1f2c3ef87e1152e2a7c7938633153a4e8c18580a700de2942793c7cb0fc22a5c3ef8bbd1d0e3c9c3e286f31e6346945284f298dfe18cc75c4f0b8306294275cc79f1539398682489e896c71f9c6e647cb8f962d8c54f47cb9cc229443bc801d0f9539863968eb9177a2a5a3e5c7cb1e162a6a3e5caa11cc23ca416087cb0c52447c5284f2995423984793ca5116c60aec60f86fe9e173ae45504efb8f361bfa77bc6a3213235f276ec31d14a114ee29d89808e774f0c39d4ecba78a188256fc64d15bd177e2ef85e11f193b264d183ad00e901ae02e83ad1a5601aa746c0f11d193b1e5c994368e771b6c3ec89ff0c9a2e4c1f9873a9d830f142cb453983ae075420041c18b32150c743412585120adc0dd87d5024a070429c4c078a2a1f746034ebf9afe10922c5c8b712890fa6335858b17660fa275dc0710a013ad603d807726a13ac61cb8a5e9d5f0a3c2824ea78b121b841d391c09d2f2fdc3e08def04b63762721c30d01561f042c4807492d30eb4721456b858a25a401e8e611d2e45242b54e9b83124fda74cc05b2712082c58c4e9782d2444c1618b7b09f20a52749c47d08ea0fba747c6651d0b0ad48374e81a79248c273fc9390c6939ee88385049cb30dac56c4d93814e4a6c0304c5b8cc63fd24eec3ad08e124760eb81d915b11496109801902dd0696236861d2461000e00186fb20161f12001cd2d0006316c49340039b26260419387f9117e266c37d89dd2652000c4b98975123a2fbc6cb8cf90efa1ce409881a50301000e3d587a901e607cc22585251296000c2114d938bee1bec85f909f044a364c0cd4e57a13e1ce2707c33f1c1d392e37991a52559390e36e862284af056c12b4e2b83fa38a607989c89c4f29548848a589c33072c3d44d2b9a561412707d10f1589377e7a382a09b9b1acc35889449b6316e46368d2c9b5712242004d93a45625026c4c5350a6644142a6880e9aff1fe445f4d7181fa0b1c12f4d6f990e0fe26b4ca9b193229da145c28f0516073a6afc4db147535667158a8c9aa70b046b081f70215351e1c78b290c1a07fc0aa4d3d8fd22512699c4bd146d14a617f8356804f009c2944d17804e3bea688c027214933a601390fe99ab009c8564cb3804e470a56cc02715b11a3e013868e8f17009c3c5450b804e142a629c02718a5326e0138eca9927009c7aa4bb7804e2eda648c0271d01323e0138f2698ff009c83e4401804e10021c3c027070d30ce0138d689057009c4154c31804e3d5a60ec027192130660138f6e9823009c6d54c05804e4d625f8c0271fbd2f2e01393bc978b009c880489b804e226a5b2c0271ea52cc601393d2965b009c66a42fb804e0bea482c027120905560138154964b009c82b4b17804e4e32574c02715d12c160138e2895df009c7984ad7804e354a50bc027253d1506013854085f3009c17c4a15804e453a509c0271e7506e601381b89277009c49d4a11804e468a506c02721251cd601387349413009c89c4a05804e345a500c0271c3122a601388a887c7009c1f149fd804e284a4fcc0271f0d269e01389a6933f009c4cf445b804e116a4fac02720bd27c6013906a93db009c50b49e9804e392a4f2c02720c52226013888893c3009c76349cf804e3b724e4c027202926ee0138d329367009c764499b804e2b5a4c0c0271abd1fa601387e88ff3009c3fc4069804e01a23fbc0270fed204e0138812809f009c027480f804e203a4a5c02715dd25160138cb29273009c74c480d804e2032496c027191d21965148a270a5a28b2431d3fd14b519a652893db004e169c1e285ef143605444c88669006e364c5fd8d6d1f0e00a41c68383121a213c4cf8ecb0361216624e85b68097012c09b4841a2122102421cbf9174a210402587a890832ae454a935f27ca1842390cfe51c4e3fca32fcfe50a263aba117c65f0e41081611782049067009c5e39031227120b626b85471a6d1806013855109ae1ad43008d2d1365202608785ea85bb05ac16e86268f6b028c06581088e774a943e0825b1bdd1c7612e865928c51b1612d8dec87c3026c1f045c5857e2dbc15f866502d209740e7916f0dba50f431143e99fea059c6f7419d804e152c71087ad0a5e14c4100844d01ca4292043c531059e1f22042c0270a222e6446f854f17f22ddc5fe899a810719c48924081953e0a24550406580662952031ce33029901562d388bc808718941ba8b1680834c1c555403f8ac63a6a00fc027003e202401c4027808200fc021806300ca021450886c5140e20cc50a85c513f2) (ReplayFast.packedGroup 6 0x477249bc5171ee506ce23a8937284a145c4ab86730365255e4ab87a124f1255e3ce8ac1158e364452f493788ea2ae45608f5907ba3e3c44290a918ce0df4579879d24a922263d0879f0102220619f904490bb1e7c56347f1803a297a23ac47514bd1ef647f8bcf1c7e4c7c822447588ea1e4e15d9021010111d623a856b155e3ac43ce8acb0c662b1a2b5d353174111d6036864f1e1211d43c9856b14911e4e23a806d0fe21e842309343026911d652f84750bcb0aec1cb943f12d60fe223ac66714be0e5c3de91e687b3199c3de8bf300ae35ba0ccc13d03310dde1bb861e82e71b748f940a980c245bc0828292800f001c1ec81731d0e02a432784751f620b043c990f107f2146a2b5c0a909ef193c1608b4288eb001c74381730152193c96b82bb08ea063c9d982a488eb3a1c3d0846107b204d20b9c17307b3001c4408f131d0d001e4408475000e2c4c202400788ea22043d285991d0e05cc64387a10582001c3c992470ad64e749e785e500e213dc27c9313262a38742a1921700f201dc8ad83d9032e43aa2f2c2c125560a54883861d0a09001e32787a1000d05ce440817288eb3a1c7d88881243211d4162930723d61a943d0846119d64b5c0c185e523d905ce8ea8e87135e47ac29691ed1d0e05cc90c833f1d424be462690be90b70e3c5c28f828f9721744cd466f813a2ba223ac7a129290fde3ce840487c312bc68183f707e10f6e114882a87a34da468d437f875a3c5a0fbc2ad02a22e420eec81310d9066e1e884bf082102061ed8a9f06fe19bc54b87cb15322224543808114760b049ea8d531c122a6c9408a7681030f6c4448a87153e19bc54b81dd14461f2c54c8081153611d4a22887714ee2bec15583e08103066c230877907b6020455182ef04c2077451187cb153222245438a9f0cde2a5c52882bb03ee255c53b43db8e5a19bc54b885b126e134c1ed49378f962a6435a86a31dae2a8a42dc19b03ba1bfa1edc19b03ba1cb437f885b08c242841ed485b8e5a077408548538f2e142e85f8a9c87b738243e58a99150e29dc0cd846103ba288c4d0902d0a162a8c3cb93e3012a4ae4528437f833611843378a9703ba288c3e58a991342214c55183db09a62a1c6a98a7706fe2a7c35a8857a05a4284285437f8f962a643378a9707b6134c5438d5314ee0e3c70482c103ba288c9ea8a9b0bde0dfc64f88ac87b719bc54b87e103ba288c3e58a991476215c54f885b10ee2bec01d82ab11122a1c1f08a770cda13241ed8d0c911319bc54b801d14a1216e4298aa3033611840ee8a230f964a1454c4857833611840ee872d0269214e174819b08c2077451187cb15321de4040830d0f2e28ec54e81511afa245c43d8ebc8f1f0adc9ea8c0719f51e2e92684c1098e360c007419b8f3e1e6c3378a970f964fa40cd8a3b05820bf426982931aa6382404a93e283372a743e58a990f362a8c0ee8a230cde2a5c0cd8a9f095a245c43d890d165611d454d8cf914a205dc15d914488eb077451187cb15320544a22859314ee2a1c15593051a89066e3e58a990f362a8c16481dd1446268437b8d7d1bc6243457d8bf9161e25d44a08b15140635d471b819b1ff6112c17b824708ea251442d88b703b60014211466f8b7207743c784611d421f2c54c87790cde02045518a9f27aa2a6c0ee8a230bde1e3c2308469150e16e44d0940f14ee3a1c1e28c4713f21e2c4b6903319e2419c4e787c88f1f1e3c51d927d14a11e3e2348a870cde2a7ca078a7703ba288c01b87cb15321de40408aa313420544155878f10ae36fc4298875035a06c401481771936353c7828a9a90af11a4543866f0f1e1a0454f81dd14460aac3e58a9902a2503c53b80370ef2020455185b9134225cc41e8e491a96252c4348937211a214442b8bf916923a1c65b901913f62224389478f953e1f2c3bc8081080a2a8a337c1dd0e5a3ca43e58a990f1e2a8c2968a9b08d22a1c160896b0cde1e7c53b81dd0f962a643c78aa30d6a16e451189a108c23a1c65b90a10e022edc60249cb8e02266a3c7c7970cdf18cc54e446994a216e43bc8e8708d229dc33780811a5a3b5a337c7cb15320e3c27085b913422a8c9dd8af7183a501454d93d5147511a63e58a990cde2a6c2348aa30a5a2a7c37ac66d268d11a62dc81dd051211a477d466f8576196c270878f05aa07743e5832f8fbe307c161c10b077507760ee82890ef202041618a870f962a6416287d521c61e5c9dc8673153a0cbc54d8a770d4633d20eec2c303ba4eec3379153153519be16181dd27762a8c3e58a990a5a2a7c3ee866f0dea29dc28c8b790f291bd616181dd27762a8c3e58a990a5a2a7c3ee866f19fe0f7471942c39e162a6c37a8a5122460b0a37ac6f51e162a6a37ac7df05872a7c5a287cb15322a5c28a8bbd0fba1f4c54f8aa30a5a272c54d41dd83ba2a1c16186f5152e2ef628a8b790f211bd65de865d15361bd45a28a9e977b0b0c3c78b79857a294237ac2c322462942161c7df153e0b0c55187d3152e29445a2818315350b0e0ee8a870dea2a6c1618a970a2a272e7688a508587077454389cb12ee240c54f85b9058a0b0c7438d408deb2a7c3e5852d15310b0e3bc8a771a623dca0eecbbd14760b0c72d8aa316f22a5c3e981dd0dea09cc3c84b79977a28ec5bc8c1514a12de654d8bbd1476396c55187790102))))) (q (q (q (ReplayFast.packedGroup 6 0x350452643f589c201b41fa93d514aa0144037855b149a370452d43f589c22954028806f0ab60fd452687ed14b50fd63d0843b260e16920a6c79f1c31014627083f500da16c4037814d100a19b4040859d0ab62cbc3ef8ea108c21f143e486f3062e37f412d82550fa21ea486486a105d21d9444384c5097e0d34028800e8fa3138426b87d0910f1ea43508765098a12fc030800f019a045a402c4e10f4a0fe495943f5829a138400383f5129e042c2ebc79f29290fd61fa865b029a01bc270855b27aa3a8423087a11c12175c7a687d11c31175e1dc88e109a31e7c0e543f58cb6053427083f907b24f5400387c50de6190c32283f509510536037814d0f4202042ce8ad500de05343d080810b3a19cc2ad825d0fbe35346fe414d88c201bc0a68fcd12e6235427082690ab6489c934414d829a138403784d100da001c2eb93d51465175e2ad8a5b100a2952268c14d00de02049838a5b28e22952032c06514b50536983867300de053452d42c396de2dec1d4916e829b156c3b085d7196d01be529806f029a134427083f9155650fc443406f89a205343d2806f0cb62212037c4d10f4a22142688aab154a1ad427082c31846294c0378a3d194e23544b987af05de13de8ec846080df13445558aa50d6a13841618c2314a6423c15b89230f5225cc46a8d25012a01bc4bd8333230d0b0e26887a509c205341618a5289a30534336934714a5053627093f311ba02043ce84d1155613dc55286b514f213840a68a3d15524b442f88afb1a2625d404a8a5321ce1eaa27bc4e111ba0204036814d09ee28f246ec4d1123a2aaa268c14d147a138428d8dba829b138453c826912a62b74040806d0f42118490182ef14a60e5c2688aa5029a28943b888dc95bb254c26b8f790299254e55584e1123a221c04087a108c2294c2688134829b00f453c814d1d3d24762a884d709c2254c160891d12e62354443942b15b9254e2a884d7160613b45a888d50d4a25cc554879f23dd24762a887a90d6a2a9427082c12856221e270806d1a46020242ac2f3139d0af67cf8a1e84e74ff4558401383661e6c0d987990102136c0d982bd002609cc42a8a550f320204144879710b6169c52d8a59149a3bfc52b485ba076193c5d0819090ab06cc3cc879705120aec040833f0cf11f4e8248ad88cf3169c6ef42738f3202043cb87d30512134c7f592590582382433c8a7b15662954760827303762154558467985823fac3e98289207643142ec8123176650e2009c7990f2e0a24301801309a60b047048679172a31a45278a4d2596051404a885a8cf349647f582c10c061f4c14481bb04e619e442ad0c5124617649d3943880271e6404087970026160428a801d09fa10ec1be828909b64fac30192cb137d004e3cc8461002628e41308e090f2e2a3c2f8828915221f4c5e188e51442246c5d88d9c80271e64040860305121e5c19f8855150228dc53f801304c217c44cc84d7112a24a423d48558f32020426b860305121e5c19f87d3071e221c5d88dd310aa2472443c79901020a243cb833f0c06135c99e891d04c2221c51586a31cd1247626b8603131a290c2ea820915ce344c486809908e911ee3498695083e108448e4475961e225c349869504ca108420d81d515d10af628c81b325220af21ebc13508c10af63e985190f220aa49a786730cce3bac14489190f2e0cfc52b82bd0f36118421d8a5b14b24b2c5198a551436353c8578dd0857b0a243cc8797067e4f5c04041b396f206cc1eb93d514920af43368a9508ea2ae404d8239288a47c44a98a31237a0aac52f82bb08f6098460f8a7288f70a0c4388b97112e144423d935e92a74c1c5bc43d7857a2de433683d70a322bca1ebcaaf12a629245f1831707ad254e0d98a9500da2abc9fc93bb0102135c23a8ab9158217bc1348953146246f46e58389152a26f4652809b1d5623445cc8b2b0792226a4a9caaf17c6254c52f4b7983662de415e847514be0b0e3d0917f05852de6565808116f20b149fe8ac122e2297a5c2c8df16ee325c276838917892de661f8b791eb2297c15d8dde96f306cc15e810b14922a5404d8a3108ea2ae40408239187e0aac04283b90cb63bd461f87c495e7253452f49ef871217cc30647f18722153c64b45bb93f6266a15ec1b3152a1fc404084d714be11d49f28a85157226f44f78a491aba026c27788d11656060c56085bb0bde2e341318a73057a05dc61486310e222f2a15ec2bd228927be52f87f117760c5c89047f188ea06cc52f917f208e06cc0368a5f030606cc0368a5f27aa2b2c15b8475152a4f945428ab90472248c4bd809509de235c57d89ef1ec116ee0d98a9508ea2ae4560806d0bde020426b90b08367297c23a8ab90b762b042f781b30e5a26f49738aaf0fba301c47c9123149246f45428a31006e319c5fd837d07060e348548081187e136c4fc895f1df222ac131870f07de32fc7364717941a25122ddca5f290606ca21ccbd30fd246c20d9c7f1036611d421c8a310cba2ec41628937007a3a6c52f82c50cba16eca274439a3e21de43e28e0f0f3a06cc3bc91f10f8a383c56587010e061bcc0cf8aaf08ea2ae44de80810b62297c15d896b150a495c57987170772350c60f94952336456c0388439230a494a579c8e3179e365c47f8c910d7241824d7c4b112af013c46741b38366) (ReplayFast.packedGroup 6 0x46e43288d9b1e3d04be0408aa1150e32844b18b0101362ddc27689a1055e13bc1be87a5028a04bc1c0838906c60d9c1b48a77153209c44b786a10c4619446d391b8825f026c5bb84ed0aca158c5d282af17fa416c407889f108a252c41b8945025e0a0409687e6825f32844b28bf501360abc5fe8b7709da15942b188d909de09c44728819025e0e543ad81568f0f0abc04d8d45050e098c3f382f512891d6e08e8c708e63382427746618982131c3f1812922de2cf4086812301124eb21fece4f0e321d945ef83fd00c210bc24f46018d7a202c3d545e185623b7a073c95d01ce1cd451d45bb8bea17cc57444439382147a034c06910d9029626485130fae16042f680a50f2e48542808123225201842218ea689ef198c1d58513099213c42098167007513c62898fe51fc512e665082af12ba25944b78cb7174a205448182f50e1a1c2c046925e88d3106c2a7852e88070acc8bc43eda4b637b21c5cb770ee2487c27584ed06ce0e2c33785ff0bf62aea1aac3550eb60d621e5c7e30cca09749929124811b157c046432f988e0b4e4fd882b0f91064641e8944810f27ec41540658b4e17bc595889313f246748f2852f078e3afa028c1910796014427082c10fc2021c133806d010238240328973179e169c5e48c5125c901962708191058201443f0808704ce01b404090c905d213840c8805105821f84043826700da382404083cb0b4e019446a8bcf218e3a0c97240878322021c169832f0f3a0fb46068a54865f064402884d5010e2ad41e589a90fc209a43d284e101023d7c79093fd15622ec419788eb12e61eec29790c917920b3c598432f8102135446a93e714aa025439842d383220f2c160808709c2100c0408e090aa2411419f868105a625cc46a832f192e0e3c54085a70c010b4e2a890c91f320ba435a8a81071e0b4c2d384eb0bde28144684403810e1e741f684e10322014492c84030582021c1e587a503961ba42348dbf265a0514148916f263a0d4421684b922d511a6270819107960b04043897324de0ba46068a59149a489ca40408783222c4c270819100a24f5403680810aa2135c3ee8ddd079616ec5cf82c11b76178423486a1039613c4475897321920ba427b82930cc205bc72f84610b4e021a27bc05f04b64df427b83171b424932330c2e90fba1e7c905846102460414043835f0b321d8c7d345e18fba37749ea878f03322cda2ddc19127aa1384036808127e201ec270819100a24f5403680810fba37741e582c11b76095427b876b0d42456c23444f78bc2131c5ec44f18102154426b83cb11aa347c27544698aa2135c7cc8b5112e636fc46a84eb14aa0e241c8838f0132287c4cf8a7c87f304142f643bb850621c443c8897171618142784191832216ec040855107f2370c040855108d106462dd80810aa2135c1dd83f900a21f74891872d03220f2c2dc898d147e28dc50c838f006e13ac46b88d5116225cc7b48f992192114c36084771196252c17984f68b770eec1fc805109c201b432a8b088b4b0e3c4ec43bb87f206443d285bb0b4a1e841dd45a583220f2c04085a51502498453d86b516a11696040855109ae16ec0c883cb0cc24cec68a91d71ebe1692330c55109ae28fc68a8a448b770f2c1fc819109c21e948bf8183010236b426b855101364f9c46a897308d335ac27b43f980a21f840c887a507f211a45d892b288d30fe40c885bb026a11843d084688b7713541e58a37148a28fc35a8a19131a34542a880810f42215c23043f983220f2c0288e3307f2020426b8bae87f30f2c0c884e100a238cc3f0806d0f423acc23082a90f3a43b40e5939487b31e7404040658aa2135c475897300c906462dd83f90102154426b83cb09c20f640c885a725ca237c5d288c72192019603287a88b770fe404085bb0c9e19843c38a4527fa29023c3c5bb0cc23f2427b45bb961201422d2cca7046223421fcc3cb09c201441fa806c8323193c0c843f58c9e2c2442d43d9a07601421e5c0510a320f6402894770f4a1384028851907ea0fe43f08d6107ae0f2c6d644698102296c52a85a70aa21ad43d4896d09ae08c21fcc05128ee22221facbed02150cbe012802109e1065e44987ba80df0ee4803405180de014498381971d4213da0a6cba5029908c644987c904621f1213ec59d0f9227ec654882a846327ec2978481105501be0378051000e065c11884e100da38243e28fb504fa1384036897311aa414c37d878c84fb3f3427b423180a2065c0c187a50462193c8ec83ba846301443d284e103060aec13e823107f20cba118c05109c20aec5a1419780a22e0403741419a8223fc46a88b30f190146270806f00a211a43d0846100da05049ea93071d410506003806f00a211a43ce89de80a301bc2ce84d700a2156c0a0819709d60df49128fcb2611065e03780510282167426b855b0f8a1bcc77783b911c21a8489f837d09d505062ce84d70ab6234446a889312e61ea43d68065840214c4072852f089a1f144fd80870d0a1204230879f261d0146028806f0ab60fd4040859d00ca26445268a5514ae065c3df88d51bea311c35f86c1129616ea032c06f07ea0204028855b00ca05044b988d5032f293457c8a5482831f7c32a87a91c321a84983871512621d941188dc5032e050434f406580ca16742ad897312ee23544818787097f)) (q (ReplayFast.packedGroup 6 0x57407f81b50ca2105c1d580fb16f631049b3810320f6282c76793151c02150c3d141b581f6194462083ab26ce040c83d8a0b02ba06d407fc05d2296028c3cc80ff26b906d63288fd1075603ec5bd8c4126ce040c83d8a0b1d9e145c8d38625262a380418a81b484631dfc9c941bf86b206fc1ad41b58f461f942a1926d1ce643ac0da8358822315f41b841038ca2310407d86eb02ba27ac0818111079e028c954411181f619441d5862518824e1c3a587471ca5040e821915881ff133422040fd8206441c50540fb8ca23f4428b91a7075618940a28c410d4203f436d86eb0d9208c407d8163027e04f41639131046a1e8408893450b62033407f82e6846b3a8497e824681f708c407e865107563c7c62086eb014e141407d8707012508c63288c4101fa1b2437586db07564d9c11882351e3e029c33b85050f4603ec11b830705360ca48218faa846f08dc0f442358ca2310407e86eb0756064c6418fab2262003c8c7811f0e8a1d247ea8e7b06b503f6328803b07564d9c3128c4107b20de437286d1176637bc28280a3181e03f41eb90b30f6208d4191835a87af19447e8851718820de45d983ab26ce37bc28286e50c4a029c60787b11ae10de6328803b07b20eac312837902c60f5c41393a287b3469c1d5865118824ec49ae848b099d0f5e32883ab0c4a058c9b38c4120f6452c282931526ba01c21bcc65107564d9c3128c4128f23c7c1bc907b229634aa1bcc651159e3102123ca71146a29cc5368a67132a12e2088cdf70ca24cd40888f7b04820c5c37986491882469c34d872713fe1bac3a2874906f2091c0e087ce848f041c6ec423185460eac9b386510c4a31040c7819328f200ec9ef80a700e246a4030422b862e0c9419187c70de64562102c2bf20dd06be4b28903070a20aa087c25d08ba01d205dc25d06ae2cf4892810d208501be05d8a1280af17bc614822b0a750036006810f14bd0036102805714ae06bc3d2925d0fba23e4526806f0b722bac52a852d001a134c519879d0cd108160d7806f00ae295c3d2925d040a503c526420594a606bc02b8a5714aa003450d8991006e0f142d08cb713f2311c388890d115640cc6778c330fd227d20d7c06f00ae295c0068a1b1322446452683c5035e294c96b8b4514b627e44558f9106fa3f2c4e641af80ae01bc52b8b350ad61e32087c0130512296c02b924314ad01be398805780ae01e40068a1b00de004c0288a4f0b26145452d81211fd61f84a3d90591466341c1fa8113022a0f5c52a86b502a226ac174810f040a0b9a037c1af14be01bc1f78a52835f01bc39692d714a600340288a4f035e295435a8231149a25ac1608ad5292908c60068a1b132232dc6ab87010e0602045db87e90f4227c452541af80a2293c0378a530c9e18cc52c81af273a4e8a0d7c00d00de294c31985d714b101be96b8a5b00de3534118406f94b60a2452f800d27aa0144527850715d5015e02b8a4f00a2004c52f806f14663024042c51b123101be02b8a4f00a2004c96b8a5314be1e6436b8a510eb6296c0068a1b0556329c46b88db16ee2bec43d88fd1a82338c52684a100de21bc52a406f8136135c0a8912d010a0df403740578eb6296c006805728f625ac52982c114660f5c3cf878e80af13843ad8a5b001a286c52683d91466341c1f081af14aa1ad44e3824714a60fc41be805687e3003450d81510d6a26ac17b82f5006e26447ad8915122e2bec5a4880312ea3da40d887a919661ccc82240578a2a42a427e8a5127b615142d380570f51091e3ad8a4d07b20f840068a1b1a0e28cc52d81af14aa271c230879f28b506be3ad8a5b149a0f641fa8a53095e193c1f0800d1436341c519803713224b5c430817709520df41d283f126a222b445a88b108e62e94401890120b606bc12389e487c328cc52d800d1436293401b8a5f00261f543cb8a5314b20cfc77b8a550c9e2d3c43084a906fa13d41d683e117263f121ecc75b14b6134c52983d914be0fbe3cb878e87b31d6c52d84d325ae294c25782c1001a286c01b899107b2193c923900307720fbc45888a7205a24044a189fb19ae27921ecc75b14b6134c5298a550d6a516c6ab83d88f1f18cc52c475b801a0a248218a5f00a2293c1188aeb27aa141e2c985d684630a2452f8051149e164c32a800d27aa141c4ff8eef1f563b1474c94791ec61a841448a5f00a2293c2c992d727aa294c8fb84610f4229449ed854b1c42015e118896c801b00349838a5a801b003452f872d0f321e5c4408a50801b1cb402b8a53001a295435a878f149a355c3ad478f80a2293c1628936801b0144527800d0cba1e3ca138a4c8f1f0034396805714a64b5c3c78d410f7a1d6e3ad80808f1f152c0408bff25f11d6e5ff8cb680af003432e801300a22e84527400d8eb61e3c52980130a2a00343d2805725651e3e52b9307168a296a3c6c86314a11d6e52780510026297c1628b8913ae438a398ca4f00a2297c1448a5b0026295c03693d111650da647f89731bea17043d487ad205e114c50443638d0217dc7de9387157d0a0644c89b282af435404a8730825f02045508a8701362ddc277837d055e2ff427685650ac623640648a65174a09a44d0905b1942252c4b18965106e2c045fa812f1a8a1e1c3b98e7707020e241b18a771532055c00f902282af0c743d2819f1b4e) (ReplayFast.packedGroup 6 0x9da125c03701022a84013877f12ca2fd44b188b112ba2e9415989a1052221f414a923105d2299404a84450f561eb406086a10b7e16f47b4837d0f921f147c28ad70c4e2a620bcc0811542009c0b8877f12ba2e94159817905220a5491882e9074e1eac3d686a10a8a092c03886270d422a640e586b50866470454f424b81022a8454b80270efe25745d282b310fa29948339231088a0a8c09386a1004e020455089a102ee064c54d862715321b046f28c2f101d05e60408aa1004e1dfc4ae8ba502f2449c174916f0f5a0e9c679417982e22a5c1598179027a2fa414f4179856639f403881791d020d441e68be082f30e740a280811542009c54c8b07153a0d441e68e0a82e30acc73e8a23004e02045508171224e0a4401d8095028a05e491e8e8100c201c49d38a990416092c13b8a77073a13f42a28d63153e100c9269409161a4df213bc08115420acc612424b81022a8415985130357309453b4179828a16e401380811542268422281790a26092c53b803719ce258c4b28bb917ea39d466480c103f204743fb883a82f315fc1598179045d05c6511803b22de0c247f282e9088a05c404a824b045e006417e8a65056606ac53b83a70986502c209834b054618fc6f041ab888a092c2dc84e1004e020455089a119ce00dc4ae8965174a2fd4060811903562a7c82e8d6701da2722125c5b909c2009c0408aa10a2629dc673803712ca2fd40608d6701da159c400811c82e311147f285b909c20acc01380811542268414a81450a02144c53b8ce7006e25744b18965174a2ee45fa8e750f56359c0fd8e8d1391009e0408aa1004e05c20adc8310f55009e11a815b004e2a1c2dc82a901022a844d0877b12ba29445d28075088a092c3d487ab05d238a40fe829105e205a45328a99275e264c54d424b84962a7c11a8027150e1ad43528a991d922a72125c23502b6009c54382a901022a843f182b114a2288c201825d1d1e01d454c877b12ba091c68c876b0d9a2a720abc0750afe100c3f187eb0bc6055c198897d045f2ed475d415780ea09741ab918f00fa123a013ca5109c208d415480811542009c54c82b1144605a414885c505d22a7c3bd895d16ee2e9471b8157153a0df44d14221a1421fa45924027844229940ad823501022a84158822f153e100c511825d02b61f8c1108a65046a09a41548081154226843bd895d12b62fe45bb8ba5048e00c43b6876b14ee19643508fed004e2a6a123c6f306dd08be511860304d2020455089a10e5a1ad46d7877b0ac615944ae895b17f22e9482e802721ae2a6c701918702aa0c9431d8f83045e29da110c2350442091c70a8a98848f08d40ad8221059209a415480811542268452882fd063a264c54d8247153e1f8c63042478bde1dec4ae8bf916962e9435a8daf17ca1eac2b281fd05f1088604081711541056e0408aa102b605c61588a2282b7294411a81711532056c3d293bb02d24bec1748081044e2a820b8c08102b62a843bd895d174a1e949dd87a90d6a2a7c35f86c1152e02040ad8a8715421dec4ae8ba520362a744b2890312c62c045bb8bf90f4a4eec11a82a913421eb417481710c0a0e3c52890e5153632748f28439186203ac2e4417189d613cc04a91b71e81056e528815b14ee08d40cf8081152e2a844d08171153e1dec4ae8963174a365c1238a6500ea419c82e8445102621b41108a991d0a194c7648a9b1bd22a72110c4af0d6a3fec6808221049505c6154823501022a847478a990ef6257468c8a9d060e3c420adc23501020aa45508a5104f601d454c805f04ee2a7c338825d098a05c40a2815b22e22a6c2f78c5f060e1a84532876905fa0c746f88e131a690c1e11a8081152e0aa455089a10ef625744b18ba51a322c048338b8f153a439454d829b8bde4794618417181022a8411a8a5100ea09dc54f84c504ba19c41d3827b15320aa48fa8291038e0ba40c380710ef605c44ae8a9d174a1b3421987ad0a8a11c213bc081154208d45288075088a09ec54c8a9707ba13844d0824714ca1dec35a8daf12ba15845fc8ba520ba1eac40782e9113e4bec0a28dfa848f08d415480811542294470a887d063a37e454c81450a1a2a6a11ac08115420abc51d41c184ee1eaa0dfd22f14a106d607782f882bb19ac7e841598fe620ea096c08115422a7c4b781ff1342252c4658945116e1a843bf8963116216e43d284d502b2057430186ab0c0e4fa4772812d02aa1f9c0da8a9b0e2a002453b86570992504a0dac95b172e258c5808b41078e109c40f415983fe204c4238d1102b204b42ff913482bb020455089a112de07fc30588131a22211c0ac812d0bfe3b92088c60b11a503fe4ad8b9712c6365c24391471bd6365207ec77f12b62d7c2bd8d3c81f7194462091a701f6057407f8f35036a028c50580fd062e044207ec1b50ca2310407d80ff1e6a03f436486d107563f4428b91a70c4a1f940ae80a3141604040df40ff81f605741d58b7b0ca23f4428b91a70c4a05149b38c410d42040c83d8a0b012a3b3c07f81b501464c5470081c1046a32d411b82e9048e2b341e88a48848f1f14707936912dd08de11b82e6846b19441d580fb16f64d9c620810320f6282c0ae81b501464c548d38ecf03822f420dac651075603ec0818625079e0f640db874a81ff03ec3288c4107564d9c081907b1416))) (q (q (ReplayFast.packedGroup 6 0x9c1b787828207012451d81711546040c1bc8a9c820705c455181030465044626486630ec9040e08181ab153604440978a9f04360cd41e58a2302e22a8c0248a3b12ba258c06483d996020f5e8d785f723ca20ac87c41ab822204bc54f821b066a0f2c511817115461f8c0248a3b01022a8432690e90eca1d9c263825b00c210fc53280cd279a3d8a081c081154205c45518111025e2a7c3f1821b066a1bac091835b0eae1d7435083cb004e012451d877d026e25742a28b77174a17a4476859913f6386c54d83d7020606aa1ebc6df10c2190c9a094791b450cd60b88aa30b722a6419a8a7707ae02ce0598a9c87af012451d817107a32a8c1bcc23306df25740648f10866b04bc54f81711546012451d803114460cd44ae8bf9019212b475c8a64866b05c41198aa28437012451d8171154604bc54f821b098e0bfc183ca65019225740408ca11541086e174821b0d4205c45518027010225bc550421b85d204bc54f81711546009c3f180811542012451d85b913421d943b5825d068e288c3be8d67087e25744b1895b0a8a29945d28bfd16022e5c2f482ff0f561664222821b1532054441e8b551a36205489d84e91391086e4d086630c9a29dc54d8d69204a311c1e287711cfd05c60978a9f0fc604441838a990db605c45c984c70ed60d041508a5082e31b6c3f1821b02e10c1e088812f153e08d43f18307066a086c2e8875d06b50cd6183812f153e1f8c08880811542012451d83ed0f821a843658bf7153a048c2f8835906b60aa412e8ff714450c1e0978a9f0fc60204550804914760ba41818b9314ca131c370876b04ba261c51142358fc608d45c98585098e1b842f483470ed508d63f1816504362fdc3ae8e2c8437131c3f18e911d8e1d8c4bf41658fc60fb43e087cd17ed04be0978aa30f360594024823482cb29943968049147604d410d8049147629941308307153a04bc55187db0e5a04440408aa113420594222858515a629441b78a99068a03d43e282e905d60bb423c89cf06690dbe1838a9d0222020455091a519022a6c0bb877d16d233e21a2ca9d01022a8454c85f10d46420c8078d2906fa285c78b8a86860f04bc183421b85722942097c12f0092086a19ec0811542009c4d087c5068a395c19e434588a21cda097c04914762a74119895d174a416c71b82f7025d0cf64a589e31b290c7e34a86970bfa112c23f858b084504be54e86a50e5a012451d85b9134208cc569895d12c62e946cb8d75025e13846598736825f2a1c26a812e8437268410d8233804e09da10dc0e71e2105963ed8b931e660d5c091821a82230204550804914760abc0b28111153e130418f4111846604420b2c23302ca2a7c088c277154601244d080e7022105960408aa104662a8c0b28049249a1a8419e423382ca0c5c1198345153e49341f68bf718161f321a2c31710a50cd602e85850f821b642854233862e08cc18fd18f14a1091e18f869c8467130419a416582ca08cc54f8247068908ce1198049147602041b78aa0868b0594250823301022a840248a3b068a0dbe12e84c10ec61d74511800f1d220c84551843f14c90d1654c824501022a8454f877d12c6365c3a0873f0d6a2b4c183c7971545059618b8081154201240b28a9f060e2a6419a8aa30d6a0cf63be895d174a3b749cb433590a62a7a183c165153e091e18b8049048e2dc47988a9a848f1bfc3e3879f15a5059618b8c0b02c905c61f68d5082cb0974511833b066a0cf40408aa1009228ec2f585e928b22a8c76c895d0192044676e8a64816717c40408aa1004e1e0c4ae8bf9153233c45d289a1153a072c70c8cdd02e24422024c165153e1f8c024802701022a8452884030efa25745d280b304ba091c926876d060e196419491f915360c5c09190f91c9e2a72059c081154201240138a510efa25945fa895b12c62c044588bb912ba2e945bb8165153e100c2dc8a2302f22a1c01d811115360d1454c8e09125e38c41b88a770cc60dbc05988e706fa10346358edb15390dbe1b787e9106a04740608095224e47148b74371806e0f14482836f8e223cf43e3415982b204721a2c1111536012452881791446020455080270efa258c580895d174a2ddc5fc9033233a06ae543802701022a844d08e09025b38c407e4111809229440bc8a871446020455080270efa256c4b18bb912ba2e945bb8bf902ca09a44d0862903562a64704892f1c6215ec0888f97221203f449d8b8f1055044601389a1025a052408889ef19d106ae5288a2301022a841598165153e193488b8145035608ae159822b238a4df2194c25d057e0d5a123c2bf048d0c1e174916f0f56131c350924c85871afc4a54171994638aa0b2ca5102ca47a4532416580920204550816515364014013877d17d625745d289a104422a1c60a817082cb2dc418b8b9b14a1050e15f82c280932a8c1838aa306522a643cb8a9d0fb60c340408aa1028a01243e08ded041605940af81df153e2944159840324b61dbc151863d223d0126194814515321e5c54e80811542050c1098329068a42e40248a50868b0c348fc816506890ca63ed830d060e05ac0b48ded052a50e409186db1f1a0acc52843078376294214ac0611bda18b213bc0810efe2a82125c0811542009c3bf8bef0f4a268454b93bb06d105e60b88a97144605e453b824b028a) (ReplayFast.packedGroup 6 0x145c15d842308c224dc4b58b5d1d42447c15082a3027a0ccc6824065801a0aec2d085b900ca3bc416a812504ce386c53e42678846118451b82610f32009c26d828915021f549988267143e2f0c53d4065801a019428582bb0cba4ee40c7803d28fe3222285c065001a0aec91d842308c204d45c08a368a0f3f3c01343ef9dc20f4c1a840658a0e287c53e81b31332003415d85b9084611842858a7b284a10143408ea1223e1e74151813d004e48c468284db0a961114174806507dd142e006839715022d1453e450794fa4c1c5a28a8089eb032446f44e3878a136c4af44a9942212a2267c3e31219133626d8899124e122a25cc79d004d12a66c485490a65122e34a85390d25121e0038f3f036511e63cc84db004d117e3cc80268307060c006444b8f8e1de4707879d1792009a211d1d90019081e09f820684a309447c641db8f96076a03ec46f00f9106e3cf8c8c84ef412413b43f18f3e383a1f7c96d0f590ade15b81be87c33bcc54843d188c229c21e5c42108362ba20dfc2a312ce447a0bcc18102620014668408d8ee2182447340819c063ee2024d3610725009e02483d100922a5c04081bf15462a84013877f12ba2e940bc8a3b079639244d08a9d011a23b44a589bb06dd0f4674389fa879705e451d81bf07a10dbe4ae8ba5068b20343e2430793f62d7c415424b862e32020dfca51037e2a6c0bc80490f36465c7508a6484672c0444d41bf837e2a8c76b80491a5e2a5a0dfc17914760c1c0248a9719520b241a28cb7045a20aa0d7c9fb035d05e652881bf154608cc1258179230e0c5c1a2424b837e012454b808115422a8c013877d17de09a44d093bb1d0e0da2119c1bf154609a40248a9713422a6c119895d17de2e9474383451f8e092c459836913f605e454f855f0b8a2a6456b882a837f3b5c0408aa106de2a643bd895d17f22e941e58aa319ba44241748145037d0f2e0408aa106de2a64024877b12ca240c2f88681152e0c3452881bb028a18ec62f87d90d421f04743854517c6170c18b811917a90dbe52880490d0209a454b85a106de2a8c65b824b15a63a3c0bc436f80922a5c2d0836f12b62e5c3198d2f0f8a2a7c54d86f30c9a1cec3218e0928c90dfe35981fd12dd0de635982f112dd0dbe040877b15410d160248be3152d0cf65c78c3084ef2f2c3174271871e33547e9412f825e258a10fc1a11ec5086e1c48ad8825f2c0437d902d078a2f9c081c6370bf614ea073c45308ae03a2059c45501d1029601b809e8117022c75d40698992198c3b64049820601242cc8d4c809301240528a9f00d22a8c09786a5153a009c54f8081154226843cf8a6501ce1df2034c069014a2a7c0408aa1009228ec3ed82af01661f0476382e9060629941308e05150e1e5c1bf834481670204550804914760abc2a28581016501a60408aa1009228ec03482af04ed01a6350812f1546029454f81030de6012451d895d12c6086c5fc8d9702461b645d98a9d153235f469690bf0e461ce48a3821f00d2206a10dc6a1025e2a8c3ed80a5153e040c37989631b2e086c2f484a10e6d086e3ed80a5153e161c6f686d9271e342454e412f814a2a7c08186f3009228ec0138081154204dc3c1895d12c62e946cb905b0f560bdc19e40a5820602045508049147616e44d087e3014a1a843a381b91546009c0978545043617a43e681211c9e1bac8218783153a2a646e9896f18be2a6c4ae90871bc64d5c714827109c63b9210dc5991a9a040a0dcc7470e921f8c3708bf71726161c091835b0bd2090408a849d001d04be01380a50d42020409b8aa081672a1c7048c5d1a6d02960978545014a2a8c0598a7709921f8c0248a3b037225745d280c914ca086c7f2825b0f521dbc33184d084372a1c0408aa11c1239920dcc0811542012451d80b314ee270476c8a22825f02045508049147602cc53b89c114460ab43c1812f153602cc53b87e3014a2a8c4e08a23020606e406b90f7024221620dcc049147631740408aa1150e258c580895d17fa012451d82ad02061bcc4d08b33255e158c2b28bf10f0d04be0598a7709921f8c08186f32086048470b85e8814b02045508049147602cc53b89c114460ab43f1812f0f820ba418180a514ca2a1c1308b3b15e904be0408aa1009228ec0598a771382288c15684c90fc615142c08ded150e096c3b7866315321e0c0248a3b02a2020455082ad12ba3d0c73240b3825e2a640598a9b0bde020455081030de6012451d8983194102ce0248a3b01022a8415781030e2a2a7409780b3154602045508a990fc6012451d81b90f823b1c1748303098e29948b98f5d144506e60408aa1134215142c08ded150e07bc1c7878312ba2fe45bb946d19b206e20d5c7e31ca23b1a059c08115422a6408186f30b72009c3be8963160214dc54d8715016505c60648046825f04bc54e80811542012451d81ab1546086c0b88a9a866b097422f421b809228ec3cd8a6504c21f8c0408aa10e3a3c3439d8a23028a0ab43c2895d17fa317414141ab825e2a743f181030de602045508049147616e44d0802703562a6c32690e902421f143be859912ba25945d280c917ea23b453287510bd21dbc2a2825d04b604dc3d68a231fca1ac417b8a87129620dc08e81a68357012451d8081154205c665081030de6337a097c0811542012451d87971546)) (q (ReplayFast.packedGroup 6 0x137c25446f58e161c3434285330ddb031469e46df918e1b7c210852e8dcb0f1c1c4872e8dbf231c47287bb04ca284236cc3fd07ee1a8c15b401180222a4236bc3fd0d4a0fda27bc3e11b162a52278c4f709e21b7c62d427792c62c048d7827688eb11d44ad466b8cd6188a368c77b0aa232b2365c2b904ba244c731835c8d3b0ccc26d85a70896151c39781eb077250c41b1469b84c24a7234bc77b12ba2ddc81b44538e72114c39f46778b4e19da127c81b049d02ee32c80ba8b6f1dcc40c40038d4a000a291c5230b6d19f629187a28b1f148c2c7458d8a46491200bc523002d1106291858c81bb148c22040d38a460372013c0d3004d10de21b80268af315e4013457d8afa009a067c0cf004d10c621880268b5f16bc01345ad8b5a009a2bbc577004d15d62ba80268ae715cc01345718ae2009a216c42d004d10d621a80268cf71e84013467789b62e1233ac7530dd919ce3d28b6a81770afc05d466f80323b2a1c3d0bb070d19b64e283328cd31e9497b46679a962b5a087c671021d1976178885482af0afc0ab465b89b63b0232ad20d07c1165e26d85968c9f085479c437586ea4eda2c8c6ab0b21192688883d08c7f4d541f041f58a2607d231ec665234111a626b84688c770ac4637462d804219ba303c00115b118160118bf08bcb1f6c75245d7804a2d920aac02302a917463bd83e08337195c0cd45c98e364bc215ac2b52741170e88390bc805f1f6c01745bf8ca24ec22d8c5132815164e2a38af88b17318c211456ba88e11822a4d0430055150e2a18026800f001c6ff4443800e110a118c00704610d8e00383628a73001c8ed452d800e36c2290c0071a2d147e0038fbc8037001c00d451d800e40a228dc0071c21146600393928a2f001c9bf4515800e43ba288c0071e05143600392368a17001c9504503800e241a27ac0071751134e003928c81c3001c0704487800e31b2230c007145d112e0038aac8847001c4dc4405800e14721fec00715890b1e00382c687ef001c56443f5800e1f921f0c00715990ec60038a82872f001c290433f800e399a199c00715250b560038a46858b001c33e42c1800e2afa15dc0070ce90ade0038ab68513001c33d41b38f3e0f420d6c0711d760ec4281418f871e36320c1c0070a3d050626085e30f9a0ff209ec00714b904966e9878312ba249434a8a2b1566283c521410b89861032042c4d71b1901b63fc893c80cb393c3b24063800e2b348f894150a21004e27584ed01322d92006c007137229c456280c50795001e00687930f3a004c003894e80a30c3400ec3131d45004e00e801309a6121a003c007051206cc00e8b1307ee004a003c02709b6004c00e82c127aa009c26982890366001c3ef8ddd16261cb40288aa70a960034202911f0d020a8c09e8a051a0a25b48c54051804e007400984d3051206cc00382c100ca2c4c39684bd1d82237c5d288c7001a0a8c0bb8d6d135206745524013802601941ee801d00c6014404281b280c7004c00e8063036648440928a4e80c7004c00e80070f9240140064013801a007400993d517360c5c2254013803a0adc00980510f4a007492c865d20764c1c71d401d8846042c009806d00a2018c3f0801d1762425a085c00d021601941ee806d0a364a42085c06300da01941ee842308c206cc0288a391522032447e8007284234b47fe40638216007403283dd07ea01b414481b300a2007432a806500c6288401b8a390556108c23080c910a20f7454592f3196206b443b817715f624c44208a8e80c701941ee803d2076018a085c06d003a1f7c199865502821e52036c01d030601b206dcdd90f8101b621182c52929007606d801d2442003200ec01d00da036c983842308c2145475040db803a1e7400e810b00da01941ee856b01b62e82085c01d0f3206cc0038c8c80832fe45fe89710e46331c0a58ae8803b0034020801d05121e5c19f8ce5004d010600e85b9084611840d980410fbe4b3a020c01d004e01045a280650846118488684f514890106013801d0a960194211846114822af406488fd1b1d007601380650216010400e8a411486357c2d385f71b6d0106013810b00ca108c51e8aa724062aa426d83c5177e01942118461155601041448a2503660324629410b8216063c00e82c514710076009810b004e01941ee842308c2032446f84db0b4e0aec546801d25c90aee013842308c2004c06488df097a01920c7c02700ca108c2308a3d154e1e5c26d81b3000e032446f8c988217009c032842308c2014426b81b300260a240858aab147a2a9c1e292a71d510506a1a80648217009c2a380510366004c26b80650b3a1e5c0a0805103660a2400984e1004e135c2118461157a0f8452291ff15850196032810b14ea01440d9800d2522004c28d410b80ca042c00686670bca0e5c16a806d0366009c0288a8d27fa2a42085c065001a0aec085842308c2063c2868ea0831f063c085842308c219b428587a500263a82085c2bb0dea042a15dc18f0ce64c1c16a850a831f063c9ea8c150215063e15d91690366014432d850d1512108c2308ea1031e2fa4640450d8a322532285c1b300a238ea133c5a318090196032826714f20b1600e800c84cf108c133947b12d60b14160949484cf145ca07826706670aec006426792c21e445c487e11109019600680650b72) (q (ReplayFast.packedGroup 6 0xd6c0918121002e16348a882e6802f0c743f18357057211841ad81210246005c048924d098e01840f1824302ee1d9c250864d0cc60b041d885f71e0d024603d90b4802f0c743f1878b001e1c6c71c4015815a04f435081ed0a2a005c1f0862f063a0ff4211825d04b6095408980df162e0244089812304aa005c18e83fd0846049c8828363001e03341738109040e0054310862709f2138a1b1c7e309821f342cc90df093a1264160811106c607a677c83b08227005c12e825504b60c743f18061098e02448a882e70b1a044c993409182da3d8c71c4017863a1f8c15982fd175621f41ac8357052605ac0b1812104aa07a4173867b002e0242383c7e30b5e1bd6090851c8db313042d685e88d170b1c1ac4687899235ea029c33300a60ec2317c6d7015a1f8c0e583fd08461a8437980070c9a1d9c3b2825b098e283403080df1b99174e33287e304ba048461b912a8b13329c16a455d819e150a29ac6f3000e193474844e38fc6096c3b18fe51ce2048c2f641c98fc6199412e8e5d007a527c11f81c885bb2d64323417f89223c62082c53909c60ec2056c10505ba0ff4056833302fe157415b85d307ee14e422586a10b12135429a837d11f64e7c6a083b08ba7041416e83fd015a0ccc0bf855d0d420adc326861f06fa14e42c4c4d5192e14d4468455d8896156c2a3845f07c114d644b86830f8912368cb813c82c30ea41cf916f1e3a3a02056c105056e112c350853507c21b5c056870701f619342a6816104ba37cc568813c82c33d8c1e8816102c63a820b0c64d0a9a27fc1e88ea100e245bc893813c815b14d41f086d7020a0adc35080ad02fd04fe7b1864d02c204fc9a28061019a0b9a056c64d0a9a27fc07d80ad0279034607d89ff0c9a1534056864d0c3e3d8c07d80d124f64f1c80140d180f61c6c5ac8644815b0bfc7b1864d063a3ad4337820705ce02b4068904326a201849c3848d1d3105fe383844a82f317dc67c91e502fe05e20edc22503b515361d2861e8a5b14b41fb4535820a0adc1fe853505821cec1fb852d089514d622f844b13b60ff2259c67b07a112265e589f28883098437f44018966170216ec2dd02790ede2ce836887471314791436b89fa36141cb42dd87fa0dac1f086b30eea112c21183a30a8a0b7416a826104c60f4433d859d08020f2c29788c711fa0e1416942dd87460dac1f086d7020a0adc22583fd0d420acc03f8461076e0b7473e93cf015219342bc89db05810ede2a283e10eea1dcc1fe842308820ccc1db867b01520f448e281730ba609941d8864d12360b04003862f235e2f2a1d1c36b07c21b5c3ba8105056e112c1fe842309120b541d182e905fa0c248b7830b07a2471413283b109520ccc2ad87ad12e6235427684eb01320e045b144a9875a3abc738448987fa0f8435987750896108c130826307a219ec2a5859d08020f2c29788c512ee0d12200c3e10eea391c4b687c51126525a1d1c36b07c21b5c08282b707fa0acc893829102c610041d182b3183e19f21d1c6a100fe0acc211867b07a209942448e81074601c41a881bf09761c6c3268764874747141d185112235100608282b705660a440b1912706d60f8436b83fd08461a848f4867d07a20994200848981be02846e683610fcd10061598291224e09a422584231d021004199855b15fe235429c83688803058c03893cf08621d7c0e9436b820a0adc1fe86a10f360f4413082d5061a121c17187c10fb234b41fb42e3837605ac0b482b3061a1ecc18980a901b611ac30f81bf054619348ba4197832e2342082c6030a2a041437f42df933622e42f88b0b19a20dac4f942db941a1f1a0f6c7d913a9041629c86a107fa1ab435786030a2a1b640f681050be204f416d82d509aa401444c88eb0896108c3e7845f0a8e1bd216dc6af0d5a17c4225842305b61c2c38684d511822e2c2ae8d3c85b70b6c35786ad0be2112c21184d526f6226446087cf124e2e2c585855d08fa273a16dc6af0be2112c211868708be135c2a388990f9e23ac18c8dab0a5d041630184e1027a098416a82db000e1f641869127056606ec3e0848708be04142c7805f0f9e0c5c5ab907921710b6e301813d04c20b5427087d9061a449c15981bb0f8202ec22f81050b1e017ca2641ed8c061b6428a83fd0d420ccc3ec879b07a20b6c3e08def04b607b409e826105aa0acc06d41ed8c061b6419985150fb21a841fe82db0f8237bc12d81ed05aa036c159813c83db180c36c85150d420ff416d83330f360f4435786ad08460b7c1768945141a1f643e08589090e10043cd83d105da09a43ec87c11bde096c2a2845f090e07b416687ce83db0f441fe81ed083e2c2c49588c50a660b3c3e741ed8846203c4a283fd0c061fa410c81ed024e44141e58b0b287614ba16fc7d90d421f046f7825b0b1215143cd83d108be121c35786ad0be2112c21182e3080211840a8848904fe21dc43889290dfa224c254841f0d160b7a244c2a91bb1100607c87ce85c71c2c34386f528520b7a16dc79b07a2117c24386af0d5a112c21182e9061a0b5413082db0e161a1c16f8883118a100216fc2e305be03144e744018e1a1c2c35786ad0a990b6e26d86af084609842f887cf1182226418c88c5124e1224200869905b614d2383c3fd1a5e0b0237fc79b07a1153637a854d1a7912a634c852f03b2) (ReplayFast.packedGroup 6 0xb548b783090951041e1fe86a1015a1454061812102260b042fb84c1047d030e029833303d202b43f1801521ee04f41fe86a10bd206ac20184c10a2a0f848c7862f018608fc2fb82c10c9a343c7b1866f24f62b441a440c38fc617a4260918f098e0d6c12a80d280a707a405687e309c2014c28e81070d4202b43f180530f82145427081e9027a048400a83d10226030c191918f0676527c26086630306178a061c12309c2030c16a84031d02471428640c387fa0b042fb87e30f820f8427080c905de209406185e30886118426a829e8187048c08c87e30992131c1d88061034e096c63e846080a7041c27081e9015a1f8c09e86a10a8a030c2ba8ded09ae096c0638363023217740b2858506ae0aa415c82b308c20b5404d80530cc60adc0a884410775161637993d886c702b40618ded04b615d426b813d0a8a041c3f183fd06b633dc18e918f05aa0f442c282c1013617dc9329472818f1f8c3b784910bba0d8a061c545020e02b43f1813d0d4214541f080c70b0a1934874918f02420d6c1ac825b05520acc2e682d50136169c6538fe9173223441e883b9112634fc3dd80c3046d031e1f08515020e02b409e86a1018e0ec41fe82c10bee15142ca858d0c461bcc3a78be712362ddc2c4831d07a2196c06485730aee3a0416a45898fc60d5c15985888c471f8c5ef865b0b9b15cc2bb80608b2b1f8c26384c10bba463c1ad825b0b9a01822c6c2c107fa17dc2a287e30ede1d9412e82550de62f9c48d8b77192e0df431181990b1a16542e6c65b0aed16368c782a6818f0b0428a80ad0fc60ff435084c90cc604443b782550e561bcc35089c1099217dc1f086b10d661514211847309364d6c2ca837d01be15dc64b8dcd1296169c468882f11261f3c3dd89e1018d0d0e01e8e4500c1094e4e0803d04a6527a14fc09b05561a6a083c4e103d202b43f186a1053e130408385350a1a17a428a8331068e2e4c61d8235258e125c23841078d4202b40f484e1053e13041a181070b0a0b0400385950b1a515c28a459589821f8c248876504ba096c24d80610ae611ac2d3935b0e860ec22c6c4d50cc60ec45f38951123615cc17f916f07a2375c16a4585815a13043f186a10e360fb43b2864d0a290d0e1fe851f0bee14d41a182c0853f13840f480ad07fa1a8411f851f0bee0b0414f8343820e19347b1817319b50a7e32687e30dea43a211fc29f09aa08fa14fc0ad06660a7c186916f06160c2428a857f09510a7e199834307a21a8405682d5053e16047f28515066a08447b1429f85aa0ccc1a183d10d4202b409e81e90fc643dc14f8ec70a2a0cd43268d0f1ec619bc93d821115a205b214fd18f0fc6131c8da85e9046a0a7c272c12120850d0e05682ff0afe005214fd18f0fc608d45c98d770e56131c0d581e306860a7a19ac007058202b428a83e109e2032419a83b0847f13840f4813d015a1a8411f82d5061a100c8b7851507c218bc27285358fc617a428683471af513963f183fd0ae611ac2d38d0f024e30dc3b282550e5508fe17480ad07fa1a8411f83d105fe0c0c28a83e1012218bc230801501360aac2a2857308d6329c2d388db024e21ec9e08622847f0ba40f480ad0d42098493288d110e208fc28a89e715ea138e3328460847f138417487e31726131c2c285e308862bd423041e9815a04f435081e90a2a147c11f449d81361a6a1b1d18f06b508fe3cd83d108be0adc3f184db047e463c365852308c204845ea82a105aa0aa4130926502a221c413f8d4505d22334199423f8f360f443f184c1091e127412e83ed08c250e43e082d505d249940a882ab18f107a6056813d0d4207a411f82e78fc6132433191c50ede1b14763423f8fc6117c26d85350b320ff40938e9105ce187c310918f0d96148c93d812120ee34fc4a441e987c207a4331864d0582199411f84610c5e0ec4056813d064600dc03b807b07fa17dc2cc87e30d42148c5f3874309ca246c19984a10ae2078c00a82a507a20acc06482d4847f0ff41d880ad047e003c32d85ac847f196c2d741e9815a04f41fe86a103d20b04382813d0d4202b43f182e707fa0f840f482c10bee08fc00782550ede132420185cd07620b5400a83d101920cd648d8be685cf130424e8764847f0ff416087e30b5e41dc08882078cb60ec20f4c7e321d2105c0908b9b1b3632d41a48620824f193409340d38fc61f041f083d107fa108c069918f09821f342f48e8100c20cec16a8bdf0922032438d86650cc6246c160922913e611841d8904902fa2f2a069c3d107fa034c3f187c107c2251c00784c10f9a3a0403082d504b62f7c06484910e36246c33182c118020ec2069c3d103d2081c00780d309821f32103c7e30f820f84090835b06b217a412d82a9056613243b1806105aa0ec47f480c90666237c2a6917d019612f469f82c083d31f8c0f48121019e2d4a0f4c7e3001e13043e680610b2a096c5ef83570e360ae471c4015802a19ea0eec02903ba4232048c7e30669005635081ed07c204f43178515015a024400a41e384aa08fc3b5409185fe131c3f183fd09b6169c0488255259230dc093c2c10cc617dc0f4409185fe131c3f180910bd20d0c60f409185fe1f8c0488341183d044e32690e88123131c61b876b091e1934395401784aa08ec3b54015815a04f435081ed0a2a0c743f183fd002a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136c11a82611d2a339c2fe85ff12b62e5c86086070e1a197e18c87ce8427117c3cb82130a6f4ab4822427384c23b9a109c2130936117c3cb879b04e6465c29b813506a629a465581de84e7084c24d845f0f2e1e6c55a8ac314de29142f8826109b6225c4ad9197046a1e0a109c49b08be1e5c3ed8581287206ec35081450426197c3848dd30f46317c13947a395862a0432d8abc8e130acc0dd8e4321a605ba27fcab5158617c427f860c8dbf420c52a462d89b63ab224ed2cd0d2911d62fb849c84eb09d4473408d8c5a023414140e38be225744ad8b77118e2e5c70187f109d613b4298852f1c7a1b7c1c780e313ee1abc23a870913d10d962a3859d09ae25744ad896516ee231c50289030ab213ac29789fb10e60d9475f47238a8a004a2acc5591215008e5fc80230e462ddc2f8946d1e6e23942eb84ef04ea47423d0c3c713d21fbc0eb8709117633423c5c5f10d5e1e2a200c965120625745bb85470b2610022e3caa91c362a9a058c9fb172e2ddc26a8fd711ca3a744cd882b04ca1c4c57084390162171a3cec79b14d11e2e0a7860e804733643c54021804a0084011912d13191e664928bf919724144501479594863bb451e479397f22ddc4728de70c251e462eb8de70c211e3e0a884d70be21e0c756895d04c62fe45bb87230c22065c2eb448992ba258c40e8b0104ca46bc244478d8e0a169c239877d0552377a239c95d12b624944728e030f9e0c64239478b8e4625123c3cf6d20891de62d392e88ec715146f6812709d607bc1c4862c8ebf2a3c546865b14e91d6e2d6872a8eaf29047b68be7146d026604c89568ea709848274751886211c23a7c6f3022202f23a5ca8f0be22a2a210c4210a411d1e535813514811b5e81b89ae8b530b5c668418189860ea40c0447d8b5211f4297445388a61b5a3a2c99b0fd2252c608839118691d0e1ed87c6886b20ac5e44181886a11c2099c1330301169628485a48e6f098477247338be618b2029c5a700a5122e4ae896317f224943aa8d970e46122a398cbf916ee23946f38b288e4f188c13f4713972e13548128e03197d1b8e2d7800e8daf26bc39f406d80da1c4a367c4d70b52273c2a98d648d8b2a045618c011579122e69690bf0dee451c245466f8bf6181a317cd8714fd188e13187ee8bb309848828a1110be450440745c1829644ea2d2c75513d115d65218a370cb6290229bca43132e291224dc79706c2117a245c1db162911ce16b8b0b0842107c56c444189fe18521b0c5a713bd00763eb88cd003a1b8c5fb86e1014e1c8414b8e6f0a490a8e1cb822f030e0a8a188c43100e10b660038537058108ee4c98a58843348141578c3884232aa45529083155507b63ba82d90a61059619984d70d0207a42118895113224a447586950916154c496413b8d0215142c0813b058205940f6865707f107b6340816503da37b437187d71fdd07b62c0854509920fe20b2c13d02760b046f686e31e1a19341058211018d04ee31480d585821c142fb80d5076204ec2ba858112a20cca09dc7d7242a04ec0b28bf70dc20c44091844105aa04f420182b31cfa0f0a0b2d43903da0b5413083d082770ec438285f71142117a06ac2c10d0207a426480d502762fdc3e685991c3504ee01784610fae50e43e081ed05ce059416a82e907a204ec15b40d5858200bc01d846109921f5c382868103d217dc21185750b0237b4a2b83ed04b61b8c17382b70b4a17641b0872b043208ec10b8145164e24345958b0f13e6412434980d51cb10d8615b87050d0207a421184730936102c1be8c7713b20d844868b2b233a1f4a2d2d3d906b516565ce845e873b0e749ae458d8fee23d22c4c3970a010fe60f483fd07620adc1998517264616921e1c0610526060c1fc433b82460cec62241c78ae617348b7825b0d9e0f0c1af41c5838a071c338803c8b0b459403845158aa22d1a233d2750dd50e861d0825d251219643f18769098a119c28844cb8fb20cc48fe832b0f82132c11e44a98e06272a252c7c5199e17020aac60d0c2a17d40fe815483832fe45d281c10c2909e65fc8b7704f23e0a24bc4d70ef6151c64a43c18ef62d9c68143bba6d204f21b1c3111c010cd60648a4a854b258c6cb895d124a2fe427083dd0dee1f1c69691d50be21a8c3068a03162a451c4748225191d08fe2b88e24846b09a4156856a83d3005470786d707c206ae822845e8333169c20f83c1094a43045e7883e832f154c65340c58aa603140cb84ea82cb0aaca1c82d4824f151481c8574820f12f433d40d3897a0ec2061c5a725c502b66c087e680a727ec6494015815a014c19980150b020f8431780ad00a60ccc00a8fe504b604f42c085150b0615c41fe86a109b6169c09380c704222c6200ac053066607a4056813d0d42005406181070646463c198833b0982233492685150de6125c4ee80d2820f02b406181210fc6014c19981e921ee0ec41fe8107046a117c821865b0581041e08383fd0d4202b428a80c30242044c16085f700a60ccc3f1801507a204f40b2800f04aa0d5c19a82b305a9059608383fd0d4202b428a80c30242044c16085f700a60ccc3f1801507a204f403d833505aa0acc917832903320a92083c3fd0d4202b428a80c302420f8408982c10bee048c029833303d21f8c00a83d121ee0ec41a38107249a1bcc5f3891b0192) (ReplayFast.packedGroup 6 0x3d400e80bd077603e422f8a5508761e5c26d8ead14b1036e2d08f0f1b1502f63ec830d057e2cf41948c270f3604345fb84cb04ba1f643388c3b1726036a00ec0f901ea0ae400e82730f2e465c6e98105005e117c26d875f017a2ac45358a7d163e0eca05ec01d01f21e5c07a9197020a00bc22f875f09b6374c15c83c123f61c1405e8b1f03790f0600e80f90f2e03d48cb8105005e117c3af84db1ba609cc4a88a7f14c229ec4cc878c87671d7c12e857504c20eca082c0f5232e007415c80f904ba1f6422f84db020a2ac45538a8d0a8e063c53e867118762e4c83c8303862e2e72082c0f9003a1e5c22f9197020a19fc8fd8a01256904163cb80f508be0f04181865b02090c0e314879701ea09cc15c80f904ba1f64181830d19ee49d45fb8913293d0c0e314841e84e70ae4181831d20f104163388ce514f1007615c80f901ea1e5c3cd845f232e374c082802f003a15d4227827314d50076186801c889f374c2ba86790e0a43f41b38ee8820b03d43cb919708be0ae43cd80f9020a107e6e984db208a43f439b8f6c8783339455440f9827a03e419982b70782465c16043c1857203d43cb83fd002a09743ec86290e0a33d406a83b10a7219c461d8b931e8e41e207cc13d01ea1e6c1e887970a3e0ae48cb80d5020a0b5413080f8820b09743ec830d00ea1b8406d40f981ea1e5c00382c101aa117c2d3825d0fb21f3c08280f90ce230ea105d43f027903d600883f701ea0b0437d820b093505fe3ec86db02fd0c4e3ec86650f2e1b6c72e871d06250d961b2877a8107097433887d918762e4c041949f0f8241dc12092d4837b290c0de8a7e8767135c6e988e5112e246c4ae890d0f060d9c1d98ca1147d0ece1578a3714822ca467c814502ee07121b3c2af14850c4e12e87d90372527c86c8241098e2e4c4bf8ec681ab03541fe42df82420c941ae4219848e0d6a0dec38f043105d626b85471d550106289841280370e94013401188be010400d849b05be06f451682b10376058c95c809505660044555882d15220c4c03881751fb90b7e22f801100822aac24d801b0b3a2e743e289fb0f2e2b0c725870b03bf3a84415404188be126c0ef804125721e6c00d8095037a00443cb82df19ca125c99542df934a2aa44148a89144a299c26b82b119ce34dc3e289630a9e365c35486cf217d077e24d801b002201040de81bb05660c4c73e81631d0208bc0bad11f026303ec1cb404188be04c4020859d0f2e00442ca8bd70f2a27ec09a882a826301042ce87970936006c72587c480831e5c00888292089006e0208ab5093605d4159801b026228b41588797158611e47564131893605d400880411556067c3cb8c1502621dea0bac041094e01045228ca112b62ad424d82b900361e5c56185f108f2225a098cac312c62c044ae8925156a4ab455e83b302ea3474654822905be04c429d40418f2e00447268011093601040dd81450f2e0acc0ef8c5515510d4e1578a3885cb52943e44041808200441728ea10f390b960208011251e03d68cb849a808300443cd879700821ef41a98ea125165182020c0110f361e5c020872500221e6c3cb80410b2a0c5c65a849a80832694554882915da299c51e82e524060abc3be821101ea25741b3844f00820b3485f42e5955220a451e8b15055e36a449342958efa25744928a25145634b437b8a0321061a8c5eb859d07822c6a109cab314fe481486541d1897e294a008c0110f2e074422f879b0426126c0ed82950f462a445618abd14de291426b8261046a457a14ac797255a082e22f82b90cf1076e0ed830d16e907c611485e083a3004422f879b0f2e084c26d81d1093650fc0ed81f10f4608d44da8ac314de28b402382610b4e2ddc5fe887f118e375ca0381971e8a11a42ff89ed1296284420f869113c20b920f8c7a31489076e3ed830d03760acc0b58f8d02460a520e8d32b208906ae50c81d1146d04ae37b81df140642fc6968b15270604ac11281f105ae306207fcb7717f20c344728aff052215140a2917b287100463cb8011255a06aa055c7090c1d00463cb80ff01561efc10980ab041603fc93887db0f36117c26d848b03b61dec2a2895d0022142c5bb875507221d8a07fc79701fd12162d38bc913f60c5c4158cb5026908262d38a91208a2f246c5822d090a01b207fc45f01fe3e0482240ff88be084c26d820b01561ecc10480ff0efe15146f6895d002234dc28581ef0f611ece5488a45158641fc3d947bf855e28fa3dec2b10ad5076e3bd81db0021122e3bd895d124a290c7d98ccd146a4e0c85f82d71629082605582130efe082c3ed801101fe076e0ed9383232e28ac90281f683b71dcc13081db14da0c0c4c987c114561a8450741db8d46122a07fc77f12ba24945218fb30412077c9c190bf162a03fc09582d703e2076a008c95b151e004451c85f124ca122a3d9c7db0be23ab400d8261057229bc3c18a2d060625740a887c117f245ea3d8c09d28da175a384c6a10c1631cc3e0420b8f2e296c055821314aa0eec3bf895d14b2489c9658a330be2375c24540ab861a1f6c24d81bb0566117c05594391bda082c5ed835681570acc0dd80ab21a64e9a109c2130936117c3cb8709287e14da384c2130fb60144848845f0f2e1e6c3d1870882b3056431d47a3932e0d4a384cac314de29145408a2d0b4e)) (q (ReplayFast.packedGroup 6 0x1f047638083898e060c29a87eb02420d1c247852280a3020c09e805108be020c055879b07a21e5c707851f07fa07a415b842303760514307890d161e11ea055c02f00a2020c06e80ab0279020e0178051002203740418a55015702ac90a801d03760acca2640dd861a00742c088cd242a2fdc37080a70e42149414b408381ba0ac404140dd80a2117c26d80110f2e1e6c00e8a2b1312288450e85f1143609dc159878d231e28a44488b1f143d020e017805100221e6c22f8797010615140558a4b0efa000426d8a4f14b2169c07140ab8b0e007413b92b90566100c8c7920b07da1c6c88f4083805e01443be895d08be136c3cb879b010629b45318a4b0be20acc07f4083802200bc02887db28722fdc091851d01be1a843be895d17f2256c22f84db0f2e380c041817f1d5a296413b82b30cea105a041c7730c1e18340a2814f0bae06ec527405180a21e5c04182d5056e147c01785810f360f4400e846102a21e5c0f4845f0556136c130877724ca21ec48682830ad2184a041c01d0f7a1e0c00e8051005e00443de8083147e16043cd8a6904c21e5c22f84db02fe169c5598a27135225744ad8bfd118e3cac6eb8b971e8a331c2ff8e3d07720f2c3f7852f101e111422884551d8e03a40dc8e6b14f5020e055801d00a21ef422f87970f36020c5158fb70c59020e00e802f0f7a16043ed815101ba1dc43ba8083008d037600e80110f7a054401787db0b021e6c3cb80dd14da17c43be895d17f22ff4308860f06fa1a8428287c1012a0ba43ff40dd82a200bc39687970b02098406e8bf70246035c3be8ead12ba258c4ad8a7f17fa2ee45cb8e7508523d1410e90c10fe903760a885810fb61f04174829c81571e5c2ea8a3300221e6c51a8797148600743de845f09b626342d3878d0efa3ab4520895b08e609945cb86f30e1a1c2c71e83b90c0e39ac1de8a3680a31e5c0288011056e0ccc16a851f00220fdc1fe84d5003a11846be890d24ca1bfa028c797003a014423082d506660adc28f82ab0f360f4400e846109aa02660a8826124ca3ada028c05108bd020e5fc8bfd01561842028c01d0f7a01445138a2b144217c426b904f0f363eda028c01d0f7a1e6c0288ab3151e290c536815104c23e743c140518f3600743de8051147e2a2c53482610136135c73287830aa6153c4ae8bfd1e5618141414051803a1ef4396802f0b7201441ee877d12ba256c5fc8b7717fa1e2c0108083147228d426b8cd91c06004c2a989450be2169c506847281071df44ae8bf90f162ff42f881510f1e18443078a630d5a09846638f2b1782203a028c01d0f7a1df44ae896317f22ddc5fe88b10f1600840288a39146e135c66c838f006e11dc04c84ee80a31df44ae8bf90f16258c5dc8bfd0be205443c780510c2229d4663838d01b901463be895d17f21e2c4b18bb917fa17c43d2878f02a2184453a860f085239d41c68383043a093417d862310d500be3cb8083076600bc07c80510fb2126a07cc45f06260ecc041802f003a00443cd80f90552294c2ce89911436296452a8a4b0efa17c44ae896504e62e745fc89030f16046c4e786ad26c218321d9c02f076604f21e0ced314510ece1d9802f010600443ec830d0db61f042a2879708be294c52c8a4f09ae33946c6870506fa343c52b43b3805e00443cb845f0e5a294c52c8a55149e167426b877b19ca2e0c3858a0d11921002189c02f0279041608283fc85c715b40a88f4284e7168c38587c482ff374c827402f805e1f64041830d056603e43cd817f0666121c22583d104e6117c26b85470f2e0ff400a84230376051428f8277056e463c3fd83b111220b0400384cf164d05fe0178083061a1f640bf82738db60b8c3e0417f805e020c22f82b301f2136c3cd92b9012a1e5c186817f037a09cc1818277856606ec18687d9003a2d5c1ab825b217109ce5528aa91512520453c41bd856622448ad417f89b605fc6728497256905fe6e98aa5134a299c554878d154d03e618687d91cfa3a5a041c02f0106117c3cb80f907fa05fc39d82c12786081a0bfc02f0106117c07c84db0a720b5436d879b07a20984225879707fa0ccc2a3817f1a1e0df434e81eb192e1cbc18c85fd0bfe2344449847d0a4105fe07c844b08be0ccc16a879b07a209843cb83fd058217dc0ba41058582001c2fb816481f31e6c00e8db5005e020c08287970f36117c00e817f0e7603e20bfc01d005e020c082879b02fe193411a92c301b6298a0bfc1050f2e1e6c22f801d01f104163cb86db0f36117c00e8a25147a480c55482ad09b6457c553873b1e1a343c544814506fa4bb45e688da81f34b0c87e8ce481eb17dc13b878281bb204c01b886d2119020e3cd845f0f2e020c00e80dd154a28945548a3d24060ab431640dd803a166c7508a6d208a02f63e4870d015f1c2c41540838f2e0b5415b851f0dfe117c26d802f0f2e00742308151002a4994690402f8022112c3cb852d07f9007607a801d062600bc07a801d0db6199486c8ddb0fb21e5c12e849108be05fc05e8c3b172603743e0808307d2163c05793910e7900be07a801d0db6199486c87d904ba124415c918f06ae32145c9401d8f36007407a8105005e00f407c87d9061a2cf41948c270cc204845fb823d1f2903e622f8797003a03e49f6843b07763a52082c79b020906be0d78bc8820b) (ReplayFast.packedGroup 6 0x2a32093c9e900ad046e5d2883d1c8e30c207fc00d152a26743bd895d12c62e94580883d23ca03fc3ba80f91861045e26e80dc81ff003454a899d005103e617b90111acd03760278945114a1f9c1c985c080531dec4b18b01193a47944ae8ba5107a2ff43aa89e91862015c0a882ad005100e606e8039194225740068ab9019229a415784d5013634dc2a8867a81eb2ddc04d90c70cf500e606e801d0072014602880f50bde1dec4ae8bf9008a030426a875481eb26b453e84d5071e1dec7f3818f12ba158c5d287311fb60642028c00d04722a149f28ac10bde1cc44ae85d080730f7406e801d0b7200e43bd895d17f20114157877b12ba2e9441e8b771fce51b406087710ee600fc0288ff881831dec4ae8ba5107a2fe47f38b4b128a3cdc77285d704ea44ea01cc00d137a08e456082af013617bc3be904f255e25744b1896504c62ddc5808bf50a7a47941c4889b0c4632fc41c880700723e8c06040dd803a28fc06e8a4081c71f8c12e82b905be071438c818b05c2493206fc7e31382097401886a11c9e1bcc38c811f0b6903760068a49131a1dec7e3895d12c62ddc5d28b011c6230c43609143275d035638a84b9189e39aa04cc02f08c101560068a9503962a2c3a58a0f1442407c7068a6280a301444a2401d803a015409e408f8602086202ac01d149e023c00e80550046026c1dd877f12ba2ddc86384b8811f007451940559466293c01181cb077625bc4c8877f05ea0bdc4ae8ba51c32158c4a28a5500a31dfc4ae8bfd16ee026c4c78f3709de16dc0284023801a297a00ec00d0fc600741f082b705aa0ccc04d84d5005e118401182ab13161c541d888911cd6195c264918f07720f3c4988d3b0eca064c0478e4f0196048408b8599117a16ba017c7e304ba0ae416f85488047003428f83fd0666135404d82b707c2108c3f1803b08c20aac4c583b10cae1324011876d0eca096c378809908da042c1e883b900aa19ea011c7e30c521bcc82183250242008c2d7851d1e5e1732011c09b055613544c581510b4e431c2a888d11d162e64587826313ee2c4200ec00d0b721cb400e90e50e2a1ef401190470ef625744b18bf9174a2ff45dc8001005e031c5458a2125e629d441e9089006e0772063c00d208e1dec4b28bf5000225745fe8b771fce031c5138a7b013632f4693838102b1031e00690471fce1ef43bd800112b6258c5dc895d174a2ddc17182bd107a00fc0a8894516be3e5c3f4402f801a1dec4b188b112ba2e945bb8bf9208e28fc51c8a37143206ac7f68e3107720ef432589a702ee10a2011d0e50f7a00ec38a87e30cae13244488e6b1262457469d876d0eca463c1e781770326023c12286a11c9e0ed406581210826045c15085cb0b5e0d0408480950046031c5a88a8b005e2882063c00d157228c4017c15123061df2011c00d14922d4451c401d801a16e4017803d00d6411c3de801d00961dec4ae8bf900462a2c51084ad151d008e0e5877b12ba2fe4885896517ea2ddc3de896f05ee0bd410985630046252c5138a7b106e026c055c11d0c7501ae12e8659191100be00691970f7a00740178a8b14422a3c3a58a950d563fda017c00d232e1ef40178ac7156628ac90281cb1fee1dcc0fb402f801a465c017806b1572026c80f8b51010319ec534406b801a17c47fb8a310ada1dfc4b7895d05ea1e4c028d04f28be098c2eb402f801a132432b87e30d42072c2e492c90ede2ae4518800f04b61e3c2d781210b9a147200ec00d149228fc5218a39199a072c0068a49131a1ef43be945f0af625bc583895d12b60dfc5fc894505f202044ec401182e602a2006c051005e003400e801103b604f200ec00d061a00bc02886db05ce4724a1c400d805e014422f879b0f2e00348488581003a0fcc763801107ee1a845d9842305aa0ff41e883b101be383c26d81990b4e098426685fd0bfe1f3c18c8606803b00bc028800d0b020074035400d8156004416a80c700221e5c707802f1bda07bc2a2845f0f361e5c00e846105560f44130833307fa108c2d38e8b194e05940a388d10bfa224c4f6800d0f75031e055801105aa04f4017805100220fdc0638bb302461b9c3dc8011003a00bc22f87db0f2e383c2d387cf062e0a9c8ba835a818f0ccc04d801d08c20aac017805108be135c3ed879b07a209843cb83fd03d2108c2dc87c11d8e0ba42228af5053e21e443a85f717162fd416080c7076231c440b8197023a0df441b86271296051412481d50405031e18780510ca20d8a055c02f00a21e5c00e86db05ce02ac1fe80d502763c343269215278e05b2055c02f0fb6014406386db05ce117c00e82c70156014436d802f0fb61e6ca2b8ded0bca096c09085dd06ae08f419540c780a200bc36d82e708be1f6c3cd801d0f7a031c51a8a63143a298426b809b0f0a39944ae85450aa6153c5bb8bfd0f8213bc17483810c0a0a1a063c051005e1b6c00e87bd08be1f6c3cd8797018e28ac50c8a211f6e135c04d80dd05d241fc3e040dd8d36205c2fb83c0818f014401786db05ce00743de879701ba1514a2b8ded03de096c063864d0f0625745bb80e3151e481409340e3803a1ef4000845f0f2e038c26b8a75151a4ad407a40e3803a1ef43c1800112b625743cb80e3146e122452040e384c249948af838b14f90376028802f0db60b9c22f87db0157))) (q (q (ReplayFast.packedGroup 6 0x31c09b87ab0a8a03cc09d8a37028e05340c786151cea0e340fc89c8831f03cc0fe860919663da20a6c0f30c1e464c0fe89c8828f003451b80f30f0625745fc895b131a29242aa8055179241143c5870b139e0be209dc6570a264b4c01d90430336381c07fc255001d031e0068a450fc628fc52486290d42072c355871500a228dc02a84b8813f25945fa894b101e20dc411811d013d01565cb84db17924114860822d00d9014626486570ec90076006801d00a2140c063805481c719ec26940c780a2030607183ba813b264c09e405580a204f40068051056e0b54199801d07ee01544b983e10d6a030400684d7013a0f8416a86b5018e36fc4bc80fe813b00341f086b505aa0bdc04e93bf0a32264c23040ff801a0f8435a82d501fe11844c9808c81ff175c7ad4055801a0f8435a8f9900a9031e17a815316f9030633d808d8136146202ac00d07c2101c2594051801a007402a8e3b003a01540289293003a014406080c7055e0232063c01d00a2030402a82af027501560638353001a0154063c01d00a2031c51f82af001a2ae48e98aa50efe3efc4ae814d0c91023604680c0818f007402880c1055e03fa060c00d149228f4522855b1b5d01460288a8b003a2a441a9800d152a28e435a899d0efa25745fc8ba5019220f43d58a6305ee383451090890b76283a028c00d003a0304063814700a226a455c8a7b156a2ac43bd859f1fce25744b18ba501922c0482d90730f8e204c447831b0f8e05d611492ea80a3051c06380510181051e006801d018e03042dc83dd02ea1e0c0a3895d12c626a455c8ab515622e946cb80c90ffa416c839859f16e2252c445831b0317019c84f845282eb0abc0604147811a04ee006878312ba2fe4022896316022ff47ac8acb15821f1c9b587c5258a327424187451eea20aa063c5b9028e04ec060800d15721dec4ae80c914d229544c980c6828f04ec060801d028e0eec11a89930ef625740ba80c9189649cc0e04175801a1dec4ae8a8527ca2b2c11c827927021cc43aa86b70d721cca0a3c13b018200343c1895d17f22ff40108b77011a2a149f28239138609c209dc0c1003a0abc07f8a55001a2ad455c89a907ba16e43bf895d174a03243fe905b14d2264c513812b8efe258c6cb895d16ee256c26a892f0dae3b5407e40ff818203fc046802281ff1dfc4ae8925011a003400e8acb047204ac56391970da9030600e8a45147e1dec4ae895b174a2494666800d131a29240958a43125e0884058c79f1469007606080b10582007419982d5056e00342f783e1089614e426a8fc71ea20b4a060c0c1077602c4071c2d5232e065a060c01d01620ccc0608517001a112c1d883e105aa108c60e40c181620ccc00e82b705aa112c06082c10bde038c00683e10896156c04d8175206a0bbc25940e385aa098406ec3d104fa19ea060c2d501820356246846081830adc0a8800d07c2112c2ad82b7018207a428f8e1912e636fc46a88750c26156c845828309ce3312060c4b90cee0352058c00d016228e454a877b12ba0324531813b001a02c402aca39152a1dec4ae80c914c61e7c02a40b181621efc058801d01ba0eec157800d1492263451e8a370ab60e3c3bd818f0b2225744b189650ee2290c5bb8ba5126a2c04481818b09e61eb4360838501de0be46188ea121ca2902046c77f12ba2ddc5fe8ba5107a02345fc8021018102363b9808c81bb003406e80e314722a5411a8e0d14c6032467e40e3803a0374157800d147a409c52440dd816200745448a8b07ba1cb40068a9514721dfc4ae8ba51c92352c4ce883d129621a44078327128a0324531896316022ee47068a2125e63e5c12681a91fb603740028185195230c2058c00d003a1cb407180b113522ae48e9877f12ba2e9484287ad1c321ea417a86810af63442060c77f12ba51b406040b1803a038c3bf895d16ee2e945fe80b101fe20f489a808d8ee217d404640ff81620074071800d0efe256c4ae91f1047213dc4fd875511ca24bc1b68606811b17cc01f808c81630074071872d001a1dfc4ae8b77178e1dd43b989651206256c0a391f1155e1f2449780b081c728f43bf8057801a356c52440398fc60c744e0803104ba0ae464085c305be0fac5b9401d80720adc00e82c10bde0ccc16a80570762145c07180ff09aa510a07fc2c1001a1cb42dc842307c213542f78731205605cc44b89bf115a246c2b1890d0d822d84594814b01fd038e2f7833301c61dd4136826f170d038e2f783330eea04f40c8898b1a262e1c23086a103d205140714057803a00e4160833305aa0adc02b819909aa17bc44b890d11ca246c16a82a90bde0aac2308671138200c412e86a10de6183c70f915483330b04006826b04de09b413187750bde0ccc1f08b870332175c3608fff0a810666006877504de0f842b284ed11aa25cc3fe41978556118202bc039003a015c199419181360cca02bc2d500ae0ada0c5c563122105fe17a8153135505ce17b8565013a149a02bc00d09aa0b042f783e108463f1c0a3891b193a1fa402b8f77112e25cc486883d0ffa2d2c4a240578bde108c13189e90a42015c1c481511b9232f20b2c9f319f243e411489e8828f2fe45bb8ba528da239441e87fd0f2104ee706823481ff013c4a288cf0fce12d41c183bf07cd00e601c8a39003a35641a98a8b01fe) (ReplayFast.packedGroup 6 0x27a43fc899b1c7e22fc65f842706e503be02680210b72007427080ef0396374c3c18a0f12ba26245968a2a81df072c0108a41148628647b6877d23661f14092895d02fa05ec5fc8ba5124a25543d58b110f8e0b3460c404d801a008456085ef146229243c1863f12ba258c5fc8bfd160232748f280ef009a2b2c09c882b16e101360068a4914622b048de8b5b08ae1a04396804d0f3e29ca026c00d137a01347a28aee81df00345608c9d137a49dc7308688810f144c32b84c9027606647f28215041e1db4821812110110136176898680430084026801d010e06440ce81bb09721cb42708f25001a1cb492a8d630efa06c42af895d0ac22fe45d280c92216416c5eb804f117e1e6407741bb810e12e400e84e1009a00840c8819d0b7206ec0d8c00d0e5a49543be895d17f203248858b2d01dd067604384b9001a0674026802103221e0c4ae8ba520b6258c6cb8bf9010e1cb400e84e124aa4dd470c910b1c92157c02788bf03622acc152820c83631e0c5eb895d174a392482d896317720a543cc81511f2e4c3a0cec191010e008402685b9097200343c1895d174a416c5fc872d003a138492a926f1c32442c17b8e29196611546ca87291f01064601080870efa25745fc89250972003455c872d158e48747c58a031a5a42fc112847f1afe2232077c23b14d9021e043802101020132057c6bb0aaa04da040c78312ba03248b18080810f0644010872d22c6013409a80818b4e01060438bc8806b25740648080804300840dd8021006a01340209197003a13843bf899112ba2e940cb80af1a96063a057c0af232e294a020c00d00820082057c0af01de039e3bf895d019206c2057c0ef232e06743c1895d174a19ec9ca4021806a0134010800d144e2ae421f80808043039c01a804d003a13843bf895d17f22e945fe80af032e00840c78d4b211228920c7c77f12ba2e943d587a9107a38a45f18cb7045a27f2057c00d01ce3a8401a91f10f8a27ec3e4800d097202bc56340e7806a013407380350cf631ea073c01d0ae2138409d878312ba2e9407381970f521e0c4ae8ba5107a2fe45fe80210b72063c4b78e29071a12e439441978972072a0c7c78312ba2cb428340e7801a1e0c4ae8bf917fa00844b28bf512c62ee42b8813b146246f454290f3032e195473a80e707323d6c4b887ef071a07e440740e79cea07ec073818e832f025c3ff8037199100d601a81970377465c52a4197832e1dfa0d5c7172089065e0cb804d12ba032401a81b1035609748cb8659208a2f243e18a5303732594481895d174a38842a586a1094906ae2dc895d12b62ff45fc801d09c2008459681aa836329bc4c98a5a835718a40d4c4db0b4e41145af89fb00d9067632c86a103961c547964197806a06460068bc9062e32d452f414792b6136c2d38da5140903be0068041a32e297a01ac04d003a00d4020800d156a2ae44d486290f0604dc4ae895b0a8a152c2aa8557174a2a943d5813b05ea29ec075c0531289010600e800d1572072c3c1895d174a256c463868113520104552859d09b60672020c00d1572072c34086a1156a18a40cc805514f500d6026801d01d600d431484e10f0604dc4ae895b0a8a152c5fc90bb165a00145128a2d0c5204ec0a34005826e155c3c1895d17f242ec2aa8ba5107a203c44f881310da21344b18bb9000900d600680eb009a28c48de863f0f0611043b887730be217d42f9895d06fa07dc4638971008200d4077404188aa11240c84035801a1e0c4ad8963177228c400e880b03f205dc0d8803500822abc5ce8317054e297a020c00d159618a40208055150903be00680ef137a2ba20c2c6c10f0625745d28e470d7e204c436880f113e21344b18bb917f20012075c6a1009a18a400e84e10f0625744b1895b17f22e945fe8bb9004203ac72386ab0d821afc0648813101e2134436888f113e00140c28a250b3a2f745ce4185945a06640cb400582a23e5c12681a9030a00142fa8e75072618420cbc629028f015450f40eb801a1e0c4ae8bf917fa00848de814701d63a84557859d035d03ae0068a3115961e0c4b18bb912ba231c5fc895b0d4218a40cb8199150a03ac0c786af00a903ae4b28bf512ba2ff404b828701d618ea0ccc7e30cae04ec2648fef1fc9065e22b844d0c221dc40c8c5a70a5d063e0068acb17f22bbc40985f110da1844846837d006a010401b8a848083195c2648040828f00348de8acb0f0625745fc8bfd0042231c22c81471d422abc53982fb0b3a33943ba89fb10ba167413986851151051e006818f08b2151427085b902762a14879856f028e23cc1008726831f03c40798286828f16342b7404d809a28ca063c4c1011f048c047409f806e027a026d197001a00742708a49131a28fc0638a190066013433d8db4809b007451f8a19001a1384524898d00661ad43be895d174a1eac5fc8d630b7205342f985f501e640b40c7804d028d063e006877d205a16e45248d6301e6258c6cb898d19663b5430340339ac61ad43be895d174a1eac07991630e6a00cc2aa82f9028f1df44b18bb91b2e25745fc81fd049218543a081b107ca2c82029c05300a9031e8cb800d0f0625745d28a49018e28f46da81471c4219ea0a3c00d09a22922063c00d14321e0c4b188b1177225745d28bf912b6291451f898d149218a400e84e10b72)) (q (ReplayFast.packedGroup 6 0x171c014867a81c70974332878312ba258c0648b0114d6299c65480d714da00a425c40d7a1f20f6c67c40c796e6458201cc5130071026628984c901ae4b4c87b81230076148c24c8e4f13a20c32005c00500c616e416a82b703b6108c00e84e1001607a41fe817f165a250404c83f71c1e265c8168739213e1fa4433824f033e038a04cc00505aa108c03182b703b60ff40f4817f0a3e031c2d384db208a27ec003870b01320a9c2308151095a26ac7d0890d05ee098c44983cb1151031e03187e3003a138400282d5084616e415b81db07fa2cb448d81e90ae2031c09d84b2854f0014246413b8fc60b540ed82ef013226ac2cc815121ee1184070d4a10279031e1fe82c105b2386c09d83b080171e7c00281db056e0b5400583f708460f44130840712e640b425c84db179222647d489e080171a04002806305aa0adc00e87e3001612e42d3809907a2031c230808702a204f41d886290e5a0c7401b81a9054e213c63240c78e2a1f8c12e865925121db40638e4e81330b543e4813d01c20262005c005056e0b54160800b0366076c2f7842304c203241778ceb123626ac4b991e5193a052c44c84dd15b1002e00282b705821a040ed86c10d7e12e43cf800a861b1f8c28990f70992035c9698de102461c6401d85b10735002e2d385ef03b6108c1e8800b0f8a155c5e4870f139d002e16a81db08460f4427a8261001625cc4b6814b11321bf426f85d886031e7c1fe42fb907a352c724894a81ab1f24a52813c80c7001429c844b05aa0adc0ed806305f60f443cf83fd060225cc6df84ad01a90c060ed82d50f3e0ff4211834485f7123475040638582018c173c79f000e339433d400d801a19f2171c00d1e010b86006932085a7003463342c3801a3f8215ec00d10850ab6006901c854b00347ac42a1801a509214fc00d27c908e60068238853b00346a44297801a4dda14ac00d26d50a1e0068dce85070034959427f801a36b213ec00d269109e6006914a84ef003471d4275801a2212138c00d182509be00691f084db003491a426b801a48e211ec00d24ed08ee00685d0845b0034281421d801a375210cc00d2531085600692548427003429e420f801a49e2106c00d1e29080e00686ee83f700344de41f7801a2b1a0eec00d07e9076e00683e08383003452441bb801a2a520dcc00d159506c60068ac0831f00345574153801a2a12099c00d0629046e0068ab8822f003437440ef801a28c206fc00d14e5018e00685ef05aa0f841e880c91236479464e899b001a0f8416a83d105de108c03180b10f5626ac4b981531b7e0e1a058c6c10585018e17782610ac2025c81a40058efa00144ae40359382459c0774005801a001455c8a3f019200d42d3802115621f143878711086900d60028a3f001a2ae401a877c809b04ec3e240298b3a06e2002c04d00c600143c1895d17f200840144005800a018c010878312ba2fe4022896316022fbc0268081947a17bc5fc8ba503463ec46fa829a80c701340028021003a138452089ad154e47b43bf895d12b62fbc5d28df51a9620f44fd83390eea1dfc4ae8bfd17de37d45d2883d1a962514676814b04fe136c3b889fb12ca240c08b818f0f4e128a026c00d000a00845248ac1001a1e0c4b18b01193a25745578d2f158e013426d84b8809b1d5400689bd13d2018a002c00d00420074002804d016236b4040878312ba2fe4014c0450bde037c07c87750051037e3c1895d174a20f44b18b010535020627085b90f0625745fc8045174a20f44b18d97033e2af435a8d630f5603cc040814d19661d041278fdb10cd02060408abc816304cc0588005009a00843be895d17f2011425c85ef0efa25744b18b0123ca046c3be895b172e037c69941a38d821eac0fe860e833b1df44b18b0112ba06140ccc2f3231106165d28179971e0a6a099c0b10972013401080b1000a1a04396878312b6037c02a8a7c816301340e580211ba616e400e84e1016204dc3c1895d12c62fe45d28b01008a2c9c8c987ab03fa38a48f2811b0f0d02c60268021003a13844d68a4115761dfc4ae85b91659013600680211492001400e800d033e2b042f7878312c62c0464e804d12ba26f40588acb1eb230b42d287c4816300343408ac10bde1e0c4ad89631602479464e8b9712ba2ff45fc819f0e5a02c42b880ef18561fe44c08933064e14ec099814b0732184422b91330d8d03be289803125a61c62058c00d0b4e411426d86f300623752026c00d15821e0c4b18b0112ba26f493b8ac70d121f1422d88b923ca26041938925208a05e44f440058042013407780b10f062574002800d01921e7c99040058042001400e41398fc61c643b28767098203fa002c78312ba258c5fc8045000a17bc58091e512ba2fe402289631602046c25c40058e5a03242708a2914d619ec0c28004816303bc09c80b082f74dc40304139801a01340108a4124ce36b40778681003a28643be895b12c62c048f28c9d116225745fc872d0b7204e45ad837d02f628dc0c8c3c5120905ee3f18a19172e2634289803b28120ee471f89f90ae204ee2cc90f682731df44ad89631602479464e895d17f240cc5cb88b10e5a16e40a48139146e0f146f281a3142504e63f18b01193a421c5d2898d027223940928c310c160bcc3d5413989b613742b88cbf21ee278460541258eea) (q (ReplayFast.packedGroup 6 0x19e00580fb02a61934011802f10c203bc0bb819308523c7c0a283a51632028c027c0270125011e02380e9001605cc2dc860316ee2e9449280c906262f1c3fe8a6d245a02d4476877f009e1fdc07e8965114a20ec033870d17ea04743e38a4b044a00bc50e8cbd034e02f2074c047001603243bf8a4b12c62ee407d8a610fc619340178a1d10c205dc0c98f1f06fa178421480e9048a05142508f6316321db435081230de616d20b9c64d15be1b24478821e802b19ec00a40bd963a0e542fe8698813b288454781af0ef9005604e8029001602f40ed842305aa0b0419983d104c2032446f891b061a0ec426a83c5218205cc19a83fd002a001c2fb8639093a225c11181d511a2266c62c894a866b0ccc0ed82d50192237c005830d07620b0497185990fc62094177826103063e942a285e7023204840d384e300ad0c3e3f1866504ba0b7c02b430d83b60bbc160832f07fa135423a40bd813a00a4187800b017a07040d881bb02a608e406f82d30f0625744b1895b16ee2ff44588b01172e426c7ba81912182037c0fd941d061a266c0778f45129502f62dc872d0efe25744b188b1160202f44c68a39148228d46668a37283a15ec1e28fc713361fe4a2088cf096a0f9c1c08cbe817b1dfc25c80bc861f0274014800b061e07040d8823901be0cbc0fb85f70ea50cbe3f1866309921b2402b8687024216bc12d832e861f1f8c00586630992011c5bb8ba5061e263451c8a41146a3334718941d01fa07bc1bc85cd1486015c09085af0bd10c3e06487e30efe292c19a90fd061e1f1c048825d13820ae418b8296866b1f8c33184c90d92015c31081210b5e0c94958832f8b9a17a2187c95d12c603245808a6b143a0f5c536430d8d921f8c332825d224a015c37981210f8e0c5c01182b906b906460d88153047a30040fb409d8052002c278867b013a0f440ed82d505820ec406483c5123627cc09cc4b907f90276005802909e202740d882d30f06258c58089f301c312e40fb409d8052002c27885b90e5a02743bf8963116219ec0708a41146a28dc50c941d1f8e0642070c4f10b721cb433d877f12ba258c0648bb9116229ac5308a1d1f8e0dc204ec029001613c404e84b90efe19ec51980bd92ba258c0648b0114d6298487e8c0114d9027612e8665012215c427882b9011a048c1a1408d8fc61b648c7835c80af1b2409c4029861a00a405e833309ae112c2ce81db05aa015c005808d02760ff400a80e119ca506c131870b0e1a1082046c029017a0ccc186844b00ae027404640e189ae16740ed83fd002a339428a868d2835023626b859d03b6152c16a86290e5a0f4427a8f5112da1f145028683011902f6014830d0016015c225859d01c23a8409d83fd017a3392186c02903b6112c18683330ab60b540058057061e04ec00a8dc319c10c3e19984b9002a0274046c2d5011a076a186c02900ae0c3475084b2861b002c070c0fb01c100a60148a3d031e0c3c1868a89067e4a1c4ae430d8052002c02b830f061a04ec55489a5031e28f4314872d01f629e43bf895d12b62e94723805391da014c6e690b712890c360c78a3d061a2a24193c55109ae34e2187c029031e28f43bf895d019219ec533430d801603eca508a52805300a42ce800b00ae19343bf895b172e1f143798e230b6500a6014800b00ae0c3432680db03750c360148057061a3a8433d80de861b002c07d82e7a942008a014c0570c521cb4014806d0efd00a633d802880db152c4b2890317de16743e289fb070a0004036836f06d100a60058057005204ec750877f1b6a265453692fd06dd04ee56f89591ecd00a6014877f0276356c706413b8efe04ec6ad8a3882772574064831480530974005805701f652843bf800b0c9a00a433d80e38efe04ec519405780ae3a84071830c84d714e43e240e380ae3a840718a670f06258c580879f061d038e02b8ea10efe258c58080e304d606c465480d78f3e035a071c0e300ae3a841938a8d14c628843c1896316020f5c3cf8a8e80af038c02b833308960b9c22581db0ab60b547c483d0864f356c3bf431383760324531405781c6015c1648e0d0efe25744b1895b16ee2e945808bc706262a9c51e818f27e61ff42bd892f0f3e19fc55488ed103a1d0c40791cd0c450c4e07180571c1a1dfc3cf8d5b02a1015e07183130efe0c54193805714710c9e3bf895b172e09840b881b104de06ec7eb87c50c5644d218aca631ab6037a189ca3d031e05c453340e381c6002c16a81071d420c361e882e70895041e160844b020e1e7c69783fc820f097433282c10896076c1e880c911fa34bc65b83fd0de61b243b484a11b6612e2071c0e31d420a9c083879f02a1041e0718ea10efe0a9c4ad8b97061a0c4c553810714f10c4e153879f06263db465b43138efe256c4b18b01062626b48f6836f15750c4e46183d7136229fc1e285a113f10c3600580e31d421dfc4b18b010756198c635830d061f2a9c55483d714490c360718ea10efe0a9c0bf867a854f4bf41978a6a81af035c0fb41af87b2258a0bfc59d0a9606ba0a8c1b104de386c0fb40e38016199412e80e3038228f465b877f005212e47b640e384ba002c33280e3036209bc3bf89631162386c3e281f70de61b2463587691b0a0df4250815305a60f9a09dc33512b9038e12e800b0cca038c3cf877f27f6) (ReplayFast.packedGroup 6 0x22744b980491b7e21d465f814b0c260a1404b80b080f300541548057131a28f452085a100f228fc3de825d0cca020401e8a37039a0f143bd817712c6256c5808b970c6a27ec50a4081802a015c5208079147e1ef43328a3d01020eac6358d2f06cd020651e81c1204e0d4a03cc1c1131a1dec4ae896317de2c040404057855e0052023caa714f22aa433f82d080872574064831514cd01060c2802d85e600b2017cba520ce0a6a013c54b1511005606882c9004e005409e802989b61dfc2d3895b16be0102013c0470016009c01480cd01a21f8c02b8325024201e4017864d10c2064c1a48f631632010c04787490c8503360058029004e011c3f18057024200bc068813b064a01e432691c522560bfc12d8061019a08dc0c9813f0e923dea068c0290016009c00a81730019015e3269043230234ec9c38183001e0f4c24c917d0bc617ac3b281010dd5011e013800b13fe005401487e3008e048402b80d10ba60c8417f868a81a3002c0148015004e011c02b813d001600a400a8027008e015c06882c700464fc4090807700f21f8c4ff864d01a6160c0b386a112de0ba41af83590eba04543e6416781f619342a68f6307aa0b72069c6eb02f503460058029002a009c0238057027a1dfc011895d174a00a401387e3002a411437992890d424e5202bc12100f21f8c07d89ff0c9a00bc430813b001a064c89580d11e3e1d2493d8642808f00a43f1800b004e27fc3268057008e034c17f80d10dd6160c09183af035e003c3ae93410f99034e005802700520054326809d80ae0032023c00b004e03ec014801520861f8c4ff864d2942097431e92890eda160c09186a10982003c291808f031a3ebca2883750772141404a80470462008a023c95b172e38fa013c047004e005404e833305aa026c02cc79f00b1027600a8047004e00a400584f107620b0432d830080b3076c86388d1161e135c160842307fa07a400385f71986225c34982f505ee098c1e54053920a00dc0be90550c6d011e01380150052002c02381c1148202f451b809d01a5011e01380150052069c02380e90016174c0294047802a069c074802700b21dfc4ae8047250e2a3202cc015034e03a4013802900160164029c2c90e5a1dfc4ae896312b62e945808b971c8e00043cf816714fa014c55d416796fe0f5c2d3862e80b31f8c048879f04ba059c2c18123242601620b3c0910dd601840b381c880b3097433280910fc6003c31e84c11caa1f32023c79f0efe25745bb8059008d06be1af835b063a0b1a0d3c0290fc6009c00a800b0992198c27881a70362169c0d786c913820444379878312ba256c5bb906d07724d6c1be8212835f002c27881bb09ae06c40fd81f7035e03bc8af87830b2e258c1e483c7046506be3f180911382097417f86eb02460d7c15c8022834f00a400584f1004e00540d781a7013b00a400585d30fc60b2404e877f12ba2e947cc86a102221e7c83b409d89e21f8c04e85a70d92353408841af89e2034c0d3c3271519034e331805709e20f743f180470efe25745d28f990d421d3c82240478592383404e4027804e0f440ed82d50192237c16080150052034c1e881db05aa0bbc130800b09e24e641994027802a00a4013898d0382290451a8047019e28e20b6c2f105e63442067c5510af61dfc5e48fc712ba19745d140479482002c27880bd146d009e0238029002a002c0b681710362033c0d381710376135c2d3907f04c206bc17582ed024206c448f81bb03f6434401386810d92026c22180ef255e1e0c2a7895d12b625145fe88c7172e22dc69389ed167210920d7c6630376009c364912f1c69069e278817101d105b606f816d064e298a0b6c00b09e2024a023c04707a2002c014801505aa05b41d881db0192237c25e82c082db076c17782610582198c27883330aa2015c1fe81e9000e04142fb852a81471df409b8d6712c60bcc580941d0d1d011e00a804701462904a0c8a368147028c074c1b1019f054c05ed0e10979028e0b8809394d6506453040478052002c2788663002a015c3c3802789b6009c130817103f606c40dd823d03ee169c04d85f722ee1a6c44c87cf07920bb417588eb08d2273a013d0fd2089005633d804705aa076c01483d104c20bbc00a85450ae23e9419940158052009c2d780a3002a011c16a8029004e04f400580bd0b5e19343f181730126048419288610bce064c78f8349074a13e49548b18817b076c1e882ef04c203ec199910301f61c1a051c7e30de9009e023800b002a193401480a3004e15dc37590e8804f0054821804700161934014813d1a76003c005864d098216b409e8645234a3dc432181930a860f4c0138e9902da2c62051d0430c9a460409e40478cf6011a033c18d25e9011e00a8029008e28d4005864d0fc605cc521877f12ba258c4ad8b77174a2ee4519802f1432019c07d8a3710c205dc0c985e108523c7c1228145074a305c58c80a30d86190a033c1c106f2263451c8ccd0af624bc71880fd139e3d3a023c015005216e40058173008e07ec06f81f700ce06ec11c80cf02a602f404d826119ce25744b28e6517fa501c5fa8e411a4e0562067c7e30c9a13244488c75001e04842d785e90aee17343758fee817b0b9c07740938ae21f8c4ff863d02461b6407d863d0c9a27ac00780cf0a864ed47b8898506ed))))) (q (q (q (ReplayFast.packedGroup 6 0xb0421181db04c24284816822112e63ddc2fc85fb0a4100a6002801507ee0b040148057008501660028043002a0fdc1608057a7fa19ea021c01507ee0b0437d822d05aa076c26983d1033e02c406483b112360f145f390a1205a040a014c005089600a400a83f70c660ff43cf84d2805300142258063003e312409e402180b219ea00fc005002a0fdc16086fb04d5001600f81c1055e007c0118015003e001410781b9205a015c0e04005800a008400f943f0045007e00f83bb0f7a465c002401f803e00140108015008616e4014898d148a28643bf895d12c62ddc5d28d971772024451b80fb0ca228e4718812b1fb2242430040918efe25945fa8963177225745d280b3006e025c66487ad01da03c431d40298122007c00a8135005103465e484db0b4e0c1a048c005008616e400f867b0121025e816807912960342048c0910efe25945fa800112ba2e9400a813518f62874530905b205a01e4068894b05ee025c3d680ed0c7503464b18bb90952266c3e3909f03e1024600a8c7b026a28743c1895d174a416c4ca802107ba03ec84b8fe70255007e00f8005004250fc519401f803e05c4014401f800a067c01080dd008650fc00f80e30efe25745d2905b12c6365c4c88015149a039c706809109720342073c5b909c21e7c8e58a59026e25bc37b86a71c51007e0028043004250fc06e819f0b720f7407d89910efe25744b28ba517ea416c0718e0d012241cc3fe8837003e047497040dd800a005407340d190d2093c8e590cf14b102ce35e82490f5607f473a40798d7612ac05981368087010c01180150086063c00281b917ae09bc5f189fb05ca077a021c043077601e47d887bd05ca001203cc2af0087005400280210efe25744b18bef174a365c021898d147a29147d88df513f6356c51c80fb146e012435e87ab03f23402021c0050086294c3bf800112ba2e9401080d701f601e482d8bd712ca240c96b8a4d13f62792021c0150efe257406480431556299c81680578cf6001400a84848087001400a80210efe257406480d10002258c4588d97174a05fc02180dd00ae27ec65784af1b3d03765408a2d23d600dc3e489fb203220aa021c0fb0cf6010a06bcd5b149d03464c991a51a16299a02bd05b1c9201265eb899b20d2252a002c00500ae0122002c057000a0054107400580ae0014024c01503720704157877d205a0b244b18b0101ae06c2002c05703820abc00a81b903621df406f819f12c6365c00280490b720a94a0e902d01ea1fa40a98867119202c406881bb0d2e12c2047c77b12c62c0414a85090f89015e047938501ba015c0018a430f3e012406e801504fe015c0478a350f7a26340cf80f5146e02c41a9877b1f8e25745d2822081eb1deca0e812e81bb0abc04740d1a5de093c39f408f81a2169c3e2805701a2023c16487010e0610d2068c67b011d033637d888b063608a4975818a818f2ccc49c4091a0b641cc3fe894a811f001402b8049002a023c4c68a41146a1df47da8b710e6a25744b187c506322e9458085ab1666088451c85711c4a28dc3378be6811f015c02485b9011e05c4535408f8efa25744b18ba517fa03246cb8b0120b614fc81686fb16e220ac84f82290c6218dc3b983c501f2114a02bc015157a291404782350f0628b402b896305922c041eb8fc71586024425c408f802a29141578015148a1dfc4ae80c914de023c07a8e0c8163144c0ae408f802a1dfc4b18b01148a25740648005157a3f1c0478091886a1c44822408f802a29bc55e80490ae238948f089f30f3e2b0a024c049002a02060dc81b104de22ca03cc01514b5012600a923f002a01e43de8ea100921dfc4ae8963174a365c5dc8b0120b64944000808f1e962a9c51287c50b562ccc44d882b01f20202047c015168a1d1c8f6841a8103427c11485e10315012600a804918f501e6157819f002a01e40b8877f12ba258c5d28d971602416c928800101023d2c55387c5007216ac1ee882b0452062c318877301f1020600a8171168a47b420d8a6a80f300545558ca102e205fc717406f8972323202bca6f087e28b2024c01523d6106a01cd25112c62c043e291ed23d6367c0ba812e803b0ac40244015802a0eec00e91970ad600e4024c2ab05a900e600a801d0776465c3de401d802a0eec154804900ae0b54155846104ba1f8c00e830f0122199412987e30dd60a5c091918f08320d7a00ec04900ae0b5400a82c103b60adc2f7801d076200e41fe82d90cb6246c33d80c9059500e616a81db007203240d9403991be12f425c401d803a0b5400a87e30556118412e842303b60eec154803500622704289867100720ff4165826105de01bc1f585450ae2170c26d85a7062e0a02037c01505521f8c1dd825d05be031a02bc049002a0eec154805714821ef412e87e300de0c3c048866506ce01e487c831706ba0d5c14b81230266270498c406f802a01243f187bd00ae290400e8a3f24ce1dec4b188b1160232748f2806f0b32169c2b890f709721d5a037c5b9002a1cb470d8a43006a28dc1e2806e80f30c742944049802a01e416a844b0a720aac230810705aa005415584610582108c0ed83bb003a0adc02483c5196e311c3888081174a0bec4cd4081923630a43e481770495012615b84e10846076c06e85ef04c20324177891f11fa1f2462389e10cce) (ReplayFast.packedGroup 6 0x15146b3816d026d04be0028403056614342388495231e477c29140d3800a100c15985c50cc600ec069805d06163c749be839f231e0f3420640d3800a171401d866308061f8c3758e8102221a1c1d48255081a31ac477409d800a00bc82286f301a6048c18580a70b061edc28283a5022a1ed404e40d3800a1f8c375812f075a45bc0698061022a096c0f2800c825f001437593650c4e05ac7f280610a0a131c03884710866003207fc0050fc60acc2018e7d0dd63a041d6857f26ca141423880710856189c8c7828f06b20d5c09080fe824b1dfc4ae895b17de2ddc5cb8bc9208a1f0c0968125000a171405c84db26e64b7c5d68020825b294c4c88020824b00143bf904517921f0c4ae88c7056639f47408445075a040428885451ace0b3c299800109021972080c005056639f43758d84802f040c0804015805e01343be895d12b62e9400b8015024a293c2c581c3125e12e426a857b14b2011c1bc870d01f9049600287e30ae212e400d86eb02164d940b183ad1ce22c8c8b7825b042e078409284c1001e16bc6de41258fc62f7c3ad85e28217006c08386eb0216045600283ad074a186c04c410b800a15c431385051b2601c4263843103a5006e002857102460c2c05381090a0a1edc00d41079e360012023c7c7139e0de452c4015802e4be452b87050029005e002802f008e1f8c20180f102061bac74081010ae614342cc85ad0b5e1f148c7800f0de609540f180170485040e00287e305660174091857726fa1b648c74101800a171401d84b90cc6100c3f186eb1d021a1c088857307520954085847109261caa078c00508060acc73e85710dd63a041d6936501db11c41888504808f001401780e70b8a02e43be84b901da356c02340b98cc6101401d83a3000a00ec33182b322de3a0478e839f01720d42076ca89256a32da073c005056639f43758e81075a15e41b540dd85e2251468880cd8cba0b6a05ec9910e6a296a056c0050566016c18592752496097a010c01d0041014e7648004809b0074017877d12ba2ddc5d2805314c615ec02686d110664322026c77d00a6298c4ae8ba516ee38c42bd831512c62c046cb899514d601345378b71011e252c066404d800a298c4ae8ba516ee38c418a8a6712b62e5c4b18b0114d617140268a1d03de0f5c2e68a6d065e22bc2cc8a4b08061432029ca6b1f8e258c58088b117720a9c02993fd012613c453740538b7229ac11f8a61078a014c53786fb16e20f6c31b4053800a29ac39685c500a6287204cc0712505023e37d8fac809b0074002895d174a265417c87ab12c62c0453586030e5a171468883d7143900be0178023005e046c0d885ef01be07ec02681bb04721e0c4ae896312b62fe44728b970117380c2f78b0123ca51aca0e816504360492026c005005e046c0d885ef01be1e0c4ae895b118e010c02680e909b6169c5e490450a26239411e82a502ae07b43f1854501310136017811b03621e0c4ad85ef12c62c048f2804301be50744c081fb009a0a94599808f1c061fba026c5710f06258c58087e3097208f402681908087037c0d8941d172e046c0fd81510972136c71f8e0313d100be017804314a9018e2cc850c808700bc52b802f00861e0c4ae8bf9008a06745254043805e295c02185b9005e1e0c4ae8bf9210e01140318a4a80b30014289808a808700bc0218a4a805f00bc5588a6913520164545877f019e13544ae8ba50386507407e837901d901660178a69015a001455880bd14f6037428985a7056639f44d487830f8a016437991fb0b3e393c3f1840317be3f9404c40dd803a169c4d48aa50a961dfc5f78368815b00bc5348ab101ba1dfc4ae8ba5283a3f1c3fc88f7015a03c40738ab481f3144c0ab40f1800603b625c8ab2815b0c5c25c80ac81cf00142dc84e10566065c9be81370f561114179856681bb2a9465b84b923f500be06e802f01ce00144d682b30f0625744ad87351a3206a2073c00505661e0c4ae8d1913a500be3c1895d17f2011406e878312ba2e945fc85ef0346258c580802f210e067403140e395124fcc0964063832e018a06ec005056629ac2f7877d12ba258c68c8b0114da32748f284350971035600287e303960afc12e8661038e4c9c04b40c9803a43240da90c6818318ec2748008815b43e4559401389ae154470180128137001420187e305660b7c04bc6a103961c643b540638f0625745fc85ef174a068c4ad81370f5630d41798e290712251486b80ac80b31cd40028059033a055c55a4059800a055c55e40438f0625745fc804514aa1e0c4ae8ba5171e258c5808a53005e295a014c01d154a00862a583b6803f05fc533401d84d2001200ac4b914b1002e55486a51555001600280150182002a00ac0050582007400a83f705aa016419984d5003e0ec49fe84b31f8e1bec13088110bf217ec8508606803f001416a801d00b20ccc04d801507ee007c30183dd005200841e8402985823f1c37d842303b609847e085630f8e08844f08973113a23547bb91bb1979007e002801504590076002800b003e14e400e80d508c1002e0059045000a018c00a83f0801700a4005867b002a00140214063800a002c01480150087082c2694029802a00141fb82d500520ccc02183d100c6265c1804063800a0b5400a83f700520ccc02184b280af15cc36981808087)) (q (ReplayFast.packedGroup 6 0x196412e8f2d08ba1da47628f4c820300141598e7d0e2a1f8c20190d325922f7c8cd81e700c201c4219869e80db01b454440278aa2009a071cc4b003a1ea43d580f314de29845318a6920e601461c781548093000c08080fb01c6012435080510efe25745d287a9025700042a881088203040407180490d4201443c1895d17f2442c08bc15114b504060288049022e038c3508783026e25742a88bf9221604bc08440e38092014400180e3097204ac00281170286194413c81a51d0200ec9d2835081c70124028800301f612e408b404980a2000c08080490efe25745bb8ba50002038c08484d70aa23864275837d273d04260848a6281c70124071812b80a203a63bf800112ba2e940a540e3800a000c1598135000a000c028810100921dfc4ae8ba512b60acc0008b7707ba072c70c926f01e6465c07482f101c616e40ae82f101e61dfc4ae89250256058637b8d2d217e0b3418f412b951e04ac515415d956a2a4491184ff1c06175a024c101001a040400180fb039601440ae80490a2615c427e837d09fe1b7c52c415d800a000c07d82b321a605748cd8071073a10dc1a8415d800a1d3403a842d074e12dc2bc847082a31cd4525414f97de008453387351555040625c810100a202f63c180bd1495052e525813f94b604ee8168221149d01263c1895d174a296c99b81370f5603cc5258783000225745d2905d214201245294101800a000c159812f000212e408081358ca205849cf410180a21dfc34080030c520404104412f800a000c8cb803b0566014407d87830972007c289812f21a601648cd8fe50afe01c427d830924620f3c20585db0bba0942097c0050a2603ec15990d300b2466c03884fb079e103a00fcbef003e000439a80211555042639a8a9081c709b462190a10c66038a080c0cb026e154439a8a6281971cd4625407ba1f6001203bc07b00ee148a05bc0030e5a18a4340877f12b606a425c40698b9a16bc2ae4051800a000c05b81010fc6021c264877f12ba2e940288143007616fc06586a10f52151488a80050cae43ec8e2806102461f8c04387070db2410c007825500d1032e002865721f64714030916f1e3a048c3f1811121d23d8c3798163051a032c08490450b99014600180b702021f8c043877f12ba2e940288001039638644b7854501e60ba4087803b025e0bc409987070aa215540d58a8e8267195c82190e91c0e083412a825b00c2003c23693a4825f00745318a6d143a29a42bd8b07029e0be2087c005006213948fc40518fc6021c38a84b900a21a8488a87a8810f001404380731381040606e800281e308ac00240e9800a29b468c8a68816f000c05b80e10efe035e06b8a5281c3001420291970076066c1a840b7800a000c07d80dd0efe25940008a4b1206258c5dc895d174a1cb43148a5314aa4b5c5c792f91a96419c4fd925f12961c2c601884910d22964126810f016e3b8c50d40dd837a0012067c5451c3102063c18ba724dd016e08080b8809b0bcc3d7402f803a29a40d182f88007000c026802f03624ff40dc402f8006008c00181b1009a1cb4017805b0102034c07440818376063c4ed836480b7000c017805b01fe008a02dc0030046000c026818f0b3a00bc08084db0f0a1e2410e404d8006037c0d8804d054a06e402d878316e2258c4ad8319160208e45af899b166622e4070878312ba24942fb85a922bd016e001804d005e020411f878512c62c04011805b032102060018081009b000c0118005005e000c06780dd0362100c069810302a63a0411c804c81bb00140d885c50476256c5cb8023017209bc11c8c9902a5033e00a8022813b00142a89249224d016e00282b31cfa015c740404d8f0215cc4ad8cd30a19005607880e68007013400a800300b602f43bf405b8006027400a804d005e016c3bf895d16ee308439a8abd019e2a4202dc005056639f4740853700af0eb402f86d303ea028a001c4b9002a015c52d8a570006296202bc005013a0054017805702460c2c92584b9000a016c1598d1d062e2b6c8ba8b5680af0014017804d002a027406e8e81088a015c3be895d12c6256c5bb8ba51602308425c8125a55a1b146ce8d1d20ba070c49789ce80af15cc06e8057255a049435084631c2e00142a180f725b2449a092c00507524d9409280050566447a092c00502d219aa06ec0050b72138411f801b1d021df422283ad12ba2e9400080a30d421ea43d582f11c51028e00293cf0c4e05a4162409d802a1dfc5f78af1013a41147a5800100410276002877f12ba2ddc00a81dd009a00bc0568e81013a308425c8c8d23da47ac0018c7f15510276222877f24a20c644ae8ba509c20eb42bc85110002020c3508f350f56323417982f123d601244e487a8810700141d685790a0a13f4620936508121d440384015809a00bc301872d002a049404e84db01061dfc4ae8b77174a30848228a4f0aa2070c7cc90c909d60bc422b8d110e160372041c005024a1f8c159840301a6020c02ec00500ba016c091830b0785020e002812501a6100c15987e30dd63a04051846b0a1a16643e286f30eca186c04182908147001474086eb0efa25745bb8c2112b62e5c09280d308061714396860326ca04bc3bc81330a8a04dc05181468267257446384db0a1a11c42cc84150f8a14bc2a892b4825f11143968681025e) (ReplayFast.packedGroup 6 0x7740568e8100be12e41598c8b00164a8c174825f283e04345cd406992ba2ddc0718b3f029d007e00e8a61143a02cc7be401b803e00bc01387830002006c08b8005056639f479a800c803f006c006800500f200bc00f80030092009c6bc87830002256c4ae8ba5003618a4340804f026e1eac2a282e900d101e6002801d005e007c0018049004e35e43c18001003616e4270862900f2011c90d873515022b0c51686b30332027a03cc005009e0eb403c8fe5223a4c4203cc005075a45bc340895b00d301a48938151035101a600283ad22de0e9405384f900e201840b181e505220d3c1a68ecc809f00149b2861f0c4e3dac7f2850509fa01c46c9828d051e10cc027401b800a007c2dc8049004e00bc0018d7909c2006c3c1895d174a000403486a1026e1eac03c81a508da02aa03cc005004e012401780031af201a435081370f0625745d287ab05d2007c00d8f350002258c5dc85b909c2021430c922f01220bc403c4091809200045378a6101222872042c625058605142228e2905e207e45308e75143901a6002801f0ae200bc0018049004e35e43c1800112ba2e9400d85b909c24f3c04c8069010a4d9409b87ab075a48f4055c06103de01e67148a1b14b601e45264099800a1414280861b164502160028003005e007c00d93cf004e35e425c806926ca0eb40424069800a15c40388115214e3f746c9828d051e10c4027c5df03a5012e04a80aa808f1aec3588ac2803f011c013801f0f05011e0028049004e00bc0018d790f06258c6cb895d174a138403481370f56151417480f3009e012c30b86190a0a48bc0538f3514a6277c2af85bd0b46011c17881f914de34045304047803a25945fa8001008d012e002801d009e009c024802f000635e43c18069026e25745d287ab01e60ba42a2896517ea138404c81630f6e189491780a708da00049d1820314a6012c4ef4099800a144423683a50c3a0262027c005003a009c024802f000635e43c18069026e25745d287ab01e60ba42a2896517ea138425c804f015e058c9b287b7245e0eb4053800114a6277c030804b8abe16f42d181ef008f203c4a282f910461fa4023870d009502be08a851080d3001435084b900d2058c9b283ad2506021691e91ca80d3471c00281dd015a3a042bc8131045d013e00286210a9a4f3c0b18071009d009e00e878312ba2e940578003005e02f40248069004e04dc3d58e210aae15442aa8a75133a298c51082f1013d009e001802f00d21e0c32680af0e5a18a4350861f06fa009c3f18113024201b488a814680db0014159810b064a0d62013c783004e021403640698f0625745d2802f0092000c0578069026e1eac2a282e901ae1f8c0c1870702261bac09185e70bda16643ae8bd106b5035e0178049000625745d2829d000a32ec3d582e90c9a02f41598011222e119c0a28355184a0c5c5f18a2480d31e0c0578003009200bc32686a10c3e4a5c03480d700230014326807b05660044002864d0c3e4a5c085912701ee04fe2a1934106a1042e002864d22de3214a2580cd8e360d42034c64d0c3e01ec3f181130b5e0484034846500c102f6002864d040902be0018049005e0294040800c814b00144ff916f0c9a01ec03080a70f6e042c2be85888103193403d871515be3d9c63586f9034230f4323405183961e0c4ae8bf9221625945fa92bf1436293452a8383160e05240ac404d8aae0132025c01d14fe0294515402f809602bc05e80490f0625745d2895b01022fe401782f10396442c5bb813701e60ba4001805102ba033409f410997360012066c00505660a440a28b9b1a1204d2028c005033e01443e38ec3062e461a028c01d03963e0499593391fda014205ec049009602bc3c1895d17f202041748003019a02f48cb8142817b012c05e40cd89c2012c05780810f0625745fc8ba5005e0bc40e5910b026e03342dc8e29088a059c075c0750009033602580490f0625745fc80af039604dc2a2808105d2000c288837d042216845f189df062e32d40a1404b82121cb405781cb0092000c314804b0f0625744ad8bf9174a442c01787ab05e60bc406685510aaa03ac53a40cd82120124057878312ba2fe45d2802f03961eac17882f32216256c001804b0a8a03340b68a5902ca02d4497814a82db001415984030a1a16bc2d68194819b072c3c1895d174a1eac17882f317f2442c8e98cbb04e217c4651814d232609cc066894482d70a7409b4109815e00340848167809202bc0e5878312ba2fe48858ba509c225bc01782e90286059605781cb026e29640b28a5480570014287802a82cb0bc43c1895d17f203cc2f8814d232609cc0a5c945141a011a0a1c005056648bc0a28135221229ec6128a26826b29fc6128a2a805f072c8858e190f5603cc5368a690be2464c0174109800a012401e8003057e196412e806b039e05143bf895d17f202bc713405580aa2a02071c99d021102de5308a630c8229a2057c0b7097202bc05e40cb96da442a057c005003a02dc07180030f0625745d2895b09721a0431482b321a600040d480af019604dc3d5855705d20a440b781ef0e6a0be2071c049016e000c3c1895d174a2fe425c86810c52067c09a80e312ba2ddc6108735041104d60018135016e02f425c4135800a01cc3a6891300ea1c7c02f842f0d3e46540f3412f8e2a))) (q (q (ReplayFast.packedGroup 6 0x10c4ad400b800600b473c8081005a000c005877b12b62e5c26d82b10b4e4e6a005c003005a020400580d30ef625744b18bf9174a2c0402282b11452289c0208a1c80330014201851300323f942bf830926fa48c4893918f02be13ec9d58070803300143f190f700b200646f085b122de48f48934081805a000c73c8005005a002c00182a90806040c042877b12ba2fe45d28093011202043758e81249a15cc3798e170a19020600284030fc60a2404d80808127000c07f806b01fe011427085b909720ab46e98e19029a1eaa042c003005a0aa400580d300ee0214044c00502061f8c12a825b006a1734030851d0e0e0d1c007842d0a8603dc14940858ef625745d287e300060aa404d82df0f521eac2a282e906ae0c5c191918f0f8e00d40a082b1257901de00285710a26016427e8501074e48f201ac5ad0dc500b6002800b0b8a02140448a5714aa01dc4e080350d4200b203bc0930ef625744b18bf9174a2c040228040806b09743f184c9006219c4289803501323f0c1f585e300ee1caa044c0050b8a097400587e300060aa404b8089099219c4040877a813300148b7812923f247f41208e628113001400585c5012e000c042825d0fc60aa401e877b0cc225744b18bf9174a2c043d582e923f20ca409091fd0656022412081c5067605146e9860f241d025e002825d0fc61a844e0803d0cc203542d78096810b002c04c8084813b09943034099800a171412e809b0fc61dec4ae8ba50f560ba45ed8328810b002c00280030552171412e809b08061f8c042809d0ef625745d287a90f561514174850d01320ca204ec7e300622704379809d1982170a04ec00500621bcc3f1809d0652463c2d6804a813b097404687e306621f142cc804b0d9502064ae8ba50f560ba404040998b5a463a042c0050b8a097404d85b909c201d43bd844512ba2fe45d280450f521eac71482f103fa29ac9d78a6881031db44db835680970014081825d011a012c216854301ee016e89383311735012e002916f237e0182016c77b12ba258c5fc8ba5160201143d48f990aae298c54581851519002e001800b1cf2001400585c50096292a005c00300160204016805b0ef6256c5cb8047154e12f453c404797de00841588988805b1dec4ae896317de2fe4580804500422e945528a67005a011a040c005001617140cf8081154e2a9453389a50ef6136c2d3896312b61f247e38e0316020c640934081800a002c2e2877b12ba2fbc5fc80450041002e0058003009212e41588ae280d70ac4513400b800a000c15485c500162a9c5528a67134a1dec4ae8963174a2c045c7829b038601ac544400b8ef600142e28003055201ac04084b912ba2e940e5800b19c232a45464081862a1dea035c00500ea15e4151800500ea15e412e8671074e141427e806b051e0a2c0e283ff030e01c4218837a80d7001403a8579074e14142c2843106f60f341a8404b8ef625744b18b0114a62e948338a5713222954654833c80930ac45124047830a2a9a00dc77504ca4cbc74e84eb017e0e24572841c8017072c8338e190f56156c621855f05e2267402340038016008c001800980120012001c00b004600140058003037212e40fb9005217d00268028bc88007000c004801b0102003400580230006002400d800b0c9a01ec05281bb01b6063c2e6816c8013002c06f8003009206ec00d804b0046046c0a9829f09ae270c3c1895d16ee164c6aa896311622fe414f815302361cb40fd803d00d603bc00488c911963f6c06c894b03fe2ca2025c1bb0f06257414f804b004600143f18b77056605b40e385450ae60af4279916f1699012e0dd81530f06256c0c7811b03f609bc5f18713125e2782024c00b00962f24024404b800a0c5c5cd80228093002c00d878312ca2fd40018049004600142b887e302a60acc01590d301de25ec04a863b02321b641a840498016008c002800b18ae063a023c945139e0b6a013c7e3010d006e005800301ba008a005c02700361dfc4ae8ba5008e1a843d4812b008e002c00d802701d100be00286530409002e00286a10016006c0138003005e0acc0d291570f0617344ae8ba50f560ba4893829101ee186425c8287027d011e01380470f06296c4ae8ba516ee006c610813b1496011e0028049004e00bc0018c8b0f06258c6cb895d174a006c15980790972011c3d587a905d203cc148814500960bc40008135010a0246079895d124a0582042ca81184a28b2025c01d14de298c53680b50dee3eb47be4047800a0124013801b00161e0c4b28bf512c622c44ae8ba50b72011c90d8091136a2a045618a91145a021435981c30f5a1fdc174883b0096449a048c78312ba2e9435286bd214226c454781c309aa03f2042c0470b7226d45408ac3152228b435981c3129620dc465811d018101e64ae8ba516ee038c86482e90139002e013804900361dfc4b18d9712ba2e9401781dd00161a843d48219197609b403c82711e6a02b414e40798dee34b43368d03228e2694110400b8036002c0b5802700361dfc000800b12ba2e9452d80790f4e292c024877f12ca240c4ae8ba5214207441338a5280f30a743d6400b800a0124013802f0006006c3bf806903ba258c6cb895d174a02b425c8e81088a002c09b87ab1886086465d826d0dee34b485f8d03228e269432e400b800a) (ReplayFast.packedGroup 6 0x2c001801100264ea400f877b011a25745bb8c210e6a12e4040895d174a41743528e37012235d200fc0030562287200dc2b11441004e00280110016000c154803b011a39e473e80131d020eb400d857f003e1dec4ae8963174a24946cb8b01005600b40068f35009d00b600290d31cfa3a041d6850500e210c41f7402b80160eb422282c500ae146c9568d1d191a1b1418c905d04fa056c8a382f3059a4c3c9948a06803f00142bf851301f6130c2d880591fba37840b1834b245d006e002801300060aa40088e791cfa3a041d6808d0092006c3bd80470af2144200dc77b000a004c07d80030016004402482a91cf239f4740808d008e020c79a87248027001400880031cf2023401d800b055201ac00986290036434c8cd8071005a1dec4ae896312b62fe45d28d19177200ac25c80550d6a36bc065815b0aae155439a801e805b001473e851300b207d42bf830924620f3c4e885db0bba3e3200dc08b0119004e04682b110c90046005819f002216e4009801b005a008c5278a4b14b600bc52a877b00721ad46d7895d12c60f740ad85650ac62fe46cb82f122164284582894b0e7241944658701096100e600e8a5b149e008c52a877b0d6a36bc4ae815b0aca158c5fc93f502a900b6002801b002600442dc800b09c235e40118a551496296c35a877b12ba36bc0ad8bf905e60bc485d87351392111403a401ba32e004e0cf800b0026006c0118a57149e1dec4ae8963174a365c9128a4b0386507452d86fb011e41cc4c8894b160a278c39f401b802600440cf800b14ae0a0c0588053255a1dec28d896316021b1407a8a4c802700140cf800b0026006c0d880df037203d413d81528037001400d8013249645bc13d844500161dec4ae896312b601e45bb8ba5160212e461081250a35006e0028013249645bc18582e90022067c00580b1075a028c350815b0362037c0a980f50371004e00582e1002609dc3bd895d12c6256c5fc8b97008a135400d81b1023617bc016401b8ef6258c580895d174a2ddc4ad8e3117f201145d2892f04422af40bc8ab480270014001800b00220aa473e807500be07d43bd89631602004c002800b00ea004400182a91cfa017c0fa82e10ef625745fc804512c62c045d284e10b720a8400d92ad1ba60854907867324de41140a6401b92b62e5c34084b9097a1cd40d4401383620a94169829480230044011800b0ef6004c25c91c680272fbc0964011a32e002c5788005001607740cf80110026492c056916f072e006c3bd8039054a4ab403484b880370eb403e80a2802700740028011001600f40cf827505761dec15a895d17de2fe40228039072e168415283691ab6151413b822f00e90046002827b001609d43bd895d17de2fe402280110b4201ba008c59d00420b8a005c011000639e400280110016196412e80130fc6006c01e86610eda1dbc821809900e611bc09081830fd5006e00287e3021e2704018808722de11bc3799043208a1c1a009c00b017a000c15480130022006c0118a53072e0184527855b106238643d486a1025d018600280bd035a01843798ce501d615e41174061800a01cc1d080748037002c05e801100060aa41ee8a53014a101400d871500c1006e001801114a6008c527855b14aa1cb40e58e1912e625dc46a89031842292c52c85f10036332a030c65900c2019c1e78f4c80cf001412e865908ba45bc0098e6b12620fec0db8769053202847274061800a097432c845d22de02f48d5806704b2066c37c800f00c2047c59e80a9079e505c1da8759082502a620784110eb210f2052c0050026097432c807300ea001426283a70ed21bcc672857901d9024e38d84bb0ed1004e002818906590046002800b00060aa400887e30806024c009864d01e2017437580cd0ec9004e049800b000600448cb808d00d603743bd895d12b62ddc5d28c21014a02dc1588b8f00262882052c16d0972033a049c0050016000c1548011232e009c07f8e7d0ef625745fc8ba5005601ee727810080570234156893f02850046005919700060aa4049802b01720124008830302110046002864d00f6004437586dd08ce0c2c0548f1d224e0d5407b8325082e4d2c2a1409fa00a0012049c0050016000c1548e7d005627fc740402b801600ac001808d0056022e0458048811b0ac4077408b800a1dec4ae806b0552011c68c84b901030ac4515402d81163b92005c005003a000c154800b03f606c406f82b101de008c2e2811b0bde02040a9802d011a06ec14f823905a6024c25e85a711be2bdc8bb80c517f2153c1328d468127001411c81bb04ba1f8c16f840302a606c42e2811b0bde07ec081809703ee08f40c880931dfa204448d86af0b3209945bb87230a19025e38c8e4f0ed50236002825d0fc60b7c201807500b6196c0fb87190d9a1daa02dc00500ea15fc0ab825d0fc60b7c04685cf1226003c2168543242e016a040c005001606c400182b101de171408d85ef0046097406f81fb055200b43f182df138200c435086f30e3207dc02081bb0472024c2d38081124a11ea049c5ef010a16ac021891b183645540bb81c5028a3e845938265121a2c3c3d0404397f22bf402140858bde36e41e483c70086020648d915511461f3a021cbf9124a2394306869304ca3a22020c0f9000900b6002800b00060ac407785c50ef6)) (q (ReplayFast.packedGroup 6 0x3c199800d0aa2004c1d8801112e61ebc475851709ae0adc00391970b4e118439785310a5e40fc1de80e511ae2bec4588615134e111c7b4401381ba001a008c8d50016000c0028333001a154400380dd0a2e40fa007c00b0006001400380dd0a2e0adc3558333001a1544314872d192e06a4468400d800604f40018005000e011c00687e3020601e404482df012e03741fc854502d90036001800b056e0014199844b001a145c2c88138801b00140708006800b000c003800d13fe1934002805700e204f2006c003027a0094001813d001e0044003804700aa434c02f806f002601ec006401380f2001c0848323231e00d438d83d3086e127a008c003027a000c225809f17c5003e001813d232e001e0018011001e0b0400983fd000e339409e844b01a6081a009c0030022169c00780150666135c16086c900261f8c00b801907620f146e381770f9e212c09e401980060b040078011002a004c069813c802f002c00185a70aa2135c379870f0e2204441d880c3078a237c471872f16020e04a2085208027004c001800b0002112c19985510cc631ac1be801b207d005600180170022003c160801507fa339422584f1040d005e0018007002b000c00786c91b0a00441608013000603fc09e40138006002c00085a709b60ec42258c99179e0082008c67b0006004c16084b907fa17dc00381e907a20044225813d00060ccc26a800f0582040c00b807900e60ec42b980631df1004e001800f002a04f2008c0030002002c2fb83330ab633843e3897512521a5465481d905ae278426c8cc4801f000c00780250279003e001800f07a2004c00884610016000c2d382c1056e0ccc26b85510bde1b9400c8db90792197c04e88951602412430340198006002c00082c10b4e0adc2a886e509ae17bc3878711013a3ddc44b81eb11d624341c887bb20661bb2008c0030002002c00780130666135c2a883d100221f8c16082b70bde00b412e85a715ee00641d8809b05be00c437987190dca0ff408283e304ca23444b687ef007e1ebc02682f1101d0066001813c8027000c008800f09b6169c009813d00060b0415b803b0fc617bc023807900aa00641d882891df21bcc03280068027000c0078011058204f4001825d005a1f8c03c82df008201541d880970cb60ff2008c003001e112c2ce80130f3e004200dc8d500410046001800f0582000c00883d08027000c00387c48023000c00580010896167415b85ef09b600847e38bcf113238f413283c7197e27845f1400f8cf6000c09e800100060f44009833300220b0415b85ef008e006c1fe81e9000e003c23084d5010a16ac021891b018e33e2007c00306660adc67a83b1003a244c3f1804704ba0b7c01a804b001d00764e0804700ce173200dc04700f2040c3f1808b0e0e022404b40138cf6000c008813d0006002c1e882b70582011c02d807708c20ec401b84b907fa07a400382d91ae6246c490892516924ca458881d71d2635fc828401180060b04001844b1a5e04e2005c00303b5001601e81068007004c008801b0552000c03e80271cf1000e002801b00220aa40018053010e39e2002c01b05520044001800500fa009473c40058016001403f8536800b006c00880030592001473c80ff0092039c0bf877a8037000c005878312b60b240684005805e199400289690dd600f402c40118022004e013802280230044009877b12ba2fe45d2801f003a01fc70c800b0aa2006c54580331521004e270800b003a004c013c003004b011c60f401d801601fc0088025232e0d82009c0111cf21e0c4ae8bf9003e296c52a8e79003a286a008c0030592009c3bd895d17f22e9401481cb1c32056c88580f300720044009855515162a3c0278a208023009c0148039007600940e5815b0ef625745d28e1901e615145fc910b12c62ee400182c9002216e4383802b0ac601840fc81fd02664cb45138e7514f500460138029004a1dec4ae8ba51c322fe400182c90022038419b403980063834009867a805300943bd895b0e5a18a40018681035219ea013c0030072009403f8045005216e4013877b12ba2fe45d281431c321514028809500d21412028c1cb02b61dec4ae8ba51c3203cc73c805114b100a6012807f008a072c00182c90ef6056c4ae8bef17f22e948858e1901e600a4005406986fa4afa014ce210aaa02340148aa9009f1e2c0304045800600e432c807501d601a412e806b0126020c12387e3009e08da012c00b00fe374c0e5800305921dec0ad895d17f22e9449280451c3215542ab8024811b008451240138ef625745d2855100261ea2012c061034607cc5588ab323f64ca2009c4d70aa2000c164877b044e36344ae8201004a115c009404f9c26013a03fc79f000500ce510801d803a00ca002c07f0009022e0e38004810f06fc002408381760012040c01d06d101f697f800480f3100c002407584ae0012039ce81000901c6893800480df01c4002406b80e60012034c3050009019e327800480c3007417c405fa336001202ccd990009015e8b7800480ab39f400240539c2a0012027c8210009011e1598004807b029c002403985fa0012017c169000900b615f80048057442c545874b0299007e06589b480272ddc5d280c8802300740e58e190cd2442c8e98cbb01e6310c2f881a319e20be2005c67b0007) (q (ReplayFast.packedGroup 2 0x14000809f217d0016002800307f9001600184b9001204f2000c00100060fda000c003027a00043f18007001a0014078804700f201743758113024201b2000c0030002002c00283330896156c003800d0c9a1cb429c84d50ec2020446f88fd11aa27ec7eb890f0ab20f7c21c400d800604f40058003000a) (ReplayFast.packedGroup 0 0x3027a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474025 : (runProg 6 (evenMask 217) (s2474025,get4 s2474025 0) p2474025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h12 h43 h44 h52 h58 h63 h64 h96 h125 h191
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u32 := (R u96 Z1587 96)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2474025 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3337,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u6 Z1077 6),Z4001,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1836,Z2511⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3593,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1292 u58 58),Z4109,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1974 7),Z2700⟩,⟨⟨(R u70 Z674 70),Z3761,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1510 96),(R (R Z2166 u105 105) u122 122),(R u63 Z2814 63)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3899,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1695,Z2367,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3390,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u7 Z1120 7),Z4037,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1869,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z453,Z3637,Z453,Z453⟩,⟨(R (R (R Z1371 u75 75) u89 89) u123 123),Z4137,(R (R (R Z1371 u75 75) u89 89) u123 123),(R (R (R Z1371 u75 75) u89 89) u123 123)⟩,Z2011,Z2753⟩,⟨⟨(R u96 Z775 96),Z3791,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1563 96),(R (R Z2274 u76 76) u107 107),Z2845⟩,⟨⟨Z952,Z3921,Z952,Z952⟩,Z1724,(R u63 (R u43 Z2388 43) 63),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3486,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1156 71),Z4057,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1902 u69 69),Z2639⟩,⟨⟨(R (R u12 Z553 12) u44 44),Z3675,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,⟨(R u96 Z1414 96),Z4156,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2045,Z2771⟩,⟨⟨(R u65 Z830 65),Z3827,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1624 96),(R u125 Z2322 125),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z990,Z3941,Z990,Z990⟩,(R u43 Z1751 43),(R (R Z2456 u44 44) u64 64),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3522,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u57 Z1223 57),Z4078,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1940 70),Z2684⟩,⟨⟨(R u6 Z635 6),Z3719,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1451 u61 61),Z2117,Z2793⟩,⟨⟨Z878,Z3861,Z878,Z878⟩,Z1640,Z2345,Z2903⟩,⟨⟨Z1031,Z3981,Z1031,Z1031⟩,Z1803,Z2479,(R u96 Z3309 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1091 70),Z4005,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1842,Z2551⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3606,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1306,Z4115,Z1306,Z1306⟩,Z1979,Z2707⟩,⟨⟨Z682,Z3773,Z682,Z682⟩,(R u96 Z1518 96),(R u43 Z2181 43),Z2819⟩,⟨⟨Z928,Z3905,Z928,Z928⟩,Z1701,Z2372,Z3097⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3436,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1127 7),Z4042,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1877 u5 5),Z2594⟩,⟨⟨(R Z468 u76 76),Z3651,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1375,Z4142,Z1375,Z1375⟩,Z2022,Z2757⟩,⟨⟨(R u1 Z795 1),Z3806,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1572,Z2283,(R Z2857 u127 127)⟩,⟨⟨(R Z973 u52 52),Z3925,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1731,(R u63 Z2396 63),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3500,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1176,Z4061,Z1176,Z1176⟩,(R u6 Z1912 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3689,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨Z1428,Z4162,Z1428,Z1428⟩,Z2054,Z2780⟩,⟨⟨Z849,Z3831,Z849,Z849⟩,(R u96 Z1628 96),Z2331,Z2889⟩,⟨⟨Z1000,(R Z3950 u27 27),Z1000,Z1000⟩,(R u43 Z1763 43),(R (R Z2461 u44 44) u64 64),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3546,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨Z1269,Z4083,Z1269,Z1269⟩,(R u70 Z1947 70),Z2688⟩,⟨⟨(R u6 Z644 6),Z3735,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1481,Z2135,Z2800⟩,⟨⟨Z886,Z3866,Z886,Z886⟩,(R u1 Z1650 1),Z2352,Z2908⟩,⟨⟨(R Z1053 u69 69),(R Z3985 u27 27),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1821 u44 44),Z2485,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3376,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1100 70),Z4009,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1850,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u65 Z399 65),Z3613,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4119,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1994 71),Z2719⟩,⟨⟨(R u71 Z726 71),Z3778,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1523 96),(R (R (R u43 Z2191 43) u44 44) u59 59),(R u63 Z2824 63)⟩,⟨⟨Z937,(R Z3909 u27 27),Z937,Z937⟩,Z1710,Z2378,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3443,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1142 71),Z4046,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1883,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3656,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,⟨(R u12 Z1395 12),Z4147,(R u12 Z1395 12),(R u12 Z1395 12)⟩,Z2033,Z2761⟩,⟨⟨(R u1 Z804 1),Z3816,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1616 96),(R Z2299 u61 61),Z2863⟩,⟨⟨(R Z977 u52 52),Z3929,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1742,(R (R Z2429 u107 107) u127 127),(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3509,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u96 Z1194 96),(R Z4068 u27 27),(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u6 Z1920 6),Z2676⟩,⟨⟨Z612,Z3707,Z612,Z612⟩,Z1433,Z2062,Z2784⟩,⟨⟨Z860,Z3837,Z860,Z860⟩,(R u96 Z1632 96),Z2335,Z2895⟩,⟨⟨Z1004,Z3962,Z1004,Z1004⟩,Z1778,Z2470,Z3301⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3563,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1274,Z4087,Z1274,Z1274⟩,Z1952,Z2692⟩,⟨⟨(R u6 Z651 6),Z3743,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1490,(R Z2142 u58 58),Z2804⟩,⟨⟨Z895,Z3875,Z895,Z895⟩,(R u1 Z1659 1),Z2356,(R u57 Z2926 57)⟩,⟨⟨(R u6 Z1063 6),Z3991,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1825 u44 44) u52 52),(R u57 Z2493 57),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3384,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1110,Z4032,Z1110,Z1110⟩,Z1858,Z2580⟩,⟨⟨(R u12 Z434 12),Z3627,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨(R Z1321 u122 122),Z4133,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2002 71),(R Z2726 u61 61)⟩,⟨⟨Z739,Z3784,Z739,Z739⟩,(R u63 Z1549 63),Z2266,Z2836⟩,⟨⟨Z947,Z3915,Z947,Z947⟩,Z1718,Z2382,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3471,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u71 Z1150 71),Z4052,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1890,(R Z2620 u59 59)⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3663,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,⟨(R u96 Z1406 96),Z4151,(R u96 Z1406 96),(R u96 Z1406 96)⟩,Z2039,Z2766⟩,⟨⟨(R u1 Z811 1),Z3823,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1620 96),(R u125 Z2310 125),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z981,Z3933,Z981,Z981⟩,Z1746,Z2435,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3515,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1202,(R Z4072 u27 27),Z1202,Z1202⟩,(R u6 Z1925 6),Z2680⟩,⟨⟨(R Z627 u69 69),Z3713,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1440,(R u57 Z2072 57),Z2788⟩,⟨⟨Z870,Z3854,Z870,Z870⟩,(R u96 Z1636 96),Z2340,Z2899⟩,⟨⟨Z1022,Z3970,Z1022,Z1022⟩,(R Z1797 u107 107),Z2474,(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3569,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1283,Z4105,Z1283,Z1283⟩,(R u7 Z1967 7),Z2696⟩,⟨⟨(R u70 Z667 70),Z3756,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1502 u32 32),Z2158,Z2809⟩,⟨⟨Z899,Z3879,Z899,Z899⟩,(R u65 Z1679 65),Z2360,Z3052⟩,⟨⟨(R u6 Z1071 6),Z3997,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1830,(R u57 Z2502 57),Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3339,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,Z4002,Z1079,Z1079⟩,Z1837,Z2541⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3595,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1293 u58 58),Z4110,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1976 7),Z2701⟩,⟨⟨(R u70 Z676 70),Z3762,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1511 96),(R (R Z2167 u105 105) u122 122),(R u63 Z2815 63)⟩,⟨⟨(R (R Z922 u3 3) u27 27),Z3900,(R (R Z922 u3 3) u27 27),(R (R Z922 u3 3) u27 27)⟩,Z1696,Z2368,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3415,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u7 Z1122 7),Z4039,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1874 u5 5),(R Z2590 u113 113)⟩,⟨⟨Z454,Z3639,Z454,Z454⟩,⟨(R (R (R Z1372 u75 75) u89 89) u123 123),Z4138,(R (R (R Z1372 u75 75) u89 89) u123 123),(R (R (R Z1372 u75 75) u89 89) u123 123)⟩,Z2016,Z2754⟩,⟨⟨(R u96 Z781 96),Z3801,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1565 96),Z2276,(R Z2853 u127 127)⟩,⟨⟨Z954,Z3922,Z954,Z954⟩,Z1725,(R u63 Z2390 63),(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3488,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1158,Z4058,Z1158,Z1158⟩,(R Z1904 u69 69),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z580,Z3680,Z580,Z580⟩,⟨Z1416,Z4158,Z1416,Z1416⟩,Z2048,Z2775⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3828,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1625 96),(R Z2324 u105 105),Z2886⟩,⟨⟨Z995,Z3942,Z995,Z995⟩,Z1752,(R (R Z2458 u44 44) u64 64),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3524,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u57 Z1225 57),Z4079,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1941 70),Z2685⟩,⟨⟨(R u6 Z638 6),Z3721,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1453 u61 61),Z2122,Z2794⟩,⟨⟨Z880,Z3862,Z880,Z880⟩,(R u1 Z1644 1),Z2346,Z2904⟩,⟨⟨Z1032,Z3982,Z1032,Z1032⟩,Z1806,Z2482,(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1095 70),Z4006,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1847,Z2560⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3608,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1307,Z4116,Z1307,Z1307⟩,(R u71 Z1988 71),Z2710⟩,⟨⟨(R u71 Z714 71),Z3774,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1519 96),(R u43 (R u11 Z2183 11) 43),(R u63 Z2820 63)⟩,⟨⟨Z929,Z3906,Z929,Z929⟩,Z1704,Z2374,Z3098⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3437,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u7 Z1129 7),Z4043,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1879,Z2606⟩,⟨⟨(R Z469 u76 76),Z3652,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u12 Z1389 12),Z4143,(R u12 Z1389 12),(R u12 Z1389 12)⟩,Z2023,Z2758⟩,⟨⟨(R u1 Z798 1),Z3808,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1586 u127 127),Z2287,(R Z2858 u127 127)⟩,⟨⟨(R Z974 u52 52),Z3926,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1733,(R u63 (R u43 Z2399 43) 63),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3501,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1184 u32 32),(R Z4063 u27 27),(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1914 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z607,Z3690,Z607,Z607⟩,⟨Z1429,Z4163,Z1429,Z1429⟩,Z2059,Z2781⟩,⟨⟨Z854,Z3832,Z854,Z854⟩,(R u96 Z1629 96),Z2332,Z2890⟩,⟨⟨Z1001,Z3952,Z1001,Z1001⟩,(R Z1769 u3 3),Z2462,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3547,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1270,Z4084,Z1270,Z1270⟩,(R u70 Z1949 70),Z2689⟩,⟨⟨(R u6 Z647 6),Z3737,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1486,(R (R Z2138 u44 44) u58 58),Z2801⟩,⟨⟨Z889,Z3868,Z889,Z889⟩,(R u1 Z1653 1),Z2353,Z2909⟩,⟨⟨(R Z1054 u69 69),(R Z3986 u27 27),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1822 u52 52),Z2486,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1102 70),Z4010,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1851,(R Z2566 u58 58)⟩,⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z3620,(R (R (R Z417 u75 75) u89 89) u105 105),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4120,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z1997 71),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z727 71),Z3780,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1525,Z2260,Z2829⟩,⟨⟨Z939,(R Z3910 u27 27),Z939,Z939⟩,Z1715,Z2379,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3446,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1144 71),(R Z4048 u27 27),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1884,(R Z2617 u52 52)⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3658,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,⟨(R u96 Z1402 96),Z4148,(R u96 Z1402 96),(R u96 Z1402 96)⟩,Z2034,Z2762⟩,⟨⟨(R u1 Z806 1),Z3817,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1617 96),(R Z2300 u61 61),Z2869⟩,⟨⟨Z978,Z3930,Z978,Z978⟩,Z1743,(R (R Z2431 u107 107) u127 127),(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3510,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1196,(R Z4069 u27 27),Z1196,Z1196⟩,(R u6 Z1921 6),Z2677⟩,⟨⟨Z613,Z3708,Z613,Z613⟩,Z1434,Z2063,Z2785⟩,⟨⟨Z863,Z3839,Z863,Z863⟩,(R u96 Z1633 96),Z2336,Z2896⟩,⟨⟨Z1009,Z3964,Z1009,Z1009⟩,Z1784,Z2471,Z3302⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3564,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1275,Z4088,Z1275,Z1275⟩,Z1958,Z2693⟩,⟨⟨(R u6 Z653 6),Z3745,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1491,(R (R Z2143 u44 44) u58 58),Z2806⟩,⟨⟨Z896,Z3876,Z896,Z896⟩,Z1661,Z2357,(R u57 Z2927 57)⟩,⟨⟨(R u6 Z1065 6),Z3992,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1826,(R u57 Z2496 57),Z3323⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3385,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1113 7),(R Z4033 u27 27),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1860,Z2583⟩,⟨⟨(R u12 Z437 12),Z3632,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨Z1353,Z4134,Z1353,Z1353⟩,(R u71 Z2003 71),(R u125 Z2728 125)⟩,⟨⟨(R u12 Z752 12),Z3786,(R u12 Z752 12),(R u12 Z752 12)⟩,(R (R (R Z1555 u15 15) u27 27) u32 32),(R (R Z2271 u76 76) u107 107),Z2838⟩,⟨⟨Z949,Z3916,Z949,Z949⟩,Z1720,(R u43 Z2383 43),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3472,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u71 Z1152 71),Z4054,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1892,Z2626⟩,⟨⟨(R u12 (R u11 Z535 11) 12),Z3665,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,⟨(R u96 Z1408 96),Z4153,(R u96 Z1408 96),(R u96 Z1408 96)⟩,Z2040,Z2767⟩,⟨⟨Z814,Z3824,Z814,Z814⟩,(R u96 Z1621 96),(R u125 Z2312 125),(R Z2882 u52 52)⟩,⟨⟨Z984,Z3934,Z984,Z984⟩,Z1747,Z2437,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3517,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u96 Z1204 96),(R Z4073 u27 27),(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1926,Z2681⟩,⟨⟨(R Z628 u69 69),Z3715,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1442,(R u57 (R u43 Z2076 43) 57),Z2790⟩,⟨⟨Z873,Z3858,Z873,Z873⟩,(R u96 Z1637 96),Z2341,Z2900⟩,⟨⟨(R Z1025 u5 5),Z3972,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1798 u107 107),Z2475,(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3570,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1286,Z4106,Z1286,Z1286⟩,(R u7 Z1968 7),Z2697⟩,⟨⟨(R u70 Z668 70),Z3758,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1505 u32 32),Z2161,(R u63 Z2811 63)⟩,⟨⟨Z902,Z3881,Z902,Z902⟩,(R (R Z1687 u105 105) u113 113),Z2361,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z1073 6),Z3998,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1832,(R u57 Z2503 57),Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3341,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u70 Z1086 70),Z4003,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1839,Z2547⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3596,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1294 u58 58),Z4111,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1977 7),Z2703⟩,⟨⟨(R u70 Z677 70),Z3763,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1512,(R (R Z2168 u105 105) u122 122),(R u63 Z2817 63)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3901,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1698,Z2369,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3433,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1124 7),Z4040,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1875 u5 5),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z457,Z3641,Z457,Z457⟩,⟨(R (R Z1373 u75 75) u123 123),Z4140,(R (R Z1373 u75 75) u123 123),(R (R Z1373 u75 75) u123 123)⟩,Z2017,Z2755⟩,⟨⟨(R Z787 u76 76),Z3803,(R Z787 u76 76),(R Z787 u76 76)⟩,(R u96 Z1566 96),Z2278,(R Z2854 u127 127)⟩,⟨⟨Z956,Z3923,Z956,Z956⟩,Z1727,(R u43 Z2393 43),Z3158⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3491,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1163,Z4059,Z1163,Z1163⟩,Z1905,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z590,Z3683,Z590,Z590⟩,⟨(R u96 Z1419 96),Z4159,(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2049,Z2776⟩,⟨⟨Z845,Z3829,Z845,Z845⟩,(R u96 Z1626 96),Z2329,Z2887⟩,⟨⟨Z998,Z3946,Z998,Z998⟩,(R u43 Z1754 43),(R Z2459 u64 64),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3530,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u57 Z1234 57),Z4081,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1944 70),Z2686⟩,⟨⟨(R u6 Z641 6),Z3722,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1454 u61 61),Z2124,Z2796⟩,⟨⟨Z882,Z3863,Z882,Z882⟩,(R u1 Z1647 1),Z2348,Z2906⟩,⟨⟨Z1037,Z3983,Z1037,Z1037⟩,Z1812,Z2483,(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1097 70),Z4007,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1848,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3610,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1309,Z4117,Z1309,Z1309⟩,(R u71 Z1991 71),Z2712⟩,⟨⟨(R u71 Z720 71),Z3775,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1520 96),(R u43 (R u11 Z2185 11) 43),(R u63 Z2821 63)⟩,⟨⟨Z931,Z3907,Z931,Z931⟩,Z1705,Z2376,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3439,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u7 Z1130 7),Z4044,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1880,Z2613⟩,⟨⟨(R Z471 u76 76),Z3653,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨Z1390,Z4144,Z1390,Z1390⟩,Z2025,Z2759⟩,⟨⟨(R u1 Z800 1),Z3810,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1614 96),Z2289,Z2859⟩,⟨⟨(R Z975 u52 52),Z3927,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1736,Z2410,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3505,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1187 u32 32),(R Z4065 u27 27),(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1915 6),Z2674⟩,⟨⟨Z609,Z3694,Z609,Z609⟩,⟨Z1430,Z4165,Z1430,Z1430⟩,Z2060,Z2782⟩,⟨⟨Z856,Z3833,Z856,Z856⟩,(R u96 Z1630 96),Z2333,Z2891⟩,⟨⟨Z1002,Z3956,Z1002,Z1002⟩,Z1773,Z2463,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3550,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1271,Z4085,Z1271,Z1271⟩,(R u70 Z1950 70),Z2690⟩,⟨⟨(R u6 Z648 6),Z3739,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1487,(R (R Z2140 u44 44) u58 58),Z2802⟩,⟨⟨Z892,Z3873,Z892,Z892⟩,(R u1 Z1656 1),Z2354,Z2910⟩,⟨⟨(R Z1056 u69 69),Z3987,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1823 u44 44) u52 52),Z2487,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1103 70),Z4011,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1852,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z421,Z3621,Z421,Z421⟩,⟨(R (R Z1319 u89 89) u122 122),Z4121,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z1999 71),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z732 71),Z3782,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1532,Z2261,Z2833⟩,⟨⟨Z942,Z3911,Z942,Z942⟩,Z1716,Z2380,(R Z3103 u123 123)⟩⟩,⟨⟨⟨Z141,Z3469,Z141,Z141⟩,⟨(R u71 Z1146 71),Z4049,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1886,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3660,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,⟨Z1403,Z4149,Z1403,Z1403⟩,Z2035,Z2764⟩,⟨⟨(R u1 Z808 1),Z3818,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1618 96),(R Z2302 u61 61),Z2875⟩,⟨⟨Z979,Z3931,Z979,Z979⟩,Z1744,(R (R Z2433 u107 107) u127 127),(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3512,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u96 Z1198 96),(R Z4070 u27 27),(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u6 Z1923 6),Z2678⟩,⟨⟨Z618,Z3710,Z618,Z618⟩,Z1436,(R u57 (R u43 Z2067 43) 57),Z2786⟩,⟨⟨Z866,Z3840,Z866,Z866⟩,(R u96 Z1634 96),Z2337,Z2897⟩,⟨⟨Z1013,Z3966,Z1013,Z1013⟩,(R Z1794 u107 107),Z2472,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3566,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1277,Z4102,Z1277,Z1277⟩,(R u7 Z1962 7),Z2694⟩,⟨⟨(R u70 Z661 70),Z3746,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1499,Z2154,Z2807⟩,⟨⟨Z897,Z3877,Z897,Z897⟩,(R u65 Z1670 65),Z2358,(R u57 Z2928 57)⟩,⟨⟨(R u6 Z1067 6),Z3993,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1827,(R u57 Z2497 57),Z3324⟩⟩⟩,⟨⟨⟨⟨Z35,Z3386,Z35,Z35⟩,⟨(R u7 Z1116 7),Z4034,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1863,Z2586⟩,⟨⟨Z440,Z3633,Z440,Z440⟩,⟨(R (R Z1369 u75 75) u89 89),Z4135,(R (R Z1369 u75 75) u89 89),(R (R Z1369 u75 75) u89 89)⟩,(R u71 Z2004 71),(R u125 Z2735 125)⟩,⟨⟨(R (R Z763 u15 15) u32 32),Z3787,(R (R Z763 u15 15) u32 32),(R (R Z763 u15 15) u32 32)⟩,(R u96 Z1561 96),(R (R Z2272 u76 76) u107 107),Z2839⟩,⟨⟨Z950,Z3917,Z950,Z950⟩,Z1721,(R u63 Z2385 63),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3479,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1153 71),Z4055,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1900 u69 69),Z2627⟩,⟨⟨(R u12 Z538 12),Z3666,(R u12 Z538 12),(R u12 Z538 12)⟩,⟨Z1410,Z4154,Z1410,Z1410⟩,Z2042,Z2768⟩,⟨⟨(R u65 Z821 65),Z3825,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1622 96),(R u125 Z2316 125),(R Z2883 u64 64)⟩,⟨⟨Z986,Z3935,Z986,Z986⟩,(R u43 Z1748 43),Z2439,Z3198⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3519,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u96 Z1207 96),(R Z4074 u27 27),(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u70 Z1935 70),Z2682⟩,⟨⟨(R Z630 u69 69),Z3716,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1445,(R u57 (R u43 Z2078 43) 57),Z2791⟩,⟨⟨Z875,Z3859,Z875,Z875⟩,(R u96 Z1638 96),Z2342,Z2901⟩,⟨⟨(R Z1027 u5 5),Z3974,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1799,Z2476,Z3307⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3589,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1290,Z4107,Z1290,Z1290⟩,(R u7 Z1971 7),Z2698⟩,⟨⟨(R u70 Z670 70),Z3759,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1508 96),(R (R Z2164 u105 105) u122 122),Z2812⟩,⟨⟨Z905,Z3896,Z905,Z905⟩,Z1693,Z2362,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z1074 6),Z3999,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1833,(R u57 Z2505 57),Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3352,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u70 Z1089 70),Z4004,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1841,Z2548⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3602,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1295 u58 58),Z4114,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1978 7),Z2704⟩,⟨⟨(R u70 Z679 70),Z3767,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1513,(R Z2169 u122 122),Z2818⟩,⟨⟨Z926,Z3902,Z926,Z926⟩,Z1699,Z2371,Z3095⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3434,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u7 Z1126 7),Z4041,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1876 u5 5),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z466,Z3645,Z466,Z466⟩,⟨(R (R (R Z1374 u75 75) u89 89) u123 123),Z4141,(R (R (R Z1374 u75 75) u89 89) u123 123),(R (R (R Z1374 u75 75) u89 89) u123 123)⟩,Z2019,Z2756⟩,⟨⟨Z792,Z3805,Z792,Z792⟩,Z1571,Z2280,(R Z2856 u127 127)⟩,⟨⟨Z972,Z3924,Z972,Z972⟩,Z1730,(R u63 (R u43 Z2394 43) 63),Z3178⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3495,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1170,Z4060,Z1170,Z1170⟩,(R u6 Z1909 6),(R Z2643 u113 113)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3684,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨(R Z1425 u76 76),Z4160,(R Z1425 u76 76),(R Z1425 u76 76)⟩,Z2051,Z2777⟩,⟨⟨Z847,Z3830,Z847,Z847⟩,(R u96 Z1627 96),Z2330,Z2888⟩,⟨⟨Z999,Z3948,Z999,Z999⟩,(R u43 Z1760 43),(R (R Z2460 u44 44) u64 64),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3545,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1237 u9 9) u27 27),Z4082,(R (R Z1237 u9 9) u27 27),(R (R Z1237 u9 9) u27 27)⟩,(R u70 Z1946 70),Z2687⟩,⟨⟨(R u6 Z642 6),Z3733,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1475 u89 89),Z2126,Z2797⟩,⟨⟨Z884,Z3864,Z884,Z884⟩,(R u1 Z1649 1),Z2351,Z2907⟩,⟨⟨(R Z1051 u69 69),Z3984,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1820 u44 44) u52 52),Z2484,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1099 70),Z4008,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1849,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3611,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1312,Z4118,Z1312,Z1312⟩,(R u71 Z1993 71),Z2713⟩,⟨⟨(R u71 Z721 71),Z3776,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1522 96),(R u43 (R u11 Z2188 11) 43),(R u63 Z2823 63)⟩,⟨⟨Z933,Z3908,Z933,Z933⟩,Z1707,Z2377,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3441,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1139 71),Z4045,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1881,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z473 u76 76),Z3654,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u12 Z1391 12),Z4145,(R u12 Z1391 12),(R u12 Z1391 12)⟩,Z2028,Z2760⟩,⟨⟨(R u1 Z802 1),Z3813,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1615 96),(R Z2297 u61 61),Z2862⟩,⟨⟨(R Z976 u52 52),Z3928,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1741,Z2412,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3508,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1189 u32 32),(R Z4066 u27 27),(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u6 Z1918 6),Z2675⟩,⟨⟨Z610,Z3696,Z610,Z610⟩,Z1431,Z2061,Z2783⟩,⟨⟨Z858,Z3835,Z858,Z858⟩,(R u96 Z1631 96),Z2334,Z2892⟩,⟨⟨Z1003,Z3958,Z1003,Z1003⟩,Z1775,Z2468,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3560,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1272,Z4086,Z1272,Z1272⟩,(R u70 Z1951 70),Z2691⟩,⟨⟨(R u6 Z650 6),Z3742,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1488,(R (R Z2141 u44 44) u58 58),Z2803⟩,⟨⟨Z894,Z3874,Z894,Z894⟩,(R u1 Z1658 1),Z2355,Z2911⟩,⟨⟨Z1057,Z3988,Z1057,Z1057⟩,(R (R Z1824 u44 44) u52 52),(R u57 Z2490 57),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,Z4012,Z1105,Z1105⟩,Z1857,Z2579⟩,⟨⟨(R u12 Z433 12),Z3625,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4132,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z2000 71),(R Z2724 u61 61)⟩,⟨⟨(R Z735 u75 75),Z3783,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1534,Z2263,Z2835⟩,⟨⟨Z945,Z3912,Z945,Z945⟩,Z1717,Z2381,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3470,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1148 71),Z4051,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1889,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3661,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,⟨Z1405,Z4150,Z1405,Z1405⟩,Z2038,Z2765⟩,⟨⟨(R u1 Z809 1),Z3820,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u96 Z1619 96),(R u125 Z2305 125),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z980,Z3932,Z980,Z980⟩,Z1745,(R (R Z2434 u107 107) u127 127),(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3514,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u96 Z1200 96),(R Z4071 u27 27),(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1924 6),Z2679⟩,⟨⟨Z619,Z3712,Z619,Z619⟩,Z1439,(R u57 Z2070 57),Z2787⟩,⟨⟨Z868,Z3841,Z868,Z868⟩,(R u96 Z1635 96),Z2339,Z2898⟩,⟨⟨Z1019,Z3968,Z1019,Z1019⟩,(R Z1796 u107 107),Z2473,Z3304⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3568,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1280,Z4104,Z1280,Z1280⟩,(R u7 Z1965 7),Z2695⟩,⟨⟨(R u70 Z664 70),Z3749,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1500,Z2156,(R u63 Z2808 63)⟩,⟨⟨Z898,Z3878,Z898,Z898⟩,(R u65 Z1673 65),Z2359,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z1069 6),Z3994,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1828,(R u57 Z2499 57),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3388,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u7 Z1118 7),Z4036,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1866,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z446 u9 9),Z3635,(R Z446 u9 9),(R Z446 u9 9)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4136,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2005,(R Z2749 u113 113)⟩,⟨⟨(R u96 Z768 96),Z3789,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1562 96),(R (R Z2273 u76 76) u107 107),Z2844⟩,⟨⟨Z951,Z3918,Z951,Z951⟩,Z1722,(R u43 Z2387 43),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3483,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u71 Z1155 71),Z4056,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1901 u69 69),Z2630⟩,⟨⟨(R u12 Z539 12),Z3670,(R u12 Z539 12),(R u12 Z539 12)⟩,⟨(R u96 Z1412 96),Z4155,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2043,Z2770⟩,⟨⟨(R u65 Z824 65),Z3826,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1623 96),(R u125 Z2318 125),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z988,Z3936,Z988,Z988⟩,Z1749,Z2450,Z3204⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3521,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1212,(R Z4075 u27 27),Z1212,Z1212⟩,(R u70 Z1938 70),Z2683⟩,⟨⟨Z633,Z3718,Z633,Z633⟩,(R Z1450 u61 61),(R u57 Z2081 57),Z2792⟩,⟨⟨Z876,Z3860,Z876,Z876⟩,(R u96 Z1639 96),Z2343,Z2902⟩,⟨⟨(R Z1028 u5 5),Z3976,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1800,Z2478,(R u96 Z3308 96)⟩⟩,⟨⟨⟨Z315,Z3591,Z315,Z315⟩,⟨(R Z1291 u58 58),Z4108,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1973 7),Z2699⟩,⟨⟨(R u70 Z673 70),Z3760,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1509 96),(R Z2165 u105 105),Z2813⟩,⟨⟨Z911,Z3898,Z911,Z911⟩,Z1694,Z2366,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z1076 6),Z4000,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1834,(R u57 Z2506 57),Z3335⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474025 ok2474025)
