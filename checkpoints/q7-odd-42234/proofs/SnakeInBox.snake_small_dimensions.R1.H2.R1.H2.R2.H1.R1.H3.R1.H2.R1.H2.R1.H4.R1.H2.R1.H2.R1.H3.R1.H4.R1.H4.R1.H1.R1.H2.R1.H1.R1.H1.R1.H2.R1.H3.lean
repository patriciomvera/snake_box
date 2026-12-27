import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 70927023841401) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 12080021521) (lf 56627600613411) (lf 56627600613411)) (lf 9371810785588751483038) (lf 68725987057741)) (node (node (lf 1187857) (lf 3195163) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 126455917625396) (lf 129204361715875) (lf 129204361715875)) (lf 47833655337027) (lf 141302345474209)) (node (node (lf 1253401) (lf 3539285) (lf 1253401) (lf 1253401)) (node (lf 12685090997) (lf 123159932829786) (lf 12685090997) (lf 12685090997)) (lf 120410416439491) (lf 15638012073)) (node (node (lf 14966595743) (lf 10201636888) (lf 14966595743) (lf 14966595743)) (lf 105016045559979) (lf 121510599237781) (lf 17248919785))) (node (node (node (lf 172037) (lf 17249018081) (lf 172037) (lf 172037)) (node (lf 100617059360931) (lf 15033573472) (lf 100617059360931) (lf 100617059360931)) (lf 106115691389105) (lf 53332690034775)) (node (node (lf 84672462880915) (lf 3457321) (lf 84672462880915) (lf 84672462880915)) (node (lf 12684992683) (lf 105565599039546) (lf 12684992683) (lf 12684992683)) (lf 127008023060679) (lf 15638241477)) (node (node (lf 119307817394313) (lf 3514795) (lf 119307817394313) (lf 119307817394313)) (node (lf 101167352037526) (lf 15301836900) (lf 101167352037526) (lf 101167352037526)) (lf 13758980293) (lf 1941613)) (node (node (lf 87045020344130017658339344) (lf 14362386518) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311925) (lf 122609976533143) (lf 2040037))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 89462576903014139050622984) (lf 105563317338136) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5033730115) (lf 140202833862871)) (node (node (lf 117108525670547) (lf 3522871) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 125357211287616) (lf 11879702699) (lf 11879702699)) (lf 12101532526851584983048) (lf 130857454854342)) (node (node (lf 120409073901723) (lf 3162479) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023605) (lf 7449862223) (lf 1957999)) (node (node (lf 2617548835) (lf 17046741118) (lf 2617548835) (lf 2617548835)) (lf 864795044787683484) (lf 136904298930389) (lf 136904835801273))) (node (node (node (lf 1417349) (lf 3260687) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 123156577386536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926090784102505085681668) (lf 53332555735073)) (node (node (lf 84023517438318590189256710) (lf 3260743) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783085) (lf 119860995244116) (lf 106114751783085) (lf 106114751783085)) (lf 119311039013001) (lf 66527500509225)) (node (node (lf 12684894365) (lf 3375485) (lf 12684894365) (lf 12684894365)) (lf 136901614297257) (lf 12396576851988690042896) (lf 17114718383)) (node (node (lf 88253503491431971867082756) (lf 14630838362) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691405487) (lf 121510733373595) (lf 2089087)))) (node (node (node (node (lf 1204357) (lf 70927023808577) (lf 1204357) (lf 1204357)) (node (lf 56628003266595) (lf 12482723857) (lf 56628003266595) (lf 56628003266595)) (lf 35738356260913) (lf 105181121531399715726917660)) (node (node (lf 663569) (lf 3277089) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 139650057355316) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687899719) (lf 8302034753247350751392)) (node (node (lf 10330428896601853558792) (lf 3473751) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 846777897163456660) (lf 136354072559706) (lf 846777897163456660) (lf 846777897163456660)) (lf 981897982156300482) (lf 7449976939)) (node (node (lf 12819095703) (lf 12080685108) (lf 12819095703) (lf 12819095703)) (lf 104466222637226) (lf 121510330671253) (lf 17248919729))) (node (node (node (lf 1220741) (lf 1157564758855778496) (lf 1220741) (lf 1220741)) (node (lf 6715398561535624495238) (lf 15436226662) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115557171361) (lf 69825498701903)) (node (node (lf 46731190509587) (lf 3211569) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992677) (lf 119859250413626) (lf 12684992677) (lf 12684992677)) (lf 127008023109831) (lf 1062977070777794724)) (node (node (lf 7969822186296669536392) (lf 3506533) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953558581) (lf 15436054630) (lf 35737953558581) (lf 35737953558581)) (lf 14832771277) (lf 68726792429645)) (node (node (lf 123705863954585) (lf 15033475168) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810909) (lf 999917878962077846) (lf 1876149))) (node (node (node (lf 79791760605864921497911300) (lf 3227913) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678565896) (lf 128653061865496) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13624729795) (lf 122610245099727)) (node (node (lf 6641530511650192507012) (lf 3244351) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 12885917760) (lf 11745452199) (lf 11745452199)) (lf 128106595147973) (lf 1071984270166769830)) (node (node (lf 981886983952629915) (lf 3342703) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953443865) (lf 14966989007) (lf 69826438291535)) (node (node (lf 11476983971) (lf 10201653272) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 123709622395033) (lf 1024091))) (node (node (node (lf 918828892453732484) (lf 3178773) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123400) (lf 136350717116456) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907571876035) (lf 106390194929471084095471648)) (node (node (lf 100615985504407) (lf 3162443) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953460911) (lf 128657088397396) (lf 12953460911) (lf 12953460911)) (lf 8560262138234951729288) (lf 16712016103)) (node (node (lf 14832607389) (lf 3473789) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 15101206735) (lf 140203773485263)) (node (node (lf 125905424130211) (lf 15435874311) (lf 125905424130211) (lf 125905424130211)) (lf 106115691372703) (lf 122060556427418) (lf 69826438225983)))) (node (node (node (node (lf 1335431) (lf 70926889394241) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 13422362641) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 96718788228421268288241696) (lf 121510733455565)) (node (node (lf 1712273) (lf 3195173) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 119858981978166) (lf 3288703013) (lf 3288703013)) (lf 98530627489893313900199942) (lf 9445746396616225063072)) (node (node (lf 101715094462613) (lf 3342685) (lf 101715094462613) (lf 101715094462613)) (node (lf 1396149973103861782) (lf 126458870415456) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 7315497035) (lf 131407546245323)) (node (node (lf 1318945) (lf 12483338298) (lf 1318945) (lf 1318945)) (lf 104466155389082) (lf 1761367) (lf 15638077617))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 1015825) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7121298999747529801888) (lf 69825364418591)) (node (node (lf 46732801155093) (lf 3424565) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 128655343566906) (lf 1433647) (lf 1433647)) (lf 8486466157489772093574) (lf 1612349146718330950)) (node (node (lf 10404369013426501156891) (lf 3457383) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35737953558569) (lf 139653681234026) (lf 35737953558569) (lf 35737953558569)) (lf 15906611405) (lf 15906726117)) (node (node (lf 123708011454621) (lf 15436128358) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187765) (lf 119311441764505) (lf 206716776947816))) (node (node (node (lf 7379454313395251101828) (lf 3195149) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222823) (lf 98967321215016) (lf 101716705222823) (lf 101716705222823)) (lf 55530236715075) (lf 140202699612319)) (node (node (lf 30238247673875) (lf 3440961) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452263) (lf 123158724870216) (lf 16040452263) (lf 16040452263)) (lf 128107668906183) (lf 57731273498697)) (node (node (lf 4093878293) (lf 3408249) (lf 4093878293) (lf 4093878293)) (lf 106115288719541) (lf 16040714443) (lf 16040943847)) (node (node (lf 55528088969251) (lf 12482723847) (lf 55528088969251) (lf 55528088969251)) (lf 35738356211759) (lf 8265118743802991411352) (lf 1040443))) (node (node (node (lf 1695889) (lf 3162391) (lf 1695889) (lf 1695889)) (node (lf 58826892337187) (lf 102266661453876) (lf 58826892337187) (lf 58826892337187)) (lf 125907840344261) (lf 123710025212065)) (node (node (lf 118208171532435) (lf 3178833) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953460905) (lf 119861129461846) (lf 12953460905) (lf 12953460905)) (lf 58829040083011) (lf 136904835915945)) (node (node (lf 4228128799) (lf 3441023) (lf 4228128799) (lf 4228128799)) (lf 136901614182553) (lf 8265082710607389065360) (lf 9372022478413690945710)) (node (node (lf 125906229469349) (lf 16644104312) (lf 125906229469349) (lf 125906229469349)) (lf 105015911309487) (lf 53332555817045) (lf 140203773386943)))) (node (node (node (node (lf 1597603) (lf 141304358969537) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 14362484822) (lf 127004935774371) (lf 127004935774371)) (lf 106115691421881) (lf 1008927827197264028)) (node (node (lf 1234000593027235859) (lf 3227943) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 7315234853) (lf 128655075131446) (lf 7315234853) (lf 7315234853)) (lf 118210990497987) (lf 1603340847951945764)) (node (node (lf 119307817394327) (lf 3342687) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015777091735) (lf 139653010145376) (lf 105015777091735) (lf 105015777091735)) (lf 6241755205) (lf 130857723322538)) (node (node (lf 35736342732825) (lf 13422862408) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311931) (lf 188022327394326) (lf 1071986469257216176))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 57727112241189) (lf 92369177608216) (lf 57727112241189) (lf 57727112241189)) (lf 9445602264933327044768) (lf 123710025195727)) (node (node (lf 86321931657363) (lf 3359031) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 116561118134336) (lf 7449485359) (lf 7449485359)) (lf 40136939708425) (lf 1612349146650951718)) (node (node (lf 120407060603027) (lf 3178861) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136297) (lf 6376005711) (lf 130307900350637)) (node (node (lf 8265006124671624773776) (lf 16644087928) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916399665309) (lf 136903762043081) (lf 1693423836756508728))) (node (node (node (lf 1286289) (lf 3326221) (lf 1286289) (lf 1286289)) (node (lf 128104447402121) (lf 109962437656616) (lf 128104447402121) (lf 128104447402121)) (lf 46734412161093) (lf 9371954918370892693662)) (node (node (lf 47832447000599) (lf 3490115) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416622121) (lf 136352864600136) (lf 35737416622121) (lf 35737416622121)) (lf 114912455598217) (lf 57731273269289)) (node (node (lf 10537361557) (lf 3506553) (lf 10537361557) (lf 10537361557)) (lf 106115288719529) (lf 8781650092566125297862) (lf 17114718439)) (node (node (lf 29140078370853) (lf 14228185172) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956063) (lf 9150593986187708924056) (lf 8389501021))) (node (node (node (lf 1433759) (lf 3408153) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 117659824472116) (lf 102815948431523) (lf 102815948431523)) (lf 8412670170696942895236) (lf 141302345474265)) (node (node (lf 7895918115861830975622) (lf 3391829) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1387141674337476644) (lf 128657222615126) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 129206509478091) (lf 15638241449)) (node (node (lf 6375858207) (lf 1187845) (lf 6375858207) (lf 6375858207)) (lf 9150449853405433495704) (lf 186923151433748) (lf 16040927409)) (node (node (lf 8412526040113556504708) (lf 17046757502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866527) (lf 68725718605909) (lf 1153061708313116862))))) (node (node (node (node (node (lf 548883) (lf 70927023841377) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 12080783412) (lf 30239724216359) (lf 30239724216359)) (lf 9371810785588483047582) (lf 68725987057693)) (node (node (lf 139273) (lf 3277083) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 128654940913716) (lf 129205167055019) (lf 129205167055019)) (lf 56629748359235) (lf 123709622460577)) (node (node (lf 18143619768341) (lf 3359063) (lf 18143619768341) (lf 18143619768341)) (node (lf 103915996881045) (lf 125358956118106) (lf 103915996881045) (lf 103915996881045)) (lf 129206509461699) (lf 136904835670185)) (node (node (lf 10671579287) (lf 11274616837) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 14564368581) (lf 15906709713))) (node (node (node (lf 303109) (lf 17249018049) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 15301640209) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744825) (lf 53332690001999)) (node (node (lf 1220629) (lf 3522857) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 109963645616186) (lf 15906218155) (lf 15906218155)) (lf 118211393151171) (lf 15638241445)) (node (node (lf 6789122479188201341064) (lf 3375461) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855785096552431766) (lf 139653278580836) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738507) (lf 68726792478821)) (node (node (lf 87046200935750735069642768) (lf 14630469637) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311917) (lf 122060287959238) (lf 2040021))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678582308) (lf 119856968712216) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1450199766641705027) (lf 123710025162911)) (node (node (lf 99516339658901) (lf 3391803) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 126456722931776) (lf 11879702695) (lf 11879702695)) (lf 12101532530700077023240) (lf 130857454854310)) (node (node (lf 120409073868947) (lf 3211631) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 100949364644900102929465414) (lf 69826438324327)) (node (node (lf 1306066984232058915) (lf 1187847) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 864795044787617948) (lf 123709622493337) (lf 1153058409375531192))) (node (node (node (lf 1417373) (lf 3293455) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 125355600674856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 97926681079912863791333380) (lf 70925010214945)) (node (node (lf 87421443301523) (lf 3375433) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702701) (lf 123159530176596) (lf 11879702701) (lf 11879702701)) (lf 8560262142083443769540) (lf 15638257893)) (node (node (lf 14832378013) (lf 3391869) (lf 14832378013) (lf 14832378013)) (lf 136901614297241) (lf 12396644407632502292496) (lf 140203773485287)) (node (node (lf 88255274378863047984037892) (lf 15033491552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405471) (lf 122610245001371) (lf 8523735135)))) (node (node (node (node (lf 1335429) (lf 70927023611969) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 12483436602) (lf 56628540137507) (lf 56628540137507)) (lf 35738356260897) (lf 123709890978005)) (node (node (lf 1187977) (lf 3359011) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 102266795671606) (lf 1417261) (lf 1417261)) (lf 47834057990211) (lf 9445746397716005191840)) (node (node (lf 10330428900450345598984) (lf 3490135) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1499191) (lf 14630748250) (lf 1499191) (lf 1499191)) (lf 1053955576194228418) (lf 61030211084363)) (node (node (lf 14966579351) (lf 12214255621) (lf 14966579351) (lf 14966579351)) (lf 104466222637210) (lf 14832803989) (lf 15906513073))) (node (node (node (lf 1351813) (lf 3162371) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 15704342545) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197728441) (lf 69825498701855)) (node (node (lf 46732801122323) (lf 3260721) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 123157785346106) (lf 15906218149) (lf 15906218149)) (lf 7896134315035445444742) (lf 1892455)) (node (node (lf 7969822190145161576584) (lf 3539301) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772813353) (lf 139653412798566) (lf 31339772813353) (lf 31339772813353)) (lf 15906513101) (lf 68726792429613)) (node (node (lf 123708011454623) (lf 15301640197) (lf 123708011454623) (lf 123708011454623)) (lf 95507501207548606221221916) (lf 122060220711062) (lf 1745077))) (node (node (node (lf 110512261243017) (lf 3260681) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824421) (lf 136349643374616) (lf 97318121824421) (lf 97318121824421)) (lf 111063963566275) (lf 140202699612375)) (node (node (lf 7822122132367603810436) (lf 3350935) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 139650862661696) (lf 12819226795) (lf 12819226795)) (lf 119311039013063) (lf 130857387475110)) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (lf 66524816023593) (lf 16040730831) (lf 69826438291503)) (node (node (lf 93469629776035) (lf 11275395112) (lf 93469629776035) (lf 93469629776035)) (lf 35738356244535) (lf 136904298930329) (lf 1024059))) (node (node (node (lf 9961593105864873607174) (lf 3195157) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 11275305000) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 117111747289283) (lf 12987084341976450596896)) (node (node (lf 118208171548823) (lf 3195211) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751766697) (lf 136353669906516) (lf 106114751766697) (lf 106114751766697)) (lf 8560262142083443769480) (lf 15638257865)) (node (node (lf 8117414157133615939732) (lf 3506557) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288604825) (lf 14027432137) (lf 140203773485231)) (node (node (lf 99517413499043) (lf 15436144742) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117047) (lf 120960977551514) (lf 14093889002892771967038)))) (node (node (node (node (lf 1597575) (lf 70926620958785) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 13422960712) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 96718788228421268288176160) (lf 121510733455517)) (node (node (lf 1204243) (lf 3309861) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 123157516910646) (lf 4094042157) (lf 4094042157)) (lf 98531217785703672605851654) (lf 1876069)) (node (node (lf 119307280507029) (lf 3211615) (lf 119307280507029) (lf 119307280507029)) (node (lf 1396146674501730326) (lf 128657893703776) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 5436448837) (lf 130307900137643)) (node (node (lf 35736342749209) (lf 12885426181) (lf 35736342749209) (lf 35736342749209)) (lf 1548349) (lf 52232641372183) (lf 17248690353))) (node (node (node (lf 188423) (lf 3227907) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 1187964) (lf 1384489) (lf 1384489)) (lf 9445602264933595545776) (lf 105785658228184424664121374)) (node (node (lf 46732801187861) (lf 3473717) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 136351925076026) (lf 3288719403) (lf 3288719403)) (lf 8486466157489704943750) (lf 1612349146718330918)) (node (node (lf 102815008792731) (lf 3506535) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953558553) (lf 16644014200) (lf 35737953558553) (lf 35737953558553)) (lf 8707854109071898132676) (lf 15906726093)) (node (node (lf 123708011454617) (lf 15704342533) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187757) (lf 123709622509769) (lf 1693423836756508728))) (node (node (node (lf 368669) (lf 3244301) (lf 368669) (lf 368669)) (node (lf 97318121824393) (lf 100066832859176) (lf 97318121824393) (lf 97318121824393)) (lf 46734412128323) (lf 140202699579599)) (node (node (lf 47830433718291) (lf 3522881) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 125357748158536) (lf 16040583343) (lf 16040583343)) (lf 119310502125705) (lf 57731273498665)) (node (node (lf 6241361941) (lf 3424633) (lf 6241361941) (lf 6241361941)) (lf 101717107974313) (lf 14966972615) (lf 17114718443)) (node (node (lf 29140078338083) (lf 12483354682) (lf 29140078338083) (lf 29140078338083)) (lf 35738356211743) (lf 9150593986187843240088) (lf 876635))) (node (node (node (lf 1302663) (lf 3211543) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 105565196386356) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377215173) (lf 123710025179297)) (node (node (lf 118209782145171) (lf 3211601) (lf 118209782145171) (lf 118209782145171)) (node (lf 7084346957107568115856) (lf 123159664394326) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12175256455500821782594) (lf 128108608430249)) (node (node (lf 2080595991) (lf 1105925) (lf 2080595991) (lf 2080595991)) (lf 7084382990303170461848) (lf 1744981) (lf 16040960233)) (node (node (lf 6641602578041397330052) (lf 1015815) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105015911309471) (lf 53332555817037) (lf 140754603065566)))) (node (node (node (node (lf 873787397950718084) (lf 17249067233) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059377319) (lf 14630469649) (lf 100617059377319) (lf 100617059377319)) (lf 106115691421873) (lf 995415378645057692)) (node (node (lf 10134659219) (lf 3309863) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 136351656640566) (lf 7315365933) (lf 7315365933)) (lf 127007083520195) (lf 1603338648727093284)) (node (node (lf 119309428007063) (lf 3408225) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642742935) (lf 126459138850916) (lf 105015642742935) (lf 105015642742935)) (lf 7315497029) (lf 1071986469458493610)) (node (node (lf 53328528777241) (lf 14227767301) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860085) (lf 1540282755446259734) (lf 1153052362329948336))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 98966247473176) (lf 26940786663433) (lf 26940786663433)) (lf 9445602263833815416992) (lf 140202833862875)) (node (node (lf 99516071190675) (lf 3408183) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 117660629778496) (lf 4228243495) (lf 4228243495)) (lf 44535120437257) (lf 131407277777063)) (node (node (lf 120409073885339) (lf 3195245) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136281) (lf 7449747535) (lf 15906676941)) (node (node (lf 8265006124671624741008) (lf 1015813) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557138605) (lf 119311441666201) (lf 16712016089))) (node (node (node (lf 1417361) (lf 3162383) (lf 1417361) (lf 1417361)) (node (lf 128105521160357) (lf 116559507521576) (lf 128105521160357) (lf 128105521160357)) (lf 55530505183301) (lf 1843297)) (node (node (lf 47832446984211) (lf 3227973) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737416605737) (lf 13422788680) (lf 35737416605737) (lf 35737416605737)) (lf 128107668906181) (lf 66527500738633)) (node (node (lf 12684861595) (lf 3539321) (lf 12684861595) (lf 12684861595)) (lf 106115288719513) (lf 1712209) (lf 16040911055)) (node (node (lf 55528357437477) (lf 14362001415) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705591) (lf 1794139) (lf 8389500989))) (node (node (node (lf 1695903) (lf 3424537) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 119858847760436) (lf 129204227498147) (lf 129204227498147)) (lf 8412670172895966150788) (lf 123709890961569)) (node (node (lf 7896026202252887867526) (lf 3424597) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1387141674337476628) (lf 136353804124246) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 120410282221763) (lf 128108474212521)) (node (node (lf 10805829787) (lf 1089553) (lf 10805829787) (lf 10805829787)) (lf 9150449853405299277976) (lf 186922681532436) (lf 17248936145)) (node (node (lf 8412526040113757855876) (lf 10200743953) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551833775) (lf 53332555767885) (lf 1153061708313116862))))) (node (node (node (node (node (lf 548899) (lf 70927023841345) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 12214255633) (lf 56628003282983) (lf 56628003282983)) (lf 9371806279240076607646) (lf 68725718556749)) (node (node (lf 270353) (lf 3211553) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 136351522422836) (lf 129205167022243) (lf 129205167022243)) (lf 47834058006599) (lf 141302345441441)) (node (node (lf 13745439023113) (lf 3408215) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058213) (lf 126458467762266) (lf 12685058213) (lf 12685058213)) (lf 129207314800843) (lf 9150634525732254580904)) (node (node (lf 12819095707) (lf 11275378728) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 14564368533) (lf 15906709681))) (node (node (node (lf 565253) (lf 141303956119745) (lf 565253) (lf 565253)) (node (lf 127005875298467) (lf 15302008932) (lf 127005875298467) (lf 127005875298467)) (lf 106115691323553) (lf 69825498701911)) (node (node (lf 29138736029715) (lf 3195179) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025453) (lf 116560715481146) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 128108474179749)) (node (node (lf 7969714099905612644488) (lf 3391845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 104465886920854) (lf 128658296356966) (lf 104465886920854) (lf 104465886920854)) (lf 15906480331) (lf 59930565189709)) (node (node (lf 123705863954589) (lf 14630821978) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311901) (lf 122060287959190) (lf 2039989))) (node (node (node (lf 79790579942186610048679940) (lf 3178761) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826474012186542088) (lf 125354526933016) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13356277955) (lf 140202833862863)) (node (node (lf 117108525703317) (lf 3178813) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 128655746220096) (lf 12819243183) (lf 12819243183)) (lf 12101532530700077006856) (lf 1071984270166769830)) (node (node (lf 837756402579759250) (lf 3285391) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119913) (lf 14027448523) (lf 61030076833871)) (node (node (lf 11208532131) (lf 1105937) (lf 11208532131) (lf 11208532131)) (lf 851282596235411612) (lf 119311307448473) (lf 1040509))) (node (node (node (lf 1679517) (lf 3326223) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 126455112319016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 112713432342723) (lf 12987084341976450695248)) (node (node (lf 100615582834835) (lf 3408201) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751783081) (lf 125358553464916) (lf 106114751783081) (lf 106114751783081)) (lf 7969930299079227113608) (lf 128108608659657)) (node (node (lf 12684861589) (lf 3416479) (lf 12684861589) (lf 12684861589)) (lf 106115288703145) (lf 114912858317001) (lf 131407411994831)) (node (node (lf 95119098552483) (lf 15301640199) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117051) (lf 122060556427466) (lf 8523735103)))) (node (node (node (node (lf 1597573) (lf 70926889590881) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 12885426193) (lf 56628540203047) (lf 56628540203047)) (lf 70922862583869) (lf 123709890977997)) (node (node (lf 1319057) (lf 3391779) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 105565330604086) (lf 3288703019) (lf 3288703019)) (lf 56630687883331) (lf 9445746397716005126304)) (node (node (lf 10330428900450345582600) (lf 3539287) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 34638307581975) (lf 139652607492186) (lf 34638307581975) (lf 34638307581975)) (lf 1679437) (lf 7449960491)) (node (node (lf 14966841503) (lf 12214902838) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 14295802005) (lf 17248886993))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 8486322021408760414342) (lf 15704662122) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115557105825) (lf 52232909938719)) (node (node (lf 29139004497941) (lf 3375413) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 125356808634426) (lf 15906349229) (lf 15906349229)) (lf 8486430125394151096454) (lf 61029942616103)) (node (node (lf 7969822190145161560200) (lf 3359079) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339772813337) (lf 136355146301546) (lf 31339772813337) (lf 31339772813337)) (lf 14832738501) (lf 13429720636300764741676)) (node (node (lf 106113677893785) (lf 15301910628) (lf 106113677893785) (lf 106113677893785)) (lf 95509714830349899919622172) (lf 123709622509781) (lf 136354744402100))) (node (node (node (lf 6198790635083801870468) (lf 3326217) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 10201563160) (lf 101716168335525) (lf 101716168335525)) (lf 1613893) (lf 122610245099679)) (node (node (lf 7822230220957683957892) (lf 3375425) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 116561655005256) (lf 16040452267) (lf 16040452267)) (lf 128107132035271) (lf 1908841)) (node (node (lf 2214830101) (lf 3252619) (lf 2214830101) (lf 2214830101)) (lf 66524816023577) (lf 13893198023) (lf 13503584176538450182190)) (node (node (lf 1351717) (lf 12080701492) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 136903761928345) (lf 1040491))) (node (node (node (lf 1302673) (lf 3227925) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 139649252048936) (lf 1400875) (lf 1400875)) (lf 125907840311491) (lf 12987084341976316379168)) (node (node (lf 118209782161559) (lf 3342667) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879686313) (lf 14228095060) (lf 11879686313) (lf 11879686313)) (lf 8560262142083443753096) (lf 15638257833)) (node (node (lf 1302559) (lf 3359103) (lf 1302559) (lf 1302559)) (lf 136902151184553) (lf 15101206733) (lf 140203773452495)) (node (node (lf 99517413531813) (lf 15704342535) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117039) (lf 122060489179290) (lf 141304358887647)))) (node (node (node (node (lf 1335443) (lf 17249067257) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 14228267092) (lf 96218610196643) (lf 96218610196643)) (lf 96718788228421268019740704) (lf 123709890928845)) (node (node (lf 1543675923) (lf 3162407) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 125356540198966) (lf 7315267629) (lf 7315267629)) (lf 98531217821735768159698950) (lf 59930162274341)) (node (node (lf 88520954929289) (lf 3277151) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437260579666835849238) (lf 136354475212896) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6241787981) (lf 131407411765419)) (node (node (lf 53328528793625) (lf 12885991488) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026805) (lf 188022797295686) (lf 1153052362330144976))) (node (node (node (lf 319495) (lf 3326211) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 17046683665) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933595545760) (lf 105785658223678075989245982)) (node (node (lf 83417800140907063963435012) (lf 3506485) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 12483264570) (lf 3288719399) (lf 3288719399)) (lf 1646665) (lf 1612345848116068390)) (node (node (lf 120407194837147) (lf 3539303) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524816023607) (lf 139654620758136) (lf 66524816023607) (lf 66524816023607)) (lf 1695823) (lf 15906726061)) (node (node (lf 7084274890716363292816) (lf 15704563818) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187741) (lf 136904298930391) (lf 206716776947768))) (node (node (node (lf 630829) (lf 3260685) (lf 630829) (lf 630829)) (node (lf 101716168335497) (lf 102265856147496) (lf 101716168335497) (lf 101716168335497)) (lf 55530505150531) (lf 140202699579551)) (node (node (lf 30238650343447) (lf 3547567) (lf 30238650343447) (lf 30238650343447)) (node (lf 8781505959783715651750) (lf 126457259802696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311039013061) (lf 66527500755017)) (node (node (lf 6241624093) (lf 3449251) (lf 6241624093) (lf 6241624093)) (lf 101717107974297) (lf 16040714439) (lf 16040943823)) (node (node (lf 55528357404707) (lf 12886007872) (lf 55528357404707) (lf 55528357404707)) (lf 69823350956087) (lf 9150562459341049888920) (lf 876603))) (node (node (node (lf 1433735) (lf 3277079) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 109963242962996) (lf 102816082665643) (lf 102816082665643)) (lf 7822338331541218279556) (lf 141302345490641)) (node (node (lf 118209782210711) (lf 3342673) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 125358687682646) (lf 1482805) (lf 1482805)) (lf 12175328519692063703115) (lf 16712016101)) (node (node (lf 4228112407) (lf 1089543) (lf 4228112407) (lf 4228112407)) (lf 9150449853405433594024) (lf 51132995510293) (lf 17248936169)) (node (node (lf 8412490009117514285188) (lf 1106044) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551866551) (lf 68725987057755) (lf 140754603065534)))) (node (node (node (node (lf 1089541) (lf 17249067201) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 14630920282) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421857) (lf 1008927826794610844)) (node (node (lf 10403094675) (lf 3375401) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 12214829110) (lf 11879686315) (lf 11879686315)) (lf 118211393167559) (lf 13134568226422339960868)) (node (node (lf 119307280490633) (lf 3440993) (lf 119307280490633) (lf 119307280490633)) (node (lf 104465954168998) (lf 128658162139236) (lf 104465954168998) (lf 104465954168998)) (lf 7315628109) (lf 129758144315562)) (node (node (lf 53330676293661) (lf 14228168788) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977645) (lf 122610110881943) (lf 1153052362061512880))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 57727649128487) (lf 100065759117336) (lf 57727649128487) (lf 57727649128487)) (lf 1597507) (lf 123710025195679)) (node (node (lf 117108257235091) (lf 3424567) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 119859653066816) (lf 7449468967) (lf 7449468967)) (lf 12101532530700077023300) (lf 128108608413863)) (node (node (lf 102815008776339) (lf 3309933) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542185) (lf 6375989319) (lf 15906676909)) (node (node (lf 8265006124671490523280) (lf 1089660) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557138589) (lf 136903762043033) (lf 16711884985))) (node (node (node (lf 1679505) (lf 3211535) (lf 1679505) (lf 1679505)) (node (lf 128104447385737) (lf 117659019165736) (lf 128104447385737) (lf 128104447385737)) (lf 55531042054213) (lf 53332690051153)) (node (node (lf 47832447049751) (lf 3342661) (lf 47832447049751) (lf 47832447049751)) (node (lf 11215841098488869093392) (lf 139651399532616) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 128106595131529) (lf 66527500738601)) (node (node (lf 14832345243) (lf 3187075) (lf 14832345243) (lf 14832345243)) (lf 136902151184567) (lf 53331750412361) (lf 16040911023)) (node (node (lf 55528894308389) (lf 14362402902) (lf 55528894308389) (lf 55528894308389)) (lf 96114251522628260181950494) (lf 122610379350219) (lf 8389369917))) (node (node (node (lf 1695919) (lf 3490073) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 123157382692916) (lf 129205167038635) (lf 129205167038635)) (lf 8412670172896167501956) (lf 141302345474257)) (node (node (lf 7896026205551489900678) (lf 3473749) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1387139475112755220) (lf 14362312790) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 129206375243971) (lf 16712016073)) (node (node (lf 10805829783) (lf 1187973) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 1531274456545656852) (lf 17248936113)) (node (node (lf 1368103) (lf 10201735192) (lf 1368103) (lf 1368103)) (lf 140200551833759) (lf 68725987057749) (lf 140203706269886))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 70927023808609) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540153895) (lf 12215001142) (lf 56628540153895) (lf 56628540153895)) (lf 1581121) (lf 68725718556701)) (node (node (lf 401425) (lf 3244321) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 12080611380) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630151028807) (lf 9445746397716005191888)) (node (node (lf 10330428900450345598996) (lf 3424599) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12685058197) (lf 128657491050586) (lf 12685058197) (lf 12685058197)) (lf 129207314768067) (lf 1925227)) (node (node (lf 14966579355) (lf 12080021509) (lf 14966579355) (lf 14966579355)) (lf 105015911211163) (lf 14832804037) (lf 17248919761))) (node (node (node (lf 1122437) (lf 17248821441) (lf 1122437) (lf 1122437)) (node (lf 127005875364007) (lf 15435874321) (lf 127005875364007) (lf 127005875364007)) (lf 141300197744801) (lf 53332690001951)) (node (node (lf 46730922074131) (lf 3178801) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906250925) (lf 117660227125306) (lf 15906250925) (lf 15906250925)) (lf 127008023044291) (lf 15369543845)) (node (node (lf 7969822190145161576596) (lf 3457381) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515577) (lf 136354877866086) (lf 1515577) (lf 1515577)) (lf 14027432133) (lf 59930565189677)) (node (node (lf 106113677910169) (lf 15033171973) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810925) (lf 118761685827734) (lf 1876181))) (node (node (node (lf 79791760533807327459983364) (lf 3211529) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678582280) (lf 126454038577176) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13624713411) (lf 140202833862815)) (node (node (lf 117110136316053) (lf 3277117) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 136352327729216) (lf 16040468655) (lf 16040468655)) (lf 114912455614661) (lf 127558852591782)) (node (node (lf 981871590655615122) (lf 3309935) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119897) (lf 14027448519) (lf 61030076833839)) (node (node (lf 11476967587) (lf 1187975) (lf 11476967587) (lf 11476967587)) (lf 864795044384964764) (lf 136904298930377) (lf 1024107))) (node (node (node (lf 1679533) (lf 3522835) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 128654135607336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111478853827) (lf 12987084341976450695200)) (node (node (lf 118207768879251) (lf 3457353) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702697) (lf 126458065109076) (lf 11879702697) (lf 11879702697)) (lf 8560226109437932765320) (lf 128108608659625)) (node (node (lf 14832345237) (lf 3441021) (lf 14832345237) (lf 14832345237)) (lf 106115288703129) (lf 14027448521) (lf 131407411994799)) (node (node (lf 99517145063587) (lf 15301927012) (lf 99517145063587) (lf 99517145063587)) (lf 106115691372719) (lf 999920078253801626) (lf 8523604031)))) (node (node (node (node (lf 1204359) (lf 70926889590849) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 12886089792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 96718788228421268288241712) (lf 123709890977949)) (node (node (lf 1450129) (lf 3457315) (lf 1450129) (lf 1450129)) (node (lf 4094009387) (lf 109963377180726) (lf 4094009387) (lf 4094009387)) (lf 56630687948871) (lf 9445746397715736690848)) (node (node (lf 88520954929301) (lf 3195229) (lf 88520954929301) (lf 88520954929301)) (node (lf 1396149973103861798) (lf 125359358771296) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 5167996997) (lf 13355938164705535279146)) (node (node (lf 8191210140627843104918) (lf 12482723845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103366643761306) (lf 990910679573102740) (lf 17248886961))) (node (node (node (lf 1105927) (lf 3195139) (lf 1105927) (lf 1105927)) (node (lf 8486322024707362447494) (lf 16644186232) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 141300197728417) (lf 69825364418639)) (node (node (lf 46731190542357) (lf 3391797) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 126456320278586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466154191170060422) (lf 61029808136231)) (node (node (lf 10404368998033204142098) (lf 3408231) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279136309) (lf 15704490090) (lf 66524279136309) (lf 66524279136309)) (lf 15906480325) (lf 13429788191944845393964)) (node (node (lf 123705863938201) (lf 15435874309) (lf 123705863938201) (lf 123705863938201)) (lf 95509714816837451367415836) (lf 119311441764553) (lf 2039929))) (node (node (node (lf 7379382255801213173892) (lf 3178765) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 139648178307096) (lf 128104447402149) (lf 128104447402149)) (lf 46734143692867) (lf 140202699612367)) (node (node (lf 1237015) (lf 3408193) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 119860189937736) (lf 12819226791) (lf 12819226791)) (lf 114912455614601) (lf 66527500755045)) (node (node (lf 6241394717) (lf 3375481) (lf 6241394717) (lf 6241394717)) (lf 66524279021593) (lf 14966972619) (lf 13503584176538449985582)) (node (node (lf 29139809902627) (lf 12214919222) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956091) (lf 9150593986187843240136) (lf 1040475))) (node (node (node (lf 1433745) (lf 3277077) (lf 1433745) (lf 1433745)) (node (lf 25841543503907) (lf 100067638165556) (lf 25841543503907) (lf 25841543503907)) (lf 117111747322053) (lf 141302345490653)) (node (node (lf 100615985488019) (lf 3440975) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953460909) (lf 139652204838996) (lf 12953460909) (lf 12953460909)) (lf 1663051) (lf 136904835915977)) (node (node (lf 2214846487) (lf 3383707) (lf 2214846487) (lf 2214846487)) (lf 136902151184537) (lf 15101206729) (lf 140203773452463)) (node (node (lf 125905692598437) (lf 15704580202) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117023) (lf 1810525) (lf 141304358756543)))) (node (node (node (node (lf 1597587) (lf 141304358969569) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 14362001425) (lf 100616656707747) (lf 100616656707747)) (lf 96718788228420168508112928) (lf 123709890928797)) (node (node (lf 1812127763) (lf 3211559) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 126456051843126) (lf 4094009381) (lf 4094009381)) (lf 113812943986883) (lf 1603340847951945796)) (node (node (lf 101715631349911) (lf 3318163) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 15033401440) (lf 105015777091751) (lf 105015777091751)) (lf 7315529805) (lf 130857723322570)) (node (node (lf 53330676293663) (lf 13422362629) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026797) (lf 188022797295638) (lf 1153052362330144944))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 17046839422) (lf 22542605918217) (lf 22542605918217)) (lf 9445602264933595480224) (lf 123710025195735)) (node (node (lf 83418980732527781374738436) (lf 3522869) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 139650460008506) (lf 4228259887) (lf 4228259887)) (lf 44535120453701) (lf 13208364209916567142438)) (node (node (lf 102814874558611) (lf 3391851) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772715033) (lf 17046683772) (lf 31339772715033) (lf 31339772715033)) (lf 5436465223) (lf 130307900350669)) (node (node (lf 8264866511433774596240) (lf 16643981317) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399665325) (lf 123709622509721) (lf 206716307046456))) (node (node (node (lf 9887797121271134814212) (lf 3293453) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160359) (lf 105564391079976) (lf 128105521160359) (lf 128105521160359)) (lf 55531042021443) (lf 8265145767599913156766)) (node (node (lf 47830836387863) (lf 3457347) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 128656283091016) (lf 1450033) (lf 1450033)) (lf 128107132035269) (lf 66527500754985)) (node (node (lf 10805813403) (lf 3473785) (lf 10805813403) (lf 10805813403)) (lf 136901614297269) (lf 16040845519) (lf 16040943791)) (node (node (lf 55528894275619) (lf 13422878792) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956079) (lf 9150593986187843141784) (lf 745531))) (node (node (node (lf 1695879) (lf 3375385) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 116560312827956) (lf 129204361732267) (lf 129204361732267)) (lf 8412634141899923931268) (lf 123710025113761)) (node (node (lf 6715326495144419672198) (lf 3375445) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33538661720085) (lf 126458199326806) (lf 33538661720085) (lf 33538661720085)) (lf 120410416455883) (lf 15638241481)) (node (node (lf 6375596055) (lf 1106053) (lf 6375596055) (lf 6375596055)) (lf 9150449853405433594008) (lf 186923151433796) (lf 16040927441)) (node (node (lf 8412526037914533249156) (lf 17046683655) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551866543) (lf 53332555816989) (lf 140754602934462)))) (node (node (node (node (lf 73733) (lf 141304358772929) (lf 73733) (lf 73733)) (node (lf 127005875314855) (lf 15033171985) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744829) (lf 1826911)) (node (node (lf 10403111059) (lf 3408169) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 139650191573046) (lf 11611234469) (lf 11611234469)) (lf 127007486189767) (lf 15906709733)) (node (node (lf 101715631349897) (lf 3490145) (lf 101715631349897) (lf 101715631349897)) (node (lf 104465954168982) (lf 136354743648356) (lf 104465954168982) (lf 104465954168982)) (lf 14027432139) (lf 130857655943338)) (node (node (lf 53330676293657) (lf 14362001413) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977629) (lf 119311441649815) (lf 1153051262549885104))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 102264782405656) (lf 26940786647049) (lf 26940786647049)) (lf 4765294659) (lf 123710025162959)) (node (node (lf 99516339626131) (lf 3506487) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 123158187999296) (lf 7449600047) (lf 7449600047)) (lf 12101424440460528091144) (lf 131407143297191)) (node (node (lf 120407194820755) (lf 3342701) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542169) (lf 7449731143) (lf 1067481769849749676)) (node (node (lf 1335331) (lf 17046683653) (lf 1335331) (lf 1335331)) (lf 864795044787683500) (lf 123709622493385) (lf 141303956054201))) (node (node (node (lf 1286277) (lf 3244303) (lf 1286277) (lf 1286277)) (node (lf 101716705222793) (lf 119858042454056) (lf 101716705222793) (lf 101716705222793)) (lf 55531042086981) (lf 53332690051105)) (node (node (lf 84022336846697872777953286) (lf 3227975) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318524526761) (lf 117661971955796) (lf 97318524526761) (lf 97318524526761)) (lf 128107668971721) (lf 57731139051561)) (node (node (lf 10805813397) (lf 3219847) (lf 10805813397) (lf 10805813397)) (lf 101717107875993) (lf 53331750395977) (lf 17114718415)) (node (node (lf 55528894341157) (lf 14630469639) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405495) (lf 122610379350171) (lf 14020102025498287898684))) (node (node (node (lf 927837191354318982) (lf 3522841) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 125356405981236) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 123709890896033)) (node (node (lf 7896026205551422750854) (lf 3490133) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11363464596172608667668) (lf 139652339056726) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314784459) (lf 16712016041)) (node (node (lf 12819112095) (lf 10200743941) (lf 12819112095) (lf 12819112095)) (lf 11584834534455803985946) (lf 14832836821) (lf 16040730801)) (node (node (lf 30239321546787) (lf 11275477032) (lf 30239321546787) (lf 30239321546787)) (lf 7084410014100092207262) (lf 53332555767837) (lf 2105473))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x248a483cbbb0b2922864aa890690fb2dd42ca483f92de240a41ecba3124509060678ba9136e2f1406c898b04820d3c1a3834d1306261c4c98c4f137e31145f2821f124a26ba120cbc501b2262c5d489b7019e25e44b9802300422f5c4df8241130e0bf4457883912a21ed43ff883d13262dfc1f587f70fea061c2ab8b6500fe26cc16887d51782263a120cbd7137e09043da883d189e264a41ec80f137509065eb89bf0202008400f895112b2090441c883f132623e443e8c05021a266c0cf89a7132e306c4dd424187d630044c380230042007c4a8895712b220e441e883f115e228443e82ff021a0e4c0c8831f064a0d640fe898304820b5c40e843697671224358499792f225cc00e831f064a0d4c0fe8983009a2ecc37086dd0d9a265c4d585bf0ade2efa5e2cba9136e033c5e28327068e0cec1a689871316264c6258c01131e304c5ec4bc5819e2ea44db899f178a264c5e987b50ffe2fa45ebc7c513752f4e01280230042254441c88af11f20bf42bd89870f56266a5e2c021003e2f4c3da87ff1012204c4df89a7178a19045f5810d135e06445ff4bd3804a008400f895112b220e441f88f910fa15ec086899b033e2f5c4d3492597f61ec44a88839124a314c5e94bff8f6e1b545ff899697f30d945fc4c0f9082256a5e2c87910fa20e441f88f912b21ed44098bc5134d2ff61b28c0e90cb246441bc06b106e21925e2cbfd18612ea60678c59064e2ea44c58c371326312c5e24c5b828617b261dcc3b0af9246e47c8965123531663d28987004600843d1899b05fa22d441f88ff1809315e0a1839098ab1cec03448a39082228a5f4c9bf18262fa25d4c32d1751314e01280230d3531460fe8324989f0fac6004b45968a22c2626c4890d69312e1ef831e9893087c3614c4787ea0e2a622c8011375310e3298c418eda1fca61fc4a10d8130f6167807e987723ec3368c399076247261bc33f1751233e61a88ce918b23141d64c3592ca22ba619c6d50f6d30c6602899a985f18dc2d24c2d92ca249244ecb59113930ae4ac8c29924221f2466c8b912de2332613c83b12a530964a9895511a1308e40787b4984306342014c1f8c821fda440c95f11012fa64bc89730fea1fdc32a865317d12dfe5bf83eb07be26fc3e8898e96ff25e44b989bb0f921f2c3e289a3131e26fc1c88c1d0fee0c941648b7e983b0c7c215838a98371f2c3e2898f07ea26fa60cc83d1141305e3248c158a0a17b2609c3e5178930463ac87f4981f0bc42184c0d85e210e2605c951181325944b14c07843e0c82602c025004215ea601c3e516a130061a8831e97ff16cc2b7868e97fb16b432085a49767008c00f8bb304892fee3678bd297f30bc421d4beb8c821ed43ff8bea97ef20e44a887b497eb0d841904bf38a0e17b25f8c60b0bd12fbe42088b697db0db45e34beb8eb21fca5f4c76100fd2f9e4b288af05f92f961a9832097c720fc47f4be18af6249e493894b11f92f7e49088b497bb259447c4bdb970e22ca5ecc7d1137d2f5e2d685a50c8218dc4df87cf13452f561b281f104c525b64b7896c97a71ea44d54bd18d622f3e5d1894e979b0094011869b17972e5c3db4bc98c9616aa5e3c2f104d12f164c787cb13752f0e4a787b49133253444c4bc1864a25e44b983f307e201fa5dac4a117692ece5d988a0977f11cc2764bbd891e16542a086b09777241c4aa89709773217c46fc94d11bd2ede24484c0976b16bc2d34bb3907a255c3db4bb19086253c3db4baf8dd62eb63ac879c97572e544574ba98f4a261a5d3c39b05f12e96195820705fa1ad44568ba392de24b2159c45d0d3509ce1598272973b15545ce4ba1850a1c7a5cfc7510e3d2e76169807e973720543f94b6d96da2c4c3e38b1697331d7c3f94b97924a2e564b289509727037406d8b8e9723252c4984b8f841608345a4cb49000d2e2e099838a96df0fe432a87fc96db2c5c5b68b6f05060a1413e8a2113c626a43e287c916322c04283850509fe006c03f80691716050c1fc816907152e361c5818d0bd12e2e5b68b6f05060a1451089e313521f143e48b191602141c5bf801b1713050c2f44b87907a249a5c2c0d906212e0e22e857696ef081c1874b7596ee240a5b6cb6d16ea2dbc141827d1442278c4d48b170f922c040a0813b16fe2d9403485e5170314c438b4b75970217b45ba4b8196de0a0c5ba8a2113c62db45bfc6510c9e01fa5bec839115e0bea5bdc7530fe92dde42188f696bf001c0ef8b5e96df278c5108b6716322ddc5b2871f16de2c5c3e48b010a0a01fc5bcc3f707212dde5b38b1916de0fe41c84b6f9442278c4d48b6f02b62dd40a08b7116ca2db25b8c7190e3e0ab4292806896df28844f18b7502820e245b7871f0a0a2c5c03f87c516e12dd658087c9162d2dce16781ca96e30fdc58c4b6f830a28844f182d300fe1da45b6cb6716312dae3a9871896d307f40e681ca96cf1f1458b4b658ed61da403f485d90ba214602b883190622142415c82b000d2d8e283871c96c3001c5afc057105625744274b5d861e2d6e4a78b5992de22e25abc85b12ba23c25aac50516a7193c2f24b5187620e2a5a7c497169b14042254b4b870e17a25a4c06b105e257c42e4b4790ba01aa5a2c83b12cd2d0e223871696830d045464b3f951a2cf61a58a5296772ce4546834114dd2ce6197833514e5) (ReplayFast.packedGroup 6 0x11fc6684d4d83b20e7417c4d1b80d6037c430894510e9249e2bb89270d353346067859892c70fd4192492d8122022c23f848912c51eee3378d1b1452186402c805d0bde1e8c30e88210f4228943d28a030f462854048808f011a1a3c3dd85cb0b8e27f450980b109121b442bc88f712de24b466886b09a37016402e8d4d1a35353e3a886c09a9b324c3748091011e1d446a648fb92aa23ea6a6c8210f3931863b187f290f7255443d466f8cde28bc30c8d4d0cb620846304d4d8cde28bc02c805d1a371e8c30e4cd38da63452337ca190cde34025e8c7a714492efe3a18d0a91832354460493197a2332a337ca3312622884406866e9263186440d8c770fe519be30c805900ba18745df87b112ae252c498866f0e821d6451486b108fe15fc2d148b9802e027c469466f8c3228cc02c805d0c3a2efc3d8894f12de22e43fe87f30792207450787cb1a36282c1fa857f140e19bc2d24bbf8122023c3668bbf14521d643cc8d4d0d821cc42508cd314492efe36786d5144a284c2d78bbe9a9b1e9c6584d4b8e421d0438c4d4986d610c26a3c4891a8b16543588d43972224225d8cbb1125933ee36686ff19f53506048808f0e421c8c3cc875114592efe36686d5177d34fe40d868e977f284c048808b177d33ee67d86b297bf1ec45cac9930aed23fe47f8bdf05f523e62bb8b9511f134f63a88c929a7703641998ce307aa33f41884d3986222e4c187485f90be01aa69bc4890b3134d65e887b09a6731cc5074d31819e048a697ca1d0f9228ca4a9c19f1026199c4a987b89a570c44693cb5b0f69247e490891e9817005c0a188d292c71394509483998161f7a337c0cf0621186e40c808f011a0fac1ae84388c33340430c861b00e201b441c866f0fde207432b85df12c5349606780a092c728cc02d80590f560f1c1c5896090870fd43fa48398bde186c30c8a191a0234944218a0f1466024404787a3145e349c3ce8c7512a220e44b18d2b074234b63d58a029a4f31dc5194c758d9a1ec2421ca3310860f944b0c7cb1415210e6938a071466023c0468439086e0c9c1c98d2b12c231d44218a2f11720db41b787f513fe27f43ac80d91452081c1894d2b8122023c3ef87c70e4234a651687530f35349e51983eb0fea31de3a98c769a4b28cc30d8d25145e2034510860b0f92287230cc6191a0134963d1861a9a47254c3d84d2187920c3a68fc3c90fe9337e23f8cde9a3b1d043fa4d1b811a022c1938335069a281c4fe80ed0b6204aa30cc05900ba190432586189a330dd406383789a2f077434c4925924a22e268ac1dd0d35344e374879c9a231c8434b4d0f974623da5dccbb900d5343605882fc9a17081c35948bd92aa22f2684c1dd05f22f6c1594d078ea21c5a682c0ed06b604aa63dc0b118f61eda681c34d0f69186e30d8d01946e33fe3e28a328c37017402c861d0c76186a67ec90b124222fa67dc20713fd33e6244845d0b2a2dd42bb4c73811e0234193833b18e533de63d87b498730d340cf87b50cce254e61c895299eb18ec679c7c5146d31e617e8c79116921f643e857899e30e840ee82fe99df11fc2724ced8f4a28ba675c7a9144933a62cb8ce7907e253a672c6e10f6d338e06c859699bb337417d4ce18c761a3266fc7410d61337641f88ac99b711fc2734cd9832a19aa66bcbd30d3133565cb869899a71b6c5094cd18e821e72469c50b0bd9210642088d2999f142c2f54ccd8e861ac2665c6cf0f613326047808b043e0982663c3510875331622d86969987114424084c09983036465fc3cb062132f610386b499771c9422f869690ef22e44b788769973270c4bc8081014e02bc5b04cb7833202b40834cb5800e225c417c95f105d32ce0ce885d90ba01aa658c091011e017402d87590e7e1e62657c2970522105a656c08f011a0d041978c73141d32ae058857a9953067c3354ca7872a1042652c1fd0d65328e1a08ca1872a0be264fc70109cd32760e687210d31326e2cb8a18909f213c02b4c99864e1eda64bc1dd056532563258a18992728b43e38a329923023c0468327065e10c41ef8a06991f0d1c3da4c8d87ca10da645c0b10af1322636d8c8788ba1a5a642c9510f61320e40d8a3699031e9c50a482d97c21a5a415c82d105531fe3d48a0298fb12242ca4c7398e6281a63dcc7912b131760478c5c98f32f8c2bc4c778f8e28b263ac32712ce20ee41d89530f6931ce1f5843898e3117434b89270aed23a64ae88e88783111c290847a877f0f0403183be98df0d6410f826898db1d74635c2230d8531a61ac831c96ff12a45bf4c678a5a11d2632c52d08f5318e3ae879c98c302340488a19144216d43474c5f8eb228a262ec05b00ba024439f879e98b30d0c021810c988b311456a86df14c9311636886d314b130de2d284cb0b5530c62a885450f39306e1f687fb8ec21fea609c75f0ace1e72607c3eb0fed2ffe1b581b302552fee2e4868e97ef127c3604beb8ade1a425cacb950f6d2fa637586c2932f265c3db48b7916e303c3d94be585e210ca5ecc34117af204c3da4bd3972e1ec25e2c1e7178308541334bbb92e22ea661387b091cf252c4734b7f8eb61b02457cbf7115d2d9637686c2936f11fc36549af8eb21b0a4d3c1fd061d265e602899397ba25424c5cbdd0af9261e0fe83209207210c481859493071d4c5cd492592de)) (q (ReplayFast.packedGroup 6 0x165c4fcccfd062527d623784e493e3062c07f404f8116013a1a4c34914a60ccc51c434986920cc451e49ef802a0b24143805b001d27ae54a89d514dd279e52180d91521274e30c861113a5278e079831e93c31f243e58aa88beb23842fa895c93bb00a4016858e93b301940a249d7807e00f436549c5838e27124eac1dd174d274e2ee8613139201a24e7c33d139b077417c49cb8a0e112a4e4c71705461c7a4e3c19f0692105a4e2c29f03e526f60ed8698934b1b4c6aa49778d9e2f3200dc9a1003525ce4ce897292df26544b74965931a25924afc9bd12bd25764d4895c929b26e44a6494b9382252a4a2c9b5128924ee4cc893a9243262449049179302245a487c9b1121d242e4d6890a91df261447748eb932223aa470c9a511c101fe4be807e91b325f446c48d792f6235a01cc027007100be4ba802e9197007446540518056369a027c02700a10136013804c8093009c0274031810600c2022c0830089011e0418048806300c4023404580620112024c031009101fe4bb807e8027004c03f4011802201fa007c00f00fd006e4ee801a92e7276400d496f93aa006a4b2c9cf0035257e4fa801a92bb278c00d494d93e2006a4a5c9f9003525164f7801a9277275c00d4921939a006a48bc9c90035243e4f5801a9217279c00d48ef9396006a475c9d3003523864f0801a91b3271c00d48d7938a006a03ac075003501ce039801a807f00fc00d403d807a006a01cc039003500be017801a919725cc00d407780ee006a01dc03b0035015e4658056800f232c003484d91962132035c91700d521564a28854906b251441a48d5928a2382455c9451155212e4a2884a90672534419486d929a21b2424c94d1091230e4af893a914b257c487489592be23aa448c95f1149223e4af889090d7257c435488d92ba2252438c95d10e121864b2886091172594461485992de216204cc8d5013121fe46a887e90c7248443148679242242a221c94b0885070e4a581c28a8723bc2a1444391ae110a431c8d90885070e44781c290c322340e148599116070a04cc867013101ae431806a90ab2184035405790b2015a429c85300ad20d642a8056800f20d400348339066001a6f4c33b1bd1342636f8d0898e31b446384b9380662e4a5c7c035171d35ce01f8d7298f70d1c63d4c39902630e265bc33f196d30761fa8c1c9b570dc46d54da186e236826b3c35b1acd37b63698d169837207460d4cad864e32b2611c3351845038601980e085bb021c16e41a1810a06820d1c085034502de01080b683c3008c0f041e38046078a06fc03301bd084601a8210841f00d41074213806a084a248c0370921125601b8494892700dc2494463804a118a230c02508c1011e00f8046808b007c02245638112158a2b0c0890ac1012600f8048816b008405a4da7853e369a6b2c0911ac9319e0168c6698cb00b463244b3807e12ca255c03f095512be01f84ae896300fc25844ad807e12b223cc02d08f1014601c80508ae302442b840c980520322065c0290195033601480cc85e7023c17941b5811a06d20ddc08d0375013601c804c837b02340de404f8072013a139c28d04e506de04681b6973b00fc5ce40f7807603da07cc03b01f103f601d80fc81f700ec07d422f807a08ba114c03d045103fe01d80fe88eb00b423a41fb805607ea0dcc08d037108b601e822c846300f4118422b807a08aa23dc02d08f511de016847688fb00b423e41f9805607e20fac02b03e907de01581f683e700ac0f94d8d811a36326d4c0291b51354e2908d52878300b41e04deb8b6a168a6f4c0d91a55379e0f381ed051137960cf833f0821378e0b4861d1bc3019c1e34ddf809604aa6eec5050bc9376e282871c9bb31a3434381b30ba9375e2ab85490f3937563cb854b0f3d36766ce83e51b291d9628287650e2d374e02584ea9ba314142ac4dcf865a2e126e6c04b0259372e3548dc9839a35c26e3c7130bd525560a0838a91632554458493792ca24da6e2c1570869370e13a82d49b83061c1c54dbf8e661cd40344d9d9b26367242dc85b00d536f627c87169b7718ec3fb4db98c3e1fda6cecaef15da36743e38b7b15d136de3a0861f0ff136d615f82bd061d02b605683a905f5215e02b891710ad36ce2fa8ae08d071a0c3cf4db18f2e14ac3ce4daf830210e2417c82f000d20c602b88311151236e02b846110a6253446d4dad856e0ad41874dab8e0617343e14da9813a05640664da7838e07e26d2c04b0245368e0e483889b43012c2e6812a9b3f1d043fe4ce999d21ec26cec81d1b29366e2b08b5796ae01aa6ccc2850711365e1c981cd05f136565778d938f8a2bb26c8c64b0ff9363e23f8d889b1b05ec0ab81b69b171ad45e787b09b13156c2724d87903a1fda6c2c7fd1b071d043594d81904e15bc3ce4d7f8c4a165a6bec56709cd35ee1c8838902b62dc262ac73d18a935e6035885b114d35de10f831c9aeb1b5424487b119ce166a6b9c4ab0a8e15543cc4d718f6a35be5d582f89adb188c33585370b2935ae36787b31ad32f3c35a4d6787d203a418f4d658a5615c26b1c3cb061d30f601e8c3c9ac31d846afc3f70fe9357617387610f39356e0ee845d124d35661fe86550fed35560ee8d551a2d355e4f8807e90b7257442d4d5597b60be26a9c4470a153546358883d0d2d25064ae894099a3) (q (ReplayFast.packedGroup 6 0x1f2c4c84f819f0213ce40e87f4888311042794f91850601fa20cc029004e107420c81229f1f1b244d84f8d98fa243a7c5c0dd0b2d3e2640e87f29f0f339c6714f85906a231c1d54f83828217b438a83909f033cfc006800b00120fbc40e87f70ca2257c004800d00163dfe3e488e09efb20343da4f7b87de361a733c5b101ed0f361e68e669ea3033c0768f509ef3144c28a85769eef0554208814f029a15e20aac15502a215e27bac5bb0b493dce3b7807e9ee3086c1f383229edf0f2c4c84f6d85061c627b5c12513013da61ea830e9ecf003400580090ca21f4c4704f6589ce24ea7b1c57505f93d863da894c9a97352c4a24f5f8eb61b0a7a3c02700563d1a7aece8b13613d6e36e8cd583ba33543d94f598fea1fdc3b0875f1eaf191c03f4f55819e3d4e0c881229ea3165c4d04f4f8fea3cfe3b08f3e9e9b17a44704c5983ba316417e4cd3801a002c00486e90dfe243c66988ee9e97081c1214e9d8052009c74e4f498c6e17a47818c2e9e8f0bc41354f378dea3cdc4d64cdd816233746714f45825a04a40be81b89e871f444c84f41833e322c48d86669e7f1d7c03f4f3d8f8e260c4a24f3b87ca3ce640c87f69e6f003400580090dfe1bf44778d0913313cd622f845716c12dd66718b7519153cce2a785ea9e6300a401381a701d2048a797c1bd036a19cc0bf87f69e5b048c795c18103713ca639583a30fbd1ce60ef86988e6f1ce439b80689e4f0194031873e9a8716646a186b49e4b1bf42764f23891a123c5a44f21827617aa78fc7310f293c7605888ff0af53c6e22284b29e3303645274f1786222df65be88ba9e2b0e4415083c69e270e2c15083909e230c4478083d310b53c3e1fa83889e1b1f2c5b68aaa9e172884008800f12b93c262f485ed02d2148c0344b5f83ae2d7a783c6530eda1ff2782c5fd19ed3c0e0c180f69e030c4415d83129dff12042cc4efd843e0d8413340a5814a0bea77dc45116c13be602584e89def1b743d94ef58022004c01d4ef3836604b2778c4850b293bbe1a28e5e9ddb1d443614eeb85de10da774c9510f653b7e4138ede9dcf0bbc3cd4ee58162323c5d5cbab05f53b8e2cb8ce70f693b8605588328c87132422284768c7f190c31f8e608cdf0234048866f0d1939d673a81dd14453b7e0d9835b0869186676f808d012218643484d05836616dc6824edf811a02443474edd806e00cc2cc4edb80ae23d276cc8a111f6165c08185789c9f16ec7274ed784021aca76ac4470a4211da769c48909793b4642488529d9f12042ca4ecd833a054c3334b45968a0bea765c72b10a13b2606785969d833b042f24ec790da02da762c3951bc93b0e02184c09d83061c2f54889834221544444ebf8cd614543334ebd844e1b2a75dc159013a032275cc7a716413ade36b820716ba1eca75ac55d090a130a759c72b13793ac6060816a9d5f145c42e4ead8a3e15c2755c399033e1042754c459098936ce501800f0026004449041738f4e2bba097c5fd1b65025e0b98097025d3a9e0bc8623168d3a96369869a915f22bc17d4ea3802223ba750c011129939263008e489d3f02542cb42418aba19aa00fc021003e09040844e9d81da04a274dc1cf16c13a6657587a7163d3a5e742837d1aa93a5605585789d271bf43e14e8790b63a1c5a34e9188be2172747c85b168e396c67b857708be115c42780a9105d3a3622e84c09d171bac61f4e8988ba2f7a743c84f08a620ba742c7d1166d3a0e72d8c8a98b322d46148be31166239c058804308ba2e0c62c866109893a0642d8b4710be20cc4278e5b08a539fe0e482869cfb02cc055884f10a620ac42482011cf700c41224e7995960f2c54f4e7791fe15e273ac083010e0922739c2b9057a090a738c7b512a22f7442d885f168e213c72d8453106639be0558cf688a7114c2bb4e6d88ba1a72735c45d0af9233e0588de5119e0bea734c27b0e31399e1ca8e65832e1042455c12f110622ac16e4e6381660bea730c013001e00f272fc1dd0dba22de45b82f89cbb153c6a94e5b8bfe17ec4284e5981da0d6c18f4e578bf6392272ac6df0565394e3978057127d394625b86649c9f03b42d24e4d840a08045a44e4b8ab61992724c55f0cc9391e076831e9c8b240c4a74e438aba2172720c869016d38fe37186c09c7b0d143da4e3b8d9a1a6271cc86d10a538de28e884e943b0224042866a88c72874009800f00222382003c463000e237271ac1a1106a2222719c5fb08be15da63cc0b118f138c6718834b06822942718ca57068a29ca717ce2f06720d145374e2f94a20cbc52949cf872a273a716c2770e3538ae3298655002538a62a4855309d5389e1e58399081d38961428d7a89ab135426d87989c471f1c4a24e2181b2166a51cca3914a60d3c51e4a3986760ce451c4e1f95321c8c54a4e1d830e051a70dc34f0086092270ccb230dba29b270bc2cd05a2072a70ac2230d95384e1428dbf0e3138466df87169c1f01f42a7871f13920a1a706c6eb0d81382e3e587c7156138262a9854f0895381e01f803b0b4d38160c580fc9c07154c2594e018f921f1c5834dff879e0f6c5464df99bf237f65988723164537ee0c381449bf31a5c5914df78e461a5a6fac697121537ce5368b2b197a2a7a6f8c0790cb137be03b80730cb1369e3ba87810e2d35563e587c5156d33f60c580f8979b) (ReplayFast.packedGroup 6 0x6e42c889a9047226044c6899506520bd44bd8061001a002c00e800912be0f1c40883a112fa3cf42de85bb0b6225344cc899d184617f44a8894f12b639bc5ee8c09186a2d6442087df05f2398c18884110532065c2bb80e108b221444394f3d9f2e265411c8981131a0ca40148027001a002c0048125019e3cf44a683111182256c6114f3d801a002c0048f3c9edf1db47b9497d9f2e26544c68061001a002c00483c9079623ac1c48f6f0ff9068e004800d0016068c00d8fbb138219044af8239130216dc4be87c911c230bc2d180eb10361fcc5ce8c1e9f730b2438c4b7991320842443c2830e3d17d616984028a2b3e5c4ca898d00be0034005800907920f2c3fb87f511d61914323863b1f99103602f800d0016002432286470c76387403f88e10fa61f5c4a288eb03b30a0c5bc41a38346073e7dd89c1102e0034005800912be1f2c3e387c911d62514470863b0fe61fdc3b4876b07f201fa0d4cf97132a263402f800d001600241e483cb11d61fdc1c5863b1c39068e2fa899d131a164432d823913023e5c4ca8329001a002c004894d035217244cc8fbb138214543db8951129e256c61a8b591082398c7da81d907a236b420681a3110a221c42481ce881b00340058009081a10527dac32907a6037418841d99f2e26544c683290bea2674006800b001225342c88239130206a42e48fbb138214543db8951186a398c4a7883f12ae239c4cc897b12ea3ed44238b47090a16542cc853901b612f42618459089e01140ec8e9b9d520be20ecc97b12ea00740ec8e9a9f6b3e5c4ca898d065217d44ce800d001600244a68591047226040d485c91f76270428a87b712a230d4731894f107e255c473899912f625d400e81cf108a212442d84850b2a166429c80db097a11642278853105e0e740e982f89cc70e7c73141cf8f6e25445ee800d001600240e78ea98742257a28ac999001a1b3436a89b10eb21b0425586450903206c3f941cf8f6e25444ab8c3511ce0bec17c80ab12f625d400e8481105e073c0e980451d5112064bd801d089e12042bb84bd098214547df8044847b0b5c0fe802700561b3411e8265130930963da8c2508213dfe3178ef09d5321447bc8ea8994f0ca41e58ca69edf0b3403f8769051124064c685911f2e2654194800d0016002406780ff03060c440c483cb0d030e2c47541a9801a002c004894d131a164411c89811f2e265419482f500c2017c014802712be0f1c1d0880f1846253c4ad8b59108206a409280cf01fe060c188818907163dba0d4c23913023e5c4ca898d0652018402f800d001600240c881a908220f241e583d511d627041c58389028e18ec3fe87f7059a1a041448ddd00fd22d64a7883f12ae239c2448c7d097a187c2ad86868beb08e44c0800d001600242e1895f13ba182c7bf4239931a17d44d482390bde0024006800b1f2e265419488b5129a257c7e989731d1a268406c83a11202323c4a88957129e30d44738b59107e029417c80ad06223c0418983d3038217bc74689a112f625d40168029003a163c3d385bf135a26640ef86db1dfe20bc4198b4710a612147da4e8d805a00a42d6858e98f718dc61785ab0b6611fc746899892032654006800b00121036407895e847300340058009116a25344c682f51f2e04041bb89950652009c0158fb9133a02c463d8cf70af21b3447b890116b22fbc17d82fd081a0c3c0fe82391fab099c4c24fd3901e0e847724fb98bea26a4006800b001222d44a6898d1f2e2654194897b12ea00b4014801d1f722384305895f0b1e203c1d085bf0b5a1e9c6478999134226b44a8894f01b2302461a8b59107e1f7c79482f9014a02b41898eff0e5207045b04fb9801200340058eaf8f92257a2fac00d001600244af800d0016002445a894d131a3e5c4ca8813191e256c4208959123e254461a8c09033e196c19482f512f625d4030805f003a0e8405683c705f2379465783c907960f441e988eb07120e2c75786010bea21440a08b471f72388a757c19f102625ec4ba801d18721f7c33685391d5d22d64c68f97132a0ca4006800b001222d44d4895f1f3a3f461d080b10bfa39da120c62304813f3670e807f059a0e427a4c753051123fe05888ff191522d64c68f49134203647cb89950652003400580090f421e8c4af89ad133a0e840588f1d19ba0bec30f88ad116a2d645f18c290622322c08383d50bde06444e088170d153d26080800d001600242da87a3133a3f342f7895f0bf23d244704fcd9f2e2654004800b001a257c1d0898d065202c417d88b517c63f34006800b001239ac7e8893a98b302c462c4fd18dfa3eb27e7c10910ee0c4a7e6c7a113593f2e3e289c09f4b172c7d24fc986de1734749c8231d2539560ee8e549f8f1bfc7a34fc58eba0b243614fc384521b0a6fac9ad001a002c00489b50e4637d27e0c7c512bd3efe0ec88509f2f3e5c7dec9c11f771f147d54fb98a6a3e427dbc1410bd13ed622d851509793ece1b58ef29f631ed47d7cce70b313eb601680270ade16cc2764fab801a002c004895e875b0eb47d4c835118d3e9e5ee857a9f4b0dbc7794f1d801a002c00485cb0b8e245c4cc845d1e393e8e3d289b89f431f444e04f9f81b202c478b4f9d8f4625ca779c029004e3bca7cdcf4313813e667a389849f2f3e041f28009001600347cac95f1f27)))) (q (q (ReplayFast.packedGroup 6 0x260417a8f970052009c006800b0012078c4758001013204c445f886704220fdc1fc807f01fe049409185cd06e21efc3e0899904523cfc3f9861f0aa631f47c742119f2e0bd40d18009001a002c0f188eb0002026411c89810052009c108848b00f20024006800b03c623ac07089f10306395c3fe448b826222fc4338f9705ea068c004800d0016078c4758001013203844d08239130200a401380ff024a048c2e687bf13321fd43fb8f6f0c3e3e32098cf9705ea068c004800d0016078c4758001013208e44c08029004e04c4108c1250f7a048a098c0e113420bd47cb81308133018402f81b902fe12fa000c009001a002c0f188eb131a068c4d4823913023e5c4ca832905ea018402f8029004e253440987b5129e256c5ac8841000202641e4821111aa0492108c009001a002c7cb8995034626a44a68813131a03844d083290f6a253c5ac82f50263018402f83c7120102664c681a3047226047cb89950652017c01480270622033c34081248003263407089a1034626a4006800b001225347cb899510260ca43da8959123e253c41f8b590472260417a8001133a02641198375042204c41e88203061d04c67cb8995131a0ca407089a1034626a440987b512a230d46a68e63129e2d647da8959123e2f74004800d0016078c475897b12ea00745a38e711cb621440ff8f79061e0c4c0988664842300a401386231ada3d542cb4099834626344d4800d001600244a68f97132a204c19487b512b621044a78b5901320f446d68ea9081d02664c28f97132a263419480e11342068c4d4800d001600244a688130f6a254461a8001133a398c4a78b591f6a256c420809906220c3c06d884b0422070474d42118f6a253c41f897b12ea007473886230b2a3c8c2458cb50421212e1ce82f90d930a44207409981c2068c00085cf096a3e5c4ca898d065226844d4800d001600244a688130f6a26744a78b591f6a256448f883f03c623ac4bd8975003a026406d830d0262165423f86c9121e3c8c2478b47118626a4006800b001225344ca88130f6a254461a8c0917ba257c1d085fd0f8e0be43ef857703ae074c28d872c8d9326a40168027001a002c00486f309ce156c33284938bfa257a120c21d0d9104c61e488130f6a255c5c88061001a002c004861f0c42164c470813113621ff47b7876f0ec6050414483908263367c35c40999f2e26544c6832901c226840d189a910261ed44a88c351cc6253c5ac8fb512b6210441f8bdd12f625d400e83130b2e16643108ea70c46220442f813111be02641208577087e2e3c249424192f6007432f8e5b073a32bc17c409981560262000c98d1f2e265407089a1034626a4006800b0012253440983290f6a253c5ac8fb5107e08e44c0897b12ea17144cc884b07a221d4120800101b60c4c2cb85990c4612245bc885e8483204c3da895b1082256448f894f107e254461a897b12ea09047538ef1168d09062b9897b12ea21ac75782411af225f2757c19d081602dc17d497d90d615cc006800b001225f405b8ea905f525f6029839f05ba105a43ac2f51f2e08cc1ba8009001a002c0f188eb10960f240d182391302018402f8029004e21d4067812311ab06e425fc17b097d21d6004800d0016212c1e4898d01c226840d189a9129a3e5c4ca881306521ed44a7883f16b20c4c10389b10b2e187c3ac87fc909726340d189a9001a002c004894d1f2e265440983290f6a256c420894f16b208e44c082f500be00a40138311019e21a4425823306ea048c340c191037205fc0bd868090d3204c1cf819d1849212e7cb89950ae6003400580091d5203844d0898d1f2e265419481a31352204c3da894f16b20c4406d830f1f6a256c420895711ce254461a823912f625d417d840f047a36b405b886910de216c42580451d69078e006800b0012078a070c00d001600240708f9483c71f2c4af40e1931a00340058009047226047cb8995034626a443a80eb12fa267403c82f500c2017c0f18185030e05ec0a088e10be203841ea89c10ffa0f1c030800b1e920e22070c00d0016002411c898111aa16f44a68f97034621d4075897d133a26344ca83291352204c73782f50052009c091837504661ed44a88c351cc6256c4208959123e253c5ac895711ce2f742dd899902da164418880e1061d078e7cb8995131a0ca411c8981034621d4075897d133a0034005800911aa16f44a689a910261ed44a88c351cc6256c4208959123e253c5ac895711ce2f742dd899902da164417a8029004e3abc1e4818d07f205fc188830f1382048c1ba87cf046623842f485ef1cde03860f1839d01c13abe17a8f9700c2017c25f4e5780c2002c7a483908d033e5c4ca898d0652003400580090822329c1c9868091ab3e5c11c8981034621d4075805f004e00a446a497d80be00a401385b111ab049479585a4911f3f044e048759f7a0024006800b12fa192c439ceaf11c112fe1e3838a892b0a0c1c844599da20112070c97b12ea0074070887310ea396c428884b11aa157c72b845908a6011441784bf041614f424a41e3834626a47cb8995131a0ca42088197081e164411c898105ea00a4013800d001600240678125024616f42dd85b106ea25344cc899d04661ed47378951129e038461a8b5910e60be4187888f0522070411e8e8903c525f67cb81a300be) (q (ReplayFast.packedGroup 6 0x78c3df890f117e1ed44a7883f005600b433086a90dee266463e861f12be00043e287cb138223ac46ac3f511871ff43ba87f6917f003400580090f4225344af80010ffe203c406880112de26a44e083eb1eb1078e006800b00121e844a687a912420d041a2896f03c6261243ac009001600344af80010f921f1c3e587c511c2251447589c10c961d4c419c3f50ff91986004800b001a19844af47bf801a002c004895f005a00ac37186a90cc31cc43e389b48917067c0588106856b0b44115423d84560c920d4c81d035108e64cc8029004e26842ea85cf091206cc11acd310b31078e00083590df23d1a0d4c3eb0fe9038615d80e08347070417c40e1856a103a000c001131222fc245800d001600240f1894d0352263411c800113123e5c4ca802700561ed44a7895b16b221040d1840f08220b5c330893b12022684070870110ea09ac0fe83690f7d03867cb8995047206a4006800b0012078c4a680e10f6a256c42081a30822198449d89011342253c5ac88d5081e08d414a8959123e20fc4a88bdd12f625d400e88ef11860b644ce823d12fa26042e489a9032e20cc42f88530c46145c28e866490670034005800903c625344c682390f6a25445ee894f16b220fc7cb89950352256c42081a3082208d420782950cc224ec46a8901134223bc16c88c3133a08f44be86dd12ae30640008975003a21244368031016a15ec34a8457048a07fc419497d8352263411c8f97132a25ec4ba801d01b2064c67183150b3214f40ff885b1c6e3a1a480c0e11f2e2654006800b001216ec2d98917033e26a246ac1a9131a0034005800901c208e418880d101b626042dd801a847b0034005800903c6253411c87b512b621044a88bdd03523e5c7bb8994846b0034004800b0cc224ec11c8f97132a06a40f1894d0f6a256c42081a3081e0b5c4a88c2d11aa07f411e887511de08d434c4875804e00ac38082648cc308e4006800b0012078c4a687b512a230b436d86611202331443a4901801a002c00481e3129a068c33086db04723e5c4ca81a90f6a256c420840f12a230b4148869890eb08e47cb899503520034005800903c625343da895b1082068c207866111aa0ad436d841112a230b44bd801d10ea053c42888a911860b744ce82351cd923564c6800d001600240f1894d04721ed44a78b5903520c3a330c00d001600240f1894d047206a44c687b5129e2d64187897b10ea147400e82391f2e26540d4800d001600240f1894d0f6a256c42081a3081e0a54208814f10a223cc45486db12ae239c15a88c305ba267411d845d098a130433085370ac521d6006800b001221d44b988c380021eac4c44875801a002c00481e3129a08e43da89510a732f745c141a38012002c006895f0fb6068a205c19f18720e8e33685390ac1068e7cb89950012002c00680011312257c1d183a50f5626744c681e3129a08e43da895b1082253c5ac895117ba30b40d4897b12ea007420587c50f8e32242bc857706220c3c4e089451276115c22f80950ea6214c41981a304163d7400d440b8012002c006800113120e4c4af87ab133a078c4a682390f6a254461685fd1352102c6448998881700044c4802900560024005800d061226340f1894d01c208e47cb802d004e16cc2e4856f1342245c1bc80d90e02336c7d841a98002262443a83930f562674004800d001626347cb8995079623ac1ea89c107920e2420581e3129a257c6118959123e203c03081a9135217f4333861f0ffa1d847a441a990ea0e4c7cb8995131a0f544e0881b035121d6006800b0012257c7118f97132a26341ea89c107921d4c3fa87fd103621d245fc7a9135921d6004800d001600044c487c113523e5c4ca898d07aa27043a9800d001600240f1894d079623ac4af8c2312a2302440783c90bfa1f7c28a87c90e420e2c47085e30e2d1f063d589728f7f245c06c83148a2b0e4c006800b00121f7c3e387c90e42251447087530ffa1944327807f03b20a0c2f1871a81c30024006800b131a3e5c4ca80e107aa27041e4895f0a2a1ff43a98e228a2b00340058009000226243d2894d0a2a26a43d5899d12be17f47cb8995131a03841ea89c100be00a4013861f1e5630e44c087c9024a238432589f08d031fd43fb87531e7e3d9c4da45159f2e26544c680e107aa270440d80e1131a3e5c4ca83d50a2a2702070c2390916038225fc6451ead122e00089891f2e2654006800b00121e944af880f129908e600089891f2e26544c683351f450386000898901c223044ad87b51f4508464bd8975003a1ad4359853f168e214422f86970a3a15da070c00d0016002407088d1184e3d840f1c0010f4a2622070c00113123e8c4c68311019e00044c48f97132a017c0148027001a002c00487ab0f52257c4ce89ad01c226a47be85fd12a22f746048f290346006c2d2861f1e5630e47b541a380023e5c4ca898d12f6007406c80db1eee15dc2bc813188be38e405a40e1800226243d489ad0f562674004800b001a257c4c68311019e0c3c7cb899512f625d4014801d00560384208841507260e941d1823d06121ecc4a88c2d0f92238461789a101b2036c4c0836911de07fc11a8f350d3503860678029004e00340058009032204943da891712a203640818bdd0036026461788e0813317e42bc40019f7a03844d081a30472) (ReplayFast.packedGroup 6 0x17c01480271e8908d63d1800b0012003461282350ac63a3211acc25001a0024005894d046a257c3e389451a0a3f2c00083fd07f601fc25f87690901341600480010f8a270418f8cfd10361fda612c00d0012002c4a68235122e1eac49089951352067c682895f083200041d08c2507920c7a682c9a9001a00240058235122e1eac49089950832078c4d68001004e00ac68283c90636257c1d08de511a2309c3dc86cd0dba3f52698c3f511d534160008009001a002c3d58235117e006c07a895f16f3002c004800d00c2017c1e38b78996b10640f189ad00021ee466586dd136235dc4c248bf80160024006806100be164407c81890306257c1e3838b1f2508d60f189ad0016002400687ab1242265420c80010052009c11a89b1117e170c4d489010246257c1d08d051aee32d2682cbd912b621040f189ad08320004013800d0016002401583c90636103c16b8261196b397c477497d8c42165a480c00100be04640dc817f063d22fe0058009001a017c0148027117d08d60058009001a017c0148027046a22fe096812913ba05f40dc85638c1621ca11ac1e3135a332c4a7883f083200a401385c30b8a16c44cc89a1091235ac0fe82350002017c08c81b902fe0c8a20cc00d0016002420c89730f4625343d589210ac60d044ca4563801a002c004841912e61e8c4a683270f5624841a38981068a26140f189ad004e00ac45f890f0d9e332c4ab8b9105e209840fe86b50ac617142d88999091226822b1c1e3135a00340058009083225cc3d1894d117e243c3678ccb12ae2e4419387ab12420d144c2802700560d1c4c082f104c207f435a847f12b2247c2b189a9000200b4014812d1d3a27740c889a10bde12243368d89127522fe193800d0016002420c89730f4625343d58921068a22fa2b1c5c31f65106620c89671142309c2b189b912fa34144808cb51cda2702682c00119b634124bec00b00120034193841912ce309c2b189b90f4a34c44904419864e00340058009083226e43d2892112fa34c648b8343067e26147e3896e92fb25f44e08e57120a10644dc8001120234141ef8f429a0b002c004800d064e1e94490800100be00a40138995067a26146dc8e9a9203002c004800d064e1e944908001063e033c07689a11afe26a47d28995067a2614480890f0dfe34c24bece57120a002c004800d064e10644dc87a5124225f44ca833d067e26144c08d050002017c014802707fa3a6c18d81231af204a274dc02700561bfc1334d4383c626b43688001063e0c7406780ed03fa26842448d4292fb395c4828327083226e400083eb10320c7c0678e9b01da25f44d04e9b80020fac0058009001a1e944908917068639b668289849caf002c004800d064e10644dc87a5124200047dd89c11cae25bc1f58819063e3a6c48b8343130a39b40c587f69d370c9c005800d0012395c74d896e856b002c7b782b49d37000479883eb10323d3a736c001064e002c00680091cae25bc1f5831d1032086c3fb87f50aae01fa72bcbdd0016002400683270f4a24840f189ad067a0cfc4c289810dfe20543e18dab0b9626644af89a91c73117471bc5fd0aed36e618d8123025205fc6bcc5cb0371352e28287550e2d34c60168027001a002c0048d7f0b3226a423f84891276171c2744d05864e000418f80cf1a0a268440a897c9a0b0004193831d04360c7c0058009001a1e9449080ed01ea245c03f833f0ca63ce44b74cb5864e000418f80cf0016002400687a512420cf41a1896f13023e9407689a9134235fc4e0881912fb36e42cb49018002009c01586f11df910662b1841912a1158e19381e3135a0004013802b199626c448081e3135a1b743d84419985a0c9c000806100be00a4006800b001200ac20c89a90ac626541a089890612257c1e185fd0f8a27041fa85148ac725f44c083270002158c65a8cdb87d60f7c7cd4cb580023cc4006800b0012257c5bcc7c70f921f2c3e2894511c223ac4e08389131b19847c84563801a002c004895f0ac60004030805f078a0f7c3e28f811381158e006800b0012158a4bec32700520034005800900560d341a3896f109b2624184856392be0ec47c94419929e20fc4ab8b910f5e15cc19381e3135a00040308029004e003400580090056106448786cf0ac625bc11c8917069e0d1c4c2898905e23d1c18482610e02257c1d881fd043626643e382870d66352c644456383c626b4367865b12ae2e44473832700520034005800900560d041a5834d131226144c0830912be0e4c4be87011332322422e8729131a1ac425e84c10a76158c022884d11e92636000800d0016002423f8489003603b42db85a692fb256c4208957172200040168027001a002c004802b04d6099c16b82e703fa1ad423f8413063e03b407489a100fe12242b48f6488270004014802707920c6c7a9841288330c9c0008027005610644ca834b12032614376821f04cd1066193800112020f9c1f4807f0eb6106445fc9850dda3d1a20cc00107ce0fa403f8327005200ac1a2834f1312260445f830906361062480c82700020c9c014800d001600240158d7711de0d147ac89890612257c1d88d54917f000419086cb019e11fc2548599134108e600080271a0a3bcc2e4823890eb17943dfc5570e2d19863b4864f0ff9078e43a89a1001a002c00487a1129a))) (q (ReplayFast.packedGroup 6 0x2f7425c899d08ba15dc0148493135100a625c899d001a002c004848b129a106420986cd0f72253c41f8045097e08e44d8802912bd00ae0a285e88053002c004800d008a078c4d6899908ba253420c86cd0f7225445ee857700023cc44a7883f0052009c0d981231ea2187c01586bb1f2600041ef8ede8d77078c4d684190f72254422e800b001200344908c2d008a0004030805f078a0f7c6bb8d1511dd00ae2f7805f00520034005800900560c241d8895f028a17e47a644bf897226740f189ad13321174006800b0012122c4a6841908261b343dc895117ba12fc4d085770bde15ec616804500020184014802b122e175442180b113120c241d8895f1bea32243908827116a26c411386bb050e1c62262cd5512bd12fe4cc84b9133a104c366800d00160024245894d0002131418f831d01ea03b448b81e3135a117420c87b912a230b4022805f005200340058009005624044c483090762257c0a28df5097e322403f8721130b0b447dc490183c626b422e84190f7225445ee8caa898b131402244bf88321ee44a88c2d03c6003400580091bea305c47085f917bd12e602284bf097121362bf85e8897f002c004800d0002257c3e588eb07be1f243e288e11382192c6c344b9808a000425f80cf097112fe02284bf120226a40008f31001a002c004848b129a268420c84130d9a1ee44a7883f1f7627041f5831d12fa213447049018b863bca426c00d001600244a68999109a000430f864f1aea01fc11389b0909b00041f58d86897f00340058009008a000442184bf19fa0c6c4af8d871f9512fe02280010973312c25f831e8917104c4cc8045001a002c00484b909163e72421c00100120c7419083e901f1122e4d481e3135a002c004800d0f4a248422e848b12522f8c24985768973078c4d6800b001200343d2892113323e9448b87a3133a11740588be1001a002400587a512421e8c4ce848b83c626b422e8cd28827266402281e3135a00340058009091626e43d289211f8e23bc36f87a3133a117425c89a91f4a245c05884130af512e60f189ad008a1e8c4ce845d0012002c006895f0f4a24847e388ef03ba1b7c2fe8926882723f45c38412891701147cc8045005200340058009005621344cc841903c626b436d87b912ae30644a88c2d008a0774209869903c626b40ee800d00160024390848b136a1c8c4af448b8012003400581e3135a266422e89730db60004245890f098a0c740fe8d6b09720912262ccdb000112fe1f58f9a89172664000800d0ea2353c36181fd0486091416b80431ae626042d88e9c8827078c68a89ac846b156c2734045891626444ca800b001200344808921072a210c4a681e3135a08d44ce84190002104c49d84bf008a32d418f831d12a230d44e782fb130a02c410d84c5130101164c8899500160024006890112420e540228843129a078c4d68419004e00ac1e487b51dde256c4c2884104d60b5c207490180c2017c014802b07860c2225fc045001a002c0048843129a106401680270ace139c23f849d093e268448787b519ce261a245c045005a00a4013800d0016002401584bf06122484480801b082624ec7d689a90916350c2b3849d09cd122e006800b0012210c4a68235133a265420c8001196a0c7c4ac8c290915350e00083f307e201fa209c045001a002c0048843129a08d44ce89950832078c4d68001004e00ac36d845d0f7225444ad8c2d108230944c28267043e09ac48782d705663e9c05882f71302104c6a14901897e002c004800d005600a41848921008a210c4a681e3135a08d44ce84190002009c3da8951129e30b441f890113321b6c612898504ce087c4878489130d240611a800d00160024421894d08321ed44a7883f008a0004480847f0b32261c06789b1063e0c84113849f07e601fa480c591000200b4014802709ce13a42b785670ba624044d48123019e03a47a88d7f00fe187c4e0876107e21ff24c3c41903c626b400085991ad6033c4c34d0583c626b42ad856f13321174769448b800200340058009019e03b424589168d03067c08344bf801a002c004895f097e3f2a28ac723136912fe004800b001a257c421894d046a267400083f5097e32d44d489510bfa302428a44c581d201fa25fc81b097d0116006800b0012210c4a6802b005201144c4830912be1f1c4a2805f00c20f0c11a899d0002131449d87c90f8a23844e083f5063a1c0437587530d0208ac3fe8da70bc60762262c1e3135a106436687b912a230b422e8c8908a71f645ef40458832003400580091086253436687b912ae239c60c8951186a2f7461681e3135a08d44ce899512ea007468289850e021bb44cc890f08ba1a5c159829903ae3e9c05580b1016635e428b851d08a613144158845008935e64bd8975003a214442788471056011424184c09a0b1b340f189ad001a002c00481dd184a24ec375890f1d4a117c64bc45703c626b40ee897b12ea007417e8d4d016239f2612c1e3192e26b2421c00d001600244af8419132a08d44ce884313523f2c0058009001a1e9449083a103c626b440b8f1d1e6e1f0a25fc00107ea1fd418e87f705a212fa421c00b001200340008029004e196c7dd89c11a0a26046128901024603a44af87cb11d6205479f88429a0b002c004800d0f4a248411a899d132a10647e8895e984b) (q (ReplayFast.packedGroup 6 0x77c17f420f8912035e3108594814b0024006800b10e602944d481e3135a00340058009000200a40228361129a332c4ad884106a624841af8917056a26544af83a11bca0f2406b820f134222fc0068009001600a4000804506be245c15a8995033e078c4d68361129a332c4ac891f12ae2e443678419005a009c19281fd04ae35ac359847f0e82139c2ad866b0c3e18943fe89c0841f26540058009001a24844d4895b1082257c1d08de5079200045bc85af01ea19342d240d7856a26540058009001a0004014804506a6248405289a906be245c0f189ad06c22534665895b1082257c1d08de507921aac06b8b7900f603d43268105895a16aa06bc999056a26540058009001a0004014804506a6248405289a906be245c0f189ad06c22534665895b1082257c1d08de5079210644d088bf091231446b540a583c626b4006800b00120004014804506c22534665894f107e255c5c88951186a1b3c1a9892106be245c11982b5132a1064185897b12ea007406b8e8d13ba26842df8999091235ac35882bd12be0e8405281a3041e225c44d882f1dfe2ef463e817700d5035e006800b0012158a022c23d13420034005800911de0ad44ca81e3135a00b40138045135208ec2b9823701ae2534665895112ae253c4ac8c2d11ce20fc48f8105122e174c0cf890112760acc2ca8d8f0cd50ace00680090016078c4d688ef047a268411d80d7129a332c4ab88e7046e25446168105122e240449d8573008a174c4d4802d004e187c31286211382144423f84e509d21e343bb87f281af08ec02289a9001a002c0048493047a26840068009001600040148363122e08ec1ab89210162106402289a9056a26540cf88ef063221e408380d301ae078c4d686d3125e24145de81dd12f625d400e8f41124e164c22b8e4d0d6908ee006800b001225cc3d18009001a002c4b988ef056a2654014841903c626b4000894d12be08ec1aa892103ba08fe1d08d70847722cc0144045801a002c004804510e508de0f189ad0da600a420c8001001a002c004889f1832255c3dc89b906ae0d8c490891701620c62108c0d30b31064e06b862d0b2d04160f189ad001a002c00488ef0da60ad44ca8029083200041b18355129a24846658f5b03ba254475282b3186a1aea022c1e3135a0034005800911de1b4c15a89950052106400085c1133a01141b18355129a24846658f5b03ba25444ab8c2d186a30644214045847a26840f189ad0bb6196c006800b001223bc36982b5132a00a420c8001122e22d41ab894d199625444ab894f185a2f7460c8b91107e2ef428882370d66064c06b8211008a07441228243020a08ec2bc860712bd08463a0874b1382066631d84808327078c4d68419056a2654006800b001223bc3698029000222d41ab894d1996255c60c865b0bb6245c11b82d9047a26845c886b30e8214444a7883f177a256c4208959185225445ee8c2d0b2e187c0c9823f033208443a5848113810b6616d81db048508fe11e89a103c626b4006800b001223bc36982b5132a10644bd8975003a041c08580af014e08ec20a8243057e0744791423b83c626b44bd8975003a0b6c16c823f1d221a6a0c9c61f000200340058009032618c40bc89c108221ff425f8d30846f144411e89a103c626b4006800b001223bc3698ccb12ae2e444a7883f177a256c4208959185230644a88bdd185a0ad44ca8419040a08040228597046e064c0bc810b0476105211bc205040201140f189ad0da625ec4ba801d168e3c8c45280a70af215ec4c2810708be08dc0cc86091d961a62022c97b12ea00740224511847a26840f189ad001a002c00488ef0da6332c4ab8b91129e20fc5de8951185a256420c897b12ea00742cc8d6b0d62035c06982051c9a2d1c22b8863112a1a5c288870b09e926160f189ad0af6115c369897b12ea0074084810d01ae034c0cc8e4d048a091c0ed82d9042122d600680090016245c11e89a111de0ad4014841903c626b4490837b01620c6447289011276171c45a49018da6122422e8ec2916b106415a800d001600244778921122e02c418c88e500520dec11e89a103c626b4369802d004e341479245c18c1627742e085c311671eac1bd423d847a3ef2421cea5184a1aee28d8c968917003400580090bfa1f0218cc1e3135a07745f3423d89160c6400086ab07ea192c11e431993221f444e08419056a26544c884bf001a002c0048029000223bc245884313120d5c4a68355122e078c4d68ccb12b621043d5899d12ae2e4447386d30d56017c32586bb116626a42d98999008631ec18c80f50fee051433c85e89167067c20883c9047b08f479f87fc9087264420c81e3135a1b4c15a8995139e30d44a887b913720034004800b097e1e8c4ce8d09127616e401488b317223e8435dc0010c96168c2d2847f0632367c35844bf801a002c004839912bd12e61ca89a489170024006800b10e50ad60f189ad00521064000800d001600241ae835106b2253449088ef1eb60ad47de423d8002002c03c80f50479104e07a8324856b00041f581e3135a0034005800912be1c8c4a2881d16f5011606b80d31e4500a602280011f7627041f5831f063a00a440e87f50fee062c15a4029808a00a43808f468473261411540298832078c4d6800d001600244cc84130d9a122c4a687b912a2) (ReplayFast.packedGroup 6 0x17aa5f0c5fd18e12de6048808f0e421c8c6944b738ea628b25b8c08f011a32325afc32b134919be50c86410cdd277621c83e50789275e047808b03fa081c4ff836d0dfe09a24d0cda3045126663d78591061627744cc840706ea268467f8b5f146d26863d58a330b2227741938a210f6a253c41f805900ba285430e859113ba0c9c046808b00de01b403885fd19ee028c09280cf01fe165c4be809f0c3e26824ccc591061627741b58a0f13ae1ffc409899893af01c4037806d0b220c2c4ee83691b660dac507832719fe28dc046808b13ae033c09280a314660e8417d8c3512a22f645108b5f903618624eec08d011601b44da49d7864e28cc3e38fb1145a274e23f8d4e9383023c045821f06be09a24dcc7ab142926d6096812b013603fa4d8c1dd1a5926b672287b4935320fc63e49a18bd2118a4cec4eb1e3613b24ccc619144126561ef899502b22d424cac7a900c60f7c1a88309063a0e241c581c902ae07d4125843093270bc43cb4991929e2d6418980db01b20c3c0ba89571722306435984891b6a3c8c42d81d1108a39ea3f3c7e70c65078e3e38c0917ba17f42bb8e950166078c3ef498d850a1c724c4c3b7077201a24c3c8371291261638882ab16e610624c0c3f70ed61ff24bdcba30d6125d62e8804d09cd24fe326813f0bd1246e298816900d123862b785bf0d0d22fe37688b7843a1b0a45ac729198922ce1f787f6914b1dbc44fc3ed0fe9226e5038011001e004c4b24897911e2b244048b36911f20044078aca8d3b2b2455a8d6315390096376822880470094011869c8e5b30d46048bdd06820e841088e950f8e35c42298e6303c70a640f1851b00ae24fc39648739e6617a2423c0b30e6e246c2bc484393fa0044009800f122d1f06194830e8e6f06742ff86668193059406442b383be0aca385c43f0b2900060008f088c7f000431f46bb80023bd2316c0010e6d181e0008e608b83000470945638002389203ac00100e914560008dee8a23000470844bf8002274a039c00100e500ee000803a80ef000403b403d800200f2249c0011c0d00fe000803e891700044eb44818002315220cc0011af508de0008dbe80d30004034410d80022dc2023c0b1033e08dc0868e83108e011a206c091011a33821d3c5250a150d6e2e2812486af1484284431985ae099218bc29f050d0b6e0af843684770cbc45b421187421f7a0f1c45f08ae2d7a052c001007a00fc36686cf121e1d44362406180c2017c03f80a4839f166429e859680bf1a644de805e814b39345a38243052a214203fc2051ce61aca030c1db00bf07445b0404583ba0bf2006c3590645002e06c81068013264c2bd400180020034005800912be3e5c4ca880f102226e40e789a8805b02c405240298dfe1f0a00ec7671ed90006004800d0016223c004800d0016078c4d68001005200744c0835512420d7c47781dd06b626541b1894d08321b743dc8951186a328c4758c2d008a26c4030805f07ea1d643fe895f078e3c3c6238e1d030e00b428a8698805b00041fa898c804f1d8c3fa401d85b61064006800b001200a4000823b13120d5c4a681e3135a0d4c47786dd0f72253c41f8951185a0d444ca8045136225ec4ba802d004e00744af83a7074a1eac4ce8319081a24ec18b848b0c0a01fc4d4884f1bea115c34c81d110561bac2b78fad09ce268423f8210862f0c6411d8989074e1eac4ce8009001600344af802900020d444ca83a505b610641ab894d03c626b41a988ef0dba1ee44a88bdd185a25ec4ba801d0d321a5c2bc81d108be115c0538b6080ff0034004800b081a24ec11d8989074e0e4c3d5899d005200041a88995097e23ac4af8045136217e447087510dd63834361849f062e089c4aa807e881b0c6411d89890f562674004800b001a00a4000841906ae25340f189ad06a623bc36e87b912a230b464443a7801a002c004895f0052000411d898908320d5c4a681e3135a0d4c47786dd0f72254460487c7128a01144d8875106320004006800b00121f7c3e287cb0916270447589a907ea10343fe4319801a002c004895f047626240f189ad06321a543e081e3135a003400580090052000411d898906ae25341a988ef0dba114a18cc04513620034005800912be00a4000823b131210641ab894d03c626b41a988ef0dba1ee44a887c7128a255c60c8c2d0d321c843a8831905ae1a6c1d3899908ba1f021d3c419001a002c0048029000208ec4c48357129a078c4d6835311de1b743dc8959123e0d444ca804513621bac3cc855b0ade26a40cf848b0cd90c660f189ad0dba003400580091c36090c49d81fd17d10b6e20c800d001600240148001047626241ab894d03c626b41a988ef0dba1ee44a88c2d03b6257c395869885670e9c6b8423b8012003400582b304750ad60c180f88567257c006800b00121f1c4a2806100be0bd420383c70002003400580090f8a1f243e589c111c223ac1fa8c471e1e19840a08f90847b1bb4624423b8012003400581e3135a0004014841912de0d741ac894d11de1b740ee87b912a230d417c800d001600244b7895f083200340058009005200041ae894d03c626b41ac88ef0dba1ee44a88c2d03ba1f6c34c40a588ba2f8472a4045801200340058001005201141a98921056a26541b0894d06be245c052899d08323f4c7d54237873a))))) (q (q (q (ReplayFast.packedGroup 6 0x214441a88f3118e102c1d5405d82f2284c375819501aa05e45098cff146e04043498759081a0244045805d0d8230fc24d85d308f613b206ac179142633fc51b8091011e01bc0368071032a28bc06a8d331af6087c4ff86dd0f5636cc0cd8b8712ae1ee43ff8bae8337077467f8a370122023c34c87210eb21bac3cc40d5832a28bc0bc8a1301aa281c676819b19fe28dc6768091011e1edc3da86cd0ffe2eb20cdcb5b176a0c4a0caccff021628da0bcc179081a288467f8a370202023c0458759021628bc0ca87ff103a283c519834d0f7225446168bdd033627fc3768c491a821a640e6826b06ee1eac71c8a14833705e40ca87ff19fe28dc0858a2f103a283c1a687b912ae30644a88bdd14660354021824503ba280c4dc840d1c7228820caccff146e042c517875902f20354048808f0f3a1e6c376872113fe0d3c0218bcb0f6e255c60c82451362322450a417999fe28dc36d8a2f0217205448040d599fe28dc0fe80d50d9a26ba06accff146e05e45038ced081a28846bc8a1303fa02440478d3d0d961b0c23f86ed0dd227fc51781ff0406010c3db895712b2239c61484c3098215742af845101a2042c0cf8195141e1c8440e879a81a3270c040897901aa03445a44195881a28843db8951185a270c0408979032a066c5a389bd10a1084e0e0869882f333fc51b875902f228bc0fe86e90d8505e667f8a370426283c1f58d79142605e40218d7b0db6103451081fd064a033c15d887911ca254408587b90cc6130c3ac89b6857705e4038806f00da084c50781fd19fe28dc1f5831d06a236cc6bd8c350576282c25d842b182112ee67f8a3707bb20745b842bb93aa28ca109cd79142605e40218cff146e35ec36d840d144207f40cf88130f7225644ad8c291082042c067832507920fd42088a0b073228ca0bcc9ff03fa33fc51b8179141e0fac634417980e201bc03689ff1b1236cc67f8a371af635e450986db0616103451081fd0d56067c40987b912a225644ad8c2d186a30a448f88411b1e0c94067810b196e367c15d8213111a226445388c9097605e41ee83951946105c65782dc89771b6c2068a21010225e43358ebf0976214c0ef869a9b3f1034510819f08220e845194d8f881a28841e483f51d8a282a6c4c1fd011e022c1a98d818dda09a26bdc327069e0d344ff8a0f07d635da6bcccff146e07f45f44ced865a0cec6768a029a6733fc51b8be98eb22fa25dac0cf01b22ed450c4d2f889a1a5a689c1cd19ad2276189889d048933d661a82fe9973117c5ef4c878a3a145c3364c8390521e6a639c1dd19b5002600487b0925b24b40fc4c25867e3f424a0c1c503e924ce1a58ef6925f0e4c1cc8d99141524b6047808b04d60714134491980da016448c8015050a051248cc06f00b623640a1828691c7112425648318f4628523f3c5b10b49053e0a784108f77028c17d80c714051dc641882dc881b320c206466f9282213a206c40d14660244046868d19ea34ba206c40d142a182c69741f1811e022c037806d00e21ec43da86cd0daa1b6c3708327145228944ff8c6f04d6281c0f8832f1b651036519840d19e51866046808b00b204b4095809b0199103640d840c8bab253c41f895117ba0234045892d0af2166405180cf024910363dd840d0c32172c51785c9142628cc048808f00b601742ea86cd0cde28a43ac86e30dda1e6c512873f13fe1174013857717be2f744078951141e1edc1f58339140d19be2ea87bb081a18642e48a130cde1dc23ddca33012202342f78c250d191dc604780910f361c84638869f144919be20686190b92284c33784890baa1b342e58a2f0122023404587411a8a1ac430f892f12662e443468bdd10ce255c2f785990f6e15e406783270146048a2eaca330122023c63b879c881b27f43f38a330ee228bc4008a370ffe203c5078c731af615cc30c85910baa01bc03680710f761b3437b87010f6e28944ff895116f230b45ee86990d2e26f40e8845708be32e404c857908c617bc20647bb8fce28cc3b88a2f100228dc3ff880f141e15cc30c8d7b0b2217540478c771b011dc63f387ff0c3235ec5198091011e023403780710f76171c3468a130c3e2464471879f0f3a1c846898a290ee231f43988905144a30b43688c869a27023c0488d3d0f39246630f8c250ffe24045148cf90f422892480c091011e1d6468947e799fe28dc64189fd0fce24045178d031a661ed2480ccff146e320c519806f00da01c43dd840d12011f9e6418091011a246430f868d0f7628cc6418cff146e246430f8d2f1af2281c6bd89fd129e20fc2ed8b590cb628bc19d87e69233253c41f8cff146e320c6bd89fd1466338c50389191af31fdc1fa8960923333fc51b8a3300de01b4038863b12031f2423148e39af627f42e386f50dfe1ba45098a2513fe28a448084891206238a432c33301620e845be8d788c6720dc48c86328fcf270c04080d919c63c045c281cf02f221943f34d7b9af6320e51987c5190535ee519866f19e535e61ea8b849a87141c2f24d318db6117466d4d29868e3b9268ac09311b1341614a840e99c30c9412b831e99b71ec45cb869a99a7050c1c74cc58e461a6265ac45d1425325e1cd82fa87530ea46b84c8d87420bea63dc14d18ab3b6c2b04c5191e61582612c06f00da01c42fe85f9144218ec2314be78286) (ReplayFast.packedGroup 6 0x102c65e433797ba28cc0e7870105710aee22e81cd0afa028c18442b99466091450980590fb20ae202cc0ad1466073c3ba8cff146e09143918a2d0f021c646d3881d141e04c43ff8a2f00de01b402d805900e236cc1e3834107421ee44a8894f186a2d643e487cb05f6118c5058507050a246446c8c47140e0e2c1e4831101463492122ccff146e02b440e8a0f0ffe28bc09887b112a230243e58a0b186a073c3ba878100ba1034510808100de01b44bc8071048a36cc1a083a1056608443e387c90bfa18043018a2d05f6118c41a8da70e3221bc28382851a2a02da122ccff146e02b440e8a0f0ffe28bc09887b112a21f2c505894f107e30b40e787750f0201744fe808f011601bc1228a0705760cd45148699085607344ff836904c21f1c1188a2d05bb0a1438c42bb815a1ffc51781310f6225445ee81cf0dd60b7450982b9970626e2122ccff146e01744fe83f506aa1ff418f861f019e03b464d41cf839e33fc51b8091011e1c843918b730f31073e517813119fe28dc056881d141e1ffc3d8894f107e2544604805d13fa01bc3e58a0b048a281c1fa81cf13fe0d2c66a8a0306aa0b7418f831d0f8e1f7c06780ed145a24bc50c822b13a616620e7c05d13fa1a4c047808b00b6073c1af892d04d50916517813119fe28dc056881d141e1ffc3d8894f16b2254461a8c09185a01744fe840d1442270c047808b010201bc036897900e20cd412287df0d3217bc2fe86010c06073434b8a15089a1eec2c787ab0b6217146d98a1914263d6c15981d708a227fc4278265105607f406d8312848b33fc51b80ad103a283c517833506161ffc09887b112a21f2c505894f16b201bc1c983a11406073c4ff842b14521d6436181fd1a4226820e7cc2d026201744fe808f01160da413581cd0d3104c605687ff145e01744fe8cff146e1a4c2068a21010225e436686cf0db61b745148a13146627fc6a089c11962353c40e8be9140e128424d8a0f04320cd450c80a50f6a266404989510b8a2f746048a150bfa1f7c79482110af215dc1d28130815b02b45178cff146e28cc0e7824505762582122c40d14422034507824513fe0d2c3dc8cff146e253c41f8b59048a27fc1a5805d13fa01bc036807105720d54503842b14521f1c3e48a2d08c60cdc1ee42dd881a0b74510442b881a288440682071ad6102e23f820712ae2e44359853f129e2d6467f8a3713860204037806d12f201c43e489910626118c50c80cf17910ae62068a21101a1f2c5058cff146e253c41f8b5912ae2e4412289ff0696270c040806f00da25e403887c70f9228b423182b9140e0cdc1ee8a29040e1acc6b5830f0e8214fc1e487f9132232521eec7630d961fcc23f861f0c96165450c433783fa08bc18783c9004d0ae667f8a3707ea0c743fa802703fa1d043598a28848b1034510880d07d601744fe836905720cd450387b112ae2e443e58a0b1a26091215cc40d144220343dc895112ae253c6168b9116b21f2c15c8a0a85bb17f44dc42b980ba27f41b4840d144220341f5808f011a022c34c81cd04c207f41228a070626033c09180a3018e3c1450a42458116023c13081fd19fe28dc66483f5145207466c187f4839f10345108a33101a0fac02e89fd19fe28dc4e1808100de01b44bc80711b6632b40e88a0f074233544ff824512a2253c6168c09186a2d6441f8699042207340ef85ef0bfa1804301884f00ae20d434b82fb142a2374437844d014602dc2c78003012a16c42308a19039e16647888489140e28a41af8cc8848b103416e8a2083a333fc51b807100de01b46d98cad081a2884519880d00ba27f4122836b13fe07447744245811e023402d805913ba10ea0e8cc2d07d6345a068c217063902be1b485c5018e373202ec0af00ba02b636680d480bb102c67f8a37081a288402e8a29015a2e1c4ab8a3307ba28bc057892b1146248c5ac8ba31022283c06a861b0dfe1bf450389ff14260cdc4eb8cfb00861ad43a0853f048e091424182b903a2034468f83148817102c1c980af146633fc51b840d1442017451480ad170e255c1ee8a2f1252247c3e387cb0fba28b45058b71141e067c333861f1305102e0578a3307d61034510805d145202b45c3895707ba28bc4b487df0bfa20c21f5ccff16f228da1eec6cf05bb20343d840af8ffe02b45c3895700ba28a467f8a371996205451740ad99fe28dc05780ad05ba1ffc40a881d145e34b4507834d047e28ca1d5c5e307150b765198cff146e2de471d80d485770ec45b840ad992628cc057805d145233fc51b840d14420204037806d12f201c43d187ab145e36cc367880d0f620d1c0ee81df12a2256c6048c35108202b415d872916f2214440e88a9141e067c1d08411082e0adc16e42bb868e1034510880d010225e43e58a0b03fe283c0cf821107421804208841710a20adc45482dc83ff1d4c0cdc81d032b0f943fa417994160e4c1ee8a0e815f285467f8a37146602bc40a8b7901aa1b3437e8cb50d2d035667f8a370d260244047879d0ea63172057ca15081a28842fe805d145233fc51b808112f228bc4068ccb12a225645ee891f01aa1cac3948b79103a283c057885111e62e0c20540af869a02bc67b40d5881a2884406805d1452332c4ac891f12a230245ee86cf0bfa02044bc8be10d321a5c3ef845f052e1f2c2bc8c8b015e)) (q (ReplayFast.packedGroup 6 0x1a02446c059050610623e9c165078d19063208b290fa61fd43fb85570ea61d8459788790ca2240243bc3610722072411547d3962e1e8459087a5150e1e8c57688e3153a223445f87d315920f941f688d88fa722fc1e48407072a2ad41fb88790ebe1fcc30f86530c9e153c57e8b0b10ee17c452687d319f22cbc56d89c90dfa36ac1798dd6911b223459788e50fe60b4c3af887907f22262472c18d11ca21e432789018fa62c2a472cd6111331f5455a488d8f422c8458b88e3153a1e9454387a315da260c3a9818d113221e46b083ed111a2b2244cc61f0f4a2a1c3d18aed0f422c84454864f0a9e2bf458587170be21c8467c8898911b2ad44c1818d0c3e1d4c203832907fe01f416587190e42269453586ff1aba35944468afd0c961f5a471c3fd07f60fd446cc879156a1d7c3f9864f0faf1f5c58548c987f6229a45fc3ef07f22b241ca8ab49153194c3b487f2914f1dac3fa489995b622362608a4d1b562d7c5354889893a168a43bc32901b202c40cf8b8510ee041a320cb29102e222444687f305a619043af88788c83205c44687f30e820f243208afd0f4a2a1c3d18aed0f422c841f783fd02fe0fe45648a9d156a0ca41ca88991f3e2932450cb7d170922662e5868b0d1e17bc2b78adb09121b4422e86b11a1e15da446c645031a18ec43c8b0b07ee1f5c55a4889902e1fd43fb86450c8e1d8443cc0590022004c007895e907712cc418c4e909d6149c23d4641902e190460f47dd858a09a2320c0590b6a19042d287f30b461f660c48b9c8f77012c1354739809609a237dc2d100db016403646df80b219547158011001e226c01e803b0649078e17b81e28cc70d0c33146a78e4e1ce20f1c02103c508fe407823e8cc71b7c62c461b806e3c8a30cc7e11d2d181e01a8e4c8bab1b546a3457d868a3d6a260c32d19b912ee4088eaa897302144444483869a254a229c33d097110ae19e8d4c881b1b4c4de440b8aae383a1f5c6d31d650c5e3ae88be85731d8c36542b586b23dc2122c2c91cfd07ce2a688e282f3071c18b4131813e3c0a076c0590022003c009890e81ab0164008800f002625ba048cbf70101023e24f8e0c811b027c15a408180b2003c0098011091501c605e80a080df016461e406d8022181a02dc5fd172a1ee202cc07112f201b40378081138610345108059144a09146d9805b0f421e9c5198a2f142a20441d085fd068208fc3da8cf703c6254202dc059144a0fac02d89ff141e28cc046872100b228940bc8a130df6024404782b880b701c4037806d048a36cc2068a21068a102c519880d1c7a1034510808d0e4204c450a85fd04660164512895117ba016c045c6a9089a15da02dc08d0e4204c450a824502f2284c02c8a250122022c02d8071039a1a9c0f989c509ce00646498719085627f407684b30f8a0352215cc3500e201bc03682451a1a36ca205c059144a05e437b8a1282f30164512817907d71e8451743378742074619482f882f305e419b840d0122023c3d781d10d9a0fac414879e83a30cdc507840d144228cc40881d087d705e4048808f0d9a1b5462f879883a307442268059144a1e9c5198a1508a602321eec19719650cde5198091011e02343908cf3103a31dc3cd41d183a201645128a33011a1c8435481cd081a28843d08a2f101a01c4037806d0f5236cc048808f047e283c15cc79f103a33ca11fc341047d074602c8a2503a21bd451741d180b2289437181d083e30fd418e41d180b2289437c81d114521b3425a806f00da01c40f882451b661edc4a88bdd0f5e286402c8a25081a28843d38a33142a173c2fe8c8b0baa27f2122c05919d507c64ff805903e228920e8c059144a1bd437c8a2f13fe07440f8c34518fd074602c8a2518fe016451286f5145e103451086cd138602044bc87b712a22f740e88a0702622854519880d0bfa1f2c3968a0b141e0f7c72c8c8b13f9074602c8a251902016451286f5145e1b8c51486cd0f6e253c5ac86f913fe081c18783c912ae2e440f88a0f1a0220740e841798e4205e20f8c059144a1bd451786cd0dc628a43db894f16b21be44ff8207061e0f244ab8b9112a23da451b8d83081a28844098573138602044bc87fd0c9628cc097872c82f3023451940ed8122022c2dd84ec811b0164512840d144201bc0368071026228542fe87a10f5228bc0468db3101a1f1451b80ed12ce073c3e581790fbd03b62068a2100b228943d08a2f101a20ea046c32700e201bc0368db3026228542068a210bfa0244046808b145e20341a28347065e0d044ff89fd140e283c30c80ed048a259c47d88a1184e07c450985bb143215e42bb80a3089a048c66884e6848b0d04507840d144220340988a150bfa1f2c3ef8a0b07263242076c40d00b2289437d85cf01da312c4b041cf90220842098c05917a1042e37186c281ab1d8c51b405999fe28dc02c881519fe28dc02c810b1452035437e8a13146604c42068a21039e2f8450a41cf8f460162098c13107d628ca098c05919fe205451b40ad838e07d202ecfa9075d016609880ad0ffe28bc67f8a37103a283c02c834b13fe0cdc642405980ba27f45178059015a28cc0e78775048a1c8c51687810e32369c09887ff00de01b403887b912a2255c5ee8b91066e27fc3e487cb0572118c50586eb0a0e0a14514891911b202ec05080e5140e) (q (ReplayFast.packedGroup 6 0x7b41844459833a067c22c4e1b8caa194c0364413844e0c9420985a11c29384e3b087fc9c2316bc4444e0f84360c92703c3fb07fa004a6fac21b064537be1728260996f004c2518cb69b3f0ff4077832496cb1d645b24d158a0e1c5a51bc4a7007d104e2098325146e34546cf803a88270ff42094dc1874210426dfc6fb0d8d36e6365875b0eba00426cfc4a70d95363e1ef838a9b130b143cd4d83801e004c4a54d7b8aae063416980109af30fa4037835107ce238c1904d578eb61d7447142a78f3a1e5415382f29a9b141c5d74d4186a635da69ec4a70952003c01f4d3b82c206d2699c013001e004400d4d2d86a6301a692c7610ebe1aea690c7690ff9347e1a9889898572b6c3e38ad6821330ac0844d178a8e12aa68ac76d0ede238a65bccb70b553436184812302c206e2342c04f0252048c34285ce94a718f452946818eae0b9c3cc41df96ea036468684c10bfa17fc2fd868103be0eb2689c6cf065e1eda687c3ef0fe917563a185d49a0b3ebc3d84d019ac21fd43af88e299ff01a4546c78f0f020aba1ddc3bd077601a2520c5e90bca04ec27f8068947b2a34520833514792a361a6833b151933ee02684e485030a0400846e58d961b0c37284aa99e71dbc3fa4ced8f1a1a2a675c3b5076601a25b4cb69061d33761fa81f10ffa0c941af8cfc99a30a6c68246c9852e1b22664c7550eae003a65fccbf14c61b5c58d4cbf8d9e1b74532491b96421b74535405980b2246a000c059000118fe02c863e8d77016435d462d80b218b22e0c0590b81158e02c85628a230164288401180b20042007c059001d004e02c8012996f0164715448180b2120220cc059083108de02c8236809b0164026404980b201225cec059173901a602c8068821b01640864cb596421e845994cb380b20e241c5827d027601a2658c2f905fa1a6c0a8851b10a532b636781df0d320a6c17c4c9b8dd61d6c24f86c4992b0164036800f0026004401f86c499271d645f486c1093e01ba648c6cf0d2d321602c86130c2201a2640c31d022e0c9263fc2a903f131de02c80131d4131a602c864f0ca2355a62fc42b10a126263fa86fb0649221654982071621068602c8988820715e43338e9f029a040c0d080b510d6221262ac6651d9a315262ec5a30b5616ec07b4c5980b2004c75147d980b20c8436387d90d8524b62f68bc90bca23160ae892c914706346e042938656081c36981dd0d36248c4958ba316b2228c5f786b30d6a0c3c189807f04860be417e853f02ea0a4c204815110b6231230bc017002a11ec03381f88c2b016430a861700d130f630885ea983f0f543f54bf78c4a34ea5e8c7cf166e2ed63e48b0c8f9f1f143e78b0a975f1c7438b82cd050d2eb602c8011001e004c4754b7d87962de619a8d3896e70b2c1434897912e2cca5b8c2070db21ad2014c36d104600a25afc54d089214225adc60f0bd12d2600c85030511294e02c84ff00d2183c09a85e8946f03cc1924a3380f201f4255801701f128be3b787fc925b060c4964a2d8db6117425e4a2982760e3a512c27d0e31281e4e98a0694431c0471447398e021ce24ffc0bd01ce049a1d2c18d030a17a20f0c207041607820a7c95b1082254460483a5029e1f7a4ebc1b30d1d274e54389d30ea626c24e9ca8713ae0fe44e949d7950e27fc4eb8db293ff0fdc4e949d7950e27fc53f89b10e621c5c28289d693ff2a1c46c86930f5a01643e38a830f9229ec2828b550c2614424e1c8d9150a1ffc4ff8a89150e203c4068a7314fa270c1f783ed1b6619145cc49c393fe2a243ff87f713861fd24ffc8d9150a200454349c58312028246cc7a5150e27fc54188d91306271250cc5451d5927f60718072937b0d744bac18b031a0c7a46cc8d90f4a27fc5418a870ea6271246cc7a5150e23644e2496b80b219dc0d882370f3523663d289ff15062a1c40a87f5031a288453a8a250e421cd43998a1914f225d446c8db31ac2274a46cc7a5137a29f45438a7310221e8c53b86fd102a27f430f807d0c9e375c46c82f312ce25ac6d5891f14763b64333497580b21bf40c68815137a1e944ff8a830f461e841f283ed1b66154c2a48dd70816108417880190f8611ec2e68974944b06343d289ff15061c5c38c854f059636ca510c7a5102a1fd450a8a81031a27f430f89ff15061e8c53b87a114fe33e453c86531b660b2c38c872118e128663d28a870c96275a50ac6e913d5284e2dc81f2941f08641334a0b81e204fc0504a07938a2a1a501c2270d8527fe3d287c7150d27f63d28a870f4629dc2fe89bd14f927ae0c686c30d82154c03749dd89121d0c6a8498580b2141c27f813b028601a44c28074937b1e9454389bd151218ec4ebc7c914f5274e3e58a70938b1f1454449c38aae191c3b08db29383141c25549bd8f4a1f1454349b980b21bf42b785c71d261a1c1b7836d009a3c94275844518c926de37e85c709c526c63e38a82935f148c28549a1865232fa4cccaad03ba29524bcc9eb14a525a6194833d14a525860c483fe92a717b42f2815d028924be031861c925b027c0a2491980b21fdc3ec87f291cb29cc5378a3b14e20ccc1e584ba91c7016400786ba91b31f2453d8211157917e65738a8116222b0c6128a46825f04bc57185f91601190640a8640917f0f042f685e502ba14b430e489984360c72340c0b1067e) (ReplayFast.packedGroup 6 0x2ebc1d284c51f3e29947c98f81080211343f8864f0c762d0c38b8ed51f3221e47cb890a9f3f0e942628f810802350c5c48f9f129601d403b8e7c9f3f3e042628a4116d709f45b54ddd866a1eca5d7c4c51f020f044ecc71d070e17aa262c6a1098918666ee800e898b29942008f81074a3e7c30c84c50816003a30cc5e50a0a2eb430c8d82898b10047c089d9074a3e7c5d7846709892ebe76a85eb028a018c5d74f9f94ca3e041d28b551f3b2eb47cdc7cb10f13e6637e894c9f2f004c785800f0d9a203466d870111de07747b74a659e3a3e024ecc3c114ca3e544ec840b0bc927661e089d89f2b0b4c38b4f6b97123dac2f24f93801e153c5f34f91965e2a745948bbf14d53e3e2d585a30b7a04c22eac801165e2bf459485d515b53d3678186391b06004c0078f4d10f125fe7738068803f007c4bf4f8d80fa0ffa7c0c7d5080239340a18f6b074a3bcc1fb8b531ee7004c7b8ce2310f13dbe3d58db29ed7354c22380769ecf266453849dd963e2cb45998ad915f62c9c39189dc9ecb2a7c1978a889aa32c8c59b8aff15ba37f459584891aa13d863248013001e124a7aec4a3007d3d662648f57888a12aa7aac09f01f13b4e4008ed28e872cbc3a18b289ea7135c29385709ea32b5c782cf0516493d3e24985149e9b20044a64f49972e37da7a3c80f0f613cc67318e5296832d0454d8329158d2d0659c8b40917b22f461387b306222a6a4ecc5eb0026003c4ec847a813b027479847d59c162ad43ea8b2e9e8b2c8c5778add166e2cac6fe8be11631273e55a8a871592273c5354f4389ae149c23e4f338a4e1e6a23ac4c9088a11e2200c401074a004478e84749dfb2b041d08a7e9dbf2c8c5448a9f14da2cac5658dfd06560e844d2447588ea10041d2801107ee3bca23ac401074a0044165806f08ea1a940e544759e3a11d403c82cf05963bf40e580151c9a051403187ab1dbd3bf603c8019002a11dc03281451c9911d6200801908ea3ccc3528f3f002205040c685e71aa613fc77e4f3f859e3cf613f81ca9e730fdc1fc80109e6711d420083c10bca063400883f71e653cde51e87b29e6726347794df9966e2c8c6fc88729de73abc779487394da24cc565447588ea1bdc4394f239aaa1f4455a4f1d85a60b2c38c4f0194da2cd4544834514da2cac59a8eb7153d21ce00c847b078201944394ef39dea2cda778c8270f353b7e38081fa9db33bcc59a4475803211d4032852110e721cc532c18d030a179a439c015028a17aa202c3fd07f60042200c44d14ca3b7c78e8f2309b6132426b84730802141438b8d7b0bc9100603d807d080a100400a86cd10e6051479881570f561e8c5038ef10c9218e476c4ef1802a168c3448ed99de23b647798f01042e0d646e680f906413c0630c8ab514aa2ab47808ab09e6305640a24f238d423c8a781ced9166a3c0c59b4f2380f6299400c801508ee01940a28872989b2bfc5958c4d15b93c7676f8a65089a193c5aa85e509ee154478e84730f561e8c4e987f30ffe1b343808e0b16662c846398a6a9e3b006435084769e1304a4095815f019922164428a609dbf1a8476f4f0598fa2be2781c80d16313bf637b84749d373a6c5724edf94ca01ec00a801908f601940a283c10bd529963508edf0f46299267fc69b1bee2a0c0ee8a6694cb3b7c67f854f131a1b342268a650c723bf277fce2f0f653bd63e28ef49db3201c76c8b32900f20044038b169def336c5904cff9dbe21cc1c18a6502760e1c00c86cd0bca13dc282854508ee01a426d87011dfe1a1c3ff8cff03d63bdc59a8a6d16622cdc5918a891e031c8c2be4eff889a3bf677b8ef0912f223c44b4ef79d5e3bd63e68b2e9de71f345964ef1966a2cdc58c880d0f6237e65cb8df894cb21cc09d807d00f6006436683f50c9e1d7c5a984f70a9a151423b84db09ba1bac38085a3045e2994748c81b0d0d299600a83f501fe006423b83e5070e0f2422681b90f5616344e981cb0fe60d6c0e687ff1d222994616869b163e298c54a8e2f1d6d3b7e00c8edf0dfa1bd423c4edf8d423b7a774ce310f713b9659a8b3715de2c644068ea29dbf006422686cd08f60f0423c80670a4e1bac3808ede9db73b6c5444ecb9d962cda76fc98d00fa17ac2f283870c72193c2ab8edf039607347728eaf16662c8458b880719b53b9658c8b35166e2c8c4068cda9dbf08bc1ef8ed094cb2c9c5328c7316353b6e59a8a6d18e62c8a76cc80316293b4e5968df7163d3b461798c829d972c6459a8a6d164637f4544880d0af90a4e59089f314622ca45358a9d05262a1a761cb3715fa189458b4e9d9d3a2bd2759cad709122be2757c7c51d571f1c5984ea9963238dc5774ea38bfa2f7a750cafb0c4a2c5274ec625161d3a6e2fe8b0e9d2322ec4a887b11536292c6e78afa9d1b1a8423d4e83827605941c74e7f9b0639f63e288789cf701a427f85109ce71c6439982371cdb06845144e618312060c1c84e59859e100a72bc183013e03fa4ebc82713ad2f3e36786b3179e1eca619c3471865395610287470d65360e0088d829b030b941f3843897730bc46c04991840e255c5c886b30a7e253c5ac899106260c3c6da849102ea2ee2726c8731aa617aa722c7550eae238a447c88f158e201459a4a0f83ce283a5fdc56f17f538ee3b187fc9c571b0436586e70451389607885aa9c3b)))) (q (q (ReplayFast.packedGroup 6 0x1b2a819cf3d044600427fbc279039531ce4a68921121631cc477424f849e0b524cdcff714d5265e4cb899a9bb3209c6ec4f9f850a0e4223ac7ab1f3e11d426d86a108f13f9631d88c288eb1a8423c86fd08e93a8e2fe8ae888eb0e6482c8be7089a1b3482f8ea3131a11d47794fbd965a2b14533834b1fc934360088f3d1c2e0b0c3cd44dd8022088479e44758d420e941cc90590d9a11345f3905f08f23a8c4c684dd08ea2d4c8198fbd002209fc1c483b11f7e179483081cd1a1941867f3869b19b624a45758b330bfa2c52686c3b11f7e187c0088f3d044203fc18383011a1a41847c3c7c716662a7457e87b11f0e2932830cfbf165a28f47f24fe79fce2c82751c94d00ea257c03b807312ba2034751505f873241645f386a11e863a4482f8e911de537e644b8df91669417e4c68f988bcf050431e85e69e7b3cf4008505d92963cf46c14e918c763a4282dc7531cf5416635083c09be301f46f8439987321e8c1cc90590dfa11e282cc6f50731415e8098ae6a037406c57e5013a0262ca26ddc8171b75415607488e2a0a718dc2f2505182ea2d1a827c7910871044618e8111064941365978b131c6e2ba27f2cfe5165d412e03688e3064539e673c8ab6a0932ad455585fd15493a867508b34a08f18f42f48ca702f61dd43bb868c90eb141443a42e185c20aba822c2810395410e01d803d00191efe28287bea0832a241a08acaa07f141431c85e487331a841cc503d8bd217ac3278d52a07701241bb8260a0732be46718a48a06f04d403450358f962a9a819c651074a230a818c00f027240be7f58068a05b1d4c3fc4c5f98be2d1a6e2c15b1b8940ae244895717222dc2814c3750245409e2448b709d4731dc0088f0b10f23a8c4b9502584420c92811c80d10f10b6e0b282daa0431c6480f80691fd63fca80fc063027201d4143501d943a287a80dcaf30bfa2b7a80cc433086e0dac6c641538012054c5ef50178102405670a848a97572eac3d9409b813600ea260c4c11495404e2fe8b10a0231c5c166871ca01f1dac716500d952a29fc19782fa99572bb45438cab1499401e0f281caa00b0d6c094836b03713fae3b58fe984ee1c627aacfeb04360c74192835f1ea93e5e3fe85e51da315446a94e2f85021c62702c27b0e390e661cc8c809a0f3b0427f8079194e17a40c5863d01423fa47684ca7826a04fc7f4806899033a5c632cd55156927565cb8ea489e713cc43c48d18bca40142f548bd9daa341c38243998732161c63244f3801e31645d68c771b66242c7cb8eee87331f543a983a509e632041d287d5200e403426d84c91f7a135c7f8870109ba1d4c22686cd1f7e3fb438b88c3078219442f187ab0b1a0efc1ba88bd136a05ac7028e7b014239a4490839912dd22f61ba8191037604a406789d5156629a454d8ac7150a0f2c1988ca7117a23424eace2f1dfe25444a78c2d186a2d644ea8aad14aa3d9c7528aae93ab25e418883cb1582295c4ea8a729fd339a40394c81874a1f54803900d09b6135c7f8870116aa1d4c0d488c30fea19446d387190782178c3d5858d077e320473d8e6904ee08e47f44c8180c605ac1228c8103750e66477890b11d60e64777894ca01b1f543a98ed50e2d402e5538c7d155d402657e8b2918fa2b6a803c6eb004e3b546d35005830e0272801c75d05d23bc2800c22706493ffe59c8b4114dd0f6e55a83db15393ff659887c7166d387e54a8e1f0d2d3fee76a84770a5a17927fccab5079e2b227fbc1dd150d3fd6174879a97c7193c3288be29fe7003c0a24ff18c76206c3438fef8c1631927f6cab5166629ac54e8ac906720f2c7c04feb80da3fa647183249fcf2c7c5728e9b17bd3f96574805b16253f8e6fb8b8712ae1f2c3d88ab29fc312246b54fdf96422b6c5948b3315fa122451e8d6a9fbb0f2c56048e591ca29f27edc61f0bd93f6637e847c9faf0b2c16282ae874b1a841d24a6587ee193c00943a594ca0e925a1ca95065e29fa205c27d0e390e9620583a5088e11147a18fd7168617b41c38b631de53e9651c88f910023e9247cc8f915dd2d0e20583a5088e11147a18fd7031a3bcc78e8b430eaa004a7ebc3f707f2004c3278fd58ebe15627e9c6f90e0211da7e8cb2514ce3adc54c4f6180223d827e6c64b1f7a2e743f94fbf9f7e2c5c599881315913f2e57e8a87153a3eee6e78a4c874b0e942c38fba9f8f193c3b48dd09f7f3efc563881116293efe406880f157d3ef632585a29f770e947cfcf9f18c93ee65ef89729f67062447147f18bba1fc438b4faf8f962aca7d6c3391d6d100600b850708013eae74b8ab69f532c645778a8915963d045274fa78c1e01a27d1cfa31f4b23e45764fa390022a245368aef068a23e27d0cbdf15d9102e350840a9f3f1bdc63344c597be2a92205c7d5074a13142ee8f95031a161c63280190816004a262c3a50b0e13126edc27b1bb600427cbc39b073229ca1a4ce3106922b1a7c0ca9d16522ccc75b8a6a9b131f2c556480585a63622401c803162e202c5644803900a200c55f4be390f231a45d7c0130022003c7858945121620343918bd30d2d29962c383a493b32b945ef8b1e925324a45c38be312ae1ec42bb8aea898b31941e08017080317b40ae818502890e963508f97175e0e942628f9f14ca3e4c7c0840113b2119c7cccfc11295276676a89d89f2f) (q (ReplayFast.packedGroup 6 0x190e5948a6b16662b2454e834b1d6d156615483c689b72594487894d1f5a23ba262c5ed028609e413a803f09460e9600981410bd9096e12d8587074a096c29683070dd611f21d2c6e3060f35bc12d852d0dea35bc350825b0a5a11ec00b847d09b63d0c1e08307117e17b430784c5074a05140bd8d3e874b0e9412d852d1ade1a8423d8307117e190c26283c10bda05042ac881b0ff6004a262c25b0a5a35bc350847b060e22fc30783c10bda005c23e84db1e8617bc226883d028a05ec3478da70d9a1ffc2628ed8907b096c2968d6f0d420f0418388bf0c1e01a4205847d09b63d0c2f783a5089a1b343808df919d6275c177882708660c9c47c8e8d06a23bac7d28b2714d22ccc5968a9b177e20f47694eeb9bf624a44ec8df71ea53a367468fa315d629a458f8a8503ba249a746cdfb125233fc4ec4df99ade096c29686a108fa1c041e08307117e183c034840b0bde113436688971d1a37e273ccac707422a126ffcdff1cf119ee02790288cf3183c33d86791dd601a2262cdfb0f9613127cccc7700223ee27c3cafb1c622bec50b89db133e2b7c53c8abb0f661cb44a84f53965a2f7c5744f49854a0b527a3cafd15b62ecc59445598ebe1fe43c685589e0b00fc01d85a89d4707dc3dfc2ef19d60aba37ac6f51fb111b6150871c873333ac1c64307860e096c29686f50dfa1e8c23e430784b614b46b78ea30c3a05a43df83990bbe17bc1d2844d0d9a3bcc32786511ea60c1c0098ff50d4211f43808dfb1fce0e2c2364ea38f7e18ec77947bf8732096c2ee844d0d9a1efc808889d002635bc75148f991f22cd2751c6510bde3c0c7728e8d8f8a37ee7d08b329adf161c12d439984b60e941cc852d1d1a33b62ef8f1319090eae13c839084b70eac12d84470bc922f6324864d0025227631c863d00251f367518b128d4b0e24160843284b70eac22386a504b61bf437a80170f9a11f40328dfb0bd5200e4018b371632204456546a584b60eac22384d71d821a9477947cd8f46096a352c64f08f2004a12dc3ab088e096c2f2468990021edc5438b21133635ba2eacced0d110dee1bd831e88db3f8c7de42e19fba2ab212dc3ab04b6111c26b87d485bf29dc0ee8a5a84b70eac22384d70bd604ec7608019074a0b7c3ff83071e06225c7a682e904b6400c293867719d610da12dc46d060e3c0c31b80191e9a225c17487ff0c3e1134366825b1e861e6c3a082e108ca1752170cf4d0ffe225c17487cd074a33ac1c4425b88da00641838f4d112e0ba43ff83a508ce11ac382806919d60b8412d843288db0c1c00c86a508da0b8403443078c9e18ec0098fbf1ea63fd2170c8971e9a33ac17042df8756111c2f5813b09ae22f4325863b1d82193c0098f530d42187c22283a5089a1b347fa87611e560b7c37586ed009e1b2c0fe82c9044e395c44e85cf07121eb418381251f0e3ef244ec6eb0dda013c22686cd0ae611ac1c4839303423f941ba858d0b0604b41a4889d0f6225444a78c2d16b2405457a8a95148a295e06c831285bf3fd4350861f089a1b3416f9061039a3c142328a5716661ec4799c94f107e402252bcfe71e662cb45938ad915d6295c58a4f338f623d246834f0580d209d417182af03421eb216fc6a11fea3cac3b0861f089a1b34233846b0e0a01a416f827505aa07f412b825904363dac72b87b10b1a048c4a8894f1fbe30b441f8e1f0f8e40e2170c27505c13b5616486ca9aa3086c16a4d07965e2b5c5628f0519ce3d1a52bc72317c1275619a833914ad227644e8a9a917b0eac22384d71de521d613a83888f9b09d41668f3300d1135e76088752022004a23cc8151ac10eae1d586f50dfa1e8c23c4475902a2dea1d5c4750f9a0e641d283ab09ae29041d989dd112d135e1d283990f9a11d41d58ed50a4233ac44b863b1f7d0eae6cc83ab171225344af880113ba252a1d5cd9907562f9c760894d12be01d44068f4d0c76257223ac3990f9a3e6423a8fd30a423b5223acf99074a0e643e68d511a0e1a8445e84750d9a1c1426b89d49a0f26342f18f9e93ab113476a85211a0e1d4c70b871913aa09f41da80689a0f3b542f1839104fa0a0c38a8069076a05944ea8d071f253e663e68399074a36646a887cd07320e947cc875307561c5a7cccf990a4232ca7cccbe71f313b562f583850e39385e328814303b23e4a6a8c5e50a423f4c35084750f9a0e64520827d0bd205042f28505117a0e9422686cd07122e241d982a913aa158c70b801093ab2534490890b121e23bc77481dd13a927763a987fc8bab35442ea89dc97c7085416a47cd9de61f343508399074a40f40a08ed51ff62f8c32787ff1ac2004276ac7011daa2d4c008876104fe085417382d497c70e643e686a1117a11d41d286cd0e0a136c26b8ffb1fe240f409d837d089a2f8c3b0827f07120e4c7fa83c705c60b54110829320bf1f1c7f24ff58ec220747fa4ffb874a3e5a260c4c115f53dae5968f598f8e2cca3e6c3991ed639745f389451eb21f344a54f5987321a847b58e5d17ce01d422686cd0c762f8a45ecf590dc61bac37688bc9eb31b8c1cc86eb1ff60e947ac8ef2a02b336c34b872313353f965968b1d1506299c54c81dd0475227657d8a8514d22b6474c8a4b03ba0cac02180d911393d663758ed517ce11343668fe516a61d643258f59202a2f8a82cc5530aae) (ReplayFast.packedGroup 6 0x331a102c2050e961aca6bcc3c91ff218c60d08cb28c5f255c5c8803512a230b4629895b10822f744248d7915fa18bc3184d798c3e16cc2d1847f0fc61ac2318caed15fa28143188f7710b921264ad884112a230b44244a0595da117c6fd89fb8a3a1a5a1e7c56f048e0d2c1a78a0d1d1e27ea123c08701061b341238207140a0f3c506882706a20eec77387790eaa35e21e7c087010a0f3c20a4ee78ade209c77587351dcd3bae03481b11dd526561dd83df132a0e247d3c27d00d139d639984ff0c1a14ca1e7c087010a0f241e7841714120e4c1c48d99071609f40a18e8d1a86235a688c6cd12ae2e4401a8951185a314c60c8c350c3e1c1c50087c5150e2bb44cd834519623b842be807f0d361d043a48ac90a36344449c863115f900d601b80350d69280650083451ce93e1e0848f318f8a2c82747c5c913ad237e27f85328403237c1004d11904e15bc2d98f870d0e1cd474643078d9a113468883069ccb214402e8e65168d271e14f80ac9093334420647e9869618ac31487e907ae3b5c248885f081a076c14a829b109209244e38030892318ac7474201800a080424886b4927b117c39486968e5f0d14397893d10ae02cc17e4cb183ba0d143d98951185a1a6c22b8957172230d42be8ed7195a32c2770c1dd068a1ecc4a88c2d0d3615f428d89571722306403f895b108230d4770874912720f646688f3092730d1442d8939195a1cba770c1dd068a1ecc4a88c2d0d36115c4ab8b91186a15f476b842b196332c477082fc82f705ec0ab81b49f43015c38588dd08c1238630588e09f0f209c2b785b30c6e3b9c7b9ce8d0d0d33160ee8cc49e6f126401f4d799af210ca5b8c32716e228e274cc7b31e6e0c9c5b84ce98c7a17a263bc0e500752dc60618308969716ac26885a4951f05742f648c194ea0cbc5474109821223047d549358f962ada460c1091e450f6e5358b290dea2a741ed89350672081c460830e8d3f0a8c1c441098d3e0422568c5fd16312b3664285e88eef2b3456d46a387f20fd41fb800f1f4d1a162858be689831bdc37c81090d261b343bb87a70d461ea426083c907ee0fd41f283f9045e3f447d08c770c9e2d2c0e544c184b61b34461864f0ca21a1426080111e7a358413f8da3103a0e444f8c13b078d1306327864b0962194474c84c1103a35847c98f7289830e4c31d864b0c9e187c1e38065027605940b083910bd60a2428582c9002e130419280cf1ed627c47df8ce893e33efc57e901b1f0d130630f89f10cf613042fccfbf0f62341c2fc8ad116e13a661c4838b0512050c686c5e316b7112c03a46858c76192c32784b10ca2187c0338f130ae2050c6d485e308963f6413c81cb16b61374686838903fa0dd44f8868507263f74260ca851536130474c4fdd9f7e1ec46838957172217e435a8ad18f8e3e92566cacd0bfa2b427ecce2312bd3f467c98b8898ef2efc0098879113603b463b8c5911c6035449d803f1792203c6ee902b00353ee63b082e905a93e9e1e483f707ca0fe47d04bbf977e2d4a7d0c89b01da31dc62c887901aa0ce47d047778df204243d386a30f521ddc7468fb90ffe20746f18fa707920fd4503864316823f447e9c7c716593f463e38fd09f733a346b08fbd1f72378c1f288c30bbe19441c8801105113ee67de8e8d1f4e0f241fa83e507f23ce47df8fb89f7b193c5cc4fb99ac20a24669838f09b6177c5cc80129f4f0e2c2ef88c28eef019c47c863b1036230c3f98d6107920fd41f283f90eee1d7c6868c0b10f231dc00980d5101e136a7d2cadb09122bf25b8c95717221f1c5948a6b15b62dc454e4fa38ebe1e6a7d0c80f1d6d3e461f983f100213dfe1c882d50282004241ec143107a2e2227dc5e90bca04ec27d80689e8f050c5c48f13071617b46428e8d02d23d0e291861c9e033c4c3454eeb9d1a137a5adc3b31b463fda345c0010715137e34684df0d1517e62fc8b28969f2d3c03b41098d9a1be437b8ef31a9637e40848d8316562cd456e8b5b0c3e18f43268f0315fe3b4e3d889a99352253a5adc7a91a9637e46c1814116b63e0c2f4838b1e2605a473d4b5b87920fcc1f188971e0104264e181091de61bdc366861f16b618f43268f0319cb1ec44a7883f0f8a40225adcd4b1bf239f2084c10913871f1459946b782d20e3a303c00f18ed04263d48108889f350c4af41099de637e46a586f70df2113c78188971002270c5948a6b15b621e41a2814107c606ac5f8818f019e3394084894f01d620fc69b8afc889f3bcc6fc8d4b0dee1be43668b5b0f6225444ab894f17ba2e4441f87a71da605b40a085e90bda17bc28387c5137628c45948a6b15b62a1c57e8aed1bf612242bc8d051d2a113c05190091efe033c30380a11d861adc4af8a530e8239a2769c94f107e03b40088013001e34cc49d8c7d0c4a3c2c76987410e3209f476cce8d14813b4e4ab8b910f8a3d1a746c60d1f4d2d6e3d386f70df23a346a58b5b1bf20f243e2887907c60fcc3214e8d9a9637e408281410bda07cc2d185ab01d617626fccf1d1a7d35be0f985aa96b734fc08281411f062d6c7898e7a9a7f1d5c44641058026238c0824bbf8a0201da497c501002523e6033892e907b17b429181a10ff70e2c1c782cb051104264008aed165229ac56d8a4d068a010c61980b102111bd64008f908b6f16dc350c1b30ba9))) (q (ReplayFast.packedGroup 6 0x14744e14bd39b122c82422c2f106ca209c1dd8432820f15b4083451d8e0e042401887010d9a1f144dd8a3116422b6c576884508ba34c43d8829912a22f745c181530a3a394a35bc6b713851f9e3f3903a8d6f1adc779484597a62112727cb8900ce0edc0f682af04f209d42f485e5028224bc03b850a8d6f1adc7914d9b82ae17a268acd4b1a2a00426bcc0e70bb2168a6a6c0191a99348e4b780d51a2b1d5c7174d11904e2fe266fc5070896337c2884cd98f962aaa30cc06300ce182c5f88d43208e05146648fe90c31331e0f2827b055d32f61b581b3087532c628389c8994b1f2c557497f8f962a8a09fc13f1a963fca475c7cb11d51ade30f810900621c0436686b70e421cd417e87b112a230b43e288499642211656d8c8915d91ade08486b71e611fa627f898c8f7f13fc0b380688d6f00c438086b7108a080430f82fd0fd209f4033884903ca39a480387bf12fd212630f82fd0fd20bb413e8067190e3f040a18f4719a617b41d982a90a0a20a42b8879b100a332449c83f3017a08c481d48458c3e321c3058bf1207e2e240a0896d1f811ade36680310e02187c42287b112a22f744ab8b9110921adc52049c592e617f44ae46b78c3e321c35b82850506271430e84ff0bda050c7e049c582ce04ec2f685051f8224e67a389c5001d1ade35b89390c391ade09d86b6990f141c6a58df9074930be03481a102ce0c225a7c13b0bd9280642f893989fe1c7242fce6d00d1212647c8d431712212456a8ae720262e0a424c27d1f8239a4803874119492116100825b0c3e00c438086cd10923b64422861f04fa0bb45b1885f12722e247e081e51cd2072c4bfc74103fa085c7ff8bce92db37e400849398bde24e242fcceb10be367249cc7c515b63a24576485f855e334c0e681e51a6224ea424c7e91db121162b68e748fd30edc176827d03da0aba3f2c13b0bd11f8e39b83ad8cca214429b88f3075915d62ba8c54806300c44e1472f82823c4c56646698ac634544a6462f82863d1c60b83910c9a0a0c007462b80ae214447a8b470ac233621d6cb470ac2065c3344031821200c479842fd990a2902102cb97060d0546538857d14a900c61008ef300621b3410284070fa21f144dd8a3114d61eac543899b068a15f43d98951185a30d47528cad05fa0be428d8151075918a66758cb2840b1c1c3e289bb146229ac56487ab150e266c10245b38e6613fc2b5846f0c2214ca043c085010e10521ecca25190900c60188200848f003c62c42058afa0d2c4998951185a30d417c842b1d4a0e7c28d8e52814f14dc358405d89fe15ac299403182123cc407980310d9a01740538d232039029e6c980a700ba042477987050d9a3c8c3e28b670f622b244a88c2d17ba0c1c719820506720d1454e8a8707be0ec46cc838b0712050c0a08283169e21e2102c9571722254461a8c2d13e626ec38384b5048e0ec410280670e6613fc2b58533131a17bc0fa8cf717be028c22b830906a22a74124c9911979091e4dd8a87133637b4656872e840b091c4ca83c91d6e2a72053c05d0062042477987050d9a24cc4a88959185a247c183901d1b2624cc4ab8b91040a00d44a88c2d18a6256448f8bdd0696101c38384b50f8a2d9c7708a870e6e38cc05383d90fca35e4358873309fe15ac29985ef0cca14dc6cd40a7929e25b43e8895b10821fac42487491cc901760848ef30e0a15bc083805d06960d14053863d0c720f3a053cc7512ae2e443e2856f020e2b243bc8a8680bb3bcc08487050ade041c366805d0c7a18e412480a7079d124611b897e848f0eec1238b50879f3c8c3e28ac910f2209c67582958eae0ba41f0896b086d09263e28a30814f364c20387b312ae2e4401a8951185a314c3838f230f8a3b8443c8a87050606846bc83891d6e0fc454e405d82121b343d9895b1082255c60c8ef30e0a00c4053805d1b261b343d98957172200d44a88c2d18a615bc08387c515921de47738a870e8232c2123c38902763e9a053c56f020e1b341238a0080bb364c20386cd0f66255c5c8803512a230b4629856f020e1c1c02e83eb0492212202ec6cd0f66253c4b687d1080e255c5c88205006a25446168c5312b6210441f8bdd0ade041c38387c51dc22a1c6bc87eb1d6e1d2454e80a715fa28142cb8f7700ba2144208816f168d09266bc8ee1150d090e4ac891f12a230b40cf8c870cda144c6484031806208063e28b28820f1ccc12d8e74806300c4079c7c514d5029e2b785b3185e03d472280f30e6a1e047b940318d9a1ec41e78f870c3e0424779870500620ce41a787c51d862a747278a4c80a7158433640318d9a255c5c88205006a25446168c5312b230a460c8c3517ba1c1c25a862f0f8a28c45768ac9162e18a4315820110b6014c02a840d03b60a54422869b0492090c22b803103fa081c49c8061153a2a1c05383510af20c8432f80cf020d03ce2d185a5093a12640798e2f1e0908064ab8b91040a00d44a88c2d18a62f7431286290c561244100885e8c5f1b344ab8b91040a00d44a88c2d18a6256c4208c1917ba12d43e28a3115da2c5c31487e90fc6212476b8490879f1b343d881090e0a15bc7c3861f1de61b344a8895712b630b460c8b9110820c1c6888e75079e1f141028779159235e41a5862e8ef31b3441383bb1dce1d043bc87550eae342c43c8a9d0356) (q (ReplayFast.packedGroup 6 0xf3c1d88b3702122c8c59a86cd0bde098458c88f90f6225445ee87c71662186454f805b064e0ce4536870115ba0aec698405b8062042459186cd166a16dc3808add08ba016a2dbc3cf021200c459a86cd0e0a12d42db461987620f7c4ca8d8f1b3214c40a18c87129516de5958b230f6225446168a6d07d617bc60487c7166224f44ab8b9117ba0ec417a840713ee26fc51a85b70fbe016c39084570af2028c0e3830906a22a7c4c88df2838f07d40e38a008b6f0df44df8a351f0a052c11b8c87029616dc0344261966e09847574053909e214442d88f3032e014a29ec1dd1ec514763a286b10a7a1f8a27dc27903d62a321e7c03102122c8c595844f12ce0f3c27d8b3707261f1c5988b350a3a0bf439a82a9054a0edc6438a892082186459a88970d9a1ecc4a88c35166e1f1c59882fd0e6a321c033860b10522eac17c80a303ba29b438086690bda14142b8879b0e821d5c5e78d83127207f47fb80728cd317840a18e051295147659b889707261f1c5988b3515de14743348721055a1f7c76c8ad08cd32cdc3e38b311a8618665c4894b1f6e345228ecb3707261f1c59885ef02d208dc643851d034216de291898d18b6252a28ec6cd151241043d9895117ba30d45c182f915ba07743808a6c879f00c459b83cf1aa913ee0188faa879f00c41e784c300623ff2261cb891a86252c1428d99071e061409d82371a290f3e59b889715962cd43668ffd0f960f3c55b444f912e00c45d48b34879f17bc59b89f7137e28d41e785310e6a08dc17e815d15de1ec44a8872d1512217c38985ec879f098464383cf1a2a0d644a5850518b50f3e0a083cf159a10a613e838e879f05041c5838f03120a144a580a10bda059c7a143599a2a360c4a5828319a509863078e8d046e098413e87550eae360c0a0838e84c309f46438e6919a6252a102c69b17b607420adca2902760226165838a8063270c044803110021ffc0848f03112e2ca459082050e0a09840ad8ef30c7a18e443c863715fa187c56d82f10c161b340838757077625ac5438359149a170c1b5869108721e0c78e4359891230cc1ac894f087236045ac83c91b9e2a720adc2610062225c4008f030ffe02240848b21040a2b6c3058b290d9a056c3a187ab150e130c57e8bb31722255c6198a4d0b861a820adc10717e233ac1dd815b078a08dc30c42618062225c4008f030ffe02240848b21040a2b6c38282f116521b3465e8a4d04c2187c31b86390c7a2bf443c848906b210cc1f08f2286b30c9c1ac87b7153a253c41f8e2084c300c440088970ffe3c0c08480891642081438282f1197a293456d8b290d9a09843a187ab150e30cc4ab8b911766130c57e42619002182c79182f11712113c52042058c161b3438088e10ade16fc535861f0c6e1a4457e81b3149a0d3c3db8951129e30b4481830708fe19cc0d98cfa8113022477941b18d9a10dc219867303660c9c02687b7040a1392044c03101123c0c31c863d1012041c1e740899e4600c44008aed1652225c78180890ffe2e240d8870105e22b6c28e86690ada37643469053035613ec29284f712be3bc443c827f05a61bec1c485b707260ec42148049149a2a1c13080b118660d1c0e68cf512a119a63f280688a3b00c444b880103620bc40448b8907663bcc227c063046e331c22741b1806220040848b29112e3c0c04487ff0d9a1c1453584df036606c40d58a4d069e1edc4ab8b911de6041c775806714d608dc13e8d150ef23a8a1edc0131e15022604485dd0c3e17bc084803110021ffc3668f03112e2ca45908aed0c6e183c31c863d0c1a3a3433882ef15fa21e467c8adb0e02032c20f83db07ce10dc21c839307760c9c344441f846e1d5c71640cb99d60f8421b40899e4600c4400808902121c142f787ff1e06225c5948b2115b62bb4307860d1d1a0bc4675845d197a0124526851d150e21141b281ed083e0f7c1f0830904620054065451d986602c44c58950883f0d940f6826081131c040848031100202243668a6b1e06225c5908b2f0c1a33ac20f85c90cf229341ef834f17621bd220fc56f16521c0453586cd13ae0134526834f0f6e25444ab8c2d17220c1c6778ccc8113042404487051e06225c083860f1d1a0bc4675823704fa331c6438cd312bd02263ff8f03112e15bc083860f1d1a124413e87550eae21e40a083e3035639840c740858112021433640319de600c44e142138ac619a44a68735046e141c6428f20806304247988f230d9a2eec28e86b700621c0436687c516521ec44a88957129e30b45c8883f060e3a2480482130c5e257c2b18f9f0ee6050468a42139cea285c3e286b70d9a1ec44a7883f00621c0428e8ce516522544616830712ae2e44744900912b2247c5ac8c35150e0f243f58741083e20144af8b89127e3e4c1f883e11ffe2b244148cad042520161428ba10b821c6428280630e420bf434c864d039a01bc79e4213879228c44f989bb0126050c5c4893f17ce305c7c984ff0ae20fc44028a9d0e4208dc3e08c910426052c22d8efa883f2c5c2f78c850cca1cd4176827d1cd2156c4af879b1906107c6694e898a0e337c09d86130bd533963d5851c942f147435b80310e02130c3668ce48987182c31b85ad20a607cc2d140838112020c50b848909852ea63668ba89ceb00c438087c515b539b61ef86288a3b) (ReplayFast.packedGroup 6 0x133473487b112b2247c2df89cb103a343c0d487f50fe628e41e483ed0c3e3e040078f0b138a19922dfc367087610cc0c881a707da21e4009800f138a19b47854359838e00343a986cd06b216fc03280631a9a1c643d8894f107e182429d80bf203e14ec2f480a10c3e192c06786698b2e186681a8afc8b372dcc2cd46099a2a194465385e88b37003446187f51b22380c3c6859a8b7f0d640e3800d027f416c3a98e691a961c5c7f585070a7604fc00786510bd114ee475895e86b3071c0cc800d0ea61b341ac806500c60ee409d863110be076462383c907f21c5c1428fd10a0a141c4af8973121e00bc46588d712de242c01d803f12ca27143d88bc9066a255c4a7801b1f322e445ac883f08ae2ef469c4359801a1d4c82d827d1ce5071e0cc800d0ea6071c47c881d06b21c6438b85dd0ff214ec5b9453d903a2fe4184843503ea14ee1f78d1486b30f943fc85df16a1071e0cc800d038e0d64576437987f23ce41bc43598f962a9429e806502ba05a465981d91a960d641fc83798026003c4b941c7833217bc00686cd038e1c143d8894f107e0de429d8bdf0b3e11745e9459f92fe2b6a25dcaf315fa2a9c25d8aba8a7723e429e806502ba05a4659885f03b2311c1fc82851a961fc40828013108603b4007889b1a66036469b893a890703542418f0a86f323e41b483791a9a14f40b3816902c60c240f3825d025a048c2e780e700750de61b488f90a7a01940ae816702d2058c6598c2f03b20fe412e812d0246352c3f885cf0b3e35e435d41c7833223e400687530e0214ec0e385bf02ce05a46a587190e2e02b42ee830906f2230c2028b72838f1c0447c800d038e16fc032815d02d230bc62383788b7f23e482d800c8b37174c272453b8e02066447c800d0ea614ec38c871720b602b42ee816702d20c24461832706aa0f247f68ca50f96295475b8a8a8a7b23e482d453b8e02066447c81c7001a1d4c6fc8d4b0e321c5c82d82850bba141c2f0816702d21a2c419893907920fe45b8889b121e3adc47744c3943a25dc1f58bbd18a9066600687530331113e13e844f16c6252a227c27d19a50d661428a2886a3050c03b43158276371c514430795860d0454042bb9f6212345c783128363272417e4109842a37ba083c05712221822081c32f0621029e14281ca80b728fc3e58a4c806340641c5400d80b604240188b23166a1b3459b80a70e02003478187b112a230b418381031aaa2cd45918b2b166e2b747818b190f6225445ee8e3915de253c41f861f05762cdc59a8f030f62255c5c886490c9a360c1f08eaf1d121d5c31785631295040e0188b371aaa1b3401881091646016c30f80a70e022b740068b351e061ec44a88b37165630b40818829060e253c41f89571722041c54490410f8e2cc474481b1057731f457f41b18f8e2cc456e82b3116a27dc4df8a350c9219346c182e70eae0a0c0d88721046e335c648814b039a075c228884f105634fc04982cf20b906c63cd8ead0e35041e3668b230e022b743d5810395de1174772400d80622cdc6aa80a70062016c31c863d1b060b9c3808b350c6e187c3668103104e0f8400687b7064e10e421981b30762293c1a38a88801b0f8456e8b2b15fe12244df8a3512ae253c5c8883f12f63134767859b0e8207f406782d5001a0a0c54f8b310e8a2e4a081c0a70062016c3808add165618dc57f8b350c3e1b3444b8ed2814f00c459b8d5502121c1425a803114da2cdc02d861f16462cac59a89bf146a1b3405381071e062c6408185730f562a2476581dd068a15f42d987b30e421ca43958ceb12a2255c4a7825b185a2e4441f869b1d1206c457f870b04c30ea446d41b18c9219341ac410380b6187c084803116462cac59a86cd15de17f43d8895112b230b448f83070f8e199c598810315120d1415d41038f62256448f894f107e2d644ab8b9112a22f741d888a3020604ec0a1823719be34544a541038762228c17a84070c3e363c1c58a9f07920f8419c82071b060c54324816f02062bfa083c0a7006204243828b3700b62cd431c863d104e15bc6c182e9036229b45918b2b0d9a041c1308a8883630ba43908dfd0eae3bc2083c6390c7a360c1f08b230d9a0ec435281b119320d4423f8957172237ca053c1090e0a12d40188a6d166e016c5918b2b166a1b345658897089e21cc1a5891d12a2255c6168c3517220c1c1f581071632029c3d58a89079f0e844e640a78c3e26fc51a8aef127a17f439b866510a223cc2b0853b014d041e59a8b23112e21cc4a88c3514da2b2c1a58b37079e041c2df858f0f56028c6788a88820f18e431e8d830d9a2bbc75781070a7a0684261453d964630d45368b35069627dc4df8a3515123b6c29e872c8987041c141838f10be178c09d841e879f18e431e8d830bba183c746841f1ff9016e0188fab00622cdc1e7805b098509866f683451795016e0188b37079e016c78182611d19016e0188b37079e016c261ceaf1712130c6a18ceb129616de39987e880b700c459b83cf00b62bbc64282619d5e0ecc39a827d190e098202dc5ef0062016c5448b3702122c8c59a86cd0f620aec4a8834517ba29b43808b8315b90aee59186cd166a1ec44a88a890a722b743808a6d0afa07743ed8d7080b71eac02d42618cd20e3a02dc3cf076200c459b805b09863aaa02dc03115de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194413b870102a21f2c05f8fec82a3054455642778f62253c41f900904931f2c551894f107e402a056c00d0ea6006c3c08483046e1c8402e86cd0c261ec44a8894f185a20fc30c8fbd0fe6187c32880ad096a1c0471883bd049202fe4648878815b21242df859e8037006c257800d0ea6006c40e84cd1a2a0c5402e8673015a135c5aa87f30c7602fc380824f03ee21e2127c81d113d07de0078bad1b663164485839b1ddd02fe006881d0ea61c1433c82f10f3502b6006881d0ce61d4c2668d150c16184c24886790e02159c25f84cd181e1fe41e483ed080202b200dc31500ba00343a986cd049e120c0fb80bf0e0209dc26b8b550fe6187c328863b1c2e34543d8893b1a46235c490895d121e00bc48588cb0036257c4a8894f12b20d041d08c2d186a20fc48f82f9175632b445a8ecf03ae3b3474f8b6084ef1d4c3058c850c2219e4176879a83ef003402e8315049e09dc1b284d70ca2345431d864f0ce61d4c12d83cf0e0213cc68a81f7077e135c03a83d90d22416a1ecc3bf0ea63f5c3fa43cf8e0a15c43cd82e71f390d963a984be84ef0034334824f862a096c02e800d0ea6206c3c683cf077e0f6438283650c9e194432587ef1a2a116426b88df1f3a01d41278069027203042c7816b0bae0464050424f8f1e1a2c13b824e8a771f2c5d644598ca2193c64285dd201e09721b2c3cf0f1a096c006875306ca350c5aa85e911be1a221b2c6cd079e0f6402e800d10361ec44ab8b9112a230d43828233077e0c5412d87530bb6184c642828b1cd21a84352836516522b2455a8a87162e0e541a08ca319be073429d8a8d012609b4461816d12b621044a78b5912a2222c1e483fd081e10441bf8a9d1b5a067445543658d9a003402e825b062a206c1e783d90e0a08cc2f78753190a39a435086a500f60a2c3d889511812167c309895b1082255c5c888e7185a33646528d890f96314c45a836514e22a8466f8211068214ec2568695118628241e48dc11c4a11645db8aa68d4b352c12e43658f960d92350c315190a1b341e7805d001a1ec44a88c35077e1a2c0e689dd07f63ffc3508ac9156a328454346a1985a362434c87cb0fb629c411d8a8a87b3003402e83cf077e206c18a825b0ea61c041ec864f0ca234540fb84bf09ae13cc2d980750d1601a4348c1390182163c0b585c503751a2e13b8a8c87b30c542d983cf001a1d4c1ec8d4316aa17a4344cca71a2a40821ecc00d11860c54642800d00ba0f3c1df87010ea639a40fb8a8d04ee100429d8d4b001e0ff41de8fec879f003418a87530d9a02fc38083cf0c3e19443258d150f62253c41f83d91c2e135c49d890f18fa006a1e7c753144a0bf205fc31500ba00343668ee91c6202fc4a88c85148230d470b84d716aa19446918d151242242c47783cf12bd19e6334864f0ae119ce032806720b519c62df86088cd31d4c3f9460998fa2ca22dfcc7d1949135e28384d689cb003c4af88d7124225cc4b7802f11961cb2257c1ff00190ef63e58f6706cb29c411f8aa0862b01743d6425d8026057e007853a817f2dac00640ad801e136a02ec7ab001a1d4c366805d0f021e1411b873509061ec44a7883f017e13341de80ad0e020d945fc843302be0fb418481e70fe63ef430f813f801e004c18a40ad8ea6133409f894103ea02b438f8505002206661f68fb8827f0ef426681a90fea3ef45b883c907da003c62c80ed1d6e226a05fc6cd001a06643a9805d0f02120c3d8894f107e25446048c2d0e661cd411b87830e4204fc38085cf09ca16fc4248609072602fc00c81e7095e3f1c3fa87f30ca201bc82240bf817e120c30c87f50fe62dcc30f86510b2e033c12e81bb02d6178c38f425d86d2097409440bf817e2344283853a8b7f1cd43c087530fea1fcc7de86510bba1c7c1408b7284bb097418444e58e021d4c09d863110be0764142835987f2120c3f98fbd0c3e299400783159a6603b4182cc7d127504fe366800d03321d4c02e878109061ec44a88c090e661cd411b87830e421c1425a813f062a0d6400c847b0cd23fb43048393060a01342e984e4860b030c18285be8cd31fd47de84048c1314f43ef45bf86120c9c1aa82488a7b1f2c8244305839a02b438f8505060a1ec44ac891f12a230b43fa87f3080a187c2f18fed02d6064429e859b8cce336229ec6991d350d6624187b106b201342e9853d08f613962728b5509650d661ac853d8a0e1c7c5b987f4862b1d4c18a80ad0e3e17743f944838c961fca1acc0c3129e20fc29d8139014217a406780e70c3e19a218ac7530bde059c0b48309064e09241aa88c90fea1fcc7de805b1c0e0ff430f848284931ecc4ab8b9112a230b47f68ca51b12314c64887cb006a28245528a551516071e22b8248827f1ccc39a82370ea60ee409d863110be076414280ad062a0ee409d8c471d32256448f894f107e255c5c8895117ba30b45b883f90bde1fcc7de861f0c96299406a800f1a6621e40768f0b0cca25cc48588ef1f3215e428984c280bb06640068753038e0d6440e84cd1a2a017438082f10f3604fc0328b550ae104fe0ff813e899b0fbc32887f880bb00340cc835904b6071c382805d0776133429e804d03fe018c6a687530b361c6229ec06306ce030c0d6853c899b0d6412d81c70e0a01741dd800d103a06643a986cd092201a42ad87910ace) (ReplayFast.packedGroup 6 0xd621b2c305008a0d94380800d11860f241fb83f507f23ef400780110026136a1ecc849140a11743938153020d0d96006804505fe0c1436687b112ae2e4446183f91f7a13343f94315963a2c945898ae915ae2be47a8848908ba28b432e8f5285ff192c272831480bb003417f86510c9e0114182805d04c3358443c405d8d9a006c006804500ba1c041b285731dd225444a7883f096a0bfc30f87c704c10bfe366805d0e020034182801b0b7e1d7c35188c280bb00340228365060a006c366805d0c760f6463a89570f8e2e4417f43d9964a2a0c5628ad715f20d043d9895717220f6202ec00d008a0d9400d86cd0f62017430f86b70d161ec202ec6cd001a01141b287b112ae2e44182801b00ba1f1c17fcb2916422b2456d8a8715fa2ecc1a08741106619ca02ec7b112b621044a78b5912ae2e444a88c2d163a2c945978a83158a2c4c56b8af917660d043a082b30ff220cc1e4868b0c4613ca022c30506fa006c00686cd1036017430f864b008a0bd43d587b112a2255c4a7895912b630b45c8883f123e210480e82ff096a1c0426187c7137627cc5948b2115922bb458b8afd140a29ac39b8597069639545de840d10a24144732440d8e4e1032261c7b112b2247c4a7883f12ae2e444a88bdd185a2c745928b2f158a2c4c5748a6715f2110c49e834b098615e217fc6cd0f62253c41f8957172225446168d0702a2137c5694045801a0174325861f1036006c36682ff0f6225444ab894f12b230b461a8b91107e247c80e8539096a1c0471886090f8e26ec5948b2115922bb458b8a8715fa28145359015008a1a9c5de85748c132cbc54189ed13662b1457484430e5914e63d8894f107e254468385390eee406c3e3860885ff003402e864b0c3e206c00d86cd0ae631d44a8894f12b230b461a883f123e1aec25a870104c212d42b984f11c62192c30f87c7137628c45648b17150e2bf4535899b0d4e15f477b87250e16118446e8057073e3b3417f42619c6230b458e8b25165e2a0c51589b314ce2be467f83eb19aa0774385872904c11aee34586b78f8e3cca348c74517261ad2345c94f107e3d4202ec00d0eea206c182801b0d9a20cc02e84b50e021a2c3d58c750d221a84278800d12ae2e4438084b50eea20cc36687c7137627cc5188b2915922bf454e8a6b066a081c35a848d13211a960438a0c8d43255c5c88b1d164a28ac4f689b3158a2ba45338a9908863d4c0e3c335038d1a464198b6f1b222d2c1fb88e3093a317400a8b8911f220f2345c05d0e020034182877500361b342dfc8330b7e3ba44ab8b9109e21f1c5948a87153a29ac68587090af916fe5978a8309232b141d08fe480bb003418287750f021e3c40d801b0d9a1c142df805d0f5631d4727895112ae253c6168bdd172220fc345849109e20546344901b0f8e054458b449188861242345cb6f1b2217a42f283f7070e041427b885e80bb01743d644438f9a2cba02ec00d0d9a0c143ba88331ffe16fc5c4801b0bd217940a081f300ba110c27886738ce61eca221c6cd163a2cbc5418ac506821ec4159844280bb01742d188331ccd16fe00d86cd0bde16fc63a895117ba124427886898f8e2bb456d845d1bf514e63448539165e2a0c51589ed13662b143968ae88d1326ac51189e516422b94560872d14fd14e63e38aed0a722b6a2dfc78f0eea003440d83050036321414585bf18ea1eac221467995922c5c54e8afd017e2932221c95b1082253c41f8b5912ae254461684428ce71f1c4dd8a3116522b6c54e8afd08a3255c5c884890d6a2ecc3a2894f107e254461687091a6e1a5c2288b9288872e4440d87750d9a20cc4618fff07920fdc1fc8673088613c63e38b2088871f1c4dd89f314622ca45648b1715b621e454e8a8715fa122443485351f6a1f041068d3910b6114422184f1109d19ce5928af9177a13ca2dfcc85001a2dbc6c8883307920fdc3d581050a6a0a2c38286cd1ffe1ecc4a8894f12b630b45ac884109e61f1c0068ac9153a2a1c18887c1019e07f402e85a50b5632dc2f685b1028640ec0f2803e89e72c745928b2f150628ac4f689b3158a2c4c56b8a991b8222d43e0820d07b913962418b4b1f7a230c3b08fb289bf2c6c63e8af4899b1d043b080ed0022003c0098d33176624ea257cff30026234a248cb1d15d22e0c56b43158c96120c7de88c30ec20c5408244598ade18ec26f8e910b92366c79743d997661d043f943cf8ec20fec3fa43bd87fa21e21b2c64b09063ef44618761062a3f342d78104862b192c0c4818500ba17b2182c01b0fa905465948aed177a2c8465d8a3113e626ec56d8849201212245d9845d0e4e189c35a82bd02a6217205fc19f001501765a58d6e803700343a9801b0f0201740ff800d099a1fcc327889f1f3902b61b5843880bb006c39a800d015a017431d8ed880bb003400d8781015a08dc09d81d90ea61c8402e86cd017e1ec44a88c090fe6193c32881511c2e004c06a88791b6600444e2821082a3194432785ef1bc617741c58ba107ee299427240bf803608dc056813b001a1d4c3c084830e6a1c8402e86cd0c260bf45aa85eb0c3e194470b850702a203546d98011017e0d04485870119aa316205fc7b1129e20fc05f415187ee158c03a40bf81da34cc0088304815b02b400d800d0ea61e04241872100ba1b345aa87f30c3e)) (q (ReplayFast.packedGroup 6 0x17b2055c0db01563c5a2e7c3ed07de181a2dfc5510a1515d657c8b85149114f605d80728a732b1419a8a98817f2aac5508a8b154e02fc51f451d80f63e3227dc51913f513ce40f88b289e3027c45c85ed0a4617a2272ce2f206201d21e1c50513910a8608682a10785137e0bf81890255130e27f8b8089830fb41f78878881b0bac21843158a62179209fcaed19162a1a00dc00d027e0c54599801b18d20ea47e9401b801a006c18a813f081a130c26f87530e621302261c01b027e003418a8fbd081b00343c08775081a130c260c981190e1c64303828508b110363c08d4b09850c560e3813f80361be437b804f001a1b3418a840d0c3e193c328864b0c761e9c2e787b1129e20fc27284c309821cec240813b029a04fc1fb838b034233ac0b081650bf20dd4096413f802204fa272c6f70e620ea44b6813e881b006c18a800d11aa1bdc37c86cd081a130c26fc4c10ee61fca261c781098110363a987311302321c38c8d4b050a103422c8d33001e03b444d87b1127640ac477445987f23d1c039440d96de041218ac00d062a006c37b86cd0c96187c13b4315801a230c00683150cd21f521f5c1770c650f6629185ec877b1ea454343158d9a003400d86f90f02206c40e83150faa1ec44a88d4b1e3a1ea44e983d9077a3fb21ecc53d0f96263c4e88a0915421cb455243158f4e006a130c5df1e25006e00d800d04c20c546348f6b075337e411b813b03b1084e634876107ee084c6768e16862b0034461801b001a09841fb83f90c0e0c547de43598a0a0bfc5478b54836314140d84315801a006c13083f707f2181c59987811a963f4a182c3b709f501761f783ed00b90bfe11b8d4a84c3006c0e3cab30f962cca0a9c61f0cc901863b087f480bb3ef430340458bde17aa00dc01b008a13c458e4045801a011402e863b060a0f94461405d808a003418283e500ba1b3440e87b112b2247c4a7883f12ae2e4417f801b00c20d940a98705096a230c30f864f0ca240743e389bb13e62ca453588790ec216540d4848d153a0ce44c8415386ca0f9440e86cd0e02367434490130eee31f46db8bb280c31b343d88959123e253c41f89571722239c4a88bdd185a20745928a2b13662ba457c8b2f1626110c8268315127a15e422e8701177a299c1f580610c3e199c63d866480c3303c3fc815315310176022800d060a0f94030805d103a1b343e38b2914d61ec44ab8b91038e193c3288260838f303c3fc8a9d02a71d046854151903a01fe3b0889e80c301740068045103a0bfc36687010f62255c5c8830507ca1f1c5948adb15fa34745d9405d80360034022881d165e0bfc57c8b1d0ae61f84366805d0e0a12d43d58b250f6225446168a6707d6253c41f8957172230644d98a2b150633fc1a281dd0afa0ea403f872910a2015c4a188dd08c210fc5de874f0d6101760068045103a006c36682ff15f21ec44ab8b91164a1c0456b8bb30e8206543ea404582a213c40a8800d060a017431d88d5008a018436681530e0a12d422c85ef0f62255c5c887c7137627cc5188b2915922bb45358a9d038e37ea0a9c151001a017432d804500c20bfc36685db0e021ec44a8868912ae239c61680830f8e26ec57683d915b5020e513808314210546006830500ba18ec46a804500c20bfc00d87e10d9a2c745928a2b13da26cc5628ae915f21ec45978a9912a2255c4a78335185a2e4441f893d177a054456b870108b2299c2f782071ea61ad422b899082a312245d9845d19121ad415e874f02a61cac337405d801a0c14022806105fe1b343d8895112ae253c4ac8c2d172220fc48f81510e020d6402e864f0ca20534278861f0f8e40741b289bb13e62ca45648aed162e29ac5028a9d0b2e1cdc72a840d177a037442e405d86b205443808061008a017417a830509e2003446a86cd05fe0df43e387b112b621044a7883f12ae2e444a88bdd185a0d944dd89f314622ca45648aed162e29ac5028a9d069639542068d0b177a1d043fc83c91eee39921b2c7c715f90d660a88701096a0184366800d008a0bfc00d83590c3e130a1acc1510e0212d403086cd001a1ec4182801b11aa1a820a8c0610d9a003402287b1129e20fc4ab88e705fe006c18a84f10d9a006c006804505fe01843d8895711ce253c41f8315172225446168150829b0fd4680898880c31eac02ec00d008a0bfc182801b0d9a01741b2861f0c9e194431d87b112a2255c4a78959186a2e4441f891f203a0d6425a870109be018458d8a6315822c3c57a8a7f1caa165c5de814d0bde35847c982df8022004c485414d95ca1cdc4f289ab13b2199c332816f0a26317a030c63b0c3e137c71887b112a230d4328864f00c217bc6b08f931b6600440098c5903ba25cc7b18c7280c338c43d88959123e40744a7883f12ae2e444a88c2d09ca265c03089e915022b9c5618b1101da1a9c65d82b10fc61652030ce31132e1ec44ac891f203a253c41f8957172230644a88bdd185a00d416f8cbb0b2e15e45ef8bbd1d3e115c5b686670cca05340b7856100c223cc52886a710a10b7e55c8ae314ee0b7c52d86670cca1a9c752819d0a263e82272caf715be2bcc4cf89db1576297465d87371caa103428e805289bf1ec44ac891f203a18244a843598d9a003402283650f62253c41f89571722194432782ff060a13346b087f50022) (q (ReplayFast.packedGroup 6 0x1e942e545b7850a289c7398755002205041c785b7034128b60a18403001e3f441c580591a95289e3ab82831ce5274e1d480111e72274a512c4c300d1288e32884588ff70684034813b0ff5252e5f3894a943b15ac2734a1788f220547de89fb1a65284e7de887892c701b447189631135261e4c3874e93b311e440a8fbd1386276406a4a119e260a22506c625183d281624686b0940311e440a8fbd13f6210a4ffc479102a3ef46d989fb8ca20fe43fb45cb8f42172a4f4cc090421279623c88151f7a0de44b589d98ca21fda458c1970cd521ee0cf8ebf0c55011e47d887b1162011a4ebc3f913a51a8635089d307520b7a4e9c1411f3e2732350c3f71e720fe400986a0939b01e4328897708b1270e1fb83f901a925de28383a486f30fdc1bc4965964a03b4446c3f70ed6223243bc8a31e261f4c0504777863e21dc19245cb91b2172c4e189650a92154c4e9854f0f5e24e477982ff1a9604ec39085eb0bde1f1458b8b2915da32d43bb8c7115b61bf42e6897709c629ac4cd844d1399274e30f880316562bbc57f8b1916462cdc2fe8cf91f522b742e686fd12ee138c536844d03ba2736369892693931f1457e49c38b9625943d789391de626e62828b4f05fd25962e587af127226e432c8df11146061c0c5818d1bc60e4478985eb078e01940b280a112c926e62e587af1272265c4e189971372360a4e1ce7d13733bcc4dbcdf90e6a08dc5208de302b526ae0dc816102b5267e5658a9f06520e845918b2b14da3b7c4d287211bf1265e03c81410bd217b42918de311f218741c78167122225962e7850b00320a222e7c507050a01ca2e5c8d90f5e24e423c88150c823ef42e5861f0ca2003c076896b00260044699803912ca380c48589c519f225bc37e85cd1061172e40a84790fee260c79c83f9001e004c71140618b9626d202ec81d00ba3ef463485cf00c1017640e805d0fed24e60e3893911b1265629b802093171c843cb49398fa2071a381c36d0e061f0a3f2c6ff0fc91f4649c87d10c76262c63249918b8e2faa4c5c9390fa218ec74b42db82561bf42e3856f005201344ce412b904a1a1c0d9836f0b963f2437f804f136a04b409580e511c6033417483e705b51a0e1b686830051257e173895e9313208c1b682f11bae19640c68dae930b1e746b2879692cb03541ed8843184a21e23e8c965155e26143e88b2a930b2abc3e5864092cb24e44c28964914f0fb44534985930a2ad46aa864f0ca226045d649859d2e193c3288f9b13030fb44bd496b801e004c4b5497f87f625ee40a806092ef173402587031c5219640c581811b4125be0078013002224ea4b5c01112e5259649c896512d62ad24b6c7311e3925ae49c89651d0a24e432089658f962a9c5528aa12092319455588110c3e3d0451f83a10c9e194440a8bad0ec21fd416283fb15160ca44b287a11559259667c8aa30dfa36ac3cb8a550e4226924afc6ff0f2d250e2e4856f1ba5250640d8668927316fc55987cb0b7e2cca396c6d313210086010872c80471b4c01142439026090a487c04b121d24b619e8f5a88270fec20944838da22eca19fc7630906009c62187f30caa01bc365808105961c7c78e852516bd011e19f80469233021c732462b943a18aa0efc32d03bd1cb650e8c5480bf203c39640238046017a341c8270d0524460a18938921f171480248cf867e233a339c6730d0d104e3b7841292071c4c4c246df8ca61b7a423c5ff108d0d66327835891e7192c49648eb8dd6324a434c34110d1107e031841e89e7191c27944018802350a46fc18d14c9236e2d889fe91ab15bc4db48d386fa37fa3cdc6370f35231617a8b4090c701f45a4450f8f56281a220c50f08810d5e223835680b30ab402c47bb86d61eea059c0b30bfe15e23a5c627032e199a27ac86710c6165431184f487af0f5c3a587ea8e8f1d1c10686b29173078c11f48b58e62352a455c7fd063e1d843af9054914330941ca8d291665227e2d28a130b5508d623f823490e71e7c6ea857090933b144668dce8f0b1fcc3fb8fbd0ec21e12422c6fb04d1041e6558519020d2026058832d114120162e587e48fe309ac13382e704611f961b887c28fc713ac2768f1b0aaa14743fe417d904215bc0be87c28f9b20944dc479b8b6a16946f5881712311a1e41285cb06de1f0a0dac333198105f63cd868f0d0e058c0be81b48f3720842b78bfb0d0e047c79284eb088a3fba341c2f104d209ac0e28c7f03f210ec15586828f231f1459147858b7204140c281891ade17b22dfcc8113061f52015c00f0026254c2df80650a4600aa3c1cb370ef32b2c5278c2515111dce3b98aa48eef200c7618ac91e8229323bacf0d162d1dce3e58aec8e8b2abc3e58b288e871d0c3a2861c8e8714c43a1474582d2058c21d47438a521e7a39dcda902451b6636c8a628e4b3b0c80446f9802e16fc2f646f595122b746ad8a6c8d6f0f246e746a391c6003c78446a1801e242a345c5e90bca07cc7c7413f827e2932344c45d15b90b7e00782de8c1318243ea89831f5618243ea89831e4517562ea867390421bf437f804f06de06cc2e5812b0d1e26d40c4904e8bab0d7437e86ff009e06cc2e5812b025a1754072860f019919be0e2803c8bf317e42d2465d964a18ce3e38b288bf3168c0f985f88c131f5400d87ff0cd200322fcc5e5118a) (ReplayFast.packedGroup 6 0x2c8c54f8a8914da0e841988d088ef318e431e8e7e805b210c12382df12de25ac0168db28e870bcc14e82a507111bd615581f88da321d4034468b8b9621d2331c07900fa0b3437d83910712099409d85588c5f0a8c2e5838e8c5b2bf45768a87101229322dcc2c50f3916de3988df886df035443c8d3312d6360c44d884310ca36ca030c36f03660182280c27d0c5a1c721b0c36117ea01bc18f442b885605047a38f9f00e510ae03c807b12ed06de0a083f31e263a346744047836e011c32585bf1e761e9421588150f0a3f343fb449387ca1fda215c07b132d011e0238c808053208c1b6802905e21bfc2de89850092211207ac9b313da28ac42e4047808e3bca068c03f007616aa023c0d1008e06dc07a85b91f9218bc324864d085614042db84928c5f169444487e9026218bc780801507c603da317cf05013618bc1f0891081eb1bd40688047036e1e8407a86490c9a10ac28087a5045e16de00883e11a7d08be7a785bd045d140632686490c5e0f84007422f92e623bc49d890b12ba245c331892081eb06dc34588f90a0203d400c82850b6e26e40fd84ad03963e3c1178001011103d60db80f509fe1ccc3688c87007d03d60db80f50d151bd63d281b7008e0db43d086f50c9219343a1836d00520bc437f85bd009209a4135806f00da0b2410a8c7f07111bd60db804706da034437a81b7008e0db43a1c5b91d251bd6345882305e21bfc3a1459d80f601e40a08073074a0a2429183988a0318bc0a183e307c2305c08240f58c3a04ec2f6889f0a0e00ea068c04707be06dc1ae8c4b01ea0c7472380d10c92140482540d1808e0f7c068835d063a3bcc314806709fe2904298898d0471140616182c907223634411843881a306dc023835d189603d41ef89e3063a167448680d100da410c28085ed0bca04ec30e85290a62208c17886ff0f3d011e0238c808b370b9c1ebc21b04d10cae2fe805b033e166a023c1b7008e23643d287a10dea0cac324864d0d460f5c77946a38d462cda1ebc70706fa1f14564896907ad0cae3d281b7065616e43f58ef28deb1e9419581b70b721bd477947498f8e2b1237ac20113021faa044c089071d10ae28388bd0eae221a1ebcaed165226ec5438ac914d628c454e82931642081c22f8f69117630b461a8ded1cc610ac729432b808e06dc46c87a50f420cac779837d025a23f4324864d07ae1a8e4cf8d8287af0df43e2812c86573bcc3d281b711fa19243268201130222f4008800f0f7a0caa100c3f11a7d04b65768b2115b611741494047836e08043d2804715de2c6435183d7166e1bd43bc86490c9a04b2351c04716322bbc0db82010f4a1d243c14047808e3bca096c5b90f4a0dc402586a305ce26ac39c8da1025a0b240738e8301991bd62dc87a50dea22242d185a506e2265c24c80e711c6124c17382150e71011e0db82010b721e9425a87a10466236440183d70e922d9c3f5864d1b261f145268ac9153a011c1ea82851a2a233c11b839314511fae4db88890b4a265c47147498b721e941b8804b0e9226dc44489970d451d2602586490c9a1a8c69f82e700de1ce21ebc5b906c216744ff890d111203d4471404795da2ca44dd8a4d150e2c845648a9d146227cc1ea8047119e24744b88393073a0e7c416861f07ae1fac3a4887a905b16943f48f0501e218bc51682cb19a508063d28201166e2c6457787a116462cac56e8be10e423d140db88fd1bf2352c3268d8284031e9410046d19f1e17b2100ca010f42200c77986ff036e1ebc38388d911fa19243268d9304021b441b88b670f8a20b2368c7c5196a2b2454e8adb10f21b4422e8d3f05060b9c6fc806f046e098c51481cd0726081247ec9b713c920b64dd8a4d150e2c845648a9d15b628c447e80b107aa1b4422e85fb0bfe233c1ce8e53105928e60fc87f091fb26ec5268a8716422b2454e8adb146202c422e819f07aa1b447358c3b119e23f42af839d073e2e1c7298696942f1f1c5924a01836e0d8448687a50b3a279477949ff8b3a0d845fa85ab113e0c7c10b85ed07e601bc0a18f5c8b3b0d84486859d130127964dc89970209272647a85608b3b0d84486859c935f168c2d287e9093a26ba3c8c5a30b4a07cc3c849c785920b3c1c449af8262262e2f689af0bd11bd62d2888909e21bd22cec6490c9a16740368bf4930319243268f60921b0fc444c433186520cc4528487f86520c423f4c5a30b4a11243c8c1310bd91c962d181f30bc91bd62d28889132e03da2e5c2ad078d11f6297847c865700ec01e8320836f1ebc49c81b7142e06dc4e48afe836f1e940db41df9bce271a0dbc5cb10461e843d78939036e0f944f289811f7a1fdc4ff89fb01da21e430f896305be0f6c2fe8cf916ea25bc7e48a00836f3bcc6ca87af12722db43d789390b961e843f486f5036e23641be81df0bfa1e443e2832a836f208c17886ff06da26243a189b9148217a403380630e6a0ecc0a08df90f3e10ec03685710e7206da37ac20116550cae5368a9f03ba1b4c19586f518f23f2452741df90462a1c59089bb1d86077c7e48adb0e4a117436889050526351c61682f10dfe1d044c586968fd3172c3d7893907be0d7418e831f0c52019403387330fd239ec11c8e450dfe26247c141df94622a745268ce3120a243461a887f03bd289e28285ea939b274c4e68d328b97)))) (q (q (ReplayFast.packedGroup 6 0x3ee1fc814101f516d61d085b48c6f0fec800462d833e28fa046c08d064917561fd87fc8ba3193c32887ef1132412a2dfc64f0ca2004a2dacb450421167632787690361154e0078013007110861d48a23124236cc0a184208a3b2a9c5458a3f14e2128606c819f0941131628e83ff00de1f72253c0d9033e0f2c25044a5956a2b2458b8a9d149a2a1c4248afc89430c444668dc0884b193c62044218c9e305220dc6e906c10f66255804687ab010c22480468783141c4a943738ece1c7a014c02906e620544fd422f82820fe41174373805200b4374881508f23ef41b0c75919290d7600c801109561dbc70a43518ede01d424d86c086530fdc51742c78eda129436041b780b21e6208fc2611bc61a12014c11f005218f401686e9036e19344c4818d028201e44de8ef30ea23e7c7e1422f80f20cc2014c02d023e1ba41b7802918da0042014c1b7005a1ba4411811f06de011c16386590f42128401484a7027e1e941a88373045d0b1e1b7832900220b1a194c75d05d2318c6d88677019506de08f802d0dd20dbc0db801918da004431e8141031a228c7cf87a51bc6098466741b7805a047c374836f0f4a0d843a88d4f037a39ec09d83290c7a0d740db85071d82378c45143a595920f5454e4329827e0ca464a4361805a047c1b080790282063419843618dd21e941b7813f06c206dc00783739f8a315a1b0c6e906de04fc00b801306c21d747e282c310421e8436c879686df154c2ab86c086c7178c22543618cb228dc023435d8316063443b43518cb234f4023433194220e42194c76705061c7c62b8507007d0b1e31e889d001e06da161c2c705861b0a0f5c1eb10bd0c5653f822595ea2a546e78a4484032bfc5448a9f1b9e293a08fc02d023e3bcc3a88ed9037b09f439a871882fb050c0de8b88823f00b4374811f0402005400c8c6d02fa01ec3ad8b7f1ebe02443608219044a072468b804f080603fc3d288230f3a1094210841b0f860e3c39d85d085b71afc3cc426180ca378212fcabf15261f0453e4201805a1ba40be875b00861b042f684a506a105f608f802d0dd204fc1f1817c837b0f64605417d8f4a265a09fc04700de2e74361411f805a1ba409f8b7f023d04fe7a3802d0dd204fc03d807d0eb63d7c02180910d8212942a38077043207246d18391027605f44118ceb062a1e520bec6e90e8635cc3d285ca827f00b4374811f827e06f44118f47005a1ba408f81b702fa23e42ce80470026126c174875d130904fe01686e9027e06f66368011031f050478040fb81f606f40c7413f9e8e00b4374811f036e05f409f8449074a17b43ae813b0d86187416185310a521e620dbc03d007e1b1a0bec5e50bd205040238449007d047e7a3811f0ea208dc245813b17e504fe47c802d0dd21b1c360875d0df60a240a087a51bc60e32096c4a5169904ae009801101a1047e7a3842b003a004c008803f1b7e405a083c625120e2832058caf516463a742ca40478d8e1bec36040438aa21534360402d808e00b43cd88170c7636ec2df8f3b07ee0fe446c87a50f4219044ec8fbd13060e8479c896300260b7c00780ed0086251419483210e462694123404387f20fdc1e48db306f2270c4b188791a66041c421402d808e1ebc46c802d0fa218dc2df402d8f42011c01686370b6a37ac02188250f9a18dc2d280610e4a07cc3068e8d19d613141c483df07c21e4408281b30a8e1a3a021c047005a18dc2da85a50f42010c37e817c80c305040c48f008087011c01686371bd607cc2f681410b6a1c9474684c50c1e16943c18ef2805b1e9402380b1008618e431e82db005a0f8473f402d8f421e94341812b005a34fc77940438162011c3d087cd0162047c3d28047025a013c0308ef313723b6439a813f1bf20f8c021413f8f0a18a2096c0b10f421e943418046823f011c41283df06ba312c18e812d023e18e431e904a825b0b241618391087206cc046411f86ba0f7c02387a5036e175434340b18f421e940238821027e18e431e82010162171c37e856f0f8626742dc812d06e6047c4c882611d1904b637e85b90c5a097a058c201008e04fc31e863906fa1e843d288d9016204b43e286a281630804023813f0c7a18e441087a10f4a196c37f832100920dbc17380b1066216e472c85f50ada09944af82ab0e7d0cc617386ff0f421e9433183311e4e257a058c5db016234fa100c047027e1de41008ef2827f04fc779433185ce198c3cb8db10d161cfa0dbcf01011a0c7a09fc37d0f421e9402389b90f0a06dc76c827d0e6a102c5b18df9078212cc46a813f064204b43e283308643208437f8804827f26e41b7865b0bb610ac058c3c901621f1409f41b78f421e940238201036e004c471806d096611ec1b0832111aa0d8c01647bd8a9a138a3c2c0670c1a29023c1ce45046e1c6a166cf7f07120e4415289f084bf1bf46d5825f06de1e743cf82cd0db33c9c2e583888b7317d42dc84028c5b1bf46d5825f06de1d5c3ce439d8546334a09fcaef15fe2b2c54f8a89149e041e1d0880881632bf44dd8b3714622b2454e8a87149a02c46e7839f073a22ec5ee8107027d02c656483d50c59010e4b588431a6625bc0768db31136091c06c80b1065a010c1038fce8ce7311436c8ad280c319cc31e80608d07208437f8683100a012236cc6d916350cc65778add1596) (q (ReplayFast.packedGroup 6 0x192c32881b7103a0bbc23589850f3e16fc0768d33001e25bc00887410902242c36a8489126106de0d887a3003618ec327833f0c2215c4642828b0c2617bc325861f0ef20ac43b082e3036e26143cc87ef00b2120415182ab05aa157c3d887b5197e0c9c10d82af0ece031c18447798ca2193c2df800f0d3f00447b841b78c76193c3b083f7036d01fe7df87ff00fd0cfe19f87d48d23332c258cb9719210cfe31d86510c9e1e8c19f84b1099b11dc63444b1867e1ffc6b04477a0460f6a19fc7a3067e3daa235c761103a0ba44c2433f8c96194432781b1067e20741f28d610fea03b4699896f0e82122436a8d34867f0cfc72e8e4d17ce1e9c3d5813b03621e8c00d864b0c761944327847706160fd40a68f5512c61fb4339846b0ae21a7c034446b889a11ac130827518e511de22681b10f46006c325863b0ca2193c30f8b3b0f6a25444ab894f12b230b45c8883f123e133480e8691096215c403484770b7e0b8c3cc8721142e32442ebc7c7163912c6226846b04c209d4485894512761b6c6fb433f8f4e18ec32587a30f5606c400d864f0962194419f830b029a258c3f685d70ae21e14031869f85c61a7a2ebc06704c21de219fc63b0c961e8c3d581b10036193c25886510c3e2cec3da8957129e25645c8883f123e407434884cd067e163c2eb87830ae21e14031869f1e560b8c17688e30cf51e1632780690e7e04ec3cc87950bd61fbc2858391058216fa3c1c6510c9e019c13082750ef216fc0078e228ef3193c328827507ee02240a18782867f06c4325864f0ca21e8c31d87ab16761ed44ab8b91099a006c3bc85710f0a01a419f869f05da0dd2266c761099a0b7c36780ec8f0b193c09d81650bd602242df850a867f15c430f8b3b0f6a255c5c8894f107e256448f901d0d2201a419f804f05da1a7c3b080110aa51a7e4c287990fde172c34f47798362187c32587a30c762cec3da89571722253c41f8959123e4074348801b0c9e12c4328806500ce098413a8779067e0ddc05e878311be388a3c1c38b0712178c5ad82888ef301242a980bd1a1a0222348cb2913762bf456d8b2f153a122436a8d7517663b3c348433f867e0f663e38a98867f0f642b88069067e32fc17688450af90cfe1ec857116761ed44ab8b91099a0cfc2bec2ed04d60aac3cc43d996761ed44ab8b9100ce098413a8a39067f1f1c5928af915ae409c5334275802209fc79c838883631e9c13a83d9067e20741ac881b0c9638ec0d8840107921ffc3b187a30afa184c6428611046e15c438c8e691e3a0a7406880810f321eac1fe817f0d9a1bb41ba88db0692071c3a1c7b112b6210402d86a30db223943e587db133235c2351cb17156a2b247628a868afb0d6471d84010ec617942f4874309fe06143c084e5010106c63b1864b065206c45b7808087b31f5413a87590c960ca43518b6f010212a42d585a30b620f56098884c84f72c84543857d14d509d61ec82750c1618ec5f88b551a8638ec0c284ab00de0ae213ac3d90ec609d41ea8e3b0fe610041ac84ab05721b0403782cf0dda1e040c283fd0e322b3413d822887ab0f643b182750f46193c3288491097e1cbc18b83d506e71d8c1b9850709560ae403782c9004e1e0438c437386e6369c16580268ecf28f43da42af855e1ed23a1c5e500861d0a157c8c10db62d0a126c2eb0862093415747438bd2061409f473b95fa2b240da8a9c87b309d43ea43d587b2013c00b83d50d821b0c46885eb088a089c2c781451cae1eac1ba85d702ae048a2afc959123e167c705901d137627cc58b8afd1592199c332874b033a157c721472f903a229237ecc351c16273c59046d98f962a845568a55125a29c235ec76f116d09d613a8763075212440d88e3b07f20202248c64f0ca20202101c7b1129e2d644a88c2d04060e7624889b0840726ec51889f3162e2a7457e8adb16422b245438a6b0f82266c34d88691f6a080c22d885c858f3f943e38a9d16422a1c4cd823a84eb1d6413a8329058e230c1fc87f310360f943d1839d0c2606e43ff86e307921a8c376804f0d9a1eac2bf8a0706ea3dac4da8ee9129e2d642488a9d1f762bf2096c12d00250e762f285e9171204ec1c18387125e0204245854d09ee36e4034866f151909d6163864f0ca20d741ce8c850bba09d432d800f1ee1196e1fb8cec84eb1d6446f85bf182209d4171878105aa096c35e844a873b1944327835d0eb20e740408d6100ea20740a18be70112142c3d58260873b0b1c3ac88df0b7e30443c787810f1a0e742f184491daa0e421cec25b089617ac29986bd0276370c03440479eae011a163c7a30cb60ca435187590fe61ff43ff881b103a0fe464a82c70db21e9c1ce46d9808617921cecc950792184c64281b9073a005407f86c30b161eac50381fd043219ec4628f6b0f6a253c5ac82250d0a124454e87c1159112463e38490873b01dc0a185ed0a8a1534362822905da1e64156839c8d470ca4185883307ea1db439789628d1f069c6a4465b8c9e194431d87590cb6325440e87ef0f560b0e7e282c307220e2409d85cb04c215c43cc468b965a2c7c3918b328d0f2c8477e900c8d0b1b6c36e8a58836f321430885df04ea0b8c2b881b7071919de4bc8a8a87b3193c32883d88cc70674208465b9abe32522c0c7591735116600b814308b203f45c485810141) (ReplayFast.packedGroup 6 0x15ac082855904ca07f432e8d6b163a1f1c75c42498f66255c5c886b50491056e0ad8be9044601d22afc2e71aa114764a8894f186a2d6418986771539146612d8fc50e31144e81b8acc82631ec44a8894f185a2d640988c9115ee291c5408a9715862abc06c89a0826304c453f44c98ca2193c008876b097d12c625887b0891719443278763202e124424584c918d5136e39d8ab4897b16744eb800e890f2bf45268a87153a0d1c52b448380f614144a9446b86ee098a22dc8c516762a1222cc51d154102fe1fd8e0e80172cec00580bf192e19e2228d01709161344635400b94fa28ec5378a79001629ca204c1ef04c50f562a6844913150bf61b58dde85c300ac2d785c5002a1162152ca8704762a72005c19f0666002a124c63312c906c628c85130cc9056e24d844a82632a541708224820b056c368402b8f4600ac59982a51f5d01064eb8606805704c401580410ffe19a2020c131005625043d582a503621e8c00d802b0ea604c40208d9108020924256810503122f22124c75316aa14143098c8511e608dc2a381d0820b00ac09887531b2210040d885f90b6212b40828bc907f60f52020c02b0ea604c402087fc8093350c2f285e909fe04d411b8ca6808300ac3a981b10f46006c15287a705fa1de4020807b02620f2420083ef02fe06141fe8189159a012459d87351cd2013c26d83750e8602f4091404180560d64015813105fa1de43d88041054a1d4c0d887fd0fe6281c40e853b0792256c420895118120fec78e8b3b0e421f2c66c82491542073c32f8dc085fb010415281b1194901060d88b2915b62bf436a84890f62255c5c88041005604c40d88b2915b61b543d1801b0ea61ad417e81850ff90bf60fe807b005604c40d88b290ea617b456680490a0e1cd47348a6b00e6081c6cf8a9c809317b45668ead0e6a0bb43cc40418f4600ac09881b116522b6c36a87b1129e2d644ab8b9111ce254461a82a5156a2c5c00d8eb915b6122436a86b503fa01041ac887880832b6c36a89f3146226ec5438c1b1592328c0e6899b05ce0994131804100920d7c6618eb516fa2a72152c02b026209de3a981bd05f904c63d1864f0ca218ec13b84cd005609dc09887ff114d09de098863b0c9e06c43d1827718d2006c2354277805604c43d1864b0c7606c4328864f0ea6006c40e81a908d6261444d896f01da34cc17886d509121ec41238957040e2e4435a41318c761e8c7df87a3005604c410981c683cb0b0438c41998f521de2098c02b0c9e18ec0d8864b0ca2187c3d581310331074638d829d0f3106663d387450ef209da098c3a907b625bc0768d3301aa36cc4d48bd8806b0d5418f402b833200d43ff81d10262306c249802a826306640e8860b0bca2fc401a87ff026107460cc80350faa05de3ff87a309263efa01ac03502ee066460d81d1005707943af8f7b0055079640f87f283a3207c2494177833200d430585e517e2206c098c1310ada15a428587f30ec224bc0c287f68263206c5f8860b1d221a342e1817a806b00d43d18f6a806b1eac01a8199036204c460d881d0fee3ef41f78104826304c401a8199036205dc2bf85f882ef04c401a8c850bde066419f81770f4e2cec3da894f16b2255c5c888e712a230240d887a30036066450b87790f8e2b5c58e8a83158a2a641ce8211047e0bb4390869503ca07340e841e58e8236443cc83c90ab61f0435784bc83a31ac4359847f03fa07920bbc199026232140d88035067e1e8c2f78b29162e2b6c5978ac9150e1b541a087b712a2255c4a78c3518322e445ac8a9d054a05dc0e68b2103a207bc3218a6b08123d2a19fc3f508a105de5648a8706822b6c0d88b290daa1edc4ac891f129e2d644ab8b9112a230d461689f3146226ec2c8828b0fc2176c54e82a5039a074434d8cd7073e116c428884f12261c2435884871ca23c440bb8634854b2a740d88b2915b61b545438ac90f46006c15283c90c861f0408182ed03fa033c3f342a5953a06c459487a31b221fdc3a0877d0d621acc685847f03fa29ac0f2c5ab0b4640ec08d826283070bb40f6826a806b1f540cc82030069020e0a1817d0df217b42a28799053a0a9466940358262321419f83f50f5606c43f087a716761ed44ab88e70306079450b8779010600d43a4433f8362066422887ab067d114618588331e261d843af814112c50cfe59d87b50f4e1ff43a08182806b2cec3da8957172200d44a7883f16b21f1c57c8a8315323ed45de8db5130d07ce4a4874e83cb2ca44dd8a3115fa2b6c5978a9d16421de4228418392ae2e440c18a170f8e2be456b84831639060e5948afd15b61de45d94131833206c42f285e903e6079439285ab0b62027c0c181311a4a20cc3ea42af8bd2361c0c287f30ebe00aa0f2c7d503320794101c81d092507963d387a30f5606642f282af0bd20504497813b171206c42af8833067e2cec1e483870f6a255c5c8869f0a6a13dc5df80690516080c0f281cb03fa19cc50b87050ef31b3c36a8ad28e0b1ad43e38eb28ce72ca457e8adb1fc23ae2101c6730405157e3af869e867f06643fe42af83321f540dbc76107ee1ff20ccc1b10f46193c328863b067e184c64286110ae206dc3ff8fbf099a0bbc23583ed1fea016424082a308661c1412b8198836f1e8c7b581b10f46006c31d864f067e18442b88c850c26))) (q (ReplayFast.packedGroup 6 0x44601585c50b1e031411b8feb20b503263c481e481231944327861f0f4600ac1bd804304260ea44e984bd0b7e258c1ed80d50aa600fc59c87b509ce13a44ac855b0b8a247c654884280bb194432787a30999010e3d180431f7e1ffc04886130c22017460d817701921d7c08840c980861e8c7c48fbe81231e8c0218fbf0ffe024402e8c1b055d01763d180431f7e193c328805d01921d8423b40c98ca2193c3d18fbf0ffe01743fa83ed08ed024602181770f46010c7df87ff0c9e194402e8d6108ed010e3d58042809b32fc3d9404381921e8c015837b009a11cc23780430122161c2f24091903a3b446a9856718261e54177873e8107012c1ad40438faa00ac02684670192010c76887610ebe17b40be81410d3d010e015804d08de11cc22687a301920dec41980430c2632142c483a70106051412487fd07920fdc04881b91ed50246048802a810720cc015815b07ee238c7088e5701fe18bc041415b90663d1c6c880fe80870324419837d00560134239844d0f460dec2f285e91aa6153402181410276159c7088e5702b63e5c1e481b9162a2a145998afb158e292c54d88c5094106e659d876712a2253c6168b59062a3f2c50b86cf1c3e37dc2ba415b8b8a051427580a300960a4c7b58b3b197e1ecc4a88c2d186a33fc3434111916612ba07dc7b5060e03ec6658a7e81f7332c6478a44809b1f5406487a70406044406487a300560dec0dc82250c26321419f824902b601343af80fb08a101363d1802b06f603241128c85067e056c0dc824902220e9c026415b80560b84111404d86ee321430985ef06f611442b3804d05da1e6439085cb05560a8c1c482630792281c0fe83d4809b0134273849f092e00fc13c815b06922a1458f8b330d1639e459389a514d1056e65f815b07260e741c483c90c85089608880c90bca17a45c48141044a1544228422580561e8c1bd80c902220eac2d785e9027605045c485e5037212d42b9883301221ff422883c9140e0e1c2b384f7177e1534462806909ce0a2c02682ed200e1e640fe872107aa089458a8b3315f62b1c52584a1153508963b38951129e25644ad8c2d16b230a4420822504be121c00f86030c02285c6b58c91087e118446e86a500ad0f567b5876712a2253c6048b5904be121c0e78748837303243d1802b06f6171411181b902820fe41d385ed0fee0f543bd84e2844705f40a182230bd906e6064802b0f460dec08885c50756321419f86130bde06e21d3c3f90ff906e62e281b908a2159c27684e3009611fc24f83a71c220dd405180ff024d0e9e1d38b3b0f6a254461a8687197e0e745438b29133629ac5d28a9c88a3004c34f43ab8bca17a45c48141125e088c008850b007e154c2b589f48447159c3de41118f460324015807d00f21d8460d82230c260eac2ea8111002e13c44c5809d028a114c124c02b0b5e26ba0a2c1b90b8a0922088c7a70f4600ac1bd8761044601e406483ab12a6184c0a283d50d82175460d811108a203dc5e48453838e1d9c4a78b5900b6382c26d44518b8a3be21d5c0c9036d0e9e5428b330d162b1c46285b48447032460d876100f201f43d1802b06f617942f487a70ffa0b141fd83f711d602742c785c506ee044411184c5028a138400b83a70f310446088868b06c10e16025826486f71bac00d4361950a2acc58f8ac7164e114c53442cd8db209ea127ce310f6903263d580c9049e193c328800f0cb61f52116c3fb045909d658a8a8515662ccc57d8ac71536292c46284a6849f193c0648651001e1f5400b802b02862f9c1fb838b0a1615ac2928ff504c103263d586510c9e00ac3d180c9089a11cc1278c6910f22ebc16f86cd0d9e0d84076424f805603242338075049e32142ef87d507ee0eaa110c3fb04420b52127c761049e0324015846700ea09d43ea427f87f6409213ace4d0f461d840158473089a1944327837d07ee09d409d827f072615641669033044208541498fd306fa0a4c65f905e858f049c1ad804b06e90326328864f019216fc34f40c98f4e03243ea42a586be012c2cd4249921e0dd409340c98cb61d8412780c90fa908b605f837a80a3098c02882d484470b9c0318f270f32138451c821504d1044637e8cbf12a23ba2082cbe90dd6088c1a840c98f463dac3d1802b0c9e1944064858f0222006c32585c519fa0fdc3b0861f020a022478983910726098413f805105921e14192855b09c20ddc3b387f112b232fc48f8fe504922c3c5228ca915810416325802b0192163c2e28cfd07ee194432787a3020a3d541bd41058056193c32880c90b1e04443d183f70ec2041403a827504fe0e4c166821502b732fc1634105805617143d183770bc6006c1fb87610032112c26584d302b608b4299813b0209056e2be8a3882231d842288e0d0892056a064c1111d760324044411187ee03140888f1501110446062858501461944327864b00561e8c2f1815b00363dac08880751c0609d427483930ab2012c26e8cbf1dd2254461a8fe50d0e09263e3899b054904463d18f6b0bc60064225847f0c960fdc328864f070a3d540888cbf1c6207f4124438588fe1e8c32585e3018a161432889ab07ee1d84015859d045a34644da84cf0a6604160828069070a3d22299ccbf0a661c841ce827a8b3b2cec3d1801b0c9603142c283f70c9e00ac173804b133a) (q (ReplayFast.packedGroup 6 0x193c021824f0f6a0c9c59d85d10299010e005861f01f2044425a82b112a2253c4ac8bdd107e247c2ca85971dba40745b680430bfa38dc3328667036214dc2b0816f16ad010e023800b0c3e03e44a88bdd180a253c41f85951dba256448f901d16da165c067847f16b230b408884b505622cbc5438ac91652211c247848d00ae2c840648a9d01b603745c980428193193c1fb827f01920c9403a82c908d20d8c1c840578d9e32ec353805710a223d45a385611161045e4a7883f0ce2167a088c1111ed504561b28af88223044432580470c3e1ea435d87b10ef22b5436d8b1a82231f547b5864f0192192c3b08111049e1ed40628b3a8223187c3258047129e20fc7a8864b0c3e1f1c80440c584363372023c64f008e1b8c63680c50f520d4406487d4818b011c3d4864f0ca2011c3718761027e0b0c3ea4047818a011c1bd8c6d06a202443ea4105929e20fc2ca861881f72b2419a8a9c81231d841fb814318ae0e2c16081a10ad61e6402c852517cd011e3ea864b008e089c0f880c50c6e0d543b08a331d79011e32580910016187c07c8047163e2bd45608b0f14c62a545698b210dc237742fe8bdf129e256441f891f1ca21652023c00b012203e40238b2d15ae110c342845d1ea5011e32583650016192c327809107ee03e4328835d0ec204140238f590d0a03ea082c00b0c96193c1fb80f91ac219441ae87610d9a1e0412d80fb162a2b64599868b08ba17f4494869681f7187c3d8894f107e165c2ca80cf08fe03ec0a180a10146002422e8c2a81f701d4365844b0592178c1c840f995d21f1c57640c9802e002c0a1811f0111031600587ac81231bb435e405d83aa335a021c0510c362d1c138804280a3123c5ee88471f6a036c30d8b4710c2074c021ce5b10a23de4332402b8de60902005c02b001618ec40d88e08017010c3a9800b0ffe014402e87f280a3010c00587ff0f46229c7df400b80861d4c01587a306f602443098c85046e002c40e80c480171eac0488c8500861d4c30982371cd232c4028800b0f4600ac13b80f900e6071c06485af01e21692064c7fd079205fc1fe8961167603ec252876712b60324420805b0976036404f40fb8b8a02f4163407181c601c207cc0430f4600ac1bd800b00a2024413b8753190a184c11b80f91cd2097207cc5670a0a0742048c04316aa01440058753009221e429d8043001609da028c02b008616cc048861300a103264a78b5906222a7404fc7cb151502463d58043075201e400585e91a861d4c2ea87a300560dec04e8c1b00fa0244226847301f22cec06485af0b4636442d284c707920b3c1628a07019e027c3cc80750e4241143a281cd01f61f2c5458aad0622249464840fb96422ad45648a9d0d9e0e5410240f980860ea43d181c6819300ac0488473089a1e8c00585e90086350c3a985d506f6027460d83a900f201f42d9858300a213943f987fd00c604e4390878707920b3c03a87450fc641140fd804b094a04c4052c7cb0d9e2ab204ec07900fa04fc71d409180860ea403c800b0bd202743a985d5183600ac3d181110b1e16bc07c87fc80171e8c015837b00861d4c325864f0ca2002c0488c690b7e32546998e03014903161778796814b02443a98f6f0352226c3d1802b06f63254076881d065e1ed44a8894f185a2d64052844d08e60b7c3678c910d361c840ee8993048d02960088553005613a42e288430d6e1fd2048c81d114d002e3d580430122002c64285dd083d024604886510c9e3e72005c091077e00ac0058473089a1e8c30f837b008616cc3a980a51192032407d80c50fea0b141658f1d140e27ac3ce871f0e4223142ad85e302d606440e387b50e8a25444ac8c2d123e32443358b0e81f7010c3a9802b0b661e8c1bd80a50192232404883bf0016119c239865103760ddc0a2848b00ea345439080fb1aba0b9c10a84d904d103ee1668360819308dc03482e30f2d029604883bf0056002c23386510c9e010c2d987530b1a014405281bb028a05ac03a85e305021c7a052c0910f46071c021802b0b66014403187530192002c2c68091077e119c23987a30ca2193c30f837b014a34543cc84e50e32146403a81f90ab613640b5807113de064406780e504ca2cec65f8eff12b2147448f866b11090296021802b0b66014403187530192002c2c687ef01220efc23987a306f61c8405280150272051405081f90bd6033c08a811701ca1c4c1358b3b05aa07f428e824e814b00ac23384730f4619443278753091601d41408be30442056a048c02b0016119c239844d0ca2193c325861f0f460dec02187530e0e176c10983a913a612f4350842112c632541ed88791a6603b406a88cb005e235c68980a516720e844a7895909622eac11d883f123e1ca43958ecd1d3e075c42788e91056123427a400b8ca2193c3d1802b06f6010c3a980910016184c64284c90f4e177411b8cb1083e1c6c634806d10f2154c0bc829d04ca07da005c0910ca2193c7ce800b0122192c3d18043022223245bd80f98792129450388c50f961164555400b812219443278f9d0056010c2d9800b00a308dc817400b8ca2010c08881bb0ea600ac06487ef01220efc32587a306f61e9c0a280f9020a08b413a8377077e03ec4a88959186a30a400580a302d6178c38f901105921c84028815b8db23fb20a2c1391d61) (ReplayFast.packedGroup 6 0x2c07c40518f6a253c41f809d01aa25445ee8c0512b621044ac891f16b2255c5c88c350166045c386805104160c344258e7080a32f7460286b50b26014204ec48f013900de0748034806700dc019859913b502763118594812f00dc0198d0513b500e6011800b007200b43b78b9a807300e459980231c260fdc7d74039817e1dac01c80ed0046175460d86191b2225b43f9809d0e8a047c01180ed017e1dac01c86191b221fcc04e8745012e1f2c4a78b5912a230b43b58d910fe602743048401058a0b3c1e48c1b0baa01f454e8b2115923fb436783350622033c5e485a5095a134c2658265193a1a0204bc959123e253c5ac8951181230b4011876b0baa306c6c883c901921fcc04e800b0e8a18244c789d114122ad48248aa115162ab419a86cf127a3ca402f80970e42053c66b885711260784187409795560b1403c807d1a2a3e543cc80971d5a156c61b866d01ce18b204ec09d0f023c7205fc0ed0fa9025e03c83c100e901565558a9307962afa01cc0230016164405f8039036e24e201cc0bf0016008c2ed80ed0c1201543b98761183617543a280390f961d843e38ab10e623c743fe40398b220ac451889bb13e62c5c55a8a9d15920cd41e587b512a2253c4ad8bdd11162d6441f8841036a358c18880d51eee082c06d861b02f2188c42d88550072220c4278043812e010a08bcd050d5e0c4a02ac0bf004603b4304859100160ac43f085db022e1d8460d85d50faa1c1c0b5874500aa02960528f0d1b1204fc3e58aa0827f1ec44a88bdd1c6e117c22e85fd0af2253c41f8edd0c4e188c6028959123e2d644ab8b9118121f2c7948a091516014c41b8335015223b402ec05d0575015651889bb13e62c5c55a8b21153a2b2431186270d9e261c02a4131928e1d3a08fcccb0f6a2a5419a8ac0822f03b4064411199761a9c0598850820b1ec44a88bdd180a0554427829b052e335a076c023036d03563138f8a817f164401183290faa28bc167807900fa02745f4837281230cd459e405d8c4e164c06d86b5171e115c27a40578f62253c41f8edd12a22f746028b5912ae2e445888a1f1556047c2ca8d05177a0faa02ac3350f72255c4a78b9116b228145be4043872e103c146837e807321544378bd712a230d45ee80550bf633dc74380b50382328a011c00b0c9e19440118039083600b201cc6510c9e008c00885bf001e0f6c3258d330016187c634804310f2271401c89630a7500e6076800b12d60044007803f007201b402b80d50036207402e82df01221ec43da86d7065e091c6d982f117a902464ac891f0cca156c71187531e3d01763678ccb19f22f7c4ac896f089a247c72584e680af03b4008800f007e00e46118951129e25645ee883f123e38dc63e8665089a25bc2ad801b09cd010e01186510c9e1d6404040238086008c4bd8047801600b43b586510c9e192c16782cb027e0ae438f86ef1381008e021876b004606a402183a90c9618640d880430752192c00580471272008c1f684070ed60ac430f8775103a0ba400d8db10f2e1e74048855b064e1ed44a78959107e247c2ca85971dba19942fe805c808f1cbc011c04307520644325804307521864005864b0222010c1d4893900361d1401187b10f6a1b5436b834100ae066453a40238016187c32582b100860ea40888939003605ac18581b10e8a04c44a88957129e25644ad8105022e30b45ee8c19107e247c420803708fe123c2468597019e008c36786d7017e1f2c1858b21008e1ea44508a86817f02fc5304023819e09fc80e8c0507f605140dc87370f96033c38381511a3e1ea4535832516420d2c0fe8e3305b2394c0114151819e0c2c1588a8702a222841e68d1a83731f2c58b4131955604c46658bd9155a1ea453841319556412461c8a0913a225444a78959020a2f7441f891f091e15e42cb874b026106c6005804307521dca0b5c7730c3205ac0c8caa102ef1f2c564416b856205dc3a28179006e123c246816b0f621ed436b8b3b00ae06620b5c951129e25645ee8b59123e301480e816a82f304143d887b51a061b5436b83350b3e1f2c0234177955627445048aaf156a41245458c2312a225640828bdd123e123c2448e370e96199441b81b1139105ae5be815b8f962a720a8c3271bea38c20a2c7b1129e20fc0498e9f00ea002422689ca82633a7c68d411f806e2c44549848f091a2df2088c0430752071c021811108fe0c5c3b583a90c96187c08287b10f6a1b344ea86c3044e2cfa088c76b0ca2193c3258d4f1c1a0dca064c00b0ee5031619a830e808705440214091886610e467583bb055a05841e2405d96522c5c54e848f0cca19ac67180dd0bfe12e2021c00b0ec2010c0168a1512f5015e3da8d03066a011c3e58a55147e0a94545404794d629341528a9c80871f547b5864b022a002c1fb8111096a192c023801b0ec2194430f804301221ea402b87b50f620c9c65f82e7018a1d9c07f804b0e72060c13582c9042a1fec1c4806506063cb202bc3f701f20ac44a88957129e25646168bdd1812306441f891f180a16542cb8edd203a015c50b87c716262b1458e84430e6e1b3c49e8f290759015e06782b1165e2b245948b1716421cdc24786cf1976015c54e80bf063e0c94535832706aa07f416c862b1499015e367848f01b603745a3861b10a21c9c02e40438ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ab455a832b048635ac7948541057a014a027c005004600e4001802f13ae002c71d876300aa0f241f7818902fe06147458bc90b4a17b42f485d909fe17bc064861d02ce021c5058a37012e1ea40278123064e1ed44a8859f17ba02445c18aac812f08645b2409192a22f743e58b831641021e04b867b03fa2d92042c0eb1ee902065568931155d001600287d4805f003c0954005800600e4011817d021604aa001c02f038e00bc0018023000a015e2828769090617b409c8510808714145cf83c31b4e09143614005804600e400180810072000c01780050086015c1f7853a80af000c04280048087008c260804280670fbc021400580060014005802f0072008c2ed86190ee6015c3a289dd07fe05b40198cd90f960f243a2898f13a228245508a8b066a308c3d48a0712a2253c4ad8097074202ac4348d7117ba20fc420820d04161b2404e8e8080672c5c5648ab5153a0cd40194057800600bc00280231c76015c1e481fd0f52025a002c0230072000c0028081805e2774200840507fa057a002c00b005e000c38380390fc2176c0408005010e0fbc29d84c0810f176c3f0800b0072000c383802f01020014042c0230087207481640058c321d143b9800503221dcc0428033066a056a019c7b512a2253c4ad8bdd11162d6441f8841180a056c019809d01aa0f2c6b180871eee0c44106820b168e036c44080431d0100165498b0f0d9e0012042caab131e27445048ab520922a2c5d68aad066a308c0b686cf19ee25444a7895917be302441f891f08be3ca404e88b9013e0f445a38851014a1cda040c00b005e000c01c80231c761d8c04087f307920fbc200896102fe1dcc30c80851a9e1b0c255819103fa025c17a809f01521ed43b383270122086429e8da48153253c5ac80c502b5027e555898f14122ad48248a8b155a308c19a8951129e256c67b8bdd16b22104054409796761ed44a78b590d3a0c3c04f40858ec61bac376878109561c6415c805d839208a202bce3b0ec6100437240559c761d8c1fe8080800b1ec44a78b5916222afc02a8057066a0012017c0030072008c005802f010a0102017c0030072008c005805d005e2734042c7690a0a2d4c2f688f90276289202ec30b07ea19842158962805f000c1ac805d07f2002c01c800310f2226c007801300220f6c4e283f910f2002c1bc83e51386308c4a88bdd066a0f244ad88411eee253c5ac8cf7001e004400988d7005e232c45c8db3023e1ea4350405f8986187202ec02313ba000e00187d480a31ce43dd81c50461000e00183e50046361a001cf6b00061f52004cb1119962c3a001c003061600e4011883307ea1d7c0c7896280071f5408a80f5012e02fc02f805d066a1ed44a8894f12b220fc48f803300062db42fe8cf7010a1f1c45c87a91505000e19a87b5129e20fc0198b5906fa008c2ed8a31162e2cbc5948105001203b41e480510bde2e245df81bf0006083407c4003866a1ed44a7883f006628c458b805101aa02744a88bdd180a256c4208b59126e2d1c0018891112a396c2bd844119a2045c3d4870f150e1ab43e04051866a1ed44a78b5919ee000c002c20d061d000e19a87b512a22f744ad88411eee253c41f80d5013a30145ac8c35168e21ac5bc8b850006001405a884b1d01002619a87b5129e20fc58b80d5013a28c4019895117ba30144ad884112ae2e4449b837d0046176c3a38b471122225407683c9022215e400485ef1cb611045c48bbf19a206fc08b870f00a20ef208bc273051e103a088c3350f6a25445ee895b10823ddc4a7883f013a03544ab8b910e8e2d1c4358c0516b22de45c28003140a014405a41058072008c43c814107f23c0202ec05f00ba03d61ec8a9c80bf1d24564405d8cba176c19a87b5129e20fc019810500ba1b3c2eb405d866a1ed44a88bdd180a256c4208959123e253c41f8b5912ae2e446048bbd16da17f471b8cf70f8e28ac58e805f1c663ca422e802100ba02a67bb811e80bb0cd43da895117ba30242fe8f291c6628ac67b894f107e03545ac8957172225641e88ea701ea2254054805c820b0cd43da894f107e00cc4a88bdd180a256c4208957172230b432e837d004628c458b8b2f1642027406a86cf19761d1c5a3885b0222041408b875f0ffa0f247bb840f12320a443938cd6822f00e40118879021708bc0a08019131503b63af87fc812f1f5408a80230eb21ff41e480bf012e03b408587a903fa2cec3da894f16b2045c3e3830f1531045e08b8ac881db00e43ac80230ffa0fe43668c95079203b43e38b13158a2a6458e8c231bd21b7436d89511492299c56b8bdd0096127c2b384e7089a38da076c6cd00461d643fe83c900162a74590891b1bd21b6c5268adb0096127c2b388bf09cd025e00580bf00461d643fe83c90f62025c4a8894f12b62f745ac8841180a03b45158b1308862cbc5628a990a7215e402f8f771506047c3d48b1c823f30245ee8e331e5220d44378311170a036c05a40ed81da1f1c56440ed8f62253c5ac80bf00461d643fe83c901da042c3e3811783fa2a7407cc7c1077903b601187590ffa0fe41be803916da1f1c3d8895117ba30144ad8841129e20fc5ac8c2d079228c454e8b2110f20cd406a8cbb0a6a3ddc0768bdf19b61a5c00482991cb620d45a388c71b5a103c17b83ae81db11744758ada817f) (ReplayFast.packedGroup 6 0x1f4019836b009601546d2870105e2159400884e71802109c020405b80660dac06181ad1b490146019804b06d6069c09180790e020bc43dd801106060fa4347401186d60142007c36b0096004405d800f00aa0b9438082690df615ac04240118e02012c1b58011009f0dac025818300d20dac02582f10ad61ce42738465007900fe019836b009604a402782fd0176069c02d807f0022021c01f809b007e01fc01982fd034e012c1b58129018e1bcc3d480ab002620c204dc701133a13a4293818300d100fe380803305fa012c1b581290176013c02d807f034e0044043803f0936004c15a899d0fe207b42b58068810f16a424c8f0480ff00cc025836b025202ec380836b00960bc42b382690f7613ac0e284970079016e0258a2100660bf40d3804b06d604a405d8bff00ae004479b804b00660bf40d38bff00b500460f381090021016e2d380578cae000432c405383da0bac38087ba809f0dac06181ad1b9900ce3808032801b0004006403380b6014c025803300f603ac0d387a9015e013c00c883a809f014c1b58033034e373402d80e9009606243f8830317f900ce02d805306d6012c03f80570066238c24e8497009e00540728231178d00ce029805700b60dac02582e50f7609a40f3821b0066039c24c85a101a101fe02d805306d6012c06380bb0186043c043809b00fe13a424b849911c603fc17283d6810f00640f387a917820044027849d106101fe04d8465077601a4175807e80b7014c1b5804b0de602ac02d88e3093e015c27580bb0a96312461f80fe80b71bcc1b5804b141e014c0718189034e01cc6e6849b018613ac274852707761034034405386d6012c02986f3141e029403d805b0776021c05440a580960dac02986f30156044c2dd85c511c6127c05683bb016a029418440b58de602ac471849f0f5231bc07f801708f635f2056c0530de6012c043809e8157087417282688153038c039849b1439016e08980530de60dac0258a0f02320c2402d88e301c6062403984310936029612586c6813f127c048c56509cd021e08980530de60dac0258a0f08ca14bc01d802705e2355c26a408589ce02062978798803f2ca45908b3315da2bf458b8b0b199617c4310801e80a704641b5804b05e21c0439c87bb038a01fc1dd81e7010200ec232804b0e0215ac02984e681030dac02580e50e0215ac02981e709ce14bc178879904d20b44118407f80b609a4218831b0461016e03e807905ca09a4037843080af0dac0258dcd09d613a40d6852700ab0eec70e806880a70dac025805301ce127424c80eb00762f14471405386d6012c17882690f7607140198d6701ca086c4718497009d00ce118807d00f200ca027c03b01fe011e0f3821704cd0106297879e80730b446d840338966005c07f402781c6069c6d2401f92a2253c4ac8bdd107e247c2bb80d70cca113411a401b82e205bc188400b86761ed2002caef0d122c8a000c0010c76002c00286688017006c7058027000a002c4fd8fbd003d009e3e3801a803f004c00780111289006e3ea800b000a27ec509400b800218ec00287610fe5001640d8001801600043ff801f000a00b401387630fe6011c2484005800a007c00087ff003619a2017c5dd0e2d007e00087ff0016007c0168425005e106c3288580805f1ffc679876f142a2e6a00fc005003e1f52011c1a70159007e00d80011f7e1ffc249401b8002193c32884cc800b01fc000400387ca3042000c0230002002c2c0802c800300040e38001000600e400280410ed2141460b8661174204ec0a18387009e2532002cf6b00030004011800500ae1f52000c005004600043af88328003001400088b5000a000c01980030002006c5e480cf000a00bc1e487a9140e2cec3da894f16b2040c07a401b800a000c01c8023001612742aa854d0952128c2a38d910bca17b41f2801b11f2319c09d801f09021aa43cc81e905e50006002800300021da42828c170cc22e8409d8143070e01dc027c23716c500060028003000200ce1f2802f8ebe3642000c003004600042d18bc9001622fc002807b00721eb45a6801f002a03dc08d8113005e13dc2f285291fa900be0d0830903be07aa000c001001600140018039004611fc24e85550a9a128c2a38d910bca17b41f2801b11f204ec1c3801f0c3a14c43cc82f30f5a079c0e581fd0cba1de46c540018016000c01188bf000a01ec01c8f0709521db4212812d07ca2f242d1801f002a36e40e280f70d821eb408d8113060a0c241c18000803f00e4011800b00ee2e2447c8289107a378c6694005800600e4011802f000a007c1fe89dc803f008c0018005007200bc0198005003e013c0118039000600bc4eb89dd079210040c48185179217a425687a90bde0214064876712a2256c5ee884100b61a8c64588e4803f00140118039000600bc019800b0006008c01c802f000a27740c285e90bda13fc30e814b13ae10040278189179212b40428a3d01921d9c3a284b50bde11fc0298aad003e1b3c04040538006008c01c802f000a27740c485a513ae10040278bc9095a021451e800b0ece06142f4805b0bda13fc30e816712b621041e484d30c1206e402981770f963fb402a81e70d4501564ad88410152067c0fe83190829014e2008a0b01a1007e4ac8c29003e2544604805b123e2aac4e88a091542)) (q (ReplayFast.packedGroup 6 0x1f24586813b15961c7c141809907422a243188403008601ec4c240c5804608dc0638b370e4200cc05f8a9f166a2b2c19a804912a230243e48b0d02761ccc00286ed05ce1e2c038809907422a2431885b9018706342f64099808a1f7a038c7510092256c420895118122cdc11b872116321c4c5da85050a0e04ec739809b15120e840e7840f0bde0f242f4856318ae193428a40498f6a2cd2011c0050dda1d443ca8b37126a00f43a886ed000a1e5c1768069166e02fc54f8b3513262b2c19a82e705ae1e540198b19018e28d44fb87190e2e151450c809b0266308c4a8895b186a2104021838b07260ee40b28169082e2a24011819f1172293c57785c500e2163c2e7835680870f240c4817f081e10541d0819f1512293c1b480c31b49009619d8f650012293a002cb37006620a406287310e6a08dc37682f1009202fc3a880c7166a0c5c77686c1043202643e48b0d000a00944dc8042800b2c8c56e80a912a21f245868bdd0136001451b864d127e144c2f78b8315dd0016255844900a232140028ea881331bb43a886c108fe02fc54f80c7166a023c04c40c58dda0bc40248033017e2a7c3a880c7166a1e64360847f0a8e15c404cc00f1d16293c57f833b01b23ec2024c7510e661e6401ec51f0e2d00ce3768751018e2cd40688033007a1ccc2b68798807b2cd406380d100661bb418b80490e6a039c3768033062e012439a82370ea21b0404c803d013502660628bd100a304d42f540498ea21e6433e86750ad2026c0248050807b40fc5e84033904e1e4c3c482e705da1d4406a8069006636f404d40338ea21bb436182ed0ea2035473d8b0d00d20b9c16b80bf153e2b2c19a8b370dda07f410c825300661c5c55b852109fa00f409e86c1007a01ec3da895117ba038c31f80f10b4a02842d680a30131038e23f8aff095613b42e48f191f61026604c8aee81ab0bb4376875100ca038c06a871681c70b9c04d876500ca1bb402840d1817e1bb43a880d105e20bb417380e500d2038c04d84030ad22cdc3e58ab701ce03a41b7868c81d306bc69d817b0715038e3a886ed01c61b0a073ce8d17a10396399856d0f29038e05f80d105e20b9c17686ed018e0864128824b04a62cd416b8a9f15960cd40fe8b3700662adc6118951129e302461a8b5901c61c8439982370f1606940738a8901ca084457f85ef0c7e1a32073c1a5077230bc451868c81cb2a7c01183130146033c06c8123149d038e3a887170f2a147c06a40339c4e233401940d18dda1d440638b350f2e36c43ce8569062e026c06887350ea21c7c06ac0c51a9d034637687510f3a15a43cb8721046e15bc3988b23062e026c56e87351b6202fc54f87130d86069436d8219048a03445658ddd12a230b46448aef0c2a179c5e840c78ea21bb406386c281a301e40648286818f225c78187ff0ea21bb44c982370e6a0bc46d8879d0ad2087404d80c70d81032667583e3086d031e0628b9f048a33ac1f18b8a818b294c5af40bf843e1bb477640b58eba1d6c04d402580fa4164012836e81632ccc3e28b34815f0e1423540ad86aa391a055c7591d1502a636d87b0814b0dac606409f840e255c5c886d70d65026e73f800108c61f2443c40918dfe2fb2043cbd11de632143a881bc809f013c57e4085866a2f5a040caef0bfa2cda03fc80d10721ec2037c8250b8e1c0a036c05902d214b4223846d00d1016e26b894a80ab00045488abd160e1d4c0d440539436000451a40519a9e1d445af8716809f29345648a9d17ee2cda020cb0316161c8c583403f93ce2bc201ccadb08ba2c82019c8d3061d009e78987d30715008e5658a89191a2cda00fc12f16162c5c2f88aec8023062c02b400f80960dac055800905e22ee43dd806d034e003c03182ab053e0aa40f7824d0876137c0c485c50246033430b80110d7e132c2be401189ce1dec706400f80960024178836b17721eec10c800f034e31bc055806903f20044337849b08d2139c00f8023087606240b28122803f1dec715401186d602e4013400f80ca019c2b581f908e2120416d84e680130dac025803300b6002437980ab141e014c03482f117721eec007806d034e048c05d804f093619ba007c56b013e1d6c0404009807e17342dd805b0b8a1724019836b0096002405187a900aa369403381a7001e1c04178873900720104050801f00a2052462589c7002101460a18d54803f3c0c00f8ef3199239ea007c70106d60024051804b001e079c5e3803306d600240518da5034e016c02a804b007a1194028806f092e0242028c03306d600240518da5034e003c125804100b60154600801105a215ac3cc87331de5010601f85bb0b9200cc627801100fa0b4416780570ff900e600480a3001e092c019836b1b4a016c02a841d085e300401c8010801f00cc1b58da5061210b43dd4009807e16ec2e285c90b9a00cc1b5800f08fe134426587a905e21ce40fe8009189e20746ae801080133c0c0048afb15ee010457a40099e0600245758b33162a3a842fe887c801300245728ae700831b3c6b48cca80130104028800900a201fc4828bdd0af2415c2fe86cf164101fe058859519961894595405192a2253c5ee883f0af202c4367905680831ec44a8895717ba2e442bc86b520ad003e00780bb00b60dac025870105e209a43dd81c5009d003e02d8051001e) (q (ReplayFast.packedGroup 6 0x2f440e0806701022bbc0d58b3516321ec44a88bdd0af23abc6aa8bd100ca39b454f83b50276012403184071d2e00344fb8a35164601fc544885f0c62352c021407f8f62254461681e30d321f6c11d400d83562cd44df89f7146a1c8439882371646052c0028cd717be01fc22f82971f0a075c006406797a23abc6aa8067046e184c045c13b076a060a033c1bd00ce13fc2828ceb02d6026a033c98d0359016e4c6805a808b0db441182f10dfe02443d2826b038a019a017cb09101e2af2016cb09101a2c02012c3090f5207d2006c7b112a22f7474a8bdf01663cd2003c7a100022cd459b8007029217bc0068f030f6a25445ee8d551d5e16dc45a8d8307e605042158f9f0c3e1774676815700222bbc57f8ea919ee26b422680a308fe112c050400d8002320400080071de6183c746850104fa178428281af0721001e000802f001a001c59b400d800206ac00640078002001c3d48a88800f000401787a1166a2cac0a485ef005a001c3ff8f031d1a182c177873d15de1e7c3cb856f0e822b7436a87b712a22f740128a6d03de022a012cb2b013e2a7a003c00102e6000401680451632101c54f802f1656052434985ef137e27dc2ed80530ae61f2c7be8e6f156e25444ab894f12b22f740dc883f123e072405a85b7116a026c0b683e30856187c2ee81570cca199c012871d15fe3aa47bc810104da027463e870b000e38d45c781d3038501160008e8d0c1a209c177873d0f2e1e7c6ea867f126a0324065809a805b000401781490bde2b2c1d087a715de00b459a888f039204242268dca805f00047d580f90e621d440178044829300043d48a89038e0c9c3d387a1166a05248208f65068e293c6b381c905e2073c0e887990a5218740b4816302ba10c40a985450a9217b20e8c7a900021e8459a904115123d941a38a4f1ace034477941cf85e23a3441384091326375437d41c980021cc477941c7835629b41a28b34838322d42db809b07c6228c21541bf8dda00320dec3e1202206ee27f862883732f74059405182d205940288507014106de305814119d106d600c819883632f440148c80835f02bc1f9809a835b016c2058c8483571e8c59b81a597a200a409f4185830a00520ccc7190e3a1544284419587120fcc1f8809a832302ec050418f8fea27ac3f940058d261ebc70c86cf000a2caa0c1c183011217a42f5854f0135060e0a08b8c82fb1fcc3fa83f700ed05ee06a80f682ef05dc0bd898301fd05ee3b080d482f30b4c7d94177902e05bc000817713c219020bbc177102e28543f94177902e1fd2094c75f01ef03dc3fb40478096011c2b785c9128613b422280bb18ee04a2037c06f0d0501de329807682e3206c0b7cd6101aa1fca064c1ab104e1dfc2b680c882d70f8c4aa415f8dda087c36240b580023aba015c21f19361bac6bb8c070312026c05a82c50b3600ac267879882b720747d141578c9a192404d4155889a38220a9c3e707d2026a0a8c0d50ff1000e40e8002829f1994333851707b90526373800c814b06cc41380a481cb153c0724147956a04fe09f8c80828b13ec65c41438146028209fc00113c104f625b8576820f202c083405b8002016a09cc001089d01fe2fe807e826f00047a64087810e320209ac7510a2104be3b1871680c3062c0304023826e008a096c13d004502e605c8022817b02f401140bb8176008a066c1430045024e0498022802f005c066412b802e051a00ac015028d047e40d868c82372bb43e48ae082332c2c58b862115f9045e55e8c25148504560b081570091044e1d28b3682230a0c16a410f962e2b240cf8a4c8103020458c410b9f3e35ec5d04109972a1ed2082c3e50869019e37a81f900ce21ca027c04f162d03fe07a80f980023bca07bc3f9013503d67008901165d03ce3298b9881df1da43b5809a81430284011403b81de00ea078c819032903a61e780e881db0ba41f6843881d703ac52f87c914d503ae00080f314d903a660784f30c8a026a073c8a91192356404d40e5831a015a06ac64501a9038e2ab805681ab191c04d40d18eaa1d5c04d40c7905e115442840c58e321c7c292850881871fcc3fa8d61031a026a060c5950b3218844f340af87e2125204cc38f0712061420140778caa026a03ac0c1004501ce675838a80e3350c5c4802280930a141c74045916a1cc42db81bd0e2e1c6404d8e7b0b9e2e240b38910801f14945af800e80872dcc165803387c6026a012ca4f153e2bfc19d80d91dc5008e039807700ea026a007c7110d81001659b8d5500461cc45918005006602fc54f80c7166a010c00780a90092009456e400f8dda1d44178879d0ab61ccc6758b37046e2c6405f894f12b22d6448f87c9161a04ec0228c310e2628640078e73071a3a2c1e48200808b2cdc3e48b0d008a2cdc3e48b0d02a617b2021c023166e08dc3998721006602fc54f8751018e2cd41198acb066a01244a88c090f922c3409d804300e21c7c141809907422a2431880c3080501c659b872116321cc43a88b23166a0cd4024895118121f24586894f16b208dc0a58a35137e1c4c7398a89039e0acc6d686010ee1010e0118237018e2cdc39080330ea202fc54f8b3515960cd4024895118121f24586813b12b6210461a8733000a1bb4062879d00861c4c50c80711ce608740448a891b2e02ba021cb371632) (ReplayFast.packedGroup 6 0x13e44318066807b14ac01e403387c200ca022c0451615011e3d38b02802b0054023402f8f562b8200ac01500aa0c9c0208b090ffe20040178b0d01d22a4419d83391486297c0d980a505e2344403283ba808f030402a806f00aa0054056832700822c240238a43069a0cec55e8a9107620f7c4138be4808f015400a80ad00822c240238a91066a040455e404780aa0054056832700822c240238acf0db61ec44ab8b91025205da080c1b307623442056c0411612297c1a7834b0672290c55e81011521005602a8041161202b452f834f0696290c55e89e1002a05da056c05500de01541938041161202b436686db0d9e2b3c5828105152235040938d2c820b0104584833506762af40048a42815b0104584802d00aa0c9c3d8894f107e041419a834d0f962a445218aa917a20fd445580ad063e187c7648af0820b2af402a832705e227845e883b107ca041202ac05514f505de3e28b0c80ab03d40208b09065e0d04383805517a105be554814d8f962c2a022c04513c104fe4078605068204243da851b13d22542094c7e107ea0d4c486831d1aee03540fe8d8516560004582412786361f62005cb33153a002c5264121841a0f44187411782b61f244d1401b92b621044a78b5907a6006c208404597a2380440d8753008904060d9835507620f7c413843481f30cd44a88c3505f6256c420894f16b2212c0818de502d6025476340c381861c6a07bc095062103c66b080f300ee03da073c41300ed0276576801f1705018e031809c8187141404d4091831e23d202ec0010ec61b0c360849f09360314164805c81170fd42b140638c822054374806280df1ea458140478e02011a022c16f17a1010607f804114be1e9453d8045157a0cf43d08b0303ba2c2c5e888150ea6260c3fa87cb028e358406183f50a922a4415383370dd222b45828b5901f101165858bd1008a2c1c0ff813e808b1e9453d804114be01bc52183430f422c0c0ee8b0b17a220540228cc5124624ac5d18bef174e051c094800301e2049c58287411a162a42037c7a116063f245678bd10f462b8422e8177003e010452f87a514f6077449380458f4201045e88a5f1606205436686d300c62c12020c7a30082007c0bb81a51615010602087a315c1010604587a100de290c0808dab01ce0dc408b81ab00822af43f2804505e2048421c83e5018101060378a43020201042de87e480832c2c0738b011022045c0d587a1160601bc52181011b562b3c22e8af10aee23dc47d883f12ce08443e580410252024430f81c0822f1f145854101902a2f42073c06f0642290a037c8d905ea04043d08b0b022e039c1c9839b028e01bc1b6814d10320f9421a8d8d0715053658585730349039e585811706da23fc1968a9101fe2f440608177103203c479d80e712ea038a08bc1010f8a06ac0bb8117160104a60a3847902521fca093c3f50fea155c4bf814d0316061c3bb40e58fea039438b4125831e07ca07cc20716ee3da41e48475035502361fa808d188d02664fe80a080c32c5c2ed8afd0232402406b875908fe38fa027c04f0032050403c806101320f8c78081c70661026600080610f56013c00c8141010e06345f98ef2810f050403c8f1307160cc402883c6809f1e9c0db8141000203e40e485e9159a3c4c13e817f03120fcc1f1809910060edc02c82a90f46143c2c5857f0e32231405085a50e82072c0fe8125009e1f1404381ce824b049c092825506e9073e59a8b23179e2caa0e4c0f9031a062c0e3cced1d8207160a0838b1e2613fc7cf805100d1070e06685ea83832c1463e8ace829f0e7c33140d9832a054a029c0d900a6053a063c05301b2031a0dec0d900a63cd20dcc0d900a62de20dac0d900a61cb20d8c0d900a6078a0d7c0d900a63a1a0d6c0d91055069e06c8053168d065602980d910b5063e06c8053106d05ee06c805310a901ae06c805300d505ce029885682d7014c429415b80a621420a9c053109d05260298b92827303442884135931a148c0da41338e02138a095c71f0a9e0312082c81d0865005640e800106ce0ec460183e5020a371421981a705de04ac00a80bb004904161d8810481db1f2454880010f8a2a7a06cc9f30f92277c00087c513ed032e3a086b88193043414282a08183051c4f087d6816b0a1413e812d026613f4034409980f201ec0ca8098813f0c9418f835f047102763d181b081231bc43b18815031d022e3d28a7a807f00fc52187c9149900fe04587c9007e2af41998a9081172bf45648119153a03641998bcc807f1f247868af1007e2a444fc80c08103206c0b88d610ebe05ea033c02300d1014e51880670fc21f2402940678f8a28d2032c56d104e03b41f780d501361a34298815a80c71d640c7405b8746199a006cd551d5e2f440068067010201944c6805b00c63a32040cd551d5e003411b806797a2183c0454063876604e2021c50709ae102c746400d80ce2bbc74b8bd11d5e355420381ab166a2c64040800d0086018c59180050f622f7c4a88957089a2f745c88579014606ac59a8bd100c62c8c0028065131a04d402d8b2b0c3a130c3a080d10d620f8c0a0842b031601fe23f89cb0141019627f8ceb00d206f40b58ddb0271018e00388b50b6e016c6c184ff07c618a2021ceaf17a206ac6aa8b35076a010c00281c11645010e6aa83b51d5e)))) (q (q (ReplayFast.packedGroup 6 0x740df847f1f4a272c09984e7014204742e9404585060fc42af4041803a2ccc5268ac9069a2bf44dd8001002a01047df8b17021e04643da8c39129e25644ad85f70be620fc48f88410326165c6b680d70cd6034c23f8045165231f4246802d0ac232bc4788195035a08241378858808b1d640af404180020204060401d803a051c3e58062807f031c0d34037850a016409a402f81de17d2014c611190a33ac214401d8f46007200fc169078d007601480630f92005200dc1ab166900565858bd11c021d4c017801d160a278400d8a7b17a2380400a80411612011458080b3157a204c00f816d16de0fe457889dd0f6a187c451894f12b230e40d08b59107e247c521850d18fa16543328037091e2a442b08121012100be00d8a7b008a03a200fc01b14f6007c017402d82b6314200fc01d160a006c53d8bd113c200540208b09008a2c040598abd10262f5c67b8951129e25645ee8c0916b2247c01f809b0a6a007c57887a90e962c0c5c18f291c6600b401081210c3e049a01fc9e117a2380414183f7083100b60ca88f1034e02cc55e8045160200540208b0917ae256448f895118122f744098b831e5238cc02d819d022d007e0598abd008a2c0400a804116122f5c4a78b5912a22f7400d8a7b17a238044f086531066348454883c90622033c3d485ab160612745c18ace803b01045848bd1005a2a440598abd008a2c0400e8ae1010a25445ee80151026007c67b80a31c021d8c4f0801b14f61ea4581888d17062b3c055808f0dd638345f4846300ba11fc24d81fd043200fc0968098803b02b400dcbd11c02278400a80411612011458080b3157a204c4d183a10f6a25444a78c35107e0bec00e85fd0c06180400d853501ee02540168a9101f20f244ee861f008e05ac436805316de2bc474f8ce3016d0256022801d003e2c1405a8b0501ee006c29a804501662af400a804116122c0440987b5129e20fc4ab8b9117a238044f08bbd15e22dbc029c88d0135006e5e88e010ea6380402280411612005458080b3157a204c3da895b1082253c41f83a117a2278402980d9012a105c6e083c9056e065400d81751522165c4198af1111a1b7a04ac9a3008a2c0400e86010c06014c023816b10da03642fe80b3157a0e8400a80411612204c3da8951186a0bec4ad8841129e20fc5ac8bd113c2065c0cf8195016e0ac40708e9f012a2bc41898077024d011e022801d003e02cc55e801500822c245808813008d03660228b01003a1804301801f01662af400a80411612204c4d18153008f0acc0234053808a2c0400e86010c060104584801501662af440987b512b621044a78b59074235c45e889e11346187c32f8833082e37046578a911b5a0f4c06c401d80822c2400a8045160202cc55e88130f6a253c5ac89571722254460483a117a21f1c70089e10f8a084439080f701ce03d45678101020a118c00e861f10662a4400d8053160a38ec09783c90a9a1f040fe82b880a71b54090817b00d624544a386350e9e2eca00ec0f701662af40208b09008a2c0440980150f6a254460482110e42039c07a8acf02020e846b88299186a0bec4ac891f129e20fc5ac8bd10f8e27843e289a31c923b3402981b1003a037c090812790662a42082c0f701662af40208b09008a2c0440980150f6a254460482110e42039c07a8acf02020e8461a82fb12b2247c4a7883f17ba2f443e389e10f8a2dbc57881050c3e392476686650b2a31f409e801c820b2f444f08b6f15e20fe40b6894f16b2255c5c887c71c021f1400a80b3157a010458488331c762a4458281210daa01ac0988bb2820301045848015008a2c040598abd10261ed44ac891f17a2278429a855d013619945b7862315e103de5e887531c0103d60598abd074200540208b09008a2c044098d710f6a2544604821105321c8461a82fb12b621044a78b5917ba2f444f089a301ce03d41e483f507f237040a7840f1bca2a4423181971b5a1f0407b8535034606bc0ca8e4081eb02cc55e8041161201145808813002a1ed44a88c0904221c840738bd11c0203d4578807713b903d670080b3157a010458480451602204c00a87b512a2302410884b5074235c414c8c3505f6256448f894f107e2f444ee861f0cca165428b899481cf38047b689e081bf1aac25a861f00ee0704578401d80822c240228b0101662af440983410f6a254461a8721184e2c1c1d0814d15522c344d18b05005a04bc00e8a9109de0cdc07c801b05320f241e8817302b627740d389470c3e01dc2ae8af1090a1d342a140b580822c24367804681672f440598b0703fe0302059c70701e900d67878833050601da016c14d1552000c05a861f01ce2bc40208b09008a2c2c01680150f6a253c41f8ec9061602d430f80e715e201045848045157a00d453d80b316160e840a68aa907ea00b400a8325043e297c3d38e5f160502ce0208045161600b458480150f6a256448f894f107e25446048bdd1602268c570801f0166309409f85971cde084411f874b01be0a644388152806b2af40a68aa907ea01045848045016a039c585802d002a1ed44a7883f15e2187c58087ab003e165c61c80cf006a290a074c7ab003d02d60b78759106502b63d58a7a814b3e9c0cc406f85a606342ab809a80cf015438b4065904e1fe414a815080ab0a0c13e80b50136) (q (ReplayFast.packedGroup 6 0x4ec03480070bca0344261400780023204002813b0bbe08dc26b40058016000400480290f8a006c28385eb000e2c8c0028bf30c3e32041c8838b050601b402c815708961c5c57f847f0e821d446a28b2a80170074000800900521f1400d85070bd6001c59180050bde2fcc640806f031a32c438f84bf1d1a0a0c5778f03002605545ef4009803a0004640800b002e0e2c1c7804904fa060c7468f03004200243e2800d003d00860c681890bda1efc050401f803a00046408017071e09f402481831d1a2db47818c850bde0e2c04487c50036001c5778acb164600143d88bdf12a2256422e845f17ba302448f85791e52028c0508189013614d42828fdb0041005e00580011902005c3e2803b004e00740008c810016005c3e2803b112e006c1c98a89003e032416e805302d21cc4076805b16460734002823a803f00740008c810016005c3e2803b04c2225c017801f00e2289c02180af013606340c580868087289c03880010f8a2a24565801b01da010c03481650142033c0c5809b05060e441e4804e808709f41568718803f007400080170f8a2a24640800b0076225c017801b0726007c02c8007008609f47898b2301461c6c1e48005014214143d980cf1cc2253c04d8b59015e040c076403b803a0004675800d09fe3c0c5d0860d038500be00e8001002e1f1400d8c81005e41041d9800d008e3a34781402f8002002c64083b1004f06841dc84ff0192130c0e14017803a002c0008c811666005c5648027069a0d0419a8a4d150e2a74029803b0321009e00e8001002e225c599800b1902009c0d083b909fe30f406481c315da17bc2f6800919ee062c0a14017801600046408ceb09fe2e8400b402780160004640802f015e014c01d80a102ca009c2e5838107e6030a01dc0011902002c02980af0076026c0048a2680a72e847cf85051f2100be00e8ac9150e2ccc1c9800b000232040898a9d005e014c06481691b92016e0008c811f3e3cfc61085e880a7007459980a100a3033c027cd2710fd00be0b280270b960e0438c400b803a0004640800b09fe141438a871107220e3c78e83c9006605e403783930342026c44b804f07e6116c2f485ef02d2007c2ac802f0142028c02187c5150e39dc57640438002006c0038a89164600145d5402f803a000444b8c811fee00bc00e81fd08b6225c5998b3715922a746938f68805f007422d87c501da006c5658a891846253c6b88b5916d1002e2f6801d0002320401785570216070c2f78e8d190a3c0c037839107160a0c0ab80b100220284051800b0f8a00345778de3159633dc05d834d149d00be13e838f055a1c72014c507005217aa016c14101a100260008c81005200b42e08237019a00247b6809a805b32040b4815d01120124004809a805300046408507005200740168afd0a0e00640008c81166e2ccc00b8bf31592225c30f802f031a18f458b838b00b201b438b844b0e8211fc4d6810706962a740288a6a805f2fcc00c8001190200bc6588e8d00be015a017c0e31d1a2274021827d055a0b4c1c6402d8a0e00640008c81005a005c5f9864d02ae0a0c05790110e3e0164017838c805b141c0008c81005304ec0a08138802f00046408017008e00a40164047944e17ac01981ba805b2bb40008c81005a011c0048032808f00740008c8100b6033c5998b5107160e443148a8707260a0c2918d290bda293430f815718ee2bf454e832f1dc500b60008c810a0e2fcc02f818b0066011c0094017800232040298029005a016c2f78016805b00b40504047850640442988398805b0004640805300be00cc5f9805b005a0e441418156805b00740298afd0002320459980a10a0e2fcc30f805f00660e2c5a8806d005a112c433847f12b2011c4d6405f8002002200bc0011902059c0058bf3002e2d44019806f0c72017a02dc01d0002320444b8f031d1a00240198f12801700745768b33014615e45ee8951190233dc02380bb149a002c1a68ac907be2d42023c01d16662a1c71e832f01d6011c54e4053803a00046408b330bd613fc28380a10306028c1c98ceb03422b2444b8a87068222ba016c61f00fe1652004c01d17a22cdc77a8b33137601ec03e85350eaa22d42828a2700122c842f685ef123629ac30f8639026e2c5c3d8895112b230b448f866505fe352c25f814b0e422bb466b8c89028a076c0164009803a2cdc77a8047153a2f445998c8100fa016c28285ed0c722c5c03d81370c3e2bf445a8b21144e0bfc6a584c3097e05a43908aed1966014c61080cf01fa35fc7718905065e30b45438c8900122b6a029c01d15da2f4459b8ef5144e0bfc0b1816702d2352c0238a9d037e01f403d85050bda04dc2f78c81116a2ccc65980a118423824178844d08fa375c084842306763694526404797a2320459b805101a2011404d850500c6011c31c85ec808f007459b8c8117a201440688045013614145d08063144e016c57e8b33017e2ca445a8b210d9e201c7618053199611fc7d28951129e159c616883f1ba2165c0678d4b097e1c84697804680c704ec17f405b82ae26e2029c01d16662cdc4038afd1d8616546738cca80a3007405f8b29166601e41f9804f028210ac1c58f9f1e26187c31e818b02ae201c0e2805115fa3b0411b80690a5a14a402389ad0b2a0c9c4848323172207f40658716808f) (ReplayFast.packedGroup 5 0x1dc06a87170a9e015c1fc8357002a1f24003800500aa0e2c1c983bd003a00543e48b331f7e03045b68ac917a20d045ec8d71129e073441f86a90dee0182003c0010182066c5e840038e6200040608bd1000600740b881ff1f7d000e00e87350e6608dc00080150f922c843908005166603045e8800306160fd441981a902e21fd45b68781000e2ca400580450dbe0104665835f129e0c7c41f80cf0011002e00e8b3304f606846238f0f006a0564141802504560d540464007803a00045e880c110660c2c00a87c91666280c11e836f04f6258c0d088a28007007400080150f922ccc0608bd1153a001c040800316da2b2419a800b14d62d9437683171a9e11fc5e181fd000200543e48bd116b220fc18780d707922bf470d8e3a8017007400080150f9203045e8800315922c843908b3304661b74499827b12a21eac616811b0d2e00e4375805c800f007400080150f922a745908b330f9e1c1c5948007001608cc19c8207009a35ac5e7894f0a7e0afc3a78b59128e0c4c0ba806a8017007400080150f922ccc367823701822f443e7870714d6002c56483351bba0f441e9894f107e00346b58bcf0a7e0492006c00101822f441e4808116da00543e481fd061a003c004c97d15f9001e00e8001002a1f245998b290d9e2a7411b814b0e4200144dd80c117a23eb4535800900162b2419a8ddd000e25444ab894f12b608341058c2d17222d6441f88410d321a5c18886c9019e00341fb83f9013614d40098afd01ba036c01f4013829626ec65b8093004602840de807515d9003600080c117a20204006800f81e21ff43c4811100ed003600a87c915fa046438589bb15fa2ef40a4400b903a0f941da82f100ca00c2004c01d000200543e48a9d166603045e881fd03fe2b24003c33516ba3772002c01d000200543e48b3301822f4400c828501162e8416e85630256031454e85450e4214941e483e515920cd40038049072600dc08681a102c22a1c0028009164209ec04b8b290d9e377411d894f039a2d644d380a680130004060873105b9001e00080150f9203045e8808b153a158c5d08019050a031409582dd0e6200742a2800117a203041f2818502ba045400280150f922ccc564833507921c84590811f000e1e040078b290d9e37744a8894f185a2d6434c830f039a07f40534007803a14d400080150f922ccc4dd8bd101e6318408c8afd1652332c348894f16b220fc38581b8800b00743ff868d1f7d00060008c81000a050400380cd050a002438f841905ba240c28280331f22100a004c001190200b40024007800232040028141000e034465840078a0e000464080050282))) (q (ReplayFast.packedGroup 4 0x27c020822a8017000c38b801d00022f4406080030012003c00a87c903b201dc57e8b3301aa2db430f8007164200144dd854f06ae142402b8011007a0fe40c088a30026002c4a8894f17ba20fc06b847f002e2ca40069009041e123454e8ce3149a0064535804b193d006619c81b4802f005406b847f03b21b0415c8017153a307418f830104c1005e1858ce30452293412b86f304b22b6c09180bd0139002e00e800117a21ffc00a87c9166603040038b2100061ec4665800b0152246c594832715b607fc01580fa80271fd45e8400f8002000c00280c100ce1c62006c31f064a08ac67082510f3100260008bd10ffa007400080030e2e030438c828317a20fe404d84f90a06029400a87c910662a7459983e515920cd42a683c9000a01543f987ff00122bf4005894f16b20c445c280cf001a2932005c01d0ffe00543e487b5166500262d580cf1a55001e00e8003000200543e48b3301822f4438c87170506001c564800910662a7419a800b02fa2dbc3fe87ff0f52026c1e48a870a9a01442d5400b803a000400a87c9000e2b245998bd1018200244198a9d066a000c38c80050e2e0154141800b07920fe404d850309f202943d487f30ffe1ed44a78b5906223f2c067800d81720282005c00117a21ff4004c00117a2030400187190506) (q (ReplayFast.packedGroup 3 0x2c8400587170892001436686cf0d822ca2002c01d00022f4406080090006002c38c828300ee035438b854f00ae0fe400a87c9166613f400780050f6201cc7df4005803a254461a800900022f44060800300161c64141807701aa1c5c2a7805704fa13f40348449002a1f240038b211666001459486c111460e4c1da81a115922a1c1a086ed13360be2002c01d0012000c0008bd10182002c38c828300ee0354072861f002a1f245998afd129e20fc5b680d70e2e153c02b83f904fa13f40348011087a003c0038b21000a26ec355820f1f4a003454e8ce300322934535801d0302228c0b281a101061eb2006cc1d064a) (ReplayFast.packedGroup 0 0x7f800117a21d4c00e8001002a1f245998003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h61 h120 h122 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3265,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,Z3983,Z902,Z902⟩,Z1584,Z2343⟩,⟨⟨Z315,Z3443,Z315,Z315⟩,⟨Z1043,Z4057,Z1043,Z1043⟩,Z1748,Z2477⟩,⟨⟨Z527,Z3715,Z527,Z527⟩,⟨(R u122 Z1308 122),Z4132,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1889,(R u120 Z2692 120)⟩,⟨⟨(R u71 Z721 71),Z3904,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1456,Z2156,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z3307 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z935,Z4000,Z935,Z935⟩,Z1618,Z2383⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3512,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1091 70),Z4077,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1780,(R u122 Z2581 122)⟩,⟨⟨Z571,Z3763,Z571,Z571⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4151 u126 126),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1938 70),Z2753⟩,⟨⟨Z760,Z3920,Z760,Z760⟩,Z1494,Z2214,(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨Z141,Z3339,Z141,Z141⟩,⟨Z972,Z4019,Z972,Z972⟩,(R u1 Z1647 1),Z2414⟩,⟨⟨Z454,Z3579,Z454,Z454⟩,⟨(R u71 Z1139 71),Z4095,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1823 u44 44),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z622,Z3818,Z622,Z622⟩,Z1388,(R u7 Z1978 7),Z2806⟩,⟨⟨(R u1 Z795 1),Z3938,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1530 u126 126),Z2261,Z3098⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3386,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z4040,Z998,Z998⟩,Z1715,Z2450⟩,⟨⟨Z496,Z3647,Z496,Z496⟩,⟨Z1191,Z4114,Z1191,Z1191⟩,Z1843,Z2667⟩,⟨⟨(R u70 Z673 70),Z3873,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1410,(R Z2034 u56 56),(R u120 Z2841 120)⟩,⟨⟨Z866,Z3962,Z866,Z866⟩,Z1562,Z2311,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3271,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z911,Z3987,Z911,Z911⟩,Z1589,Z2353⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3472,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z4062,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1754,Z2483⟩,⟨⟨(R Z551 u44 44),Z3721,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1316 u89 89),Z4137,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R Z1900 u69 69),(R u61 Z2702 61)⟩,⟨⟨(R u71 Z729 71),Z3908,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1476 u89 89) u125 125),Z2161,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3313 u126 126),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z945,Z4004,Z945,Z945⟩,Z1625,Z2390⟩,⟨⟨Z428,Z3546,Z428,Z428⟩,⟨(R u70 Z1100 70),Z4081,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1789,(R Z2590 u113 113)⟩,⟨⟨Z577,Z3782,Z577,Z577⟩,⟨Z1376,(R Z4156 u126 126),Z1376,Z1376⟩,(R u70 Z1946 70),Z2770⟩,⟨⟨Z772,Z3924,Z772,Z772⟩,Z1500,(R Z2221 u123 123),(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨Z164,Z3353,Z164,Z164⟩,⟨Z977,Z4027,Z977,Z977⟩,(R u65 Z1679 65),Z2419⟩,⟨⟨Z468,Z3609,Z468,Z468⟩,⟨(R u71 Z1148 71),(R Z4100 u126 126),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1828,(R Z2645 u123 123)⟩,⟨⟨(R Z630 u69 69),Z3825,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1392,(R u71 Z1993 71),Z2823⟩,⟨⟨(R u65 Z830 65),Z3944,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2267,(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3412,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1002,Z4045,Z1002,Z1002⟩,Z1722,Z2459⟩,⟨⟨Z506,Z3661,Z506,Z506⟩,⟨(R u120 Z1198 120),Z4118,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1849,(R u120 Z2678 120)⟩,⟨⟨(R u70 Z679 70),Z3877,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,(R u120 Z2045 120),Z2846⟩,⟨⟨Z875,Z3967,Z875,Z875⟩,Z1566,(R (R Z2325 u105 105) u125 125),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3280,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,Z3991,Z921,Z921⟩,Z1610,Z2360⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3489,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z4068,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1768,Z2487⟩,⟨⟨Z556,Z3749,Z556,Z556⟩,⟨(R (R Z1345 u25 25) u59 59),Z4141,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1915 6),Z2729⟩,⟨⟨Z739,Z3912,Z739,Z739⟩,(R (R Z1480 u89 89) u125 125),Z2170,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3320,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z950,(R Z4011 u126 126),Z950,Z950⟩,Z1634,Z2401⟩,⟨⟨Z437,Z3566,Z437,Z437⟩,⟨Z1110,Z4085,Z1110,Z1110⟩,Z1797,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R Z604 u5 5),Z3789,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1380,Z4161,Z1380,Z1380⟩,(R u70 Z1951 70),(R u120 Z2780 120)⟩,⟨⟨Z781,Z3928,Z781,Z781⟩,Z1508,Z2253,(R (R (R Z3073 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨Z190,Z3373,Z190,Z190⟩,⟨Z982,Z4032,Z982,Z982⟩,Z1696,Z2424⟩,⟨⟨Z477,Z3616,Z477,Z477⟩,⟨(R u71 Z1155 71),Z4105,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1833,Z2650⟩,⟨⟨(R u6 Z650 6),Z3859,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1402,(R u71 Z2000 71),(R u120 Z2833 120)⟩,⟨⟨Z849,Z3951,Z849,Z849⟩,Z1539,Z2271,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3422,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1011,Z4049,Z1011,Z1011⟩,Z1731,Z2465⟩,⟨⟨Z513,Z3689,Z513,Z513⟩,⟨(R u120 Z1207 120),Z4123,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1858,Z2682⟩,⟨⟨(R u7 Z694 7),Z3883,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1421,Z2059,Z2858⟩,⟨⟨Z886,Z3974,Z886,Z886⟩,Z1571,Z2330,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3297,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,Z3996,Z928,Z928⟩,Z1614,(R Z2379 u126 126)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3501,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1076 6),Z4072,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1774,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z560,Z3757,Z560,Z560⟩,⟨Z1354,Z4146,Z1354,Z1354⟩,(R u6 Z1923 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z751,Z3916,Z751,Z751⟩,Z1485,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3331,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z955,Z4015,Z955,Z955⟩,Z1638,Z2410⟩,⟨⟨Z448,Z3572,Z448,Z448⟩,⟨(R u7 Z1120 7),Z4091,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1803,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z613,Z3810,Z613,Z613⟩,Z1384,(R u7 Z1967 7),Z2786⟩,⟨⟨Z789,Z3934,Z789,Z789⟩,Z1513,Z2257,(R (R Z3078 u44 44) u58 58)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3380,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z987,Z4036,Z987,Z987⟩,Z1704,Z2433⟩,⟨⟨Z484,Z3629,Z484,Z484⟩,⟨Z1168,Z4110,Z1168,Z1168⟩,Z1838,Z2657⟩,⟨⟨(R u70 Z664 70),Z3863,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1406,Z2005,(R u120 Z2837 120)⟩,⟨⟨Z856,Z3958,Z856,Z856⟩,Z1544,Z2275,(R u61 Z3166 61)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3433,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z4053,Z1035,Z1035⟩,Z1743,Z2473⟩,⟨⟨Z522,Z3708,Z522,Z522⟩,⟨(R (R Z1291 u25 25) u58 58),Z4127,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1881,(R u120 Z2686 120)⟩,⟨⟨(R u7 Z706 7),Z3900,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1426,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u120 Z2892 120)⟩,⟨⟨Z896,Z3978,Z896,Z896⟩,Z1576,Z2335,(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3267,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z903,Z3984,Z903,Z903⟩,Z1585,Z2345⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3446,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z4058,Z1045,Z1045⟩,Z1749,Z2479⟩,⟨⟨Z528,Z3716,Z528,Z528⟩,⟨Z1312,Z4133,Z1312,Z1312⟩,Z1890,Z2693⟩,⟨⟨(R u71 Z723 71),Z3905,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,(R u122 Z2157 122),(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z3308 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z937,Z4001,Z937,Z937⟩,Z1620,Z2387⟩,⟨⟨Z421,Z3515,Z421,Z421⟩,⟨(R u70 Z1093 70),Z4078,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1783,(R u122 Z2582 122)⟩,⟨⟨Z574,Z3775,Z574,Z574⟩,⟨(R Z1373 u123 123),Z4152,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1940 70),Z2758⟩,⟨⟨Z761,Z3921,Z761,Z761⟩,Z1496,(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨Z161,Z3341,Z161,Z161⟩,⟨Z973,Z4023,Z973,Z973⟩,(R (R Z1661 u41 41) u49 49),Z2415⟩,⟨⟨Z459,Z3591,Z459,Z459⟩,⟨(R u71 Z1142 71),Z4096,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1824 u44 44),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z625,Z3820,Z625,Z625⟩,Z1389,Z1979,Z2817⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3940,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R Z1531 u126 126),Z2262,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3388,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z4041,Z999,Z999⟩,Z1716,Z2455⟩,⟨⟨Z501,Z3652,Z501,Z501⟩,⟨(R u120 Z1193 120),Z4115,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1846,(R u120 Z2674 120)⟩,⟨⟨(R u70 Z674 70),Z3874,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1411,(R Z2035 u56 56),Z2843⟩,⟨⟨Z868,Z3964,Z868,Z868⟩,Z1563,Z2317,(R u61 Z3225 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3274,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z3988,Z913,Z913⟩,Z1590,Z2356⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3477,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z4063,Z1057,Z1057⟩,Z1757,Z2484⟩,⟨⟨(R Z552 u44 44),Z3722,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1322,(R Z4138 u126 126),Z1322,Z1322⟩,(R Z1901 u69 69),Z2703⟩,⟨⟨(R u71 Z730 71),Z3909,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1477 u89 89) u125 125),(R u122 Z2162 122),(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3317,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z947,Z4005,Z947,Z947⟩,Z1626,Z2392⟩,⟨⟨Z431,Z3548,Z431,Z431⟩,⟨(R u70 Z1102 70),Z4082,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1794,Z2594⟩,⟨⟨Z578,Z3783,Z578,Z578⟩,⟨Z1377,Z4157,Z1377,Z1377⟩,(R u70 Z1947 70),Z2771⟩,⟨⟨Z775,Z3925,Z775,Z775⟩,Z1502,(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨Z187,Z3355,Z187,Z187⟩,⟨Z978,Z4029,Z978,Z978⟩,(R (R Z1687 u105 105) u113 113),Z2420⟩,⟨⟨Z469,Z3613,Z469,Z469⟩,⟨(R u71 Z1150 71),Z4101,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1830,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z633,Z3830,Z633,Z633⟩,Z1393,(R u71 Z1994 71),Z2824⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3946,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1535,Z2268,(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3413,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,(R Z4046 u126 126),Z1003,Z1003⟩,Z1724,(R Z2460 u44 44)⟩,⟨⟨Z507,Z3663,Z507,Z507⟩,⟨Z1200,Z4120,Z1200,Z1200⟩,Z1850,(R u120 Z2679 120)⟩,⟨⟨Z682,Z3878,Z682,Z682⟩,Z1418,(R u120 Z2049 120),Z2847⟩,⟨⟨Z876,Z3968,Z876,Z876⟩,Z1567,(R (R Z2327 u105 105) u125 125),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3283,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z923,Z3992,Z923,Z923⟩,Z1611,Z2362⟩,⟨⟨Z368,Z3495,Z368,Z368⟩,⟨(R u6 Z1071 6),Z4069,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1769,Z2541⟩,⟨⟨Z557,Z3752,Z557,Z557⟩,⟨(R (R Z1346 u25 25) u59 59),Z4142,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u6 Z1918 6),Z2736⟩,⟨⟨Z745,Z3913,Z745,Z745⟩,Z1481,Z2188,(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3321,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,(R Z4012 u126 126),Z951,Z951⟩,Z1635,Z2406⟩,⟨⟨Z440,Z3568,Z440,Z440⟩,⟨(R u7 Z1113 7),Z4087,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1798,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z609,Z3791,Z609,Z609⟩,⟨Z1381,(R Z4165 u126 126),Z1381,Z1381⟩,Z1952,(R u120 Z2782 120)⟩,⟨⟨Z784,Z3929,Z784,Z784⟩,Z1509,Z2254,(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3375,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z983,Z4033,Z983,Z983⟩,Z1698,Z2425⟩,⟨⟨Z478,Z3619,Z478,Z478⟩,⟨(R u71 Z1156 71),Z4106,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1834,Z2651⟩,⟨⟨(R u6 Z651 6),Z3860,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1403,(R u71 Z2002 71),(R u120 Z2834 120)⟩,⟨⟨Z850,Z3952,Z850,Z850⟩,Z1540,Z2272,(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3424,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z4050,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1733,Z2468⟩,⟨⟨Z516,Z3690,Z516,Z516⟩,⟨Z1210,Z4124,Z1210,Z1210⟩,(R Z1874 u5 5),Z2683⟩,⟨⟨(R u7 Z697 7),Z3896,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1422,Z2117,(R u120 Z2886 120)⟩,⟨⟨Z892,(R Z3975 u126 126),Z892,Z892⟩,Z1572,Z2331,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z3298 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z929,Z3997,Z929,Z929⟩,Z1615,(R Z2380 u126 126)⟩,⟨⟨(R u65 Z396 65),Z3505,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z4074,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1775,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z563,Z3759,Z563,Z563⟩,⟨Z1365,Z4147,Z1365,Z1365⟩,(R u6 Z1924 6),(R Z2750 u125 125)⟩,⟨⟨Z752,Z3917,Z752,Z752⟩,Z1488,(R (R Z2195 u44 44) u59 59),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3333,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z957,Z4016,Z957,Z957⟩,Z1639,Z2411⟩,⟨⟨Z450,Z3574,Z450,Z450⟩,⟨(R u7 Z1127 7),Z4092,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1812,Z2627⟩,⟨⟨Z616,Z3811,Z616,Z616⟩,Z1385,(R u7 Z1968 7),(R u120 Z2791 120)⟩,⟨⟨Z790,(R Z3935 u126 126),Z790,Z790⟩,Z1518,Z2258,(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3382,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z992,Z4037,Z992,Z992⟩,Z1705,Z2435⟩,⟨⟨Z490,Z3635,Z490,Z490⟩,⟨Z1174,(R Z4111 u126 126),Z1174,Z1174⟩,Z1839,Z2661⟩,⟨⟨(R u70 Z667 70),Z3864,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1407,Z2011,(R u120 Z2838 120)⟩,⟨⟨Z858,Z3959,Z858,Z858⟩,Z1547,Z2276,(R u61 Z3167 61)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3434,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z4054,Z1037,Z1037⟩,Z1744,Z2474⟩,⟨⟨Z524,Z3710,Z524,Z524⟩,⟨(R (R Z1292 u25 25) u58 58),Z4129,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1883,Z2689⟩,⟨⟨(R u71 Z714 71),Z3901,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1427,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u120 Z2893 120)⟩,⟨⟨Z897,Z3979,Z897,Z897⟩,Z1578,Z2340,(R Z3262 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3268,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z905,Z3985,Z905,Z905⟩,Z1586,Z2346⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3470,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z4060,Z1048,Z1048⟩,Z1751,Z2480⟩,⟨⟨Z529,Z3718,Z529,Z529⟩,⟨(R u122 Z1313 122),Z4134,(R u122 Z1313 122),(R u122 Z1313 122)⟩,Z1892,Z2697⟩,⟨⟨(R u71 Z726 71),Z3906,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,(R u122 Z2159 122),(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3309,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z939,Z4002,Z939,Z939⟩,Z1621,Z2388⟩,⟨⟨Z424,Z3519,Z424,Z424⟩,⟨(R u70 Z1097 70),Z4079,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,Z2583⟩,⟨⟨Z575,Z3776,Z575,Z575⟩,⟨(R (R Z1374 u89 89) u123 123),Z4153,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1941 70),Z2759⟩,⟨⟨Z769,Z3922,Z769,Z769⟩,Z1497,(R (R Z2219 u105 105) u123 123),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨Z162,Z3351,Z162,Z162⟩,⟨Z975,Z4025,Z975,Z975⟩,(R u65 Z1670 65),Z2416⟩,⟨⟨Z460,Z3598,Z460,Z460⟩,⟨(R u71 Z1144 71),Z4097,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1825 u44 44),(R Z2643 u113 113)⟩,⟨⟨(R Z627 u69 69),Z3823,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1390,(R u71 Z1988 71),Z2818⟩,⟨⟨(R u65 Z821 65),Z3941,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1532 u126 126),Z2264,(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3390,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z4042,Z1000,Z1000⟩,Z1720,(R Z2456 u44 44)⟩,⟨⟨Z503,Z3653,Z503,Z503⟩,⟨Z1194,Z4116,Z1194,Z1194⟩,Z1847,Z2676⟩,⟨⟨(R u70 Z676 70),Z3875,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1412,Z2038,Z2844⟩,⟨⟨Z872,Z3965,Z872,Z872⟩,Z1564,(R (R Z2323 u105 105) u125 125),(R u61 Z3226 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3276,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,Z3989,Z916,Z916⟩,Z1591,Z2357⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3479,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z4064,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1760,Z2485⟩,⟨⟨(R Z553 u44 44),Z3724,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1339,Z4139,Z1339,Z1339⟩,Z1905,(R u61 Z2715 61)⟩,⟨⟨(R u71 Z732 71),Z3910,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),(R u122 Z2163 122),(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3318,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z948,Z4006,Z948,Z948⟩,Z1627,Z2395⟩,⟨⟨Z433,Z3563,Z433,Z433⟩,⟨(R u70 Z1103 70),Z4083,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1795,Z2601⟩,⟨⟨Z579,Z3784,Z579,Z579⟩,⟨Z1378,Z4159,Z1378,Z1378⟩,(R u70 Z1949 70),(R Z2776 u56 56)⟩,⟨⟨Z777,Z3926,Z777,Z777⟩,Z1505,Z2250,(R (R u122 Z2998 122) u126 126)⟩⟩,⟨⟨⟨Z188,Z3359,Z188,Z188⟩,⟨Z979,(R Z4030 u126 126),Z979,Z979⟩,Z1693,Z2421⟩,⟨⟨Z472,Z3614,Z472,Z472⟩,⟨(R u71 Z1152 71),Z4102,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1831,Z2647⟩,⟨⟨(R u6 Z644 6),Z3854,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1394,(R u71 Z1997 71),(R Z2828 u56 56)⟩,⟨⟨Z845,Z3948,Z845,Z845⟩,Z1537,Z2269,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3415,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z4047,Z1004,Z1004⟩,Z1725,(R Z2461 u44 44)⟩,⟨⟨Z510,Z3670,Z510,Z510⟩,⟨(R u120 Z1202 120),(R Z4121 u126 126),(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1851,(R u120 Z2680 120)⟩,⟨⟨Z686,Z3880,Z686,Z686⟩,Z1419,(R u120 Z2051 120),Z2849⟩,⟨⟨Z882,Z3969,Z882,Z882⟩,Z1569,(R (R Z2328 u105 105) u125 125),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z3295 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z3994,Z925,Z925⟩,Z1612,Z2366⟩,⟨⟨(R u1 Z370 1),Z3498,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4070,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1772,Z2560⟩,⟨⟨Z558,Z3754,Z558,Z558⟩,⟨(R Z1347 u59 59),Z4144,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1920 6),Z2742⟩,⟨⟨Z746,Z3914,Z746,Z746⟩,Z1482,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3327,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,Z4013,Z952,Z952⟩,Z1636,Z2408⟩,⟨⟨Z442,Z3569,Z442,Z442⟩,⟨(R u7 Z1116 7),(R Z4088 u126 126),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1799,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z610,Z3792,Z610,Z610⟩,⟨Z1382,Z4166,Z1382,Z1382⟩,Z1958,(R u120 Z2783 120)⟩,⟨⟨Z786,Z3930,Z786,Z786⟩,Z1510,Z2255,(R (R (R Z3075 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3376,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z985,Z4034,Z985,Z985⟩,Z1699,Z2427⟩,⟨⟨Z480,Z3620,Z480,Z480⟩,⟨Z1158,Z4107,Z1158,Z1158⟩,Z1836,Z2655⟩,⟨⟨(R u6 Z653 6),Z3861,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1404,(R u71 Z2003 71),(R u120 Z2835 120)⟩,⟨⟨Z852,Z3954,Z852,Z852⟩,Z1541,Z2273,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3427,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z4051,Z1032,Z1032⟩,Z1741,Z2469⟩,⟨⟨Z519,Z3696,Z519,Z519⟩,⟨Z1269,Z4125,Z1269,Z1269⟩,(R Z1876 u5 5),(R u120 Z2684 120)⟩,⟨⟨(R u7 Z703 7),Z3897,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1423,Z2135,(R u120 Z2890 120)⟩,⟨⟨Z894,(R Z3976 u126 126),Z894,Z894⟩,Z1573,Z2332,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u120 Z3299 120),Z35,Z35⟩,⟨Z931,Z3998,Z931,Z931⟩,Z1616,(R Z2381 u126 126)⟩,⟨⟨(R u65 Z399 65),Z3508,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),(R Z4075 u126 126),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1777,(R Z2567 u58 58)⟩,⟨⟨Z568,Z3760,Z568,Z568⟩,⟨(R (R Z1370 u89 89) u123 123),Z4148,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1925 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z755,Z3918,Z755,Z755⟩,Z1492,Z2203,(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3335,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,Z4017,Z958,Z958⟩,Z1640,Z2412⟩,⟨⟨Z451,Z3575,Z451,Z451⟩,⟨(R u7 Z1129 7),Z4093,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1820 u44 44),Z2630⟩,⟨⟨Z618,Z3816,Z618,Z618⟩,Z1386,(R u7 Z1976 7),(R u120 Z2792 120)⟩,⟨⟨Z791,(R Z3936 u126 126),Z791,Z791⟩,Z1519,Z2259,(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3384,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z993,Z4038,Z993,Z993⟩,Z1707,Z2437⟩,⟨⟨Z493,Z3641,Z493,Z493⟩,⟨(R Z1186 u56 56),Z4112,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1841,Z2662⟩,⟨⟨(R u70 Z668 70),Z3866,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1408,Z2016,(R u120 Z2839 120)⟩,⟨⟨Z860,Z3960,Z860,Z860⟩,Z1560,Z2304,(R u61 Z3168 61)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3437,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z4055,Z1039,Z1039⟩,Z1745,Z2475⟩,⟨⟨Z525,Z3712,Z525,Z525⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4130 u126 126),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1884,(R u120 Z2690 120)⟩,⟨⟨(R u71 Z717 71),Z3902,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R (R Z2143 u44 44) u58 58),(R u120 Z2894 120)⟩,⟨⟨Z898,Z3980,Z898,Z898⟩,Z1579,Z2341,(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3270,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z907,Z3986,Z907,Z907⟩,Z1587,Z2348⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3471,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),(R Z4061 u126 126),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1752,Z2482⟩,⟨⟨(R Z550 u44 44),Z3719,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u122 Z1314 122),Z4135,(R u122 Z1314 122),(R u122 Z1314 122)⟩,Z1895,Z2700⟩,⟨⟨(R u71 Z727 71),Z3907,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1468,(R u122 Z2160 122),(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z3310 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z942,Z4003,Z942,Z942⟩,Z1623,Z2389⟩,⟨⟨Z425,Z3545,Z425,Z425⟩,⟨(R u70 Z1099 70),Z4080,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1786,(R u122 Z2587 122)⟩,⟨⟨Z576,Z3780,Z576,Z576⟩,⟨Z1375,Z4155,Z1375,Z1375⟩,(R u70 Z1944 70),Z2760⟩,⟨⟨Z771,Z3923,Z771,Z771⟩,Z1499,(R (R Z2220 u105 105) u123 123),(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨Z163,Z3352,Z163,Z163⟩,⟨Z976,Z4026,Z976,Z976⟩,(R u65 Z1673 65),Z2418⟩,⟨⟨Z463,Z3602,Z463,Z463⟩,⟨(R u71 Z1146 71),Z4099,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1826,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z628 u69 69),Z3824,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1391,(R u71 Z1991 71),Z2819⟩,⟨⟨(R u65 Z824 65),Z3942,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1533 u126 126),Z2266,(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3410,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,Z4043,Z1001,Z1001⟩,Z1721,(R Z2458 u44 44)⟩,⟨⟨Z504,Z3656,Z504,Z504⟩,⟨(R u120 Z1196 120),Z4117,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1848,Z2677⟩,⟨⟨(R u70 Z677 70),Z3876,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1413,(R u120 Z2043 120),Z2845⟩,⟨⟨Z873,Z3966,Z873,Z873⟩,Z1565,(R Z2324 u105 105),(R u61 Z3227 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3277,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,Z3990,Z919,Z919⟩,Z1609,Z2359⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3483,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1065 6),Z4065,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1763,Z2486⟩,⟨⟨Z554,Z3743,Z554,Z554⟩,⟨(R (R Z1344 u25 25) u59 59),Z4140,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1912 6),(R Z2723 u49 49)⟩,⟨⟨Z735,Z3911,Z735,Z735⟩,(R (R Z1479 u89 89) u125 125),(R Z2165 u105 105),(R u120 Z2903 120)⟩⟩,⟨⟨⟨Z88,Z3319,Z88,Z88⟩,⟨Z949,Z4010,Z949,Z949⟩,Z1629,Z2399⟩,⟨⟨Z434,Z3564,Z434,Z434⟩,⟨Z1105,Z4084,Z1105,Z1105⟩,Z1796,Z2613⟩,⟨⟨(R Z602 u5 5),Z3786,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1379,(R Z4160 u126 126),Z1379,Z1379⟩,(R u70 Z1950 70),(R Z2777 u56 56)⟩,⟨⟨Z778,Z3927,Z778,Z778⟩,Z1506,Z2251,Z3052⟩⟩,⟨⟨⟨Z189,Z3372,Z189,Z189⟩,⟨Z981,Z4031,Z981,Z981⟩,Z1695,Z2422⟩,⟨⟨Z474,Z3615,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4104,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1832,Z2649⟩,⟨⟨(R u6 Z648 6),Z3858,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1395,(R u71 Z1999 71),(R Z2830 u56 56)⟩,⟨⟨Z847,Z3950,Z847,Z847⟩,Z1538,Z2270,(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3417,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1005,Z4048,Z1005,Z1005⟩,Z1730,Z2464⟩,⟨⟨Z512,Z3683,Z512,Z512⟩,⟨(R u120 Z1204 120),Z4122,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1852,Z2681⟩,⟨⟨(R u7 Z691 7),Z3881,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1420,(R u120 Z2054 120),Z2850⟩,⟨⟨Z884,Z3970,Z884,Z884⟩,Z1570,Z2329,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3296,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z3995,Z926,Z926⟩,Z1613,Z2368⟩,⟨⟨(R u1 Z379 1),Z3500,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z4071,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1773,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z559,Z3756,Z559,Z559⟩,⟨Z1353,(R Z4145 u126 126),Z1353,Z1353⟩,(R u6 Z1921 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z749,Z3915,Z749,Z749⟩,Z1483,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3328,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,Z4014,Z954,Z954⟩,Z1637,Z2409⟩,⟨⟨Z443,Z3570,Z443,Z443⟩,⟨(R u7 Z1118 7),Z4089,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1800,(R Z2619 u59 59)⟩,⟨⟨Z612,Z3803,Z612,Z612⟩,⟨Z1383,(R Z4167 u126 126),Z1383,Z1383⟩,(R u7 Z1965 7),Z2785⟩,⟨⟨Z787,Z3933,Z787,Z787⟩,Z1512,Z2256,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3378,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z986,Z4035,Z986,Z986⟩,Z1701,Z2430⟩,⟨⟨Z481,Z3627,Z481,Z481⟩,⟨Z1163,Z4108,Z1163,Z1163⟩,Z1837,Z2656⟩,⟨⟨(R u70 Z661 70),Z3862,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1405,(R u71 Z2004 71),(R u120 Z2836 120)⟩,⟨⟨Z854,Z3956,Z854,Z854⟩,Z1543,Z2274,(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3432,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z4052,Z1034,Z1034⟩,Z1742,Z2470⟩,⟨⟨Z521,Z3707,Z521,Z521⟩,⟨Z1286,Z4126,Z1286,Z1286⟩,Z1880,(R u120 Z2685 120)⟩,⟨⟨(R u7 Z704 7),Z3898,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1424,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u120 Z2891 120)⟩,⟨⟨Z895,Z3977,Z895,Z895⟩,Z1575,Z2333,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3300,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z933,Z3999,Z933,Z933⟩,Z1617,Z2382⟩,⟨⟨(R u65 Z405 65),Z3509,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4076,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1778,(R u122 Z2578 122)⟩,⟨⟨Z570,Z3762,Z570,Z570⟩,⟨(R (R Z1371 u89 89) u123 123),Z4150,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1935 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z758,Z3919,Z758,Z758⟩,Z1493,Z2205,(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3337,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z963,Z4018,Z963,Z963⟩,(R u1 Z1644 1),Z2413⟩,⟨⟨Z453,Z3578,Z453,Z453⟩,⟨(R u7 Z1130 7),Z4094,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1821 u44 44),Z2639⟩,⟨⟨Z619,Z3817,Z619,Z619⟩,Z1387,(R u7 Z1977 7),(R Z2804 u126 126)⟩,⟨⟨Z792,Z3937,Z792,Z792⟩,(R Z1529 u126 126),Z2260,Z3097⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3385,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z994,Z4039,Z994,Z994⟩,Z1710,Z2439⟩,⟨⟨Z495,Z3645,Z495,Z495⟩,⟨Z1190,Z4113,Z1190,Z1190⟩,Z1842,Z2663⟩,⟨⟨(R u70 Z670 70),Z3868,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1409,Z2022,(R u120 Z2840 120)⟩,⟨⟨Z863,Z3961,Z863,Z863⟩,Z1561,Z2306,(R Z3184 u58 58)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3439,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z4056,Z1041,Z1041⟩,Z1746,Z2476⟩,⟨⟨Z526,Z3713,Z526,Z526⟩,⟨(R Z1295 u58 58),Z4131,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1886,(R u120 Z2691 120)⟩,⟨⟨(R u71 Z720 71),Z3903,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1449 u25 25),(R u122 Z2155 122),(R u120 Z2895 120)⟩,⟨⟨Z900,Z3982,Z900,Z900⟩,Z1581,Z2342,Z3264⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
