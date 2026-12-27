import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2261538 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17114718439) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 3449251) (lf 55528894308389) (lf 55528894308389)) (lf 12685107357) (lf 119311441649815)) (node (node (lf 1433745) (lf 136904768684216) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 12080701492) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235326147) (lf 53332555816989)) (node (node (lf 47832447000599) (lf 3162383) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187619) (lf 116558433779736) (lf 3557187619) (lf 3557187619)) (lf 128106595147973) (lf 15772475619)) (node (node (lf 981886983818403986) (lf 3178821) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524279136297) (lf 125357748158536) (lf 66524279136297) (lf 66524279136297)) (lf 53331750412361) (lf 136904835916005))) (node (node (node (lf 73733) (lf 16040927409) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 1105925) (lf 1368103) (lf 1368103)) (lf 34638576148527) (lf 53332287348761)) (node (node (lf 1450129) (lf 16980476124) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 15301927012) (lf 3288703013) (lf 3288703013)) (lf 97926681115943859833552900) (lf 139103053717661)) (node (node (lf 7895918115861830975622) (lf 3490073) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 6863008549520194945170) (lf 119858042454056) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 120410282221763) (lf 130307766132963)) (node (node (lf 8117414157133615939732) (lf 3375445) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12416622761) (lf 14362083414) (lf 12416622761) (lf 12416622761)) (lf 6107586627) (lf 16712016041))) (node (node (node (lf 1630343) (lf 1007699) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 12483338298) (lf 127005338443943) (lf 127005338443943)) (lf 17114325151) (lf 119311441764505)) (node (node (lf 14161207443) (lf 140203706269886) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 12080783412) (lf 3288719399) (lf 3288719399)) (lf 1630279) (lf 69825364418591)) (node (node (lf 119307280507029) (lf 3457321) (lf 119307280507029) (lf 119307280507029)) (node (lf 846777897163571348) (lf 126455917625396) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315497029) (lf 65427989127207)) (node (node (lf 14966579351) (lf 3318163) (lf 14966579351) (lf 14966579351)) (node (lf 67623924883483) (lf 1917024) (lf 67623924883483) (lf 67623924883483)) (lf 51132995510293) (lf 1062978719843958954))) (node (node (node (lf 1286289) (lf 8523800631) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582280) (lf 1917061) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12685025441) (lf 104576584825607806998102042)) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 15302008932) (lf 16040452263) (lf 16040452263)) (lf 127008023060679) (lf 6510321745)) (node (node (lf 50031738740763) (lf 3522869) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091763) (lf 139650191573046) (lf 105015777091763) (lf 105015777091763)) (lf 5302214727) (lf 1071984270166999206)) (node (node (lf 11208532131) (lf 3506535) (lf 11208532131) (lf 11208532131)) (node (lf 855787295844221082) (lf 138555109113976) (lf 855787295844221082) (lf 855787295844221082)) (lf 990910679573102740) (lf 16980484325)))) (node (node (node (node (lf 9518817198302440767492) (lf 17114718383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 3187075) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021045) (lf 999917878962176198)) (node (node (lf 1695879) (lf 8389615707) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 12483354682) (lf 129204227498147) (lf 129204227498147)) (lf 15235375299) (lf 68725718605901)) (node (node (lf 84023517546408279781031942) (lf 3326223) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691405331) (lf 125354526933016) (lf 3691405331) (lf 3691405331)) (lf 128107132035269) (lf 15772442787)) (node (node (lf 4093878293) (lf 3260743) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119897) (lf 138551887888456) (lf 66524279119897) (lf 66524279119897)) (lf 14027448525) (lf 15638257865))) (node (node (node (lf 1122437) (lf 15638077617) (lf 1122437) (lf 1122437)) (node (lf 30239724216359) (lf 1187845) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705567) (lf 53332287332425)) (node (node (lf 1812111379) (lf 139104060407996) (lf 1812111379) (lf 1812111379)) (node (lf 11879686315) (lf 1917063) (lf 11879686315) (lf 11879686315)) (lf 117111747289283) (lf 1135028616763637916)) (node (node (lf 1253401) (lf 3244315) (lf 1253401) (lf 1253401)) (node (lf 93089501971846011145191444) (lf 15704850472) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 129206509461699) (lf 130307766132933)) (node (node (lf 2080595991) (lf 3490133) (lf 2080595991) (lf 2080595991)) (node (lf 136901614280873) (lf 136353804124246) (lf 136901614280873) (lf 136901614280873)) (lf 14295916739) (lf 131407546245347))) (node (node (node (lf 110512261243017) (lf 679987) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875298467) (lf 14228168788) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866527) (lf 136903762026697)) (node (node (lf 1220629) (lf 8389599329) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 12483436602) (lf 4228243499) (lf 4228243499)) (lf 56630151028807) (lf 140202699612367)) (node (node (lf 88520954912905) (lf 3195179) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499191) (lf 139650057355316) (lf 1499191) (lf 1499191)) (lf 14832738507) (lf 108203214755541699262988326)) (node (node (lf 53328528793625) (lf 3514795) (lf 53328528793625) (lf 53328528793625)) (node (lf 94905178124557991190806554) (lf 126459138850916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 12544200348022960848916) (lf 68726792429613))) (node (node (node (lf 1417349) (lf 2039929) (lf 1417349) (lf 1417349)) (node (lf 128104447402149) (lf 16912523388) (lf 128104447402149) (lf 128104447402149)) (lf 104466222547104) (lf 121510733373595)) (node (node (lf 117108525703317) (lf 3547567) (lf 117108525703317) (lf 117108525703317)) (node (lf 1369121227842879504) (lf 1917073) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 127008023109831) (lf 106389051217826615441096736)) (node (node (lf 87421711769747) (lf 3473719) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642841255) (lf 119859250413626) (lf 105015642841255) (lf 105015642841255)) (lf 14027448523) (lf 1908841)) (node (node (lf 11476983971) (lf 3244399) (lf 11476983971) (lf 11476983971)) (lf 1548349) (lf 47834326425623) (lf 16980484269)))) (node (node (node (node (lf 1204359) (lf 140203773485263) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 3416479) (lf 125905692598437) (lf 125905692598437)) (lf 12685058205) (lf 999917328870719638)) (node (node (lf 927837191354318982) (lf 8255135803) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 14228185172) (lf 129205167055019) (lf 129205167055019)) (lf 55530236715075) (lf 53332555767837)) (node (node (lf 100615985504407) (lf 3277077) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550840499) (lf 138548666662936) (lf 12550840499) (lf 12550840499)) (lf 8560226109437932765320) (lf 59930162520101)) (node (node (lf 12684861595) (lf 3457353) (lf 12684861595) (lf 12684861595)) (node (lf 101717107974297) (lf 14227865684) (lf 101717107974297) (lf 101717107974297)) (lf 1728595) (lf 128108608430249))) (node (node (node (lf 1105927) (lf 130857723101360) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 10201636888) (lf 56628540203047) (lf 56628540203047)) (lf 12819325111) (lf 48933972287513)) (node (node (lf 3422773267) (lf 8523735103) (lf 3422773267) (lf 3422773267)) (node (lf 11879686309) (lf 16912539772) (lf 11879686309) (lf 11879686309)) (lf 125907840344261) (lf 69825498701915)) (node (node (lf 48932092846103) (lf 3211553) (lf 48932092846103) (lf 48932092846103)) (node (lf 11363464594523139899412) (lf 100067638165556) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1053955576194228418) (lf 1062977070778040484)) (node (node (lf 10805829787) (lf 3424599) (lf 10805829787) (lf 10805829787)) (node (lf 16711622809) (lf 125358956118106) (lf 16711622809) (lf 16711622809)) (lf 14430134419) (lf 130307900334251))) (node (node (node (lf 237585) (lf 1728691) (lf 237585) (lf 237585)) (node (lf 8486322024707362447494) (lf 14630821978) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12819341497) (lf 1117012018962530504)) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 14228267092) (lf 11879702699) (lf 11879702699)) (lf 98530627489893313900199942) (lf 1144036915530088654)) (node (node (lf 6789122479188201341064) (lf 3211569) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638307680279) (lf 117659958689846) (lf 34638307680279) (lf 34638307680279)) (lf 15906513101) (lf 128108608643239)) (node (node (lf 10805829785) (lf 3424613) (lf 10805829785) (lf 10805829785)) (node (lf 103916399648939) (lf 139653278580836) (lf 103916399648939) (lf 103916399648939)) (lf 121510599237829) (lf 16980484331))) (node (node (node (lf 1679533) (lf 8121032793) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 1187847) (lf 128104984289445) (lf 128104984289445)) (lf 4765294659) (lf 8191345281055680184474)) (node (node (lf 7822122132367603810436) (lf 3227913) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450159) (lf 16912621692) (lf 1450159) (lf 1450159)) (lf 8486466157489772093574) (lf 6778806307)) (node (node (lf 120409073885339) (lf 3391803) (lf 120409073885339) (lf 120409073885339)) (node (lf 828762948696850582) (lf 15704997946) (lf 828762948696850582) (lf 828762948696850582)) (lf 13893198023) (lf 66527500755017)) (node (node (lf 15235113123) (lf 3391859) (lf 15235113123) (lf 15235113123)) (lf 68723570860077) (lf 103367511405016791359471638) (lf 1957999)))) (node (node (node (node (lf 1597587) (lf 9372022478413690945710) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 3408255) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971885) (lf 66526426882133)) (node (node (lf 401425) (lf 8389500989) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 14630838362) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042054213) (lf 121510733455517)) (node (node (lf 118208171532435) (lf 3277079) (lf 118208171532435) (lf 118208171532435)) (node (lf 12282388643) (lf 102265856147496) (lf 12282388643) (lf 12282388643)) (lf 1663051) (lf 13134568226422340206628)) (node (node (lf 14832378013) (lf 3195211) (lf 14832378013) (lf 14832378013)) (node (lf 16711622839) (lf 136353669906516) (lf 16711622839) (lf 16711622839)) (lf 5704933395) (lf 136904835899593))) (node (node (node (lf 581639) (lf 974947) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 12080685108) (lf 96218610196643) (lf 96218610196643)) (lf 12819292335) (lf 66526963769369)) (node (node (lf 12013707411) (lf 17114710238) (lf 12013707411) (lf 12013707411)) (node (lf 15906218149) (lf 10201735192) (lf 15906218149) (lf 15906218149)) (lf 8412634141899923931268) (lf 52232909938767)) (node (node (lf 84628054252200188107194376) (lf 3227943) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103916265447573) (lf 117659824472116) (lf 103916265447573) (lf 103916265447573)) (lf 5167996997) (lf 1892455)) (node (node (lf 10671579287) (lf 3359067) (lf 10671579287) (lf 10671579287)) (node (lf 33539064422427) (lf 138553095848026) (lf 33539064422427) (lf 33539064422427)) (lf 1744981) (lf 129207851638955))) (node (node (node (lf 368645) (lf 8121147479) (lf 368645) (lf 368645)) (node (lf 89462576903014139050622984) (lf 15301910628) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12819308705) (lf 1794139)) (node (node (lf 83417800140907063963435012) (lf 3285391) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745452199) (lf 14630920282) (lf 11745452199) (lf 11745452199)) (lf 118210990497987) (lf 1144036915261587614)) (node (node (lf 7969822190145161576584) (lf 3391797) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 93696104730989123407855654) (lf 126456051843126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8707854109071898132676) (lf 131407143526599)) (node (node (lf 2617548835) (lf 3359079) (lf 2617548835) (lf 2617548835)) (node (lf 105015911276699) (lf 139653412798566) (lf 105015911276699) (lf 105015911276699)) (lf 990910679573217476) (lf 130307900350669))) (node (node (node (lf 647185) (lf 136904835801273) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 10201653272) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644392003) (lf 999919527894007962)) (node (node (lf 30238247673875) (lf 3244301) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450153) (lf 98966247473176) (lf 1450153) (lf 1450153)) (lf 99135164195684672269221896) (lf 15504023779)) (node (node (lf 120409073868947) (lf 3277117) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772813353) (lf 116561655005256) (lf 31339772813353) (lf 31339772813353)) (lf 16040714439) (lf 66527500738601)) (node (node (lf 55528088969251) (lf 3539315) (lf 55528088969251) (lf 55528088969251)) (lf 11658900734477227884572) (lf 119311441748167) (lf 16040943847))))) (node (node (node (node (node (lf 286725) (lf 16040911055) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 3473785) (lf 55528894341157) (lf 55528894341157)) (lf 16980091067) (lf 122609976631495)) (node (node (lf 1695889) (lf 136904768684216) (lf 1695889) (lf 1695889)) (node (lf 1342097980676988962) (lf 12214255623) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 13624729795) (lf 51133398294605)) (node (node (lf 47832446984211) (lf 3211535) (lf 47832446984211) (lf 47832446984211)) (node (lf 3557187603) (lf 117657945423896) (lf 3557187603) (lf 3557187603)) (lf 119311039013063) (lf 15504007363)) (node (node (lf 1286173) (lf 3342661) (lf 1286173) (lf 1286173)) (node (lf 66524279136281) (lf 126457259802696) (lf 66524279136281) (lf 66524279136281)) (lf 53331750395977) (lf 128108608659657))) (node (node (node (lf 172037) (lf 15906709713) (lf 172037) (lf 172037)) (node (lf 25841275035683) (lf 1089543) (lf 25841275035683) (lf 25841275035683)) (lf 34638576148511) (lf 66526426882121)) (node (node (lf 1712273) (lf 16980476092) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 15435874311) (lf 4094042157) (lf 4094042157)) (lf 112713432342723) (lf 1135028616763703500)) (node (node (lf 7896026202252887867526) (lf 3522841) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1482805) (lf 11275075624) (lf 1482805) (lf 1482805)) (lf 129206375243971) (lf 128108474425541)) (node (node (lf 1302559) (lf 3391829) (lf 1302559) (lf 1302559)) (node (lf 12416622745) (lf 125358687682646) (lf 12416622745) (lf 12416622745)) (lf 6107586579) (lf 15638012073))) (node (node (node (lf 40134926082057) (lf 1007667) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875314855) (lf 13422362629) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309487) (lf 136903762043081)) (node (node (lf 12013756563) (lf 8523849849) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 12214255633) (lf 4228259887) (lf 4228259887)) (lf 47833655337027) (lf 122610245099727)) (node (node (lf 88520954929289) (lf 3506473) (lf 88520954929289) (lf 88520954929289)) (node (lf 828761849185206420) (lf 15704948788) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315628109) (lf 57731273252903)) (node (node (lf 14966841503) (lf 3408225) (lf 14966841503) (lf 14966841503)) (node (lf 94905178124558541550665770) (lf 16643981408) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 12544200349672429731908) (lf 1071985919098699946))) (node (node (node (lf 1417361) (lf 7986798679) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678565896) (lf 16643981317) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 855787295642878112) (lf 122610379350227)) (node (node (lf 117108525670547) (lf 3449251) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 15435874321) (lf 16040583343) (lf 16040583343)) (lf 118211393151171) (lf 53332555735073)) (node (node (lf 50031738707987) (lf 3359031) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107957927) (lf 109963645616186) (lf 101717107957927) (lf 101717107957927)) (lf 7449731147) (lf 1044962122311188646)) (node (node (lf 11476967587) (lf 3539303) (lf 11476967587) (lf 11476967587)) (node (lf 855787295844155546) (lf 139654620758136) (lf 855787295844155546) (lf 855787295844155546)) (lf 1761367) (lf 15906676941)))) (node (node (node (node (lf 1204357) (lf 140203773485287) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 3219847) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021037) (lf 999917878962176150)) (node (node (lf 1433759) (lf 8389615675) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 13422362631) (lf 129205167038635) (lf 129205167038635)) (lf 8338874188302428700867) (lf 68725718605853)) (node (node (lf 87421443301523) (lf 3391763) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959840803) (lf 126454038577176) (lf 3959840803) (lf 3959840803)) (lf 128107668906181) (lf 8634112179769926238370)) (node (node (lf 6241624093) (lf 3342663) (lf 6241624093) (lf 6241624093)) (node (lf 66524279021593) (lf 139651399532616) (lf 66524279021593) (lf 66524279021593)) (lf 14027448521) (lf 15638257833))) (node (node (node (lf 1220741) (lf 130857723298000) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 1089553) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672815) (lf 66526963769429)) (node (node (lf 3422724115) (lf 2089087) (lf 3422724115) (lf 3422724115)) (node (lf 11611234469) (lf 16643981319) (lf 11611234469) (lf 11611234469)) (lf 125907840311491) (lf 1135028616360984732)) (node (node (lf 13745439023113) (lf 3277083) (lf 13745439023113) (lf 13745439023113)) (node (lf 11363464596172608782372) (lf 136350717116456) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129207314800843) (lf 128108474179749)) (node (node (lf 6375596059) (lf 3539285) (lf 6375596059) (lf 6375596059)) (node (lf 136901614280857) (lf 138552827412566) (lf 136901614280857) (lf 136901614280857)) (lf 14295916691) (lf 131407546245323))) (node (node (node (lf 6198790635083801870468) (lf 13651140118577370775602) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875364007) (lf 14362001413) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833775) (lf 119311307448473)) (node (node (lf 29138736029715) (lf 3162371) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 13422362641) (lf 4228243495) (lf 4228243495)) (lf 56630687899719) (lf 140202699612319)) (node (node (lf 119307817394325) (lf 3260715) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638441930775) (lf 102266795671606) (lf 34638441930775) (lf 34638441930775)) (lf 15906480331) (lf 108203214782563847118569510)) (node (node (lf 10625473221738958618640) (lf 3342691) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105016045559987) (lf 15705342052) (lf 105016045559987) (lf 105016045559987)) (lf 12544200349672429617172) (lf 1639370194458083372))) (node (node (node (lf 1679493) (lf 8121147497) (lf 1679493) (lf 1679493)) (node (lf 128104984289447) (lf 17046683653) (lf 128104984289447) (lf 128104984289447)) (lf 104465954111648) (lf 122610245066907)) (node (node (lf 117110136316053) (lf 3383707) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702701) (lf 16643981329) (lf 11879702701) (lf 11879702701)) (lf 7896134315035445444742) (lf 1859683)) (node (node (lf 102815008792731) (lf 3506487) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642742935) (lf 12483035194) (lf 105015642742935) (lf 105015642742935)) (lf 14027448519) (lf 66527500755045)) (node (node (lf 12013854883) (lf 3285391) (lf 12013854883) (lf 12013854883)) (lf 33539064504365) (lf 103367511432038939215151174) (lf 139104127590605)))) (node (node (node (node (lf 1335431) (lf 140203773485231) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 3441021) (lf 125906229469349) (lf 125906229469349)) (lf 16980091061) (lf 1777753)) (node (node (lf 1187857) (lf 2072701) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 14362001415) (lf 129205167022243) (lf 129205167022243)) (lf 55531042021443) (lf 68725718556701)) (node (node (lf 118208171548823) (lf 3162391) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170915) (lf 139648178307096) (lf 12148170915) (lf 12148170915)) (lf 8560262138234951729288) (lf 57731139018789)) (node (node (lf 14832345243) (lf 3490121) (lf 14832345243) (lf 14832345243)) (node (lf 136901614297269) (lf 125358553464916) (lf 136901614297269) (lf 136901614297269)) (lf 5839167571) (lf 16712016101))) (node (node (node (lf 73735) (lf 130857454665904) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 11274616837) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12819325103) (lf 66526426865689)) (node (node (lf 82814444134824463330082835) (lf 8523604031) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12685025453) (lf 17046683655) (lf 12685025453) (lf 12685025453)) (lf 125908377215173) (lf 53332690001999)) (node (node (lf 84628054252200188107210772) (lf 3277089) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11363464596172608667668) (lf 102266661453876) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053962173263995074) (lf 1044961022799544484)) (node (node (lf 10805829783) (lf 3473751) (lf 10805829783) (lf 10805829783)) (node (lf 136901614182553) (lf 126458467762266) (lf 136901614182553) (lf 136901614182553)) (lf 14698569923) (lf 130307900137643))) (node (node (node (lf 368657) (lf 15168323762) (lf 368657) (lf 368657)) (node (lf 8486322024707295297670) (lf 786437) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12819341489) (lf 977398781112287384)) (node (node (lf 46731190542357) (lf 3227907) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 14362001425) (lf 11879702695) (lf 11879702695)) (lf 98531217785703672605851654) (lf 1004422578034032798)) (node (node (lf 7969714099905612644488) (lf 3260721) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 30239992635415) (lf 119858981978166) (lf 30239992635415) (lf 30239992635415)) (lf 14832738501) (lf 131407277777095)) (node (node (lf 10805813401) (lf 3457381) (lf 10805813401) (lf 10805813401)) (node (lf 103916399648923) (lf 15705358438) (lf 103916399648923) (lf 103916399648923)) (lf 121510599237781) (lf 15906726093))) (node (node (node (lf 918828892453732484) (lf 8121032761) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 1105937) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 999920078253867162)) (node (node (lf 7822230220957683957892) (lf 3260681) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879686313) (lf 17046683665) (lf 11879686313) (lf 11879686313)) (lf 8486466157489704943750) (lf 6913024067)) (node (node (lf 102815008776339) (lf 3440955) (lf 102815008776339) (lf 102815008776339)) (node (lf 855785096552431766) (lf 136351925076026) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966972619) (lf 66527500754985)) (node (node (lf 8338730055520019054755) (lf 3424627) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860061) (lf 103367511432038939215052822) (lf 69826438291535)))) (node (node (node (node (lf 1597603) (lf 16040960233) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 3441023) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100905971869) (lf 48934106603545)) (node (node (lf 663569) (lf 68726792364093) (lf 663569) (lf 663569)) (node (lf 1053944579064422562) (lf 786439) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042086981) (lf 139103053766861)) (node (node (lf 118209782145171) (lf 3375385) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388627) (lf 109962437656616) (lf 12282388627) (lf 12282388627)) (lf 1486230763086635074) (lf 13134550210374361710628)) (node (node (lf 12684861589) (lf 3244363) (lf 12684861589) (lf 12684861589)) (node (lf 101717107875993) (lf 138552693194836) (lf 101717107875993) (lf 101717107875993)) (lf 6107619411) (lf 136904835899561))) (node (node (node (lf 1122439) (lf 974931) (lf 1122439) (lf 1122439)) (node (lf 100616656707747) (lf 12214255621) (lf 100616656707747) (lf 100616656707747)) (lf 12819292319) (lf 66526426767385)) (node (node (lf 14161191059) (lf 17114710206) (lf 14161191059) (lf 14161191059)) (node (lf 15906349229) (lf 11274616849) (lf 15906349229) (lf 15906349229)) (lf 8412670170696942895236) (lf 69825364451415)) (node (node (lf 88520954929301) (lf 3260711) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973625493) (lf 119858847760436) (lf 101716973625493) (lf 101716973625493)) (lf 7315497035) (lf 57731273482311)) (node (node (lf 12819095707) (lf 3391835) (lf 12819095707) (lf 12819095707)) (node (lf 34638576050203) (lf 139652607492186) (lf 34638576050203) (lf 34638576050203)) (lf 48933972369477) (lf 1071986469458690250))) (node (node (node (lf 630789) (lf 8121147447) (lf 630789) (lf 630789)) (node (lf 89464347826477860678582308) (lf 15435874309) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12819243169) (lf 104576584825608357357961290)) (node (node (lf 83418980732527781374738436) (lf 3293443) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 786449) (lf 12819226795) (lf 12819226795)) (lf 127007083520195) (lf 6510338141)) (node (node (lf 7969822190145161560200) (lf 3424565) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 93696104730989123407855638) (lf 15704965174) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1695823) (lf 127008828350631)) (node (node (lf 2885984291) (lf 3408231) (lf 2885984291) (lf 2885984291)) (node (lf 105015911211163) (lf 16644915320) (lf 105015911211163) (lf 105015911211163)) (lf 990910679573217428) (lf 130307900350637))) (node (node (node (lf 647215) (lf 16712007896) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 11274616839) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 1810525)) (node (node (lf 47830433718291) (lf 3260685) (lf 47830433718291) (lf 47830433718291)) (node (lf 1466419) (lf 100065759117336) (lf 1466419) (lf 1466419)) (lf 99135754527523827993837576) (lf 15772459235)) (node (node (lf 837756402579759250) (lf 3244351) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772813337) (lf 117661166649416) (lf 31339772813337) (lf 31339772813337)) (lf 16040845519) (lf 57731139051561)) (node (node (lf 55528894275619) (lf 3252619) (lf 55528894275619) (lf 55528894275619)) (lf 11658900734476825231388) (lf 119311441748119) (lf 17114718443))))) (node (node (node (node (node (lf 548869) (lf 16040911023) (lf 548869) (lf 548869)) (node (lf 95119098552483) (lf 3506553) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665325) (lf 118211661586583)) (node (node (lf 1302663) (lf 136904768684216) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 12214919222) (lf 129204361732267) (lf 129204361732267)) (lf 14161600707) (lf 68725718605909)) (node (node (lf 47832447049751) (lf 3244303) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959873587) (lf 119856968712216) (lf 3959873587) (lf 3959873587)) (lf 128107668906183) (lf 15504007331)) (node (node (lf 2214830107) (lf 3162439) (lf 2214830107) (lf 2214830107)) (node (lf 31339638497305) (lf 15705112648) (lf 31339638497305) (lf 31339638497305)) (lf 12396644407632502292496) (lf 128108608659625))) (node (node (node (lf 303109) (lf 15906709681) (lf 303109) (lf 303109)) (node (lf 30239321546787) (lf 1106053) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705591) (lf 48934106505241)) (node (node (lf 1204243) (lf 16980345020) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 15436144742) (lf 7315267629) (lf 7315267629)) (lf 117111478853827) (lf 995415378645057692)) (node (node (lf 7896026205551489900678) (lf 3162395) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339638579237) (lf 125355600674856) (lf 31339638579237) (lf 31339638579237)) (lf 129207314784459) (lf 128108474425509)) (node (node (lf 2214846491) (lf 3424597) (lf 2214846491) (lf 2214846491)) (node (lf 16711622837) (lf 126458199326806) (lf 16711622837) (lf 16711622837)) (lf 14430150867) (lf 136904835670185))) (node (node (node (lf 79791760533807327459983364) (lf 811091) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059360931) (lf 13422862408) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866551) (lf 119311441666201)) (node (node (lf 14161240211) (lf 8523849825) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 12215001142) (lf 7449485359) (lf 7449485359)) (lf 56629748359235) (lf 140202699612375)) (node (node (lf 119307817394327) (lf 3522857) (lf 119307817394327) (lf 119307817394327)) (node (lf 846776247694688404) (lf 136351522422836) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027432139) (lf 108203214782563847118798918)) (node (node (lf 8191210140627843104918) (lf 3440993) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124558541550665754) (lf 16912449632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 12544200349672429731860) (lf 1941613))) (node (node (node (lf 1679505) (lf 7986798647) (lf 1679505) (lf 1679505)) (node (lf 97318121824421) (lf 16644087928) (lf 97318121824421) (lf 97318121824421)) (lf 104466222612656) (lf 122610379350219)) (node (node (lf 117110136283283) (lf 3482023) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 15436226662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486173379) (lf 6510321697)) (node (node (lf 10404224882845128286226) (lf 3408183) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015777091751) (lf 116560715481146) (lf 105015777091751) (lf 105015777091751)) (lf 7449731143) (lf 1071984270166769830)) (node (node (lf 12013838499) (lf 3244397) (lf 12013838499) (lf 12013838499)) (node (lf 846779546229620890) (lf 139654889193596) (lf 846779546229620890) (lf 846779546229620890)) (lf 48934106488855) (lf 15906676909)))) (node (node (node (node (lf 1335429) (lf 131407411994831) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 3375485) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021021) (lf 972895731106496662)) (node (node (lf 1695903) (lf 8523833435) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 13422878792) (lf 102816082649251) (lf 102816082649251)) (lf 1613893) (lf 53332555767885)) (node (node (lf 100615582834835) (lf 3178773) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959840787) (lf 15704719384) (lf 3959840787) (lf 3959840787)) (lf 8560262142083443769540) (lf 1876069)) (node (node (lf 10805813403) (lf 3375433) (lf 10805813403) (lf 10805813403)) (node (lf 12416639157) (lf 117661971955796) (lf 12416639157) (lf 12416639157)) (lf 14027432137) (lf 136904835915977))) (node (node (node (lf 1351813) (lf 130857723297968) (lf 1351813) (lf 1351813)) (node (lf 56628540153895) (lf 1187973) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672799) (lf 53332287332377)) (node (node (lf 1812127763) (lf 8523800671) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 16644104312) (lf 12684992683) (lf 12684992683)) (lf 125908377182403) (lf 1826911)) (node (node (lf 31338296188951) (lf 3440927) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363464596172608782356) (lf 138549740404776) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314768067) (lf 130307497435301)) (node (node (lf 4228112407) (lf 3359063) (lf 4228112407) (lf 4228112407)) (node (lf 12416524441) (lf 139652339056726) (lf 12416524441) (lf 12416524441)) (lf 14698602707) (lf 131407546245291))) (node (node (node (lf 7379382255801213173892) (lf 1859795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6715398561535624495238) (lf 14362386518) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833759) (lf 136903762026649)) (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468967) (lf 13422960712) (lf 7449468967) (lf 7449468967)) (lf 56630687883331) (lf 140202699579599)) (node (node (lf 101715094446217) (lf 3309867) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772698647) (lf 109963377180726) (lf 31339772698647) (lf 31339772698647)) (lf 14027432133) (lf 108203214782563297027211302)) (node (node (lf 10625756950164884652048) (lf 3375461) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 105016045559979) (lf 136354743648356) (lf 105016045559979) (lf 105016045559979)) (lf 121510599237843) (lf 1639378441399271468))) (node (node (node (lf 1417373) (lf 8121147481) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 17046741118) (lf 128105521160359) (lf 128105521160359)) (lf 103366442483872) (lf 122610245001371)) (node (node (lf 117110136348821) (lf 3178761) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702697) (lf 16644186232) (lf 11879702697) (lf 11879702697)) (lf 8486430125394151096454) (lf 6913040483)) (node (node (lf 120407194837147) (lf 3522871) (lf 120407194837147) (lf 120407194837147)) (node (lf 855785096552530086) (lf 125356808634426) (lf 855785096552530086) (lf 855785096552530086)) (lf 14966989007) (lf 57731273498697)) (node (node (lf 15235080355) (lf 3482023) (lf 15235080355) (lf 15235080355)) (lf 33539064504349) (lf 103366625961301253300994070) (lf 139104127590573)))) (node (node (node (node (lf 1597575) (lf 140203773452495) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 3359103) (lf 125906229502117) (lf 125906229502117)) (lf 16980091053) (lf 53332287348821)) (node (node (lf 139273) (lf 8389615725) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 14362402902) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412161093) (lf 121510733455565)) (node (node (lf 118209782161559) (lf 3211543) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148170899) (lf 98967321215016) (lf 12148170899) (lf 12148170899)) (lf 8560262142083443769480) (lf 59930162274341)) (node (node (lf 10805813397) (lf 3539273) (lf 10805813397) (lf 10805813397)) (node (lf 12416639145) (lf 126458065109076) (lf 12416639145) (lf 12416639145)) (lf 6107603027) (lf 15638241481))) (node (node (node (lf 188423) (lf 129757943038128) (lf 188423) (lf 188423)) (node (lf 88859811120682653817520134) (lf 11275378728) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 12819325087) (lf 66526963769417)) (node (node (lf 10134659219) (lf 115457101795695841518534718) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 17046757502) (lf 15906250925) (lf 15906250925)) (lf 125908377247941) (lf 69825498701911)) (node (node (lf 84628054252196339615170568) (lf 3162407) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101716973740197) (lf 109963242962996) (lf 101716973740197) (lf 101716973740197)) (lf 1053962173398212802) (lf 1062975421309026468)) (node (node (lf 12819112095) (lf 3490135) (lf 12819112095) (lf 12819112095)) (node (lf 1531963) (lf 15705260122) (lf 1531963) (lf 1531963)) (lf 14698569875) (lf 131407411962027))) (node (node (node (lf 630801) (lf 8523817079) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 1089632) (lf 1384489) (lf 1384489)) (lf 12819341473) (lf 1117012018962432152)) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 14362484822) (lf 12819243183) (lf 12819243183)) (lf 98531217821735768159698950) (lf 1144036915530088606)) (node (node (lf 7969822190145161576596) (lf 3309873) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638307581975) (lf 12214599734) (lf 34638307581975) (lf 34638307581975)) (lf 15906480325) (lf 131407277777063)) (node (node (lf 725166411895472272) (lf 3506533) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 103916399583387) (lf 136354877866086) (lf 103916399583387) (lf 103916399583387)) (lf 119311307415701) (lf 15906726061))) (node (node (node (lf 253969) (lf 8120901689) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 1187975) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570601027) (lf 999920078253801626)) (node (node (lf 7822230220957885309060) (lf 3178765) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879686313) (lf 17046839422) (lf 11879686313) (lf 11879686313)) (lf 1646665) (lf 6913024035)) (node (node (lf 120407194820755) (lf 3522875) (lf 120407194820755) (lf 120407194820755)) (node (lf 855784546461073558) (lf 138550948364346) (lf 855784546461073558) (lf 855784546461073558)) (lf 16040714443) (lf 57731273269289)) (node (node (lf 1351717) (lf 3473779) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 103367511432038389123694614) (lf 69826438291503)))) (node (node (node (node (lf 873787397950718084) (lf 16040960177) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 3506559) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298010295745849426076) (lf 53332287348809)) (node (node (lf 1187977) (lf 14020088513050138345532) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 1106016) (lf 3020251173) (lf 3020251173)) (lf 97926090784102505085681668) (lf 139103053766813)) (node (node (lf 118209782210711) (lf 3408153) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550824099) (lf 116559507521576) (lf 12550824099) (lf 12550824099)) (lf 120410416455883) (lf 13134568224772871192612)) (node (node (lf 14832345237) (lf 3178833) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297257) (lf 139652204838996) (lf 136901614297257) (lf 136901614297257)) (lf 5839151171) (lf 128108474212521))) (node (node (node (lf 1237127) (lf 974899) (lf 1237127) (lf 1237127)) (node (lf 127004935774371) (lf 12214902838) (lf 127004935774371) (lf 127004935774371)) (lf 17114325175) (lf 119311441764553)) (node (node (lf 10403111059) (lf 17114579134) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 11275477032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670172895966150788) (lf 52232909938719)) (node (node (lf 84122774184073) (lf 3375401) (lf 84122774184073) (lf 84122774184073)) (node (lf 103915996881045) (lf 12080382004) (lf 103915996881045) (lf 103915996881045)) (lf 5436448837) (lf 57731273482279)) (node (node (lf 14966579355) (lf 3440987) (lf 14966579355) (lf 14966579355)) (node (lf 67624193450011) (lf 15301640288) (lf 67624193450011) (lf 67624193450011)) (lf 46734814781461) (lf 1071986469458690218))) (node (node (node (lf 368669) (lf 8523800679) (lf 368669) (lf 368669)) (node (lf 89464347790445215167578120) (lf 15436128358) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 12685090993) (lf 104576584825608357357961242)) (node (node (lf 99516071190675) (lf 3326211) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 1187936) (lf 16040452267) (lf 16040452267)) (lf 118211393167559) (lf 6510338129)) (node (node (lf 1269787) (lf 3473717) (lf 1269787) (lf 1269787)) (node (lf 93696104703966975552176150) (lf 136351656640566) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 5436465227) (lf 131407143297191)) (node (node (lf 6644080675) (lf 3424615) (lf 6644080675) (lf 6644080675)) (node (lf 102816351084699) (lf 16913350780) (lf 102816351084699) (lf 102816351084699)) (lf 972894631594852500) (lf 139104127639757))) (node (node (node (lf 9961593105864873607174) (lf 16712007864) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 11275395112) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 53332555817045)) (node (node (lf 30238650343447) (lf 3293453) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691421747) (lf 102264782405656) (lf 3691421747) (lf 3691421747)) (lf 99135754527527676485877768) (lf 15369789635)) (node (node (lf 981871590655615122) (lf 3350935) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136309) (lf 119860189937736) (lf 66524279136309) (lf 66524279136309)) (lf 8781650092566125297862) (lf 66527500509225)) (node (node (lf 29140078370853) (lf 3375481) (lf 29140078370853) (lf 29140078370853)) (lf 12685107381) (lf 122610110881991) (lf 16040943823))))) (node (node (node (node (node (lf 286739) (lf 17114718415) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 3539321) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665309) (lf 122609976533143)) (node (node (lf 1433735) (lf 8523849851) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 12482723847) (lf 102815948431523) (lf 102815948431523)) (lf 15235342531) (lf 51133398294557)) (node (node (lf 84022336846697872777953286) (lf 3260687) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405347) (lf 10201333784) (lf 3691405347) (lf 3691405347)) (lf 119311039013061) (lf 15772442819)) (node (node (lf 1946378261) (lf 3227975) (lf 1946378261) (lf 1946378261)) (node (lf 66524279119913) (lf 136352864600136) (lf 66524279119913) (lf 66524279119913)) (lf 114912858317001) (lf 16712016103))) (node (node (node (lf 565253) (lf 15906513073) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 139269) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705583) (lf 66526426882073)) (node (node (lf 1543675923) (lf 139104060407996) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 1916935) (lf 7315365933) (lf 7315365933)) (lf 125907571876035) (lf 1135028616763703452)) (node (node (lf 7896026205551422750854) (lf 3195163) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339638464533) (lf 126455112319016) (lf 31339638464533) (lf 31339638464533)) (lf 120410416439491) (lf 130307497681093)) (node (node (lf 2214846487) (lf 3473749) (lf 2214846487) (lf 2214846487)) (node (lf 101716973658265) (lf 15705227350) (lf 101716973658265) (lf 101716973658265)) (lf 14698586323) (lf 9150634525732254580904))) (node (node (node (lf 79791760605864921497911300) (lf 811059) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338427555) (lf 14227767301) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866543) (lf 136903762043033)) (node (node (lf 7748434236364146507923) (lf 8523817057) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 12482723857) (lf 3154468903) (lf 3154468903)) (lf 47834058006599) (lf 122610245099679)) (node (node (lf 119309428007063) (lf 3162411) (lf 119309428007063) (lf 119309428007063)) (node (lf 846777897163456660) (lf 138550545711156) (lf 846777897163456660) (lf 846777897163456660)) (lf 13758980293) (lf 108203214782563847118798886)) (node (node (lf 1318945) (lf 3490145) (lf 1318945) (lf 1318945)) (node (lf 94905178115550791936065562) (lf 17046683744) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 12544182333624451366932) (lf 68726792429645))) (node (node (node (lf 1286277) (lf 7986667575) (lf 1286277) (lf 1286277)) (node (lf 101716168335525) (lf 16912449541) (lf 101716168335525) (lf 101716168335525)) (lf 104466222612640) (lf 122610379350171)) (node (node (lf 99516339658901) (lf 3514795) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 1916945) (lf 1450033) (lf 1450033)) (lf 127008023044291) (lf 6510223393)) (node (node (lf 10404368998033204142098) (lf 3424567) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101717107859607) (lf 117660227125306) (lf 101717107859607) (lf 101717107859607)) (lf 7449862223) (lf 1071983720075411622)) (node (node (lf 15235063971) (lf 3342701) (lf 15235063971) (lf 15235063971)) (lf 855786745484361882) (lf 52232641470487) (lf 16980484301)))) (node (node (node (node (lf 1597573) (lf 131407411994799) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 3391869) (lf 99517413531813) (lf 99517413531813)) (lf 12685058221) (lf 999917878962077846)) (node (node (lf 1695919) (lf 8523833403) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 14227767303) (lf 129204361715875) (lf 129204361715875)) (lf 46734143692867) (lf 68725987057749)) (node (node (lf 118207768879251) (lf 3227925) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282405043) (lf 136349643374616) (lf 12282405043) (lf 12282405043)) (lf 7969930299079227113608) (lf 59930162520133)) (node (node (lf 10537361557) (lf 3408201) (lf 10537361557) (lf 10537361557)) (node (lf 101717107974313) (lf 119860995244116) (lf 101717107974313) (lf 101717107974313)) (lf 941365585509941392) (lf 136904835915945))) (node (node (node (lf 1613957) (lf 1071986469257216176) (lf 1613957) (lf 1613957)) (node (lf 56628540137507) (lf 10200743941) (lf 56628540137507) (lf 56628540137507)) (lf 11732696719070564040734) (lf 66526426865737)) (node (node (lf 3422740499) (lf 8523735135) (lf 3422740499) (lf 3422740499)) (node (lf 15906218155) (lf 16912449543) (lf 15906218155) (lf 15906218155)) (lf 117111747322053) (lf 53332690034775)) (node (node (lf 48930482233367) (lf 3178785) (lf 48930482233367) (lf 48930482233367)) (node (lf 11363446580124630417428) (lf 139649252048936) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 981897982156300482) (lf 1062977070778040516)) (node (node (lf 86441664369572614550798358) (lf 3408215) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16711622825) (lf 14630518874) (lf 16711622825) (lf 16711622825)) (lf 14430134467) (lf 130307900334283))) (node (node (node (lf 7379454313395251101828) (lf 1859763) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486285992611741450374) (lf 14630469637) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371806279240076607646) (lf 136903761928345)) (node (node (lf 46732801122323) (lf 3195139) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 14227767313) (lf 7449600047) (lf 7449600047)) (lf 56630687948871) (lf 140202699579551)) (node (node (lf 119309428007061) (lf 3178801) (lf 119309428007061) (lf 119309428007061)) (node (lf 65424767508503) (lf 116560447045686) (lf 65424767508503) (lf 65424767508503)) (lf 14832771277) (lf 128108608643271)) (node (node (lf 10805829789) (lf 3391845) (lf 10805829789) (lf 10805829789)) (node (lf 105016045559963) (lf 138553766936676) (lf 105016045559963) (lf 105016045559963)) (lf 119311307530437) (lf 15906726117))) (node (node (node (lf 1679517) (lf 8121147449) (lf 1679517) (lf 1679517)) (node (lf 101716705222821) (lf 139271) (lf 101716705222821) (lf 101716705222821)) (lf 1597507) (lf 999920078253867210)) (node (node (lf 6641530511650192507012) (lf 3211529) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702697) (lf 16912449553) (lf 11879702697) (lf 11879702697)) (lf 8486466154191170060422) (lf 6778806339)) (node (node (lf 102814874558611) (lf 3359035) (lf 102814874558611) (lf 102814874558611)) (node (lf 855785096552530070) (lf 126456320278586) (lf 855785096552530070) (lf 855785096552530070)) (lf 16040730831) (lf 57731273498665)) (node (node (lf 12013887651) (lf 3359091) (lf 12013887651) (lf 12013887651)) (lf 68723570860085) (lf 103367511432038939215151126) (lf 9298226494919463764140)))) (node (node (node (node (lf 1335443) (lf 140203773452463) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 3383707) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16980091037) (lf 48934106603593)) (node (node (lf 270353) (lf 8389501021) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 14630469639) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530505183301) (lf 139103053766869)) (node (node (lf 100615985488019) (lf 3227927) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550856883) (lf 100066832859176) (lf 12550856883) (lf 12550856883)) (lf 8560262142083443753096) (lf 13134568226422340206660)) (node (node (lf 12684894365) (lf 3162443) (lf 12684894365) (lf 12684894365)) (node (lf 12416639129) (lf 15705210964) (lf 12416639129) (lf 12416639129)) (lf 5704933443) (lf 15638241449))) (node (node (node (lf 319495) (lf 1007735) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 12080021509) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 17114325179) (lf 53332287234073)) (node (node (lf 10403094675) (lf 140203773386943) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 10200743953) (lf 12684992677) (lf 12684992677)) (lf 7822338331541218279556) (lf 53332690001951)) (node (node (lf 84628054252200188107210760) (lf 3211559) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 99517816152213) (lf 116560312827956) (lf 99517816152213) (lf 99517816152213)) (lf 1679437) (lf 1062977070777794724)) (node (node (lf 14966595743) (lf 3539287) (lf 14966595743) (lf 14966595743)) (node (lf 33539064487963) (lf 136354072559706) (lf 33539064487963) (lf 33539064487963)) (lf 8043744303020015894674) (lf 131407411765419))) (node (node (node (lf 237573) (lf 8121147495) (lf 237573) (lf 237573)) (node (lf 22542605918217) (lf 15301640197) (lf 22542605918217) (lf 22542605918217)) (lf 12819308721) (lf 1117012018828214424)) (node (node (lf 46732801187861) (lf 3260675) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 14630469649) (lf 16040468655) (lf 16040468655)) (lf 113812943986883) (lf 1144036915530023070)) (node (node (lf 7969822186296669536392) (lf 3375413) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 65424633159703) (lf 125356540198966) (lf 65424633159703) (lf 65424633159703)) (lf 15906611405) (lf 128108608413863)) (node (node (lf 1335331) (lf 3539301) (lf 1335331) (lf 1335331)) (node (lf 105015911276715) (lf 138553901154406) (lf 105015911276715) (lf 105015911276715)) (lf 121510330671253) (lf 139104127639781))) (node (node (node (lf 385041) (lf 13872496543862660726840) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 10200743943) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644342851) (lf 990912328639266970)) (node (node (lf 1237015) (lf 3195149) (lf 1237015) (lf 1237015)) (node (lf 1450157) (lf 92369177608216) (lf 1450157) (lf 1450157)) (lf 99135754527527676485877828) (lf 13060754226330580041762)) (node (node (lf 120409073901723) (lf 3178813) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 139650460008506) (lf 1515577) (lf 1515577)) (lf 14966972615) (lf 66527500738633)) (node (node (lf 29139809902627) (lf 3506547) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 122610110882003) (lf 1648386740299874350)))) (node (node (node (node (lf 1089541) (lf 16040927441) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 57349) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1564735) (lf 66526963769431)) (node (node (lf 1319057) (lf 139104127525053) (lf 1319057) (lf 1319057)) (node (lf 7315234859) (lf 15301640199) (lf 7315234859) (lf 7315234859)) (lf 97926681079912863791333380) (lf 139103053717709)) (node (node (lf 6715326495144419672198) (lf 3473689) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550824083) (lf 117659019165736) (lf 12550824083) (lf 12550824083)) (lf 129206509478091) (lf 13134568226422339960868)) (node (node (lf 14832607389) (lf 3342673) (lf 14832607389) (lf 14832607389)) (node (lf 136901614297241) (lf 119861129461846) (lf 136901614297241) (lf 136901614297241)) (lf 5839151123) (lf 16712016073))) (node (node (node (lf 1368199) (lf 1007715) (lf 1368199) (lf 1368199)) (node (lf 100617059377319) (lf 12482723845) (lf 100617059377319) (lf 100617059377319)) (lf 17114325167) (lf 136903762043093)) (node (node (lf 12013723795) (lf 140203706269886) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 12080021521) (lf 1433647) (lf 1433647)) (lf 8412670172896167501956) (lf 69825364418639)) (node (node (lf 101715094462613) (lf 3408169) (lf 101715094462613) (lf 101715094462613)) (node (lf 846777897163571364) (lf 125356405981236) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315529805) (lf 61029942616103)) (node (node (lf 12819095703) (lf 3490139) (lf 12819095703) (lf 12819095703)) (node (lf 32439015923739) (lf 15435874400) (lf 32439015923739) (lf 32439015923739)) (lf 48933972254741) (lf 1071986469458493610))) (node (node (node (lf 9887797121271134814212) (lf 8523800663) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826474012186542088) (lf 1916933) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12685090977) (lf 104576584816600607743361050)) (node (node (lf 117108257235091) (lf 3350935) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 15301640209) (lf 12819226791) (lf 12819226791)) (lf 127007486189767) (lf 6510338081)) (node (node (lf 50031738724379) (lf 3506485) (lf 50031738724379) (lf 50031738724379)) (node (lf 93696104730989123407757334) (lf 138550679928886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5436465223) (lf 1071984270166999238)) (node (node (lf 2886000675) (lf 3457383) (lf 2886000675) (lf 2886000675)) (node (lf 855787295844221098) (lf 17047568510) (lf 855787295844221098) (lf 855787295844221098)) (lf 990909030104334484) (lf 139104127639725))) (node (node (node (lf 1302673) (lf 16711876792) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 12080021511) (lf 1400875) (lf 1400875)) (lf 14161584323) (lf 68725987057755)) (node (node (lf 47830836387863) (lf 3326221) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959857203) (lf 109961363914776) (lf 3959857203) (lf 3959857203)) (lf 99135754527527676485861384) (lf 15369789603)) (node (node (lf 981886983952629915) (lf 3547567) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 31339772715033) (lf 13422559304) (lf 31339772715033) (lf 31339772715033)) (lf 1712209) (lf 15638257893)) (node (node (lf 55528357437477) (lf 3408249) (lf 55528357437477) (lf 55528357437477)) (lf 12685107373) (lf 122610110881943) (lf 16040943791))))))
set_option maxRecDepth 524288 in
private def p2261538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x295c52186f9196b13843b14cb39496296c5138027004a00840028a1f04c625044a188e511ce280c4c98ca7148632c664084fb00fa1354657c90513f6261a653c94b194d327e03e8c9f120532b652184cb09f532ae431859b0d72133c2f54ca9804a008c4ab89fd065228dc6458ca790ee298a652c38d1919328e11b8c9f126d32862f584c10ec61bac4254c9f91a225241414c9d80fa325c4804c9b8b2a171a64cc5a50c7a1832648c2c71921325e4668c82992b295c37c87830ec531460128023065221dc6288958992701f464789009923016451380030506251c647c8cd129e0ba2640c02700423202646c41308d9322e187839306e132263c3887a990f11b42098a66990b104c4514c83929e016451382e8990313ec2af84fe929713843c686430ec62134306428180b2015c001800102ca0a0449589eb129531fe17f83ef065531f617e8379045a0cbc3a48c7b92ae31e650b89d898ef154c0394c7589321c6a639c6ed0e31316e2a48c5a98e3169431f860a98df1ccc39885550fca01ca636c7330e62155425b4c658af23192635c2930f8531a611e878f0ec5319e3fc87c298cb0b8c0484c638e0a0072630c52d0526007260ccc191781317e14683e698bb285c49e4c5b8a96228262cc449088e024262bc6ff10a5315640388b898a7273c628ca1113fd313e082810317fd313658380d5167931061ac8747187b25a4611c9ed13bd308606485c4983330845e28c1918461ecc1458add14aa30f420680730a92228261ecc1918461ecc6208c2198463064148829305162b7454e8a55110e22245e38baf0a5a14ac2928c21003a02440398c3d02f20c7c224819f07c130f66118c1905220a4c56e8a9d14aa221c4448bc7175e14b461c801d185705e43394c2398320a4c54e8a551856308c4288c21175e22345e38c3d086e0f82625c8e513a53126080835a988f08b41ac4c45986626b2621c75f177d30f652a8a9d18320a4c6118c21175e30f44468bc707b622ea61eca55153a30641498c2318422ebc4448bc5185630fa611cc1905220a2c56e8a9d14aa308c61e8bc7110e22345e28baf02ee05e40b88091182a302c03987bb0d3615ec3374c3d98463064148828b15ba2a7452a8c3d178a22245d7817702f205c461c8c1f182a01cc33785570f7530f661588a518462b7452a8193181630ac4514c23987a308c33c8baf111a22e45e34c4191462f1261ecc191856308c33c8baf111230fc5e24c3b8c2618245f44c239856306414882930516308c5d7888d11122f1c5e28c3d187630fe3d688a2987b1ec44514c3b91760f5c4294c2395ba2a7452a867718722f1c4438bc518461a740394c2b98320a441498add153a29541ea8c2b178e100c5e28889175e308433c8c398d961b240484c3791c225641964c358e02214a619c8eb134130be3b4887a982300241018c10985730641ea829305162b7454e8a55110e22345e28baf081a01cc611c69b0cee30862da85b30039306656e8a5518323084426884f07ca308c6158bc7110e22345e28baf081a102c33b8c2d8d3601ca615cc231832308442783e507ce213456e8a9d14aa11242238c1f01221efc6188bc511122ebc364867898473064610884f07ca0f9c56e8a9d14aa308c5e38449088e024428f852b1859308660c8add153a29546108bc71866307c3e18c2f07ca0f8c18e831f18560072617ca9d15ba30845e38c33183e1f0c3de8c1914aa30c46178bc511122ebc2958091088e30941f34c3398422f1c60c8add153a295422483e307ce214418e831f003a30bc3e08c31178a22245d786cb0cf130c62068c0a985f2b7452a852d0a4630b65d78889178a103420580729843306456e8a9d14aa221c4468bc5175e30842968c2307ca309618e831f0039308e4438bc5081a3092610c7c11816103434e83e510a219da60ccadd153a29546108191183205dc0bc8c15184e307c5e38887184a2f146058c22984f1ef43e182bb0a9601ca60ccc2103222b7452a8baf184e222460c4c2195ba2954610817902de2ebc4448bc51853302c4514c2194aa2a7460a8c29063a0f6400e8c21175e30b444681bd117a2f1a610cadd153a29540bb8171182e14b460587c3178a221c6104c2994aa2a7460a8add07be06ec61487bd0f86152c615801d185a05c4295807301220ae416f81f2985b2ebc0be8889032622945e24c2b95ba2a742968529175e02444468447178d30a60dd8add153a29541718091102215d45e38c23110e22345e28baf02e2302a613cbaf11122f146118add14aa064420580730a922ebc44488a11789309656e8a55110e22345e28baf081614940394c2395ba2a7452a87c10f7e1c1c384801d02f205cc5d7888d18432f1c60fc8131022024260ec9031837017c47bc8d111ed30666058bc49197232c0044c178e0e14b43e04c158e0e1c2400e4c138012304602f88cb141223d2607c9fd181b285c4b14c0b8fbe1f740394c098a561b243374c0786220ff41f04c05909e2fc2601c4e10c11300624c8b7e97ff08bc1188bfd801201f44678a0b12052fee481807c97f327bc50b89fc97ef120423e87ba97eb16bc2d8801c97e704543064bf184861d8a5f7c0eb0bb92fb65f68ba10c6a2dea5f6c61f0c462dfa5f4cbe917d62e3430f8b9097d718ac30c8ba097d32e645d4861517852f9e0bd800b00e5) (q (ReplayFast.packedGroup 6 0xc3c1c7837086af01ec519812f025a06a407b835306ae0d541dc8a6319db1e8466d4ceb8b8e33a647389a899cf273c38d4ce58b8e338e4e989ed134d33861978cdf935233764e4895e99b70ebc43e4cd9931e320650889a298a70ea44404741989625721dcca4b14660884013802500460ee441f884110ee314c4ff8a5711c225644d1832f0b8e28dc52387970b4a084c0948a291442007c1d0827904ea0134176863d193212cc26e842f0122182c2ec87370826104436385570d510ee609483b887f70e8410982748777285c50a43b9949628cc1108057144e00940118001143e0ee451f8165124e234448183fb0776296c43b8231193e27fc501807d14ae2384472895913220cbc6408a3714860e841fe842e87f708845138a1f0e821e2c03e823114b50ee65258a33044228a451080250046007c1dc83fb0776296c43b89fd13fe23ac470896f12b20f0c19783e9146e0e8464f8a57042610bc0268278993f1bb4629442f9442007c109833f109e0c541898733094e00721ddc02700420eec5218877140623944c884fb09821d8c37586f918a6295a1fdca330442016402b8a27004a008c50f87410f16296c118807d120223344978977039a21dc4fe89ff11d623844b7895907860cbc46483fa8773292c02c8a270006287c16383b9085e327a629c027004a1c6c629887698a31b14308442f9466314451b83a1058e088402b8a270e82336421788cd125e073443b89ff11c2273c52f8cdb1192299a66dc0250826228c3e287d718e6295a66cca33044228a4510801f14b60eec0268cd585f209ea3a0c74119aa296a66bc4c90e893356013802510ee27fc50188e111ca273c4c88c8114861e7452b8cd38dda1c6a217c059000610ba3a0c3bb0e82290a658c99113da280a217c947050501ee03d87691962040451d842f199732a4531442f8ed208843b98779085e296a65bca21003e0c6c18c801c996301ec3b4822114960a045318c97147632a61cc887c993b1dd46628a42992f08841408a630ed203dc1168a5b1296290c3bd842f94ae1be43b087f914bd0ca6661887c85031dcc65b8a5a80f70a04110812f025a06a407b8025004201ec0808a3b0652298c2178263127e23844ac8c97147e0c5c1cc8370992f322c647ccd1146d262617f832e885f28ec1108057144e000450f82c1131210bc03e890311a2249c641c1651122059a4c4c2211476332c1608c8b146e015c01280230006000450f8989107a218c197823712ae24dc47588d112de249c0b284d5078526261108a3b19960b046458a3700ae289c0008a1f085e01f448188d1124e059417f84d519520f0c4bdc8eb12dd10be2ad8a2914420e641b9843b08720242194c07b025e04b4012802110b232c4160807b020204bc09681a9144e287c64e832910b210bc47589fd10ed10be16081a900b2015c5138001135a32ac0b38c8f12490ca61608003143e08dc64b893480f70a04110812f025a06a407b8057004a00840018001143e0ca451d81091226245448b8919119a234446a88d9124e25ec49d898902ca059c448807b14c6322c51b82ff19a2255c4ac88eb11c225bc49f8263058213546418237078621742174cd185fe333e0128023065d33361cc887e990708846458a3705fe135465488eb1906332e20f839906e5135617381c709a9320e17381c712de0f0c26ac3e9073211b203dca4b004e00940118021000a000c50f8c831076215c52d823700f60b0426a8263127e250c47088e71346264c2e384fb1993291c659ca431923138464c4c83804a0084648822b190632c613183c187822502648ca4b0442009c0128021000a000c50f8a5b046e0eec03d82c114861354131898789f632544a1432994960a04110812f025a06a407b8a27004e00840028a1f06a60d5c1aa822d0452296c6598c9114c6252c5218329107e21044c388e1131e32c24c3c027004a008c4ac89a3139e0cbc2e3871b146e291c52b863f0f020e94440432985ce071c02b8a27004e00940118021000a000450f832900fa240c48288d111aa249c4c3816509aa13ec4c6898f11d623844b7895919920f0a194c2e7038e00940118c81131a263c47588e112de256466583c3065228fc51b83fd074a11b2665c2e7038e00940118cc987d211b4661c3a5065e28da653c78110f5324607b81a9025a04bc110822906ae08b46598a5b14960eec5218c91144e287c64e4c9591ce264a648c357025e04b43a0cc8113220f064728a0310ed0efe3eb88a28777009c0128023194e13844ff8c9911c2291c4d189cf0b8e211438d8c9485030884097812d035203dc0128023058e0a041df83b9078232441dd822d1476330c3b4873d0eea1dcc3a187411486298c6458a370652255c47589ad13de33145258cc90bce212a664c5eb0b26291c663c64910f53316321887a998728ec0d4828107720efc097812d01ee0094011802104c624fc4a088e111ca25645018329146e322c5318cbb90ae21da651c43d14d5159e26785eb0ace1d121ddcc9103520b1c14083c107720efc1dd80590006287c65d8ca2998317ac45a89b1197f280450d4cbb94b60884097812d01ee0094011810106ae292c6598769196e298c4a58a430ef6295c37c87610fe220045358cbb142a23ac4ab8329146e32f61d2887c997722d465cc6df14a532de3b487790efa) (ReplayFast.packedGroup 6 0xee441c883b107a258452d8bf514660e646878a37065e25644af88e111ce24fc4d4825f19361da4523863f11012fd61ce8d1492c31ce442e8a6b1a16345a1dcc05900ae289c0128023004225845198d1f14b607341dc8a6b0d622fd451b82ff065e255c4ac88eb11c2285449f88b504b20b141744bf5877229ac5148a21144e0094010801f143e322c678824b049210ec5fa80910ab613a403e860d0c7e291c64d89a1134623ac4708a15127e22d4162825887730e6421e836f06e6214412583b89a3f28cc0948059144e009401180210e72345c5358a530d62347451b82ff065e255c4ac88eb11c2285449f88b504b21fd41744d1d8732288400f830f191633c416f824f002e078419f8343082203c468dc63f10fd34661c9887e9a2f071c5108399087a0dbc1b9846b06320b4c1274961873a258452d8d1584861e3c1b88cb709ce30124b0c057144e00940118a1f1a1629ac0e686b11a2a28dc17f832f12ae23ac50a88b50fe6258268aca291442289c00f8a1f191633c411f823b08762fd4048855b00fa1fd445a8a1511d6268464d8a4718e218fc2bb860c9937009c0118c9a9a170e740e3843d06e611ac135887c9a13009c01280230042342441c883b107a219452d8d0b1466343c51b832f12b2257c47088e7127e26a412f85c71a271da45238d118c7e21ea685c027004a008c3c78cc9146e0cbc4af88e71352171c523863f075e2202684ccfb146e33b45198d0914b6342c1ac88471092343e1d28d0f0ed221f2687c027004a008c010825f127e23844d189cf0b8e1c6c5238a570c7e1e044404d0b804a00844b188eb127a342a686c0250042342e12f87691979342664e8027004a008c010825f127a24fc47588e112c627644d18359108e21243a485c70982291c31f8d058b4a183264ec769193933ee012802305fa0cbc1ac8ccb981a255a664c3a910f932e63d0887c926b10dc60343579496000c097812d035203dc0008a1f06ae28ec0848913119a24bc65c8a5b004a008c6658a33126a20ec42a8a6b087a33c451b8cc9107a0cba664c027004a008c010895912be2384473893f1352097c2e3877d199133c6187838d06dd24d649a88eb142a288400f83c10ed20a043bc877d0492295c5218bf50df213843af86110fe2200435688b514d5332e1218057144e07341ca88c71947328c1b94cb990ae32e46438a329973071c02b8a27039a0e544638a6b087a328617c846a990f1dcc1e0435786ae28cc42d8057144e000449a88eb12c60d641828165124a233449783c10ed21dcc3bc877d14b6295c52186f909c207343af88011273231c53543c1804a00841e0825e926b28a45108027004a008c010893d1342097c3b487730ef21df452d8a5714861be42708c990ebe291c40288030b8e16540488591149e1b1c3084357838e0d5c17e8305146e28fc1d083fd0bcd1cf620488a286af216c1ac896311d6255c1ab45e785f211b21dcca2914420ee436686cf01210ee65148a210c2213a43ae8091088222fa1abc1c705f2294c03dc02500460cbc51b88c90742321a001c12f025a06a407b807b06ae040449c85e70006210c42088370ed228ec5198221004a008c1dc8a37065e255c47589ad197217ac260874319f6296a2f3ca3b1466088420f8235872a0dca001c0f7035204b4097807b06ae040449c8769147628cc0018a6304670e7443e400381ee01ec1ab8101147628cc00182fb0442332a001c0f7035204b4097807b06ae040449c88590ed228ec5198221035203dc02b8a27004a008c0018001143e0ee451b832f12ae23ac4d689ef142a08cc11a8a5b126a24dc46688d1125e249c0b3859b19421abc0e6423390b206a45148a2100ae000c0008a1f0e7a1cfc425859b0bce293c0b388b5124e29ac468893704660afc61c88b912771fec52f49399476178c5198221038e05740948a2914420094011893b14c60e74645837106e628dc17d8851062e32dc20f8a3f19e20ccc4ac88e1131e341452d8939111e22445358a5f149e112c61c8d078a5a19e2682ccb7004e00843c78c050982136c67ec4fb148533c6514801f07d20fbc533887f10fa228c452846d0f4a155c17980730d42194a49cc057144e009401180030002287c199895711d625bc4d683c3058e08cc49b893911a22354493890502ce32ac03e493b947628cc110885912760bec665c39506e125863fa807c9277009401183b919e228da46cc8e912c10d5e03d8a33044204bc09681a901ee015c0018001143e0d5c3b48cfd1476042448a89190772234446c8a37124e24ec0b2823505fe33e46654cfd86ae292c03d8a33025e04b41a98cfd1a0a298a66ac3af19a934163b48cda9a07200445c4d018d9e33fe404809099fb1da4519822119f2296c1fd8a570eee290c2708cfb8ec61c0452f43fb8ed2009c012802300421be43b187610982138452182f910020fec5358a37065e2564470898f118613e4533857f0fc220d267cc769044228a401380250046007c3b58a5705f2294c1fd8a37065e257c47389a911921b9453385cb0fc2291c45088a3106a1a842a78cf7882a01ca1abc07b14660884097812d035203dc02b80030002287c1ab8a3b0212245448c88d111b2249c49d8165046a0ee451b82ff19e6298c67ac7a1195133ce012802310ae33c643b89ff19df28444ac832e8773))) (q (ReplayFast.packedGroup 6 0x23844ac8cff19de29aa67fc41f084a28fc0128023065e301c51b4cef9452288445e88bb0d9e1b3467f4925804a008c01089250272247448f88e111ca25644a083290ed2344a492c0250046184c4908a371a5633bc49f405980b2015c0008165124a23344bbc97707f134ae3098d2b1a7f21ec66dc02500421da43d28cda92430e9443f44f9804a008c64c887b10fe130427087690f4a1e641d28a5b1466295c51b86ed18f90a06508895880f7000c09480f7004600841a78d3f04420d341a98d430272246c48e891f124223ac47088e511ce28544ac89a31322281427c8a6b1a8a298c52988c914ce28a4012802310ee0cbc1408a3714660e8420982f908ca229403d8441033207526a2cd2306530094011832889f313e439fcc8714c51b863b8887687f721dc14087710eee28cc52d83fb14ad13e61108027004600846928a43198618fc5298a470b961b8436d8d2309fe13e445a873f09821fc43b28a5a998700940118cc310fd34963218d249a8734246968a629a83348c43d434f81ee009c0128023004220ec41e8865069e216c52d8a631a5e04e448e88e112b2268c19785c7146e291c699c3a51a3534be69986130b4a183452984e11a5d34fe001815d1a7e35041bb837f070628cc65c8a62939f28444e74d41804e008c01081391236247447588e112c6268c1ac884905fa0c142e38a37147e291c6a08a63190e24d45354d418c7e34e269fc613026234e469ecd0914c534ee3f480729a730094010887f10f60e941d78769146e28cc17e825f06b234de606893c9a6b27244904d33948e18b45294d318f3e21ea696c6131a593496692887a9a5f18dc5214d2d90f63494695ca431a5318dc5294d258442252c6924d2794122492691c7870f42348c52d4d2594b61e94691c22d1465314e3d28c529a1318e452943578d9a0242096ca0b124d000e07b812d00060d5c0808d08987330e421e84311a4329ac68fc88f147d30e65148a211a3e299c444888b110e293c51f8a6b062e0f9c45e837505b230e268fca291442345451f888f112229ac52f8a4f117622f44098c389a2b0c5c20183e09907015c0008c829a1328ec0e38a531a1210f42188a6b147e231c5318d15118a299a68bc027004a008465b887d10fe291c3b4864904be290c51984fb09962fd452d4d1587320094011887d04d228dc17f832f0ed20094010895911c224fc689c25f1a1f1e845194269873221f400f8413061e322c19f846d03c209a415887930431342651d8025004600846878a630732245c1b78373146e0bec197895911c224fc235887d05ce09ac6844d0f94a624ee4638a6b127622ea686c8c314d5342e209838d08cd342612c8a3299fb0c5c1b74cdb84be28ca65bc0270046253a64ec4fb1466132c1218a5a98c312d4039494f8b26171a48bc30f07260dba481c95d04be10ae472894086af071c0d4815d01ee28a45108057144e007c0008a1f14960d5c4a7841f077a28fc0b2892711a2240c48a8109122e29ac443888d0856299c5278a5f00fa100c2d6855b07c20f8c18f829118c202443638678929f0d5c5258003025a071c0ae80f7145228844a78c1f14d6223c4468a3f149e297c21a84330b5a024461fc6c30a5619e260fca29144210fc22080910d9a297c60f88b8929f20dc48b8a6b111e221c51f8a67180e100c51b83e119f60c5c51d4917922e293c4488889147e299c52f840307c630fc45d49399452007c45288a30d3e1a84372c7ed00e50d5e1ab841f149604bc09681a901ee015c0138025004600840008a1f0dca24e451d8109073233c448a836f146e234417d8851196e0cbc493895912be059c47088e7131e26a464d8a470c7e220430687690982136467e4939883e000c097812d0352057407b805900ae289c0128023004200041a8893914b6336c5358425085628fc0b28c07124a28dc466832f129e2564470893f17ea32745194cdb838e00940118021122e293c5fa8a3319b628dc197895912be2384473893f1352097c64d8d1299b734341d2887f127e18fc4708a471346326a5fac78f19b524e620f815d00b2015c5138025004600840008bf514d610942158a3f02ca2494466894f127228cc6038a37065e2564470893f193b0ba412c442f948610bc52b4bf5838e00940118021122e293c49c8a3317ea28dc197895911c224fc64e825e97eb009401083a510fe327431f825f148e251464d88e9135524e60e383af19411b961ab841f1496000c097812d0352015c5138001143e298c3728a5b17ea042448988cd125e0734507893897eb298c42d8bf514660f043b487790efa295c52186f909c21d7c4008cf394d6321e4638a5297eb298c20f81c7141e29ac21288c3147e299c20182f908d1283e40088ba8dcb298c20f8003025e04b40e388d514661b9451d839519411b96096812f0006298c46a8a3306a21b9246ac857190d1b96531841f038e28a401380250046007c46a8a37065e33cc4af876b11ce295c4d482f914a61b9446484690b96299c20b8415148e1f8403989618d3e228246ac41f11a9245e5148a210b5a1b1433986790c22071446084830a9215c460f853091ab0e840e38ca087732844507435794960d5c5318003025e04b40d480f700ae009401180210002287c6848a3b0212244c48a8917119a234446a892f129e249c482816502ce) (q (ReplayFast.packedGroup 6 0x1bb4673426981ee0ca40808a3b00060ddc0948a53122e10f4535843b061e28a44628a67082609a41a0819503a9000e010802300b203dc19481011476000c1cc8cfd147e0d4409c871d146e0e6467e8a3f05fe21f43b4802500460084197895712b2257c47588e111ce25bc49f898f1352345c6aa822114660dcc131841f09aa0f1238ec329020228ec07b80590e3a0e6443e8769004204a40128cf119160c3c21c8221197228cc12f894311ce264c6564351804a008c48e891f11c223944ac8941132232741a849458b96291a38ecccd147513e642787bc8653016407b8a4b09f230bc52988431082009c01280230e3a18fc52385c7134626a447088e712be0cbc51b83a5130e0ca460f8a3b14d633f468f471d9086330c4ae895f11ca239c4a289a90e3a291a27cca4b01ee13e4617c37710fa30bc51b83851a1d30be1bb887d02521e843c38a331a3a0dfc51d48e386ee21fa27cca4b00b2000c07b84f90c7e294c52388e3083e261e38e89a313522384473895f065228ec1cc8cfd122e323c51f471d9452009c0128023003e172c33d868f14ce229445083e90826105c20a87c5146e01cc19987eb0b8e257452b884511ca274c38e4329930e21f419483a5185d261e49f802500421da46918d1291c7294c31f8a470c86290c01380230042261c47186e70b96268c4d488e111ce263c4af84ff0ed221f41948399074a28ec617c2fd146d238e01280230cf61a3c53388a507d2104c2018a37147e0ccc17f895b078a238c4b94987804e008c0108139123a23844d185cb0cf61a3c53388a507d2104c6a244f99496016407b8027004a008c0108921199a28dc51d82fd190629ac4308c3906aa13e4523832f12b2257c47088e7123a24fc4c789a9027234fc2e58a4314a61b8c61784fe89f3333451d8027004a00842d284f90c1a21fc43d8a4309820ebc3b48a33130e097a641c921146e333451d82fd004e00940118c83148e0cbc4af88e71352326c2e38a4f0b221b143054c83924228dc6668a3b05fa2514472895d198530e66668a3b10c2350469c494590f61da42d2860d0982009c0108941132213ec5218ccd19b6349451d492788f613b248ac2fd065d016667f805891d3102445348d182f20f9a1a7c7e300e504c620988a480b3016469e412f91d2251202cca4b0262184c4908a37199a28ec17e805906aa34ac49f88e112b2330a02cc61301ee04c4097834f1a8634e2002c9cd0e35000e07b815d000a000c0808c391475000e525800314c6294c4638a6b183e33ba001c05903520014641892711a2245450f80010212292c0018cfb108220fc013802500460ddc1bf837b146628dc490887d0c7e190c3b4879b148e290c52b8d0999ca31d267dc8431082009c01180210272247447089591346171c523863f1985016669e800501ee06a4641892711a2292c48a8a1f000204240988059146e33ec421802500460cbc4ac88e1127e34a4521835519b60ef267dc8371a5a33ea1dec61310f5016607b8005149634bc52d8d29148604c430981a91906249c4688915143e0004084815d00b2107c1de8c07147d01666298a33108620dc116835912c623ac49e8d3e800b000c0d480f7000a040451d8cff1a9601645314cd3804e009466949c389661cba02ccd0900b109ae3f3883480b305740118021027224744708959138628dc668826b147e0fa402c8d471a19356e2098d598fc2228a6a9c7e71a75354621e8cf09a9700140808a3b000633fc07b8d4b06ee3544535843d1aa6245c1b988eb146e27641c2887d14661e3c6ac886314b5354607b8003000a040451d8cff1a960ddc6a988eb13b2354451b8385197228ca6a8c85f01ee0c3c6458917087221f46ac8d5114421ce412781e1067e104c53388c514a535663b4822104861e943cd8a5b1486295c2658d578dda1d226a9c377025226346a98a37070a28cc6aacd4f10f9354e4c6830f1916245c68c843910fa1da46a78cad995a35463c38a5a995b28840138021003e1ce4127801703c20cfc1a1841101e219246564d4f8ed2009c0108bf50f4a32b452d4d4d996e291a6a5c021004604e448f88e51282264464e8a3704d624744708959004a0e6467e8a3f076e0cba67ec43119f935261218760993b009c012802119160e4c110887d0ed2336c12f8c9d1485351e18b844507c135161358a3699ff040451d86130c4e3334531455d8e3601ee4e7893e800b000c0d480f700ae000450f807b0692042448a88d1124e0594002855d19fe34261c48cf29a0315e44194cff8046008409c891d11c225646688cf3946e270e678843d19e526663668989902a22e2492c4e10ebd10be3b487710ed610ba2aecd0900090d464c48a3684d70094011802102720ccc140891c80b722ec68088bc800b298c02b81a90002287c03d834902122454468892702ce05944cc8a4b000603dc013802500460d44492837710fe18fc5298a470cfa16542e589a1134626a447588e111ce26e44e1895f000a29ac21e891706de0dcc51b82fb070a0cc443e8a3307d209ac232400580b60014358865b0dd2157428d4c3385be024250acc33142924960138023004204e448e88e112b2268c6688a371a3218fc5298a470cfa172a1a8ca6300f60d2e3098ccc80f7292c001815d0046008451d807b083e0d2c1aa8351124a298c6848139123a) (ReplayFast.packedGroup 6 0x373a6eecc5d13b1376e1f487c51145376620f88ba9ba703246e949d992c627641ac8747083e1fc445d4dd781ca0d126eac06100ca1b146d086a89ba712342ee4dd19b56214a6e7c20118e5373646f89629b671da41bb87a10f260e6455e8ae1158a0804116832b18f61d1a6d8c06500c236c46d986c50d4936ce6d98db115a2028c0508af515ba2ba43e88dc70ed2231c4188aed0ff21e7c3d0879315ca228c5668abd15c20fa420184130dda2b2456082ff1b7a0ddc1c2887f0c8e2ae26e5c2010e3537263da83e69b8f1f4405180a11069371605180a11065370e05180a10f0e20ca657ccaf00f9370606a832e9b7f08b43a349679402259a4eeca0113b936f6100832b0e8231d26ddc7d11031352e31980d51a9621da6dcc7010f7536de3e88ae89b6b028404f837719193296050809f194936ce03280610d5536c6041807f0db201940308da10d5536be4da89c912d536b60a78147018d36ae00b80190e1536a64d78a1113e1369e1168abc9b4b218c2c984cb093217ac62285c29b47121c24085109b43365c5744c6394ea28b43818c629b3f0c3c6cec6f910a5366e419883510021f84572876b15c11c7638e8d86935b219c4d64d998bce27f24d6c1010bdd23ae4d08867020223ac4d685ee9b1f363c1964d97814602843fd87d11061365624c85c29b27164c2e14d9183ce214a6c7c5e712ad36363f888b89b170e645624d89873a0dc26c3c5930b892fe63b5884b17f232ea6c2c2490ec5360e29886789b0314c433b4d7f82022ae26a2c0a1013e219c42f8ac51a8a2bd26bec393061e0cfa6bdc4cb0e9135e620f842508d2100c5644d77871a11b26bac4970e2d35ce24884c309f535c611687489adf165c2cc8c129adb0c4c18a801c9ad71e1c43e4d69826e359e4b18a1712353596321863f159a12645684937801224dc467ca0b119d307660e807c9ac704041ae4d4d8142027c1be8d4c93bf0344196494f81aa253a472c9df05fa0404472896906b9358617f8ac891eb23d402f4d5f886e11a26aec5931aab03542e248cd8eee126438b48cb919a232a6a7c4cb0bd535366a28ac49a97281467485c49a8b10f42354d4381aa0cb26a0c4991a7f1c5c67185c2987f16b461f4d3d8e821c6269dc47d0a8e12f269cc1e106ce0d0a697c5a70ce525866968cf70fce2582696c8a511461a846a94d2b817e047a694c24304f533de20b8cf69a4b15442a6872e9a47201412387609a430e541b64d1f98b614ba68ec8b9117a1104632499389d2264a68bc553096d344e2d784e71a1e1d7c3088805100604740484d0f8036139c3af8763100a0932686c5530979341668288071002024453e8a95154a190c3ba8a8c9a0b2af456a8643159a1dd44008ae499ff018c03280a30fde20d267dcb8b0ef62f42673ccd30fd61fb46734cf98ed200b40178a450eea1dec52e8a5919e71be43994cef99a61fa43f38ce7985a01cc66dc4171149334e45088a3082a30b2668c385008604e2661cbad0c7e2e72659ccb317061dec5934cb38eda1dbc58d4cad8b5a19e43378611017a1a740bd4ca3836606fc2344c2d8d3a30b264ec5750ad220ca64dc43f101222fa64bc8070b1620ca647c43d1179321e20983409907137c3af4c398c823412617c7890ec128ce42c887712b228ca60fc1990aae34ea525c2f908c928fe25387329467186465b4a1f840e26c611c8278934708ec1b8499193da26424c9c8030ebd261e3e2872e92df09241b84959990227fa4a2c2b700e5250637582210ec124ee1d5887c927332042e5491f86ee21f2489ca17141923864708a62921323ac4ec874891c3000451788e114960ec443e887f1212269c47289d306a12426309864d1a99239e3fd88b891c30004517864710fe00041d88a2e91bf285c4e6473f940226c238ecc450bd5179e50b89ac87f70eac43f43c187560d5e323887e86a31da43c38793034f296c6698a56800708843a540018002040451d800314c6321c5358a53087a24ea084c7e90832228a02cc4cb0e89015e37d88528003292c1a883fb14760004535843d19dd000607b80590006298c525835107f628ec1c48057144e008c0108001143e21541ab88e1123a04e40d388c702110d5e0138025004625644d18cd1065e28fc17d884919fa10c42e3839506ea291c519822106ae0f021fdc00314c60e2402c80250046008442d82fd065e255c4ac88eb11c2258c48e89ff027221dc02c800314c6216c3b48a291442321c5358cef083e10fc22083590122088464b83fb1466290c67c84dd14b620543b243518006298c1a88a3b01ee33ca084c109039a244c504892e86af1dcc3be871c86a301640018a63146e0e0c2f38a6b0e7e299c20988a50cf60d4452d8a4b14522884677843f08820d5c68143518826216c013802306a221dc64f89ff14ae238449c89a3128923561d08ca08e7f232452945e780061cfa217c3a10bcd0d461a88a33074210ba38eccb314b5135618883fd067d0d4611688d486530e8417c846284d301f446f89088007016407b8329020228ec0018269146e13541bb835089ab28ec1348a3710860094011832f12b2257c47088e7127e263c4d4839919fa345c51f8221111e328a134c917072633f421e8d2080070ca402c800306ee09a451b8351870a28cc013802510fa353c5fa87690f36263c52d8a5711c2)))) (q (q (ReplayFast.packedGroup 6 0x169431f85da9c7710fc20a841708a602445128d5300e6228471cc54f1061316671c8c59007a00fc6e28a8498b3024462c8e349c732a245a580911c6f113471ac6cf117938061008e011b9d38ce55680909c6306fc3084e2d8dda2f4a712c1910ced388e03d825e9c271abc5e0490194122402700c741065537fe23e85309bef2edc3248b7c9bd300ac0cd8d529b53212c6d485ea997f00ac01785de9233244c65f8adc820f01f4083890713d6246265fccbf15d9372e17f832a9b8f170c671871a9b8b11141ba4db390c637da61ecdf50bd527b661e83589227244c6d088df12261a5c5688e1315c207bc56e861513da2b9433d8af51b661ad43cf8da51599244e4898af115ba23146ff4d2b94262272656c2fd1891318e3cf8de8984b2b8405180a10f2620d460ac7cf15d127b657489ed0f0e371a4f6c78715d21c0446f81ef1226018403286ab0b4e214c4f68cc70e02178c53a808309d6300e3fc875e93db1c0429686791c460f7463349a5940226924e9c3dd10a52746671871692c70c5c42947af940227420f7c8df18062b547008aed1b8a191c2d687af10a629d448981ef0c2201fc6958a2d19591ebe574891311be2b542d68c031c022bb40f78611184a2b9442786eb01ee37143218acd0c8e2ae4309869715a228b453a867b182a1bec08d80bd016a2b8456286791aca1db471288650f5e258c63a81f513a62b0417e80d506f60d6c70385ca93a738045768dc5014602841a188791069258e4e689d3142e27b44b189a70b96170c06a884915820d6c1bb8c86984b020c0328c630e0238b20f7cad51c022bb46e2864314ea020c0f784871c4e13b20f7cc0311be2b542d68913145a29d442981ef0cf2388c1ee8c2515d21f4460b41ef95aa300c7008aed1b8a190c53a8083090607bc2764dc59226237c56a8e0115da16b4304860b00fe29d4041887f10f632243cf84ed07320ec400c811e98072b547008aed11be16b4489807f14ea020c0328af11806182c56e88c515ea22e46f1887f0ff60ec4716811e980738045768ad500c2019431f86aa92db1bb43b78dca8eb318f4601474f92fe25b20f7c8df0b5a244c0408063145a29d4041806509ce1d3c4298c251c4619e429887d10ff21ef40f782948e9f1d3c3ac8dc49c5f12242984e2d803202f46c14e2b91922bc2714c7b907cd389e3808ae89c4b213c46f808100c628b453a841f1c4a2bd42128ac908060f841ef817903e2305414b4e25883e244c45e4e2380fe0184710c0c302f532b657485ad0c22046c18b8319195a14b400e4e1f901622e270ec30f10a5386e24c85ca9adb28b453a8d6d10a538661d684629bef17ac3a28df5984626ca6f4c0a3013a29d404185150a2e12942794dbb918e2bd246fc8df15da386c56e8cbf918e28766d08af491bf386c6fb8a1d122632fc57a887b0ed222e443f88bd15c237d45728de3191a0ebc5628ac1157a219446f4db38146028404080831b8a36ec41a4d8b8ed21e8470c4cbf943a386c56e8c8915ca21746fe8ad90d6222344558d79116a32fc6d94d798142027c20f8d791b1611aa6d9c9d11c3632345608df715c2287405180a115ca1bb46f488a3106a0fa42018ac905fe36cc43f4de9991a2b04050809f0102020c44f87d108da20641d78de9157937f605180a11bf935e6050809f1af1386e03080650d5137de03080651bee1aa270bc7810ec137de70b80a3014237da70ccda70e8d385e57487fb15ea384c70acdfb15d9384e3f08e11814602843c988349c1f16943044cdd8df2084c3c28732935326a466e832c9c1b1f5c5744e0b9b5e0d6a646c0a1013e0e946464e09802e006c2db4e07981a26821aac3550e9536d61ad8c4f06b135361bb8d4d1b6a2b02482c90500f938163bf872e994b0e0c1c48ac5194a2b024cbca09132e146a50ecad900c201943528a1d0d5137f63f88e06943b2b744898e0115da192431f8acd15aa166c3578dfd15ea22347018af510be184c05180a115ca132c2f589b5139228747028e079b6e20c2702caf50146028404f808101061fc440c88b50fa2107c41a887908d5380e6e187f915d138064898dfb1bff37f457a4d9b814602843b48d9a9bfb276445c4dfb918e2b726fcc7f1106137de3f088309beb202c57449c79392271a601c5a5180537ce00c81791b0537c604f809d075619346f64d7f90ce0ddc1d88d7f06b5378e050809f087a0e642354ddd8142027c2364dd5888a22ea489cdf115e2244c6d8caed11922b726a2c7c513b220c2489cdf115e2378c6ea8ad51b6219ec05180a1013e377443f887d0c9a1da455c8d4508d611b43d087870f2622dc21b843d07d22af45728ae110622b24562837f045a1bb43e2888b060a244a6eecde3014602846ee8879106627663fd8ae89227227448989d89be337546d8808300fe1a5c3694ddd9baa2b546ee88671b15377643d876906ee378c1cc83af12420ec43c3879f0f262b1455e8ac115722b945668ae105fa08b402186ed0402377412f4c5d9096097c62e89ee9bab37546f1caf51bc6379c5784def86220f826f6c0eb02b537ae2188ac89bd3028c050887b0ed21e1c418879315ca1f146e78ae09bcf231456e4de5813e027408a839f02b1378e6d8808300fe1a5c36b4de18c7e33326efc41f06b1237e37683770732114456288a3045a0bf43e289d911be) (q (ReplayFast.packedGroup 6 0xa4027404b8052012a026c0290099011604a8044808f0254023404580660112023c033008d02465128090802b0054048401380260242008c0110121007654a801c942f2a4400e4a11950a0072505cab10039282654e801c94032ab400e49fb956a00724fccaa9003927de546801c93eb2a0400e49f394f200724f8caa5003927be550801c93d729f400e49cb951200724e4ca990039270653a801c937f29cc00e4087810e0072042c08500390106020801c807f00fc00e403b80760072018c031003925f6510801c8113022400e403d807a007202fc97d00bd00264be800891b7270446d407d93d601f246ec9eb11b9235e4f588d692a727ac4a948f393d623ca469c9fb11a5243e4fd890e91e327ec4784949941625224a3ca09128d241e5008906937728444f840b3942202ca4dcca11137525c6508897091ff285c47f497f942e26e24bac97f12e9248e4bf8922936b27244df492d939226d2425c9f91095242e4fb884a920f27cc42548ff93de212a47dc9f510951bde4e586f6835f24b40d740b3921602ca03ec90700f9017e47f805e91f323e402f48dd91f6017a004c8dd0011236e46d800891af235c00448d391a60022635c70918d536d64328db498fb219463e4e7790c639da6dec77b1b79362e4328d8a98b31db462c4d13802a344a687c0151a1d159e4318566989f00d46274bff806e2ffa60fc09f183d031606180c49a970e246a54df38b6a37ca68ec0411a39398e4338e6298c719246314d39863234e267fc0a119fd327e42b8c9e9d170ecc7454e69863239a272dc3971cb5373e3b78dce9a471c146914a338c3228ca174c09905d1319e3808c668397025c0e541cd812e073206dc02301b508de01b823689a300e426844d38072134a24fc027093d1276013849c8943009c2504c698e0a31a2022c0210089161604d8584808f008402340d98046036276cc3a509a9395e0518e569bcb191c6f249278082249a68bc02f1a2d34360178d0c89e7010427944eb808213aa277c04109dd13c602084f089db010427644bb805e12ea027c03b009d163e051858e81df00ac07740f1805603c2079c02b01e5012e01d804a809b00ec02641d5813e0752632c04118c9047e01e811e824300f40904125807a0492091c03d0245094601f8250849b00fc1264127807a049a25bc02f096d03d601580f4843f00b410f4253807e094a127c03f049d12f601784bc897300bc25c44bf805e12fa10ec02d043908660168218843700b410d4217805a085a73ec09f1cf93a4e0158e929bff151c6ff4d3b805e34ea76bc79b11013b56103820f052d3b4e31389ac9da30c5c73a4ecf80920562766c52b0cdd32e62018c1f08d925464a88437173a32e41d78e8717313b2e3e88b969973254421b8b9d1722231c65c8b989d931f444514ec783a611b2762c57b0ada20ca761c82d0ade20d2760c3af1cf53afe0db88bc9d7b129c6794ebb8092056a4adca0112b53ae60c684669d6f1ad474d4d41837a0f824a8cd4117323a1c4a84eb58b362e3260fc8a3183e2292759c7d30faa01ca758c28b07bd3abe274857c9203240403e495197222e746a08b9915a223245cd82f90806119423483ad1cfa25441f188bb063a0b743fd88a31d5b0abc14b4eab8d5a22f2754c5530e690b3e16782cd06b13a9e06883f7065923f602f89c111f93a9635d859b0bd53a8e42287169d3319fc5c74d4195a229241d78e9917363504750cb9d1d3f23145c84d41875e2a4445d88bd0af60be46a08e9d836e11aa74dc2fd10ce04041bd835d1b5e17ca74cc403114622942328467056a155c0cc80729d0b1bb45c948cf919e00224a8ce8508d123de02f88f712a113e627c83de9d2f100c4514e958f4a21f2745c7a51d153a4e05b818f01e53a4602481509d1f07ac0f483de9d1b04045804e8b8c9e2202744c2ab07bd3a1e4638b90845f219411786f50e8d3a1673e83e09d070a4c1ef4e818d8a230273fc5ad10a539f60d8818d03a939de73b87449cf71e6c43e48838f4a190c4414e798b362e3a73bc8450be13746258872e8fcb0f9c1ef8191184d0d3e3f2834e818b03146e849859412261273ac24306d939ce1828425078939c6738886110ce2eb2738cb5110be2d82737cb4b10ce2d9a736c85910b62d42735cbd910be2e92734c24906e9399e2d38697114a34bc732c66f0576064462d80729b0b1c146c24e63820218942f84e618d421a7c0394e5f8c2a364a72ec343067e066c0784e5b887604441b74c6d98da396601787329caf15442c74d418ff62024574809098b31bb46a0405b98b2016c540841311461f445544e558f42332202dce4d1b42395402d4d3f8b2a18a469f4e55887e39524f8c9f1109539566d08e4d08820242729c2090e6131061168c40986700fc6194e519012393e22388ba9c9b1b3462a4e4789322e12720c2ef101220ca62cce3b18b2228c3e88da11c96391c45e8c5508823902725c8091c9310fc45d4e478d9e1b347204e45805600bc2ee4e438c5216546ca4e3b8c8634c262ccced1c76202440387fb1b4231643678e4195520242682c7930e6d31666d088071012316440083e90bc622f46478451088221fc43e80911a0a18fc3c98aa5151a2a1453e8a9115421bb41bc8dbc98b30bec17f82fd18b138ee6d088b911761b343678e3a9c7f0bfc17e8b4a9c7b) (ReplayFast.packedGroup 6 0x4d27ffc4b30bb13ff66e5898503ee304a7fdc59f015a17ba7fcc0d706613fde2d686471f153fd62cc80cf0b893fce61188fa9fe31bb46de4fef8cf60fa44524fed914a228c3f68c2c9fd7126427d4fe98f1224927f3c6b51f513f1e3ca882c8dc7257c69a8ce912ba264462580d50c5a010c24c8fc719a21b8c27f4fe58df23da42738c6c9fc707a414a4fe1808a097a7ddcfbb1816334a7dfc64f1f7d3f7e2c98bac9fbb26a46c342579376263c4ed84fd04ae1d227edc8ff139a1c627ecc6471ebd3f5e18c831b13f53f5608a8fd09fa716b47e782490c221b0c7d04fd18c8a13843064fcf849213a47d04fcd95da29947dd8cd318162f6a7e5c3bf14c2339c0f788a49f93025404c82629f8f12643bd85c3108a31d27e2c2c5059a096a7e1c477137537965628ab91bca2b527e0ca3d146229143278ccc9f63190c7ab4e0d9f5e3ec47068ae09f633eec6738fb09f730ec41cc8afa9c37228c4508fb9082a19ec4af8c2d19d2002c006800f149a28f41cc887f0c26191c3218a3113ee035470d4fbf8f3221ea7dec64714613eee34e8cda9f73228c45083e9082a244c1968c2d1f6f03547daca4d06ae28c27d9cb0917460d5e1d883569f63302c5e54faf94b21f5c5304fad8c9e3d5a7d5c79310f93ea62c985ee9f4f164c4834fa585fe0fb406b832c9f4706dc2344fa1802a004401f4f9d8df21f3c7ce4f9f8df23e763bf87309ccf080438f4e65914a228473286729c4b1a5c45288a10576169c65f8e671c4a1f5c3f580730322066c33b85df1f3715cc6ff4e258d2e229445082bb0b4e32fc7338e25033601cc62d8677016e3bfa712c2bb0b4e1a5c65f85db0bbe19242aa84b900e611f47124f99877e2f7a7cbc7d717bd3e561c3898585fe26122dec32f108a16f438d41fd83ee07f46b74f938e820cba7c8c499134a170a670c0d519c2279a6aac5970b32232a0aac11502a9279e3168d548f9b168c469405f8f9a017c4f34f8f95c62a8c60e4f8d8402374e4e782810e36374c1974f8b822a182a7c4c5a113753e1e115822717f93e16399872f0572085a7c1c7e110553496692858e9f0304541b7498587d607f41954981930a260268fc7d71a3e39844504d1f8fda1bec45182b7055a1cd43de87c1095a15d468f4f7f8df61f5c45088a30e5e154c7bec19f0d493dee126801b03c231b27bccf791722185c5bf4f798c2a18745bc4f77899636ca7bac7930e613dce1d888849ee30de46234f6f884a0d6a7b6c57909d53dae5c28a45159a3d127b4c6f90f021d7a7b3c5a9095a122a7b2ca6515da3d145ed4f638ed21c627b0c64d1ebf0e7c43f4f5d82c6304a7adc64d1e9d3d665368af51e8a2f7a7abc78d10f53d167a286a10d3e302c67b88a29e9b26e432e8f4d0cb53d565de8ba30d5e2ec256ccad9002a004400989c89ea7127c0048982932f265c4c04f5185fe26ea7a7c3b110fd3d362f585ef1e7e06a44dd81650602234c4944f4b873e21f27a4c99b0a353cfe37686f11e7d3d1e447889117753d1645088a5082e302a7a1c319049d3d0662d848b0aaa154c450498b8de21bbc37680390b86361c24c80cf13153cfe01c85611317134c004898a9e7b1a3424d85c29e772cec3578b389e732e445c786af17193cde79b8381070e2cc279bcb1506fa2c5a79ac88f111a2da2799cf331e6a2ebc35d8ba09e6b1ac435a8b9e9e672f1c5d686af17753cc61828358850b0a143df4f2f8bba11ec3064f2d978619fc5db4f2b8d9a1b3c00a4f298ada15dc28a4f279e12121c30647e585261f92792c0ed08220d02791c1010be53c867908b1707162bea790c38307022bda78fcbd10ef22cba78ec1b703a93c6e1a78073096a1cd278cc2dd05c207ca78bc2470ecd3c5675987ba9e27023c2b98f118f862a0414a4f0f8f121d7a786c88b16e13c2e2bb857309153c26020803d0c193c1e31289ac9e0b15cc29a4f0391122ed2780cbc10cfe2ed277fc1bd02f539660168e589dfb2f445978bd916c21bb44328d709df7022c36c4ef9805a00ac1a146d58e120c4c42946d18daa02343684ef78112021436c4ef59116221c5bb4ef38b521c1c4294ef183820482777c841108617bc776cdaf06b9344e252850e956b344c55a4eeb8382049a774c7030ebd3b9e189885303ce0cfa772c341068e0c4c10c404f813a013a771c00b001a0c82770cb57153a2cc2689cd131742189c5834edf9db63b7635485d89db717740ce85d89c030c542d588529b4b046c1b74d159112222c5b44d138c3e18e45814d0f9412187c00e4c9f939219fc5044a99802e0c5454c4ab597862ea43108b0e95632cf459c861f16892ab6037817a955300b40158346954b010401f8766954326ec3a485e98bd20d7253ec1e314f92a761008c7e9533039454ac34306820adc10c4a9189721762546c52d09152a263248a858f322202540c7bb055e1f0a53ec2ab042d29e60ff8c7294eb1dbc7004a738e06344a534c7031a1d294630b8da4944b1dac64f401d949a007250bca49142d284651e8a10941729a45054a0994aa2822500ca65140127ee53689fa93f329844fc49f7948a27da4faca3913e927ce51889f293e329744f849ef94b227ba4f5ca3513d5272e52089ca939329444e44a2188623452048ca2d0121270651689c0937f28ac4df403b805200ea018ca23006125f600f897c809f))) (q (ReplayFast.packedGroup 6 0xd7411689ea8007184c52287db1366308c265886321b621f41b987690005436e52284cb0c26213c007800d00160e7443c89eb1cb233e452c86ed1b654316007800b001a2f9c5058f911a9e22ec2bd8091102629826a7ca4d04ae002c006800f17ce282c7c88a5521a60bec034841f0386436c04886d308961a5c51e8ee321a229248628d4f0c2a27cc1bb90caa1b722dc427800d1e26298286bc7fb14c14356048881114c1434e35686b514da3e4645e8437087a3b8c8688f90a04f10dc45e4be794aa095c033806b11262f9c3544d8d9d3628f25f3cbe71b193f063a480ff1f0d2f9e5f386c90d9632fe725809097cf2144007806b1172239c45e8809100e14c404881bb0cf1095e52a8a4d10a2003c006800b197e29245f38a0b04ae3f048058a589f830034005800f061e27d434786150b2632a43b487a113d608043cf8a450932371c3768d818f0e29721e5c00f001a002c3c387a10f3e27c44f58ff114890b5e24d84931825095e5268a3d10ce214465f8a49001600340078be714162954347861505ae0fa41e58a39074a21f43cf8a4504ae284c6c08d8d918a29b212bc2fb0b261a3c1888a4111161e7c52287690c2a213c017800f001a002c016889d0f8a1cd472a878714b227ac4f8849909961bb45288dc70dba095a6c0c76910ce164c007800d0016269439f89dd0b86126452c87810f3627c44f584cb0fb608b43568d8d0e950f2e52a8851197e2924005800d001e2f9c50582d7147a1a3c526832306420f4c1e588c514da22f46c086ad07623c444f94d81947a214465f8a4914aa29340158029001e01ac00588bd11761ab4775857b1e2228c40a881d101221b4c4098d8085af28f43478a4d005600a4007800d00163e444fa8321118a29b421b88bd11761ab4775857b1e2228c41d8815108ca074416b80909f230e945544f118c2a164c4d68c4513cd2f9e8698851197e32a46668be70f3e194a5f3c8a10f8a33341cc90d514da0c5c520888f10a232fc524800d0016003c1a48a55149a1ad430a8593109e28b4034806700d604a43278fc121ae2f9c86d8673139219f47c88faf18b23c444fc8a5d09d6024440790269e23023c007800d001631644fc8a5d101a3c427c8c00b001e00344e4806b0a3214cc32d87d7137a3e4452c50db90a21b4436c90d98ae619da86bc02b005207440888150a1ab2284869843d1952206c45d50d3914a4346006800b0826100c19050cf90a218fc72250cd9dc6104c55450cb945a003c006800b10ce04041ad896b125a26b47d4859b142e38944e450c991ce2982863ca5d10162982862c3ab0826353e55488a5122630b23edc8631a9d1f663ed87d900e5430e11686f306ba040c46950c181d60d0285fc8630be242f66fa8748a17712142b584f2a17313342678bfc8833106420d807298ef228c4508419083631da4a2c8a311421cc40cf8944a16f26ec4ed8748a16b1d3c42550b39c4a1a5c45288a1081610342aa8072a163165433e89e6a0a3164c30d9050a15f164c30d80d51352171a856c47b09e542ae30d8d5c986f30dc4b250a987c20ab41f350a78bba2e72756cdef07ca0b6c756507d8dd6213483e87168f5f1ebc4ad8719214b211c19550a387260e4455a50a1983222445b55061893216548308716a13f222c60c8b6aa13b2b740098011141130460fd8c1098071c04601509b8de20c044dd509987260db284bc3ef0d0a337e1968cdf0b8942561d184d4a12706e408f50918e061c144fc42cb86b60b2c1ae508f8b3a130c2f8508d84860e7413c508b81960c0c1964c618bb617740cf8c60a11301242894f11909e3c42843c013002a00f2842c7f90ec1420e0fa8c7ea1030bdc10b507f8c1a15dc493507d891a176283dc39916b541e625a8e04a0ef026c04a84ff159541d617b8468a0e7165432e50718e32150438d506f85ee20c2836c6191f512386011802111c2333c8008a2e82ab0e5c0aa506b99d2242a834c6f31375419e280847b097141961f48dcaa0c7337c2e35061989623ea82fc033006e2a7c82ec20104bd1b963f586e4a0b73f241008adea0b31bec3eb802d005e1cd282bc039006a17c282ac8ed00893fe6131825f05820ba21f6c2ff07da3fe237bc0090ded408637c9020a0a71a0c2e1505181aa171a827c61d099641363a288450bd5412e16282cd04c141261168f30a08f1bd41138746a08b11f4821c547097123c647888f8a08321342ef42c38586098281fc5470ced40f639887350f3212da6a1c3851a8540ee2ce85eaa073164c2f550378c923ffa81ace3d204a34ba0e5c1cb0cdd40ce3e7872ea0631cd4817ca7d0f8140a62da831b10a51a063409028a05b0c64815c70910a540a60af865c9267010c27d41cb837a19da03ec1cb00fa24ca813c24b0ecd40960c780b701dd408e0c785de981f303c79850218f06249280fc7d7114d407626084fca03707dc19749df85fe0fb44ef44278852109c5fd50198b02131c27e50178f9229e27b7c3051edd40562a2858ea0272b040088015002627d274cc61f1759158e3478e988353158c23c8bfc815b06a40568166a0231bb43b7871a85930b24141500f802627aa806c01314010a760ed829d0505029e053859f0bdd402e3c98ca8a013032471e4001804600840008134a00f2a3c7ad8a76a00b12cc39b5003822a055a800c95f1a6a) (q (ReplayFast.packedGroup 6 0xa443de40038006433453690d7001e003400588b911761ab40e1841f06c23b8c21f8a3d074602444f986cd219e2932554c7f91fd1095e64089bb0e1e170a001c00d001e002c12b800314d9095e55482571dc710dc21e8ee2a1ab10f450750cd801e003400580038006432650088c714a9386e014802d219937e60e181bd07c52aa66fc8a6d001e0034005800314022aa420988c3141537e66fc90c9197f1b343678cbe9bf343245268df9061e28f4554802b0052002c3568eeb1c36433c518815108aa434e45d90d190124352867c00f001a002c0018a0110b60bec428802f005604041c1835b12d624b4769906d0b36285c4e485df0d2e282c72cc8c914a9386e3568a4d001e003400580031402216c17d802b00521b2c0db8d0f139205442cd89f3135a04041c18e0a9bf30c3c51e83111482107c2128a6d04af435c45d40038006095c51c8311061e290451e8df9083e109453688bb117a202440386cf012137e670d825714720c3c51e83111482000c8678a49001e0034005887d10fe38ec72a87690f261e1c3098647148a27ac52c89f113e60dfc6fc4e1b84ae0e9451c4df98086126448fc6ed045a2194798896512d2273c215899118461c5c13084ff0e8e1f1444dc2e70afe37e2371c6ef0de2232a1e5c2010dc60cba12bc00304ae21ec007800b001a191c4f9887d219e29244278e5914b2184c321837701aa0f2c5058a450932247c44d83af1469226e52282fb040233e483142578016003400783cb1416000c867884f00d600b444d825683fb28ac511801f065e3e940fe489b8006178c7da90df1136291400190cf1492178c7da863101aa12643b4800b001a003c1e58a0b05f628b4033806b123e418c1008a350f1e27c437687170f8a228445186a521a20d2470d5063893231d4197884520c53ef6007800d00161e1c3d089f112da27aa7dbc8a30fa229827c9cfbd10fd247e17d89d513ae33a446c832d1fde172a44dc00b001a003c1e58a0b0006190c3cc87a50f1a21fc52c89eb13e2080444d89d71b9e1f14451839921a1226e1bb8003219e29242f182fb11350f2e007800d0016247c1e590dc913723647db832e8797000c8678a4921ce296424c90e521c2247c3b485e305f6003c006800b10fe0f2c7da83af01aa18c44f590d30402226c7c9871e8797000c8678a4921ce2964870891f05f60f2a873c793123d4396870891f0006433c52482fb001e003400586130c86191c52289f314aa035434790d30f262962871c8bb0d9e1b3421f8090a1a712642e589ab11b20cbc10090d2a1c343844715003805600a480150e1923e000c007800d0016191c4f990df870a434e3d08a34923f247c0018cc5109e396452c8003219e2924522849921a625744af8c4b19d2437c8708a3521ca220430990e2a1cb000c8678a49001e003400583b313e618c4871c5cb0d1e2952870c84f1cb2296400190cf1492291424c800f001a002c12a820119f2399c808871b0f8a297442289f90b8e1fe430987bd0ec2220416c83630499437e00190cf21be2922869c003219e292486990df81aa28c486dc6471ee5434e4278e5914b20bec014802d065e080451a83af219b0be413e5001a0020cba6c7c793079629626c6c5930c3603546c789ac97cf219c6244257a19a2962001cd8d10fe36345268a55001600340078be71416095c33d80031492434c427887d21b61e7c52c8d811489000e3098d8d000629b45268a55001600340078be71416434c12b867b0d2e19244e48a45111a166c6b589f109961f6c4d789b90cb6146443e884f001e003400587690f2629643768db30fe227e4862c7d10f753636526800314da217c52a800b001a003c5f38a0b21a6095c17d8851109e437c34b8e450c9219344e4861310f229144f9888d0b3639641d28a5913ea43844d789b713761d3c3768a5d13f2431426084eb101a1d8411083631b19431643c837705f6213c3b190c50442358c51e50e18c26003c006800b135a1f6c2f58a1114ba130486250df94aa29242c9837721a619ec17d884f001e003400583b113e6437c43c8e5914b243841d289f5064233841ce820113d54386007800d00160c4418b89f51e2228f286fca551492434c427800f001a002c43d90db14b2360486ec79f13ed36065288d80a1b7003c035802d219b1c347d7903c9f2312641008dc68007293452a800b001a003c5f38a0b21a6095c33d800306220c5c4fa8a3d219a3e445248f11076228c27c8d0cd06ee29340018317147a219c12b800b001a003c5f38a0b1f22295486982fb10a2213c34b8e450c9219344e4861310f229144f9859b1cb204044d68a59136e1d3c1ae835b0442107c45d87f10af613ac3b189f109961bb43b68db2a19b29340018317147a219c12b800b001a003c5f38a0b1f220c444fa8a5521a60bec43e887f0ed2184c6b589f1219a1a5c324864d139229144f9859b09961f6c1bd81011d3626dc116874f146a0d6c73d841f14b222ec37687f11b654336033806b0d4a1b2436586670122111c45d840305ba0f8a6a7c80b1175000e6a788bb1002000a862c84f06c621e43b14003801600340078be71416353c45d87f1149a095c7c88a5521a60bec428806700d627c443190c50d9607044e486a50b36391432486130c9a29144f987db136e1d3c0018a3d1dc6433408083770752) (ReplayFast.packedGroup 6 0x340058a0b08063eda261c90b109626ec67488d913fe171c197871310ed0fe6017802b0d2e0fae2d385de8777197420f815d07c101761fc88dd12f1007e034801f00b90a0e2a1871e83fb130c5fe405d94da002c006800f2191007e005800d001e08bc5058a4100d229b451e90eb13ea295402e828306f607f400e801f142e0a7631f81a98b4a391200fc37b0d62223c212830510c228ac511801f0cfa16544f38ce113420eec606897f11fe22d41ad865b03ba0b3c07e80f903510a0e0348a6d00160034007822f1416295402e865900ce01ac5188fb5076200a4327864d148a2924352867d10fa0a74450405d947a01a4536800b001a003c1178a0b14aa43ac4fa8a41111e0c144308a2d139238945248e5900ba0dec1bc8a311f6a28d435a859317ea3a2c4f88a45099636a476086ed14b10176005800d001e08bc5058a3d00d229b452a8a2d1392389452490eb13ea2904182828300ba03545188fb50762193c52282c707d2363c43e43c98dda36a2163c8a5114619ec43e829d8d6a36047d74283801a002c007822f141643ac4fa8a2d1c4a292451e806914da29545208305000600a44f981fd003a16b443d88531b1e32243c983e91d921c2a0feca41084a0c1435a90ca805300ac014800b07620d5c0ad81df82ae0744093405d94aa3964006800b001e43ac4fa89c9060a29b402e8a311f6a193c2c98a4503be259464082810b8a3fbc19641df8b2629b452a86b507623964006800b001e43ac4fa888f084a0c144308029005a0d6c1ac80f7044243bc0ef83e908c20cb4139895713d60eec2f388ff045a22d42f586eb14ba1fc42608d8f0ebd077e2c986b51cb22294451867b1b0e26842f388ff0fb617ac3758e0d14ba13046c0876280bb3964006800b001e43ac4fa89c9111e109418288610006017419683e9114a19ec0ef89e71342303447f835b0dd6040473f801c83bf0c1419683eb065e3e94007800d0016164c00e8643148a077c4b28c810b96125424c81fd14b23b0451a41df8b32165c1828a2b1446007c1ad835903b2355446b88db11ea24ac4a68495015a172c4d0897b07920b1c14e405d9cb20034005800f1392223c212830510c2000c4ab895f181a25ec674835b06b2040407c801d0c8616b452288530dd623fc02e83e9114a19ec2e584991f96296202ec597111e288c00f83c50786077c16388d711b624ac4a680ad00ba0a0a2dbc281153908be034815394da231452a4069947a000c034802b001e0034005802d045e425c0a98a0b0b6e10dc21f8441052a02442e68a39193f0d0c22883448b9b002c007800d0d9227243668a4d0b36219c64f85731482222c18283ef13f23c4c3df86eb0f8a241c69545b7845e22ea22cc74f06b9054e11788bb212e002c11790e31dd628f40a990e714ca003400790eb13ea0dec51890ef21d228d45fa8377005200b421f825308b609ca0a9ca3d045e425c8718a4d10ce002c77586ad001e003487589f505fa433c50090c70b2222ec20f843f0882024436485b71a1e054c4f981011c1626b20a9c02b0052438445285cd02ae11640a950e1805600a422a845102a1433e006800b001e43ac4fa82fd21c62934356806700d622ec20f8437087e110404886c914aa432c5188f5b21de1a9422a88a4a197188486550c7947a425c1178dd9001a002c00790eb13ea216c17e86ad0006214c45d86eb086e10fc2208a4101221b342bb86c9149a272468788910b36212c4dd8da90e9e27fc1ac887704421da43a1876514b9425e11788b8a09f165484b4e598c2a18b47da4e35820a17ba117ca3d21a243841178a39001e003400590cf14022954007800d001643ac4648a0a845f003c006800b21a211041178e35003908be007800d001628f486890e1219e28040458029005a08bc3b4880113e2094c3b98a3505f209da117c00d001e002c8678a010bc60df417e885b0882019c035822f209e396416586a49cb30034007800b0bc6343c43b89fd011a000c72c8a0b114222942018a41218e43c44e4889111fe1bac42950f18d9619ba863c00f00d61eac298504f8882003c0058c4f8b6e0b2e36588bc845f003c006800b219e280442d837d0bc6343c43b89fd0bce29540d187f1005600a416585a713921abc76985ef146203dc0e8822f02a50b2e3f88e45045f431c007800d0016280442d837d0bc6343c43b89fd0bce280c6118a551456007c11782cb1462192c522904f09961acc2f887450e961bcc62742cb940a34d44fe85e7181a0034007800b1402178c6878a5506fa0bf442d8a2b1446007c0948101135a1954165835d0be21acc27a822d2172240406588ed008e04d2867c441001e003400588bd0d5a1b3c0e081b714aa293487789f30c4226b44d989b718461d3c08088670fe200a4007800d001600b487289f505fa0dec1ae822121e228d45fa8ec1075e09e44f88a590ed21e94867874509962912878c22d218d43be01580290762054284bc0d5212d4396001802b005a4392870d0d121c243b622088bca1c3003c006800b0d961b3c87050eb800600ac01684130689439e001837706fa439a874c00306ee0de4873cef9147143961d28342a1c327242cd8a4ca1bf0ff41ef50dd8c32361a0c5c18b0312361a86bc6450c15433e007800d00161bb44fc880b14b9433640b80909dc708fc21c837286c3))))) (q (q (q (ReplayFast.packedGroup 6 0x3f3a759c0031f4139860018fd29cbb000c78d4d1f8006347a3f2c0030fc9021e00180869c8b000c77b4d9b80063c52042c003010900f6001803c8113000c044403f800600fa6c7c0031e1101060018040954b000c5524d5d80063c9a60fc003183d32e60018cb89aa7000c730434f80060d3a696c0031d6533e60018e5c99ef000c6964cef8006354a4b0c00312c1339e0018ce699cb000c67b4cbf800633ba616c003185931be0018c6e80e7000c0394c278006309a605c003181530c60018c30989f21646cd88769823067c0c983e297f7000c4e0896094f3155425c4a6d8a8e14ba532c2ab052929664dd89ff10ed29562098199114929260ca8468948b06640ea4a31882628c251ec19302f928c645187d113f1236e380876687f30d041a283a904310a7624d8493182107fe3768153012206a40ff409198e629e404841ff9f0e2fec12d82a5183506a61158fc50e8d054e0ff809183f2304a00fc39508623b42007c003007e00f417d82fd05fe28446e289ca801b10f411a400b820204ca001c00d0016003c0018a6d2192054c00f802d8f3e32a2001c01f21aa007c14e85e30006003c006800b14aa00b45008091072e0e54647843d1de222ec1ba8809049d00b60d4801f02a60a742f1802d0006003c006800b0f3e1fec868887b0e1611343248c4f10a506a6526801e82a7002c007800d02a628c450b83f91392291414e81a9005a296400f90eb13ea236c1bb8399072e0e5450089f313d621643bb88770402010c50189fd0856179c12f822114aa0a7442c81a9003e000c4638e0b14da03dc21e837491b7002c007800d1462285c46d8cf91491236e006800b001e292414e85e3003e000c00688db10fa3574722836f0f0e34f2518ca45005a2964007800d001628c45008777053a216424c859302a606a400f8a6506ee21dc4ff8c810b8e43ac1cb8a3d13e92996007800d001628c4524ca0101222952520c9590b8d02464638090946300b452c8499053a164c0d4801f001e003400590e513ea29045188f4b0ed229547de8787139a27544f885e7192a132c3ed86dd09ed02460488a6c94830034005800f21ca27d40168a59053a164c0d480d5148227ac1c28ce4948333d400f43bb81aa33920a9c00b001a003c505815314aa007c21e800b001a003c5058003119229941cc88db06da0eec1b7429d803e003c006800b003a295414e8a0b119223145328a6d073210f46c790d2853b002c007800d003a295400f829d1402231c5368cbf191d0a76006800b001e43ac4fa801d0352007c14e8399149238ec6548fb511b62914520838513d5363e00f8003087604741b74a398f4222120d4c01f001e00340058613035228c451c801d072e400a51cc00f001a002c51c8a010bc6343a51cc1a91462184c7af801e835306a451c8a488353184c0d48613001e00340058d0f1b1e29927c9c701101e0d8277cc83f0e313bae0dc812099cb1dec24c8ce512f1396627686109c37010c70d43f787ee034419943bb917622f40e083ba8123007c001843d191e02440e0836e8123007c001843d191e0db445d82e1012138962cd8e249c8b0034005812101161e1c1274d5d803e000c005836d06e210ec0904a4194aa00b452c800d0016003c6ae89f50932236c4f582011c8a39644ea89d719d223642e1867b0d1e282c52088a49cb300b452c84991f7925e61008979108e31d2722c02d14b21dec006800b001e35744fa88490b260f2c7c9801c9c4b1aec2f74e1b898a13ea706c8111171382e2cd86af0bdd363e666801e99f33d8400f43bb801a0eec67c40918af602426c0c4990d1e364a6b3c85f1fcd35760018ef894c31e3c8464a5d8b2617c2515c66f0af61eea4d4c6c9118100be1cb811519f900b6017802d1352003c006800b1aba28045158a0b14ba007c4618a6d087a29826aed00b003d34f616f824e99f30b841274a61803e000c00688bb117a434440481c1049e0dd2520c3e90806372c5204a5d803e0e543cb8e1a949b10f445d4a3d81aa27ca515d05914c126a63bf8cf28abf157c2c248cd8932233442285c691d7186c4d648818f2621ea2a1c5950d0a1712263c29107cd0eee40a90cc858f0a443e1422f8d7e131c2f5406b883e22f2034c78f1101019e3578ed28057035430d89a91ab900a62ca861b1aba1aec475401f803e002c006800f045e282c201854314ca229433d8e97005a3b644fa806914da28f4017802b14aa0b1c01489f300ce17742d28a4d0c420eea033c37b14aa19ec3e282fd0006019c007800d00d6002c52486a501aa28ac00e85ad10fe21ec42983af0ed21c8437589eb14b227461008d3d065d0b1e52a8403114a19ec74b800d0016003c0168ed913ea0bf4001806700d6184c163801d1f6a18fc321837b14921a9452280d50b5a214c4e8887d075e27ac67c8faf079703541e549d18dd61f143b4872114b212644e885ca858f184c20188a50cf60034005800f005a3b644fa83bb14620ec4326864f14920b1c52243bb8d6a0bf44308003001e0034005837b020228ac50b83f9139222342cd85ef135e26dc3a7835b13720eea51cc62d14a928d609a8d6706b928b611684cb1d3528ae35a8f1094471e7c442497984021dec83148db8f42386a389c24d0ec1173605481648a8701a453688c30a85165e430842d01fa0d6a2a1c01f001e) (q (ReplayFast.packedGroup 6 0x2bc456e808100fe020c64680612026080455e87a118c501864e08ae50dda2874578806315ea351464687690e2e12345748cff15ba357c63187fb158201fc0308083122642cc45c8e010da63bfc2d38d6d0ced357e1fe8d5e9adb2b042d3852d1ad935863fd8d37886e22ea67fc06315ea368467f4a1d80c6287267fcad113822b94376806315ea2bc46d88d45191a1da43cf90d30e2d32360318af50e1a028c05088330ff633fa631c8c915d92b2600b8ac8985f020403f80831bc6104c562837b20252b260f08cf895233a8c2e14a71872621f2514c8bb083e0d7a4f6c2fd06b927060318af51b6e2bb456e8ae91b2e38aa049ca71012628a407e80f917f919c64008c2e80c7018c70a40b98bc2176c2d484b8813f0d7469b825e80c7380c6318acd13da2b44489870d1582019457286ed0eda2a445748063003216ac25c85df0172214a031cae510ba37f456a8add0d6a2b3430e84cb010201fc0418065013e404c031859110a2169c2d48f451b6644044e0852f125a1fc44858c6b1ac1027e56e8c8d220d018e3268dfd00fe0484572885d15aa2b7435a8acd0c3a132c55c88ab01061b6448980a1013e0204031806100ca404c07785df0972006c23e821d1b4e0e6467e846b159205ec6f5888f0ce236a42cd8ad89b4f2b940408ac504a63a6c7af8da69523318c38689ed15a2244c03080651522442c25c85a92212176a885c5e122133d6c49080ee952300642d58a909bfb244c03080651c7a18fc8598357124212e46f3c01901dd37966668357023d318e4f68ad11bca38ec6314de593da2b446bcc6491ead27b64f68e0315c927b6041808100fe379c5788c8d202635e46fe86ed10ba22ac050809f13da11ac2368deb07d2100c564844f10fa223c1a48cf50ed21e7c55e8acd040236f463a8385139a37942c988fe93db0ddc1cc83af158a2af486782fd0ede27b48814dfd95ba37f4883c8c515e144162d2863f1ba5440e3768746a2032b04040807f0106223442985a715b143fe18790989acf18546b350fd83c2086287dca1b0e7e3ea287cc1e1043943de24184eca1eb16c44294c4990c21ad43108c491b5e3c8a879c59b0d761f6a73bc4cb1ced027604f809d00c2056c0ac80b501e53d0e1b78f4306e5305660a8ae0a1e3248c09a50ef8f0221f2875c4cb1f822632874c5b310a5439e07f86c10bdd43961ca8e74985716d46154987891a261a871c52d0cdd2fc63c28bf0a1c30d0c05a8cf891bf1a5c46f50d982f20f92869c499159943460a780f4a16f089c4694f778b263dda83ec481097940260bc86769a8b028c0508d449c5f120425c4d5f8142027c6af4e278fa222826eec37914e9370e2408a789b6f20046e14ac195822bc448c8d7f9b6e2282560ce27158236c26b2c9bb12ca3122560cde715ea2b9437580a1013e378c5628865219e35fc56083a512423954236846b10fa2af41fe841f0ed21e4c3cf8ac915c22b3444583051aca2ae4326864715a22b542c984cb216d3596182861310ca0dfc0218359123e25a46b28c231af62b526bfcae51126028404f806300c20c8c6bf8ad51c5e37742358437083938be71d8acd06ae2ae44498de3158a433c19182fd06f638bc56e863700fe020404186c515b2219448986eb0142027c1d78abd0eea41f423488bb07d21fc43a389db0502350c196900915a141f66f18ac506f60bf448980a30142107c21b88b706b22b24419883112ca413c3c988790f8a273c568907d15c138be6f18ac510ca1bac050809f00c6018445c88bd0fe2107c21b8359083a25a42368c23075e1d1c3ba8abc9aff2b946f18ac5219e244c426808100fe020c03285e31afe164c2cd8ad115b2318c7ad8acd1572132c3128e9b0d5a239c717866ea19f028404e8221045a2af41d787a104f535fe6f18ac510ca1bac6bf89d9117535fe6f18ac505fa0c8c44980a1013e018c030841f086e2b2420e888b08da26ec4b28d7e9bd70bf417f8deb158902fe06080bf10a543362608c02a0370c0480d50cb81d6176a856c515215a145a864c2f9105917a643388490bd13f864fe8c0d10ce210c1ae810302020d640d6883f1406308c215874709960b3c85c890103f223b47f0504397ee410a69ec3711a7a0dba203c2930f811016202840700e5431e18986ff06860cfc39887330336155415d8072a09b0c7418f8a109f8331e42f3904d0bd617cc3f988450b3a167c7e0504d98f2179c82650bb8c4a3dda782c4891e0942ce2d2863f0bb1425e2ab819f00e51f362d087cca11b102c45150878b2a18bc52c50639816106c4524d758f8e35d282cd04908ce073c039504985ee119281dc6cf21d9400e40b8e489fdb2b140098011002a28427f3c6fd0dfe28427e9c2f91069233631788cc8e3f009c012871e9f9f1c448524fcb81ca03b40be4fc58b4e43646974fbd9572004c00a801113e50f2617e886707913eee28b90bb0a253ede0cd80ee9f6b3ebc433835906b608b40808b0a9f5f2e945b3886520913e862858d169ebf028404e827710f209ca7a5c47120753d16040807f010616442d385eb0d5e2b6263bc7bd15d1000e0018c769e4f000c85944198006106278dc003210d1b9600186e48fb3000c3ec4c29800630a278ac0031e892516001894498c3000c6304e6580063992784c0031fd93bde0018fba99a7000c6694ed18006) (ReplayFast.packedGroup 6 0x200c26f8764a253018455e8011002a004c0208764a24f1f443df512580c21a6434a8072a247166c35787da8c83169432085dca24303ac0cb8199218221442ed423790ae216c11b511f80c2106445182b9068940360308015201938ce03086c90d9638ca88ec8bb1b860dd288dcb55045a2efa202c0610809446607383a31dc9445e0308c0b0f79403e0308015201d37c603083710ec637c43b04e039c062f4a88ac5750b5a19e44e0866f1c47064c7394d41816a047a4bbc1c31a8116067119010899313242c084fc85470de411688650ede1bb4100871b139a275c63c8c0d025e2364881874906b20d740d4825b06560cbc2b281ad054606244808976a227213c3b18ee922230b84126510f8c3a1f6a886c6950ced442e8858be511122eea885c887111a2ee2724c8131c9144263e087bb05ba0a52883c123038944060308013002200544e550e78f76439c3df50f780c21fec6cd87bf1176439e38490d385b60a52831c06120c62282867c0610fc237444a24fff80c212cc7ff872f0e663b6c2ab82b900e542e611687750e9128e61d78a38a12715c4241852ea123006c2948296996b1e4465a507982360dd2836c2091e31413e18f831d13e9406600c8120a02f205c4604e73837239ca7f2c77f0ec1377e0b883e4928f1dac5a0465f8f46377a2e6c94711e906ae32f865b035617327f1c441087e404a4acc95910ed3e3e3e2857f10553e1e2b490149ecf23145a44d21847e34827b1c7c518b13d7e3218ae89e9b08f413c4f459376286445a4f3f87320db2797c4990c2e164c37687db1e2626ba791c52d09d53c5e24c861710be164c37684cb0eda3c4c4d789db0fb622bc3a24f13939e320438b88970b853bbe2c9861718b13bae5998305166114c62a485309dc72db41008b189dc33b8458b4eb38cf219bc0c9817a9d4701b43554e73817a05ea733c06100223c6a2b1c56317221a145d74e5f9a7619e433781930aa61aaa715c6af1b51389611f836c9c2b0e741f381e9049d36d62c986151b52212c26784cd0e9e36d2708c1c11b85380e2258e029c1b1b347064e03902622ea61bcc3717cd38060308013002a00445054dfd89e637ee28985150a9a12f26f8c1bf18c937ae1008ce09bc7012413e4ddf809209ea6e1c2e1157b018455e4dbb80c21b3c795801300223fb401f803d06e936de4098bd29317164c4c54153870a054a6c6c2fd1b19365e3c08d96995b0dec6564da586363692353c061031e01ca351c6a300de1a9a4bcc59b1e990f2e3bd897882a71dec1e54025804a054a14ec025053936c601c90b89b4f00dc7c34da185fe413a6c6c37b1b1901f604b807c9b2f40847f24d8b90ce3bba6c0c5a91e5d35fe52d8f8e9adb217c8734cad90ce32b2117c85f045d35763f190788d0322443404d4d8c3a406223cc4791e7d35162bd8f12991b219c7914c83909a357263bc76f202d318e42f8e24989f21648364c338e0a3c5a612c88f1ce5101e3848406982b202c46d4af5872a3b8a578c6fd1ecd2bb616c8fe295d315c487b47278e4e370a532c1e314c92b9605e909295c31c048484add8a2615ac28b4ad580c2004c008801513e12b466418ac4959b02f47754ac580c2004400a801315492b060308c32957b004c7594ab997362f946b38baa8bd3085c39a40a3924626aa050c4031149018e3478ce080c3018405180a10bd101860308ae100c61e545664a29871a351250ec4251e6117a62f48834922b1a3c72f48df802e083467c41ef863a214a031c5e900c601847088ae080c72b74576806315e236ec56e8635122a12346a68d7f15ba19ec0f788df189e2b444ff8c811cbd24ee49d8652922b24540308ae1158217a43974915922a2bb4030879315c1276618b844506d9245656e806115c21e5c2f48dfb15ea24544648c8515e124562f4806115c22b0439a89d914fa31da489c30f022a0e441b84903802e03ba2f4c06118290fee3a78ddf117507ae02189031b8102e61878cf921c2005c69e409d8f2632f2041c0d506f60cb2031cadd00c6318a040c1eb049901fe2f489ac80cb11644f14063984a01865748a2900c22ae40318af515ba020403f8083143a2bc41fd90131b6e32343d0879f15ca2af45668dcf13aa33a403286130c9a191c5688d8115a9019651483fb00c22ae403283b1013901965748083010201fc1fd9013143a323451487a1157a018c57a8db715ca373c4eb88d904021e7c489806115721c340328f61017221fc56280c906ee24521fdca1d15e22ba40318af51452018455c8add1be20fec56886130c8e193c3478ad5159a164c62c8db715c9357e21e8d4e9a8b10f41b64cff86f2080473387411b9532960f1821898a3192c2ed4c2f81920d1a548c2930f7928a65768add143a38aa4e0c5ad18a1246664089cf15210b1611d836c81270e9c32580eb1d75018648c80610ed23232030c06315ea2b744e08ae500c2246457888c915da275c09789cd181a31e43768c8d1bc61e843cf8ac5157a2b34432837f219e362c02187490fe21594130825f098a0b140fc809314512ba60318d4515e924660308c4b140627045728add12322bb431c876b194a32ea48cc06315ea246445088a5185e0fa43e289c115ca020403f80830826100c6f190131c7e29d46768abc80c3270457286ed143a01840318af51a8a3d8c6464061943a))) (q (ReplayFast.packedGroup 6 0x464473385730af63c2c3b38ee906ce43846858a94a32723245f24d0b978e23245f28d0b032a0752870caf10e5643828c8cbd9049646128c6c855018221645d6833b21ea0d9467847518a32196a1b2c8550ca2030442c8bad0eb6070c8c68ac106d6215c5ec824306ca0cec853830f0c1a1d443af870117bd1d4642a885717b221a43a8877f0f12195c54c8a9513f61754785518d90aa03043ad833b214e215c5ec8859175a0c3c3b3870313f6046c8c650a7838615ec171877d802200544fd433b8eb6215442b80c117b221645d682490e0a0cec78d917b0c0e180e8c787668677215442b80c117b21c14124875b10b22eb43288b13061e2cbc3be9191171618ec0219193098213a42fe86070c060dd41b881c300260b6c0f981f5041a0cec5e8919513aa325427d848d0932429a8cac8390e3631d424690a6a3271c141248767231e39a40e09180a32321540608859175a215c5ec870504921d6c2708767231e39a40e0880ea31f15ec0e182e300251df63b4877d1b0a13845c55183823616c4308475b90aa030442c8bad10ae2f648c1875aa31b0e341b8518b88762b04187838d0872399c1b85183861e0e3421d8439230613a48c4c01322e5460e8c1861106e216c42d79187849227ea8c1c11b06d646048b787668eb7215442b80c117b221645d6830f0eb6460c08d916f10a6046c8b7811d0b5e27ec1249185901e1d9a8c1ce690c2243d62d885af13f51d6e18784e723060dd4734875b21ea27ea8c1c30f023618148b78852901f2f7c406c80f101a399a8c0c803100a399a060c0c1089a33c40e08c8ea2ff200445f517d8a5a44228bdc30f071e39d28bcc80b13f145ce27384e900220102060c0c11aa145c600a80110026007278dc30f071e456240ac24b1da21842060c65110ae030421e8bbf11922f5c1c6841302622914233455f89f6157c27f40c18182046c40a8f1b22de1d9c27486071cce112c45f516f8e0a1c0c01e4f1b902a030408d836b04963c6c36688be906f33e4078806d0431030632888590242030442b8ba5061e20da89ec56b09d520de61a8ba68ca30c3c1c888370ca244f48b78111102a45c478d917301120924382876722ef15dc45c5175841a0d0a8b9d16f022219441878391106e44f48b88f1b102a1c0c272876706d622ea8b8c24b08960db240ac815102e399a8b7c859106e44f41c8830f06e2092c3288249007e0dbc2268ac109ca45c4381916f22e635145d35173906e45cc89e51719e5616bc308513d90ae21645d2883707220c3c21e8f808ca320dc1c8830f10ae2164086837106de11345608651174a16c436686110af222e2328c391061e04341b8836f106e1134560844b01ba005c8b7885910d2090c40a917122ea21348a18a95227a013c3288156a2eb0e44187810d06e20dbc2268ac1102a090c06e8017018e22e422686c91b3e05fc036819104320d1a8b9c30f07220dc41b7844d13122b028b8c5b11da21b343084837a2de0e44187885710aa21645d68bd916ee3e0448981150496090c1248025007e16c406e8fd5018e013c0dd81511cc2074c0bf402590aa215c5ec8243165e092c42c8bad022a2acc579883b107220dc237870309ce16bc61c8fd50c1a18445ce8b8b0c261ab40e1877d178e2b04730857b1e162eec774848d0cfa170c4d089a712fe312c839868102c61dfc5e884bf0e3614dc012516f87220c3c42b885510b245bc5d684311f0145be1c8830f088a27641b78f8102222e941258abd102a22ea8b6cf111b82363434786910d1a080c02e516b8ed60df443b51698b26217c6d451678aae459c234846503320ec403982af1cfa0f8a8b3c557056a01cc0c98c1107c20b4418e87d1052d45963df87bb03e20a528b1c39719f9458622088baa2bf394445d88071ccd456e44f915aa2bb039c1a0515b8682039c677515984860dc28abc411081e01ca8aace3d2166066c8a9c55500e545462d38d2f0cde05c42928072a29f2a045764e0f8c7e383a758c40b1d61452e42b885b16b1451e67b9147229545363248d30a297228c450869f083145261048732a28f1f9c20c4f6d8ec23db43b151438b4a450c8a2cbab11922e82147c28f0025450e78a85a5174d450640b88baa27f10041ff8072a27b1e0c568513b914e44e6206840b00e53f2e7e58344a26f10c41b65135899636a2899d1330e0e1c244f551338f761f0416e87fd201d314606f8c50a26344c45928773179144c63b58779164d44be5e78779165941665e1867d176d01860309058a12f018484b50c780c2431a001c06100053c9e0308f268833018420c4f1b80c23c6a372c0610dc91f6603087d8985301846144f1580c23c524a2c061128931860308c609ccb01847324f0980c23c2277bc0611ded334e0308cd29da301847684e6180c2398272ec0611cb9347e0308d1e8fcb01843f24d9b80c2366a009c061002500460308010802b018400a4f2b80c23caa65cc0611971354e0308d52869f01841a74d2d80c234b26f4c0611bd129ce0308a7299ef018467b4cef80c233ba4b0c06112c1339e0308ce69a3b018468e4ce580c2339265fc061197d30b60308c2c98df0184637404b80c2012a026c061009931960308c6480e701840394c2780c2309a605c061181530c60308c30947b0f941ef81bb147944b63b5820318e60a9c195512b8f12) (q (ReplayFast.packedGroup 6 0x218c5ac4c919922147489d4c918cea0f3c45347578e561bfc18e801b096e151c2a686750afa0f6c277875703e52ffe00f8b5d10ce2ea25f8c66f0b4e12f425d854d0a0215f2578cbff06b1274603985251b3524de18887bd0fa634b42028dde91b706e405e812689ef132c2c984f7192a242a437c06f00e21072436c795138521ae2d990e290b7084c1d083468dc3007c1c486e08efb004c3be4843887211aa268c2f90f1609ea167c22d1406308c881856513fa30344218fe106ba0d6416784d1035a32ba03fc9af12ca01fa42cc5a71f8a37fc33b48578d2e169c78488a10fae1b940c8819b1f8a19dc6ff85de90ab364c2e18595173d205625185110a8a122a407c07322ae45723adc2071e991d662a991568d07166c357861f0bd50c3618688fe8ca3213c1a14641841e0d1a2aec0eb0c81124637c87850ec1057e0af8f5c803f216c00f885516c2452c248885b003e39b442a8b6122961b3c3668fed087e353c00f855c8c070b7c12643658d9e0d922aec85b16b5124670f8b5a891f20ec6ca43699902170a1b2c6cd1579007e00f90d506c90d9e18c808486cb0d94647801e86cb007c42b8859174a1b343678e0315a90d8e45088a5082e1b9219dc809117508de11b8bd685cf177476d80ee85330bb4139423791922efa0ebc4e7008103d600a89f8803f215442c8bad10ae2f6400f90f5049221440eb837501ea215442b8bd910b22eb400f90f5049221440eb8371046e0e5c589423790d204a442c8855175a075c42b8bd9003e43d4124885106ea21343b381c70c1e169432b885910aa2eb442b8bd9003e43d4124884d0f121d8a0ebc85510ae2f6442c8bad003e43d4124884d023a18148c241c7a31e429a0b4cdc30ec504ce37c8bf081eb13a421d8439231103062738766803f215400f8132804b10c41f0401f90aa05a45ce8025019221bc43680c11692215c5ec8859175a20f441d801f0cf606742e280f301ea26ac00c811b06363f5446c832f03ea071c5e88201165e0e6c8ac41c78df21dfc636401f90aa05a45ce8025019221bc436886b01822d2442b8bd910b22eb441e883b003e2cbc0e388a907d2066c19680f301ea25744af80171faa312c6748b8b0796171c5e8848d0df208da00fc85502d2215c00f8bd882d321540b441c7907a20e43e287e113a22f42012c855004a05a64b0813397ca23245e340b3823645ba012c85510ae2f640128b2f003f21645d681691fae007c4fd811b03ad007e42a8fd7173a215c5ec824310b22eb43828cb5003e2f443c2820918d9007e42a885717b221645d682430e0a32d45c5886f10da21ac0608b49107a20ec41c849905ce03dc08a811d162603542e389a71356312c49188d90e3604cc19681f5038e0fa40f98395003e4394236843905e6399c14c84e90166236a173c85510ae2f640ebc39522b105a642a885717b2090c42c8bad00361c0c273876701661844853823481670474407402590de21b443580c110aa2d2442b8bd910b22eb412a802501ee045408e811b22de2c4c025816904420dac1b3824b04922af476889fb03ae2f441738b9d01aa02cc41d848d094e171c5c589ab008643c2059c25510aa2acc57980c11692215c5ec8a6b1f0a122c3c1852717162eec059896316ed0b9e25682378efe3e120ebc8390402075c4e7871b091a122c2948bde83af247449f825f04b6010c1738b8b03ae2e7406a8133038e11aa0ebc7590c7a15b4689416990aa21645d68025022a2c4c08d885717b245bc08e80f710de21b44358ab301822d24535883b23021d9c3b08fe9098213a427386010efe2e2c73389fb17a2010c15f81d704020eec5ce816901960cec49f898f04be13ec11b8491126d0cee41e817f9072374a0b4c83d200102ce06a886f10da20f441d8043026a247464082810b8a171c4ef898520361a0c24788f51196058c059402590aa215c5ec8859175a009442783191fae139c308860d02d21d9c3b190a706e60e5c4348bc711921d6c5f241699fae139c427836306d22f1c4648be51e82339460f8466804b215442b8bd910b22eb401282490e0a39a421d8439002613a43018610804b21540b48025162621bc0608b4910ae2f6442c8bad107a20ec4fd870309ce1844306817f06ea092c5e3833b19221e245ce8993002a1b1c5dd867d19c207d41008ebd17a10cee42a8bc711922f9443489610cad05fe42c8855175a215c5ec84e70e062c4c437886b01822d244348839087610e485380151dd21d9c785857304421234285865717162bc40218bd10402157412f402590aa215c5ec9163072e2ddc1b78371004a461a0b4c85510ae2f6442c8bad018e05a41cb836506e105a600b885510ae2f6442c8bad02d241e41b881bb0862114421c801122e6460c3618bc702fe23240c9833a82d3215442c8bad10ae2f641b286510c22182c40a84e10eba1d5c0b48869178e195c4648be519de20b417b845d1aa622a2328c24b10d206f40088ed1178e15b42bd860d11922f943288cef10561d6e4b087890cad19460c9819111490d96125836f19fa06ec730817f032606445e388c9067722945f240c190ae215442c80c1175a2f643ad833b09d2462c3038cf0867721540608859175a0cec87a83650ca227ec08d8cf08ca3030442a885717b221645d6833b21ea0d948bd875b0ca20c3c381918d0382) (ReplayFast.packedGroup 6 0x19bc6a2857b20fa47be03890e6955b34ec55680150cee12f442691ed80e244228f5c2e3050a439a8e1cc2b238647a661591d90cdd479e0088573201147864fc90098b6a4022061c8a10185375e8ab83151bad03d65c28b2917a62e9c8f08b0c818703d43c980c2a3cb1a3c5cb51df8c2218243238ae48187030c64851b9868e461c33b51a5803e46945f151998a8e11f425b40c381ea094421f872323be030a7d7cb511f5e2c7a061d19901861b248dc51e3a0d6364a8f0c4cb126500060008a2ea3bf16cc2da89f8a3bb0b544185199811a37fc730509597ca21745eb40c390a619cc33780c323b103d612890950b4e469c8cc885902f205c48ec866f086610dc07a87578db239142bd856d09521d5a07ac6c301e9476e31f8d8ea3b337fc23e8088a33322848cc51d3861e0d0a8e6cee3166546668cc9095234e47348e4844ea3a30df45ad51cda33242548d38251091a1da48e691d10baa474c36c857b0ada406c87087a10f0e193441882f708a63b948ebcbdd21ca3d9c4eb88d921e247565e88b7716262cbc1c28a9ca3a710e436191b8a3a3333487051cf8d8600540088d8ea39b169c870879f208a19ba8e5c47b09d5472616a82e3011e471e8e28830a3334254128885903764664364843f23714716284854d0b1d466684a88590376461c2d3866f0a8e11f48cc5095914242528e0c21b0579468e3148ba0a12b094484a91a3238a47041da8d3b1cc212343b4879f0f421e1c25d84bf0b660054038866f0d86086435684311db20a8c5ef8f2f918a3cbc5c851c5a38232428e1c5b313f1470669d8e61238246e28d1c433212b09448d188a12129452e1878c86a12b34ec730914b238642543cf8c90a38734ec33b86750b6616b42da8e44a29734ec8e08aad22954706364866f237f16cc2da8088a297452c8dc4aad802a004455684bca37b46f474f8b9aa37b3cbc5ba8b8917562f5c5a382ff2377132c8b44f2f918a2dfc5df8bbd1e5e2e828dcc015236f00444fc51b597be223c5b851b1803e46c45f151b3803e2f5442e8be2a30f02dc8c351b190be2ea2786cf0d17b946be2d985b5010d46ae41e885d172a2c9c5e48b8316822efc0a98b0aa3470b8c16a8d131061425625d84bf00322ab2689c5090a9a12fa128d1a304a2344c8d39094a31f463c5b0886517b1468e1288d13234e004c8d184b3096a46ac00951ad8bfa13aa8d5c2d505c646a62c78830a34f070c0dd8d2ea34b007c4308b5ca347468c384919aa347022c68985a70036005c42c817b230e01bc8ccd17b0971344e128801b1a26466437f872b2346004c0bb81c30cea37fc2929162a3470c7416f81f3851a07ca8d0c4470892004a8cccd1304a234ec8cc81c32129467e42688a7079e19da8ccc67502ee425621980129d7b3af484a4d1384a2344c3ca9198a33b3bd44478b74a3370b8c16d87bca333094468985091a763984009919785aa0b8c4185095a12a2f928c7c85d10c22d62689c01b097612dc37f872b00de151c6898e61838606ec33a4d13802e004c560817b05b619dc42881f284a309447308d130a1602342d380171f8a176c8c3c18f02f5344e6898e61231e12d48c391958f2643828c9c575106146465f68b87175218745e1518f811a0944730801b002e12e4037817b1f8935ee7358bad17b235ec5c550e597be43948c6c8c517793d9e7b38b3c9a2739842d386c91a2545ee28585da9cc3006c730917b0a3a458a079c15702b20654079515d803e45745d4511ba2362c8a8c4c5ad0c1145ee730879322f5461e67288a6a30b455c1c6833ea3072d9c2c98b64a2f736447308251011a006c00b914b02f601bc8b1c795096d457600f886317a93986128808f011a006c00b84bd1a7612ec037850b02f6452c2278ccd003639828a5c6c90ce9398669d8bf11b2332fc8704251863a09442d38c5704a2169c18e801b091a39843cf84b90a8e2fc46c88787080e1e847e283cf114e0ed42188ed922770a8c87acbdf21e323145e050e59dd2438e38d8e6d968608045944e6b9cda39ac5d64e6184a23f141e788a7086e39842b98407192142564438bdca037115c4185001918642527f0c3a3218139861288fc502e2169c337851d0aea15a43abd06f00e5094600d82510f3e1e4c25d4251803609443ca84b70a8e101c3ab88a11923406c7eb8bdc8eaf1e5436488071cc21d5a128c31d0036123425e8d3b097601bc03884070f121e8c800884d17e232443358251043e078c1fe83e484a30c741da808f002e09444538fd508623f82128c31d079a09440f94c91803634ec5f88c9121c12fc6364880717e1400620386770cde0f3c3649000a1c3406c853cfd717c242564638bc4a0372f1c8c98be284a310c41285001863a0ed400b88a708623f846c88fd49fc30a8c5ef8fd7918623145e14fd5868a425407842a3979e2abc5778bd7165a2d7c5a382fd05453d765f28bab0d6a2f126cacd9517453d3638288529e1709440f94e6b90ba39aa774ce2d17953b465e38b9d0c2a2eb248ac91517593af64438bde9d33169c4294915978e24545ce4e6d90c639aa730c6ff063a39fa701cba90d6a2f0a6efcbc71d322f8a6cac6b517790e9e19f8345074e03c2689c66f1a1715d445c4cf199e2342c58086211721342e30a861b160d33c65d08b8d0c5a2c0a657ccaf10ce21945d24caf96a2)))) (q (q (ReplayFast.packedGroup 6 0x48665628c331549485e05a803ca42b0e841a152098f760b743e0494f97562e6c5a3894f16210d9e18d8366a40723048fc866e838f071c42c92030bb547e62ba8dfea3e747e490491f31c4d484e3fd90e0a413482487052118c1a02d46c7428f8e120a3c3de520f8e120a243e0520d8cde480c33b520ba08a1e9c3fc8db8a41347e43fd80c31175481e5d58bd70fb62e22775ce3f1dd509161b7836d007a09147335205884a2d3a901c1bd230d47e68fc91f3114147e68fc8c90a4032f0c587862d17312a665ba842516bd077e0ad8a9903bd47fe82284b90aa619ba8fcc0c3117a0cec8cf51f784022d1a8f9c6971a19476e40491c785e220c28cfc6c90d96410a45bc01102f51d5e8ab8fe1043739f423441c78cde47cc0468dfe818722dc3c981c7116e471c0619201224a175c00d87a107fe1d5c8cf821b23930e941a047578186480489281c7116e471c2d991db18a211f423d91f7239217448d38699003600643ab91fea3ef111c8fc91f7117215bc00a5201916e030c2a991e78f3e12fa8e3c0c30aa6398445b51a78b4e383c8f3860ca33f0c448e34e618f26467a45bc1c70186398445b91a6a3ff16cc33c83db079e0af441491fea3fb19e40c986aaa3b7120423e85b30f82466c5fb83db0cf2070c8ed51f7888e1b2400a4e61818647dc73051fb85161f02730ce61038e030c846d08d185939860e38e6108fa12042d991fb23fa19e28ffc2bd232e20842be8014a3fb0f6442951fb838e398423e847b1a2647e424081c31922466c5fb87fd002947e62238449002a1b24403857c9cc3030c73091f78d2e469e8d390e0a3cf1b0c7334c51838631428e3c31d0435469e21b81c6a3132eac5a38b5f195a2c427d0c6c52311094618882509e130a1c4fc4e618186477468648b7985a102c78441c7838e1e4c45b4aad8ba23e8245bd1a7155a071c39180c31cc2199445b87ba9cc3030c5568e6123ce449455681c70e461fec3dd87bd0a560aa48e34e618b6639828fad00d213a47c64648e009cc300642968e60955b071c3c98aaca3532cbc5a48d431625469e0e38ce721c12ab60e38ce721c2071c8d384a7155a070c0618553116e1b2400a82d52351469e0e38793234e030c8db91e6a34f030c8f39125155a1b248e291a6a3df2e6c2c98baa9d9b0c4c18a8d8e955b030c55680190b663b328cac19d033e0d128bdc08d22f52ab655680c323ce1a5c8ca81c6955b030c8f38699038e169c3918c5110a6388455651eb96ce040457e51e7838e030c8eec7951a2d461618791849a1725646c94aad8cf2342c6ff429b8722474a0e3c0c30536071c0e1866523d62ab45fb91db8af60052556c29b0186071c33291eb03862ab489286970aa612e4284879f21c2469e45b906e955b154c686907d0036351400a41c78186071c8d38aad0d2e47c28d3cd3b1a1a00642d98e60955b239c14d41c78aa612fc82284b90b4e1a6433c8019038d14068ab834085372ab43cf8aad234e030c2a985010ba2449425c801b05361e8417b887f124211448e04aad8186140455691b78d2e43828d3c0c30a02449404782e3238a41ba8bdc08f089d2ab655686c9238a45ea8cfc79f097145ee36488b703864774821c015002646da80fc6eb0ece3ba2556c5010b4e030c55680191d9b11f47304aad8a02169c06191250aa612e42848aad203e3b3281fcbc50c3e2eaa80fc80720dd3b366288dff00223986206867898a302340dd8dff0cf12ab617188b88a03334c06185531a76343425f879f21c2006420685b30cf2070c364843f002910360c981c7837605ea061c0c3155a071c3918501203e102c20683cd00e6151c3e04501838e3b348ca4251880a0d120e3caad1cc2169c0e388a7081610341e7903f00e5071e7668e61155a410c28080c304a21da48f891a723ce1ab42d3841f208a47bc33b87f10af6071c1ed80151c02221c3e089f721c21bac3808ad510ba22d450d89dd00b2476c8b84501a08639848d385a7155a030c128808f05c6111c221917b23de4114285850118a2176c6a08c990db1410e73091a70b4e2ab4061825110d630ac697866f010e02241e79045114e380476689fb0f3e410a766c4371559398655680c304a234ec73090091d9a45ec8f788b70af600548fa919f0f820f3445351f5897647c63cf90e0a3df1eec3df884d07b619da8bdc2e317ee021a766c66f0cea21341ed87c0955b2284556919522f6469c0618aad0e46466c12884ad1d9a351445b87bd238a0a5415488309d9b466c6978ecd02f601b40c890d3114e1ef450587fb13f6230c3c98a00a2f7030c5568723233609448f781c31a8a00548bd51cf8b5a473a8f7c0c3155a1c8c128886b22f71e548bd4ecd8b6a3b3400851ed837602142da8672a2f746648f684b6955b2284556504391864032556d1f104a2030c55691a70b4e47cc8f7801900223f142bd918722f6410a8f7d1f104a2030c55691a723de169c8fa850b094a473c72251f5a08a19dc0bd806f00da38bc88451efa3e209440618aad234e169c6048e0104a2030c55691a723e2169c6048015002247cc45b904323de1e7c50051ef802a232484e5043a08647bc25c51f38b4e19bc3399045230e45ea8f8c25101862ab48d385a7011e0b8c8f58bf72086021c28585010bb6461c05a8d2f193210fc36c4aad9a7639848f58aad237e) (q (ReplayFast.packedGroup 6 0x11a41788014945722845154bf1966e080458e4a2b81de11f424081f30b66072c64885478d9200548e291da897718bc5bf42ef8b261f6a146d1d1168507ce2d981cb1456482400a40ef83e60bbc077866f0a8e3982077c0c5114207cc7408f9b2012072c07786c913f2394400940ef818a07cc177848d01ea22847408f9b201227e418e8f4d0cee05c40e583b501861da43c9879f0f42398425d80710a9a087c14683df01de023c2bd8bf1106207b422e836d22750a361da828d03e2004c4b186c3054643944e68c7921e22f645c58bad09963bf2740c0c31d021fec45d4e818186031451982ef0f261e7c8229009141627ec4628a089c532d6c5d38d8d16192fc64b18f0a81df3d6c0778e3d0db1274e6c78e448cdb0f743e043d593a61f02177c0c3018a07cc177866d17e219dc1ea87bf1142484a5f8c547227d19b628488a90cda30ac5008a0b118647d44fd466d8a1219b4804923a8cdb19b41f187b711764382519c4070cda0942391c84f0cda38a2284c31d1d05094618e825085df22846488e810e4628cc0f980c5018648b40bb82ef0f4e3a2428486c923b6004a177c7a3208a2fc40098809051a08e417782e49d1307cc06192028e471c8c7448e809dff15b42bd88309d1303140f981ee9d0307cc06291e91f36478262fd0b711f128ce519877f18bd39760bb83e698bf1e243c5920a98130c7c4294a3383e603143bf8789208a40244fc88e9863a3d32335c5770af61d9a0f9c5a703e648e43c981f39142030c06281f30cd6438233ad1f7165919ae2d384bd00e201bc2da8851109a22f48f9923b0cd6317c8cf43399466291a0f9c8a10b6a48ec45090e10b4e1e5425b854d0e56214442680c50186489c45e86c903e5094614983e681eb03140618311181203d42a985d7224a1014744825081eb30242d380c506220ce447480f50a16175443c84b90686214c03881e70f42086207ac0c51812169c18885db01ca03d44298f4d0e0227e207acc090b4e176c07290cb018a0ce447483110186397482284b923fe4434740867501ea391233ac6c309da19d4572860c81eb0ce424680c51812169c47490cb0186176c72e91ff0d5a411474084070f421da47358bdf174e2e145e08b0d0c6e2b9c5538b8517a6297c5868b2921d603d2740c6ad0b4e072c2ed80e521960c4474086c910a619d43758caf1dfe27dc50489f113e600743858a110c6e132c64689b3184642e43d091329dff079c76c4e5d81da23a418884af080a01cc1ef8853050e0a2c38548e986221d5e3918852867303144748c090b4e0c4419c850b0baa1d5c82290091cba30d44fc85a71dfd3f5618883fd1fc1397618887a71cba081c91d4e5da42a1e9a3abc72b096a094219cc0c51812169c06185db01da039419c87571faa41140e5878b24163c2438280871cb93c2618888529dff0c447a64e5d8112410a3abc0ed062212d4202807307be37bc1548756867330242d385db01ca0314474923b018a30242d380c311d2432c2ed80ed01ca397477f8547095e01343d381cb06722fc48704eff86223c2272ec3110e461cac25a8e5d080a3bfa19cc311040e004c146823905de0f7c19c82729fab0c442578f09880a01cc77fceff07bd302606280c31812154c6868d17080a37bc0bc8f0898133f5425d879f018a23a460490e083e7004c0f98f1905a620c2604cfd50186031460488e9201248ec1888bf1244e004c14690dea477280450588c9141119d648b83930cea09120f9c1f300253f5606280c3181240243958795096e01bc18883fd1fa947ce3fd89d09e131cac18884b1080a09441ef8def0d4e3bfe1458f0898130c442a38d3b080a1cac1ef8def04a205e4353828b050e4762062cc090f0e302491d85a723e648fc3cf8e61208a01bc0388553249218fc337867703963bfc36c8017018a023c3fe92469df7023c77d4c49860a3122924c5a7241a176a923c2950f7d491690b8d3ca4872c546df8b30a483169c90688591bfe02348c34c4986fe312291fc0c3181248ec8f985a70f3e398445e904500de443445d86cb0d92202445b523d861e0e4c8e9885303ce2a5291dcc0923e648e63cf84baa443164c30a8dc6a3e71e4c60451a39ef22dec8d18b8ca3bb48845d54345868a0cfc1d580f09c43214433b81cb1c4130268f98ce718113e866408d929813438460491f3018647748928fa110121fec91b8e33117948de5e088c917b93e8683788bf0ada4712740cfa11d0215e42764c099142302291acabd1cce0dca919c57709d902f605e803ca4632dd45b5868f16c919d60e086749c07380c5f14675837219d27efcfdf1739302660490e0945714ac5154235807a00fc11a438f861e0e3c19f42b385661072917c1911c4130264508c08a45b19cc33b86c91bfd48ae5df805916fd48a65d289ad1615486e90d8ba685930f1c16483c498133024913c6cb018622f28fac7fb117d333e6678a36981347d42d39227181247148f987230ff60a3c3de883105ee0bc414a4eb983223ae2913d1f510b2169c8f987230186489642988bb1c4220840c8818d08d1487e5a687db16b147d6061921f0b6a22f436488bb101247d2911cb95171a2e448878b789493066c524522197421a3c5c649a99bfe47e44d4521fa3e61e548cc84b70cde19dc037854d0d92476c45b521d860a2d7290dc9ad1619) (ReplayFast.packedGroup 6 0x2f72938cbc917260bbc5d1526f96de2d9c5b191830fb5360e45b80151b0549b62d38d9124ca29241f585db0a1619543d381d324d70eb423552698b4e19cc8c385dea4cf239c364858ea1ef01bc03890f683e71c1c29681f28a7b01b429e42e5887e0b92932c6c5117143de87b8072a4c7110436588be951b16cc54652618892468400a8011142d497e087803ca1ef149487b525787d2100c19682ff16ed27ee1459257182e27ea92ec0cf0539106634b85a7114a228420484190aaa152c90683eaa4b71bb4639829d0e2d18e631c8633172149664248dc0a4af0a2c86c5255985a0bcc232525382f202227a8c88f1ea1478e32585d89d9b0b7c23247598a3a148427942998c8a157414c84a51d990a662ae91e30eb23f8211cc239053149460ca81970681405641890150f7d478e32590ca9aab2e745d68fdf23c50c366aa830d1195493e3e99224a49b0c741f24fa383863e8a925c2db07c1338e6718dcea493278c3a7835ea48f1a5c67b8e27114233bc6f4819110b20faa922d02507d548fe3f484151151427600a909c850b34b43ff82849b5744fc21984688b7b273c14085bd137524e637080d5127227fa139c3a1041e09ca604cdab181148ee2d385d8a4732d9c17f8b38a45b2dac17f8b3c858b0c6416252278136025456984cb09f9479618b843122fb44fc8f24d6f8b96170c06b8d6e985f07d461742bd80361c1c8be4205840a0a2415e52258a4a101a905ca170d1e2822901c7070a5a39b41b084bca3ff05c433c504d8b5a05e418f904d187e0f9c363829100211f96384831d0fc947f620385090a4a44fa8fbc31f209947ce3f984cf0e8945468929150a3d3004480751e587c20f7c0b891e4951b1c1c54651e784561fd488151e5851601ca8f0c039006e1d22652c2ab1949475e24d87c70e2d260e20188a8893b260c24e51d181ee0dc2846c4d9008141a68348ffc933f192c4cf4e77861e1cd41a186fd0dfe49125f7c6f30e89267e2d38bee86ab188c26583551ced14f62d380ed211909a6134899f0a7947160658da68b0b0fbc17f83c2858708ac161453d89f613f429e858481df1ca407751bd870a04d2012c317004946ee8928d2e85cb202417882e4a3731b2462a51b79712132c5d551a7802a0f642938678a2c7162441850d9863e4362846d1250bbd41360bc8c2b21520f8433c9125033e1524355466394fa198c10b480f8746203a806c01120193a8e18b904c86c31ffc1b04e8195d2184272cc0151cce3962736c52b0ffa1eea710c4331c4137be2ec85df01d619526f2d0a9224934ee0388ea289773a0431584ba82f705ec3084d139bde0f9416d829699a70de417e822d03d5198e15b83e282f71bf437f803c818b0e9454a40c381de1e1c06280c3117a05ea25ec5b3002a05dc33c417b99a64382077c0c5018622f43318de51a7603bc2a984bd0b6603148b1867900321a74846817b0362022c0468c2d0186344c5fb8c1710420ab42344d139a2639b2846c0ef211a458e3318de501de154c25e85b3018a397a6f2ccbf1bc941d683a8072a1cb007c5ea886516b9379633180ef0aa61e548cc80c5096e16cc8fe4d81963a08b45a74663818a030c45e8663018a03bc2a987931cc200643cf9045224a1a642d380c30cf236046f2817b011a022c8e28e6d903241ba6f2c2f7227e11a423283b11cf9360633187930f3e41142d380c50cf203bc2a98e2f1cc244940618bf7182e48243fe8821055a00540d88468955b1bb402c4a3397b628064648bc08cc7030c33180c5117912fe020803d0c1d03d63c0878d097d0316077855301ea0314332c79323cd031607a80ef0aa617442eb8787018a1b1c73080191bca3602062c0ef01ea154c06180c521ca3982062c0ef224a03d433285530186031477d82f70f3e38bc77f91c50db241bc0db881908d221be15687c08a8f44fc1f14287979639b46e340c581de199c06184ad224a031414390a9063e391207accd301ea438436585468cc746dc07740f581de030c06280f50aa6198c8b184bc8cc7199c892828721520c7c4fc4287863a0a1c1f340f581de030c0628aad01ea1994331867b091a1da4519886f109e0c7c18b904f209a1f045008d8f17fe0df4145801d224a285c5f48d0a90df199c33183e70eae0a2c8928d0c81df03bc2d9847d10de19ba8cfd1a316ea2e245eb8bab178a2d7c5cd84cb0d6a0c148b4513ba16e2d1a899c6c30d8e0052875c63f234d42de5c48b9b165a2f3c5e28153162141265aa868f169d3cbe8f28bc094570c441fe83a505a30f7c168846490df228485b8a2b0f0e1e843cf879301de11f424081f300360064061848d21ca412425f886f17bd3886178846890df01bc03882191c421ab43b4886f074a33e449086471e5e2f72437c06f1e1a3ba43b4886f21d61ab43b4861310f2119c78e864723794126240847d0b66006c25487a10f264124899922d0d964892824d157074a41240308219237144ce3c387a10f2612343b491330c9a475a899c7870f421e4c246876921d721fc1d891d6a1cb1b2436588bb1012005285bc8a114561e1c3d0879301de120423e85b3091a0ed40e581f3216e258c4298311227542de3648e5100293c2e30b861b15fd3a265c08b93174646ec5e44a2b81de11f42d98a2b0cdd3a0e0ca8f1c9d032de431a8b909ac72d3c6b18b009923))) (q (ReplayFast.packedGroup 6 0x2c4c5b086ed0ede39b2970cb7716ea23145b552df8dda126494a52ad96c22d345a892ad16ad4b6e2ab92daa5bb4adc43e52db8a9e20d27f8d13b25a23fc496cc8c516ed3fc646292d31ece2f445978ff117154b5e77592d125aa397c8c18b33239a338457e52d597ca2eac54c92d49cbf3d9c46292d316c22cbc1bc8e5ea5ab3bac5338aaf15de2f3c5f28b5f165a3d745a386ed233a0de46da52d387de3d9a968d2bf17354b3e43e83b1259b194c43d52cb9ece2d1a749ce9302a14b2695b8cbca58f16dc5eb52c58eea2c92411cbc5177a2dac84f8b7f0dda208a961cf5d240d4b067508b9aa57f23145ce52bd96822cdc59f8b391dde2cd295dc37919c14ae606a8b0ca56f32fc12252b590fe0544329529f823634f294dcb4917162cbc0a98b12a4ab30b434e869b073a3394179925508da10ec0ea5295a0d6170a7c8cb4917162cbc7ef8f90a4eb12646e35249821230b409847218f360e4c3908e1ca4570de41c28afaa3ab00ac58651d389de15f285bd18d17a142661dc889c9fef16b4339866f15d2477a73bc2df04a539b610080d518f9397e5ce8bad00562c4a392c64912411c8639287211ced374e187808b0876093c84c48df8626237a6aad2171529317e24c8b8a9893004493a489b83ea03248e945b797b214fe4628bbe848b09145eb929f177e239c15ec8c517b1091694f929b11ce1e7c3d0804f0f261da429f8b2f17162ddc5f28bd10dda09142d392b7178e39ac5d684cb0c3a0af45a482ff040216dc3268f6116c23bf41bc8dd28b6f2f44597820116ee0fbc17f84cb16264754021838512ba29d4215899118461f1413184fd11362ab215ecbad1cd62cbc7118b6103be3bf4182822d1626278c1bf810108b1091694d8793253e239c29f8bd10f3e2e2c5ce84990dda2f945bb87a1165e1da45e3868f048a2d2417f83ef0402054c6de922116260de45d68ff716c1091694d929f11ce14fc5ce8be5178e1a3c3cf8b8b0c521e4c5e884990dda3bd45bb87a1057a09147358b61060a355229fd29f2536239c3d087930f3e1da442e919d0b6e2dd45338aaf15de2e245e78b2d0dda397c2d392b7178a3d745d584cb0c3a31245a3867505fe36a42ce859f0a7e2c443268f61256a2d7a29fc4cb10ba010c1c28fc1139a24f44ab898d1b9e097c4c289df09fa14fc62f4c498b4e2cb45ba8e231eb62d7c54c8c491621397e94d87930b6e2f3c376885d17364a6c3c98bcf0f3e2e245ba929f11ce46743d087691cda2d1c91582ff0b2642dc5d586471cbd48ae5a3867505fe4a52736d29b0f264a7c473919d0f421e7c15e8245233d077e07583ab0c9a077a2dbd29b0f26463494d879f253e39b495b885d11ce1e843c98769118a2c8c5bf8b6b1742132c9248f672456446c5aa8d5706f216dc4ed522b918a2dfc2658adb1536294c376885d1ec233345838613070a2a744ae895718463f04457922aa4932c8c2d3885d0ed2388c7ad911b16aa2c1c6ab842524914ade31f8e5ea56b0de485c8dd39ba6276a6facdf519194926080837f24914ace496890aa5630e948ab8c2ea54f0e146de529591fe273463a518b8932247a617c4991a120bec47f89cd134231d461785c69a1312641a0833f019207d46844f1783c200fa736d29b0f264a7c47387a10f3e4acc37688c516462dfc5c88b6b1e2e2e8415e8e5f1ece48b432383ef1b7a0e14583482396462e845c88b550996164c94a4245874a1e843c9879f199a0c3c7118653109a16d42d98e5b09de091429587fd1cda208c2be4245861e462c1224e5f8b5a4a9c3054e2387264ac215ec5ad074a1b549588e2315d219e433781931a7634b410c82bd2212010405b86509c4716b436a8e5f0c22477c5468e230ce6485c2928d3b0d56067c77252b3a5361e4c8c652b18daa0c3c91e88531a7a1c1c90b529f97ba43c494f491f808610941bf891ea53f4a7c5ef52af972e2e14797cbcb17be2e9c5e08f2f255b1ad452852ab8032047a954cb6d1ea22cfa902d20516c94a9e3048ae91c454a967748f0d0bc639ac5cb8b8516e2164c2658b29252a2d6a94fc8b9101222f48dc929ea5374a6c4738d90a54722fc64d926324ce4a860098011002a2824464900c92b318644ac90dca53f11048214e658b4e1a5c732529b997e4a6a94ecb5f11922d5294dd23717b54a665ba88c916d54a5e00f87f1100e016470092671846280c43b8377070611ac0e88b10a52b0c14949cff32171388e3378e230cf14a46080837f06b9497606b925ca51f10fc220900c9f4f45747d38ba8a51b2e9c5f38b0ca5172d545a78b3113ce2bea944cb3f0dda2d0288ac57922294a1e2958a80a50b0b8c220910115aa0054009917100223fb44458a1713de0c142c986ed11fd4a0e1d08207068d14061d08500a4cf10fc2208e00a3ef0bcc231444d889a22ea87bc5b523ed22de37d8e6c851f1bec3fd87cf21ee499c3de828f20de476c14a418d8362063445b52818a9219e26b1cb951b02358a93fd01307de44022c2c88b0b09461e69783eb0376461a93ec6fb23361ef493dca650e69377618283ef1bb949e66968e6c889b113422591b92019447618b911c954327f46068a03184627fc00f8381045a0c145505277870e2a728afcae3244e2b2a88ec44522be447293ac013002a27ba939c445117949c69388b809bcb199c6f24f2f9e5e) (q (ReplayFast.packedGroup 6 0x1b640e18e9ca5ef42dc5e752f3997e4b02828c6ed0d921b2c9799050a5eb339c77b8ee8a5e71b2c36486ad197e392c96e8011002a45c40098e01248227cc4f783ef1b1a402c7f64e579066395c41652418022005400989f9248227ba349d1cf0d262efc6db8bd925e623145eb52f39dee2f4a6dbc6c90d962b5421f8db711751a4e34991cea5d710fc45d881317811a4e3498e6b10c646e436592d99c9645c2349ccbf0d262dd45b592d925bb1b243658e4b22011a4e1918cbf0d5a0bfc34992eb25e64a7c8d192ef05fe4bd45f292dd17114bd62c982ff111636a42658b8b118a2dfa979d2eb076232fc35686c90d96392c0088e67002a42748b880131c0200ec30a8593111603cc6d4864f09964b9a975ccbf17363a8491ac6c90d96414672592e48d2732fc356923525824bac977900b19e20bfc356859325e62a6c56d8b07178e2f145de80d5111e3d441f7884b11fe26bc46c89a11f520cc482890ab01f61a4c14e52f399e20bfc35692f317ca223c8b484cb005a2e22979c59305fe1a3c44588ff118a2684978d0ab16254bae67892eb25df2eb45d092ed918a2eaa975d2eb160e2f145aa83ef1b194bae17f92eb14ce2bbc5578be516222a645af888f06f636d2975c59305fe222c4dd88c5135e4ba658989ad16c148d635686c90d96392c8b88fbd25ca4ba47f68399087a48d2974cd8d07de32fc70052e58022005497252e78022005400989f69fdf36347f78f10a5cb004c50b42338f4a08ca96ec4cb111e45a292dcff524b54b5e00c801b06414a7e3cf8f72a4833efc14751f38b3a13346d451cf929e2f548e78cbf0dda2f345ed88b721c21fec95151cf929e2fa45cc8b7322ba4adc5d48cbf239d09ae2c6826aa3cf035c34885c4a39f2f0c17f859317c2438444583ef0d1e326c47f9295191e26845068957091a2d74855889d161e1f148e78c7f03ea1c5439b8bcca39f0ddc1bc8b2b05f23b0c806928f03a211aa8cfc0d70b890b3e3b782ce81231dbc04850878dea421a0e3c5a7038d0d563b88354927318bc49c4c3785fa30da8b5c01722d5342e00f8d0aa2db1b1c8e7489f913e3a5a867c795219d44662089118955b1db4556515590ba479a83cd09722a9347e18d907890af215c68f50dd901649943808d4f133222e43678ac10ece2b1416d87c32336152c8494af190c60d6c082810315e107fe3b781fe9f830dec8b64db590ce36d2167c865059d1c7e4318fc081231c7c04850c3a1ba467a843c8672185071e0e385d88987007c2614aa18ee62a82147c8b7051d0d5643383549b3f007c84347219b3e1c820f5c38503d516063b78580a2d70c6c94f4959803e2562649c09919250b4621982d09a270c446894d0b8c32342a8b3c86522d5227e44f9166a23f01c488f4dbb8d9a36ea88cc06d2231386e3ba8e1a9d5b0c4475651ed90be47ca515c43314552ab64318aac9b7f21946df51e78ede479a2ebc5d724811b860e191ec877718c41dd405990c6016231dc63b0dc142e643290b8a227006c8894f7f9a3e3dfa6a5c01f1a950a1603682848533169414c42ef8c2e0bba139c2f304e505ee426817aa4771fa48374683803e1a0a8aac2bb22a932ee3b58cbaa0db1bfc83651238c3a448a886c5a722193dbe4308f6e90ef007c43b522f8d2e48ea8a5c38d229546b62bb91aca2eb0c4c8ba5091811e42426aec6f91ab946761e9922ea1bb22ac8ce504f8622413a536c47d14d9425e15d90969bc70eb46f141a581ae1a4486e4167834a059a45bc7cf116d4b4605482c89ebf182c7af8610a45348a45ac529b828234f2746d29b17a13a0641a8ec30b1d253e65f894e99973a345c6494fa56e21ec96e8ccb129e3a041d292b70c86082610492c9a1ea2f72740d2b710f622e445e91b910123a028eecff30426475613e827905da094a863cdc304f5387637d8e1c9fe70834863494fa56e32f495b8ca9129d3f8e8ea8b969f6b3ed457b4c3781aa0dec61b494f9fc62eac5cd8bc50c2a2d7c5a38ccb256e3fcc5f28a9917ba1bec3e782090e5e3dcc2468b11129e381c6564ff3917a46e49334fe39dd6332c95b8fe32592397e77586fb0f9e1cbc398848d03ea08247b992d51cbe2bf45b28b6b2462460c5998b4b06f6338272fceeb1fe6477472f8ba09fe73d9c9688e9f118a2d547f98b06a5ab28e417c850710694b465ce8b4916c23fcc5894f738c9e3dca964d2b71dd63f8c87a527f85c62062905c96519593f8e45e8c9b10fa46e42208377076249fc00a8fe322e2004c0088fbd241600ac50b4209841240be37d87cf0e5e1cc48cc902ea50b1bec3e7872f0e62466410a820d2211082637d87cf0e5e1cc48cc821104124422532d20914ca1f02857c1990389403e6548b5e89ef185c2c988630dda13da7f9c30507de0dec85743bb870a0eea27bcff309ed3fc65c1864f1615332e66592b7117222f48dc880910fa21ec1bb8e81191e0e941d7926708823f8c657928500220054880801312ae403c54e89ee9d0316b43218e59037606fc74086789f1f0adc0394ccba56e4b2496e8377075e0e641d8918f258e3e3c5e28bbd16d62f1c59e8b2316aa446c54e842519963cc27c7ceeb1f1e21ec3218ff09f1f4b4496a868f25ad13de2c986ed11f6312c24c876d155a13dc38b87f11f1d4b8e05b818f01e1308617d884918420d02736cbd1165e) (ReplayFast.packedGroup 6 0x1cba835cb77173a2f1c5a482ff1d193dde1ce8e7a95cb2b94298c6790a6219ca797d1330e15362636186c70bfe2af46c444818a2612046fd4ed58d861b1c009916c9c4b0c5c2218e249b8b035451a4db784221cc260cc5ad0c12182c2418ae50cf1268e08a89a293f72b041b8442d807a00fc1b842cb90d20af4165842d086e22f487486c925b122de2358465032e0752216c2cb17422eb465f92ec880b41ac4f342cb90d20af445b82cb06223b641fe8405086e395465283de880b32fc9638cbf258222dc2168bbd0dda2f0445b8bbd10d20af460c85931cd60b2c76c840519da113410c8cb323462dfc03892b0885b164c16583a510d20af418883fd068228ac76c88b7197e18544fd8dc507ca4b8c94f8db7179610b48614dc59daa32924fdc6150b260e9418883fd1db232fc202844d1b6e33b410c87d5118a27ea6dbcbcf085a2e22226c79f197910b6376876d1a110b2e65f88b710d20af421684370596392c8dc88bd249243a456a8e010d5a3714624909d0d1e294478892e7253e4982216c42d17a610b465f88b710d20af41da8db7172e2f048fe844c9b6f10b45cb842d005a32fc45b8db71e5e2dfa6dbc42d23fa10b465f8bdc885b32fc9638cbf258245f473588b7197e21a415e85931b6e2cf460c8a9b177a2f1c5e28b550dda0bf44dd88ff127e25944ed89cd19da2c8c88d82010ede0de48aa8c7704b60d648f6842d192536de2c9917d1cd622dc65f8869057a0ed430a844d0d1e33b47bb86ed1b6e1ad45a48b2f16c208043b7837905fa3e44670929f162536de676868f0c2a164c5288f67118a2e2c94f92791b6d3dde4628bd0889b18542c98b47179e299c7ae86ed25764a7c5c492c309321db44d782a31eee273c17c87a10fe2113438b517d90d20af418b843122fa1f4c912839906de49f467a8ca9199a40cc127879f010e043432952bb95de2d7c7e08b10a49f10dc44fc89f014137ae5978deb16253f0617e859311d626bc1408fc0916f027445b51bf8a5646fc33b48b799ce21a415e8793116e10dc1658e4b249221f48dc88bd21d20ec43568dc51c0242747de868f1e2122de6738869057a22dc96451fd918a2f7a49bc3b10ca522de805879319ce1bec45b925d0f9e0d84398924f205e29f494f92f3094e44fc86c92d5257624dc97291fd142d4aee84e91fd141124de2c986fb0f9e1cc40fa89370d1e23145a48b2f16260bf495d52d59c02282c8fec43523f9493e3c982f925aa349441a493796be23145b0440586221c2414992f5126e1ff4009817707ca493c202471d8b261c7297ac7ff052224da979c7e31ba14bbe1d48e7aa5c301b410a8c6e9d47132c85c4dc5957a00547338fed1d463712957c48d24ba2f7a952d0a9052d49f618b836c97df218c2668beea4f30bf45b052619ca246e48748fbca4bb1e4c22552499ca246e480990e98d96112445e42cb9ca246e487482cb25c9362618b8d88a48300e401a8037217d48d629684bca39f14b43e150e9888e498285bc0a10d361a7489c8cef1145385618b836f1c2a0dd2819c70721d13f3692e832a9ddb455c2364e5f9116223c5f242bd857a364415e8823904646e4719928f0675208e45e91b9251d112e37d9032857b01f44a782bd25ea397c03e8fcd057a4bd4375894f0dda112c7768bcf17ba0e944114eed80fa0af47e6844b0dda027485b4db796c22cbc58992e9045a0dfc4e8c1011dd9208e3e788b70f261cbc36c92850962070c8ab806088971bb4490894f0d921b2c1d2844b10f913de93e88ba8897392c3cf92410ca50af64a7844b177e2d049248bd71b6e0af2225cfcd08964924970844b2492253c27b86d91046402c6548ccd19ea1e7c3299119239e4aba411c44b24924bbc924894f089648d473586ad0b26274404e92351116164c2258e6b2492253c3568cbd0f421e7c8d188230d1e4ab41828da90996430e4628b8a89ef48d42259249074a253c0e181c1036e245c233846b0822455c207809d25de39ac4a786ad0b2613dc4e8cbc517ca2d7c8618615111e1a4c94f8b1089ef0be4735894f1df61ab427b879f10422094952852513a21efc384829489ef222c2c988850c2649e494f88230d1e23149568bd117160c1427b527991164bcc4629278a5e72d843498b12a5bb26942e2527996aa1a4c58352358896492496051cf9c46213493c444b874a112c43e50518c9e2c22225c9210c26253c36586c90d5a32fc91a92dd0896392c3cf8e01195e45c47f692e71116164c18291349f9b3f344a74f3f85f63cfc7754fcd997e2d1c7b386c90d96392c8094fc787523a5270ece1d1c45271648680d88d270c1495989ac889b1f14416444b851e399c55e8c8a851f112c19d407d8d262f548e7807d0dda2f6c2268bcd0d9638cc40982f10f9e3f1c147407d8d262fa45e18b731732473c03e844d97c632fc853407d9f9a38cc15f82ff1752164c5ea8aab22ba1ab45f083ef11161a3c7d3890b1b5227145098ce9125a133c404889d23ce42ac7d4844d0f8a2d748ed81050afe01f43744f979f2e2f42714c45f10fd1a4e8e7869325ea38a472fcdb7258d38a682892f525c2211437690510d5a32fc9798e5f253e38a49774e5f997e0c8c97b8793041138a665f832319e24bdc80587931c52397c5f28b1116be2a644d68daf195938a65ee83ef1c514be61d782f91d8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7be1518235011605a4363817703861e1c97c896311a207bc49bc08b010a0c7c56848d18f0e006c126876309b632242fec93710f908d615181690f0e34ec36c85fd0b5a08d22fecd23002508d6151878702d234ec60c86d90bfa22141cc8ca709c208d42738335197a341c46887d29d270aa414b4e239fbe3242468c2dd11a134ee2bb857b0ebd03d62aa80f49a0f1b648b98c1895a34a941f342dd85b20b743b04a8d89322dec8558afe8fab3c2c6c946ab973a4bc45d6451d85161f543de4169854642dc0b4884d0e0a1c04570817918562a3433c8d3b011e14743554a8d82f2341c615416985461e1c0b48a8d002e006c18e8d231c460234401899314ae2b443af823d049207840f4913d009e049c76c883308b6115c229888507ca3a4c329475d8eba20ba78ecb9b1dcf2f1430a8baa951b0a8c3c384bd1c46200c546875f0cf213949294e2382d20a8c3c3843506691aae3558297033e43626f9d2b91685341e9408df2897b16cc2da8aa4866b30645608c650ec105a61518787216e43dc19a85ad1c46264c4748168866b42dc87b82a30f0e2b8419a880314ae1d7c272856b01123a3c419845d10f9117e24c8b7a866b42dc87b82a30f0e05a418e8d23002605dc1f08ca910fa0ec422f910682d342dc87b82a30f0e05a455285b3066a34ec25e8c19002a136c17888051cad2a9601f80410ec50cd6337867302ee3064241804082d343dc19a81690ff234b45628aa502e246bc6834ed781062c1a736cbc1118a2f7272ec01500260d82711c7030e0a0d826c6cb3f05fa2d5a648cb9d17162d245978b1307762f420b4d0f7066a3e4c00a8013008205a490c4c3f89b6444a123c761048e07a472e912898331d8c6e1875e951b15d42b8875e94af1d842bc87629457132c1e44a098c2e371a4fbc59311d5234618f88d093e732cc5c092c5179127c615c821c93d7006c7c2494f973a2eb45b08b491b1a2c4a45bc19508d91996026827c81070bf404144878e660ae43974335866a05dc87b825101090cd6045808d24690b2e1d98ed685470b2c10486c5204e253a11ac3af14720be43d086471cae01348634209859638ec15182cb046a32fc676835704120cd42438cbd12421da43098bdf172e2f4c5e58b5b161a2e1424c8b71123e2ca2243c9f124490cd665f82cb06ae08d44a786c70d860e641638e01213a23143be4209997e08d43c9809d04110a8e1658e3b1dee0b2c11a894f0d8e1b0c2d68487066a33b41ab82a3074a1b5465e89210ed2184c2fe84ab116e213c18a80870a5a2a3490485550cc922de81988b7152912ae25592e4916f1ffc178808701c234b478e901505b611aa255d10125ce3fb43be91e91f7a2b548c58c4885473bac151913b0ffe0bc472b87691ece3a844f58b0722362c8c5bf8bbd040207aa19ac235059633b419a8793205d121e1658235129e1b1c36185ad0732402c67683571c460b1c880901305fe0a8a163c2f1087222da151d2e7213a4b948f48fbd2026054c6244235859638ec1638487059616b4255823506220ff41d28a2b10a63b9c7974235846a0b2c6768cbf058e0d5c25583b5054627c65e089eb9ece3a844628b6105fa3a32255c2cb19da0b1c24383570d8e1b0c2d6924b0f26027443e887b0bfe274c4fc91330dfa10cc1788f851a4a20cc25582dd1b5639f42a349d3863e05e400880c70912066c868452794be2a9c5738c1c89c7295c54f8adf1839121e65f82cb046a3fdc69d82c719da0ed42d683570a4e3024243831d10a6079c0f88ed90546274c21a811f0c2213045cb8bc109c62f245938b5916822e0c9248b0a93a70ed415183e723be13045cb8bd309c72f047b388c51cd9121e1ab85ad06c2121c42984e3086a10cc8d344e38b5a0d8425e8a45023e3d7c308867909c64674648452785960d5c7fb85ad0f2621f461f8457086a10cc96d8e590d5632748ff4361808200f430842c7859638ec65f8ced046a0b2c2d683610a4e0b1c50489ea8fa7274c32387d293d7345c1ab8a1713d627dc4f789f1142227cc3e9822d06fe12640218ed903ea1602504c6c70d86413421980108fa7285c4f589f713de284450489f3249227d2293c2cb0b5a1f4c68b85268fa716b460c45278596149c29287d32056480c020436186c20b2a293c2cb0b5a149c7fb525586f6370261fc2cb0b5a492c69d90f7097a047c7af86110cf201040b8848708f61aac2ab872e897b02340458177010a12f414b85490a8d30668268179086a10cc61f8e588a4f1aac0b886791ebe14b401e4235886208d418b839905963e0493e85ad12c607b412782d305b20f9c73e846a846b0b2c1cc8cfd023a10c46d2927d062e3e042d68c191c4a0b1455e82350a4e19e4337817124aa1aac2a7855705f21e8441a49fb822a0e7c4fd8f80950b08fc13d43358b5a1e4c37d87cf250a214c3988643066a2a126c4cbd7179e1bb46c4524b8dfe07ba244d24b07c90b1e383852d22661ffc16344878912121c815524985fa054a912cb9b162244ec5a38bcf165a2e248bec84907750a8e5cd8bcf17121264151516d823a399a815c5ad23be19e26c4c76d18e9345e18e902a98330e747128ed5073a38946c44ae58b5a18243058c1909ba2b921eac3d516f218b457f43d58c5218dc58043618b5a1bec92e87cf23320d841ea86790cee44cc68b50c3869e) (q (ReplayFast.packedGroup 6 0x270608990d68ae316b40df81bb0ae227026c1c0111cb9327664082811f9a170a60ac1e904993006116826095c3378c52ec1e104a527a63828a9485570aac14b46b3899e1aca248c2430921267e01c803514ba2a4a359c6b3207120265c88c0117791d6637c8fe48d6f1adc71a46738f021be460c463d957a167660a904285bf00d408342db803a0a8c38088130d961b2436282df05b60cd460a87c30f1a3c8a20ec8d313d1065e0cb841c8a7b2efc3b88b7e838f071c5c18777179106c618281b0881b2dac30a8b668363219c6d4418d977e2e445bf82ef1741030e5c88d871741007606187fb031a007445c418d9c92030e06185a70b3a103464d9027036212942578c9d22ae19bc33c8699224a0bdc404818c836310348138c8f1936167406185a70a7a267c570863d1002201c0d886951bdd06c695b899f0a7a169c934866f0ce6461c0d88758803b1b2c3649247003a38622cec0c30b4e1674257840d1936409c64e866f0d32449417b88091b06314445e48098186202464b4c9d818612bc25992471bfe202464e459d881a169c2ce86950d32409c64d8ae1100e37be8768d8295cb2ef44648bce95c3409c923801d19364a8c572880993ea4ada2cec0c30b3a1036923801d0d921b2c411840d101237d2206c6cb0d92491c00e8823117610fc6fa418d95c2063420684689baf291423447598eb2455c83a47598b1a152c3ac88350a220be40254c9da3f237fc2c58c9710560bdc3f74ae58186169c93192690d32449434a82f7192e360a570c1751b0515c62b886788c7b030c31e8ae4955b192c84449a9869e21b246dcabf20b62aea3d3c79d229115c62b884830a611ca61d68ece8b3b169c8f1859c8cab38cc5b741f183e2214a1f5c37916b9030e1f588e7018516762d392450ce5163e5d08aad17790fae061801d0d921b2c78a8e191c92030a136c6f323e5030e39485a7018609b493288bd05c6163a136c01d17b6030c732801d191e326c8c8872922ba169c8a28237253a409c95b8f0d253209b434c91250d2a167417b840f1d020d3c15c8ee9038e375c1f588071bea11042328377074221dc5508b2884db1ca406192b7003a323c64d85a70cde09b4339459d803a030c7328c8f253a409c94c83051e1a1ca495b82370cf61a64892869505ee3a043e2834f1dd216744648bbd167a459c1f7909913fd16760e38c8f253a326c5338aef17122d1c5e7929706fa32ec95188bf13fe27f42ad841f137630342ce8af08b1f46e42208e5887d720cc72b92630ad23aca17ac2f5041e09f2136c8db04da175c6ff89a9193a176c22b82f908b61954159c04f02a109b62d380c30ce600746f7826d037649a2136d2470b4e19cc45f8807031a49a41f585d902da40940a782b2838f1dac3b88b8081871ca400e86c90d96491c0618699224a1a542c78e1905ee391421f91db212e0d3c15784650f4e09b417240c3a48e1b2c364801d1c32007472786c90d8a1ca44048e4505e210fc57081c701860d3c52483ea838f169c3d3926d038e19541d6846b08ca052c15d91530bbd393e92386cb0d9200747288e189c8b20241788e5699632f4c5d38b851d462ca227fccb109fd38ce5a083ef17ad0ace23382b308d505d60ba85308e5338cc68140c38e52030a719d2470d921b2c00e90031c3338cc6fad1f1213937c62a588a6958b1b243658ac49a47074470c4817902e22e2683c78f10f9331e18c8f4c98af0c6462b42cb8c9a0b2a190c01900360c847794c3381be1772393d0450f7e411439387c295c3395c2d388310186163c2ef8545241927e6793922e8833169c34b8419114a3c9c7db85de93eb1b244c449d3917a3a0c23348e58f32331a385c94b09962114731401d91a23d6c2d391b9229a392c676801323d2399c00a801125ce3ef402090eb003a18941238ad509961c2c42982fb11ca1e4c4f789770dda252c5084977887a0e647a1494b8996218c116837f0202019485c48e5995232f4508832113ea08b481386ad1d351c2e725824712961c2a123c787048d1c2e3758011002a004c56a870b10c6132c04e900b1fce42e44fa822d06fe23924a5c6eb0c4a392c008801500261c043fd88e715aa293435684cb142237d485c48d18d9643b241bc4eb183112de6368f85042e01c425b47d384860e746f88e7481eb0a8c07a80c28e2720dc54a44bd96ce2d948c18b4b11d62bf20f7c16921d207ba123c801225107be0b482a303de1b1436482470f1a1c4c3e984bc8e27006c00984eb102e30ca25ec16903de0a8c3648713002a2af40208c1513f1091e0b481ef0d920a8c12384bd0fa71c4c00842478e0a0c7400991a1102e091a25ec16903de1b2415184bd0e27205c72744bd802a2b8455241ef82d20a8c25e81ef1312004a0f7c2a30e262b8438982a302d212f40f7801522f22b12389c2a302d212f44c48010897b111c80b41ef854626240b4c2a302d207bc38187050e0212f40bb81c3126d12f6151878719520a8c3c381ef0e0a21340b48ced197a21f443d83b1097a1c4c36185ff13a51c4e36c8efb0ca6093489544bd8df21c14381884d22de391401f894b0fa508d662d900883df05a435682a30f0e42dc65e82350d8e05dc0e181ef10a212f4654887d12ee09441d883e91cda253a0f7c169046a0a8c3c386c725f2070c0bb808b12c607bc3fc82510e25) (ReplayFast.packedGroup 6 0x74404982b708d9024e024803f05f20eb42688de3047a024c0e880731c8a11b40df819b02a1024e03780710b1a0874258834f0eba144201fc3ad0092024c073810b0f2209043ad814b00e60be42688de3040e2af40e8815101ba00fc26d8f16840f16344a08803105d052e08587910901042e073823f0c960eb402482390826081c285850504a6190403980dd0296083c139810b089e0e3c73b425388260eb41298c8725060c5451882650a9237c2129c0dd021628c40a58413075a094c19f884f10a23d02132c84f10a2122a129c27108d9081e11c80e7047e192c1d68049040e0bcc176807304a603740858a31074e128c6d18511090a214c187833723a9094e2098093075a01246438e9125060c540e882651461081e11c8413075a012413d820722963b3417a420781ce378c1078073040e0eb4024827b0472104c11f80dd02963c5c60e825304c90e9e209854f0aa2229a132c4a3002a135c46a4239847e193c04982390a0a140c17c90e11aa2390417a425384ca0e9c1294239847e13640a580e708b608e404787a305f20bd46f1833d1aed1366073845b04720eb402486410f460be42c38c130a21039e04983ad01ce074c748445b812601241d681d102a2022c3d182f91bc60bd419e83a78876348a17ac3ad00922b8413d4239875a012411c80dd0022190417687a304f6370c2c68c5e84731e8c02483ad047200fe1d6804905ea01cc1d6804905f2163432f8511094600fa11fc093075a01240ab823f0e5203740e883a708b608e426c85010a26140422d80930e52074402483ad02ae03ac3c886c5048200546fd45138f4642b4289854d05ea01ca280c7a301261ca402483ad02ae037411f83a708b6074411c84d90082136c00a8af5215a4754107858d00e5136630784d9097d120610782f31bc5116e0498049075a055c06e87a3075a012417c858b04f6378c28a81e109ae00fa1d3c049074e1e8c79443a781261ca40e88049075a055c06e836b0472423402483ad01261ca40e8823906d60e9c22d4239840e08e4009445b80920eb4049815701ba03ac641803f196a244c3d191dd1bf50e9e1b585af0c190dae369801d0db10d8645185570d4909e63668608847f0eb407381d31d75024e3d18092847700746c8410f821a360c2e2410d8b2a164c5cf410b840e0c4c20983a68127042c13c83ad009204340468113022207448ee8093021e006c6fe410f84f20eb408681d11d76042c0888049037e475419e8466821b042c13c83ad00920dac75d8a1f18a6043c73384dd1e52135c2bc823b002e0c540868c8704a609ec22d88bf21c1043e13c8a1f02160eb402482ed1bc609ec103823f158a043c26c86050c0e0d821b5c10b04f20eb402480eb01ba039c09d8481242e0dac28984d709b2399c09382ed1509120600d82071fe626c4009823b09ba37ea1b5d2170946455c03982f306d5042e13c83ad00921e443ad82410216399c26f8a1f0a2a144c07580dd242e15bc25384811a922494093410b8f220eb4024875b04f2042c0df81d1010a3aec26d80e70a2a144c2a6844fa2ae47dc0394279875a012413c87910eb614040468e5922ae113c72e450180920eb413c8791048205040a28e6709be39948ab8eed068e09943b1884f0a01399613c87910092113c4a0424184820bb413d4e5d8216021426d858d0a2139660a082790f220eb4024875b028a0d1c60e8e67021606fc042916f08c6136c13287629283137c46ac5870a21113e0a0827911aa1e441d680490eb60514251803d062a250408683410f220ff417c827b0482113a62fc511105f1554417427984f223561d681450f460be464b865f11aa11045604279875a05043278279068e205620990e084f30eb432781410c8a205413c90e122ae321c8a58315024e06fc691827118bd20564278e4e84f3193c87082071cb200f43228141075a01242098c872296214409381bf1a4609c413c88149cb3050432783ad062a393e64390e09b07158c33e8bb898bf081c0a283ad0092455c17c836b983a09ec231836b04a53076047808b05da09ec5608462943f0eb40248ebb0a2a144c0e9854d0c83455c320807284f30eb40248279021e137426c8113007a287c7334279875a012417c827b1bc6078413c8ac51cb6043411f8e6709ae08ea562c253011e022c5624279862a0c3c129808b024d08ee01e8127040e08ec13c444f889e11aa609c55510692b162798019024d27d621f846a9283042c0e88e90815702ac0c48c1282b70e9479240ed81da0eac326912102b523463978ec3106a141c69248238b2a2eea033c59b00cd1f6637d87d90e6a085410691090d97152403946c9978218ac5cb46c58df21e1460c4571973a317c5e842db937625041ac42bd887e119200ec01d057a15c41518d4f10161c0445c82db158915c636282bd0ae21b2447346c59c920af20d2c59306fa459c4ff89fd139e320414085e7225a069479e86b30d6e30722b8cef7057b0af42d686c5117222f417185711b0610dc88a42bd803a0af415189f52006234412342bd997e208c00e8e4b0d960af2722c1d124d51b2e81386c98d921b2a15ed237057938d68a28ba89047400c4fa8d030d97208c3658df49c67184c7ab91a2868b46541a24e19925a17c2298c1770a6137fe37c877f0ebd37be18883408c7318e4580862b160d))) (q (ReplayFast.packedGroup 6 0x12ae50b89611be9019e33e859519c100367338abd001a3fb4079900d18a60054009801100ce21dc1be8c1c80cf2af400980150022010403384aa91a300540098011001e0c1480989351395019e46892e71cce2af400680671f7a234497387a317f5019e4fe85e713fe32047f6801d15b24274079900d0026005400880411cce019c8b88c99142e42c460ed013146237d25fdc7391cce2af400682f905e923464fe85e713fe0a04640801d15b242746298013002a00440208e67224645c45fd8fbd1872285c33e85950b86126462482f90f2e23425fdc9fd0bce007456c909d224645c427a89ff190203cc6298015002600440948bfb142e195c33e90b10b2a363c2e285c3202621440648499186648525fdd04301e6403478a8df4948303cc60e900c945b18ec06a8a4091a30054009801100762af413d827706ee0e841ca83ad03ea404c7f68fbd05fa37022cecdcf1bb60caa255c59d15a910b64318c3d0e95091e21e837281e710b47f68c5300260054008803b157a12fc079801d048e2b6456a8865095632f480982fd11a245c4688805b142e38042ca8685111238ec97392df189212dc1ab86eb1f7a101484e48d181e612ac65e9013003a2b642168fed0026005400888d125ce453494f909d142e3ef44e4c67d0d5e3c42468c0f3095632f4809842d1fda091c56a8865157a00540098011007612fc8f4870b1f7a1c4e1d8887c89572af400a8013002200ec25f91e9085a3fb4079824715aa08b4432801d15b21da43cf879325ce27bc25591710996355c4f0892d22464272255c0f3048e2b5400a801300221e4c4f786ed0f3e4b9c3b4842d1fda219400e8ad918a6016c62f8e01142e22242ca868509324a546e3800f060a07d48098ed9139503ce55e80150026004401d84bf23d210b47f68c5301e6404c1d28d6b11a21da43cf879325ce27bc4e491710782317c255904f0e25272656a86ed0ed208b43be886118a6005400980110996355c4f0892d21e627241518f5b1f7a252c4248e6291a32af400a8013002200ec25f80f3197a404a25fc7a119a903ce191877d002600544688a2d02d22b6425f80f322e21aec5fd8c490f26410c37d84b697f745c49738013002a004450b8041213a19f45288bfa82f71e1c60140f3897e4b9c009801500221df45168a1711a205a456c859523d20c8c01d8e6702f627bc1dd8fbd0762191c079417b80260054008804102f512fe468877d145a05a456c8013002a004450b842d1fda4a7c84e86d71f7a19f401491710c8612fa385c22d06f20bf4080870b190736bc4f64a2da13a45349738f5b1f7a0044009801518be45c48f4842d1fda314c02086b5145a2fee5fd8ad491a310b47f6877d18a6004c00a8011139610944688c5f1eb645c47de8cad020225ac4968c63139232fc64148d18026005400889cb008223445fdc7871806410a468c013002a004450b842d1fda1df421291e906f20bf4191886115aa0a8c1168ad906b216544b28f510dd61bb462490430f261f3c43d873121022342216ce67002a004c55e80111916404c1cc900b19fa10b41b989ef13960bec21e8ca919da1df43b4879f0f0e47a444792e715aa0804376885d17f6285c63a82a3139a2b642ca88fe97f7399c55e839906e610f43be8011002a004c5fd8c83a13a23147004c5f8c7e317a0bdc793096e1b5c0bd4c5398a64b9c6418613002a004c0088c5f22e2187484e4c5398a6320c00a80130022399c0208c9922e242743108f5b1f79343e78a90429907004c00a80111906285a65ac5bf065d320e629861310fe427431683b11f79317e2d28d8e98a7403462992e70c6a4272629d00d0026005400880411cce4274687862b1932285a619c21318913076463909c983317742a98e3c94bb297413e4c13973a1a3c5f247d38c0e070460c40b38f1e0c3c78d80b30fa52b8637c8f69158b44443b14aa59fa23fa40899180950b04cc27382430f0a1be452b84911a3e2a9418c8e6920da45b2437d097033e1c1c39a855308fa21bc0394a718b5212b42ef90970e69287e00e8b53176a26c63fd8a4c92832b5c00e8af29227222448949278d6a1abc489cb61003a2d4a133cf6909ce408437c87811b2e078413384b691ab01b4354489b89022c22417cbe50d622ee23aecba1175619fc5cf475b8f0e29c205aca95016a1c4a36cc1ef047d1b4e6018bdc8d8b2e44404823d0b8519ce5d085931721161e7ef801d021b161c0868b8c8c833cc48f5835e8c1f2e2424c8bce81e303c40ce88a88c0b344471d8c6c8b0f043473c45519bfe200c33945138f0e32f2285c0a30271141626c8927011a350226bc4d71a81134631f848b09a21362280c88d1769136631f85a520fe31c2268c63f0b4a134426bc08d0382249c70744d19a82047c2ed80190d3e12e2245c5a50bba0b9c05a801918e248cc30644818202219c3108e0a88b719342d58c32889f193443f43a7a2462eea19bc5e722450bb60f08f6c84e7090c65a42718fc221b2129cbd117be1bec1df8f971c4e3aa4672424185fa27344eb8c0d025e23644f6825f02560cba11fc56317722f1433e8b9a847b0f545bf8631160d08e61be82fd0eee367a107c89b0b8d081e5bb8b6716962dac5998eb715f9052e0e0836a821701cc3728dd081cf2e6482c810d0b89024e02483ad04820be42688de3157a) (q (ReplayFast.packedGroup 6 0xc45f04cc386220f92620c7fb0ff21f443e787ff0ffa004464c843b231e06d440e87f10f8a107c6618bd117b22d84376846d06ee33545bb83051a1e10bc597876f1881343e5bb8b6117b22f445a48ddd165e0ebc8704cd58ffe1ff44e54cc38ff61fe43e887cf0ffe1ff40088c990876463c29f81b5103a1f1420f843508da330c7758cd5231a0ddc68783af214d343e3f887c51a261dbc6874d13918a2c8a687c6ed1a1e490c1f78a749a1f276c4f182810e9e311c7704cd586ee2db45a58b3311862dcc1d783b11dc62c6457e876f1b9e08b41204cc3903a06d423683a5214d328618290b51e61326640d90e108a221f262fcbaf118a2eea629c84d18931ef42ba87c08a971ef43e1854b0a5d31161ab8b0719da2c8c71d8b7f167a31140f78b91175e16541dd4c4586ae2c1c6768b23167a0e141008e3b16fe010c5df863f199a122c88d848d0b0130f62d885af010930e645c88bb1ca2070c0084c33847a38ec6784c2b872a33f2263c5530bb9110e22184c6983b44e434f80a082af19341d580eb02ad301633e8bba97f70ebc74a4ad9980a456252eca5d16812b564e78c8124b523ae59e8ba1160e42ac62288ea957b266445e9141150b1b3c00847a58f4a331252ecb3505de2ce2520c6990545038e0718084947b100c1ef48df85fa495239fc86b18560212087c73f134a04348d1818d021e488a395cb1d17262e54376876f0e311c8632388790c7e237c3c0830f017234f439585fb0e41075692881d494630a4c92646f38de63e22006c441087e00323d3c5ab0b52021442684b30f4d1f4e30687d30c1118e631c9200942f0ae410c47ab8e02152c84987aa94231ac45c84a0b97a22ef43588bb093df10d41ef49cb886a0042043c1d70ece021c56045b38b6a16cc04240898c22182c2708656810f070c7184085810a022404380108f571eac3af49158ae224520b6c16d0ced26fe4a490e092fb44fc21a846892931fe43c587d121912516121878b0dc924165ce8b2f16262d24648838524b1234606a863104020de417e8dc10e820f2a13dc7a10c9a33d40268a5d04f508261ab820884a70de46de420996c22f642f18b1304122e746618d11229a28e4490887f0f262e2c5978b4909160ddc5e88043045a1234100858084132d84182918f17b22f1c2dc862d04122eec7a385950cfa094c5a48e3b013a2e2c96f8bd084a719f42ca862d060a0dec20280671b421bb40fa825317c9233e2dc8893178e304c17f83ef11162acc5358bad0b0e3b4448a89a1135626942f3897f11b2284c44e90e1119e39ac1518bd9252a2eec79986f319561bd432d90731ff6234c29d8f48919f0bfc1f78323100a2fd48d448058f0e1c4a3fbc587175a1aac62292e88feb201440180108efb1aec5dc466b8e02200c70f8d610ae619ac8a78c668dcb1c0484246a796062c7c5bd8b8d07762e8a31ec3911f0116764008fe889231e547ff436783c20932099c491150a090c0998c65037e0dc4273836689571b3c366800c88e300d401b89ed150510761d68ca087f32524467816305910d1637d87d711421cbc184c553128909a62aa85d8841b126457f41a987260d02020c5d90bb615543534015881222940208015003a05a634b81688083102445188a50aae004c1888017008230a40398ead016e447a020c06d033a0fe200ac409114622942ab8013062228f41578d5300e60d140ce81e307f1004e1888409114622941df86e50fda064c8ca820d1a250046520877d002600540088041001a18f456a405d865e0cac0c482a700b902ae0218268801b0034520877c8063007c1c0822d1439003e42383010606234c6d389050fea1d1a006c00d23d203cc806877318a600540098011003a2b64018887713fe003c2ca84aa806300348f480f3201a399c00a8013157a00445fd400f81e6403400a8013002200348f4877318a6399c55e800f14062fec43b400f802a004c00880f3201a282c4f786ed003e007456c859d1c0222244dd800f2026273c455800d23d225f40188e670856308c055901114221bb43b9801f070208b46df8309060e06a46ab856508e210743fb40ab802a004c00880f3201a282c4f786ed003e007456c859d1c0222244dd800f2026273c00691e918ee0ee4640877318a626fc4be803103ea07e40558a17146200540088013060a272c007901305f6007446883fd1f9528c6733801500260044508cd51142102ae44486850a86475c2e184930e2a02ac44e459d8502273c00a80130022282c4f780f3201a00348f48a3120260e1c00782010b3928c600a8013002228c25fcc7d70df640c21aac381003e27f4606822d1e62108421183050bce32ac550908712090b0e4fe8c0d003e08b41c08a0318461dcc3a3884706ba0d640d686f30e96411c2f3842b06aa04040818db1119641541614a0b802a004c0088bf9183a343c5054c1d81e64a825fdc3770702091c5084bf981e6403400980150022285c6fa801d15b2165400691e901e640343b9801f18a600540098011137e25f40188a31202642741c3800f10ee19f44ff8c8105021f847fa91e711460fa42018ce5139614dc448906884ef1bb45fc400d81e6403484e800d118e1df201dcc0b114d003684e80f3201a004c00a801100762af400e8ad9001a1da417c827b04ee0ddc1d083ad03ea404c7de800f00ce) (ReplayFast.packedGroup 6 0x2cda395cc4b18e911762128be682331174677811919b5140e046808b103113ae32982b700b641aa18fcb1905fe2c5216dc95b0402372c3d782b396321dec5b140c7818e02120a3cb3316ce2db45b78b6b16d22d8c3578a2a823f32bc5ac8b5516a22d3426589271b51046622e811f103a046445d845710f9046608f82f9056e11743e887e9185a04646a9811f19de06740cc8193212e1f140a38ca9197a3ccc33d82b310f62e9c7358f3317be3ba40868501168626ec4d7861305b62ef45c99271080a414216dc8fb18960b6c5f8872a85b7242c67488fb1896184c855929509320b6c6e78ff085b72bdc3278b1a85670bec7758d8d076a12241f083e508ae10d414b8885002e049c159864f14be2b9c5ad8b4317822e9c5868fc1172d051e15b845d0fa21fa461681191aa6047c40e867b1ad6144c71983771e6604341cc8457076239c444f8eeb129e2e9c83d814717a22f1c18f8b9c828f3bac58689ad135e26dc640874f168642ac90282da8233117408f8827103a33bc0cc81930fd2354c61682b70fa219ec3f387c51c7621f443d8cbd06ee191c1cc8ced05e2115c44f8eeb09d6180c281814714d204648d685338eca1d7c0f6824c828f253c775847f028e2f0223fcb37240a11fa0a3cb4313e63ba45da8595080a20fc584411994e614cc7578011038a180408c916f0ebd047e676845d023e016c0a38833106b00441b58c9a906733bc0cc9097088211a223fcb951726310458e41479d8a315208fc45d0fa20adc0a38cbd10f6184c3f48d5319de066461690970cf61f9c3e28ca9231e11fc08f8647021a3ccc5ef92bd172e140435582fd0a211aae5ac92ad16a914467748e891c8e4a5208fc87d08d214448bd887b0ca6184c1bb811e8a2349fc72b411f88d236ac4be80111d8a14442c88c09023e18442b58c65106514468c78a151b1a2e145a182fd16b231645a7447fa31e1f4415b8ee910f61fa46a98cef033230b484b867b0fce1f14321864f021a3ccc355804b106a14042348dab12fa107c008858b10661fc42bc8f450a220bec83e8d0d08fe214a355cb49165e2f445ec8ce30d552856648850113e63ba44858ce90d8a2f2c41fc8fb18961c6441f8bf093272dbc5b18c5916c9051e6548146890b0bfc5b283bb15f9045e5bb82ff169100f608b803c863f37ac5a44147997a21f41bb887b08ba33bc0cc81930fd2354c61682b70fa2425c33d814708d2107c18f85e30c86016c24287f10fea10d4775894f09d62f043018503172e264c2ca8b3b17622c145be88d11641264e41f8b3f14163ecc45a8a1513cd20fe5a18b29040233845864603978e3a345ce45039076218464844eb96622d5c58b8b551f722d340a98b4e890b395c04784e913261d94382824c863f184c329831f1066140c78787650e0a180a18fc10d083e1fc440087f51e6639c421a8eeb129e335445a8a1b134a259c946928a828f21ec309887d0c8e3eb40a3810d090a213c42882fb1a0a23a418f8ac5010a13042728e570fe220043fa8f331ce21b440e2841f17be13ac2808f4489d720fc6608ba6890b13ac00d870310a6121456244eb89d637ec42687051b5a02126fdc8531c122b12682c84f25ae13ac7b6875f05c202024a7cb7111222ed2411c823173920d677491b51dd6242c674892d253e33c490d928a8a0f2cbc5e88b9d17b2253c3b786ed253e3e42159c2b30ca5117645088a319ca21f422e92da856f1e4c3f082b710fa117445143098612228215bc7e10f2620d443d88a111464b6c0cf8e8100e6141c15b8d049beb0b84169882c9333400c4cc8abd08820042163c08b058d37c63ca92f29b7706cc0ea4d499bb60ddc6f88af71e420e0c1878b231a92231c5978c8f1c9610f46dd4df19bb637c459149f585e227d26f8c8c9165a377620988a31ab644646774ddb86ee2c5479b838915ee2c8c6a488c7022a2cbc1238c8f1c960d926e8cd911175210e17888429a932c8c4638b2f191e10f41478a4d1002201c0a58f42841b08345804ac5958a1d7a1b0c36111491f7e2098e27190a30a43ef8d489b5f38dc008486f96723cec35a801d16911f76080837f135a36bc7b7433d8fba21ba078c33d01e137360e1836a916f104c67787e9104a22dc7724dc18fa232126d8c8a11efa228a10bc6ff042d1f6637c8e0480270c4c18a80848007004c3eb9063077e000c0cf87d881c303840424da39c12492a6cbc385026e04d40e491c49b2315ec1b54d8f9b5e12026c1c6fb0f9e3dd26a4c19d074a3f1c772486f8df61f5c1df88a1033e01cc15b886f20791f763ee88a117f3316c2a98bf89a47448c5c84d01863e0212275c4eb227a340268fce191215295e1c4837b17c633d45b049eb94ae1d8c7b691cb13d5343e3fe87ff0021339e5e385e30b72339c5dd867d0c2a1abc6878b8b1f32100c5bb841319ce3d1c5dd86af0c2a19f42f185950b723b042fe8bd9224626bc64089b90b86196c5ef848d0a322fe22fec7810bfa329a687c7991f7e32f46548cd58fee2d2264cd18f17a22f645b08b2f18830de466a40318f9e1f443e287f10ffe1eb43fe87f9103a1fec00881bb036a326421d918f18822f945e78bd700622d1c5af8bd7179e06d420f846d06ee33545969001075e2f8266ac2fd1b9e373462340318dda2d7c5f28cc316ea10bc596876f1b7e308c23683a512d2)))) (q (q (ReplayFast.packedGroup 6 0x1d943f3882519ca11b222fc399108604643c3811f1cd6333430985b9054e30b43cf87a1056e227c233846b19ca20a44128c5b114245942be867b1dd2253c5ef84c109de006c1278f3f1d124a548b4845e8f5f11541cc85b9185a04643c387a10f5e22846d887650a9e471c7a147af999a04643cf85b90ca633bc0e98119104a0e642dc879f0f42013c95a8de908d91d962dc8c2d114622846d884531c71115666681190f3e16e43298c2d023e3ccc3c38e6b0c260e6415387a1009e0adc3f8881b1042321474b88a3114219ec3b286a70ffa3ba44a78bdf0f5e3d0c20f8455116a4ad450d80c925b91ebe30980f7028a11ac20f8f45116a43ec91c476585c60b84421814506e51a9e008811108763d0a08fc1190f0e1e8402d8e4b023e16866478a4d12ee201c0a5411f82321e8415b87af0762168408c924f185a392c3b28011100e22ec2dc822f18aa15cc546894f0d4e016c3cf91a30d5a1e1c65782a71dd626ec08f89af020629723d7c1190f42493c6168e4b0eca004440388bb0b7208bc62a8573151a253c35386ad0ada016c3c38caf054e1e7c3b4865310fe24841bb845120363bac1fd88a50f8a19ec41f8bc08ecb016c08c8787195e1e8492785b9054e30b43cf82b722c2110440d88210ff622f48d186a7190a22844a786ad036e3bac33d83fb08d6047c94a837707621ebc419820c8d4f30b408c8787056e1bac7748e270fa21fec3dd85491b6117ee2fd885288532d0459383bb16150a9e6168961021a0d5c1538595085204643cf8c2d12c21a9c086805b0f0e1e8415b8c0906a200543188a2a854f04646168961056e14443d082a717e2168e1d285a1882622dc45142a792c204643d08787185a1f542148d81169e291c3cf86a708fe04343b4835706a20dfc021825f127e0a9c7658c850ec910a66168961021a3f641a881190f4211fc3cf86a700861e1c3ea82b70a22016c4118849107621043b48869199a0e64309916b058e03c43b2822f070a23841008a11159e2e3c5c889930b461684153893f131e286450a825f0992213c18b83191b4e2d9414a8429116a1fc45cb87d10f790a9e6168961159e04643d0847f056e144410083850f0e1f543cf86a7109221143b48893139e0a046e7871b06560cbc24b82a701a2017a50ac3850086247449f898f04be132411091d11b2d2846424859502a62eba4c9ca11171d1f565d9859517291a9e5be859516f114465d88595172511fe590859516390d465808595160908be038806d0d4a48fa078d14b061e22dc0788cf8831b2124422859b16fa2c845828b5312962eca0a8cb510b362d4a0a3cbad0b362eea081c1190f0e1a9c8c782fd185a1e7c3d082b702063c545738cb112ca26bc7ad8b71028e2e2c5d68bd9221e2f1a0a3c2fd161a10941bd845d1f5d040e17e86a702321e1c8c78a1506a20fec616879f0f421da415b814702a219ec7138cb1135e040c9114151856e04643c3879f185a0fec17e86a7231e28540a391a306a21e843b4818d1326054464c8f471c4e14420a3d1a3231e07f40a38b8b175a31045ec41479e6a10940a341fda40a2e720c6d18f05fa063458e8f71172906368d1918f05fa040c640825710aa3cd42b84103a346463c17e898f135e457c0c687d5133e0de46238faf06b20d6c52d8b8317b21adc11785eb0452089408181fc82a30adc08c87a10f0e1e7c61683fb05fa1a9c8c78a15234619ec660835113263d1c65c8ec91b620fa42a7850708fe10940a8837916362c7c7778b2682a33b241f482fd02321e7c3d0804f0f0e3ebc1ad802b1fba03dc0648fb507620544230c46103a2343c4184cb9a31e32e2660d18f0f8a1f444a78cb997be1446288847e942b30b408c879f0f0e1e8415b80a11d2e19ec3e287d1104a32e41bb83b114290d461fd81190f3e1e1c3d0896512d6273c640892d06a2028474b91a3244619ec3e287d50b86373c24c8b8286a30fec08c8965139e0d444b5892d12d226441408c810f0e1a9c8c782fd185a1e7c3d08769056e32c47138ec92346488c0c6867b07d2457c93787d51fea267c8f38f3d0b86141c7a8837908ee3ff2353c2fd185a04643c382b700b625849278caf021a1a9c4b28cb10fa21fec4738ec9117645841b58573082a439a658cee9129e26ea3eacb1b163e1f6c59346a780b630b44b081190f0e1e849278e4b05fa0fec3cf82b70d4e1104008880718aa15b42b9923b151a043465787d4951b1f4487347d585fa3ba44a789bb13b632c2353c05b185a258408681190f0e32bc3d0924f0f3e0adc45e88bb0af60dac40d88210ff606dc4508ee9129e11ac33d88ff06ee0ec44d086a71ac62a343ea43fb985a04643cf87870f421da415b8b3f1b1a2c945ab8b81179208b41bc886519822f4402d8961174604345c9861709960bbc21689b70fe20fea660c2b702321e1c5e488650f422c941bc822d19820d6420f8425113e2db2660c2b702321e1c5e48bbd185a2ec43cf8b8112ca25ac640892d22462f2c7d98f1521622e4a620c6170dda132c5288da90cf6389c4a74c2d82321e1c92382a2983b2cc458b8b4f15f60eec5a64c098f5e2d4a573cc1d19ed29ce4d7848094bf166c5da4a2b93e62eec5d88b7d16422c145b48b8f16a6462c5d9483396522d0c468820100ce2dfa3d7cbb116fa2c8459d8b0511a22e3a3b2cb3b0b2a) (q (ReplayFast.packedGroup 6 0x40a48168084862b1a3c4f342cd9cbe3bd45ba41ed80ae041e18e8d00815f213c1b881ed1a79016642386170996218c2ca89af13b60bbc65585f100b21d2435e80af06a60b3408341df8c9a21ea0d9c0f713d9049e07486990bb503b607583ab0c9a013c0768ded02ae06cc22d83c1024e077c18a84b521823e3c1a1445b82ae0eac3268ded0366116c2ae81268bff0bf437683790ede3e322fcc22d06f21dbc82e45b58b6a102c6188d53114116d645286a1185113a617e82011fb5075e00d84e715c1021e1cf8115010e21444b78c3c810f0e7c3238f8b17e613a40eb81c3010e213c4fd41d79b4a075a043c64717e613a47c581c313f6319418c831b010d075e0eb86071cd10cd60e1833489d719f424c877b1a7d11b63d083af14720be4324827b011e395a20ccb0706f62d5210ec9f1043a01c474042e796aa249c5a841758b4e05d433c91d905cd01a61d9806885631e3c1ce8883198e01345308d29056208720bac5b5003202340ba4313873a01a2129cafd16d62ccc9189183080903c618980f0836b11b423281b5148908d659e8bbd16fe094c5aa416989d6007475e91b5003a05a40f789f9114a193489c8235083113ae27585008bef2e9c5868d8f251916c645e8989102e168e22480108a033c0c5ee44eb929e493c2808bde892f0ebc61e8c690bf201a208cc01502324b2c275879310fa0ddc2d7884d0c0a07d480585ad0b4a005411f8591092e2c445e28b9b16be0bf467044978b5a169408c84eb201616bc42687930c0a07d443e8377092e17e42d88f170ec633b42d1445f978e2e7422f8bba8b473a8462f85a3118a117e589845f16c1168e5df8b0716fe2c8c5aa911b0eea0bf40f544eb99da005408c85a50b2232449128f67118a3a845838b7f09a32c8c1dd8bbc89572d9457e8b6316320eec5b6449799da16b42d2801502321644666887b10fe1e4c1bb8c91244a302424b88c5095508361ea89e70b8608345844497a44a125c64844ab90f61e4c6448c451779125e7b388c51d422c1c5b5823d1b41121617b82ad1f4511ae5888b9b17122d1c59683bb179d10a65828aff20c22c221fdcb11178a279c5cd433d9022204c008411993320cf42d285ad187a214442683fb023217dc36786cd10f621fc008876906ee0ebc724843f11763c640fa8429172e2c345a18b5b08bf0bf40334429960a2ecc5c78b7d16762d4c6698b2082330cf445e8441087e00447068b5b067a22f4220843f00223834813841f0b4a0fec2d6859117a6253c775886508523b0477488ff134204645cb442990ca2e5c5948b0d176a2d0c1c290b11c0e311a1fdcbbf07f64bac25543fb917a00347068bc0867b33342fb8c8e856f30145ce42a780060cf208ccb0d176a42c45a140f1861e0c540eb8ac4802b25841fd8429002a333430980f1054e30b408c879f0f0e0adc5c98b79171e2e5459b86ed16ca224417f845f1fb22e445c68863099638aa22fcc2d01e22e3c1fd8b65112210a415b8b9302321e845f88b370f0e2e5458e879f16f22b3c5238015199a0a9c3b48b0109d60e1402182ff0dda21747a888ff127e276c4e6895704c6455438d898513be0ba424b88f687f700540fec431113d047e5e48863174504765a088631671040e17f890a80b7132c85e87da802b016c00a80f1185a04643cf87a1056e0d5c7ad8b9316f22e3c58e8b4f171a1bb426590b913c224b4691405b802a03c408c87871eb62e5200ac01502321e1c08180f1228e2e5200ac103228e040c00a80f1054e30b408c879f0f420adc5c98b79171e2c745a78b0116ca3604376886506fe2244182894b19422e3402d81fc820703c41538c2d02321e7c3c387a10ed20adc081811d15ce2de45c78b1d172a2d3c5808b3717e236043768865070a010c17e825f013e24fc66582811376016c4468904823b03c408c8787023a25845ca411d9dd6040c07882a7185a04643cf87a10ed21bb44b08b79171e2c745a78b01166e2d945f88d8110ca0e14021889118b9040e07881190f3e1e1c3d082b7167e2c945c08bc917262d5c58484d110ca1c2c5d140f18852047c08c878701e2463c2dc82a7185a1e7c3d082b707f604741ab83b11e66468c22f8e971146228477583e90cf6141c3558f3502062d0496f8b34823b0fec21480f10b720a9c08c879f0f0e1e8415b8c33023a30742358eeb05fa028474b8b350cf63d8a235c2b702321e843c3879f054e10a408e83fb0dda16e40788c2d181211ac33d867d1c4e2f021fdc42901e2047c61682b714160fea235c2b702321e7c1538429023e1e842dc8c9101e230b4604888d18661e1c8c7890b252a33a440487af0d620fea214c1190f420adc2d1411d979210a45c1411186de0db47788017049d03c608c839908be228466685b9185a1e1c3d081111fb20b1c6d88c5b0a9e03c47a185ff023a18040088a450afa208423540f1856e04643cf82a702223f6408f87a10b720e643c3916b01e23244616845f1d2e3cd48d588a10cf63334309841f08761d943f88d0f1dd21f54505848512164a5467487af1011121618f922d0d622df42428b3a8fab3cd47a288b5245a286c50c89a50b864aa43d7c5b9093208345be90b11669117e3f3882519ca115660f846c822330b42dc822f0732333408f81190f3e3ccc368865308aa1ebc0a081450222452c421801108be) (ReplayFast.packedGroup 6 0x20ac416875f0ec20b4c260856b044200440628ba70c421abc74d8ca916b503161b280c482d305a400a8bdc82d3005402c8b2904662d0c5d382ff07de2f0437587871912344471d8647172e2e14586868f1a8636f44af816919d2083218ec2ff07de36f45e542338bc61f143c390f5100208cc8b0883482d32f04288801d23f9050606a850a818b11048bf40afa2ae114c8b1405997ba28cc2558bdd063a04a41bb8169253e35ac1ab8b851dd227cc0578b5b01da32bc5cb82a3176a1a146b582a3021a468c062830500160ff46178c21153e2b7c5d18bc919020162062d1a3021a4a544858499125a103a057c3571ad633347b082a3018a38240578141247902be18780af10a50316187929b018912ae594837716860e1c5ed8d6b17ba0c745948b43070e2f6c1bb844f172e4a7c5c283571dd227cc1518bb5021a1a145e58201093228245d3440f9eaa49c2206c439087600421b3c3c1174e249c5e0431d86ce2d6c5868b29070a2d0c187838b17b60ddc3e28ca9199a35ac3b4879f0c263ba425590ff122e088407b8061063a43f416383fd017218fc5e98ba7081a2e12030c071081e01840ea44ab887210ec0088d6b199a0c3c0ea84ab1afa327c8c280b908a616242e985d523261562255c30f043243f40f38c8b0bf604820eac30f081e0bdc0ea8d76881b0444265824514be42fa1b3cb2906fe2c3218ecb29161a0e2c1bf8bdb16b643fc87e8d7c84672004415856d1a0506e64008d36817b20043bf8f9f0eb237d41b34019803206e40994019817a06e400c42078fe6335a005c86b0016081c18e86432306175c3278afd16d62d941198787197a2ccc4f389ab11b232a4676840d1695002e103831d0c86460c2eb864f15fa2dac5b282330f0e32f459989e71356248c4d085e701aa2d9c309900b21de2d2c25e83770dbe002a18ec31d100a08ca18ec01516ea08cc3c3820716ca2dac3298cbd166623145bb801d10022da42ca8bf509561be487782671c2d0ace380831c840f08cc15986f90f023d6c57e894f1666402c8a68ced191235ac6888b4b1cde27ac1bb8b6723d608845b589ed12d624b42408b69003a081a159c94f1eb62bf41198b6d0f0e4534676887d195234445b182b3163247341bb8b4b1dd639bc02191eb013e08843728b70929f0e946b58232837f0e4c187836d191606fc80c4937837e0482470c1f51af91f7e36a80848baf1f7c5b2823316d600542898b750cfe2da400e85d710d618fc103486b991208ca103c2330f0e184c3268b711806081c37245d796d600545ba867f16d208cc28987870fbe2d9433d886b0c7e38f48598087206a3b5412586e50bad21ae11987870fbe2d94470867b16d600545ba867f16d2169c4358b7091c32384119491f8c9a379a435c31d10d614b469d81cb06d5081e2608221040d1f7e2dc8015246108ce119900b0fbe0a8c5b48b650f262dac4828afd013a21f45998eeb06ee019c0fa8d8316e11f7e119900b0b032d2c2c08b1904662dbc3c9914d10f634443ef8b630c9a2d9c59986b715f91f7e04e82328b030ebc73d823284a71bf4042423399da08ca120c2411b9d08ce5b78b6d16321dbc129801d16d208cc37685810c26193431f864916d62bf45b38b630b361abc02d90bb045a1fc45268b4a8b0316046668b4a8b0308cc43f837716322db45b7822d229a2d8c7ad892115fa2ccc8e680430d6e16045b3848d091508ce119825384a62dda206d1cd11bd094e5b588c5123d08ce49b8b6f16da1bb41198d310c9e190c5b38863113e2d943cf8ca9197a3bac129423396e22d9449b8b6b0fbe2ccc3b286ab1c922d9c20686ad04664a7c57e423396de218c5b282a316d219f48558fef13422d2c2f38399087a08cc70580f71e851f7e3ef893785462da45b2801516ea1a145b68b63093216545b7893715fa18c42e189a116e2179c35587650d5a49ba49bc01516ea1a141ab8b6b16ce249e3578a50923f00545ba490587623eaa47bc79b0e6123863808b70916f07ec414909a907f20fc4a7489f96ea0b3400e8d14908710f41ca846485070a0c2e1484181ee382a41fc01d236920ce18180cf065d20a64208845109216f2410c1c11019206e0be885280b71bb402d450b8a1617120d2c6190349003e41e800e902f1db448f424186fe0902349c8670d25204e65b898a8abb178c2ae405b90c6016a16dc25505b5039e5f480e68c6718cc51647af8b7230ca136c86304d91c2e0098d548b5f16bc3d7445d860a117235ec865188d1ade432870a8d671854359463d90ce1ada2d5c3191345125e0b98936888730f490841278b4e049a18dc31708850ac6187863c8303202c6dc417d8b520602072c31902f90216072808482df05bc042417382e6021208dc11b0109037e06f808481bb0374042417982f2021205dc0bb010906062d58084816f02dc042417d86360212052c0a50109006600c817c824700640914017802e0602099c01702f9048600b81208167021c0598497073204cc158435591220d52082c6bd020a313a3eacbb9178a1abc5d543d596f6218c5c1423d87aa08f45c847af9e5618223b2ce490d56383436780f28d57392445c88bd1022110407946058f3232a2300c879022222f205fc0bf024515766579229243e17bc3ed810115fd116e5f28b7516be2eac59687dd16210d4e6098bc6863b))) (q (ReplayFast.packedGroup 6 0x2bcc5358bd119f6080478a8be501a227544a1895f04c6097c1fb82210446373c5ec87870dc9088e16087c70f9223f44aa82e881a32e2c07a8bad165e0e9c5898bd119f6080478a850717ca010c5e3861d1a6a32544968d4d1ae613f427d85ff0e1e1f245e38b8b0b062f941c28043175a18745798a6b15661b9c36e8899027204dc64680cb01a203fc5b088f911ea32a446989010f0e0c04111832b18f635ea2ffcb8b165e0e9c5898043178e03d45d6861d19f632545e88f150a0e13f44968d3517ca0e1419186e70dba04dc64680f716c232a41cc878719fa2f64005811725a629d2283c4c1099605ec5ec4505991233343818bd8874f3d6c1d3445f895a07b21d3c0f508be39c45e38b8b175a18745ce801506a60e9c3c985fd17b20a8c2658f330e7e12342258bde874f00545f28bad17160e9c5e3445f81ea3d845d68b8b178e00548058be5074f24544d085e7100a094e5ec82a3074d08560758214841304fc26c40f586ae00541298b9d165e2e2c5898bc70c6e2f941a985ff16c2082419182fd01aa180c3c9845f00160b3428380f507de1be44af895b19d2284c2e589871139117e5898b6106fe07bc22f81f51b062f7a104c5ff04a62e745e38b8b162618dc5978b490a0a208c88583a5171602746b58bd119f62f648c782090dda002c1fe8c2e8bff094c2ff900b0ae117fe1cc825306a62e745e38b8b162618dc597900b17a233ec2ff8153a2fa054a2ffcb9d169235ac2828bd90172208c40c4505854603c45ef42539bc2169431f850510d617fc2ee8edb0916094c3c990c290d7141431f8ca68bff141425a84ad0c7e398443d45058b4a18fc2ff85051c1e18340e08d41183114162ff8505103f18fc6448d330915141631f85531c7a322428245ff8bfe12e62d2863f1c1e18340e084b88bff13045978cfb17a22d842d2863f1a662d246448bd91dfa17fc4ed481983ea1bb46e347f38f8a22723f5c0df0bb51c0e5b08bad0c4a1c0c42287419092252a381cbad16c20404265822d1cc642fc4db88470e9e1c0a0ddc1bb0265141e0058b2f16c22f641048bad10f6141c0ef864916261adc5c545078c26002c449832304120fbc1a982a3173a3ccc46792af0a0d15d63de87c10aea14ba07dc0ff01f62ff239fd0391f4226ba391c8b9066a22ea36fcba116aa2ebc59e86df160d1c4e39981e11f091c0e5d68b611ce24a42288c5110015099e133876086cf169431f8e3d06ce1772370c59b174d083e4e78c81041e1c6a36fc59b06f60bf42c046cd8b363c1a314c3172066169c4b1902d0e7e05e418d86771f8a0044370872283af1e040eb40f587de020a078c7011cfe004c078852d09ce03d413245e98e1a21a478f876b137e2f6210ac5e9042a31842ee8341095a004a2f4c3430bd20d1a003c0db000e4b42300ce9903dd17ee2658625191906a618781a88bd3213c538801284a71bfc12945d780e21fac2f445b183de002a16dc2db1a5512e66a092ab097217722d1c19b07c5168615783e28b03219c6b241038dda126467581028ad748ac57c837f166114d67bd89ea8a232ed45cb8b0d16862ca41c28da08a172f2c02c8eee897b2c1406a8b8e82371c0c08d439187222d6c6548ced199a18fc87a84ab8f0e0e6416385a0828f15ec0a54111861e2eb45ec8769073243fc48b81110442093c0f080f71db242fc95b814688a7168c45e43919ec22d6a1b3c5531c5d0c761c890c081db3d840ef87a101d90b4e3668a8480b3016451942878b2a352a106c01f0b36188c52c40618ede0bf4100832b12ba255c6118c0d1b7e22c435e405985a60a1c06287c511262f044628bdf003a2ed46768b2900b20c741cc8ca9087a3334163863f174e0184106800b062e1802030cccd0c7e33b44bb843d19520e6400e830f00c243fc0ad8111049e01cc45f801b1a72201c40f85350ba617542ac431d85a62c345e08287118a2f7c8a68b850c6e00745da8895018a3ba45ad831d16860e94490863f174e166c35786930b020ff4188843713a60d0218ecb5b050e23145ef8ced165245345c282d3161a031419b8ba70d6e2f4a169cf5b050f225c0628ee9172e0a8c5da859505a64a7c5e58b8509322f4c3b68bc10c523c4c4d7836722460a1c5d387a121b50b4e586831d16860b4c5e088c517be1e7c490840f8ca60cde7258e4d207603ca18ec2d30f3e2e143d08b29172e03141518bb50b2a0cda169cb97018a0a8c5da85951132225444b8bc1118a2f7c65e8b4305a6279c00589a1135634dc7288437204e25fc46c857b1d561974041801102ba2d6c0e08e14818b0c7487a8a0117b61e1c3e2882b1782103c062800a881f16c42b68c38818b28045ed8787018a32f45a143bb82ee301a1b2c85f1d490b5616a8010866f0eec5e5431d900243d2169c0c5146508ce4168ec3103103160628233172d031606281699eb62c32062c0c5176a007487a40c58252224c6768059018a1e7c5c28b290f0e3ba43b4832302d22e9c31f848b091a2f2c54e874121c508ce06287871dd21e7c5c2889319da016418e8b28818b224c676805916520c8c3898b0d23fa00740628bb5041a08cc5d38b851a2218dc6d08b9684674a7c8a68b0d172e18b46d0420d978219fc5a183ef05fe05a45c2929f229a3f8a0b4cbcb153a2f4c19b8956818b2f0400e8bb516861f143c381691002) (q (ReplayFast.packedGroup 6 0x3cc2978545232d134e64080c503ba0d4c26983b907de222c449823f113a01643b283ef018a0774640835309a6224c11f83b9111622743e2805912e2239c3fd84fb9176107c0e1858506d609fc2b987be89a7184c5dd8b9d10461a145e389e70b862c4c327857086a703141a944bd818a0a043268b1300c6295c63f81f509f9077606283531102031443482810772222c1f782ff20160c2c0ee8b5309a622743e28ec116421e4c05e837910fa2ecc19683b1066e12f45828b9f0d6e37da269c1dd20162d4c0628881061621a4449823f0c7e19346fb875d160a3b0459086b7176610665da87810df20cd66a786ab059334ec19a41dd91162204805828111260bfc164823f0cfe18fc324864d1536294c5aa8ba1160e2dfc2cd886706f626ec63f86eb03ea07745df86b71e022c8c3e788f683bb166c44582ff10ce26ec140837b18fe07740fa86eb07de422c08088810c9218fc309870d0e721e0467984ad1eda08844f6896b125a423c37b42c985020fbc44583b9113a1f14164879310fa1cc41bb90828593222c062830b20160bfc37586f90df60cdc65786e11375076e45d89771022052a0b3c3230ad62c5c1bd8af6818b031414083ef118a059c5de81db1b960b2459187a119ea077c20c42c9870a0de45838f6116a9076e0fa820109fa2c8a0b3c8c514a62a6c06288ab12e20a041f78793201623940ef8d1116aa39c45bf8b0717423094212810106f618942c28cad18fe277c84581db12d607d469a892d09fa318c8478b2311a6010c4948167026d031614083ef018a0a8c74f82c9118a2ef480590ef16aa0ec476b42c98502031415188c51ad633b41bb8a9d1645031626988ab0772320444583ef112608fc62f889d118a3a8454d8a530b2a1e1c27d870d0592031442f8c03174213841ab86c489f72ef437c850489a722ac62f84d31d3e165446284fb1ea21bac282c5950d0a2ef41dc83ef111622743e2828119021e4c3978731091a07d42e18dcb0c260ddc44244fb915621748c7900b1791134e269853e85931f1c3e4847912e20a0444583ef05fe3d4484d86ef0e22057c16483ed0b99134e455888b05fe217437689bb18be1654750447988f22b3c24f8aeb0502134c27d8c7e89fb28e43d083af05f21934324866489f707d403c807700ea0154028805319da2aec1008adf1b06149a269cf5b19da2adc1c28aba893f232456d44798772222c1f782ff093e22742698aeb003e230c4a08595137613ec56f847915be007c2ca89bb14de01e403b807500aa289c028805319021e543bf8acb1afe18bc37986f51fea1f2c46989e489f7007c140825710ea3f3a23cc4d315d6007c44582ff0772127c46189410b2a26ec37583ef113a1f1414087310e5e07d42468dcb10ea11e2269c49f1902134c56b859515b60c5455b83b1253e2b2c7218fab15bd134e32c8941096b231456d449f8d1e2b6a23ccc810b86230c2ca894088ef007454b447588ea3f0a1fbc4770cb640e429c84790ac2127c4c084d2835723b44778d27183614ec2a081ab0b910e9e6b489ec86a70074185cced00c50ba61ce8d0705450b3600e90e08583224c87042b780c62cbc1c38be284a716cc8e18f9b0ced088e378830b11fd083e46e88f91256234c23981aa82db16cc0cf819b02da14b406341d581be17720d4c01b0e1215d2090d10b03de0b3207ac6fb0e621cbc53e84b1094e15d2057c8eb172101fe3cc8cc480c702bc031807f16921e6465e407f802a2f9403180af178e2cbc698900b253e38ec309864916c248ac5898bad173a0d4c17e80d51e223f7479983ef0b61018e057914d17a203d45ec86ed165e1dbc03f8b49040202bc5e38af314d62acc5ce82a317760adc411801517ca4a7c589838500c618b485883030602371c4d389ab0936124c62588d911a631dc1fb88f88223041c42940f5815e3ec4057929f175a2cbc5e8807f169208040578bc716260e143108015229a2f945ce858700c60c5441e811705fa26840f78b610bce2eec1cc884119f901fe057807f0f1a32f2068c30f187e004a03fc0af00fe190c490407f815e4a7c1d28bd117b21bb4597876f015e2c4c0688b6106fe08b403f8649144501fe5d68101178e188473583a517b22e742c382a3056e42fc799807f1b1632044dd869318420ff400540d1874a02bc18780d121fe245c39280b5959202d2068c3a50876034480c811081a30c3c1d283711a7a1c9456440af965e2e2c07a83a7162603445a483a5013a2f4467d851317b21bb438180af131a31e46bd8221191643fc0df843b0223048438540af81a22d245978b8b01ea0e9c04e8cfb1626144c5ec8703061e2f1c1d2820f02b60d245e886ed175a132c021861d09fa13ec2bf848d002a14146548be5058e04441c8840d087634b43fe80af03aa06a403985d30a3e1562107cbd117b21bb45c58bad0c3a2e742c3857104a6083c4d740d1874e2c4c07a832301a2388c2c38b9d175a2e2c5e38ce717ca0c544d085e70bfa094a068cbdf01a23c545f240d181a21bec1918b2f17160e9c5898043178e03d45d6861d0446325428387cf1b06497453e848d09f61dd45ec82638ff21ef2111c95f01a21bec59783a716260e1419180f517161f3c6c1925d03ea29f425684b518fe002c3de85750ff2169c5ec89630eea1c0a068cb2f074e2c4c1c28b8b0086) (ReplayFast.packedGroup 6 0x1dd412c907722be12341ab881f156e2b3c15180d515ae3344051854284b301d403b805300f2014402a81391afe02d455f82b1074e2b2c3ba898f132a09fc0978ac708f22b0c1cc900b086249f4271822104b111e603a807700a601e40288055027235fc04c809506f230021d3c07500ee014c03c805100aa04e46bf8095012e1e7c94f8e3b19522adc9158ad3195e2b0c080822d074d0ac63098d3100ea01dc029807900a2015409c8d7f0c263334561822d10ca2afc17e837901320254565877504c224f463c8c0d06ba03dc1588ad306ae0464306887b09821e4c6ab84e285632b0c03a807700a601e40288055027235fc35b8617156e3d6c56740b589fa113404e807500ee014c03c805100aa04e46bf84e30dda1dbc05a8ac3045a2b2c23c8d3315b62b3c15182b115ae1d9402c84ea816b02d421e82b1896a2bca05ac07500ee014c03c805100aa04e46bf900b09c61bb4654879f159633343098769061e0e9412a90ff122e088423c82b11a6602d223ccad3244e218c2658909131904e603c807700ea015402880530272149a16ec4a50bb1098e1c38381157e0c3c561421f8ef221da09cc13909f6087c5778cbd04bb127c575421f843e09747ce8ade84bb098c12e8abf02721c0412a86e505ba07a412684fb15de04e4372822104b224fc23c8ac7062e1c040dc8431004a2bcc4618aeb0c020e6467e82b99d720062131c25d055a04e43728aed079a098c5078af284c713ec25a8aee84bb1fe455f84fb15de04e4380807900ee01d402a805100a614bc271826304ba0ae412c853b84421b9215cc93f08f22b1c2008c2684c7014c02a807500ee01e402881390a5e138c27d8aef18061b9463384830442041c12c8ac704fe24fa12ec05300aa01d403b807900a204e429784e30ff22afc27d8aef0e02098c1108259127e11e456383e518ce1ef469681710f5509661008099012a096412e8387070a1dec5758ab7253e2b2a131c1390dc9087e380825514fa14ec10f82b904c514be3e7852e8a77095453e813908961cb4297c70104c5141e2a487c089f704e4125c7010ff21f443dd882b0a8a09266728ec8827313ec283813906ee1dfc380825507160e041c38ab715862afc209914b22320c3c19f8c0b1cb63294124824b0ea6445a283c4fb093e2bba27ec613124104e609c84fb8f0e2baa09cc4fb140610ac09c44fb8ed221dc3c484fb159504e63bf876904aa026404a88db04c23f2411081f5027213f443b8a0313221da4380809501361fe43c48767203a2b2a27ec86909fa0d0c61a83a3156e18e4313914289fb184c428801309fa2b4c311861915962b3c282c4a50bb913f638085068273026404a876904c208847e4877f04aa236c029805500ea01dc03c805109c61c042828851002604e430984fd15a6141e27387670c122084306413981921da404a809710ee27fc50289cf190234d409c8ab701d62b3c28387c50e2a172c2e3867b0b2a07cc56b450581921da47e480950efe095446d805300aa01d403b807900a2138c38080970a0a21dc4ff8a05139e320469a8139156e03ac56785070e2a171c2c888528a0f23343c48aca8a0b13f461a9143159e18ac56d44fd8c4e186456780eb156d092e3808767101a0dc2124c7010eaa092412580dd002214a43dd44fb8c6a2b6a1b2cbb906ca2eaa25ec701155110765e3862b173908761d782f90f4212fc72a827d03c208721e3c56914d90b060318fd684ff001c03182c083bb1bb45d141978df61fec3de4007803a018c4b8828111160fbc17f800703ba2f0c5de8197078e2f0437d87fb018a1ef413f83c3083e0c848fa43c783ba001c5de801d0772222c1f787c50f9e3c0444e419787de224c19183b503ea372c1c3837d0712376c94e8b0705f2084421e8843032e10720eec063003a07ec00383b911160fbc19188c90cfe2f3444e87c503ba2f6c37d87fb0f7a29f4196c7972191077603188c917b60ee41f7888b00c600740fd867f113a1f1400388c9179a1bec0ee87fb23ea1eec190c57314da1cd2003c01d00c6001c0fdcbb711922eba003c70d0772222c1f78007119219fc44e87c500b21fec45d81dd92e21fec031928f1c9a12f2062c7bf04fe37641e140079126018c00e82810772273c44583ef1786031444e80070406372c1be8873253a31cc21e8f011a9e08da003c3b907de222c062889d003a3c0452983b907de222c062889d0d121a2c23c88f9121e23f44a688f50d0a018c5e1801f1536224c4b8828105fe1fec526929d06fa31fc19681fb000e1f3484584fa818b224c0318281178649dc59182f9003e294c54d870d08f225c444583ef05fe1f1402c87c90f8e1fec52690c910624a743d1878b1f0e0df45df87bf18fe1bcc13f81fb02be0f1a031c88b018a0ee403181dd07de227402c87c512e21fec3b284bc818b0d4c78080c500c619ec26981dd12e20a041f782ff06460ed43558f5b0eca45343fd8ced117629348b0841f0642059c1b5858514f20cb42b9827f019241043e140c58cf6018c26981dd12e2031227dc6e3137512f627d88b8818b453447387fb1176107c0e1858504fe1efc3938573216620d2031c4d3018a12f403144d3818a134c27e80639472018a27ec35303ba25c41dc888b07de224c11f889d0f8a016447387fb1176107c0e1858504fe1ef43df87070ae6))))) (q (q (q (ReplayFast.packedGroup 6 0xc5453b4003845e2a5c2cd8863006a00e410882df0bea26dc3a789af19022a6c14f800305aa29ec3ba8a8b253e453453b8a8f21620f0e65e8a7e85ab21f41bb8f77199211c453f4211853e2aac3b58a9f04221f3c553421184222abc14f876b153e1dcc53d877115160f0c559822f152e000c43182d5151e270c80286eb042629fc1e280390d062a6a1e2c22f152e0844557888907862acc2cd8863006e00e44d789b3137609fc61182fd150e1d3454187f11ba90b562f18619133e1a144d78c811b26123439b821314fe42ac13f8a77150e432417c843704c6201c7228dc284230a7c3b58a9f0ee629ec3b88a8b07862acc00188630bc600dc01c87e11142433c3758211151e18644cf89b318461d343f888b91f0622ec41691610ada0b52108d0050422354a1e1c29f154e076455587710ed62a2c54f88c3012e2aba14fc22f152e166c4318037006a00e414f8aaf05be17d44d789b31372308c6ab87490e962a7c37587f1154e1f3c4448a9b0f7619fc3a842df8d5e2a6a14fcaa7053e2aac1178a970b36000c01b803500720d1454f86ed077a42fa14fc22f152e166c00188630bc60b7c5478619133e49044d786ed19022a9c54f829f068a2aba14fc6190d0a0a7c6c9433191922aba16fca9b1192258455742a59e2a2a9a14fc48d0895096e4638a9a845f08bc65f8aae845f08bc555801d11862aca117c01d040f2acc0ecca9b002a2314557400390c600dc01a80390ed2000c55581d9153e355c4f0892d0f3e2a2c1038a97003a2acc54d861d0d6a17ca103c00315561e7c5458039006e1da443181d9153e355c4f0892d22462a6a0ecc0030f262aaa0afca9f0dda1da43cf87a1151629ec82f8385040231d4803400383b2000c53f886904762a5c2cd876910c600dc01a8039217e057c3768387153e1e5c53d40038006076630f8a9a800721a411d8a970b361da401b8035007242fc3768aa7153e000c55788c9153506b642681ab8dfe1bf40ea415f90ee366482b41558f061be427089250ec6143467981e10ade30f43e941399a2a22445dc40b590de2cf204dc293051605cc0b5852300e501f63e88015190a2d1405a8139013601f445141398fa2228c3fc87d10e021eec62d8ce4816b1f446428015179a22841df834519ca1e5c5fc409b802a1f445c388a3002a3c545cc849917aa1bb43e88c85168a100c5b98cbf05fe01e42ca88910272026c05a91b305f223fc59589cd12d904e6672854f1c4d02d6028801508062dcc6728cbf00f2224478a8b990b2a1f446428b4505fe14dc1f48bd50eda12643768a631556026c4188be323661fc47a888ff1096276c4e68975040e1d143a3871b098a0764101815f07f2109c1e2407d99ca1f4400a858d012e2f3404a8bd500fa2cac3d18fd2812f1bec867407d8e720054672858d013646cc5f1840316e632fc03c88911e2a2e642ca82ff012e08043b7807d000b23fc002409b882a339420187d10ff6476c62d916480fb080404b84f5002a3c545cc8ce5197e01e42ca840316e60bfc29b83e910ba223c03e8ba911fe255c19583eb19ca163400a840316e60bfc1f48f1517321f446a18331161e0324322846102a901f6028801516e6223c42e876f04021ce417f8b9914c6224c2f185931f4e01f447f8f5112e601e44e68957135e276c35d809b0e320fb46a1833122aa47b402f85bf019e0a7c7d483c3035a0b7a04dc051045a1aec446885d0b2a1dbc17e8379040213a448589bb11fe33a449689b5127e25944ab89f70bf2096c50e832b065e011415281890b8206aa04cc7a32191025e00a86ed17aa2f6c04ac789049501e600a8bb680ef1df45d54075a34608fc5d587d516be2e6c433860f0e7d01563c780538e02202c3af91770e45011e3108e9a8043014401088f1008d01460288aeb012e33b455d4051812e2aec03c807700ea01540288053016a026c27180950ed21dac571809915e620046818a0f05f245847628ac0812b014c02a807500ee01e4028809b09c602d404b8abb05f202645798941003a2b6c464813915de2b3c1178259012a165433e8abf1596352c3d18ab721f2378a1d3c4031d91026e56d809715761e5c4648aef01360be43f092db0717339445140b5812e2aec05a8acb074e0e2c567809515be2b6c4648aef01360be43f092db1d010e9e05a8acb012e2aec03c807700ea015402880530f2e138c04a8acf07172b6c09cc8c912c22bba04ac62f012902d656d8099128204e404b8abb11922bbc12c896104c602d455f426385f2098a158c79d04260cfc4278a3f0025098e1d6865e84bb05bc03940b5816a2ada04dc8c906c62bba04ac139012a026c24c877709fe21da09ccadb012e2aec17c8139157e0e241be8ab71586231c5798c8f087a392c45d8e4505a6364209ccadb012e2aec09c82598826307c217413991922bba051c317226d025e0518aeb012e02664638ada812f096457780a315d6025c1bb8263070e0e2c55f8ab70262104c8ad88a2812f09645778af312c22b3c4a08adb0cfa028c575862b00ea01dc029807900a2015409c8d7f0ee6026404a8097013621dc5018a050856271c13086e9045a1ab46478ac284b3028c12e4141861e28a205ac095012e2b3c2ca867d0c5a0502051c0a3002a2bba051c07500ee014c03c805100aa04e46bf8097016a2afc15883a71596) (q (ReplayFast.packedGroup 6 0x99e08d83a304ce214461e833f0416203a133c11b04520e8c13382d3087e09bc0e9807305d61192137c2d3087e0e8c23342678c8a096e30489c109ba00ca114c0dd03b1081e00c860c82bf037443482cc8277191455284e114d21834382925e825f04ec1a040dd997e00fc08d829901b9046e0348067007e057c00e811b006a0376209820681a308a41188b26818703741a0403582be019c034826f1902046c00e803f074613d411f914504b605fc01a8ae50ef20ce413382370f12034406180c913d20d0c54a81e10ce1030e4348be9025e2324061426780a2000c0bf8ae50ef2280c611801f0dda08b416187490fe213341678aa11a6e4a6201ac051000600fc0bf914510d208fc5f483a30f2a00d411b8773067209cc5dc812f06aa099a139c0510006451411f886917d207ec46483550186099e94c80c907fa37ba12dc86917d200fc133825a84df019c034815f023600fc43489ff04b62fa4133c8770f2a00d411b877302ff05fc596425b90d22fa45728877043e44bc0bfc8c91645046e00e803f0746007c32580eb1faa018c1a1811b190e455c25785dd0bc221342c8817d212e15248ba81e114ca4a643388305226232c44ff8877140240fa0afc15f197e07620afc86902be05fc870803f040f356c88c836083b321a4870417f90d220520afc3a310d2192c07580631c9d054e325811a825f2eac4ac8b9a8237018c7f04087910e244a033c067070201a601f8ddd2539019e01f8d4880c7004c42880eb0a09000e0018a9a8067326c008400380662aac001833080733a0445482f71aa5000e1528002806f13843c8839504e62b646c2811a806b1be40688df125c2203a001c003156600cc12d8aaa800700d45498003154643745534035803a2a5c54780331556007c2f18619133e26bc6408039150600d41c1837d070229dc53f8a7b007e2a2c01b8d930cf61a140988aae806f000c551848d0932337454f40358bc600cc555801f0c32267c4db874f00062a8c01b803506be107c5074039800643545514033806a00e40198a9300c6179c54d8069151e164c30a806680c726840018aa300c62a2c3c68a9b040e007465e8a9714fe35e454790b11f5a29da034c0031546018c6bc8a8a80c700cc5498003154600d401c8015155e2a6c30e81d9156600746b58a970b360b7c2f689af074a06e453f8063150d019e2f68d6705be11dc559403380062a8c5fa803314ee000c5518fb11516019c54f8a7b00d218fc54d8a8f02a6144c53f406980062a8c7d88a8b00ce2a7c3bd803314ee248453f8119070a417c49f89cf00d22a0c1cc8d1b151e18c406a83ca80d3019c0018aa31f622a2c54f877b006629dc1c2905f127a303449f8201006e00d417e88d106ba05fc547403380062a8c7d88a8b00ce2a7c01b8033006a021c32383c1150629fc17e806914f60de43bd905f040224fc04f8f5b139e20e463a8a8e80cf019c1cc8a8300062a8c3c0815f14fe0bf41338ab310c204bc43d426782be019c0018aa30f021be44008d1104cd057e1d28066825f019c1bb800315461e0401b8033006a184c31f8647151e29dc51a80d50785019e00190ef1545000e13e80031f5609f4097886507322a0a001c27d00062a4c097885d156621945418fd914ee2a6c00e8a97107a20e454f815f14f61dbc1378377072629fc100905f00ce24fc8828a8e84df057c53d876f04fa04bc42e8ab31536007454b80031526346c43f8a8f0c8619f45458e4319b20c520afc27d025e219467a8a82825f09f40018a93025e057c54f876d0ede2a2c3d28a7a82bf000c549827d025e1da46888a8f006e00cc01a807f10fa21ec54583770c26191c3ba8a7714f63ddc9778a8314fe0bf46e2412f80062a4c13e8037007204bc37586ed154e2a7c3e7829f0e961fc43c98d83105a21f4137809d02bd0ac645d88b923360b4a0afc07f1a221cbc398919914fa1efa097c27d00062a4c8f089db13c6273c097829f05620ca453d815f20be0e1486d8a7686530ac48f0829f153e278c3a789e1192a09f40018a930652220c18a8a8a86530ddc1ce8470862b000c549827d006600e418a42b1a3c20a7c54f89e1192a000c549827d006600e453f82b10f4a0ea454583159a3621fc54786131fd50ac613e8a7f23c20a7c54f89db139e278c0018a930e7229ec1588a830726346416a8d1b0c8607d45478c7515150ac60018a9304fa0f0453b874f025e00dc019803506fe0d7412f830503ea0c5214fc9e30e9e04bc0018a9304fa1ce401b8033006a0a7c53f92ef14f60ac412f81f505aa2a0c1ae8305062b3b6400542d587820e4c68d80b88563000c549827d078229dc9778a7b06ee0dfc43e887f0e422a0a14fc9e30e9e278469a827d053e2a3c1588a8308e20ddc1bc8e7b14f50ac613e8003152601fc5458033006a3f647bb8a7714f6035431891bc853f1d3c13e80031526346c1bb839908e109f6555825b1566000c5498aa704eb1fec706800d117508be1fe8311204e0b441694213873616aa108c21307420be43cb8ff304fa09d4108885b071e0ac473b804d02920ca2108c3a10f2e084c17c827d1fe6455c20887e318de1cdc37e865109620374026406580ca1d22001c22f152e166c43180350072084416f85f5135e320454d829f00062a7c3b6876f151629ec00a8e55229a3a2c5578a7f151e) (ReplayFast.packedGroup 6 0xae40124319a1660c6471e43eb9e2a2ed20abc445117615ec147911d038206f470a404f9d822c841ff8baf08222df41f58bb30eea10645da86fb0f9e1d945cf861d0996076c5a983ed045a2cec02791610f7615cc1b5404f8d5a013c3f88811085a052c0c681570219076e3b28e49087a076a20cc3ff0d562ed21f5c41907fd0b263c086f9059202063c08ca9197a329c37c8ec120062af41f58535049a020438985cf1e990fb61f6841116fa0ffc5d78ec116422ecc11688650eea2ed43e786ab0eca1ab45cf861d0d6e132c5828f5b171e08fc086873f085a12343f88d3709ed10461ff8ec111ca3efc03f8799160a2e7c65e8ca916762d4c0b3841105fa2e3c5d78bb9047e00ac78883ef0d5a409c00543ff90d20ffa208c34517690ffe5db830b175e231403c8bb887f30e6487743ed854e2ed21f5c6f90f0227ac3b182d31a390a9e42b82a687970994083408f8622437a045c08f01160daa1e2ce090da90d062a490e7117509c60ce841b068100e637c827100710bb637c82ed0e610f0e1bf86bc80731f846ae877f19ca00e21ddcb050d5e2c1a0b6c4730a72265c0b6431989ae136206ec31901b902160428dd320310ea62a9906709710e8e32683ab0429012e2598a89206e1e647dd85e10f4e012a157c07111a90856075821522ea05f2146c08f011620da0f8cbb111362d5a0ecc101190612020e5ccef1152354c17b81b4829b2dec3ba8ba48097053402541b780aa2f720bbc90f03b105d637d8a650e6905b629c84a0829f05b400d8177003a10d41dd81f1029e34bc8dd86970d2a0ffc2a382af055206dc0e8817503961192129c28d17b5072e870864910f23a020dbc43502ee053c69786950a8e0ea48dd414f83e210d41dd816d003605dc2d381b70786072c12985210bbe17641d1913f0a8e01b41548de7029e118a1e1c1b7086a05dc89286950a8e0ea6154897c83e310d40b681770b4e14b40e5910d224a0a2c2a3416d82ee041c0b691bb086a42a20b6c1f1020e169c0e181c11bca05b40e541f1820e05dc04685a70a62070c1f381f1092d05b60bb83e121521494128816d00e50aee15d823a8747006c04585a7224a0a5c0e58df90a4244fa15dc1770116169c92582bb224a46ec0e581c30746177c1d485210a5a01cc14b819b1bf10ea692581ed092d0e8e2d384ad03da216215dc1770b4e0aec256810703da314485442bb8b4e492c0bb84352152213c18884870f36198c39a82bb0b410e762d981790ced0e3e00b90e511fd0dc65e18ba91c061abc00e8bb686c323145d0435f8c9a0d564628b0681eb1f3c07a434f918a0c2a12dc25b12550d1e59c859b16750a9e7bf879b054d0d0e7428b94867f1a7c6a98ce50fda228a0eec1dd17490ce659c8b3506522be20afc21902bd0ca63ba832886630c345964329899608b4080862506fe398c85f89b7108e116218ac2fd02ce0c5457f8b0915ee132c3769292862b0bf408083150dda212c4dd874f135e0d742fd822d16350c5659286b717010c365d58b8916221adc5a342eb9a262cb2107c10106fe0d7a028d0f10615000e0018051041d03ee001805101f50b960288d9685bf000c0288ad48587000c02882c2801f0144001800e85af000c02882d680bb014402e40ab8006014405542cf80a2000c64e41a5800601440d242bd80a23f02152c05115e10a7e0018f5280bf014402f429d80060c3214cc003192509f602880031add09ee00186e284f301440018db484e70144001871e84cf000c028829c83ff014400181fe8123014400180908013000c004425b8006235a114c00311a5086600188ca83cf0144001890083c3014446e41d980a223e20afc05111e90566001897882ab01446d34149802a2d7a0a1c8c516a904f62368a39075e0be43ff864904f504ee1008c7c8273079c0f185070351046e2038549035103761b8893706d9030e5dc8bcf17122c445cd85950c1e18c46e34069837a3642033cb5316ae2d5458b84eb1699005e90e8b728027046c322829900d2019c01f83a310d203740af86a30026455c1fe8411002e12c40aa90e1046e09d42c68795069e37c428685591e0a3472035c139113d005e1f48869002e1e2409d884d0b3a438200bc01f10d243840bf823715ca4a6411682751c5a140400b85911c963284169806a802f21a4870823704ea140494c830515ca38b40bf822d2262163411f8645003e005c306860b09820b4c6ab91db13b6308c3e289cf077232c4501889d0e2e21dc2dd8b9a802f4a64182886921c208dc13a817f045a44c42c68645003e03dc089835d12ca25a43a78cb11846281c12d8877098230ec13c82d3002e476c0a185550a1d005e434801113ea4382009c15f01ba046c32283a310d2005c0618347002613740ac8149027a182c0ec86cf21c1076600889f50dad05660ec860b02b2074436b801105e20af20ecc8690226181c0088c9b21c1004e1d180c3068e005c133811b0c8a183409e81d900260cfa0ecc4a30a1e1514132833e8187099c038803f0746076410c80c30dfa37c2061c013018507660f181e10452037408d81d905ca0b4a12dc8451ae211fa114c0170236191412d8228802f099c0af80dd02360e8c4348851187a0cfc139801703a200cc870401783c601bc0ec80330882044c4f78017038900ce726803284e70764137ce4b05a5))) (q (ReplayFast.packedGroup 6 0xc1403180499a3e276c1a68d56808b1ab464d807b046e323c94e801d175e1ae45298877008a007c20f843700920c1494c40958882391203dc2370ee601ec0bf800d00220be4722407b846e1da429e8773192e0be40bf404993fe27f43798c0d054901163568044807f166c46490a1112600fc94e843d008900fe0948a53070600fc18282fd25322cf449a843703720ff473e88bf046e10bc3f8817f0ee60b0c43b403f82020e0c64d801f007e1bac022841f08822f9c008896b0e9e201c4968a070be221dc26087690e76310a022d1f5178100fe0808383003e16044dd8d1f083e25944ff917f06ba21dc3a1823680132dfc2c78bbe800b21a401f8ab100920e1c0c6861f17da2ad45f48613000a12942d4804500f62ef410080a10bba032400489d711b20ccc1f48cf680130124434803f1562063430f861317da2fa455a804500f62ef41008779000a11bc52984f517d602544239071001102565f6818d0c3e21a401f8ab1009200143098be9156a011403d8bbd0b52129405085dd019248bc5d790a10b3608041c3801f065e255c47f86ed178202545df4009908e0c04181871b00121272050c0a110d2063430f861317da2fa4022800517821c1c2d484a521c200743fd87bb0a463b72050c61317da21a45f480050b52129476d404590d22fa400285a917da12943098edb047500160248869007e2ac40c6861f156a2fb45f58be90c26028400280a5207e036c117909f014a155c84b87c50cf60e1c00f806d01d21a640c98baf0b3601145b583ef113a284c4ad890706562a7437581f5177a12cc3ca8732808b09540838139177a1fbc5188044827312cc3ca85dd109a1ccc53e83e481b721a45f480a1000a029401f8ab1031a187c55a82fd245a051c5aa40a58d4233ba002c869007e2ac40c6861f17d2001417e922d16aa25844348147156901ee25981ad10d900160c6861f178202840248869007e2ac40c6861f156a2fa45f68613003e01ec34f8d530d2e06a45d7817d0b3642840ea848d09662ef43bc8201014a1bac00240a58aea0ab4451407b81420124434803f1562063430f8ab517d62fa45f68613207e074c0be8045177a12cc0d58490808b02940be909f14a604a427a8779040201144ae813918961bac38d848d03a901161008779070e0cbc195818907ea036c486891104f6254c47981e1008a1f1c7fc807b0e31074e84f83870e1221b45de820102720cac54e83e916d628c42848407032619a40dd413984aa007c4348957041643845df801d0dda04e20d4c69f1aa61a5c14481a8814321a401f8ab1031a187c55a8be903a603a406f80a1047608543848bc08477063430f822f9a5a2f02050c2fd245a2d540508147a1c20e5c21e8c8f19fa051c45d4215809221a401f8ab1031a187c5f68be9156a074c07480df042a2ef4100887101920e1c12a801f065e255c6068bc1041608bc5aa88a113624382117c349040209545df911b0dda31f42f2835c842b1bfc4d441d390d2012412a818d0c3e2fa45f686130bc203ac2598bbd03a61bb45df8bc104171e243fc824b21c219ac00e86710a96357c7248c1483a70124434803f1562063430f8be917da184c2f084af04aa2ad40e982fb05fa48b45aa839712c244fc21890e11a8e283c00e89d91d7200647478d3c83a70124434803f1562063430f8be917da184c2f084b3177a123410087790e36273400f8961207e438484f801d027323fc2cd8bae81d721342ed40638b3642844dd404981d6063430f861317da21a45f48b2300c62ad402481390bc203a403981d304162efc3c8858d0a2d082e024820b0f462b72105c739003613cc3d18aac83a705f42ec413981d6063430f861317da21a45f48b23156a12bc03980e903a60eb475d40eb831a187c5918bc117da1e8c09c807110d22ad45f6804917d2184c0759093155a0f1c28a40eb90d22fa4075820b02f903ae0758869042a1c1c9098a80842b21a455a8be90416037c309886917d2018c2ed420b80da34b4907413990d20b34075d23f00c721a455a83ad10d22ad45f6804917d2184c03180eb00e612bc2a787a30a2d03ae4348be9031a187c11d82af00f33c545e0406381d2066475d403f831a187c4348ab517da018c01f8b2280c721a45f48ab501d6184c5f68063031a187c12a820b21460c7414d8079042a2a542d3822f0bc2425c09c8bc0845f21a45f48bed156a082c3098063063a12bc8ab420b90d22ad40098bec831b21a45f48961228901e630990cb2146085403180eb21820a6c54a85dd033e082c257807280d30e9449a9027045e01a469b404f831a2cec00a8bb907fe013c5828079173e2ed450f8d610ff6002c45d8007083e482a03cc3ff0eca2ed2027c357009e2ec494f8b7d1eb62e3c24c8015047e33b4590818d1676080403c8baf173e48843768bb307db1e1c967418d802a2ee41ff804f1762144c5d98cbd0f3e2df40c68b051eb60f045c7823f173e3bbc528805905ef1ab4355418d87fe32f43cf8b7d0a262ecc6768b2102520bdc5cf84ab10c606341948b5285ef0ffc2898bb304ea2ed203cc76900f232f459d4079809e33b41ff8b2117621dec5be87690ede2ecc94f8b051ad60ddc8a68fb1021a21a403c823f171e2ebc1008ce1037232a471f40618dda0de403042b980e20bdc14581a9238100961cc8cfd0862) (q (ReplayFast.packedGroup 6 0xac528404b815e2d52023c23d15fe2c045848351160e19f496f402996022c243768428801f0284025800f0a262d1c03a879f1736011c5e78be514ce4a7c5888fb1175647bc5e28f5d19da2cb4807861b0fba0af2007c0750f3e036c0258b9b00ee3b9c5d582a301422f14417823f07fe16540238bcf17ae1bb484a807502422f941918029165a19d43b78dc709264a7c5e28b9b14ce2c441fd80d5080a268438e8c790bce133c6b6800e805301dc5d5804b054608fc5e28b9b01420ffc2ca8047179e2f5c376909500ea04845f28e8b16220fec014840513422d7c17f85e716ea2ae407b8c2a80ef027c03a864300960a8c11f8bc5173602841ff8595008e2f3c5eb86ed212a1e7c09090db110a2c441cc80770809027e03a864312422d1a03bc2fd16bd01d603a80b91fb22f7404f804700962e6c3078b89179e02845f28bab00ee217c30b823f14a21cfc5eb84c102f502e60258b9b0142027c1ff8595008e013405c821d08d502e603a875b1caa027c5c4804b17ae01d40238bcf0eda0e4c37680b903ea08fc061409f80960a8c023807505d2027c91280cb873e35aa04fc07500961d6c1514075809601d41518805019501d604f80cb0142191c7ae804b1756011c5e78b89173608fc03a8a5109822f5c3c386d28197011c5e78b8900962e6c5af8ced165a2c444688b47013e194c07880cb054503c65e28047179e2e240258b9b16be33b45968b1111a22d1c04f86130c1e02845f283ff047e0e9472189a71896144c5eb8d89102e07d426a8b74813f3d3c04f40cb81e22f7204fcb5f162228e45c48047179e012c5cd8921165a23445a3404ba29a011c5c480cb1eb6027c02580fb863218fc40f83a910f5032e04f8b5f008e2f3c0258bd70dda028484a8f5b16222eac6768b2d0e820ca204fcbc50696027a052cd2d051605e43df831b0a56004204fc04b17ae028484a8f5b1622011c5e78be514ce33d46668ca9229a0e64596863f0ed22e248db8bab1eba010c139891b131a35cc264809f1366308c8aa8d570442089c06e80fb05ca2d1c64581bf0e15027e0508be514ce2cb45d58f5b1622012c5eb8273127a42540238bcf0bd60d942f9859f01fe0554052807b17b9012e0238bcf19da2cb4025877b1af22e22025c04b16be01fe3c38ca880971e1c65e8b47008e2f3c10082fd1eb62c441bf80a117ca21843c3914d1a222e245d580430202027c29d8bdc808f01fc025804717ae1e4c8058ced197a2d7c596887d07620c32023cec1165a0fe45af86f90f02028402383ff17ca01fc5d5885f00962f1465e85fd03be2d1c4f5856b162208840ec404781962f5c37c81190f26077c588807f1756012c5c48bc50c3a02847ae8be510be402c6768cbd1ad62d7c5a389eb06ee04041108d8b008e27b426089671ed2154450d87f105762a6445a40cb82321e4c0ef807f0096402c6768cbd01950466151807f009617f203fc04b0f2633b403f86f90a260d5c08c900b1912075c31f8c6d096e07946ce407f8f26436c0258b8919da2cb45eb87750f262c448058cbd16be34445a3822d17360bf40f581f51b062f72025c07f0096144c5a388e523de2e6c8058b5f175602845e28f5d1e3a33b494f8b1108b61b64788404b8f3232a47df8b5f175602845888bc51eba34c432482a31736012c788809d168d012e33d823f0c92012a055c01d0e02202c3b0875f09be136c2a582d918290286055900f003a02ac0508bc510f6190c324864f0faa2eac11f8b9b16223c4406dccbd168d02ae3cf80a1978a2e240508bab0c3a0074027859b0faa02ac06d8ec11caa2f3c09b8bd7240e46dc3b686ed10fa33d44db8db307661d3c3f88dd9231104de0db80db8156036c6818a0f1ad6499c22b8ec481b732f40508bd710fa32a41d880cb86622d7a055cbc5171202845d5861d003a013c2cd87d50ed21e843c98787165a2f3c5eb86ed236e016c6d9822d0fe229345af40a5965a2d1c33a838504bd02863b28bdc812b033c06b815e80f70a8c2d38e1c808b1ad4357830b003a013a015c03f19da224c01f80451e660c2c462807b197a3d9c04a8ba111660bac0508d79253e07bc7508b07001648b41c292d3005630dc6549048814300fc03d80a119520b9a050c03f008a0c2c4628b7f11260bac799807b197a3d9c04a8ba114a60d2417e8379014207bc7508f790bfa002c5de880925a62a743bd8cff046a257c44b87c70f921bc4674827c8143224c01f804506160bac03d8cbd1ece0de417e83491e66231404a8ba10d821afc52988ad1166169c0ef887b160e184c0218101195a25944b4896b05020b042158d35125a3a9c0058137026a423c0a788e9039a032c3fa892f0432079c11281f7057e097c126877b0eb2365204acba1177e0a8c0ef914d19da32a45838b7f05d61adc173407b807e011418588c517421b0435f88ad115e22cc4498f330d5a1da43c3879f048a1e843c98bbf05462dfc175858f1eb6132c4f089e3160e32543a78625015608ac10782e7072247940389150808b00fc35686ab008a2e9a006c8bd1172201c0064045807e1ab4355801d1c26013a01fc8930d5a0dc471a90e1000a232400e8baf213e00fc1dd8d030d5a323c94e801d175e166c64d8005003e08dc03d804506fa0e0459e8d49006a084417c8b7f1eaa025426586ed0022201c45f84372532) (ReplayFast.packedGroup 6 0x7402788890b2a012c3478ba517922e0c72189a117a6179c4bf88e70ff6157432d88bb075614640e18835001a1f143dd87bf1dfe1bac42787090552434c1e68d08801b003437591191b35000e04187650002020c1e087af000e002c72a805500ea007402788890b2a012c34785b9000627cc774805900ce0c140068865120e23fc0148cb11426268449e896513b622742e283f1008e02ac58d404790ca0c14116837f078636fc3a4835d0842108c2b2812b05320982006cbc9164e13ac5c14003813a00060018000800f394472682d308a5000e19b80828003000c000807500aa32bc041801d009e22242ca804b0d1e001c5a88ba31672077417e88ff253e26847218b7a800f0004001807500aa32bc0158083003a013c444804b0d1e1854006804700ee448c4d7800700163584285407791121654347889316b22f2417e8e43093226844d2929512fe284c3758e2d0cb61fec6b085190f7619543f94047995e011c94f8b82808f4a7c00e804f0b2a2e045a68a43008e33b458d40478c2a0de4057400d96822cfc94f8a511669000e482800180ea0154657802b0106007402788890b2a012c34785b919e2011c0008b31168228dc59c89f7020226bc4db8c8113721d3c2e285c30cb60334239853900061c347608b1506520dfc116829f060e0d72001c083003a013c025868f111200ac2ca804700ea00045988b3913ee26bc4dc865b0b7233c464085c30a72171406980cd139e28dc02a8b41195e4a2459f89bb0d260c1c0018ced18ee2c52000c0470b7233c403a8055195e00ac041801d009e22242ca804b0d1e035485889a1135631e42f3897f124648a432d865d0a32057400681671b4200040058d37086e409c3f8808b1b22068c05c89f70e3a1acc7fd8b17099a055403b8b570ede440a03bccaf003a16e46d1807681731fec5d34077803a013c2ca89f70e3a487c260807715a2125c25383ca801b020c00e804f008e012c85889a10bce01d4760800d016707c45d1400d810600740278047009642c44d085e7005616e403a868f11120ebc2ca805519e248a465786ed080a38fc17c800d1a6e10dc74e8d90808f01d402a8caf0106007402788890b722bec5858af905fa02cc05c8bfb008d02e676080b395f228bc5818055161601d457d85b919e232bc0158083003a013c444859500961a3c57b8167015e2c2458680770ca62202057c2fd04da1bb41e48201137623ec42588ff252a133c49f89af13b6312c46c89a1093618f441991e703fd01563c380b917ea20142dc80af19e201d4041801d016601540dc851081671e1c0578805016502e605788050b7232f4490878d0ca502ce2dc92cc815f266404140ab9c862c9203ac0750196036a03ac0af00ea16e40618ccc80eb3334041839f00ea0fa421e846508ce0be4178814512ed01d6666864f01e2290c0578b7b170604a403a86130056020c00e804f11121654025868f0b72224c05980ab1702002c37680c5135e40e426680b914262834087890712fe088c05382ff0d020a744e240f1999a193c30980af0056020c025868f0b7203c407a80b324e226bc062c3b9018903d6078808307d20e7c055800b07de02cc59f843d1aa2119c187812e81e301d4057802b0106007402788890b2a012c347870d1c8626844d2897f14261974055800b018a0edc47f8cf51dd2076c47340c5803a013c44480b9913a26c402c4075999a184c057802b0106007402788890b2a012c347883d0172047c03a80db0c9e0f5424789a1134a25ec4bf8a130156196c44e800b0a321f1402c87fb0189036e66680af0b72030e016865280eb02bc04180c301b601d408e40db87d20c3c1c9843d08ce36ec6a840c3999a02bc32783d5199a193c1f480af0172047c04188390c260074027859500961a3c24c80ab19ea002c65983ef1b8e238408e40b9999a02bc2dc80b30c0a194a059c39f1f5502be04180ad851e39346d740ab82ae49ca054cb3501aa2bfa04fc0a9030e0592041c34f009501de00e879901e901d61f780a10015015602a80aa809701d471d80770b720a8c2b18673005601d43cf929f197a32a4025407780ea1e7c1de85b90106013c339802b174201d43cf929f197a31342a189a10bce01da041c5b90ce600ac5d0807503de144c0058b3d09a626bc94f8cf100ef1e7c94f8b07135a32a45aa40758b7201dc1d880751ad60a8a03ac5b900ee158c1ab809f061616e40418809177a2f045bf91a3174200ac03a885f0f0e433439f409f81062ef45e08b7f0b721d941f680748107241403b40758b720a8c5df856300e901de03b8b3d074a16e411e8b0716fe427c529809d124235ac6768bbd101227cc32982a3177e2c8c02785630dda010c2ca86c51b8e31644d089a703ea07e43e3805913223b6416a855f04ea386c005899d231e0a7203bc04d0b7208f45838b7f064602bc18580b3009e0a8c0f7800b245a0fbc269891d12ca020c5aa900b013e2ef403b8b23108a4a9a041c3230b72013c0f7922d00160354430837b0106165c7b784251e62255c110897b097e30945918cd1030a02b40e6812d126102ce58380d50b7208f42ca854300ee26ac80588d916aa237c0fa8d83178102be2dc801d009e165403b840f1101028669b839924e6028c67e857b1c21027e0598653062501de0268b0716fe087426840759742)))) (q (q (ReplayFast.packedGroup 6 0x37e0188291017603cc01287e5023e0a2c07583e1033e01cc2a9881b0e0205f477987df242e037c2e98d371c520714368914d091502ee01287e50062047c14580eb07c2067c039881b0f721c047798003011a047490b85d31a6e02ec2bb80fe823b05f408e80c681d700c401287e510361c043dc817d1de6047c148828b02de02dc0b980730022046407585530a9e1774324812081d700943f2881b0e0205f477980b700620a2c0b7807302320a440b980110f72047c07585df0c921534090c4ef0afa22ec368411f85220a2c0a79151224a00442b98fc5073a0f748194031804a1f9401880e3109e473c08340e39de605e41f34031804a1f9401880e302373bcc05b83e681c7038c01880250fca05f44278311020e1f0c23e85d90c9a379c81285a281c70094608811b01c6302c35440e3a27e13e2018c0e30062046e2ab85490f7d00c601280e3182200c2071c0250fca05f42ed85df0c92117c393403180e6147401280730fca05f442786fb1d621aa407585df0c921c9a012c02507b200c4779817902fa015c0b780b707b60f3c06191c90ffa45346768d2d0e4e0ae43df86cb0bbd00c601283d91de60f6c68b87090b4e06ec03785750062345c2d28003086e169c78a910b0616003c01281bb07b2056c069859102ba107c0068c6b0a323ccc33089bd12ce23147b38f5b19da2c1c5d082fd02ce2f9a012c0251a2e0a4c0718c530185038e0128a31080234b2050c293212e046a012c17d0142009420f80031e2a10dc007830b2216047c08880e30dd611442278d1b118a1b7a08fc0c31de61c1c29483d70ffa1f0a071c003086e009421a80c302fa041c0f6811107ca1c0414587b10f721ed407180c71eb604948a68366823b05f408c81250c9a131c03f41198c7e3062071c0e3242e01cc05d856d0aee04642e980fe823315642ea80ff88861b4205dcc71229a16248e940a186223bcc1fe91c9146202ec3ef40258b4e345c2d380c3237e14ac34a91250cf244fc14580c507ca213c9434003862e028400185a701fe3bcc159802481ff005400780a106920e42001c00301fd01fe0be864d0fd5000e03f80a1062e0d246768003072102860fe800f0142043e0008ea081ff07f400740f18bb2247c2ef40e786162f8a070c709152102c626e801080ab1fec02a88ba809f02c45d98baf009e2edc46380e71776340c507844106d619ac5da40d185f21e2c76240b181ce013c5db8baf01622ee406880d9118e2eea06cc403086e22f445d8d911f46207474b40d181622ee406883eb171d03465d7804f176e034431a80e11762036459d80f122ce231c50f8bba81e303845d880d1093227f42f389ff19022ebc0278bb70c6a039c5cf88550db60bba068c0b11772013c5db80d916762da417f80e117622ebc0698b8f0c56039c0788bbb173e2ed45be8739003e293c50f87d10ff60df40d29167013210840688c0e81eb303479840f1975e013c4638bb681cf013c5db8baf118e00cc5dd40e181622ee41b187e11146339462d855302ea2ed206dc33f06c503665da804f03f637045dc403384de43b401940d3976a013c0fd8f15177103362848251037a064409940cb887a091c0e08074814b05f416e80a4818b0b8c0e1857b0021026e148828b0136004428f909104b9030e21989ca81730be41d084648163013c0fd40af97b200745d940ab976200745e840a582fa17642ed84af01c601ca048c14f03e6041c0bc83e71f8a0a440084087801a2d744b0929c80ef1bec3e787fb0561003651d809115f633b458b80ab16b201dc0578b570dda1dbc05c8b61003a2d4c5aa80a516be021c33f80c30c2618fc3248b51195e0b9c0a88b4d0996448c02d80431b5226bc4d98227139e26e44c88d750cb619746b98d4d0a3602c400640c3814a2d7c04380af01722d845aa801d01562d645ab86ed00ee024457d8921229a2d6c13a8b4d1ac22d4465782e702a218dc7759134814b029403b40af815e2d8405cc01502862d7a057c077015e45345a640af802a2d7c5aa801d16a619fc043870d00ee16e40558b5919da2c5c0488afb00861dd431b87931a222d440a882e70996448c4d789b31372264432d8d4d02da24ca055c0150f0e2d7c5ad870116aa231419a8b60814b3c545ad40919eb601de5a78001029101d66e88c8e80cf3cb45db8ba90b360dc44488bc314c60fcc1f783f11376242c5a289af19d226d4240910f0cb619745878b8702c6054c5cc8be901ce215406c853902ed015622484470022201c3e88c550ae61efc1e688a280970eb47634047990221145cb85c30b8a11d424a80950dea2f4a014c8c71781009618b814f0b4e345c68786291de62904052912480330ca45e4400d8452266a001c399086200941b7836d08020064128831b049d0006000844d000216e4001800d11021e4c49d400d8b72000c8d1807500aa32bc01580830002395400e804f009627cc00680291dd201640338077008e002a03bc059111216543478ba7060a36a413688ff1216132c4e689a1125a26d45c08b1b23ae361c05386810121011e0418069000100a600180830002395400e85b911ce1fec45d81c3106a00a46968047078a01a46a24047909e1c243838a1701c2327a014c8e70ae61fec45d87bb0f7e3bfc38482a900d2434a006c0550106000472a89f30b72000c8d1802b00ea) (q (ReplayFast.packedGroup 6 0xdfc02180070ff6458445d92d9083e156c7d7896512d209fc2158c231672098412f809d0542077414c904b0e8d00260128ba702d218fc11688650006002c094837f12422d0c245827f09b225940d94007860a072407e842302c20d744b381ae800700240038ba719da0024594806100122f4c00a800f000200245cb80091eb62c348a68003001a014400486b71709014600a800f001201c4034805080e333b400a800f000201840018007195e00347b38b41166e2c5400e8f5b229a0d1c19c401b83c60aaa003c015001e00040048b971c76001c030800306ae03ea003c01b00120054003800f01062e5a00dc07100361bf4256807f07460b2c3c98f8480ff18fc03885a5095a177476d86fd1e12379a038c5a52496169403892170c7e177408387571a2101c631f85a500c231c4306857711ca13b2037c6f905da27ac146824c80c3002400a800f0372014202bcaf709022c7a020c02b0d9a2e82018c001004b005400740099ac20c2c00a800f00023a7c2da802500ae05f412885a70a120644099808d02ba028406680d30b220104018800f00c21aac696840700123d6c4814009861600ac44487f10a3229b433085e1137a19244ee88c50ff24974004406180ae00940be8293011d015e68b806100ae00c40b98d0e80c3015c0128ef30e0e0f7403087c108fa01bc608902280df015c77983dd0e0e01843e0847d0a46345c037831101e216d4354406180ae3bcc1ee802500c2304469640619de60c4402b80610bbe17640c7891e80c312a40308073056a01fc03885da80ff3bcc02b83d3004a193410d40618062015c0b58d0e80af00c4012807f1de60c4402b87ad07c6425c03084a90a8d01862ef85d90336247a02bc025006201fc7798d1700ae024403085dd0bbe16d405240618952018403940a58c9201bc0208ef3006217443548523079615e43fc84f081230094018807f00ae01c677983111eb6379a037c11f182d01b6462800e80af0094018807f0e0e345c020800300ae06740748195012202fc0364057804a00c403f805708fa1edc60885de80af0094018807f1de61c1c02087c107a2015c324806f03020cf440884f104ca174475f81a080df01040018025006201fc38380570c9a02fc68b87c1023e3bcc1e892090da201bc0d081cf1a1d01be2e88199079607142bc80f280af345c012803100fe1c1c3e0811f0082176c0cc805700db1fec36881c51a1d015e02080031e9e048a020c031004a000c2d28d170082015c036816f00fd01b62d2863f1db601bc38384a5095a11f423d84b92412183430481270b5e044c2bd86d680af01042d28d170062009402b8073023201b4038807f820e372408840718b4a015c03981191de60c441ab8de680db02dc77987070a4619b202bc0410b4a345c31f80250516015c2ec8e3d02360186427810708fa47ea02bc0250b4a18fc020805708160a2c03880612152041c60b86a880c300942d2863f0082015c205828b00e2345c1e980e30d51015e14583df07c6213c08391fb182e120c10340418b4a18fc01880250f5202943d690791e1204441f1804100e6302c02b80610bba0d5c81240618c7e169423d86090cce0aba02bc63f0b4a176471e847b204a183409f887e808301b460880408063009400187e502fa00c41458057109e041c030863f00fe02940398edb094a12b423d8357097102962ab826880ff1eec5fb85231db601ca030c03100ae0f741e8810706220bec42780250fca047c0278291051605f4001800d1e2a34dc007830b221639c401586d100c2184c324864d017e01fc06485d51bce06540e280110a521eec1e584c109ca1f3c67689f3014a2ce45d28ba3163e077409d407f8006015c42780250fca05f4018828b023e041c1e880610c9a02fc69b86d107ba0a4403f85df01761eec291852900e642bc07940bb804a1f940be807f0bbe000c02b884f00620a2c08f810707a20c44030864d017e19243098d370da23c54007802b1ce2442c18583dd05f6013c148800d0f8a1ecc2ab83cb00e613040cc81c5002213943e78ced13e6029459c8ba517462c0c58f822d04020902052c59b1b524a2418a853e80ff00943f2817d00620a2c08f8057109e041c1e880610c9a19243098d370da23c54007802b000639c418583dd05f6013c148800d0952174423e847b17ee01cc67681a1049a073c3b380110afa209c232837706c2166c2ae8121136e1d3c1ae88c52235018678a807f09522fdc03080730bb6066443d882508d101fe2ec8edf0aae15243dd406189522fdc0398a49104a21ea02bc0250fca00c408f8291051605f40018ef31036015c38087b901d60f8405d807f00c217642ed80a51c5e153490b831909de34dc71486d10afa071407940618b6a18fc00780250fca00c408f881b0e02000c77980eb07c20fa4375817d00ae003406f80c70fbe34dc185811d02422ce45d28ba319da0182090c10106bd047631f86130239037e31f80250fca00c408f881b0e02000c3098ef3017601fc07583e107d21bac0be805701ee04940e081208177009407583e107d21f9440d87010dd605f402b8ef30062047c145819f1aa601cc2a980bb01be031c08c85dd01ee052c309812191820476185800f0056000c657804f004a00346038ced1ece222417e80ff174a2e8c030c061163d03fe2cd92b30bdd) (ReplayFast.packedGroup 6 0x1eec004801d0ae6022c536927a801b000400e804f1752166c1b8800717c23cb432d40098f9e065a003c0070a02007475e4007800e442c3fd800880170df45a34009800e002445d910a8013001c03584372215001e00082cc80072f6c000c009002a3954003801d0616000400182ea8003001c00e8001004a13d41858015001e0024076835480070034015822d00320094003801d0012027400080031a660c2c0058425074a35ac735806906fe0ca40ee8ca08057001c00e830b002a003c00483a51ad614fa00cc007003a0c2c0048e55002a0bac003801d0002009427a830b002a003c00480ed06aa21244228007003a0004012830b001a00246998015001e252c1b0400d800e00540078009074a35ac72a8001001a01ec1c840078012000400a800f1a66013c003830b0032166c1b0401980120e946b5800706160054007853f000200246998007061600540078361000e0c2c00489210c2632f43b48001002a003c699802b074a35ac01284f501da395404e8019001a014406e822100b6463200cc025099600040048d33074a35ac735830b1242184c00a800f00560274034800300160c146d488c50dda2ef2003c04f00120e946b58001004a13d40768e55197a027469984ab001a32bc016859b000e2c2400c8b24805b000401284f5001203b46998cbd1caa12ac00683a51ad601c2003c015001e000c0058001004a13d400480ed1a6632f472a84ab001a0c141d28d6b195e2484309802b013a001c9148b0b164e2e944d789b706fe0404658874f06b61fec6ec4007802a003c000802509ea00240768d33197a3954255800d1242184c01583a51ad601a4001800b000e1bb426581b0800300241d28025005a005404e8cbd1caa24846b5800f07821da430982a3000200ac0868b9117262e345ca805b044236040a0834e805b00c400a800f1d42002401284f5124201b43294009801200b401284f51ad632241d88653066e0184016c0090006002c0218f5b005a007400a830b001e23143c38d6b19523d9c5d08b0706ee00341a9896508b900b6027800917ea3d6c021802d002a1e1c6b58ca9001e0ddc037805300b22d0c006804f004a000c005827f135e015c0208b0680af000c005827f135e0fbc006804f004a13d4034867f00ae0b6c059406f80121e1c654800d002a003c7ad8043004a000c005830b1ece231413f8b07135e0102022c1b51151010e004863f191100b60048781004a13d46888ca9005a39c41648d02805b009427a80090f02077c6888ca70c2643bc1bb8ca9001a000c7758ec10df227ac110802d0086011401284f500121e040ef8d1121de0ddc654800d00063b0437c89eb0442002c4348a1d0c82039c20f8080808b000c005896504fe036c0074043967202d41a38af910ce27444d6402d80121e046548ec1004a13d468886f913d61c4c256806f0442003487783770006002c00e801506161f3c738800f143a259413f8b4280130094016801d002a0a8c185800f19da3d6c0048043201600344628b3d177e2e840228b22808700b40048015001e01e443d802b008501e60168015003a00241518f5b19da003c185802500064adc3568043199a00342db8f67118a0bac5d080458d6e2c1a021c02509ea00b41518ced13e6005400e80091eb6003c18580030016184c2db8f67118a0bac5298ba1160e2ef41c28a9d099609cc4ab400985463d6c01284f50c7e207c68d8d11199a03bc1d48008805b00c40228b3700860054016806d8eca2e5a016c031008a003c95f802c8087000c00582ff172a009427a8069021a2e348d18f390fb6218c4d789bb04fe2e5c0218342808b0054434806d01ce3d6c022802d009e000c005800f00f2003403f8b41174a2c2c13f8a7280ff0114016886900da039c7ad800f00f232bc0068ced009e009427a80030016001c2cd9123135e09fc19c8b1480f332a467a84aa80db0054036802c808b00b4041863f0bc6009427a8765199a00340038bd2805b00c401284f510d200b42f18b91177e18fc02280e7000e333400640458c7e3d6c6668003001600342128bbf10ba18fc9168b3d004a13d4583848b06f6136407b835b12ca09fc03c800e805b2f04018804f004a000c0058b91167a2efc5d08f151eb6166c0078b07005609fc31289af0fb50096022802500622de2012c025005a0032012c085008a1e7c7b98cc51156161c65e802519e2000c005800100562e345808b3700fe26b2042c015001e01140874061802a043c0074045a29a01145bd80610eca2e12030c30b16fe23147b5800e808b01148a68b7e808b01140308649199901867b58f5b19da178c0078045195212ac1a740459eb645340068ced10ce000c0058305008a21a458d806115fe04041bf8085009e166c70587dd136e039c3a78be706ba107c1168b831a9e2e12042c01d01070054036830a80ff09fc4d74071800e2e92034c003001621a4448888f009e007407340618c3a0182032c01d009d01863108afe80a30c3c54a80851a79010e153800e800f001c0218765027a2c7a021c007174e18fc43f83af1651002631f85a50bb642cc1048318800f001c3568009174e18fc6388e0f01ee1304116825510ca000c00583051102238c77489f300c9002617b8007801208b412a800300160074027886506923c547ad8765001e2c0c5bd8ba1029a))) (q (ReplayFast.packedGroup 6 0xcc004804317be00cc0588009008601143f482f90f4609ac672803500f22292022c2f90f4609ac6728099046622a428182e31bad00d6004804309ea00d40228b97111a02c47748595009e02144638bbd167a48b45838c4d0712130a027c595111a3ba412a8001009e03040108bbd1612363404040218ed62efc5ac80211615013e0008595111a3ba443b89ff139e26ec6c68eeb1d2e02d418180c4808b0024001804385f21e8c1358248801302c4019800901ce2d245e88b8b173a15c45898bd9038e18ec31989390712035437689ff0b3219ec06e4009801200d405880450142000c021804f172d010e0368395010a0b1c03a860b0c122ba40438043010639ca027c0b1038e000443b89ff139e320404887c5009d028602280b10006028404280df172d01163e88045012103863e887ff24123e1c8e34045816201f43e882f901420e5402284031d0e037e05a8595111a071c01a807f00f6231c5b58b7f189a040a050ce87038e00d4000887713fe3204446859501be26ec6c680a1167a015459a40dfa51201fc376807a81bb273c14080c524ae22a2049c403012501066518fa30081008606a82fd1216212c2028ce91a6a236434686910b8e237c1018267004203e409a40b1816225244cc80cb80522f7a054c8c71779028644680010142165417e82390152130a061c0910fd233bc03c8cda809b100c061846880930e54024804d1a5102c64a48002810b0e54201843114420c5c71282c5147a39f48fb82968103165433e840480f72ef45c9807b161101fe5df8b95161601ee33e8d4a80ef0e5464789990486032a039cb07167a0a1c5c84071886228f2037c11500de021457a80b080df084c3228c3d17e5013e5e58b851be6233201dc0710806013c01d807f00dd01c6201808300f6302c039828b05e60814040404f8806229c01d804f00e201dc3d98107018628f206cc5951d69027e640809f1fea096a00dc13108120c4439e8cef232a064c00d409f8b2a32044dc85c5013e41ca069c131021201e2066c7d711420efc0cf86fb0f7a1eec1568c5b00e5032643b8d0b13fe19ec14090651151031e2ca8687233d03163e28cef0e321c5c0c182668183251c59f40bf9a962c4a05dc023065d02962ca849b20a501fe03f8a3081472bf42408b6680171abc3588bac8003028c005800100fa0092042c1d1014902060428c49010102164278707010a0f92040c28b23f6030c040854680b3016404c400b80160df404780b7969202d64638b3c80970be402540b3800e000a052c1130c8a1ca2005c00b16c2028e00380008017002c050c8c716a9027620b810a80b3098c3d182f905c20bd4401805880971f9c6778ce50095013e03f804e80270c8c1c38012806300c4019801c807b213c37e86ff0066018c147824f007a0dd204dc6ff1ca5025637c87851b6d01e60418078812710c41ef80a305a211947478e9280f301ec039401b9986122400d407580f201d400840919146228403d8ce4811f001c5a1406b85fa01aa046c03301b1022e32c86a481131964704404f8cee013a043c66f009d02160bc804e81071a7402740818cd2013a03fc171009d01ee34d804e80f31b1c02740778a56013a03ac6c3009d01c6296804e80df16cc027406d8b5a013a035c01f034901a61678cde80cf33c43fb4063887a01d2030c83b1051016e1cb86a68047008c04a40598f22024a013c02705ad015e21c8d2080ab19f4721404987360122029c5e901cd00fe003803e801f14f400740519e3e039a006ca250019004e6ed8012809304541098c3d048645641b9884f01ca139c06080c50c21010e33c804e8003000412940418002022201fc001137d00d60008638806300048d2402d800246ca015c0012361009600090e0803b00045ff40198002457200bc0011bbd00560008f6480270004595400f80022f0a006c00114c5002e0008b5c8013000432b40078002002400780070ff60074027800b17c22f345268033002a2ea45ea859b0dda00343e28d3700022f545ae8bff1e5a005c5b9838f141a22741f48066801b0004004800f00162f3400a8bd50dda007402780331752166c1b887fb149a2ffc5e180071ac2005c00989bb121641bc4d789b5221e00345c385190b160a1447387bf090a0042009c0010012003c0058bcd002a2f54376801d009e00cc5d4859b0ff629345ff8007002e242c4da800d0a32239c0459164801f1fec02a87d11c4e228c20a834119c9002e6b080010012001c00f87fb003a013c5268033000a00540058bc5177e2d545d08bbd16d61bb43b583050b36018c00789af13fe2dfc01f8ed322ce2c1c01a8b3c80174a6400a8033000a1fec5268009000e007c00e804f0016021c8a2823711922b94182859b0d5e1bb434981b113762c448db89ff006a459c5a3400b802a00cc3fd8a4d0012007402788ab0b0e004c8fa841f228a1abc0054013915600cc2c38015000a1fec5268009000e007c3569145046e4a744648ae500161bb4182869314ce2e6c21081b1162206948db8013168d002e0028007228a08dc94e88c915ca1bb4182869314ce2e6c0d88b1104f246dc009800a802b00cc3fd8d030cd645841b5400f8dda166c1068623099626ec0244009801e00243fd87cf01c21bec3dd809b003a10dc196893523ea198c190400f91ce01dc37d87fb0f9e) (q (ReplayFast.packedGroup 6 0x1cda00cc0130042002a009c02300172584005400f918e2d22005c0c3001a0004004800f000a0364009800b011a001c0478eeb107e00448018d03141e200420f844106d6156c2bb85330ed221dc5cb867d13fe27f464089bb181a179c5d3901f0d060884409835916ad00468988ee914b1002e009800f01b2001400680010012224c005801917a22eb45358b6116922cbc0288b9d17be087c17e82010cfa1f444ff89fd1a1601a44ac8011139e320414085e709363d2c24c818b014e0ed402e8ef902b100664638013801e0014006800100122ef45298b2317422d548508b3d17221de410f820105fa27fc4fe85bd17820a0445b85e70dde429400387d1020a0fa45e3801111521aec1da867b013d003e0078019002612ec31584bd172d004e00c800f00660034000800900262f445978b9d17be087c33e8595097a27fc2b883688033003c0198019118e107200cc00d000200cc0049131112621dc4ff89cf19020a040d3801317a22d845a48b2f173a2f6417e80c7014a373c896805e8027231c007c03300122cf45e087d11d2e004a006c00d061e0e3400740179b82032a007c00f01a604c464282710aae022a007c4131fc23c940e5400d801a0074001800d01b6003400787e1002e008c00e80c30012006421e83631ab200f467285530bae022462b4023803a2f02007c00f001a02b4010c019003b00241df8e2717f23392007c00d018600245e089610df6025c0668e27003a038400787fd0cf6016c039401d8fc2005e3bf86f906121f62006c017001a02b45ef80150052005e1d38961001a02b400a8009018602dc009c013002e2f445e38b2f00a22ddc08b8b9d083a224433e8595043e27fc64082812136095c48c80c71fea3e540134017802622344638bbd16462dac9168b910402165400b84bb097a2efc37688ff139a255c65a9010802f0bfc00988c7111e2ef45918b910ef2080410f89ff139e32041408061213626ec1978f951f4a20cc37780270506008a006c017001a100c2188a21062e01c40498397159a39f41ba8e2108d207a4749400d803a005c00a8005001220fc065843d06762584526808f00c6283c06c87f1100e004c0d18ee92262016c43b807b00fe27fc50189fd001a26ec61185e724720c7c1818bef2206159c0aa401d802e005403280ca8033231c5ef4017802a258400387d101860e9c008c0d9000a00240088bd1175a29ac5e38b49056e2e74597805116ee045c35782010cfa087c064889112b227fc4fe849901ae033c4dc85bd04ae179c16f83f68023231c5b58b3d05fe00240098005118e223c5de8b23174219cc5c887790402087c06489ff08ea126c140909b1f2a02ea004c0090022007401580770031004600887e10f2e3f4c17c803904d60e2a008c02d001209640088bad000e2e9a008c02d005e005c018859b0012000401a8005006e0234775883f002200846818a0f01a23732010cee9038e2962008c02d005e005c0188037011a20fc775808f12c2002401a80050002166c17c825509ea1e8c1358c9719ca00ec01f80212006340c7d1801080433ba44dd89ff004100fe5de8b9316ae2724584402190ee32ec0108b948077012c02c4037805e00b400b803117bd00d6016802f002e000c018c00912c23704003803f0fa22e745a48bd1178e2f6433e800b00ce294402c8b8a802f00bc016806501a602ac5b0800117be01944b08b9d01a62d245e38a6b0012005c073803f0076014c0578b7710ee01ac4fe8231084203d2017c02d05f200241ca8035175a00b400482f9072a00d40738bd100822f643b580c3178e002c00b80310b3600bc41f8ee9006e104c6bb8961017229545ce840d19de011476187a3171500de018883f0b3601045ec80e705f2045c5a489bb01fe36a44ff80f7099621dc57a8b8b07121e8c589804b046500d6647843d1d3a018a017c2f900fa25846e08007006e2e745a48bd1178e343c33e80530876391405f402d805a00540178949008500be4b089490fa23704017801505f2002400280c301b201244a88983006a1e8c1358ec3011606640264049911a00047758277015101162098c2e805f0054017802880830e5417c878b0081010e4638bbe8083115467287e725b62282017c0310fa200bc04840378fa200c417c883101323e1c8629127109e1c247648057082a0a52018c395080610c4525402f911a00540048005128a37044b0802f09ea231c0278b90805f223400a8009000a1f444a28dc112c20e5417c802f1d863f4c206846519ca16340278b78805f1e8c4638b7e805b00a400ac07d0005002600482f9006200cc016878b006e0122004c2f90066096400487e10f2e0d147e98039005e005402240398fc23a042a78362802b096400487970fc2026c61e8fd305f23b0c19680390df21fd404a8d25013a0102004c03300123d6400a80091e2a00a200ac015001300cc0048bdf00860024014404f838e013a021c009000500be037805880130024058803300fa010c25d81c700ea01b45e38b4917a22e2c5ce8bd90cfa01542ca86ed24ea32044ff887700020c9401792df11222dda036c0b1001201d4021807d00da3a1a03ac04b012101b60e384bb111a00d4017804f918e2ef42ca8b3d177e2dfc9168b6b0dda040c6cf88fb064e1caa01ac88d118e2ef459e8bbf16fe2d5437682388013) (ReplayFast.packedGroup 3 0x80b30002001c0018001000e2802000c0010049000e5ee80018002007c00a400192c2000403e8003000300040048dc116520024006800101863704005800f0066104c6ac88ab0b0e321467791191e422d6c002883f1782004c1828011141e107c2fb401396da028c6cc821e801f005c000400b9b82006a000c00100fa000c000c00b01b6002c00e86c900260004047800e8003002c00e87e11d2e20fc0068eeb01860004004801900660d8c6ac80bd01b219ec67284150aa62dc401087690f2a21dc4ff828113762ca46678f95008e2e12010c72f042e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2261538 : (runProg 6 (evenMask 217) (s2261538,get4 s2261538 0) p2261538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  intro h53 h58 h64 h96 h112 h120 h122 h123 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2261538 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2837 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z860,Z3861,Z860,Z860⟩,(R u96 Z1510 96),Z2205⟩,⟨⟨(R u71 Z302 71),(R (R Z3102 u122 122) u123 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z3948,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1676 65),Z2333⟩,⟨⟨Z484,Z3382,Z484,Z484⟩,⟨(R u57 Z1225 57),Z4021,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1828,(R u121 Z2525 121)⟩,⟨⟨(R Z631 u69 69),Z3632,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1384,Z4106,Z1384,Z1384⟩,Z2016,Z2675⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2892 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3896,Z898,Z898⟩,Z1545,Z2230⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z3966,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1718,Z2374⟩,⟨⟨Z522,Z3437,Z522,Z522⟩,⟨Z1263,Z4039,Z1263,Z1263⟩,Z1883,Z2568⟩,⟨⟨Z682,Z3707,Z682,Z682⟩,⟨(R u96 Z1412 96),(R Z4124 u112 112),(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u57 Z2081 57),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2924 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z931,Z3912,Z931,Z931⟩,(R u96 Z1570 96),Z2253⟩,⟨⟨(R u65 Z409 65),(R (R Z3263 u123 123) u125 125),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1116 7),Z3984,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1746,Z2401⟩,⟨⟨Z557,Z3512,Z557,Z557⟩,⟨(R Z1318 u122 122),Z4057,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1924 6),Z2603⟩,⟨⟨(R u71 Z730 71),Z3756,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1448,(R (R Z4142 u53 53) u112 112),Z1448,Z1448⟩,Z2135,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z3012 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z976,(R Z3930 u53 53),Z976,Z976⟩,(R u96 Z1627 96),Z2302⟩,⟨⟨Z453,Z3331,Z453,Z453⟩,⟨(R u71 Z1155 71),Z4002,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1780,(R u64 Z2449 64)⟩,⟨⟨Z596,Z3570,Z596,Z596⟩,⟨Z1349,Z4076,Z1349,Z1349⟩,(R u7 Z1971 7),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z821 65),Z3791,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1477 u125 125),Z4165,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2169 u122 122),(R u120 Z2790 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2841 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3866,Z875,Z875⟩,Z1514,(R Z2217 u123 123)⟩,⟨⟨(R u71 Z310 71),(R u57 Z3111 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z3952,Z1037,Z1037⟩,(R u65 Z1685 65),Z2337⟩,⟨⟨Z500,Z3390,Z500,Z500⟩,⟨(R u57 Z1232 57),Z4025,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1837,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z650 6),Z3647,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1391,Z4111,Z1391,Z1391⟩,(R u120 Z2040 120),(R u120 Z2679 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2904 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z903,Z3900,Z903,Z903⟩,Z1550,Z2234⟩,⟨⟨(R u1 Z373 1),(R (R Z3210 u122 122) u128 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1086 70),(R Z3970 u53 53),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1724,(R Z2379 u112 112)⟩,⟨⟨Z527,Z3445,Z527,Z527⟩,⟨Z1290,(R Z4043 u53 53),Z1290,Z1290⟩,Z1890,Z2579⟩,⟨⟨(R u7 Z697 7),Z3713,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1416,Z4129,Z1416,Z1416⟩,(R u121 Z2098 121),Z2727⟩⟩,⟨⟨⟨Z187,(R u57 Z2928 57),Z187,Z187⟩,⟨Z939,Z3918,Z939,Z939⟩,Z1576,Z2263⟩,⟨⟨Z421,(R u64 Z3276 64),Z421,Z421⟩,⟨(R u7 Z1124 7),Z3988,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1752,Z2422⟩,⟨⟨Z564,Z3519,Z564,Z564⟩,⟨Z1322,Z4062,Z1322,Z1322⟩,(R u70 Z1940 70),Z2618⟩,⟨⟨Z746,Z3763,Z746,Z746⟩,⟨Z1454,Z4147,Z1454,Z1454⟩,(R Z2142 u58 58),Z2771⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3052,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z981,Z3936,Z981,Z981⟩,(R (R u96 Z1637 96) u128 128),Z2311⟩,⟨⟨Z460,Z3339,Z460,Z460⟩,⟨(R (R Z1187 u32 32) u56 56),(R Z4006 u53 53),(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1789,Z2457⟩,⟨⟨Z607,Z3577,Z607,Z607⟩,⟨Z1359,Z4081,Z1359,Z1359⟩,(R u71 Z1988 71),Z2647⟩,⟨⟨(R u65 Z830 65),Z3821,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1481,Z2185,(R u120 Z2794 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2846,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z3875,Z884,Z884⟩,(R u96 Z1519 96),(R Z2222 u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z3124 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z3958,Z1045,Z1045⟩,Z1696,Z2342⟩,⟨⟨Z506,Z3417,Z506,Z506⟩,⟨(R u121 Z1249 121),Z4030,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1848,Z2548⟩,⟨⟨(R u70 Z667 70),Z3656,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1404,(R Z4115 u112 112),Z1404,Z1404⟩,Z2064,Z2683⟩⟩,⟨⟨⟨Z88,(R (R u120 Z2909 120) u128 128),Z88,Z88⟩,⟨Z916,Z3904,Z916,Z916⟩,(R u96 Z1561 96),Z2238⟩,⟨⟨(R u1 Z385 1),(R u64 Z3220 64),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1095 70),Z3976,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1731,Z2385⟩,⟨⟨Z537,Z3470,Z537,Z537⟩,⟨(R Z1294 u58 58),Z4048,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1901 u69 69),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z714 71),Z3719,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u96 Z1420 96),Z4133,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u121 Z2106 121),Z2733⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z2944 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z949,Z3922,Z949,Z949⟩,(R u96 Z1614 96),(R Z2270 u112 112)⟩,⟨⟨Z433,Z3320,Z433,Z433⟩,⟨(R u71 Z1139 71),Z3994,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1768,(R Z2429 u112 112)⟩,⟨⟨Z574,Z3546,Z574,Z574⟩,⟨Z1334,Z4067,Z1334,Z1334⟩,(R u70 Z1947 70),Z2624⟩,⟨⟨(R u96 Z771 96),Z3778,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1459,Z4152,Z1459,Z1459⟩,Z2154,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u64 Z3069 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z3940,Z990,Z990⟩,(R u1 Z1644 1),Z2324⟩,⟨⟨Z469,Z3353,Z469,Z469⟩,⟨(R u120 (R u96 Z1198 96) 120),Z4012,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,Z1797,(R u57 Z2497 57)⟩,⟨⟨Z616,Z3591,Z616,Z616⟩,⟨(R Z1372 u123 123),(R Z4085 u53 53),(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z1997 71),Z2655⟩,⟨⟨(R u65 Z837 65),Z3835,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1490,Z2194,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z3882,Z894,Z894⟩,Z1525,Z2226⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u64 Z3173 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z3962,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1707,Z2362⟩,⟨⟨Z513,Z3427,Z513,Z513⟩,⟨(R u121 Z1257 121),Z4034,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1852,(R Z2563 u58 58)⟩,⟨⟨(R u70 Z674 70),Z3663,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u96 Z1408 96),Z4120,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u57 Z2074 57),Z2687⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2920 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z3908,Z925,Z925⟩,(R u96 Z1565 96),Z2242⟩,⟨⟨(R u65 Z402 65),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1102 70),Z3980,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1742,Z2393⟩,⟨⟨Z553,Z3501,Z553,Z553⟩,⟨Z1307,Z4053,Z1307,Z1307⟩,(R u6 Z1912 6),Z2594⟩,⟨⟨(R u71 Z723 71),Z3733,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1436,Z4138,Z1436,Z1436⟩,Z2117,Z2745⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u57 Z3002 57),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z972,Z3926,Z972,Z972⟩,(R u96 Z1619 96),Z2276⟩,⟨⟨Z442,Z3324,Z442,Z442⟩,⟨(R u71 Z1148 71),Z3998,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1774,(R Z2433 u112 112)⟩,⟨⟨Z578,Z3564,Z578,Z578⟩,⟨Z1344,Z4071,Z1344,Z1344⟩,Z1952,Z2632⟩,⟨⟨(R u1 Z795 1),Z3784,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1466,Z4157,Z1466,Z1466⟩,(R Z2164 u122 122),Z2785⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3098,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z3944,Z1001,Z1001⟩,(R u1 Z1659 1),(R Z2328 u125 125)⟩,⟨⟨Z477,Z3375,Z477,Z477⟩,⟨(R u120 (R u96 Z1207 96) 120),Z4016,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,Z1821,(R u121 Z2516 121)⟩,⟨⟨Z625,Z3602,Z625,Z625⟩,⟨Z1377,Z4102,Z1377,Z1377⟩,(R u71 Z2003 71),Z2662⟩,⟨⟨Z849,Z3841,Z849,Z849⟩,(R Z1505 u32 32),Z2198,(R u120 Z2833 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2838 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,Z3862,Z863,Z863⟩,(R u96 Z1511 96),Z2207⟩,⟨⟨(R u71 Z303 71),(R (R Z3103 u123 123) u128 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3949,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u65 Z1679 65),Z2334⟩,⟨⟨Z490,Z3384,Z490,Z490⟩,⟨(R u57 Z1226 57),Z4022,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1830,(R u121 Z2528 121)⟩,⟨⟨Z633,Z3641,Z633,Z633⟩,⟨Z1385,Z4107,Z1385,Z1385⟩,Z2022,Z2676⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2897 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z899,Z3897,Z899,Z899⟩,Z1546,Z2231⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),Z3967,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1720,(R Z2376 u112 112)⟩,⟨⟨Z524,Z3439,Z524,Z524⟩,⟨Z1269,(R Z4040 u112 112),Z1269,Z1269⟩,Z1884,Z2570⟩,⟨⟨Z686,Z3708,Z686,Z686⟩,⟨(R u96 Z1413 96),Z4125,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u57 Z2083 57),(R u120 Z2692 120)⟩⟩,⟨⟨⟨Z161,(R u57 Z2925 57),Z161,Z161⟩,⟨Z933,Z3915,Z933,Z933⟩,Z1571,Z2257⟩,⟨⟨(R u65 Z411 65),(R u64 Z3265 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1118 7),Z3985,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1748,Z2419⟩,⟨⟨Z558,Z3514,Z558,Z558⟩,⟨(R Z1319 u122 122),(R Z4058 u53 53),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1925 6),Z2604⟩,⟨⟨(R u71 Z732 71),Z3759,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1450,(R Z4144 u112 112),Z1450,Z1450⟩,(R Z2138 u58 58),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z3013 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z977,Z3933,Z977,Z977⟩,(R u96 Z1634 96),Z2303⟩,⟨⟨Z454,Z3333,Z454,Z454⟩,⟨(R u71 Z1156 71),Z4003,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1783,Z2450⟩,⟨⟨Z599,Z3572,Z599,Z599⟩,⟨Z1350,Z4078,Z1350,Z1350⟩,(R u7 Z1974 7),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z824 65),Z3792,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1478 u125 125),Z4166,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2170,(R u120 Z2791 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2843,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z3868,Z876,Z876⟩,Z1516,(R Z2219 u123 123)⟩,⟨⟨(R u71 Z311 71),(R u57 Z3112 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z3955,Z1039,Z1039⟩,Z1687,Z2339⟩,⟨⟨Z501,Z3403,Z501,Z501⟩,⟨(R u57 Z1234 57),Z4026,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1839,Z2537⟩,⟨⟨(R u6 Z653 6),Z3651,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1395,Z4112,Z1395,Z1395⟩,(R u120 Z2043 120),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R u120 Z2906 120) u128 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z3901,Z905,Z905⟩,Z1552,Z2235⟩,⟨⟨(R u1 Z376 1),Z3211,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1089 70),Z3973,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1725,(R Z2381 u112 112)⟩,⟨⟨Z529,Z3446,Z529,Z529⟩,⟨(R Z1291 u58 58),Z4045,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1892,Z2583⟩,⟨⟨(R u7 Z701 7),Z3715,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1417,Z4130,Z1417,Z1417⟩,(R u121 Z2100 121),Z2729⟩⟩,⟨⟨⟨Z188,(R (R u57 Z2929 57) u58 58),Z188,Z188⟩,⟨Z942,Z3919,Z942,Z942⟩,Z1578,Z2264⟩,⟨⟨Z424,Z3317,Z424,Z424⟩,⟨(R u7 Z1127 7),Z3991,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1754,Z2424⟩,⟨⟨Z566,Z3522,Z566,Z566⟩,⟨Z1328,Z4063,Z1328,Z1328⟩,(R u70 Z1941 70),Z2619⟩,⟨⟨(R Z760 u32 32),Z3774,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1455,(R Z4148 u53 53),Z1455,Z1455⟩,(R Z2143 u58 58),(R (R Z2776 u53 53) u56 56)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u64 Z3057 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z984,Z3937,Z984,Z984⟩,(R (R u96 Z1638 96) u128 128),Z2315⟩,⟨⟨Z463,Z3341,Z463,Z463⟩,⟨(R u96 Z1191 96),Z4009,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1794,Z2488⟩,⟨⟨Z609,Z3578,Z609,Z609⟩,⟨Z1365,(R Z4082 u112 112),Z1365,Z1365⟩,(R u71 Z1991 71),Z2649⟩,⟨⟨(R u65 Z832 65),Z3823,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1486,Z2191,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,Z3876,Z886,Z886⟩,(R u96 Z1520 96),Z2223⟩,⟨⟨Z315,Z3158,Z315,Z315⟩,⟨Z1048,Z3959,Z1048,Z1048⟩,Z1701,Z2348⟩,⟨⟨Z507,Z3422,Z507,Z507⟩,⟨(R u121 Z1251 121),Z4031,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1849,Z2557⟩,⟨⟨(R u70 Z668 70),Z3658,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1405,Z4116,Z1405,Z1405⟩,(R u57 Z2067 57),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u120 Z2910 120) u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,Z3905,Z919,Z919⟩,(R u96 Z1562 96),Z2239⟩,⟨⟨Z391,(R u64 Z3221 64),Z391,Z391⟩,⟨(R u70 Z1097 70),Z3977,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1733,Z2387⟩,⟨⟨Z550,Z3472,Z550,Z550⟩,⟨(R Z1295 u58 58),Z4049,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1903 u69 69),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z717 71),Z3721,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1421,Z4134,Z1421,Z1421⟩,(R u121 Z2107 121),Z2736⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z950,(R Z3923 u112 112),Z950,Z950⟩,(R u96 Z1615 96),(R Z2271 u112 112)⟩,⟨⟨Z434,Z3321,Z434,Z434⟩,⟨(R u71 Z1142 71),Z3995,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1769,(R Z2430 u112 112)⟩,⟨⟨Z575,Z3548,Z575,Z575⟩,⟨Z1336,Z4068,Z1336,Z1336⟩,(R u70 Z1949 70),Z2626⟩,⟨⟨(R u96 Z777 96),Z3780,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1460,(R Z4153 u53 53),Z1460,Z1460⟩,Z2156,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u64 Z3070 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z3941,Z998,Z998⟩,(R u1 Z1647 1),(R Z2325 u125 125)⟩,⟨⟨Z472,Z3355,Z472,Z472⟩,⟨(R u96 Z1200 96),Z4013,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1798,(R u57 Z2502 57)⟩,⟨⟨Z618,Z3593,Z618,Z618⟩,⟨(R Z1373 u123 123),Z4087,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1999 71),Z2656⟩,⟨⟨Z840,Z3837,Z840,Z840⟩,Z1491,Z2195,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2886 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z3883,Z895,Z895⟩,Z1526,Z2227⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3178,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1056 u69 69),(R Z3963 u112 112),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1710,Z2363⟩,⟨⟨Z516,Z3432,Z516,Z516⟩,⟨(R u121 Z1258 121),Z4036,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R (R Z1875 u5 5) u53 53),(R Z2565 u58 58)⟩,⟨⟨(R u70 Z676 70),Z3665,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1409,Z4121,Z1409,Z1409⟩,(R u57 Z2076 57),Z2688⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2921 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,Z3909,Z926,Z926⟩,(R u96 Z1566 96),Z2243⟩,⟨⟨(R u65 Z403 65),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1103 70),Z3981,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1743,Z2394⟩,⟨⟨Z554,Z3503,Z554,Z554⟩,⟨Z1309,Z4054,Z1309,Z1309⟩,(R u6 Z1915 6),Z2597⟩,⟨⟨(R u71 Z726 71),Z3735,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1442,Z4139,Z1442,Z1442⟩,Z2119,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u57 Z3003 57),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z973,Z3927,Z973,Z973⟩,(R u96 Z1621 96),Z2297⟩,⟨⟨Z443,Z3325,Z443,Z443⟩,⟨(R u71 Z1150 71),(R Z3999 u112 112),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1775,(R u64 Z2438 64)⟩,⟨⟨Z579,Z3566,Z579,Z579⟩,⟨Z1345,(R Z4072 u53 53),Z1345,Z1345⟩,Z1958,Z2636⟩,⟨⟨(R u1 Z798 1),Z3786,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1468,(R Z4159 u53 53),Z1468,Z1468⟩,(R Z2166 u122 122),Z2786⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z3945,Z1002,Z1002⟩,(R u65 Z1670 65),Z2329⟩,⟨⟨Z478,Z3376,Z478,Z478⟩,⟨Z1216,Z4017,Z1216,Z1216⟩,Z1823,(R u121 Z2519 121)⟩,⟨⟨(R Z627 u69 69),Z3609,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1378,Z4103,Z1378,Z1378⟩,(R u71 Z2004 71),Z2663⟩,⟨⟨Z854,Z3854,Z854,Z854⟩,(R Z1507 u32 32),Z2200,(R u120 Z2834 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2839 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z872,Z3863,Z872,Z872⟩,Z1512,Z2211⟩,⟨⟨(R u71 Z308 71),(R (R Z3104 u122 122) u128 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z3950,Z1034,Z1034⟩,(R u65 Z1681 65),Z2335⟩,⟨⟨Z493,Z3385,Z493,Z493⟩,⟨(R u57 Z1229 57),Z4023,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1833,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z635 6),Z3642,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1389,(R Z4108 u53 53),Z1389,Z1389⟩,(R Z2035 u56 56),Z2677⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2898 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z900,Z3898,Z900,Z900⟩,Z1547,Z2232⟩,⟨⟨Z368,(R (R (R Z3207 u122 122) u125 125) u128 128),Z368,Z368⟩,⟨(R u6 Z1073 6),Z3968,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1721,(R Z2377 u112 112)⟩,⟨⟨Z525,Z3441,Z525,Z525⟩,⟨Z1271,Z4041,Z1271,Z1271⟩,Z1886,Z2571⟩,⟨⟨(R u7 Z688 7),Z3710,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u96 Z1414 96),Z4126,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u121 Z2093 121),Z2693⟩⟩,⟨⟨⟨Z163,(R u57 Z2926 57),Z163,Z163⟩,⟨Z935,Z3916,Z935,Z935⟩,Z1573,Z2258⟩,⟨⟨(R u65 Z412 65),(R u64 Z3267 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1120 7),Z3986,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1749,Z2420⟩,⟨⟨Z560,Z3515,Z560,Z560⟩,⟨(R Z1320 u122 122),Z4060,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1935 70),Z2615⟩,⟨⟨Z735,Z3760,Z735,Z735⟩,⟨Z1451,(R Z4145 u112 112),Z1451,Z1451⟩,(R Z2140 u58 58),Z2753⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z3014 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z978,Z3934,Z978,Z978⟩,(R (R u96 Z1635 96) u128 128),Z2304⟩,⟨⟨Z457,Z3335,Z457,Z457⟩,⟨Z1158,Z4004,Z1158,Z1158⟩,Z1784,(R u64 Z2451 64)⟩,⟨⟨(R Z601 u5 5),Z3574,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1353,Z4079,Z1353,Z1353⟩,(R u7 Z1977 7),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z826 65),Z3813,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1479 u125 125),Z4167,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2179,(R u120 Z2792 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2844,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z3873,Z880,Z880⟩,Z1517,(R Z2220 u123 123)⟩,⟨⟨(R u71 Z312 71),(R u57 Z3117 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z3956,Z1041,Z1041⟩,Z1693,Z2340⟩,⟨⟨Z503,Z3412,Z503,Z503⟩,⟨(R u57 Z1235 57),(R Z4027 u53 53),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1846,Z2541⟩,⟨⟨(R u70 Z661 70),Z3652,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u96 Z1402 96),Z4113,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u120 Z2049 120),Z2681⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R u120 Z2907 120) u128 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z907,Z3902,Z907,Z907⟩,Z1553,Z2236⟩,⟨⟨(R u1 Z379 1),(R u64 Z3217 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z3974,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1727,Z2382⟩,⟨⟨Z533,Z3463,Z533,Z533⟩,⟨(R Z1292 u58 58),Z4046,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1895,Z2586⟩,⟨⟨(R u7 Z703 7),Z3716,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u96 Z1418 96),Z4131,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u121 Z2102 121),Z2730⟩⟩,⟨⟨⟨Z189,(R u121 Z2942 121),Z189,Z189⟩,⟨Z945,Z3920,Z945,Z945⟩,Z1579,Z2265⟩,⟨⟨Z425,Z3318,Z425,Z425⟩,⟨(R u7 Z1129 7),Z3992,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1760,Z2425⟩,⟨⟨Z567,Z3524,Z567,Z567⟩,⟨Z1330,Z4065,Z1330,Z1330⟩,(R u70 Z1944 70),Z2620⟩,⟨⟨(R Z763 u32 32),Z3775,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1456,Z4150,Z1456,Z1456⟩,Z2144,(R (R Z2777 u53 53) u56 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u64 Z3058 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z3938,Z986,Z986⟩,(R (R u96 Z1639 96) u128 128),Z2317⟩,⟨⟨Z466,Z3351,Z466,Z466⟩,⟨(R u96 Z1194 96),Z4010,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1795,(R u57 Z2490 57)⟩,⟨⟨Z610,Z3579,Z610,Z610⟩,⟨(R Z1370 u123 123),Z4083,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z1993 71),Z2650⟩,⟨⟨(R u65 Z834 65),Z3830,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1487,Z2192,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2849,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z3880,Z889,Z889⟩,(R u96 Z1522 96),Z2224⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u64 Z3160 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z3960,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1704,Z2360⟩,⟨⟨Z510,Z3424,Z510,Z510⟩,⟨(R u121 Z1252 121),Z4032,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1850,Z2560⟩,⟨⟨(R u70 Z670 70),Z3660,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u96 Z1406 96),Z4117,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u57 Z2070 57),(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u120 Z2911 120) u128 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z922,Z3906,Z922,Z922⟩,(R u96 Z1563 96),Z2240⟩,⟨⟨(R u65 Z396 65),Z3237,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),Z3978,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1736,Z2388⟩,⟨⟨Z551,Z3498,Z551,Z551⟩,⟨Z1297,Z4051,Z1297,Z1297⟩,(R Z1904 u69 69),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z720 71),Z3722,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1428,(R Z4135 u53 53),Z1428,Z1428⟩,(R u121 Z2109 121),Z2739⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3000 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,(R Z3924 u112 112),Z951,Z951⟩,(R u96 Z1616 96),(R Z2274 u112 112)⟩,⟨⟨Z437,Z3322,Z437,Z437⟩,⟨(R u71 Z1144 71),Z3996,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1772,(R Z2431 u112 112)⟩,⟨⟨Z576,Z3550,Z576,Z576⟩,⟨Z1339,(R Z4069 u112 112),Z1339,Z1339⟩,(R u70 Z1950 70),Z2627⟩,⟨⟨(R Z787 u112 112),Z3782,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1462,Z4155,Z1462,Z1462⟩,Z2158,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u64 Z3071 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z3942,Z999,Z999⟩,(R u1 Z1649 1),(R Z2326 u125 125)⟩,⟨⟨Z473,Z3372,Z473,Z473⟩,⟨(R u120 Z1202 120),Z4014,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1799,(R u57 Z2503 57)⟩,⟨⟨Z619,Z3596,Z619,Z619⟩,⟨(R Z1374 u123 123),Z4088,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z2000 71),Z2657⟩,⟨⟨Z845,Z3839,Z845,Z845⟩,Z1499,Z2196,Z2824⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2889 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,Z3885,Z896,Z896⟩,Z1532,Z2228⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3183 u58 58),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),(R Z3964 u112 112),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1715,Z2365⟩,⟨⟨Z519,Z3433,Z519,Z519⟩,⟨(R u121 Z1260 121),Z4037,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1880,(R Z2566 u58 58)⟩,⟨⟨(R u70 Z677 70),Z3689,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1410,Z4122,Z1410,Z1410⟩,(R u57 Z2078 57),Z2689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2922 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,Z3910,Z928,Z928⟩,(R u96 Z1567 96),Z2251⟩,⟨⟨(R u65 Z405 65),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,Z3982,Z1105,Z1105⟩,Z1744,Z2395⟩,⟨⟨Z555,Z3508,Z555,Z555⟩,⟨Z1312,(R Z4055 u112 112),Z1312,Z1312⟩,(R u6 Z1918 6),Z2598⟩,⟨⟨(R u71 Z727 71),Z3737,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1444,(R Z4140 u112 112),Z1444,Z1444⟩,Z2126,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3010 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z974,Z3928,Z974,Z974⟩,(R u96 Z1624 96),Z2299⟩,⟨⟨Z450,Z3327,Z450,Z450⟩,⟨(R u71 Z1152 71),(R Z4000 u112 112),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1777,(R u64 Z2443 64)⟩,⟨⟨Z580,Z3568,Z580,Z580⟩,⟨Z1346,Z4074,Z1346,Z1346⟩,(R u7 Z1962 7),Z2639⟩,⟨⟨(R u1 Z802 1),Z3787,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1471,(R Z4160 u53 53),Z1471,Z1471⟩,(R Z2167 u122 122),Z2787⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z3946,Z1003,Z1003⟩,(R u65 Z1673 65),Z2330⟩,⟨⟨Z480,Z3378,Z480,Z480⟩,⟨(R u57 Z1220 57),Z4018,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1824,(R u121 Z2522 121)⟩,⟨⟨(R Z628 u69 69),Z3613,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1379,Z4104,Z1379,Z1379⟩,Z2005,Z2667⟩,⟨⟨Z856,Z3858,Z856,Z856⟩,(R u96 Z1508 96),Z2201,(R u120 Z2835 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2840 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z3864,Z873,Z873⟩,Z1513,Z2214⟩,⟨⟨(R u71 Z309 71),(R u57 Z3106 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z3951,Z1035,Z1035⟩,(R u65 Z1682 65),Z2336⟩,⟨⟨Z495,Z3386,Z495,Z495⟩,⟨(R u57 Z1231 57),(R Z4024 u112 112),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1836,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z638 6),Z3645,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1390,Z4110,Z1390,Z1390⟩,Z2038,(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2901 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z3899,Z902,Z902⟩,Z1549,Z2233⟩,⟨⟨(R u1 Z370 1),(R (R Z3209 u122 122) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),(R Z3969 u53 53),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1722,(R Z2378 u112 112)⟩,⟨⟨Z526,Z3443,Z526,Z526⟩,⟨Z1283,Z4042,Z1283,Z1283⟩,Z1889,Z2573⟩,⟨⟨(R u7 Z691 7),Z3712,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1415,(R Z4127 u53 53),Z1415,Z1415⟩,(R u121 Z2096 121),Z2697⟩⟩,⟨⟨⟨Z164,(R u57 Z2927 57),Z164,Z164⟩,⟨Z937,Z3917,Z937,Z937⟩,Z1575,Z2259⟩,⟨⟨Z417,(R u64 Z3270 64),Z417,Z417⟩,⟨(R u7 Z1122 7),Z3987,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1751,Z2421⟩,⟨⟨Z563,Z3517,Z563,Z563⟩,⟨(R Z1321 u122 122),Z4061,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1938 70),Z2616⟩,⟨⟨Z739,Z3762,Z739,Z739⟩,⟨Z1453,(R Z4146 u112 112),Z1453,Z1453⟩,(R Z2141 u58 58),Z2770⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z3015 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z979,Z3935,Z979,Z979⟩,(R (R u96 Z1636 96) u128 128),Z2306⟩,⟨⟨Z459,Z3337,Z459,Z459⟩,⟨Z1163,(R Z4005 u53 53),Z1163,Z1163⟩,Z1786,(R u64 Z2455 64)⟩,⟨⟨(R Z602 u5 5),Z3575,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1356,Z4080,Z1356,Z1356⟩,(R u7 Z1978 7),(R Z2646 u123 123)⟩,⟨⟨(R u65 Z828 65),Z3817,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1480 u125 125),Z2183,(R u120 Z2793 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2845,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z3874,Z882,Z882⟩,(R u96 Z1518 96),(R Z2221 u123 123)⟩,⟨⟨(R u71 Z313 71),(R u57 Z3118 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z3957,Z1043,Z1043⟩,Z1695,Z2341⟩,⟨⟨Z504,Z3415,Z504,Z504⟩,⟨(R u121 Z1246 121),Z4029,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1847,Z2547⟩,⟨⟨(R u70 Z664 70),Z3653,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1403,Z4114,Z1403,Z1403⟩,(R Z2059 u112 112),Z2682⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2908 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z913,Z3903,Z913,Z913⟩,(R Z1559 u32 32),Z2237⟩,⟨⟨(R u1 Z382 1),(R u64 Z3219 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1093 70),Z3975,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1730,Z2383⟩,⟨⟨Z534,Z3469,Z534,Z534⟩,⟨(R Z1293 u58 58),Z4047,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1900 u69 69),(R Z2588 u122 122)⟩,⟨⟨Z709,Z3718,Z709,Z709⟩,⟨(R u96 Z1419 96),(R Z4132 u112 112),(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u121 Z2104 121),Z2732⟩⟩,⟨⟨⟨Z190,(R u121 Z2943 121),Z190,Z190⟩,⟨Z947,Z3921,Z947,Z947⟩,Z1586,Z2269⟩,⟨⟨Z431,Z3319,Z431,Z431⟩,⟨(R u7 Z1130 7),Z3993,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1763,Z2427⟩,⟨⟨Z569,Z3545,Z569,Z569⟩,⟨Z1332,Z4066,Z1332,Z1332⟩,(R u70 Z1946 70),Z2623⟩,⟨⟨(R u96 Z768 96),Z3776,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1457,Z4151,Z1457,Z1457⟩,Z2145,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u64 Z3059 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z988,Z3939,Z988,Z988⟩,Z1640,(R Z2323 u125 125)⟩,⟨⟨Z468,Z3352,Z468,Z468⟩,⟨(R u120 Z1196 120),Z4011,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1796,(R u57 Z2496 57)⟩,⟨⟨Z612,Z3589,Z612,Z612⟩,⟨(R Z1371 u123 123),Z4084,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z1994 71),Z2651⟩,⟨⟨(R u65 Z835 65),Z3833,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1488,Z2193,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2850,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z3881,Z892,Z892⟩,(R u96 Z1523 96),Z2225⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u64 Z3172 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z3961,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1705,Z2361⟩,⟨⟨Z512,Z3425,Z512,Z512⟩,⟨(R u121 Z1255 121),Z4033,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1851,(R Z2562 u58 58)⟩,⟨⟨(R u70 Z673 70),Z3661,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u96 Z1407 96),(R Z4118 u53 53),(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R u57 Z2072 57),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2919 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z924,Z3907,Z924,Z924⟩,(R u96 Z1564 96),Z2241⟩,⟨⟨(R u65 Z399 65),Z3257,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z3979,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1741,Z2389⟩,⟨⟨Z552,Z3500,Z552,Z552⟩,⟨Z1303,Z4052,Z1303,Z1303⟩,Z1905,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z721 71),Z3724,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1434,Z4137,Z1434,Z1434⟩,Z2112,Z2742⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z3001 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z954,Z3925,Z954,Z954⟩,(R u96 Z1618 96),(R Z2275 u112 112)⟩,⟨⟨Z440,Z3323,Z440,Z440⟩,⟨(R u71 Z1146 71),Z3997,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1773,(R Z2432 u112 112)⟩,⟨⟨Z577,Z3563,Z577,Z577⟩,⟨Z1342,Z4070,Z1342,Z1342⟩,(R u70 Z1951 70),Z2630⟩,⟨⟨Z792,Z3783,Z792,Z792⟩,⟨Z1465,Z4156,Z1465,Z1465⟩,Z2161,Z2784⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3076 u58 58),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z3943,Z1000,Z1000⟩,(R u1 Z1650 1),(R Z2327 u125 125)⟩,⟨⟨Z474,Z3373,Z474,Z474⟩,⟨(R u120 (R u96 Z1204 96) 120),Z4015,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,Z1820,(R Z2511 u53 53)⟩,⟨⟨Z622,Z3598,Z622,Z622⟩,⟨Z1375,Z4089,Z1375,Z1375⟩,(R u71 Z2002 71),Z2661⟩,⟨⟨Z847,Z3840,Z847,Z847⟩,Z1500,Z2197,(R (R Z2830 u53 53) u56 56)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u120 Z2891 120),Z35,Z35⟩,⟨Z897,Z3895,Z897,Z897⟩,Z1534,Z2229⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3204,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1067 6),Z3965,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1716,Z2372⟩,⟨⟨Z521,Z3436,Z521,Z521⟩,⟨(R u121 Z1261 121),Z4038,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1881,(R Z2567 u58 58)⟩,⟨⟨(R u70 Z679 70),Z3696,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1411,Z4123,Z1411,Z1411⟩,(R u57 Z2080 57),(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2923 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z929,Z3911,Z929,Z929⟩,(R u96 Z1569 96),Z2252⟩,⟨⟨(R u65 Z408 65),(R (R Z3262 u123 123) u128 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1110,Z3983,Z1110,Z1110⟩,Z1745,Z2399⟩,⟨⟨Z556,Z3509,Z556,Z556⟩,⟨(R Z1317 u122 122),Z4056,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1921 6),Z2601⟩,⟨⟨(R u71 Z729 71),Z3739,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1445,(R Z4141 u112 112),Z1445,Z1445⟩,Z2132,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z3011 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z975,(R Z3929 u53 53),Z975,Z975⟩,(R u96 Z1625 96),Z2301⟩,⟨⟨Z451,Z3328,Z451,Z451⟩,⟨(R u71 Z1153 71),Z4001,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1778,(R u64 Z2445 64)⟩,⟨⟨Z590,Z3569,Z590,Z590⟩,⟨Z1347,Z4075,Z1347,Z1347⟩,(R u7 Z1965 7),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z804 1),Z3789,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1476 u125 125),(R Z4161 u53 53),(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2168 u122 122),Z2788⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z3947,Z1004,Z1004⟩,(R u65 Z1675 65),Z2332⟩,⟨⟨Z481,Z3380,Z481,Z481⟩,⟨(R u57 Z1223 57),Z4020,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1825,(R u121 Z2523 121)⟩,⟨⟨(R Z630 u69 69),Z3620,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1383,(R Z4105 u112 112),Z1383,Z1383⟩,Z2011,(R u120 Z2674 120)⟩,⟨⟨Z858,Z3859,Z858,Z858⟩,(R u96 Z1509 96),Z2203,(R u120 Z2836 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2261538 ok2261538)
