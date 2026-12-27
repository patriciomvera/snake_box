import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2430996 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1157564759124345024) (lf 548869) (lf 548869)) (node (lf 100617059360931) (lf 15436226662) (lf 100617059360931) (lf 100617059360931)) (lf 106115557171377) (lf 140202699612375)) (node (node (lf 927837191354318982) (lf 3391797) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906250925) (lf 138550679928886) (lf 15906250925) (lf 15906250925)) (lf 12101460473106039095364) (lf 13208400242012121219142)) (node (node (lf 119307280507029) (lf 3424615) (lf 119307280507029) (lf 119307280507029)) (node (lf 103366241058964) (lf 126459138850916) (lf 103366241058964) (lf 103366241058964)) (lf 1080987069898653840) (lf 9298240007367613317292)) (node (node (lf 53330676293657) (lf 16107044869) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187757) (lf 123159866687640) (lf 679987))) (node (node (node (lf 172037) (lf 3178761) (lf 172037) (lf 172037)) (node (lf 10920724719606218145800) (lf 119856968712216) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 4765294659) (lf 12986944728738332016672)) (node (node (lf 10403111059) (lf 3408193) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 119859653066816) (lf 16040468655) (lf 16040468655)) (lf 1053962173398221003) (lf 132506789404841)) (node (node (lf 50029725442067) (lf 3391859) (lf 50029725442067) (lf 50029725442067)) (lf 101167352037526) (lf 12544200349672429731860) (lf 132507192090799)) (node (node (lf 2617548835) (lf 12482723847) (lf 2617548835) (lf 2617548835)) (lf 9298010295745849426076) (lf 51133398294605) (lf 7919566904))) (node (node (node (lf 40134926082057) (lf 3178773) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 123156577386536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042086981) (lf 141302345441441)) (node (node (lf 99516339658901) (lf 3162443) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607919) (lf 16912449608) (lf 132504104607919) (lf 132504104607919)) (lf 15906480325) (lf 62129722712141)) (node (node (lf 6241361941) (lf 3383707) (lf 6241361941) (lf 6241361941)) (lf 101717107974313) (lf 103367511432038939215052822) (lf 9372022478413690945710)) (node (node (lf 29140078370853) (lf 15436144742) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117051) (lf 121510733455517) (lf 208915598639164))) (node (node (node (lf 918828892453732484) (lf 3309861) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944578930204834) (lf 126455917625396) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687883331) (lf 1876069)) (node (node (lf 118209782161559) (lf 3391835) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482805) (lf 131955757547606) (lf 1482805) (lf 1482805)) (lf 14966972619) (lf 132507057873101)) (node (node (lf 4228112411) (lf 589829) (lf 4228112411) (lf 4228112411)) (lf 11584825526706189451290) (lf 5973401673) (lf 132507057856689)) (node (node (lf 6641602578041397330052) (lf 12215001142) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9371806279240076607646) (lf 69825364451415) (lf 141304358756543)))) (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6715398561535624495238) (lf 16912449553) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197728433) (lf 140202699579599)) (node (node (lf 663569) (lf 3522869) (lf 663569) (lf 663569)) (node (lf 8707709976289488486564) (lf 116560715481146) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12101460473106039095304) (lf 108203214782563297027211302)) (node (node (lf 119309428007063) (lf 3359083) (lf 119309428007063) (lf 119309428007063)) (node (lf 34638441930791) (lf 139653278580836) (lf 34638441930791) (lf 34638441930791)) (lf 5704933395) (lf 62129856929871)) (node (node (lf 106113677910173) (lf 17046683653) (lf 106113677910173) (lf 106113677910173)) (lf 103916399665309) (lf 51133398278171) (lf 974935))) (node (node (node (lf 1220741) (lf 3195149) (lf 1220741) (lf 1220741)) (node (lf 128104447402149) (lf 128653061865496) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 141302345490653)) (node (node (lf 46732801122323) (lf 3457347) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 128655746220096) (lf 12819226791) (lf 12819226791)) (lf 5436448837) (lf 131957033582760)) (node (node (lf 10404368998033204142098) (lf 3252619) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825655861) (lf 121510330671253) (lf 140203907735759)) (node (node (lf 6644097059) (lf 1105992) (lf 6644097059) (lf 6644097059)) (lf 35738356244511) (lf 68725718605853) (lf 2072795))) (node (node (node (lf 756683911430455428) (lf 3277079) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 58827831877675) (lf 131952670539816) (lf 58827831877675) (lf 58827831877675)) (lf 125908377182403) (lf 9445746397716005126304)) (node (node (lf 6641530511650192507012) (lf 3342673) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607913) (lf 123159530176596) (lf 132504104607913) (lf 132504104607913)) (lf 5436465223) (lf 68726792478797)) (node (node (lf 12684861595) (lf 3506559) (lf 12684861595) (lf 12684861595)) (lf 101717107875993) (lf 122609976533143) (lf 13577312605488510795824)) (node (node (lf 88253503491431971867082756) (lf 16107233392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117039) (lf 139103322218701) (lf 16980484317))) (node (node (node (lf 253959) (lf 3424553) (lf 253959) (lf 253959)) (node (lf 4094009387) (lf 139650057355316) (lf 4094009387) (lf 4094009387)) (lf 127007486173379) (lf 1603336999258325028)) (node (node (lf 118209782210711) (lf 3408225) (lf 118209782210711) (lf 118209782210711)) (node (lf 33538930286629) (lf 125358956118106) (lf 33538930286629) (lf 33538930286629)) (lf 16040845519) (lf 139104396091621)) (node (node (lf 10805829783) (lf 14362001413) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 5973385289) (lf 132506789224625)) (node (node (lf 1368103) (lf 1187912) (lf 1368103) (lf 1368103)) (lf 11806208975238779568176) (lf 69825364418639) (lf 140203773386943)))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 92369177608216) (lf 1384489) (lf 1384489)) (lf 141300197630113) (lf 9371954918370892693662)) (node (node (lf 1712273) (lf 3473719) (lf 1712273) (lf 1712273)) (node (lf 7449485359) (lf 126456320278586) (lf 7449485359) (lf 7449485359)) (lf 58829979607107) (lf 131407143297191)) (node (node (lf 119309428072601) (lf 3342701) (lf 119309428072601) (lf 119309428072601)) (node (lf 93696104703966975552176150) (lf 139653412798566) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6107586627) (lf 69826572574767)) (node (node (lf 106113677893785) (lf 10200743943) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472877) (lf 12765570287405265141786) (lf 8523800631))) (node (node (node (lf 188423) (lf 3326221) (lf 188423) (lf 188423)) (node (lf 128105521160357) (lf 98967321215016) (lf 128105521160357) (lf 128105521160357)) (lf 1613893) (lf 123710025179297)) (node (node (lf 83417800140907063963435012) (lf 3162439) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 14227767368) (lf 1450033) (lf 1450033)) (lf 7315628109) (lf 59930565173291)) (node (node (lf 120407194820755) (lf 3375485) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542185) (lf 118761551593620) (lf 131407411994799)) (node (node (lf 11476967587) (lf 14362402902) (lf 11476967587) (lf 11476967587)) (lf 34638576148511) (lf 68725718556701) (lf 2089147))) (node (node (node (lf 9887797121271134814212) (lf 3244315) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218878664867) (lf 102266661453876) (lf 96218878664867) (lf 96218878664867)) (lf 1026937276495052932) (lf 7181475939)) (node (node (lf 1237015) (lf 3473749) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497287824) (lf 131955623329876) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7449731147) (lf 62129722662957)) (node (node (lf 14832378013) (lf 10201636888) (lf 14832378013) (lf 14832378013)) (lf 106115288604825) (lf 999917878962077846) (lf 132507192107217)) (node (node (lf 125905424130211) (lf 17046757502) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866551) (lf 8265136760400524181660) (lf 2089087))) (node (node (node (lf 1433745) (lf 3244331) (lf 1433745) (lf 1433745)) (node (lf 4094009381) (lf 116560447045686) (lf 4094009381) (lf 4094009381)) (lf 1035941177349128326) (lf 128108474179749)) (node (node (lf 1253401) (lf 3375461) (lf 1253401) (lf 1253401)) (node (lf 11363446580124630417428) (lf 138553095848026) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 62128917192777) (lf 139104396091565)) (node (node (lf 12819095707) (lf 15033171973) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 6510288921) (lf 9445818464107209818288)) (node (node (lf 88859811084653856798556166) (lf 14362484822) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691421873) (lf 123710025195727) (lf 141304358904033)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 105563317338136) (lf 31338833174537) (lf 31338833174537)) (lf 9445602264933595480224) (lf 53332690018385)) (node (node (lf 5570256915) (lf 3522875) (lf 5570256915) (lf 5570256915)) (node (lf 7449468967) (lf 139650460008506) (lf 7449468967) (lf 7449468967)) (lf 120410416455883) (lf 127558852591782)) (node (node (lf 7969822186296669536392) (lf 3441009) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107859607) (lf 138554572243056) (lf 101717107859607) (lf 101717107859607)) (lf 51133264076869) (lf 69826438291503)) (node (node (lf 7084274890716363292816) (lf 12080021511) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 7084401006900703232156) (lf 1810525) (lf 7986683961))) (node (node (node (lf 1237127) (lf 3260687) (lf 1237127) (lf 1237127)) (node (lf 6789194545579406164104) (lf 11274879016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042021443) (lf 141302345474265)) (node (node (lf 117108257235091) (lf 3408201) (lf 117108257235091) (lf 117108257235091)) (node (lf 91882494649641645356941328) (lf 15301640264) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 1286173) (lf 3473789) (lf 1286173) (lf 1286173)) (lf 4362543145) (lf 52232775721031) (lf 9372026984762366017742)) (node (node (lf 24741763391523) (lf 15033491552) (lf 24741763391523) (lf 24741763391523)) (lf 96114251527134608588390430) (lf 139103322218715) (lf 1144052859522465978))) (node (node (node (lf 1417349) (lf 3277089) (lf 1417349) (lf 1417349)) (node (lf 129205167055019) (lf 117659824472116) (lf 129205167055019) (lf 129205167055019)) (lf 47833655337027) (lf 6913024067)) (node (node (lf 100615582834835) (lf 3424599) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187603) (lf 123159664394326) (lf 3557187603) (lf 3557187603)) (lf 14027448519) (lf 68726792429613)) (node (node (lf 8117414157133615939732) (lf 12214255621) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864792845361676440) (lf 48934106603593) (lf 141303419363505)) (node (node (lf 99517413531813) (lf 11275477032) (lf 99517413531813) (lf 99517413531813)) (lf 7084410014100092207262) (lf 1826911) (lf 14093884494345342271550))) (node (node (node (lf 1695879) (lf 3244337) (lf 1695879) (lf 1695879)) (node (lf 12684992683) (lf 125356540198966) (lf 12684992683) (lf 12684992683)) (lf 48933166964805) (lf 1062977070777794724)) (node (node (lf 84628054252196339615170568) (lf 3506533) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103915996881045) (lf 128657893703776) (lf 103915996881045) (lf 103915996881045)) (lf 132506252353743) (lf 9298240007368016167084)) (node (node (lf 14966841503) (lf 15435874309) (lf 14966841503) (lf 14966841503)) (lf 68723839311925) (lf 123709622509721) (lf 974931)) (node (node (lf 127004935774371) (lf 15033573472) (lf 127004935774371) (lf 127004935774371)) (lf 106115691389089) (lf 123710025162911) (lf 141304224686273))))) (node (node (node (node (node (lf 155655) (lf 1157564759124213952) (lf 155655) (lf 155655)) (node (lf 127005338427555) (lf 15704662122) (lf 127005338427555) (lf 127005338427555)) (lf 106115557171361) (lf 122610245099679)) (node (node (lf 139273) (lf 3424565) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 139650191573046) (lf 12684992677) (lf 12684992677)) (lf 99135164195684672269221896) (lf 13208400242012121219110)) (node (node (lf 88520954929289) (lf 3457383) (lf 88520954929289) (lf 88520954929289)) (node (lf 846777897163456660) (lf 128658162139236) (lf 846777897163456660) (lf 846777897163456660)) (lf 5839167571) (lf 1957999)) (node (node (lf 87045020344130017658339344) (lf 16107217008) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187741) (lf 123159866671256) (lf 1666396739890462770))) (node (node (node (lf 303109) (lf 3211529) (lf 303109) (lf 303109)) (node (lf 10920724719606218129416) (lf 123155503644696) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5033730115) (lf 12986944727638820388896)) (node (node (lf 84672462880915) (lf 3440961) (lf 84672462880915) (lf 84672462880915)) (node (lf 11745452199) (lf 123158187999296) (lf 11745452199) (lf 11745452199)) (lf 1679437) (lf 132506789388457)) (node (node (lf 50031738724379) (lf 3424627) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552431766) (lf 12544182333624451366932) (lf 140203907735783)) (node (node (lf 2885984291) (lf 12885426183) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 68725718605909) (lf 720952))) (node (node (node (lf 79790579942186610048679940) (lf 3227925) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034107016) (lf 125355600674856) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97926090784102505085681668) (lf 9445746397716005191888)) (node (node (lf 117108525703317) (lf 3342667) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751766697) (lf 17046683720) (lf 106114751766697) (lf 106114751766697)) (lf 15906611405) (lf 68726792478821)) (node (node (lf 6241624093) (lf 3408255) (lf 6241624093) (lf 6241624093)) (lf 101717107974297) (lf 122610110881991) (lf 1974385)) (node (node (lf 55528357437477) (lf 15704342535) (lf 55528357437477) (lf 55528357437477)) (lf 106115691372719) (lf 123709890928845) (lf 1711436585126035516))) (node (node (node (lf 253969) (lf 3227943) (lf 253969) (lf 253969)) (node (lf 1053944579064422562) (lf 128654940913716) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687948871) (lf 59930162520101)) (node (node (lf 100615985488019) (lf 3277149) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638579237) (lf 138552827412566) (lf 31339638579237) (lf 31339638579237)) (lf 16040714443) (lf 132507057873069)) (node (node (lf 6375596059) (lf 1089608) (lf 6375596059) (lf 6375596059)) (lf 11584834533905444192282) (lf 5973401625) (lf 132507057660081)) (node (node (lf 8412490009117514285188) (lf 12885426193) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1581121) (lf 52232909938719) (lf 17114718431)))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 16912621692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197728417) (lf 140202699579551)) (node (node (lf 1187977) (lf 3359031) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 117660227125306) (lf 1433647) (lf 1433647)) (lf 12101460473106039078920) (lf 131407277777095)) (node (node (lf 88520954912905) (lf 3391851) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772698647) (lf 128658296356966) (lf 31339772698647) (lf 31339772698647)) (lf 6107619411) (lf 62129856929839)) (node (node (lf 106113677910169) (lf 17046741118) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138605) (lf 52232909905947) (lf 974903))) (node (node (node (lf 1351813) (lf 3244301) (lf 1351813) (lf 1351813)) (node (lf 128104984289447) (lf 131951596797976) (lf 128104984289447) (lf 128104984289447)) (lf 13624713411) (lf 123710025212065)) (node (node (lf 29139004497941) (lf 3490115) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 131954281152576) (lf 16040452263) (lf 16040452263)) (lf 6241787981) (lf 131957033566376)) (node (node (lf 87421711769747) (lf 3449251) (lf 87421711769747) (lf 87421711769747)) (lf 4362543159) (lf 120960776315076) (lf 140203907735727)) (node (node (lf 6644129827) (lf 14227767303) (lf 6644129827) (lf 6644129827)) (lf 69823350956091) (lf 68725987057749) (lf 2072763))) (node (node (node (lf 237585) (lf 3522841) (lf 237585) (lf 237585)) (node (lf 58827831894059) (lf 138549740404776) (lf 58827831894059) (lf 58827831894059)) (lf 125908377247941) (lf 9445746397715736690848)) (node (node (lf 7822122132367603810436) (lf 3375445) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7084346957107568115856) (lf 125358553464916) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6376005711) (lf 68726792478765)) (node (node (lf 14832345243) (lf 139269) (lf 14832345243) (lf 14832345243)) (lf 106115288703145) (lf 122060287959238) (lf 1657386792661942320)) (node (node (lf 88255274378863047984037892) (lf 16912449543) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117023) (lf 139103322218653) (lf 16980484285))) (node (node (node (lf 385055) (lf 3457321) (lf 385055) (lf 385055)) (node (lf 7315234859) (lf 102266795671606) (lf 7315234859) (lf 7315234859)) (lf 127008023044291) (lf 1603340847750348836)) (node (node (lf 6715326495144419672198) (lf 3440993) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339638464533) (lf 126458467762266) (lf 31339638464533) (lf 31339638464533)) (lf 8781650092566125297862) (lf 132507057823949)) (node (node (lf 12819112095) (lf 14362386518) (lf 12819112095) (lf 12819112095)) (lf 35738222026805) (lf 5973385241) (lf 9445818464107210014928)) (node (node (lf 56628540153895) (lf 14227767313) (lf 56628540153895) (lf 56628540153895)) (lf 11806208975238779568160) (lf 69825364418591) (lf 1153061708313116862)))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 98966247473176) (lf 26940786663461) (lf 26940786663461)) (lf 7121298999747529801888) (lf 9371950412022486253726)) (node (node (lf 1204243) (lf 3522871) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 128655343566906) (lf 4228243499) (lf 4228243499)) (lf 12175256455500821782594) (lf 130857454854342)) (node (node (lf 6789122479188201341064) (lf 3285391) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 93696104730989123407757334) (lf 131957099724906) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6107586579) (lf 69826438324327)) (node (node (lf 123705863938201) (lf 10201653272) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472861) (lf 14967087323) (lf 7986798679))) (node (node (node (lf 319495) (lf 3162383) (lf 319495) (lf 319495)) (node (lf 128104447385737) (lf 100066832859176) (lf 128104447385737) (lf 128104447385737)) (lf 46734143692867) (lf 123710025113761)) (node (node (lf 83418980732527781374738436) (lf 3211591) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446959) (lf 14362001480) (lf 62126769446959) (lf 62126769446959)) (lf 13758980293) (lf 61030076801067)) (node (node (lf 837756402579759250) (lf 3391869) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362543157) (lf 120960574849172) (lf 140203773485231)) (node (node (lf 11476983971) (lf 14630469639) (lf 11476983971) (lf 11476983971)) (lf 69823216705591) (lf 105180088500219139439820828) (lf 1925339))) (node (node (node (lf 1286289) (lf 3277083) (lf 1286289) (lf 1286289)) (node (lf 129204227498147) (lf 105565196386356) (lf 129204227498147) (lf 129204227498147)) (lf 8412670172895966150788) (lf 6778806339)) (node (node (lf 47832447000599) (lf 3490133) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 138552693194836) (lf 3691421747) (lf 3691421747)) (lf 6375989319) (lf 68727060930637)) (node (node (lf 12684861589) (lf 11275378728) (lf 12684861589) (lf 12684861589)) (lf 864792845495992488) (lf 122060220711062) (lf 132507192107185)) (node (node (lf 99517413499043) (lf 10200743953) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866543) (lf 9298167940976811278492) (lf 1720444884563640414))) (node (node (node (lf 1695889) (lf 3309867) (lf 1695889) (lf 1695889)) (node (lf 7315234853) (lf 117659958689846) (lf 7315234853) (lf 7315234853)) (lf 1035945575395639430) (lf 130307497435301)) (node (node (lf 48930482233365) (lf 3391845) (lf 48930482233365) (lf 48930482233365)) (node (lf 11363464594523139899412) (lf 139652607492186) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 101553310987325458780586000) (lf 139104127590605)) (node (node (lf 14966579355) (lf 15033475168) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 5973286937) (lf 9445818464106941382832)) (node (node (lf 88859811120685952352403462) (lf 14630469649) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691421857) (lf 123710025195679) (lf 141304358904001)))) (node (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 31339370061861) (lf 10201137176) (lf 31339370061861) (lf 31339370061861)) (lf 9445602264933327044768) (lf 53332555800657)) (node (node (lf 82814444134824463330082835) (lf 3309887) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702699) (lf 12885491776) (lf 11879702699) (lf 11879702699)) (lf 120410416439491) (lf 130857387475110)) (node (node (lf 7969822190145161576584) (lf 3457393) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015642742935) (lf 139654083887216) (lf 105015642742935) (lf 105015642742935)) (lf 51133264076821) (lf 132507192090855)) (node (node (lf 8264866511433774596240) (lf 12080701492) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298023808194401697964) (lf 53332555817045) (lf 966744))) (node (node (node (lf 1368199) (lf 3293455) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 116559507521576) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412161093) (lf 123709890961569)) (node (node (lf 99516339626131) (lf 3424585) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783085) (lf 15435874376) (lf 106114751783085) (lf 106114751783085)) (lf 14832771277) (lf 1941613)) (node (node (lf 1946378261) (lf 3506557) (lf 1946378261) (lf 1946378261)) (lf 4362543129) (lf 103367511432038939215151174) (lf 9372026984762366017710)) (node (node (lf 29139809902627) (lf 15301640199) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405495) (lf 123709890977949) (lf 2072701))) (node (node (node (lf 1417373) (lf 3506467) (lf 1417373) (lf 1417373)) (node (lf 837765199746654370) (lf 119858847760436) (lf 837765199746654370) (lf 837765199746654370)) (lf 56629748359235) (lf 6913024035)) (node (node (lf 118207768879251) (lf 3473751) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959873587) (lf 125358687682646) (lf 3959873587) (lf 3959873587)) (lf 14966989007) (lf 110016382146554406048989228)) (node (node (lf 1302559) (lf 12214902838) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 5973401685) (lf 132507191877809)) (node (node (lf 125905692598437) (lf 12080021521) (lf 125905692598437) (lf 125905692598437)) (lf 9371810785588751548590) (lf 53332690034775) (lf 17249067247))) (node (node (node (lf 1433759) (lf 3309873) (lf 1433759) (lf 1433759)) (node (lf 15906218155) (lf 126456051843126) (lf 15906218155) (lf 15906218155)) (lf 48933703852103) (lf 127558718357668)) (node (node (lf 88520954929301) (lf 3539301) (lf 88520954929301) (lf 88520954929301)) (node (lf 103366442524836) (lf 131956428636256) (lf 103366442524836) (lf 103366442524836)) (lf 132506252353741) (lf 8855504637150434525356)) (node (node (lf 8191210140627843104918) (lf 15436128358) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810925) (lf 123709622493337) (lf 974899)) (node (node (lf 100617059377319) (lf 15301640209) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744825) (lf 140202833862863) (lf 141304224555201))))) (node (node (node (node (node (lf 286727) (lf 1157563658807279808) (lf 286727) (lf 286727)) (node (lf 127005875298467) (lf 16107044881) (lf 127005875298467) (lf 127005875298467)) (lf 141300197728441) (lf 140202699612367)) (node (node (lf 270353) (lf 3473717) (lf 270353) (lf 270353)) (node (lf 15906218149) (lf 105565599039546) (lf 15906218149) (lf 15906218149)) (lf 12101424440460528091144) (lf 13208400238163494748198)) (node (node (lf 119307817394327) (lf 3506535) (lf 119307817394327) (lf 119307817394327)) (node (lf 1499191) (lf 131956697071716) (lf 1499191) (lf 1499191)) (lf 6107603027) (lf 62129856929895)) (node (node (lf 87046200935750735069642768) (lf 16912449541) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139101174472891) (lf 1794139) (lf 1040503))) (node (node (node (lf 565253) (lf 3227913) (lf 565253) (lf 565253)) (node (lf 97318121824421) (lf 125354526933016) (lf 97318121824421) (lf 97318121824421)) (lf 5033746499) (lf 123710025212121)) (node (node (lf 1220629) (lf 3522881) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 125357211287616) (lf 12819226795) (lf 12819226795)) (lf 5436448843) (lf 131957033582820)) (node (node (lf 50031738740763) (lf 3473779) (lf 50031738740763) (lf 50031738740763)) (lf 104465886920854) (lf 121510599237829) (lf 132507192058063)) (node (node (lf 6644080675) (lf 12886007872) (lf 6644080675) (lf 6644080675)) (lf 35738356244535) (lf 51133398294557) (lf 2089213))) (node (node (node (lf 79791760533807327459983364) (lf 3277077) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 126455112319016) (lf 1400875) (lf 1400875)) (lf 117111747289283) (lf 8302034753247350751392)) (node (node (lf 117110136316053) (lf 3178833) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030833321) (lf 117661971955796) (lf 132503030833321) (lf 132503030833321)) (lf 8707854109071898132676) (lf 59930565189709)) (node (node (lf 10805813403) (lf 3441023) (lf 10805813403) (lf 10805813403)) (lf 106115288719529) (lf 122610110881943) (lf 1657386792662171728)) (node (node (lf 55528894308389) (lf 15704580202) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372703) (lf 139103322218709) (lf 17249050861))) (node (node (node (lf 385041) (lf 3309863) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 131953475846196) (lf 1417261) (lf 1417261)) (lf 98530627489893313900199942) (lf 1603340847750594628)) (node (node (lf 118208171532435) (lf 3318163) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538661834789) (lf 139652339056726) (lf 33538661834789) (lf 33538661834789)) (lf 14966972615) (lf 130307900350669)) (node (node (lf 6375858207) (lf 14227767301) (lf 6375858207) (lf 6375858207)) (lf 12819341499) (lf 53332287332425) (lf 141303419314385)) (node (node (lf 8412526040113556504708) (lf 12886089792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356260913) (lf 69825364451407) (lf 17114718399)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 8486322024707362447494) (lf 17046683665) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 141300197695665) (lf 8265145767599913156766)) (node (node (lf 1319057) (lf 3408183) (lf 1319057) (lf 1319057)) (node (lf 3288719399) (lf 123157785346106) (lf 3288719399) (lf 3288719399)) (lf 1663051) (lf 131407277777063)) (node (node (lf 101715631349909) (lf 3441003) (lf 101715631349909) (lf 101715631349909)) (node (lf 93696104730989123407855654) (lf 131956831289446) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5839151171) (lf 69826572574823)) (node (node (lf 123705863954585) (lf 139271) (lf 123705863954585) (lf 123705863954585)) (lf 106115557138589) (lf 12765570287955625001034) (lf 8523800679))) (node (node (node (lf 1613957) (lf 3260685) (lf 1613957) (lf 1613957)) (node (lf 128105521160359) (lf 138548666662936) (lf 128105521160359) (lf 128105521160359)) (lf 13624729795) (lf 123710025179345)) (node (node (lf 46732801155093) (lf 3195205) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 138551351017536) (lf 16040583343) (lf 16040583343)) (lf 6241755205) (lf 1925227)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (lf 3825655849) (lf 990910679573102740) (lf 140203773485287)) (node (node (lf 87650737709102135901454371) (lf 14228185172) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823350956087) (lf 68725987057693) (lf 2089195))) (node (node (node (lf 368657) (lf 3162395) (lf 368657) (lf 368657)) (node (lf 58827831861283) (lf 139649252048936) (lf 58827831861283) (lf 58827831861283)) (lf 954875284410613892) (lf 9445746396616225063072)) (node (node (lf 7822230218758660702340) (lf 3391829) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8855234388183685070992) (lf 126458065109076) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7449747535) (lf 68727060930661)) (node (node (lf 10805813397) (lf 1187973) (lf 10805813397) (lf 10805813397)) (lf 106115288703129) (lf 122060287959190) (lf 1657386792527724592)) (node (node (lf 95119098552483) (lf 16912539772) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309487) (lf 139103053717709) (lf 16980353213))) (node (node (node (lf 9961593105864873607174) (lf 3162411) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094042157) (lf 105565330604086) (lf 4094042157) (lf 4094042157)) (lf 127008023109831) (lf 130307766132933)) (node (node (lf 7895918115861830975622) (lf 3490145) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11363464596172608782372) (lf 128657491050586) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1712209) (lf 132507057823917)) (node (node (lf 14966595743) (lf 14630469637) (lf 14966595743) (lf 14966595743)) (lf 68723839311931) (lf 6510288969) (lf 9445818464107210014896)) (node (node (lf 56628540203047) (lf 14228267092) (lf 56628540203047) (lf 56628540203047)) (lf 11806208974138999439392) (lf 105784551419033653416149022) (lf 141304359002337)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 100065759117336) (lf 31338833174565) (lf 31338833174565)) (lf 9445602264933595545776) (lf 1843297)) (node (node (lf 1812111379) (lf 3359035) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 131953878499386) (lf 7449468971) (lf 7449468971)) (lf 12175328513094859710530) (lf 130857454854310)) (node (node (lf 7969714099905612644488) (lf 3375473) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 93696104730988573316399126) (lf 138554169589866) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1744981) (lf 61030076833871)) (node (node (lf 123708011454621) (lf 11274616839) (lf 123708011454621) (lf 123708011454621)) (lf 139100905971885) (lf 14967070875) (lf 7986798647))) (node (node (node (lf 581639) (lf 3211535) (lf 581639) (lf 581639)) (node (lf 128105521225897) (lf 102265856147496) (lf 128105521225897) (lf 128105521225897)) (lf 55530236715075) (lf 141302345490593)) (node (node (lf 86321931657363) (lf 3342663) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446953) (lf 14630469704) (lf 62126769446953) (lf 62126769446953)) (lf 14832738507) (lf 13355938164705535475786)) (node (node (lf 981871590655615122) (lf 3416479) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639465) (lf 1761367) (lf 140203773452495)) (node (node (lf 93469629776035) (lf 14630838362) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705583) (lf 123709890978005) (lf 1925307))) (node (node (node (lf 1417361) (lf 3178785) (lf 1417361) (lf 1417361)) (node (lf 129205167038635) (lf 12080185396) (lf 129205167038635) (lf 129205167038635)) (lf 1026937276964839556) (lf 6778806307)) (node (node (lf 84022336846697872777953286) (lf 3359063) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959857203) (lf 139652204838996) (lf 3959857203) (lf 3959857203)) (lf 7449862223) (lf 68727060930605)) (node (node (lf 14832345237) (lf 12080021509) (lf 14832345237) (lf 14832345237)) (lf 833265998702641304) (lf 1777753) (lf 132507192074449)) (node (node (lf 125905692565667) (lf 10201735192) (lf 125905692565667) (lf 125905692565667)) (lf 140200551833775) (lf 9298154428528259072156) (lf 1720444884563640382))) (node (node (node (lf 1302663) (lf 3178801) (lf 1302663) (lf 1302663)) (node (lf 11879686315) (lf 119858981978166) (lf 11879686315) (lf 11879686315)) (lf 1035945575865442438) (lf 129757943210180)) (node (node (lf 48930482233353) (lf 3424613) (lf 48930482233353) (lf 48930482233353)) (node (lf 103916265447589) (lf 125359358771296) (lf 103916265447589) (lf 103916265447589)) (lf 101553901350691461298487312) (lf 139104127590573)) (node (node (lf 12819095703) (lf 15301640197) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 123709622509781) (lf 9445818463007429755056)) (node (node (lf 96218610196643) (lf 14630920282) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744829) (lf 123710025162959) (lf 141304358772929)))) (node (node (node (node (lf 873787397950718084) (lf 3547567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31338833158153) (lf 116558433779736) (lf 31338833158153) (lf 31338833158153)) (lf 9445602263833815416992) (lf 12986944728738600517712)) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 116561118134336) (lf 11879702695) (lf 11879702695)) (lf 981897982156300482) (lf 132506789404901)) (node (node (lf 7969822190145161560200) (lf 3482023) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 104465954168998) (lf 139654889193596) (lf 104465954168998) (lf 104465954168998)) (lf 48933972254741) (lf 140203907735787)) (node (node (lf 8265006124671624773776) (lf 12214255623) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9298023808194401697948) (lf 68725987057755) (lf 966712))) (node (node (node (lf 1630343) (lf 3326223) (lf 1630343) (lf 1630343)) (node (lf 8560081976655523119240) (lf 117659019165736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505183301) (lf 141302345474257)) (node (node (lf 117108525670547) (lf 3457353) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783081) (lf 15704342600) (lf 106114751783081) (lf 106114751783081)) (lf 15906513101) (lf 62129722712165)) (node (node (lf 6241361947) (lf 3539325) (lf 6241361947) (lf 6241361947)) (lf 3825541145) (lf 103367511432038939215151126) (lf 8855513644349823500462)) (node (node (lf 55528088969251) (lf 15301927012) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405487) (lf 121510733455565) (lf 208915598770268))) (node (node (node (lf 1679517) (lf 3178789) (lf 1679517) (lf 1679517)) (node (lf 1053937981860438178) (lf 123157382692916) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630151028807) (lf 7181459523)) (node (node (lf 100615985504407) (lf 3490135) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959840803) (lf 126458199326806) (lf 3959840803) (lf 3959840803)) (lf 16040730831) (lf 132507057873125)) (node (node (lf 2214846491) (lf 12885426181) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 48934106603545) (lf 141303419347177)) (node (node (lf 125906229469349) (lf 12080783412) (lf 125906229469349) (lf 125906229469349)) (lf 9371810785588751548574) (lf 69825498701915) (lf 17249067231))) (node (node (node (lf 1695903) (lf 3326257) (lf 1695903) (lf 1695903)) (node (lf 11879686309) (lf 128655075131446) (lf 11879686309) (lf 11879686309)) (lf 48933703852101) (lf 129757741613220)) (node (node (lf 84122774184073) (lf 3359079) (lf 84122774184073) (lf 84122774184073)) (node (lf 103366442524820) (lf 138553498501216) (lf 103366442524820) (lf 103366442524820)) (lf 1008921229322190992) (lf 9298240007368015970476)) (node (node (lf 1318945) (lf 15704342533) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 123159866687700) (lf 811091)) (node (node (lf 127005338443943) (lf 15302008932) (lf 127005338443943) (lf 127005338443943)) (lf 106115691323553) (lf 140202833862815) (lf 141303419248833))))) (node (node (node (node (node (lf 286739) (lf 3162371) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 16107315312) (lf 127005875364007) (lf 127005875364007)) (lf 106115557105825) (lf 140202699612319)) (node (node (lf 401425) (lf 3506485) (lf 401425) (lf 401425)) (node (lf 15906349229) (lf 12482838586) (lf 15906349229) (lf 15906349229)) (lf 12101460469257547055112) (lf 13208400242012120989734)) (node (node (lf 119307280507017) (lf 3539303) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638441930803) (lf 138553766936676) (lf 34638441930803) (lf 34638441930803)) (lf 5704933443) (lf 69826572574827)) (node (node (lf 88521357631641) (lf 16912523388) (lf 88521357631641) (lf 88521357631641)) (lf 103916399665325) (lf 52233044189259) (lf 974951))) (node (node (node (lf 1122437) (lf 3178765) (lf 1122437) (lf 1122437)) (node (lf 92919941079177) (lf 126454038577176) (lf 92919941079177) (lf 92919941079177)) (lf 97322144410151951708749891) (lf 123710025212113)) (node (node (lf 29139004465171) (lf 3547567) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 126456722931776) (lf 16040452267) (lf 16040452267)) (lf 6241755211) (lf 128108541542568)) (node (node (lf 50031738707987) (lf 3506547) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 119311307415701) (lf 132507192058031)) (node (node (lf 2886000675) (lf 589831) (lf 2886000675) (lf 2886000675)) (lf 35738356244527) (lf 68725718605901) (lf 2072811))) (node (node (node (lf 684626317392527492) (lf 3227927) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 58826892337187) (lf 128654135607336) (lf 58826892337187) (lf 58826892337187)) (lf 125907840311491) (lf 9445746397716005191840)) (node (node (lf 117110136348821) (lf 3211601) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607917) (lf 119860995244116) (lf 132504104607917) (lf 132504104607917)) (lf 1695823) (lf 59930565189677)) (node (node (lf 10537361557) (lf 3473791) (lf 10537361557) (lf 10537361557)) (lf 106115288719513) (lf 119311441649815) (lf 1657386792662171696)) (node (node (lf 55528894341157) (lf 16107044871) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117047) (lf 123709890928797) (lf 17249050845))) (node (node (node (lf 647185) (lf 3408169) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 138550545711156) (lf 3020251173) (lf 3020251173)) (lf 118211393151171) (lf 1603340847750594596)) (node (node (lf 118209782145171) (lf 3342687) (lf 118209782145171) (lf 118209782145171)) (node (lf 29140480991253) (lf 123159932829786) (lf 29140480991253) (lf 29140480991253)) (lf 16040714439) (lf 130307900350637)) (node (node (lf 10805829787) (lf 14228168788) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 6510288981) (lf 141303419314353)) (node (node (lf 8412526040113757855876) (lf 589841) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738222010417) (lf 69825364451359) (lf 17114587327)))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 17046839422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197695649) (lf 9371954918371161129118)) (node (node (lf 1450129) (lf 3424567) (lf 1450129) (lf 1450129)) (node (lf 4228259887) (lf 125356808634426) (lf 4228259887) (lf 4228259887)) (lf 58829979623499) (lf 128108608413863)) (node (node (lf 119307817394325) (lf 3457387) (lf 119307817394325) (lf 119307817394325)) (node (lf 93696104730989123407855638) (lf 138553901154406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5839151123) (lf 69826572574799)) (node (node (lf 123708011454623) (lf 1187975) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472885) (lf 12765570287955625000986) (lf 8523800663))) (node (node (node (lf 73735) (lf 3293453) (lf 73735) (lf 73735)) (node (lf 128104984289445) (lf 139648178307096) (lf 128104984289445) (lf 128104984289445)) (lf 111063963566275) (lf 141302345490649)) (node (node (lf 46732801187861) (lf 3293509) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 139650862661696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497029) (lf 61030211084363)) (node (node (lf 102815008776339) (lf 3219847) (lf 102815008776339) (lf 102815008776339)) (lf 3825655833) (lf 120960776315028) (lf 131407411994831)) (node (node (lf 11208532131) (lf 14362001415) (lf 11208532131) (lf 11208532131)) (lf 69823350956063) (lf 68725718556749) (lf 2089179))) (node (node (node (lf 630801) (lf 3195163) (lf 630801) (lf 630801)) (node (lf 10994736874783114616866) (lf 100067638165556) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1026932878448541828) (lf 6913040483)) (node (node (lf 7822230220957683957892) (lf 3424597) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855301943827497320592) (lf 128657088397396) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 5302214727) (lf 62129722662989)) (node (node (lf 12684894365) (lf 10200743941) (lf 12684894365) (lf 12684894365)) (lf 101716973658265) (lf 118761685827734) (lf 141303419363565)) (node (node (lf 99517145063587) (lf 17046683655) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309471) (lf 139103053717661) (lf 1153060608667254972))) (node (node (node (lf 1302673) (lf 3195179) (lf 1302673) (lf 1302673)) (node (lf 7315267629) (lf 12214403126) (lf 7315267629) (lf 7315267629)) (lf 963883583311200390) (lf 130307766132901)) (node (node (lf 7896026205551422750854) (lf 3514795) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11363464596172608782356) (lf 131956025983066) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 62127843418185) (lf 139104396091597)) (node (node (lf 10671579287) (lf 14630821978) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 53332287234073) (lf 8892402629997261095088)) (node (node (lf 88858040197222780681601030) (lf 14362001425) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691421881) (lf 123710025195735) (lf 141304359002305)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 31339370061863) (lf 102264782405656) (lf 31339370061863) (lf 31339370061863)) (lf 9445602264933595545760) (lf 53332690051153)) (node (node (lf 5570207763) (lf 3391803) (lf 5570207763) (lf 5570207763)) (node (lf 4228243495) (lf 138550948364346) (lf 4228243495) (lf 4228243495)) (lf 113813212455107) (lf 1071984270166769830)) (node (node (lf 7969822190145161576596) (lf 3408241) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015777091735) (lf 139653681234026) (lf 105015777091735) (lf 105015777091735)) (lf 51132995624981) (lf 69826438291535)) (node (node (lf 123708011454617) (lf 11275395112) (lf 123708011454617) (lf 123708011454617)) (lf 139100905971869) (lf 999920078253801626) (lf 7986667575))) (node (node (node (lf 1122439) (lf 3244303) (lf 1122439) (lf 1122439)) (node (lf 128104984289417) (lf 105564391079976) (lf 128104984289417) (lf 128104984289417)) (lf 55530505150531) (lf 123709890961617)) (node (node (lf 99516071190675) (lf 3375433) (lf 99516071190675) (lf 99516071190675)) (node (lf 91880723694654925561987088) (lf 15033172040) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15906480331) (lf 13355938164705535475754)) (node (node (lf 981886983952629915) (lf 3441021) (lf 981886983952629915) (lf 981886983952629915)) (lf 3825639449) (lf 52232775721043) (lf 140203773452463)) (node (node (lf 1351717) (lf 15033171975) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 123709890977997) (lf 1794235))) (node (node (node (lf 1679505) (lf 3211553) (lf 1679505) (lf 1679505)) (node (lf 129204361715875) (lf 116560312827956) (lf 129204361715875) (lf 129204361715875)) (lf 1630279) (lf 7181492323)) (node (node (lf 84023517546408279848181766) (lf 3408215) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3557187619) (lf 119861129461846) (lf 3557187619) (lf 3557187619)) (lf 14027448523) (lf 68726792429645)) (node (node (lf 14832607389) (lf 12080685108) (lf 14832607389) (lf 14832607389)) (lf 864792845495894168) (lf 53332287348821) (lf 132507192074417)) (node (node (lf 125906229436579) (lf 11274616849) (lf 125906229436579) (lf 125906229436579)) (lf 140200551833759) (lf 9298167940976408625308) (lf 1720444884563509310))) (node (node (node (lf 1433735) (lf 3211569) (lf 1433735) (lf 1433735)) (node (lf 11611234469) (lf 123157516910646) (lf 11611234469) (lf 11611234469)) (lf 44535120453701) (lf 129757943210148)) (node (node (lf 84628054252200188107210772) (lf 3457381) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101716973625493) (lf 126458870415456) (lf 101716973625493) (lf 101716973625493)) (lf 132505178595533) (lf 9298240007368016167116)) (node (node (lf 14966579351) (lf 15301910628) (lf 14966579351) (lf 14966579351)) (lf 68723570860061) (lf 119311441764505) (lf 974947)) (node (node (lf 100616656707747) (lf 15033171985) (lf 100616656707747) (lf 100616656707747)) (lf 106115691389105) (lf 140202833862871) (lf 141304224686305)))) (node (node (node (node (lf 73733) (lf 3383707) (lf 73733) (lf 73733)) (node (lf 10920724715757726105608) (lf 117657945423896) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1597507) (lf 12986944728738600517664)) (node (node (lf 10403094675) (lf 3375425) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 117660629778496) (lf 12819243183) (lf 12819243183)) (lf 1053955576194228418) (lf 128108608659625)) (node (node (lf 1269787) (lf 3359091) (lf 1269787) (lf 1269787)) (lf 104465954168982) (lf 12544200349672429731908) (lf 132507192090831)) (node (node (lf 1335331) (lf 12214919222) (lf 1335331) (lf 1335331)) (lf 9298023808194401632412) (lf 53332555816989) (lf 7919566904))) (node (node (node (lf 1122313) (lf 3490067) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 119858042454056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042054213) (lf 123709890896033)) (node (node (lf 117110136283283) (lf 3490121) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849705) (lf 16107044936) (lf 132503030849705) (lf 132503030849705)) (lf 14832738501) (lf 68727060930667)) (node (node (lf 2214830101) (lf 3359103) (lf 2214830101) (lf 2214830101)) (lf 106115288719541) (lf 103367511405016791359471638) (lf 9372026984762365821102)) (node (node (lf 55528894275619) (lf 15435874311) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405471) (lf 139103053766869) (lf 208915598770236))) (node (node (node (lf 1679533) (lf 3227941) (lf 1679533) (lf 1679533)) (node (lf 1053944579064430763) (lf 125356405981236) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687899719) (lf 7181459491)) (node (node (lf 118208171548823) (lf 3359067) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959840787) (lf 128657222615126) (lf 3959840787) (lf 3959840787)) (lf 13893198023) (lf 139104396091627)) (node (node (lf 6375612447) (lf 12885991488) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051482) (lf 6510288983) (lf 132507057856721)) (node (node (lf 125906229502117) (lf 12214255633) (lf 125906229502117) (lf 125906229502117)) (lf 9371810785588751483038) (lf 69825498701911) (lf 17249067199))) (node (node (node (lf 1695919) (lf 3375413) (lf 1695919) (lf 1695919)) (node (lf 12685025453) (lf 131953610063926) (lf 12685025453) (lf 12685025453)) (lf 48933703852041) (lf 1892455)) (node (node (lf 101715094462613) (lf 3408231) (lf 101715094462613) (lf 101715094462613)) (node (lf 101167217803412) (lf 139653010145376) (lf 101167217803412) (lf 101167217803412)) (lf 1080978823360118928) (lf 9298226494919463764140)) (node (node (lf 53330676293661) (lf 15704563818) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187765) (lf 119311374647448) (lf 811059)) (node (node (lf 127005875314855) (lf 15435874321) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744801) (lf 122610245099727) (lf 1157564759124345056))))))
set_option maxRecDepth 524288 in
private def p2430996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3141ab4c97886214c2312c05700a6325c31285f70c021742312c05700a618942c985d08427084c3a34ca18d76199264fc5670f35223e495888e993725144a4c92b1201207e4a4881b0a3d18964f68a0f192e326c4ee86251942279464f89e1065232a228ec783123e207c43f88f105e214743344c9f8f0a328c64f8cab811a022c653c0e1068e046a651c08d01160c9c19b8ca299431e144f68333194d326e64b89ed0c52189464d8a0f194232ac4f04cad8ad61e82655cb8519531e146534b85811e0234193832b170a2792653c79f194b15a44f44ca18f0a02340458b8713ca328462d8ca393aa038408d4c5b8ad6316a650c3270686327e3cf856b13a93276029894d01c2039c0654b87811e02345c34c9b992e015c02985d70bde175264cc8d7126a248264bc07300de015c02985930baa1e943094c8b811a022c193833b023627525accb5919153256046808b00de263c07680ef06860472069c78901a614f2649c43f0a3d3246281851e991f1c1c3e94c8d8ef21e6a645c5030a41317e047808b064e0cbc62f4c89840a1a6a452c2050d31207640e88a4990f1c4c3404b3d967a23d2642c4f10e99320e3c589e10f0e2804193833913b23206047808b03fe08e263fc7130d0531f621e866498f71b0c3df4c798ca21b14220866498ef0cf43d14c7585b61e0a639c78b181931c632886bd0cc9202e497880a906b20d40364c6f864e1e8a636c2d3061d31ae38983ad16d5315e047808d06660ca462b89e498d315546324c6781560bba632c327173d318e19982d506d60bb2413c82700a131864f083291715317e12081ff13c1317621f866498b70cec3cf4b5397321992404c80916a5316622f853a98af278462ac3c70835205e33288f5102e24dc3de4c53887e314633288f70a3d2306124824d0b1e163409181270922123c5a84453925a23021cec42b0966114a1cdc39d00b60e6a627c1af06320bfa626c7c11262207c49f8b4a97b713ec5ed4c4b868a31260ff824097430e4c5d04c47897a12e433a4c458e4e080c34a4c43868a0c72620c1950b96191a60ac46d182904b60968596987f12fc2264c3d897e114a61dc7270ee530e616982d514d61ec45414c3782d205d420c4c3587921cac3f54c3386a2065c08d4c31871e0bf2617c5d90fad30b619a87a298570ce43d14c298aee153a613c7230ed530962fa864298470ce43ce4ba3832e2e8a610c56117b9307e2b08b8a983b0b2420a4c1b86662e2a60cc1f70641305e3c3879a917b247445e4c158e4a1a4a609c5550f4530461028320981f1e2c3ce4c0d8aaa1e7a605c7bd18132e544984c078f220eb43eb4c05971214ea46cc92b11b12d665ac853a91ab250446a4c03970223c2600c97917be25d25ffc7890cae2ff622f868097f70cdc3cf4bf98f0a1e6a266c4cb09992fde1a58bbc97eb0d2c5d14bf3857a104a5f8c37f05f52fbe1a582c90825239e1978ba4907b239c40ac06d102a20f25f6c37306bd2fae47e8941116d23ae47588ba97d310a423847178f1a1c5c3e94be78dd601825f2c7850f3921a6495886897c72e544784be197322dfa5efc02500462e325eec7890f352f6e3758774913f1bbc44f4bd9878e2eaa5ebcb3d11052f5659e88ce97a71c34327868097a3117c5e7c64f0d092f361dd831e979707fc34a4bc98f0a1e7a5e3c2a9010123ae40b88ea899b13343e94881926a22025e2c5ef0a992f0e45c88f3926a23ca44fc6f100c11a2638986889117222c4a0889e909b24b44264bc18fae13543ea484f925e213a5dfc497085d2ef6164841a9777112c030486b86da1f0240cc81910d52ee6222852a976f1bd40304bb5836209725d9c5d90fa52ec62358552975f24d44994b4f969e21fa5d6c5dd0fad2eae19f831e975315d42fb854c974f180c2a94ba58f161e7a5d1c2c90839222640e888897430e440304b9f8f0e1e825cec34106412e6e291881b9036234a5ccc52311ef23dc48e88d0910f23bc44348cd926a23325cbcb5d11092e564a0893e97271b344ba4b918b3a1f025c7c45d0d012e36327866890c724a44314895903e22525c5c7890f4122fe40d88be971323644958944970f0cfc5c2c38f08392e0e16a837305d92e064a088fc96ff10fc3344b7d8c9e199a5bdc0bf0a5d2de6225852706020e345bbc38b00c12dd6282878296e719ec33b84c10dda01825b8c67b0cee13042264b6589ce2d925b7c73709ce02025b6c6510d7a1ada5b5c7850fa92da632886c30d692d9e4988909928224225b2c2ad01012d8e186868316c32244481c91d12052d7e05282f096bb206447b4b5996b223525adc3330f392d6640f88ca96af06dc0da4835906a20a6028880d901a20a25aac7050d052d4e403800896a300240288807125a209a5a7c94111152d362aa879a96971e441d987d496931b345a3c3790f7d2d16004806d101624bc41a4b43906a01b259fc11f167d2d06195879c967f02940514b3d902e24da59dc78b0f352ce62b48ab6966f03842a74b358f0e1e72599c1ff0d312cc63c4879c965f03142984b25964a2c8a595c33314d92c965928b2b03ba2cb6536833914652cae592832d0656077451b4b2996522b642b68ab29653157c2b08ab6964f29bc2b08a72964b0c9c17d8b23964229b41998a4e96430ca41958a52963f2c7c562855f15912c7e2b3855b15b1) (ReplayFast.packedGroup 6 0x24544958941120224fc3ce8b6b06520c2452b8d451aca2b2a5f3cd4f14e21e2c5f386cd1ace2b2a5f3cd631b122b543a187bb0ffe36446a78a710f162ac44d689ed17ce0ac415e8747123224544958941120224fc3ce879b16d61f4c194832f061215542ec8a57143a35945658d45159a364e2a5854d08da037c0404d91935a27b44b387030e1a2b34349869508da11ac0fe81f9010200742fc818f025e03940bd4d639a9e29c43c58ab11ac6363e56987fb1b0920be02888e5105d363666b8ac49ac71d0c6c487bb0ffe353c538878b15622f9c1178d6297cf29c43c58be714e21e2c2098d8b832e343450e4be788162f9c3ce4d899a9e29c43c58ab10fea36126c3c6bf0f7d361665e8ac89b0716745634d818eda12f43b94d7f9aca295a6bec92b11ea2404332847717a535266a487449af7065420c48af884222ba405c80b001122be3a38745056e12a443d844311ca22ba6bcc59d19c9203615b8051101a21da456c92f115935de19487a09aeb0cbc3d04d73836207926b8cccd0e8d35be2ce87bc9adb06dc0f4823a9ad70ca46074d69896e1bf26b3cd611acb07745f84d6397e2358652b8d5f86521e726aec32914ad356e0b381450335355e58f879a998f1b343df48fd998e23f26a7c345063a07dc0fd8bcd1a9e355c6accac50ac22ac26abc555135a27b44b380e101d2039c50e8081003a15c42338ac91aab17d42a54d5388ce152a6a8c50b158d353e1a2831d03fe353660b8acc9a971d1c6a4c7bf175e245a5f3c3270652295c1bf84128df31bb45f346f78dee017c37c4d4786660ca454e83bb14e122c649688b09a8b193c3c6870d0d05350e0ff831c9a830b6c1d9835e9a7f2d2c3ea8d3d875629b269dcd3b0f221e5c5724d3b94e61e3c5414d398f121e2c5394d3796221e3c56e43dd840a0c921edc05d00b61bea07cc3dd00f60f6a07bc0f901ee06045208041156d34d62e785cd00c134ce2e485cb00c10e6602e805f073134c60bc83de9a5f13c438286bf0e8934b617f82fb02a6032a695c3c501ba0c7a694c7af0f6e2a62629ca9306da2aa25b8cb71005a19ea628c64f18a51596282856518a12486490878296c71e540f5865716c533060e8867697872f0c2434bc780762f1a64cc029005a14c263ac2d505a629aa5bac43f16ea19945ae89249807193c3288b0a81a71e5c63a8c9901a520ce4968832893f10ac24f48498d02300c332453b8f06326429d40d580da035441c891310912e1616a82ec8fdf1fbc1938b851982278247bc51f11ee19a2683c7931a0d349e36187bc9a4b0ad43a64d238d9a10fc690c7bd1a3f2f5428f48cf9256233a68ec7bd167a199a68dc92b11e933463668bd319a21ef245dc92b11752cc659889f09a3327e42da89ec9a2f024404786bb0ee21dd438d869d14061b0c4fe4ba5998a2e92449c8a711252e1e5c3879e9a2b305c5004d138f5e18e2688c9d519df03844f04b3b878e2cea651c1dd04712cc659885550c721ebc64ecbf9141d316e19b87a296772cec4f04b318c4a2cc42a680e113aa316c5008787193a27b42b5879a993b18e42da89f9190315c43cd4c5b966218942a680e113aa039c2a5894d131e11ac4f4801d0ae61e8c1938ca3067a27744ec81cf19012cc64f0878b0f361e746628ca513d918e63128091011a022c02980570c722cc44f685d10baa192c67787fb141e27943c28d0113e2316c3ce89d5064e0cac645811d193a278266dc78919b533ae2b687a296632cc42e28cea9a0f14ec3408cb39206236a655cc9b0fa52cc631280910c72023402980570ba6192c5988cd513e232cc66289e513c21fd46558a0f13aa1e143cd857313d132563fe89e5066632cc64a4b319a0e2cc44f84d0f83f21a52683c6250c721e743c58d070a9934362b9879a9a17331465189e09a130e8c18e4d0793c203844ea89e91a0b15cc3d14d03864e0472680c55b0f3533fe050854c9237247448d4cfd93da27a4678c5690f35325664a89dc99df1fb4325463980a6015c6778cf113e215d42ea86390aaa15e44ea8b870f45234e0ee869f0cf5221e469888705dd33ee1d587d4996b32d433e4cf98d7a33de3288666970b0c9c62b8b8513b920de41b806c99eb117c29f4cf38d3a19d25c3c33b065e0cdc4f289e1170e2772678c789169933be02980570ba633ae6758ced8f4a283a675c9f913d233a63c28cbc99cf1c0c3b84c5f867a317c4ec48ed91de23b2672c6bf0f792d9e5b386b699c7159c3cf4ce193aa03141a6811c99bf0da43e04cdd86e61f0266dc55f0f353256195833b191627844ea80d9018a325266cc32b174918963128cd513e1335e2b0879a99ab1e243cd856113d1334e501871d0ee12e2e2b18b8a99a32e044984ccd927e331e4a08914998b0234045832706520cbc4ee89d50aee330e062811c8c4b330c5078cc51416331c31285d90b3201cc0378ccd064e32cc4f28cd10c52164c3074cd1811e023420d841d07460da43eb8ccf98121f02666ccc70f39332e60487d299930c9c3ce4cc799861e145074cc58c4a01cc03785bf0b8a183a661c05700a617dc30087a50ba53306047808d0fde315265fc7050cae1a0265ec56d0f3532ee278856d0c3932e60528c96996f02fc1804cb583ba1aa2659c08d01160c9c195833b13c227540708577023532c60708c28995f15b44f44ca986a6)) (q (ReplayFast.packedGroup 6 0x273669c879a93931394270842e938b00f401c854e9383195c3c68c7e937b2be42ce8aec9373264c4d889870f1a29ea4dac3ab076629b24d8c7d7130e34f24cfc99f135b2c5c3618b089353261c53f8c8f14f9269638286b4933f2c5c4c78b089337300c4cbc6c30cc9264e5428c0714d5263e328866492ff25fc58986c31609261e3c883b30fad00a6015802905fd260e4c1856d0ae6288a4c1cab70ae2286a01bc08b006d25fe35f86cd160525de57a859d15d125be4b78ad90ac6288a4b9c0e7063d25be2af8571143d25ae66e87bd0d9a297a4b3ca5d0abe29624b1c3730d9a25045eb87be92bf0174099494d807a00ec34d4941838a2e0a49ac2ff05fa0a0c0f1492f8f0e335a344c78d0d1100764c1801c925b25ac496492b92ce24aa494c95f1251249e4ad8926924b261c492492392e6248a490c98b1241247e4bf891e923b258c48e491392ae244a477c95111dd23964bd88e491c325dc47048df92a6237a46ec96f11b922764a6889c810300ac6a74037804e00da023c027008d007e041801e8087020c021401f805e007a021c02f0085005600a80808027004c04040118022020200ec9c9003924b64d8801c925726b400e4929934a0072493c99f003924964e6801c924726e400e492193a2007248fc9c5003924764d4801c9227266c00e48ef93260072472c9c1003923864de801c91bf265c00e48dd936a007244ec98f003901de03b801c80eb01d400e403d807a007201dc03b003901e603c801c807300e400e4051913a014243ec89d10f901b6472806c80132394004482d922620b2409c913102520464898810901f24a4407485f9252217a423c929108d210e4948842904b24a4412486f925e21ba436c92d10d920fe495883e915724d449048a9926a238244bc935112d20ee4a0883a914f250446f4899914e2262425c8a7109520c64778830813723bc04d485b91de2372213c91d084d1e0e4938782907f248c3c1483b923e1e0a41cc9250f05109e4548426906322ac21341ad90b606b204dc83f013501b641d806c905b20e4036405190620142415c82b00a1204e41680508013204c004481190220022407c80f00112de63288b74805b00b45bc4d1d8d9a3472424c64f109132b619b8cac900f008c4034bd38f1a2f4a5ffc70517fd1a2632b868898af0d1c6954c358fe630d2620c7fb1881306e1938c5696df157c60d44f3807a2dba15cc0870571060e0428182830b02140c240b3804202ca15bc087056d072601181c88397008c0e540d78062035a0f8c03303e107be01981ee83e700cc0f94465806a1192221c0250885011604484f2803f007c0224043803e010a27ac08909e902c601080b09a9f09dc6b94c3f869635925f4c03d17d130f60168c3e88eb00b461e446f807a11ba239c03d08e511c601e847488a300f42384049805a114201bc03700911406048850089fb024427e44ff812213fa064c0290191033601480cc819700a406540cf8052033a166c08f05990b2e04782ca85a3023c1684199811a0662023c037008d066e046819a96cb00f45b240eb807203aa076c03901d9083601d820c841300ec10440ef807203ba226c02d08990b3e04782ce83cf00ac0f3419d811a0672107c03b041d082e01d820a889f00b42274455805a11520f2c02b03c9078e01581e283c300ac0f0485d811a356a24fc4b3093d0e76016839c900f193c32c865b0012072c403892d10b9351e26c869283db353c0f68ac897cf11b434d41ed83da2f9c1e08ad5077629c43c889ad13da0ef41df80811afa2ac2457c6490c86065c2bf41ed83da22bc6c88ac91a8e2f9c1dd8a7107822b543c8879c9a8f2f9c1dd8a711a8e0cbc52b8a1d06fe065c5fa4d919b222b326c9c1910839364660b8d8b8ada2ac26bfc4e909b61dca47ac76d09ba1dd20f6cacd115e07b456488f5127f0c9c59a48f5959a2b4447a8be707822b5438683bb14e224fc59a8d47065e35fc52b8a1d15960dfc0cb86cd083a24ce158874683db07b41938351143a24062b887a283db2b3456881ed11eb1eac56941ed97ce0f0456a870d077629c41d183e3042227ac4b28b6b127e25144a1892b126a23d44808933166a07b46bf8aca88ef11dc3a248af9a9e2b245f383bb14e226b44f683bd077e02041e08ad5115e2ac43c88d7d935a27b43ce879b065e15542b08a1d158a17d46c94d4f97ce0eec53883c115aa1e446a748af97ce0eec53883c115aa1e444578acb1afe1e72457cbe7077629c41e08ad50f2222bc3fe8d4f159122be566864f17ce0fec1dd8a7107822b543c883a315a21c3455888af15921fec56986cd16d624fc4a28d7d0e8922be3c88cbc83db1c343c88d450c9e1b345be8bd303da1d1433287bf04e213c4457490f923a243a6bfc327065235fa441c92b11052fee2b88bfa921724d44854d89828a105a6b0c50b15891b8e27d86488dc31b8437180609a9f32f45584833906601b25f3cd4f14e21e2c5588d891a9e29c43c58be71ac136162fd87ea97cf2f9c6a78a710f162ac41bf8417197a362c5644be79a9e29c43c58ab117ce2b443fe8d849b1f16b41be87c09b1b027c17e4be79a9e29c43c58ab117ce36261a8834b143a295c6b3c57317f502ae055837d05dd2f9e6a78a710f162ac45f38d8c9ac705041774be79a9e29c43c58ab117ce363a49fc78b1232) (ReplayFast.packedGroup 6 0x17b2717c17d0c8d389e71387be99c70dec7174c1d8ff2307264cc55519310fbe17f83ef0601108e211849292b70ca4671402992b61e2c014879c9d1f1e544abc32d0f3900a619383290052255a746c7450f3611ec3404e8b85420b32744c1fd1d0f0af41574e8383f60f0c1914e47832e106a6a2c56912393426228855299a31a4c34c8727041132ce220843916a1316641d893082db05b40ce4beb8f2631625efc5750a5d248e0e38cf68dcf1b9c372806091fb017402d86fe916b32cc34248b397d61222456c395072e0182443c8870a4521de2988ad48c2f077433b451986f20cc40e284a99a36220c33382ed8efe0bb223bc16d0331110e4fc80130022248a21ec7d5084307a468443e586f61b643df421b8caa0b5c45542138d9a193c3c6870d04261f5447e84210d02212466888ff1292009425688f3175e24645be87bf1c8e1d1c0a18271105e0f9443d82b704362cd2210c70d0f1a084c3e9864f0d9a10f426984771232245c68d8baf0cca1ef421084431166119429c879a888712b445684430a321e6a23bc70d0f1a084c3e984d3087a00d43ea88fd02ca193c3668e470e8a20cc40a88c5116a11dc3328b5d12721ef42558617008911de2698421095211942ef804484271c3432786cd128a250c4a38d1b12922ebc48d8b7d0cca2f7c6a282130f7a1efc723874704e20684256828d028620a4417887710c20adc5a381c8887b1c343c6864f0d9a10f43e98945128e346c48d84770cc910f6386878d0c9e1b3421e8e471232346c33284790f3510f6386878d0d9a10f448ac74508f61e6a21ec0350e1a1e3432786cd1232245c48a8d1b175e2e545be866517be1ef43df87d504e210f40a188fd10523a0a47ec70d0d9a0a5c1478d4511fa1d1a742c16f01d53a0e269816516853a0621a8b50977714bc298815717752dde6be8b7696ab195c5aa4e7f8026005401c4e7d832e047238bc5e50e2d39ee38d8694984b13e46124e798f66127c2cb4e7789ca2fa273ac4e717d139ce2258cf29ce313ec3264e6f832e0d1c08e4e6d8a0a163a735c09d019139a616387709ccf065c20b4e658346099c1274e63866e2842730c1a50395397e13f82cc9cbb1b343a24ddb832e376a44cc8991279396e09381230165376e1a38dda9cb3206c3c14e57832e191a72ac4d709fd394e214844e907b16d429745ed907a17b2728c6470c9a136c27f4cf9838a33e2686cd0d1c9f365c3ce4d0d9b46369451c80371baa393c51e8ca71a1a2842727ccd7147139362fc85f51bd1392e6388be3191d392601780331376071410f4e478112021c3a54e45811a024459886489c870ed4720c7110fa92ede3798bb69c7f10fc63846259c7e023404886250c99329e0cb8579194d38fe04680910c9538f62e2852e9c77195c45545a18b22163409381230b422d4271cc5a10a3d38de1b58dbe9c6b0ac42094e338b5a0ddc3e04e3186ea38be36a87be84273514366821316f938b613987be9c5710ac259844e904b20944154e298cba203a706c5770a5d06ae0d58e0c97af2f5c66e4e2797ae0bba6d7c36b1b5d38961d587d68b3f167c71246c189de1b043a24e258246163a0b9c173014521660c1882d10b1388e103869a9c43080418e4e1f828e027c0644d6394da1fe453f437185aa0dc46b14c6785aa0dc46334e1d86ea1efc135835c9c370edc1da8b429b8f1e6c6e38a5c9c330db40c083ea9227277400880150026244a70bc55f15c938565d78cdc9b0716ac6c14e138b66204c4714e1191062502707cb3d0f7d3836358824e9c1737444c14e098ada279a703c4490a55381619a8be49073240c41c4c058bd2301438b4e0394ca1c345304e0194c61c1c5324dff8caa194c4054dfd8e262be26fdcafb0e0e2be26fcc44d0cf937de2818ae49beb2abc1d28a829be70bac5bf4df19bde08142a985ff1bd137be102846d1bd137b616a8371015e0bba6f5c16d083137a600a80110075379e373867c9bcb1a7433b4de3838a19aa6f0c88305de1e7c05285550a5d377e3838b4a8a1310c429141c1866a0b540e045078a0e14244044ddd8ace2fe26edc0e1022d3766289880e9baf368c6ad8bf89bab26c43ce4dd393fe26fc41a4cb991e622043348cb905e137462bb8dcf81c215326e6c65d1b7b14444554da59b7a36945344dcb8aee14aa6e4c1b718c536f66de8a411b4629726decdbd17f2371e2b68a549b8b03840644dc38cf619d414281e09b83311c27e4dbf856a0fa26dec79b0f3a0cd46ad436f868e088e070831e83830dbc0e082ec83e7088c11081a103e536ee0f589c09b7305745a24db788a6209a6dac02100460bc26d9cb890fa536c622f8d069b5f0ad419883e89b5b195c38988ab1b57250c3e94da989ce11ba6d3c449085d259e4b3879a9b4b29346d1c3350f3936860938b5093eb1e9c58b48dd93ea0054008801311b9367e16a88aa9183229c48488c10d6d36764c388ab1285366e3d28ae29b332b7c3968adc9b2f365c19c83331461365e51b833514a526c64d8832d066a293a4d8ca31065228ca186c2db0619264e4d889929b2b182430580149b230e941b683e89afb031c1c682fc9ae735cc519833d142935ce197832d1421359653e86c314f1356e520856d1471353e3cd87850f162a0a69ec16d033534ae37c8061089619f263fc2a7055606d24e8c2030d35))) (q (q (ReplayFast.packedGroup 6 0xc82607ccaf0f452d1e5058cd319c2283c038806f00e6244c60d8c0f13ca15744fc851913b202444ea87a31e4a2dbc2aa878b13e233bc78345198a3224dc5a34c0f99c2283c039807100de244c60d809113aa3c2c1a38c0e9e17023c046805500a63c2c20e4f3983ee0c72607cc0f13c133b66708cec99a7338450786cd19a6281a048c091140215744fc8f378ae2305a799c017035e34b2048c09113d1317e16983108adf10fc2d5881681233ccc330809118be1aac6708a0f0ade278479ac3c7191515be2ae89f90ade239a62fcc5f1a0902466708a0f01221fcc799c9e51e570cec682409199c2283c391855d13f215bc048808f0ee61a8463b89d8834319540d086669bbb0f1c6214ce180e601c40378ce112261e14685c55d13f21e6c64f879d0aaa157c4f68d0b13e133863c28f2b13ca37744f6879b0aba27e4046808b0aaa15c46704ddd8aba37744fc4f3180320322667cccf0fa93cbe2d587bc995f157465789f89e5b039c0514f2b8f0a3c92793c64f0d053c962ae89f90f3a1e6c2aa855f1e493c36361865118f6199c1b48cc5836e0bea652c1af03c532764018770992b090c12081af03c9189621684508abb15744f445b98af6330a2aecc9d0c4a15744f685b9194a0cec7868c94994b16e431287f117ca283a2dccc9d07c616e45078c210aba27b44f885751e4d16e631285b90fa2200264ec6250aba27b404589e50fea283c64e85730ac227544f88ca713c233145f24c9d8c4a27943fa8c9c97bb005c09946258aba27b431285550aea2f744f8455d994a1572794c5b10f8115762ae8c9c887716bc21d851e8abb157479489f10af23c9a794cbdd0aaa156c793c091011a27c45988e458bee1912688c6750cfa08c43544c8b868a350a2aecc8b0f1227542ae879a991727542b58b870676279464e87f51c892e1e2b587a289ab0db43df44cb899613543a24b338e0e33ea2dcc5b90fda322a31cc69f166516e63d285b90122023432486250aaa01bc0398a0f0f0a1ea43098579170e27522dcc5b90c71322e6458a0e99ab1e143eb4c8b8f0a2d343fd89e519aa27c45f2832b19160cec6884f258656322c19d8d1113e13c8e07081129e430bfc04e8d2c9e3f0c94116831e9a3318e4598855f0ab6346278ec8cf191b32342904f1b8d86199a78cc08f011a022c0388327022603644f0820f065a0cac19489d913ca328c4ee4e4b8f0a392a78bc6a11e2b30ac4ec4f13969a14aa40bc6cd102d3c462b08db09a431afc6904f0f9a5e16ac48b8baf19c9334e048808f0d761b0c6694f0d8af62752722c9f10bee3912785c41b07820e82784c08f011607fc1a482409e0f0234045807100de01cc08d8115069e0d24052891313c20b4c782c3791c4d3c0e08e811b013a03ba780c0c50a5d2ed61dd833f00b63bfc0a3814d06ce104c3da829b176a0bea77fc33f05f93bf6164876c87d320741f44efb86423aa418f4ef98f1a1f5277bc155187a3bd600c80ca9c830bfc17d81531c813bce17d8ef1870e0e240304eef85fe0bec33b867b02a61304720c28700c10a3e1478e408da71ef43e086d306ee209a776c2ad07c201f439f47338e621ccc53d821315053bae261815700c137662888dd89dd3165c3db8167028a04ca339c7cf0a6619cc1804ee78d4231f60fe86948daf1b5c63e4ee593c2004c0088015124d3b8e0bb80ea9dc31fe416487749dbf16d45ef4edd818a0bf276dc025004619aa76cc05112221b6a5bbc66305d923be4ea8013002a0044477400b80162dda456c00b115939360058e4c9cff002c73f4bb780162eda373c00b0dcd2eee0058bba9bdf002c6f74de9801637a26f8c00b1be134ae0058d2a80ef002c03b4075801601d201cc00b007101e600580788077002c01d49c58016271201ec00b00792536005894c9a6b002c69a46f980161be2699c00b1a651b8600586e09a5b002c696489f8016227a5d0c00b17412dce0058b7280c3002c0304ed78982113a76ac5e10fa53b4e259849c859f09fc1674ed1829204ca767c2630511096e13b825a9d9b0cb43cf4ec78f4a3b1a765c38f07f2053417e4ec9829a1062763c7ab07c135160a8819a99470d2c6514c99838606f45a84027868a0eec6a1400f868a0c8a006c0e9063d002e013800f001a002c6a28c989d8b03d41f64c99801600340078027193224aa5ebcbd717053b0e0b780ec9d8317846474ebf8ea2192275ec6a11795009e01387a29d7703a41924e9f831e106a4c5c41708261d9c3ff49538a16254a4bdc4350ca619a24a9c5e10a79254627c876a80b303441d1831e805717843eb40298a16176c29e4027864e00a402c80270056305c4bd89511d3e254c0ff8239047e0a7c35082cf13161e6a74fc9510052003c006800b06721e6c49487851d3d25460148c1712f60c9c007800d0016350c18f88df067a1e6c4a8878901c224b24c5c0290f0e1e144bd898b1d730f1c6a14eb383fe350c75982389d6f196432d880e9d6b1a6c18d85529d670a7c1674eb1868e3abe0708bcc9d5b03842bc8bc49d5706643254ea98552082a753c2b506f2352a752cbaf11413a8e1a3819708253a860c786449d3f0f1c4c54e9d86662cd227ac34105fd132626484f49d37168c3e04e998a0a168c2904e978aee14c274ac6a10d29209641280429d27217c0e54e918e0e1f522f6c7d71782) (ReplayFast.packedGroup 6 0x3b401c854b085e149c22a805d01953d7e029804704713d761a482229eb70a141804f5989ca13a46444f5780a634d437e4f5580a6077430b867b098239021d6cb1b075a2aaa7a9ca7703d62bda7a8c6470c9612ec27f430f8f2a32fc5b0830e9de3014c7784f4f80a63b7417f800b1e9b0a0c0ab839e9e970a1c14283029e9303041a682fc9d7f0cec5c3474f8e9e3afa5fdc05306421a645fd86949e8f15347a2c09d01d53d0e2278532893b014c2e185c700c110b626f842d09393d0607383249e7f074463f4f3d803203b2646c16f19193cee07d8f2f829a0662792c6bf14c53c8e34e86949e33168c3de4f178ad210fc2404f159e12284a785ce4b14c53c262b98a549e0f1c4c5314ef9865e293a67ec17919f93b9e3fe8efc9d871e2c5a04eb594b2158452a4e85832e192a741c46d1d6939ce1e583c91225389e163841c9bd3014c3b6876b058e13ec6998ba10f9d378607280749ba713b43b54dad87660b6c18a4d83842629926afc2ad063934660bb8179063d345e0298633032a1b843b84d1583f6310a689ccfb18121352686c2070d29342e45589430fb1332e6658d269093117c389884899fb17c44894ce189aa32be6048e24932f19444cb4c9994a20b6c5274c5998b21ef21ecc17507b132360508132990f014c0088e7e9907360c56485a315cd320606d80cf023931ce02484c498c3037c2a64c4b83f60c72492c05300260054008892497f705d45b24bc7855622725d2c0e90a992276029889c968f0b845a34b3184222cc2505c7d114152dbe3c68dac93371ab44cd49fd8ae2281a491c6c712451cee3c689fc8e731ce403f873a8b4314142d04b4784223432598c7d11a19283e0118c9894170b846864859810a21624bcc9791ba5281e19d87a294071e143e9495b8f16256a500c6eb1ce527f632b8c8693f31c4c77c49f18e4e3b9a015c78f0055254e3c7895293db1cb434d49e9868a3a0a312c5751c7906ae13581aa84b7137c31241b18362096a4f2c0a11d092786029801300220054472492980a6004c0088015125127760508ec293b3014c0088015002625324eac3490f1228f249fc053178d22760098de88fdf078433e455d867e155e1e3831c80a7014c4f4453587660c32048c01703ae34b2037c6a30c2d014e2ae89f90ada014c03789e480a7155c29a8a0b00a61fbc0488a068fdf14d450580530aba27e42ab856d0fe6345c68a45358a6a155e6578a0e8a6b1fbc2ae8ceb13f1024635f87ad1405023e1e8831c811b03841a183208117005c06440739a5a3c8400b8efa80df1e8c04889fd06660ce44ee89d90f360774641405380de27c43c4855d13f2014c4f685570f3501c609f883480df01bc02989ed0aba27e42d5856700e224dc467853500e602946464073864e02444fe808d01160bfc0ee89d9067a0cb44ea8f2313c101c62ae89f900a63cbc4f6406f913a01bc0298cfc80df01cc038806f122602444fe808f01160cd419483330f0e27644f089e514021a7c625489d80a627b429ac55d13f2159c3d1405586e6389a029c053140215744fc807100de01cc3c38535122601545fd89d480ab01540298b47012227f449f81d1113a02e478c8b31012227f402a8b47127e074444e805301723c645008787011a022c606811c927f01cc038806f0a6a244c02a805314021e1c5a3808f01162dbc05c889d127e08e40fb8d5f13c12dbe5a38ba5064e2cc61a8834913ca2784039807100de14d448982d306f2014c50087870aba27e463089371bc22dbc5984c6180ae31cc2974ba580a628043c3808d01162d3408e4535968e02444fe81dd0a6a234e0628581869e0bfa29ac05314021e1c2ae89f91902275202ac05314021e1c04889fd0892015429a8b311e25015e2cc87bc80ab15744fc89f10abe3454029cb47012227f467080550032112446980531a2627c42ae89f913d215b4039807100de02444fe88d312261a7c29585811e123182029c0531a2614ac2998577019101566708b47012227f434f87bb00e201bc02a807300ae342c0ff89e1174a27c423787970d261cb439186fd0c2e357c4894ba5968e342c0ff89e113d215744fc856d1749342e4f4809113fa1a7c2ae89f9011e022c120832719d533be1b987be99db0774674c34b05f533866708a0e995f157467489f8968f27645a38caf0f461e6c19e833506721e143c489d513ba27946768a0e968f27644f0878b12ad02466708a0f0f4a024259dc1b103c5024659d809113aa15745a38743100a342c1a389e10f1633ba685cb3b0aba2d1c3a188050122275468c8cef0f161e244f08eaf13e133be039807100de33bc68589129a3301cc038806f19de244c59d855d168e1d0c4028ce1141e023c046805500a60e8420983c71ad62782677cb3b0aba2d1c3a1880501222754677879b012227546708a0f0f161e244f08ced93e2303e0708bd8968f281c6708a0f16761fcc4f28f25168e33845078b3b0fe627943c38a01195e3c5a5a3cce1141e2cec3f989e5012227545a3878b0f0e27845008f09195e3c525a3cce1141e2cec3f98f2513c92cee04889d519c2283c047808d19da2d1c6778c0f069a2cec20d4c0f8122275467789e5181e3c52677c55d13f215542b38d191e0227b2607c09113aa0d3c6578c0f0656278404889d50f36305c3c48a0113e2334e0ff8c1b81c2)) (q (ReplayFast.packedGroup 6 0x3dc663b8a4490970d0462540f7828a039c0478fb501ee1a5434d854708d611b42a48039190e1ec47c183d5064e0d0419f87eb0f4a212c0eb869d036a201412888fd06022f565ea8155093a032a5eac8570196281e030844b0a55215e02e814d10ad23f61cf805d029e055c42bc4ff0c89212e35587f10c0b260c3d1457d99061f0207bcfb5028a039c068808f06320c6c10381ff040a37c46f780390c121a4c3d287af0f5a1fac2a585550afa24d405280f6892b34b4065805b03c503de35587f10fe612545088a43148e29045258a3f146e1b0c6b7833b01ee212c49e457d8c12152c2aa86930d3a18143fa857d146e281c5084605900a160c6be8da70892125c72080608afb15543fa849598ee30ac50c4145811e1e2450f8495153e051407680190f0e2b747da857d063227f456c85fb0f121e1c7b88adc8afb3e0c64385fb094b27f456c4495828a023c3c4878715ba287c1e38c8b067e28f47c1833d190e17ec0c1445384fa0b320a2c08f0f121e1c56e8fb5143e051454f83c719161fac51e87f5067a060a113c3411ea906766828ab2828b1e240a28ab2830725bc3d141458f12023c7958a1e82331364237408f8f120d0c7d28fab028a089c08c80dd01c23ed47c18df1030601e41028695063a1a6c1e384d91566023c0ce81ad1f5a2b1476e87ad05fe0a0c0e787a50fbe0b2c1cf86ab11fa1dc2123c57b0373127429741ad83ae0bfa0cec789018a3eb45624183823203740a283431f56089c7c18df11f6a1e247d280e1151603c420f84690afa1a6c05280c503d20c6c0ff8a3d03062a7c3c48a3d0672067456241838f122b143bc83e303061e943f587af0f5a2b8c3fa87f315be320c58f8ae10a422f5467241838f122b1426389af13de25a43bd87790eee17642fd860515b22c7c56b859b0a42232c466881b114e23a4736859f0b1a187430f8125024e12940c1885510ae114c4048829092a091c0dc81ac8afb089c7d5811901ba3ed434d81ff0af93ed639a8737190d15f6113801b0232038406e81451f563e941a186930d36081c6f8857d05fe0bf449a8f930ce22efa2bec789147a006c54f857d06722b147d9c789033b3eb45594119844e05147d58fa506862f64190831f1f2e081c10283d7007624fc23487350d263ec40ce81190afb3b7417f893505061e94338839f02ae14ca08ccfb3006e15f408c4fb3806e1e94089819305fe0bf4141839e89372c7c3d1419d9f560d0c18f87e70f123eac11383430642081c0a2820500760c7c1eb893f08d23ec45ec8a9f1f2e06742aa8789185628f20cecfab044e0d0c7cb8321040e0c7c1eb8145040a00ec49f84691f621e245ec8a9f018a00dc56280c1014a28f439a86930ef2046c0ce8ab30ad2126c275842f09da13e421887a515c2148c3d68f65056a234456f86bf12361d3224dc4d7093610ac24b80611f661aac720c1df1c8219f27d9c7a50fe217543214fb19a6a154a7d7cabb1f5b15a43d142278f0e1e2456e8fab0686088c1eb83d513c218241e38aa701c202340a28dcf0aa61554233803b03ee30ac52241459f563e941a1801701b202dc190831f07ae3eb477d80a3028a089c17f4fad9f563e947d64641806e046408986410af93eb605b80d901460d0c190831f07ae07fc01b8145822605143d781369f573e941a187870f0a1e245728b111532088c04680e1040e07fc1028fa7007602dc051803702e2044c6ca83df1f53064409b4fa78f0a1e1c58881ff149a081c3c48ae501c2273c50687790eee107c2358c290a9e154c56a8ac30aaa15e42ec817915fe24fc6ca84e913922bcc34984310b36147c46588d1119a229c5ae88e91cda167c65d812716361a7458484550cd2128c5074fa586861e1c3c287890f622b945888223011a038410381ff079e37bc7d28c130a9d3e961938ae5149a088c19c83bb155d3e8e53b85751a713e861a88197022d3e7e14e82cc9f3b0d1c5e64f9b8d423b82788c7130cae3c427ccc0c105f93e5e0ff83209f2b1e143cd856915711d9e3b3875d05113e4e1c6838b00c13e4606180609f1f1e1c3c58a7a9f1b0d047204f8b9f1628641958a149f170cec1978a6c9f1328a419d8aa888ef193423b86429f0f07dc01d4b9799f22e5c4a0408f864e3e0c047831d0f5a0f1c54f832706660ce452c8a3d039e06d417d8f8584f2097a7c1c3d51f03081c18e4f7f831a0f5c06e817a9efb1c4c65589c09ef73b0c5394f7984ae004a7bbc24503693dd6594879a9ee706dc0e78c6314b13dc6237869a9edf2ca43d14f6d840a07dc3544f6b8eca191a1c1c383070201827b4c2fb19520c027b3c65118f61b0c5b34da98d2a36a434c4ef3947a0ce454f4eeb864e0bfc4d8405380a63baa720c0531c813bbe0298ef29cff014c777400b80a6002a456c053115939360298e4c9be3014c73f4bb780a62eda373c0530dcd2eee0298bba9bdf014c6f74d9580a637c2695c0531a55004e02980128023014c008401580a6005269ac0531b2934ce0298d348df3014c37c4ba180a634ca370c0530dc1227e029889e96e7014c5d0402d80a600b2279c05309e52d960298b72808f014c023474980a62d92030c05300c10ace2b48ab2852b0acc14a87488b7b014c2e085bd00c133d62b08cf49e9f03147a74f658f0e1e245878e8315c53c6e3288f1a9ec70a0c0f24f61813a) (q (ReplayFast.packedGroup 6 0x2bfc2b380cd01ce3efc7ea40cd8f0a2b540208fd3019930462358c1112413f4e3c2878915ca159c0208a690f0e2c447e98fd5985a29327e9c34719a53ee6235869a9f4f1e143c38b110f122b940208fb9019a03847d34fb995aa29a47dc8a2f1fa30cdc5c34fcf840e0f0c7a04fc78c9a3f162fa84fe9f7f0d147cb4fb981ce3e9e1a38ca71f2e00da71fc321063a03a41e18fc508da321a5ccc1ff068a1a845cc4e198642039c4904b9997f6322a360c43f0ef203840748e19145e2c5c0568b991c7d03de7d38fc6811f0a7c3b840418f0e1e143c4808f01ee28bc5728b110d8201042a489291f71010607b87850f0e2c440208fbe9b4f369c3388f2080831e1404780f70d8205e4020893f0f0e2c440ff8785145e1e2457285f515fe15c463b8a4c80831e1407b86c1008221dc3c3869b162121de0bc84e9055a0bde00880151241010636087850f0e03dc588878915ca08140208929088615247e0869a80831e143c380f716220814360878915ca023c5178a4d158615cc0208d9b08ae11b42a18549064a0c840bc8013054a06d40db81d705ee2c247e788f9117e121c218843f10ed3f3e3bb866916fe10c443b4d9b840a229434d84e91f820f740bb8c871b3631fc0eb86aa9f8313a40bc82ad00251b063c2808f01ee28bc7e0878915ca1e1c58886c108da3f34557833b1f491b063c280f70f122b940478a2f0d822abc19d8fc99826152a7dbcc130aa11b063c280f7011e28bc7db86c09ec309145ab46c181ee1e143c48ae50f0e2c447e0833f078a3f2458d83bb15323f341e183a3011e29340ff892901ce2fec34d869f0e0638642718b170d8201e40e78f5f036a2db6161825e8d831e1458486bd15860f8c50689890ef6006c2178f61086230c46388b1d11e22d744798909112a24e448b8b6d1c3a1efc360874704960ddc4064fcd878a24fc19f83c3190e0c827e5c0131ee13f267e285529f8f08144904fc586363f0e6cd869a9f7f023c7df8a2e9f831e1404780f7145e1e1c5888fbf88863ee65268fb7867a3e966828ac29c331cc43978c869b371c943938c869b3331dc51742818ee61dac14082ca9b0b217c41541838c1603a4348855281ef03dc1eb81830c160fa6074831f064e0e9e609854c83071e246cd80f707ae1e243c38add0886023c1d38a9f17560cfc0bb8169063a0fa41c581830c0f1c8c3f987ea83071e2450f8a3d067a3e7c20d87f503050fa620b84130fe63e7c13e82fa874f1e2407b83d70f0e2b742218a3d011e287c3f683a70bb217f4303896f15b22b5c0c0859d0c3e23a45d7886b07d11fb63c4878715ba1c0c3918d9915c21afc15a8d4b06da0fa63d88a8a874f023c3c480f707ae1e1c56e8443147a056c3f587b10f5e1eb456b8adf0f122a2c50f833b07d20e9c1b689af13de03d457087f1030503d619d87870f16361c35f82b5126e24f46a58869103a1c243d183ed00da03d443281f287d32a2c1b68e1915b21fc45708d87056a0fa449e44438682350a07bc08f0f1203dc5ec8443143e2a7c19d819c8887110c3f683d501ee2f6404785f71b0a3aac2a98f7188d611b4008803c9d570814009873517cd36165d48787144e2a9c75f8acc894b053c0cc44438fda0f5404787870f12110c5138add15ee3aac4f0444381ee2f6404787890886129269ac0150022004c496492986823e5a221c0f70fda0f540478d8506420c9c4948ec50e921cd47d88443120223ba494c0f70fda2f641ea808f0c1234d4221892913fa23ba762c55308da27626c2c93f0c1235e26a9c207113a1cd46c247ed81ee0c7c1a08327064a07a45ec808f0f12354c7b88207113a1cd42fd87b10fd61eb46bc8a8b0fda1fc456f8a1f153e28f45718ae10d7e0db415a84d5126e24f4434881d04423b143d14f718f0e289c3c38f659a0a2aea6a9c0f7063e0c9c1928bd9011e1e1c3c48d531f4a081c44e8609094b287c2528a9e9aa703dc18f8327064a023c6a981831af3081c6f785529aa71e1c7d241458e522f1a07bc78701ee3d946a98af7011e289c0a280e71f6e0c9c19d833d063a2a9c52287a5109607dc5878df1007218242338f71161a3ee43ed87ad161635e449b8d1b1f7a3e4c17d81b703ba3c6c5804fbd892e13ac25c842e9ee31fcc7b887ea9f770e340cd4d798f5e1eb45858d7915d53e967d28a269f730cfc18e80e71f720e2c1c68f930336106c14e8f9f1be207dc11286090072119c24b854b085e34b429382fe9f73105c20a819b053a016c0a682cd044a0c0a7dbc78701ee023c5138d531f4b240457b4f658f0e03dc6a98af7011e289c0a280e707aa37c4755c6090f0e0f1c553833b07a22a441d187a50fca1ebc7d28f649c330db47558e189f4b0db470c8aeb1d5722845d78b909aa70514073808f0bee354c3f88f710f621fac1ea83c7062e37c427c8eab0f4a3e9417e8283073e053c0ab86489f4b3cbc32586490aea05540654eab9e420bfc2ba80c71d553dc639587291be1132624384c90915354e047878701ee289c6a985551ee21e1c07b8b0d028a023c0738d530aaa15d43d28b0f159a2aec3bc83411a5a07745808d230b461ebc5754d538f0e03dc0478a27028a2aec2b98fa50f0e17dc0738fb91f6e29141a0831d03ee354c01c4fb98f0e023c51383c71e562a9a7dbc08f0f0e289c7d5c57318ed3e9664383d51096) (ReplayFast.packedGroup 6 0xfa452c80cd0f622a2c3d28ae306e61eb456f8093147a0cd44b18d87056a372456d8937127a02946e18869103a10a411087a307da00ec01f855501e605f450f80d9022936be3c4804107d2296406687b115161e9457183730f5a2b7c0498a3d066a1fa41d183d5078e0f5c3f287df153e34d44bd869309b20a045708d871d4a36ba4bdc3731b7224dc49e8883103a25046d7897a9b7331ec6c3897b95b61a7457043e98fd203341f48c9703060f541eb87e51d8a3aac18d8e9483071fac4bd8325030635e264bc60b0c121f9c3f18c9713b10fa6066804101261fa43ef83e91b72081c7c18325064e03841ac87f50c090fa606687df0fba0fa26dcc041019a024c3f487dd1d563dc42a9854b01c215546dc8a3118ee284a6dcc09318260cd47314c97840e0c94450854913a131be00882071e8127561b98cef11320d7a3f4c7870fd22bdc4ea80410f0e29840498a45066a1e2456e8b571eca289a5abc0e1169315e42a647e98f0e1fa24f6c0e1068e0c8a4eac7890f0e2b7406685f715ee1fa60208a610126291419a8ceb1575024e06680410f0e1e240498a6115ba1fa42fb860b0c122bdc4f083d51eba21de2548a268fd3024c3c3878915ba1fa45668dd1144e2aec2b9804118b62982254c57118b50de60fd832286d70cdc6824295869231ba049c7890fd201040668fa703fe37740498a9e848b1ddc3d186650aaa325a049c041019a1fa47828fa70f121e94571824504220ccc049836b1a85024e78283790666010406687e91f4e1e240ff887715c226bc4f789690ef61ddc1d183d107aa0f5c5458d35098e1cd434d869508d21a7c4a68ab315b6024c3668b49126e24e4498893d1a3612a448d8895103a19943d181bf06ba0d7c1f5847d086a0a546dc42458f121fa402080cd1f4e07fc108824506420c9c1b5c9d5033b067450f4245808203343f48f051f4e1e243d28ae303fe21dc570877b048a0e8c1e883c7062e2a2c54f8bfb06d61a7c56d8b49126e24c444188951ee63ddc1ae4245808203343f48f051f4e1e243d28ae303fe21dc5708c8b1a862a7c1938b570c7227b434d8adb15be1c0c1224b57802e010406687e91f4e08446a189d501da01f400d846e848b1af41bc8b491ece24dc1228b5709513e9e0ff81851f4e005c755887700fe0f5439b8f8307ba322c7ae869b0d2a0c9c11885470a9206d43f582510f4a20147d88ab11a0a28727d8c49d0a5e215c0644fa783fe3a52782c041019a1e2452c8a5503fe061474a8eab07aa3e0c7ae83271a0a284a74ac18511420f543f28e948fd303343c480410fd229643c38a611e0a0c9c7d68a549e0b07fc0c28f971f0625ec7558e959ee21a6a3f4c0cd0f121fa41938333066e3a540ff8f051bba2a7a782c1ff1e6a306c50c4e958fd20cdc19980cd0f0e1e2456e8aa7144e0f1c7ae4e3f857a08e23f4c7870fd23eba71bc01508ce3ec26e4c77b0d7e3c123f4c7e91f6531be1eb8b3f81ba0c8a43bc7231d291fa643b87e8931311ac01e497b81d23ed23f4c1ff019a061445083d51ee21a6c7da87e91f6d22860c283251e823ed47dc803890ef07fc06681851d560f547ae87a310ab15ac2b48a1a830b0f5c75d415d98de0c82066c785158603343c2878915ca038451785730f0a38fa066cfa700821e1453480cd155e0ccc4e78787162226243c48ae50ef6153c2a6846d08d62b0c7e08321064a0e8c0bc8877167e221443f888116ba225445087a31a0a15a42b68a2f15aa2bfc1a48ead149a2bcc6e480b91242067c0098695079a0a9454c81b506d638dc0db835f07d62c6c091815d024e1a740c28b0910aa25ec4044dc99f9618940be8b1d06f20faa59fc7890f0a2b947d3854d0f0e2c442a7846b1f820c940bc83a306422b0c236804114d2033455783330ef637247b88921079a2cfc54c889706d6228417783eb014a05f45c38fcb869200dc08a4dc980260f341528a991b9206d259fc3a30ef600441e68a9906d60bbc59f835e9f831e143c38b110f122b947d38ac30a9a010453480cd155e0ccc10382051c9a33ac57f48779f8221da7d4c35906413e9e3c285551c7f010453480cd155e0ccc3d140f78d3e1a62066c7850f0e2c4471f81ff149a033407b878915ca2b0c7d385550ae6153c0708a2e9f4f01043c28c2d14d138fe06687850f0e2c443c48ae51c7e0d1c51783271f49386607483c5064903de3c2804114d21e1c588878915ca2b0c6088c8b149a0cd407b8e3f068e2e1a608c46d078a0f0c7e540f78f0a1e1c588878915ca2b0c0208a69066a081c70c8dee819b01043c28a690f0e2c443c48ae5019a03dc00b80e71f9e3efc5618a4d066a30447b88e1998ae2e1a608c0410f0a29a452683350f122b940738ac318522e1e6828a2e81ef01043c28a690f122b943c38b11019a03dc360ca2f066e3e9207bc0e118520d1c60840cd8f0a2c6c56a80cd1c3201043c28a690f0e2c443c48ae501ee03840748a2f0ad62e1c52681ff068a322c1e18bfb158637c434f846d16121b0434d40f78f0a1e1c588878915ca3efc5268b87145e0d1c7ce8321044603dc54c4b8780821e145348335170d38663c2804114d21e1c588878915ca039c7df8a4d066a38645c38a2e9c33039c7df8fcf0146006400b83471f3a315c01b8e19022636547d440cd8f0a2b540208a690f0e2c443c48ae51f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x135449b8d1b0cca31742688a711a0a091450a80a5018a3724527407187a61e143c5804115063e3c39b8d3900e204fc53b407180823e3c00f81fd0f0a1e2c54187370d36115c02a8a7f0b3e29e43d28a810d9a0af453787af14ea1ddc2ce8d6f09e215b468e89370f4606dc45d8327091200fc11c401f8f0a1e2c0208a8300aa29fc3d28a810a3201043c5878515061ebc53a801f14ee03d43d28a810b3a015453f8071051626744ef8d6f127224ec48d88ed02be32ec537415f82ca132c036889b077103d63c5804114660ce40c3801f80e21e2c020805514fe28cc1e9878515063e3c39b828b133a277c69c87870bee1e943f58a810fea1ec43d68a6d14d629f419c82b506da0ea435f8d4b0f7e03d43848937127220cc03688691236208443287a31a4a07cc23f801e80e30f4c3c2878b00822a0c7c787371a7215f45368071027f17dc3fa87ea80e31e2c020805514fe34e43c28a830afa29b43d28a8114661ebc53a828b133a29dc2ce807114de00dc278856d0f460c9c19e8d73136206f453887ad14fa1afc6728937127224ec467891b11da3a643a28cbb0c461c240af813f10b106f62bb80c5033a0474297844b0322174a038c78b008234e43c28a830f4a2a042ce805514fe28cc3bb8a790d9a205c6b78431126e346c3338071038606f4527843914e2067450a8d73120110e6020878b14f21ddc02a8a7f0f0a2a0c3d28a810d9a35bc49b8d1b0cce06dc49888950b3a205c4ce89df12b21dec2b3844108723c743d180a5064e0c0c1b4837f14d616341af457d8f160104519878b0082015453f878515061ec43d687a514d629f4540836d0afa361a28cc6bf0a3115f6752857c89a329b41998f8b09a2293a2cfc69f0d2916360918da087a71e2c020805514fe1e1454183c914da0f4c53582a907463e3c39b899d13be25643bd87770d2a29bc3d287ad15021ebc53e836d14ea361c49b8931127a346c44a881d06ba0d7c124824d0246049c2be8a330d3e29e463886d71d0115f619c8dbe8a331eb453e44d1886210fc1f6ca71033b031474b40558f16010469c878515063e3c02a8a6d0e4606743038c3507963b94762846d182a1a6c2a586a10412005c0d780eb02023bac079419d8f16010469c878515063e3c537805514da1fcc2ec85f70c1618243008a771dca29d42b6828b058227c43d887ad146629ac0ce869d1b8230ea0cec0410f1629f43c28a830f4a2a042ce899d13be25643bc877714f2359469389311276229c46088ed0f4616342cf858f09a2187c19e812510b101563c2878b00822a0c69c819d00aa17dc0c3c57d14ed03ce0208fc91a710156020878b01e628cc3c28a830f4a2a040ce805514f21ddc3d88a6b14de061c28c84d5149e24dc68d8c5d1a0a29c450a80c50489061e3d68d6481e71e2c0208f8f0f0a2a0c0c3819d1a721c8c35081f907da03cc4c4869287db061c0208f8f03fa1a8469c8c1511390d4e3058352830f1e143c5804115063e3c3918d39030e16641f68a770bee1fc43d287eb15021ebc53a85a314e23e8c5d48bdf0c8e05d407d8f44830f01047c78d39030e1e143c58a830e461a6c4c4819d00aa29e43bd878914ee17dc3f887a50f5a1fac54087b114fa0e8c5358d2706da24dc4988d1b112a3c6c7b0835c8f1301043c5857c8e171de4649457d99d629ba1f6c0cd0b3a0fa63d28a80830f010469c819d0f161e145418a6f030e01043c5819d07d2341450a43e9808234e406d83a6833b1e143c5804115063e3c391833914661a840ce869486a7182444e419d80821e2c19c8a331f1e07e40fe86a10666293c1f18f8b0f32015453c8d390f0a2a0c39187790d2629bc7b889890c161ec406f80b70f4a29ac2a680a315020db42bb8579026229c4641857d087e347a02ac78b00823e3c34e8055064e0ccc19c8a4f1eaa28ca02ac0411a721e143c58a8314de01540c3c5f7030d01560208f8f1a721a7460a87850f162a0c391869514de015449f87eb0fe2061e6758a7680ab010469c8f8f0f0a1e2c54187230d3a1a4c235869507c6067449381f9035e01545278e7f16e219dc1ab8ca90dda15dc5dd830080ab010469c87850f162a0c7c787230d3a1a54349846b033a249c0fc8037035e1ec453587a5150229bc1f1877b05c20d4c33b8b650d7601540528d05142a037c0c38112833b010469c80f381ca0e9a066c7af14e9024e06c835880e31ddc0e2866680831e2402083e914b203343d88a8b0f4a2b8c1b987ad15be024c51e83350fd203cc57080711b721a7449b8e1115b501c606680710fc61fa434a8693040e13944ec85fd12c503ce06680710fc61f743f3878900820fa452c87b115161e9457187ad15be024c51e83350fd21dec5cb86bf15b6015405287a30aaa2acc59485690bf617f45628d530a621a6c224846e80e30fa43c480cd0f4a2b8c0498a3d0082296419a87e900e21cd439b87ed1a6a2a7c62b819c80e336bc3c4804107d2296406687b115161e9457183730f5a2b7c0498a3d066a26bc4f789690fd21dec3f580f31b7224dc49c893d1106246c40e894103820bbc3d18adb0d3a2acc5948ae10fea1afc54f8ea712f60ad4692870b0e120ea41f684ef00e103ce1f487e9019a1e2434a869312c61fc43fa8ae101e62a7a4b1c78900820fa452c8093147a0cd47b740f38fd208140f487890082) (ReplayFast.packedGroup 6 0x1f5c1dc8ad499271ea44788b5d172a24e43eb8d29163a26b426a8aae990b29346118aae98e30fec5658d0115b530ee00d8049089a19c4259897b92f630360bc81710b2d25ee009893f12670a940da4147828e04ca3bbc07d0f6e01fc3d783e107be1ddc49986710896233c4bd85ff180717c45f6497b8f6601f403f83e1127a0f7c00b897b18062db63548f6d16da0d14190804701fa041c2974c0380fe01f41ef8bed09f21ff43248ee907fa138c3b84bed965205fa5b6c6a91eda0d140da8b6d047125ee03e807f12f6165c26f8b978da2152a4bdc3e11ba2387c4b1c6d10a5d24f603f807d002e1ecc10281b51eb2097c02d81330b2e137c2718c88926701f43db807f0f5e0f8400d8017089e017425981330b2e17fc2f88f59124f0fec7ba490185aa2fb23ccca6114b2298c5ff8a548eef006c3cc877691d3190c1ff864491a3195c34147e99ea629023bbc7b70eee01f403f87af07c219c43f487b310f5233e7c988c1867e0bea43dc01b089a3db443d489b8036005c434859690f706d402f825e8fd31edc3d7877700361a74226807d002e017409987e90b2d21a6099805d08991fa62ff85f107f6355a3eecb0315b62c0455c845f0e750fee3ee87e915c90fde1fd83f70ee120961a68edc90431e240bf481d96061c4c58048178bfe17c43004805859632723f6caf70bbe2b723f4c78d1a6d1f9e6018b030cae2c023eec7931a6d1e6624c844c8f17007c6d147899c2e2bfa3c3cb1b16262c14570878f0ca21e163eb8be30cc91de659489cc8eef006c024473796322c7458a8e4b160d1cb65658ad5159e392c568470b9a76355a384cadb15c231c456f46d18aaa05fa367ca610c3f296430ec92f14a9180658f817e8afb29bc53f8a7d14f634bc53b456f803e393a28cc68f036913c601c803b00ee01e403a8913056a0c9c19483211dc909b61368e1289a31ef43a284ab1c2503be0b780a101dd12363c88dac8903117c2818481117e1e0a23fc05d00be0e821ecc7fd1d090ee62b3855b15fe17bc57242f7864e0ad600f879c852307741a58302848b004c17b41f38ffa39c20dec4b9097e19320bfc01f0f3505f615e815f8786106a0adc2c90d420902020c01f181a14aa00fc0410f16007a09fc71f0e42321a080c0611f263e6207bc4b909fd03ce50a856314e503363518f5480ab0b7c41d401f933a277c3bd80550f0a29fc5418a6f019a056c0de8a81003e15b409f84f107c60f2c3d68a7d0d7e1ec43d78a6b14ea35bc2ce8939126224ec48d889511da1e8c64287450c3a188c19382b105221c240af817d082601b41b4887b06be0d74091824910b20cf415b401f803e34e43c28a83020203dc5388055019a01f47c78a6f14ee3e8c5d4817f02d228547a885730fea07ca066c05514fe34e43c28a831f1e007c08080f714e23b9423682b50f4a2a042a9854b0aee0f6453c86cd01e624dc6b780cc81e7015453f8d390f0a2a0c7c7801f020203dc5388ee508da1e9454085530a9615dc1ec8a790d9a3d1450a87771a3603cc3338327066e06dc17f8a4e820318243058ee481ef007c69c8f8f01ee11b4772878515060ee41e5813f14ee040412243b982023e3c69c80f714de15a402a8a7f003e11b477284570a2a1e1454181bd15020ee42a687ad0f5e29f453a86bf0b461ef449b8939119e22ec48d8e990f460294193847f0fea063c3f5841b0e0624ca23fca6f14ee160c278818b022600fc24443b9820234e409f8a77048b2d24537856903e506f63c287a5150504063c28a8307d2007c69c8f8f01ee11b477280df142a03942358547138a05bc0ba8a6f0ad2015453f878515061de43bb81011a4629e40de8c770a4228cc46588cf03f2242449b848d0b3d06f650a8515014a02b452781d7037a2dc40d683010d160d5c20287ea81ef34e42a5805514fe1e1454187a5150203dc53c85550ef204046918a6e8203168c06640f78aaa34e43c28a831f1e007c1dc810107b2091423f80f708711236381872d14fa1afc67286b50b32168c246859714e903de0fc80f688ff007c7c7878515061e94080855500aa1de401c83d30e5a11fc34f8a7d150229fc3d78a750b463484218867b0cea10bc0ed8d6888ff155421ccd730f450f660758fb5002e0f4e349869b0d3e0822080cf8f0aaa1e145418d39003e042406f81011f6a1a4c34d869f041206b44d887a28773154c69c42b5808234e43c2878b150629dc2fb8fa30a9504fe3c58041027e29ba122c0e50aa506f634f81d116e104fe020878b027e29e42b68055003e1e145418d391f1e06f4236846b1dca182c3d18f8b02fe29b419983391f16293c519857703ba1a7c5b841bd8ada18540de8ee50c16154c06f81f39f161e8a0dec7350c1201c42a987b107b104fe020878b14da015453f8785150634e43bb8ceb064e0ccc19c8f8b09a2293c09f859901ea29c42b783e8827f01043c58a330ada015453f8d390eee205c540813f0e16061c538413f8ada1e2c020805514fe13c44ef89590eee23444668b5d117a23a4332848b0c461b3c368813e830f15dc0ce80c50a5e12fc69988ad03030764181417f8a96153423680df190d04fe0bf8181104903d62bb8f0080e31fac3d28804803f1e2c020805514fe01c45368f8f1a721e145418737003e07f4537859f14f21ddc3d28a810f621eb43668a6b14fa)) (q (ReplayFast.packedGroup 6 0x2ffc5554c0d80fa127c60643598f5e03e41ce81e707be01fc15682a9093e165c0a38d250032028419083591c961a6c1fdc32707f61e721acc6710aa611342288d690d3e0c041ac8ead1b9134961ef807f093e165c0a382a9055a19c403b8ee9026610a422381490d360c045cb83df00fe34941fd880109fe19247ba4d25828e0f7c15480f90d4600dc692817f0aaa045418b811c9a4b387c7d44cad94ca298452a8a5d14c63c3c52b462f955227e455343f795aa29a46568a2e873b1edc3d4839d1a4a079c1d187af0c5e0fdc69483e105520a7c6df8e810bde34ee21885d904621e1c69d86ab19923a1469c8e111d4934e639b87d712862ebc4a28d1b0f3a34e464982e91e16297a752cf010a5e011c05f80c7047201dc0ec844500c13a165728ac30ac22732740cd251a520f8403f86110bb238446928d2908621cdc3ff83e1053e0aa41d186a50d563a0400f87d7128a250c68d8baf19923a1469c8c93036e0da411c841d008e042c2974e859e0214bc7a280bf1312153a740caff158615b46a74d299a4a10c41e18e810bb23a142f88d289d0b3a046928bed11df0f0c4778e9891d33494470849f09ae23a24bdc5751975238647085968f0b3c1c53043f79a4a1ebc3c283e1055a36fc1fb829f0bde18bc3fe87710c6625ea424c6c3109125ee14f8d3b0f3a0c9c20e8c711a9e2c9c1948eb4924f2a0c1948a6891c3051c297478587ee18bc3d78d2503ce0e8c21883c3124e17642f88245002a0044492801f11c2247c32886c30f09249e1ce83f71a4a38ac2cb81470da220f2489c33f12690fde31787af073a34940f3891307c201fc1568dbf1ad60fdc70885d91a4a0f8403f861105520ab4493852f0f2a1f9c14f82a900fe0e8c2188be90d4e153c7a280fd047206dc4bd87d70f36251468d8669157215b457a49278d4214bc34d8429007a02fc6e449138c5e1ebc1ce8d2503ce0f0c74086d1124d23be2aa83c30bfe15dc7e6891318b623ba3cfc01f0f3d249e74289271d3317fc74bc01500222712742cbed0bfe3dc4643854e9d03349400f8cd7028e38ac2cb4e798da232ee2a6854b190e32760738467007918be3d78d2507be03e415682a91b7e18bc64e85ef00fe392c34d86a4993b01fc30886a50d36152470b462f873a34943d783df055a0a7c6df83a301f201fc64e85ef0bb20aa465d462d8c5a18ba738c92f154d18be31787709977007c03f8e630f3a0c9c65d8cd7969a14ba65dc4310642027407680fd0d4e32ec66b4d2580fa34926dfc07f093e36fc2cb4e638d36392e214846e9c3f02840764e1785ee0c82708c5551a9d372600f8da49b7f0e7403d814712c536e658a8713161d32766b58c9c9b5f0d3c17e4d6b897213f26abcae5162224bc5614d29848a0054008891f11c2392c00e4b2b803e34021cec7b707392c865908b2a92b7327c57f48179a020aca1cec39d02e2257a1cec95b073a165c0bc8817002a0122662c7f90ee132ee0db8238828f027c0a34c9392fe1efa5cec7a90f5e34a458e8aaf135a267c59e84d492b7355c15482ad0d361a943d48d5705520ab434d87af053e01ec65d83a308621dc400f8b9d19260f0c68e8cc50bb235ac3eb89451a36353c6d6895b190936b600f8ad3193e2bf24adc99b159629e457a895b14bd35ae3d78ad514d22a0c4ad8afe998b0e744af8596992710c43d787a9003e0e74401895f0b2e17642f78c93133e1f5c4a289490fba1e6c642899b19532b4c6808ae2990b2af42b48ace933f267c58e495f8092115400c895e973b1ebc5ce8c85195203e265dc4b908a932a663887af1aae0aa4156869b0f2a1f9c14f83a308621a9c1a5845505f612e40db8d1d195232ec5654c858f5e2e7407c8c711aae0aa4156869b00f60e742cb86a70696012417e8019028d31c614f82ad1f260fd425c8770973b355c15482ad0d361ea43d7829f00f60e740f383a308620f0c22a805d00be12e46b4877110062e742cb8c850bde0d046628c70973b04cc646809f173a078c1804d219dd21912642c7af0f52321400f85d919261f5c2f78943175e1e741938da11a4235ac6808ad29b433e545654d6b803e3c346908d01159d35a602e805f073d355e214804883cf1edc0f347959a3e2a0c3ca8b108eef007c69141e78eee349400982a5127e079c33881b49aa7007c6ea45438a8611ba692c17902e239e20f3c7b303cd25ee00f83a316122bfc0bf86690ae2324c51783c3018a34da0f3c1e70eee127c3d7807b0036005c218844f00ba12e4099859712f606dc2ec87a90fce0a7c15683a30d4a1a9c3b881cf003e335c2f78803078634dc3eb89451a3619a453c8d6b14bd335e00f87e718761f5c4a28d1b129219a43ee4c3b803e2b0c66b8ae483cf1ddc24f87af055a01ec61d801b002e10c4227805d00be12e44bd81330b2e17644e8846f0bde15240f3423192fe349458341e78f5206dc15483a303ce1aac0e78231064234dc00f87d7128a250c68d8baf1a722c1c58a8e4b163134e64bf866b0f7e2a3c1b98a5e9a6f2a0c6b58a6883cf0a7c15686a10ee2079c40183f5104a0f0c21cc9830871349658a86bd1631348e7c5879c990b007c6424b53963a2c2456a89ad16a5348651e8c23153d30ee3bb8c3a9a3f1e343c88a7a98e31f9c6548c709a3b1ff43b84cbb993e2bd2654c01f0bb219a43cd88f1172a) (q (ReplayFast.packedGroup 6 0x1f44f081329f3337241ab82fc9f2b113c02e8e2b097e165c6468f1f1c56113c353805d097e165c64685530d1e0c927c7c2c10ee13dde2da8474961b2c34386870716152c36586871316253dce2f884ea80171edc0054f679ae61e72787ca6f0ada29da785ca790652297a696cac315fe337e2b6817e92671a8c22748ef82ea321a005c7b30015175e2928c3c81f316ec030400b8016164c07c41e795a6140c57140f983ce002c49980190852112447787a90f5e19c425f8599074603e42eb8b97003e3c3c7b28ca919ba29946728a628baf1a7c5cb83ef803e3c2a18bc7030d3503e62cc8cd50bae0c5c1f780f8862f0e8c7678cdf1d5a154c18b8d2c99bf007c6548cdf12622e5400f879b1836321440b87d50e0e2b42767c30105f60d0c06548ef9266002c00c87a90f5e079c22484290ce212fc351869d1cf216ec47780f91aa60fbe1f78f931d03032c1a682fa91df39e42dd806100363aa400c85991d021b4400d854b003e0e8c7878f6519521f041b488ef058e0f0c7674f6595122a1c3cd855915153a061d18f651d5a154c18b8e809ecb007c74c80cb06860bec7878cdf19513c3e4988b950f36306c642881713f22b3274cc2f705fd39e62eb8dc919ab05540ab83009267079c0058cd50f5e16d429289331d3224b42288e78925b01f44964e9991be373c5f649338a5219c434f893301f2007c1f78dd4926716d4292867117da152c2a6846d0d1e05d407380391266321a73cc54b17d91e663cc8a649abb2c545608ae3161e2ffc58c4cfd9f260a4266acc3d001532de56a8a0b14ad30362b5855b143d267e775879c92430d0c17f41e78f66079a0b8c17502e2028c03a48ef86e60db452943ff897e1154292854a83cf30342ec87af001624842df85b50b320e8c21883ff03ce2fb21ffc2310e6e1ef449b89311a362e5466a899e83cf10c41d187af001624842df8c0d0bb216d425f852502f217fc49f8cfd003e1e7419387e71ad632dc2de8529089e1a9c00d801511de0ab41528e6907ea0ffc3b381b703b208cc08e81e699fb394c7e1854e996f0f7c401808f855a023a4b3c01f12cd303600584bf1ca62484292854b180716d45f6492d80fe0f82495c4bf089d248600588e9897e1152472c2c71989002e3d9800a873b3bc418041e783ce25143eb88e883cf346c334879d02bb29e41978a2480171edc0054107993627e200ec921125624b448f891d1e3a2392005c7a9073a041c22584490f5e0574606867103ce002c00e83e1003e0aa414f807707f2354c6a7879d0aaa0c9c29782390172011a4f0cd4f0aaa260c05c852e91d3249c3ce401d889230341d183c311d21764601801f1d32355c5f687d70be2251400889e11a6a252400e891f123a117c65f4c0387863d8474c8c0291d30f0c606801f1cf22fb45a688e891bf260c0bf400b873a041c22584490f5e0574606867103ce1a8c00583e100ee354c1fccf93196d002e1ce86a3020e112c224815d181a19c40f383c307f2002c74c801f0f361e7459485f119fa004419a88de80170cfc00582fa87f30e7434e810702ba0fe45f686d111d133fe3e085ab159e31c66c38ad093ab2c5c58e8ad515862c6c5888f0f15fd18b616a89d48a872a6458e8a691a5233ba083c7af0c5a007c0ae839d03ce0e8c08385d90a8633fc6388f650bde353c3ce8b27102e35727b2c01f1b8e27943eb89471236328e6d6879d065215f2638c01f0d3e37522a1c1e7073a05743d7862d020e30341f0807f05520ab42a18c71053e0aa433886a90696328c17d80471f26111c03b80b707dd31c63d78c0d0c5a0f840ae839d0ce231c417b82fa9e3b140c78845438ce21a6c214854308de15244c48bc507de02dc58fc9831a9d27965618109997a2bfa083cc0d07c201fc24f829f05520ab43388597028e0fbc58f8cff1ea619c43548be90aa6152c4f28109020e08e267fc6a31aa52c7e78e869b02fe26242aa8cfe8c5b05741e18c0d03ce18b474c801f0f362c7c2f88015002234d42ad892a9ec31cfc4ec4e9987861b4474c462d8c5a3d4e00f8d5982fe205c6ac4f1d803e1a7c785c17f18363c14700c5610ab62ac260dcc1b15a932467008a688c5b30340ae81e7078618b464886d1193b153464e854a87f30e74606815d03ce0f0c3518c911e1613e43fe864907fa06541fc8d1d1df6138c64685969e1705fc2aa8dcf130532466438be90aa512ce467833f09660bfc0a385968c5b30347b88b968b2b12cc215844c8a8b3e4c18043599cb232420aec7a902ba30343d783df00fe079c14f82a505520ab407c839d0ce20d64224844b00ee3c1c29785430b2a028c18b854501b21a6c30880470c5a08e43544f07817e02f41cd828900c13c165058a5898372b0c2ac8ae486b330343d783df05520ab403f83591836392c00f869b0d9f1e6c3ce86cf102e0ccc54e4c1b86b21ebc0ae839d0bde30341ef829f055203e433882f71836011c11c8dc89d4f0ccc15a43598f5e057460683df053e0aa407c839d0ce20d6400f8ea706860bfc19080fd04723b163cd8817153a308c51d4ea7981a0f7c15480f90ce20bdc740435981f217bc04683591d033c841904359864e18120aecc0d0f5e0f7c03f849f03ce0aa407c839d0b2e1ea40a383590a5e11242aa8077014205726dfcc9b0e7534a658b86bf1635349654f8a9b154e) (ReplayFast.packedGroup 6 0x113425c805d0b2a1aa40888c8d0b2e17c47258f61040e1a6c15381b51fbe0c04049411182623d842f886430c920c7c088857e8263081c192412d8f661ebc0248671001601f403d849f05a204b434e86a308a22e9c12f844b07f608340988bed0be61ff40c785192002191c3b48f930af60d5420d413180f6012409686a30d3a1ebc3d9807d093e0b442288ba70ce2097c1fd8741003e04c42cb85f31ad62014401877104fe3da46d2413180f608340988075036a3e147b48d528c8337d454c43fb80f61a74351807d093e0b4400583250416005c18f83271ede17cc77483fb0eca304c32343fb8be6304c690425f80fa127c1688451174e01ec226805f0972097c1fd820d036a01d409885970be61de21fdc3fb17da14663fe8ffc87f701ec02f805d00fa1d041688d69100a17cc7fe85970262059c7678645019e15fc1fd864089372a441d58aa6825b1ecc03e849f05a21ebc024800b0936112c27f812d0d3e114478f8ba70a323e9c7f587788a3320047fe8bec85a305dc801412d8f6601f424f800b00921ebc24d844b0ce21aa416885191c32180c2cb812d026205bc03080750aa63e6434787ff200209e40da4e198ce21de403e844b09fe3fac0168d528a331aa428c8e190c0603a434785528a331aa403e807b0e7e007c7258fc101c61a32168c04900161ebc3d9849b0d5201f424f844b09fe01ec39f867110020b447fe85190ef2180c2cb816f1e0f1b442a6470b95322c745578d2909a9146603e851908de1a3c75d451980f632247e082630262038c78380a2893701f424f849b0a321a7c228844d09721c2c7f79005a00a2fb2385c8011ffa1c2c802c6030aa6400e0b785968a33126c03e849f0ce21aa422684b90a323fbc80186030e15400e3ff807b00be0b342cb81670832106c23f834d163d37de6fb8ad48a3301ec02f825f10023ff438586030b2e04c40b780750a32154a7fec5f31ffa165a7eccfd90fa540062cb812d0262059c0308075083209d40da449b80fa127c03d867110f601d409880e30b2e0c7c2f98603064e126a7ffcc8f15293ff60b386489317332420a4235931608d420c4ffb9992104a7fcc0c3048d003e01c803b001d3fde5348333155d0436297864d1e5e043405c80fb06463fd67b6803a9fe70d0417d4ff184fe0e827f7ce111fd53fb61a2801103f627a415e80d91ebd3fae2f98ea09fd30d747f3c161025109be3a5826f0e8930366068ac50ac628727f2c36106be0a4c1274d8994de29ec4978a728e3b1c743f54149829236227f1c22b08253b260a98ec89fc32b642d58ac4839336140e449d193b227444a640498f5201227efc09d00713f762d58af69fb70ca419b8a1480931ecc0244fd99fb21c3453f898715293f66548898714f53f5e591879c9f9307d40da4d39839a06d2099c13100e9027e3668cee809304cc0058fc9125601243d78d39013d3f560ec82fa9f9f17bc2a54d39889e017425c86d104591e1e400864902ce0662116c6a51c5608c42188fa30bb217cc2f885ef0e6e3d84725801f03fa1a6c3818fcf1d0a1f4c3ce89451286346c5d78709045a3ea43cd87bf0f0e2d04197856106d234e47d8882515353f4e2b08ac29f9f322c6a18801069211da53cca79042629fa7c3cf1f188602747c34c6f84262aaa04fc0490f5e113c04f86d10d4a14bc6378bec9b8b2f8c1164c6f80ba1ffc30185ff1ec231bc00f879d064e3714780847f16460af420a4dc5864e34f47c582bd083531be2218f1f18de371204fc44f00ba1ebc3528e2b0092165c00f8c8d169a165c29788e10a9a027c03e807b1c9601d439f81f90d353f2e78f8341063a08a40fb803b013a13d27e4c1330d553f0e0e981b504f20c027e0cc891299101617f83011ad21014201864c9eef0dcc1b049c58a9e02744e24093864a0c7404980389933051c1804c7595c62c3c5f58ac0932f31d464c4821876629c2099c7a90f5e04cc41085ef1eee002c02489971f653ede64d87d89f67007c3ce8d4f0aaa2c9c194832f1f623c0475a4fb1943e158450d4f678e4e0b0468e4e638f3a398c2bd8d729cc71e746b98f011361265e2f785f10be6265c353801f1be33c7c6d0cc8703f626e6664831c932f265c0088df1113a0c924cbc727040e398a410c7af0266002c410496f937235a44a282fb1a3606dc3348da092cf007c7b348218b26113c02488210d42007c7ba85ff08a2259c6a7879d0aaa260c193852f1e02153c07d847f13162c8a4b3cf751eba24ce4c1879a904301242c9801f11be36943688f0088eb2a1c2b68a8c845b3ea41d98996826704cc3d7822d097e175c23a85291eee394c499854b1042259c7c9882505fa25bc19f8d4e92cf007c4b3422d8f5e002c7d88e2b089e012411684b91c223e8a6bac01f150635d45174fb1845a38ac227859700ba32347088fb0932f265c5474fa99f5229e27d8c54d0ef1265e4cb8a929f5329f46b2898e92cf375c4b34133801604cc7bb822d1eee38ac22780490b2e017425c8c8d1f323e8c7d3c55513993e8e2cb864502ce23827ccc57517893e5654783ab15491a36664831e845b38ac227859700ba12e46468325063e08b435383dd0d1e1a34103803b09d604c4008413382662fb24f0ca9307562aa2099c7af001638ac227804900ba12fc6b48597191a15342a985271f2a15dc7cc86a108a2)))) (q (q (ReplayFast.packedGroup 6 0x5b6386868682072c642d58afa80933f74587401d803a01242df8c3c80931ebc0248103003a30f42da85290d3e175c25f86710016007c26f801f0d3e393c2da85bd17da0c0413f82790b2615342a5868f0d1611b41578fc3129a03944ec41038f5e00742eb84bf009219c408186a3187a14a40b64581995e21aa0b6c5b517da170400f816d09bf15146d2416d803e3a640b6423590d6302467d41038f5e007c00e85d7097e16640248671001630f435485c10a5216f42da87ff17da137c1618cfd046a0da4081855195fa32f456041038d520b0c00f87c1126e24e4498888f12362e543cd879d13060c9c20d85511a6e11d408185d91fb1040e2a680d1020608e40f4848d0f6615f22a8c9ed12e63fd211ac235082a0d440cd8d3d00fa30dc228855089bf007c26f816d8f361e744c18327164603846e7816d022d137e00f84f50b02348a1cdc327069a30343d0412d81ba321a064ca3515223a3c535401d8f520072049ca8719e22a2200ec7af00921ecc09680930d46032400e839b081e007c6ea80f5163d0e6e1cd844d9652353a1cdc01f07360c8c6ea439b880a353a00ec0c90092024c351869d025a1ecc3d78671003a13c42ca844d00ba137c00f85190bb2165c0a38c8d0736153228cc51914f6255c52245198a323df43f4879b193e362a28cca471d1e29f2278cb11149a3a3c54144df803e17bc2cb8147191a2f141cdc5551dd61e8200ecbed0f5e1ecc02480930d3a1a8c00f80c9089a12e4096800b1d8a1ff445785d90be20074160879d064e391c6b940c98f5e0124049869d0d4604b43d98671001603241cd840f1b921ebc3d9804901261a7435180c9001619c4096839b081e007c07a8932893f2ab419c8a4a8737007c226839b0bde17fc2288da500ba11cc1a1833f0b0635a42a780e71d9d11ce111807287732b541dc879a8737113402e85951136165c6468553064a114403f820a81930124049812d001603245f68473003e0e6c3fe817f0aaa10141a381970c9a1da420d44398bb2191a1cdc39b087219c42bd852f018602e469584f101fe08040d9889d0ece13e42f8864281ff0c7407f832488e7007c19184398f3610167d885730ac62aca191c57b1e01032600f8f750092024c22684b90b2a1ebc34e86a3025a1ecc338800b019211fc2b787fd115e17642f8801f0ffa0074160898a803b004c008801c819303240a385970be204c419f8261058234745e38c7f1fbe0c8a130c89d190e0c8a098c01f1d890326490857f0809024e09687b30f5e01240058093003e0324098844b04c2103c3ff84391aa61a7c3ce879b064e15544c1852f01860184161841b01f630a42a684e508a110e6130844b0ce21d9420780f50871103e2f7857511c2127c26f854a84c3007c4008fd701ea3e2c23986048263032400f86710b2a113402e813104c214643ff89e5081e11fc6e3823503360d4420a82bd0d1a17fc3ce83291dc91a362cb8c8d1c221532207c34b081e0bec2ec83690d9e250c5d7879b1b5a321467f8d8715f5146600f85ef0b2e32345a6854c84c3113402e801f04c227946a984b3881e1764367841192862ebc6d6879d0f360c9c6ad8c8505f60cb41b48d8714fd103e2ca8597028e32342a682ff069a160a130c6a9089a017c02e85950bde165c0a38c8d10d2154c00b868f0d163dc413082af046e354a200c6bf0e8d08de17f8401060104c600f86711ad214647eb40c9803e19c4098823708961a3434f8d571b1227342aa8b290a5e1d9406485d90d9e1e744a2832912921e62064c7650966238424f84d700fe19140ca8197081e104406480470472005c10747659f2633a2346c1310ce2112c00f8d531f26146666482fa846f04c400f844d0972146434f8d5717da27342aa8c85181a0d440cb8f030c8a08dc2ec84130d9e0da44a2894312922ebc6ae881718e1146600f8f750c2a007c2c285190d1a17643678943128e2ebc48d89cd102e3214136c9eb12ca2b4c1368ad08d9f26a47ff8a928d1b19c400f85950b2e051c4cf4519949a306c7668a82826304c400f89cd0aaa14bc3ce8f8b018a2c8a259c6431caa2382098c01f089a35a4592879c821b292c5608339183d024e09687b30f5e0124338800b012604c4354810d09660d144b9800f1c422db2259c6a9003e200478f80e1126611ce76f85ef0aea3cbc323410d8d52165422684b9021a0d144b9800f1c4221ea086c05d0d52007c0868f1f01c224ca098c671001604c40738039127a127c7b08c7f13a215242a388e1113504c60988d95064904362f78ead0f0e165a049c7af025a1ecc02486710016007c049869f08e604347c38cd6821b007c4008f1f1b423dd42f8810d11c2165c2bd8e1e821b135c5a6810c88e711cc39c801f0b2a113425c84b31e3e14647b98f748a330d147f68c871c42003a259c01f1ad23fcc367425f953e340454e40938f661ebc00f8049001619c409680930d521a3412f893d1fbe335a1fdca0b14c909b635f8d8719ca1c1c3a38745028612ac13642cd9416298a12fc6a9003e097a050c0a1007104467928a6481271aa4049811107de0cfc5d584b305fe18442728d9b1fbd044622684b900ba1654354801f022232342cb85f104bf3d84106c2071371044602f813102222eac7b082cd08fe17c4751831f0afe103c3224093889a007c4008d691eea) (ReplayFast.packedGroup 6 0x16d407a8a3c87db29bc593856907d926d6336800a9353007c6a989a914aa28c46d28be50f360cf42b08a131d5a29624d4cd53003e2f943cd8335066e28e46ad8a110ac23ab451e496f961a2daa4b1ce110a55257e560845f15c5255e3948770923b1ca43f548e989ee1dc23c3c8ff122e1a043a2879b08f62b0a39ccc0b0fa91cde2de85328e5b16f407c83ac8c833ab450c463d88ae32fa205c64308161912080c34d0201180e0098015002234d42b0891c81f316dc07c45ff8af20f6207bc3bd01ed17ce2aa8b290be316d429545598ab236c228cca4b067a28b21ffc6d10a550fbe3898d06875b14642b38b3885a315e4131c197045903be2df879a803b1ebc00582d101de12fc3db801d08520eb41ff8262875b006425f86710d3e11242f9801f07de33547628f931d021512131cc0308a9002e1d6800b11d203ba005c7a90015097e4da8640819f2a4c54c8a91150a31ac535400b8f6e0074214842b075a0b4407784bf0b32002c3d787b3003e033c3548739172e355c3008ca9161a16ec7b2823500c2097c161879b181a065c1a8841b082618f41b484eb189a362468a826198ae0982067c7af0f660eb43db801d0ce20b44077800b0d4617cc0988037003e006c00c84bf0be216ec03082631f26033c3cd85550f361e7460683271cf9098e16387fd08320a2431f8263054e39a22f9c429172d17c625f8e788afb18fc20c44df91a21a1c22f8abc882313e47b943ad81de149416884bf075a1044729854a89672af42b68af8882311243c343d3957615a456643b99ab60cb478743ad980603ba168c59301dd0836274873e8327349455440f785821062077c7870016064c1d680ef0852007c1068bec81df10ac2cb87b700323ba407784b300fa05fc2aa80f70c8903be21587a90f5e006c3d987b70b2e006477484290892111c07783b900fa01ec16884ff0e7e2e9c324864507a6200462b857e877319c41dc8b970d3e1ebc1f740ef8f521ebc2cb8ee90d5203bc03e82d109fe2e9c78f8fa70c8903be00f8ed1028e03bc106cb4d0a9503be0778801041903be354841101de27342aa8fa1181910461a28fe318850eb63c3819300160eb421587b7085210442cb90050967051c4b1895e889b0d0417e441188561ebc00d87b70b2e10a400c86710d3a1a8c6e483b900f60b441058ba7064a11321dcced119310eb60c98787003210ac774839b8da208b67b58644841b1b4432341938f521edc3c3800b0f5e1ecc1dc820d03261ffc21885d90e6e10a400d86a50d5634b45f685ff0c0600540fe869b0e060a8400f822d16ce1cb2116c7d3186e1e744a18327175e10541b48c9283271ebc2f7801f041a1ecc2ec843103262e7439641938be617c400a8429041a1a9435581fd0d360a843d785ef003e1ecc00d844509fe0e6c4008c1b0f3618c4202819304590e6e35286ab03fa007c21885d90e6e345474286cf1b8a34ea106c7b30f5e17643388449088e137c2be869f003e0e6c09885ff0c06005410689e51aa610441d6439b803e2794214839b0bfe180c00a84b3119e081c65b89ed10aa1e6a259c7ff1aa612cc2a2805b16da3b222bec01f13aa2fb44ab879d1286251c1938baf123636b43cd89830446328c2be8cad06560bec1b48f9319fe2a8a26fc447089219c43d785d90be217bc2f984df0d3e04c41cdc01f07de3e4c1cd82fa89bf1ebc00f87b30d52355c4ab894511b225246f88473803e27344d488170b7e2b445588bff15890ee623987870f6e1ebc3d983b90016137c401896f17da10a42ff86031ad62cb400a496f886234b42ec87e7003e1e74193879b1652260c1118b2301ea25bc22a44df89be24f24c5c32d14e124f600f88498f362d9c28ccab10ada2b2226fc7af088a137c350801f1b4a3e4c41288de89bf10c43d987af1a5a1764214801b003e1a9c1648bed0bfe180c00a8d150f3a0c9c3cd8555130614bc2a78f0101fa03ec5e283691ec62c9411c832903d229f47be8a7a88e71ebc2f7801f0f0e1ecc1dc85d90852002c218851909be11cc42486a11d89212600f884888e717c42f980150bde11cc00f86a70f3a3ecc1938c4a8a331e1c2f885f3002a17bc00f800b131511ce3508c068773176400586710892111c34e86a3003e24f45f683b918e2393c28c879d064e11ca638c01f0a32233c6d2493d803e17bc762801f127a17cc00a85ef13170b044c54c3783fa1e6c3ce855513060c9c2a78ea501c22c8a60dc5f109fe2cf2603c5f1002a007c3938e231cc52f1600f86a705923fea5b6ce8b1f3e1a6a59ec01f169a1932596c7270ee20a7434d49a9965a2af21d6c7d71352323c1d64849967a2db44248b9d902e1e6a424cad3158a2ac44248acc96db2c0455c8adb1e3a2b2a5b3c79b193e2ce259ecacf1a022b7a596cacf16162b7c642850317d52c9652f8a670d1a298a4eccb2d13a30cac1968a369373136c274877093532aa46038a7c933f29143898a4693171ff43ce832708361e6c0cb840492af2c343e9494d8e561fcc7c7493d8bfe17c47ba4933991e1c1c6b848e189ca13a434d489b8d7e2d9c6c3487b803e33c21d6c3ad14fd21a63fe88ae8207040c568480592161ada3f4c92f15611e1e3db801c8ecf0dfc4124765954a1b0c554468d93362cf463d45c1803e327a2dfcabb0ac22b722c1cad319e22b0226fc7b31739)) (q (ReplayFast.packedGroup 6 0x2abc02087b7153213543d989ac8753001c16e81a306ba0d841d481288dff01040058b091622193c00f879b0f3a3fdc56186ff0ad22b523eec1791bd51b6616a883a881f0b043908d1684c715ec131422d8b6a15d42a6822d02d2103a2f9c0ed1e3d103e2da8575081e14aa2c1c50314e1154637883910f9d1326164834b082a132425b85971b1a3ba2264c4fb003a131468e808f09321d02240c4ed0901108e00b80ca846b0d2c0ec823880171ea4005400f868a3ce44b9800e81df2a2c16a8a5880171ecc0058041003e161407782351602207455c8b030fa625144a4873b0f36115c2aa856d1f9e2bd211ac5850082002c3d980ef0fce007c11a8db90b0615443e985b50aea251468d85f30a5508d62c2804100161ecc07787b7003e08d455d8b0b15221b0c6708aa70f3615a42b68573159a2bdc59c8a26846b007c3cd8585003e002c3d988c7008203bc3db87e70ae608d44a289431a3625245d785f30f3a108c37f84c9133611e623c873a899312cc2f784c88847007c3ce8327075a321478686d8846b1f4c3eb8713046a0ecc2598a291d5a29f2077c01f12c603bc40e8cab0fb903be21180ee92c72a145604423918e24bc56f896913de108a463c96113ce2af4211c7130fa6108c6df40838112020c4f7845f09111bfe68d85f30be21e6a173c2e70a451b666ac85ef1675064e164834b0ffa3e4c20a400b8bb2010400f819300162ae43cd879d0ac215b42b98adb15ea1b64512400b8326176400f800b15821e6c3ce85610ada15cc5718afd145a1b662da82d113aa3744591400b83261ecc020801f0db216f4789800b09821bfa36cc01f0f36155402087e70bb2017c36c800b1ca617cc71586bb0ebe2d7449c87bd0b321edc7d1854b16511b663cd85d90be23c4c2da8b29130637445d3462f8aaa14aa2f8c5550be22a4a264cabd14c612cc2b08573066616d456f8a2905a22aa21f6c3871fa90dd636c83750f7d064e020801f0326258c55c41938f6601042ec8915003e064c3ae875f0b061e6c2aa83ad0c8603e42db84550f6e13220c9c7b30bb2245400f801d0c5e1e6c3ce8d59075a25bc0c98ead16460fb45a08823953615a454e462f803e1edc2c184c9803e21242ec801f16760b1402f85d9003e1e6c3ce8d590aaa033c4b783271b9e0fb45a083b30992250c31787fd1f2626d2264c4f11909010e41188c70086132259dc79b1ab215544b78dcf174d2cbe3fe8bf496332d9c2b68b6c952715545978982939b07341298288936b0d440cb841c93531ff40c78bf492c733c4565491580821a9a40bc01f18451fa625886648c8319045364737806a00cc342470b86fa3ca22f9c4311942002a2a1c2771675108e3e9894312162ebc4a28d1b19963c6c4cd8c7b16d212b41388143099e36dc21144f191e62ebc786443d8fee1f3a020c01f0f661edc3d4804116222c7458b843d163634a42a184f103ba2b0c2c98d870e160da467445938e0a24dc49c89491236245465f44f1887a1aa2268c5750a5510f602086a3149a26d400f84f11b4629a421e8aaf067e11d426885bd0a5614cc2aa80c51b3113460208473803e2b0c6788ad4887b308c52640938e2624dc4988949172a10f446840418f521edc3d989b5003e010426887370b260d2c0ee84750cfa0bec37e8053097a024c78987e88127258c586801f01261e6c2aa83ed075a2d2c20589450bb217bc46c894908e5164e4da801f174e1fa43cd85550be614ac2da85931c151fa63cd884912de3ab42df88170fd125be42a8a1d0ae62ac239bc6a909a31a8c02089b5003e26a44e6833f08ea1342396cfcd063d13463cd85550e5a14ac1d681930bde356223ac05f1c81064e3fe85550e5a191c321819509f60182067ca870ad22a22020c7a90f6e1ecc4da801f0b0a01040c986a903ba19f435d8799161a033c4a3891b12862ebc23a8bff0e6e2ab455389e312ba2aa454d8e311b0e34bc678837709a11e667c68d691fe51cde3cd8b4107d911d658c8a951a262aaa136c339067628420c9c041136a1a8c4e6826d0cfa1bb437c8737032509b60ef801f032616f47894193803e064a11aca910e262a4a0c9c193153a33c454d41938f3a1e6c76283390676356c7568a1080831ea43db87b3136a007c2b786a3161a2e9c23a81930d7609b4020823514a62ab45538aa9153633bc49b89391292246c48a873a846b33ec4a18baf0f3a13541998a6680832c645558a65046a0ccc2cc804084db007c136887b1576295474e8a9a84db295c5ad8a9c83271a8c4da85850cfa34440ed8229063a0c841d1896f128a250c4a38baf12361e6c2aa81930e5a14ac07083ad190a215430a826c832725242df87991d3a064a067cd3f019d285648789468f0f0ce45544543962e195c58d8705163a34a42a18baf0f0d16c62d885af104d1fa63f48ac49233036401c44d381820c0a265c4cb09a624644a4873a87db29bc1f6857314292ffe5438a91125e2a2c3cd8cf10ae62a240ce8a16978b15b460b4475950e2a44528892f15161e7419b8a171d5a11d460b4ba78f361e742aa8b670ada15a45a6852b0b6a2db652e832914ed2d9e52a832914dd2d3652b832914e11cde0638736967317bc2da82d0965b0dcc16a835c964b0cd419e8a12950b308457149d58b6a0c8a4e6cd4f17ca35cc1f6832d1472356c2b485611476) (q (ReplayFast.packedGroup 6 0x2a72008c0150022004c48f4a37946e0cf450c4dc3865629ba159ce0105662b126dfc56b02fd36e602282b710fa23226dbc96f0f3d36c67bd8a9e8dff0cb45cf418b83161bfa29fc85b0a7d17ce34e86928b7717cc2dd4cdb8022336a369c12903460d822d8ce310b621b4a38ec7f30e39369e43d8b669b4729cc1948a589b4329fc1948a649b3f04a41b04d9d816e2b226cdcc1715ed09de13b825c9b3307741a782fa852b18e40ff8d95052a13ca6cac1ff0b3d357606e8d5c9b1b2a747618a709b170cac55240d5806203521bcc32706f2365a6c4c41508360e0c7c98287029e0e823cbc2db0f2e14ea632cc650485360e0298f5a9aef3f6c77c8a129aeb076c11d4d7183ae19f214dcb150ca22c1a0d8c29b03612f465608ae317a22c1a6b5c6bb0d71359e7f383609abb0d0c18f4d5b8af6395a6acca9b066629526abc037022534fe0ea8676860703141814d3d982e2c3a69dcafd19be2b0215dc3810576104a69ac1fd0b3d31f63988c7c9a5f11bc68a4495892a24d2694cc450025349627284e90d250a86150829d0d290a9e15182a70d29348e55f87071579285668a893f0e921a5201ec6b5142a1f5201dc03b007a1a6266dc0150026336a690c6990d260aac39f4d179bf62bfa68ac699178e1a4a688c69509ce1a62683c4d90c952d065a08aba827f04fc37086b89a0333d45164cff8cae1ada604c7d718121efa67ec01b1b8533ee0a6841c8b07160c53940cb81962b7267aca271456084c5124c6f98de2a9a678c67b050a19d253cca8314f229ea672ca6114d2299c6c18a5e99c302b41794cbf85820f0c65f4b3b96762b3241ac975137627ec41a4cdb807a00e42a94241857e07ec1204cd7961e2c1c3278b7e99971dd43b582a10595321e3618a62989703a464343cd879a312a083c1070e7533260ed86769833038460c44558982115265fc41b082a053c0cd4b598a062d62084c109159932f602e805b0df932be02d81df16c932b67788eef05fa077c0608060995719f400e86768197032c56d4a7994f22a02084c10915a931be6378aa48a430b6c6ce40b1908202c2198c8271056202442f80a905de0bcc19881ca815f02bc29046d39c621b4a2c9c01f0b2510ae2158caa980b1e4c6024b9d803e2e72654c61519512ed61c68f48975b007c5d64187869e061a1c4c389176920e63c98838995710a46d340938f1a024a602c4631809137e3c984de9953007c6eb485782aa215a651c78d1ef92cc61708b30881f18d42074bfd8f262ff2650c7fd1bd1327e00f8cf487ef15ec1fb4263803e098a11ac2c30469239637888e4993b0b547bb4c9b8bfa3dfa0bec34502f932662bc8dda991b17dc5ab4c7189863d5a636c2071bdd097e1ad825e8aa31fe42a84c6b87863452590c2e11641310e19f8c30986f14a477b4c2388563b4a029c28700a5306e04a8fe4896f12dc37d4c0b8eea23d427e487f85de1b6443f4c0783ba3fca601c1d71cfd0b4657e8af515ee0b4457f410982122b2a5f0c64f087e2f825ffc4c309761dd25f0ce590a3d23de21f88f6907320e45fe4bd392621f0a1fdc3fb1635083e154820e974f130c38048b391661a025b6cfdf12692da642d878296b710fc17e82fb014a06dc5f0482190422a225a9cae50e262b7a5a0cabd0e262b0a40ec81d16112cee567871315a92ce613e828308312b260ee84f495272aa41958a7c950b0cec50947e9895a1fa24f2c4e709c610bc03c49d580fa01ec39e49a595222a1c4978a8a92c72bf466d8ae292b7076c6f349418cae2692492c34b039e0c0a48ac3c907962492463c2c3082522761e487ea90931cac64347a1866a25022dec533126a0bfc0e985bc8f3b065432446ff86a2106a005c7af001518ee06d80388be715c42b58ac88b7728742b38a228b6f294419b8a168993367c6d5449999362f4a240c28304fe08e21fbc0c310790106553833314c1002e020800b0d490d6657e857114590b461098afa83eb07d471f4263865231b2122c333142508b60a6814f05f90426568821315a5032e570821315c5002e005801f1586032c08441918af63e82065c00b01962b0c58885ef125e2b92065c7a90195051e3fc87cf083a064444f40cb8016007c4f280cb00161edc37f8041003e16d43538ac3028e29a46b38263145d051e3fe8ac30b6a27545178573028e3e4c3d984fb045a19240c783f30f420cbc54185f300323f2a0a3c7fd15862754517857306960b242da89a9165e10540ca87a1065e2a0c1e18fd505fa091403081470932165a065c00b003e2b544ad80cb00162b543db8a990dfe01045848b110c9e007c5618569087e0d6453482d507ee0b44572848110d10d660058ad500821bfc06586a7158615a43fe801f06961e841ac8f9309f619244348197031e0fcc6ba89731dd2310c425849911390d6637f82c90ffa002c59789b5032a28bc1978a830f66132403081d9119d032e0058ad50f6e2a640208b091622193c00f8599019629a416a8ac30ad210fc62d8a2f06b221247568d7715050d6656a8ae51bee0d62065c00b15aa007c065895a80ab141c02a88088197002c56a86ff00822c24588864f0ffa16ec2db80f91f260b1c48a89a906962fd40ec89b5158618ec181896f087e029406587b31aea2d4c00b8fed193a37da37fc7a90dfd1e6e3d98b168dff1bfc49b800b163a) (ReplayFast.packedGroup 6 0x9fc7ce83a0967b065c0af8c57002613e459e4db38722389a6c8c7cf07e226e20afc2c102bd2ed60cb87f9069a0e3c20e8bb5058e227c5d08cfc9b0739f450e4d399a620f7c322807d09fd10f62e2843c89a70d3c2694cfd871e33ee3fd87ce8ec30e3c44f876119f60bf213ec27d0595332e165876e98ff1fdc5d08ccb0f9e13ec45640bb817601d2638c5fb0bfa004a29fc53f0f052f9e0ff86a117f6350a59fc349167d06c63b5876d09f2308c0d886b88d33344434c8da91c9633f2390c71f0e42004a21bc80b086e20a2397c72f17cd2f560bc8012940f0d145e647c58186055c297479d80fa01fc1ef466f957e2b0455c8213157508b63868ed4817b02f403a419b845a066a2f8c719076a2daa2a2c7fd0f3910b63d9842d0d71129632c8dbc89430f2c1fcc3c900250abe1f984a4839b07346d98d388407004c1018f790e620aba1abc5f91d4104de1018c7f0d290396235854b0bea153c6fb854a803b25bc2aa801d14021a7465780611a4a260a00ec96f0aaa1f1434f8983080a3494106805f03be00743d987b51bce112425080bf07f2039417f8357026e3cb2250c07504a62f52106c49d140d0076250896f0f8a10144c1869f00be077c33e801d089208343128545073a0bfc18087b906ae09e45d48319036a3a52106c05f12de260c2aa80bf0a5201d45ea81b304a2083423684ff002617e42a681690c8908362a5869b0bee0832250c55512de1f14202866d0cde360c29585f1017e31c4261827b17aa01d44c4842f0a9613842504bd5836a0814347854f1dc6152a3e2c96f0aaa260c2028d251a6e1b9c6c180bf0f8a17dc5d4854b131211b40eb8bd50cf6017c29484ff0c8a190c0b487f50331360e2978d8318e134de33b867503be112c0304d25818e171c29747c58aaa25bc4c187c500ea075c601867b08963494349869508da08140fc8203002613fc1ab85f90a8a063c29486449a4b31fc106873f09ce152a3e2c01b08921f12690c4bd0df5345614281e299d3349468a4c5f8d3e3d524bacedb12e930c61178e00970f1cbc4d4c731002512de34982290d350efe1df8012828f2e1c0a387a7096d051e1c7834b05921fe444f8bf502a2051a3e2c9890d26279469044b78f8a0d2c5c3838f0f4a12dc0ff89290886310c7f980fb17f608bc20e44b787fe26a434f834b170e0e3c61882fb016e0a140e7822f00ea1bec25b89b5098210bc4c48600935326a41c78ce893530e3c1a587ab13512e1e1ff88ba935326a45c38415057a089434a8d110e7d2e1e0b5892d142926a620e8417044a3bb434a48bb92de05fa445c6a1059208ea1ffc0790982130c1ff40779f9a110a03ac07500ed01e61a58d7d1f26317a03bc07900ee004a370c40502fd05ce69681731cf62a0c3fe8ec3155d1b7e7e9879e82e71c6c35086951cf61b7c164801f05622a0c557832b03d22abc54187a70f6a2c7454c8d91111605ca36fce7b15061a8438d876d0ee61aec36e86df0dc213b427c8b09163a2b0c4f880130f6a1a4c54c8457135224dc45d8f171d860ad469b8ad5155e0c9c6be49a98f7e13541b48aaf059226a44da8927170d3b261c183bf083139ee0ff86a11cf51c9e393872500253b1672685529d4b11f43a24ea38ff62dcc20b4149882e106c0a48ff09d330d0c1114e97818e018200ac0150569036e60a854b0a9a036c06f8d29131127463f885f70fd500565918f8b002a031453689d111a607641238e8b9d162a8a747c0c51b7715ec71e4c598a0a31625c4c02b1712254a5b0cf01033a12fc7a747499b762d8429a403b9b2a00ec0ff86390e9205d41904e8b99be2a6a305c60b0c12004a5dec351177920e628588388ab314142f0855887df17841f74e8587ae004a740c4c10a5539f621f8a1a9cf32ae435e8abc8a6b007c19681eb0a6930be1d18c2e9cc716347f24db384ea08f2127cd4104d2093a009c01302fd180e3c789530bc236ca009c6030aaa004c74b4b7b82ee2dec0764e5982ae175272bc4b9097e192272ac57b1c0d382e06f80db1a5200e26fbc54902ee345201dc63908d607fc34f8d111b2a3d0401d83dd1e7e312a6b2c6430c9605440cc43ed86960fb2668c9f30f5e283224acad915c6167456b446f926a027424a430d88523342140cdf70f5e0c3208cc46f023201fc140430d861a382c5624af19aca2a024d6c9ad16392ba65748af10d862bb2727cac1087e2c1a6a8c4fb19950a063928280861b382c6a8425f955a168c54e417384be0c32072c0e502e61532720c5f70c85387e0fd8ddc81d7153c2a5817701d5317e7ea806081d73d14075852f00321734227479595062c443ca81eb18bd38660ef8060968b06bc6d4445d88b611745a24c8399062bc457e859b15a52f2e1948fac8db7086c16b86db0cbe22aa308cbcb0c720f143a4460d8c1a1ebc3084235846a0182705c5050a062b5a168c5c105a1380611286989bf73e4c0c080608197032c5724d27839e07dc11f47e99a8607fc5fd42e591e63c6c0df8923175e19446938c7b0fd20b941be88ab105637647094df589ba13a43254df18a0a2bca66dc54d01be336a6f7c28500c137ae5358cef149d37a657d817f0ada2afa2afc55f182d376e6ed832b164d376e54f855b153930ae6158a489bab04a47f24dc794e221ec5374dc58d3e185a48fc6c90d9620aa00aca9b10f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ff410c83f51dba36b210cce9912c508561e183c50025079e7e68e9882df127c28c8327042a315c0b78b1d1f0608dc009416f8a32127c1188327006e2b0410a821d15c6315c393829b0d76079c7c08bab063a004c0688205123211a40b78ad3018a24d20b7cac10a0608645608561003e0a6c24f8327046213e42138497082213ac57485d912a6235c0b788aa83cf2b04571856118ae1c9c1938b071f9a086427c8d1d07e23b7456981e716b5085656080370a32127c10a821d994e086666f8afc842b2c3c11883270a32127c58386a71582007c525829b162a1aec571856108be085456989211dba03140db838b194a08645c684310b7a2ba428583ef0aae2c7210ccac115c6117c47888f9170222fc5e88bfd04321c0c6e98488842b2c3c5608ae308be2c1c727821d17a2085410c8bc319ad087647f890511e622fc5c6821d090d127e24f82750b420ce455245a184ea1b0c3c34591990e297a28cc51904ea0cf42c7ca290d862892213c7fd1f26105c20a8195058e0182151cc710fd505be5608585149608c43fe877b0f022c1c58a86c70d8a0a6c4c28a0913961aec46b88db11b222a44a2879f064e0cb419a833d15e2299c516819702be0a8c587816f18ae2a5c009872705ba0b7c263823709f226b468e8427063e0c741028919083e163440585911c361abc3ec442785ba2b043bd8781160e1b1c4c28a0913960e8c1f887d91dba1abc5698e4f0b42116421342a38f023c443c88b1d03d2155a11bc2310e461fcc15186070bb22c1c58a86c70d8a1ec454b829b130a28244e587af15d21aec03e8d470bf6182426d89b911c21a8457e8ae3165239a46528a4b0a16007c0d98af11eb21e0c16e82d514ce08dc5ec80d11fbe00a420f8f3d11ae163449088a91906163a3c1c01f0a161e8c3c1832710b62cf2151c2310d760f1c48a8af11582351c35082a314962b4c2b481b29a8f1fcc3918d470ed50a8e1188ac10d42292c0d9856d0ac22bf457182778bea3ba20d9c32d0f4505be1bf8389067e0eec5e6831d02de0d9c15181b304ee2fc20b7ceeb02de005a775c0a102de006262ac7f518a93ba62ba8ee588da152a65fc18f197d2fee5fd831c9dc71a7c0054edf8af22cda76ac1970ffa2ef2769c33b166903b60ba80ec9da3065c1a3841a9d9f0cec15a4e4d811a2d5c0fd8e4c9d830b243f983c717b237e45fb81691f7537e61e38345082936765ed86e916e637943e781db1741134e5b2838d09a51526108856e862f17642a483170fa535e634f8611191510de6ff86670cca06fc21b4d1f81862edc33a844b0892347c030489999de2264596461787fe185a6aace3d0b8a030c7038bb71a7f083468fcd3f017122d61a287e88f2713fc26c8d548f23193c3c988b487df195c1f7478f9a3e3f62186c01b061914863c88520845b1e3411643798f1e3b0209ac379164502fe3c78ed480eb02fc03a412b825601d2097c12f00e9039e0738074816b02d403a40b9817201d205bc0b700e9006600c8134802f005c09a40ed802e03b26b4c35311752e5e2338b9687a328745108e9b1459097e12f8aa086a73a64070808d078e0f5c1ea83d11c6e0d4c6bc8d690416367403a4d6983ae06b46018f6d0f4a0bec06086f91ad237e2766c1d11ebd38062e38bdf029a3802728c1951ca13a860eb81b49cfb107473e84169d2b21ec52a49e59306305a43bc87715ed25ce4b98f3900e902ee60180bb05f927562b8817e813b3a547c9838b063a2f64203829d1f3e31c42218f39044a1fac72b87ad13aa2f1c4f2809d05fd3a5618e8415053a0bec11284529cfb0a7c2294921818a24821cbc39705f926264b989890a920f722b2c59b087e15926fecaf71bfa2bfa707ce0f0cd5351620e841502d63512725c46b0d25389e03e818f0bf23d42637cc6f155934066808a2e9c432bd457c86bd15f538067e3864697d70b543c148b588be22d45f54df18b922dca075c54b0a9e03ac0bb8f450a6120864108ad49bcf1f9c45540a3814601d265fc3cb0831038e54c82d514d100e6071803896f737c456a4631832e1ff420e462b80f632fa039c3c7063a18ac63887eb0c0e1ca45e3820b031e06bc20d88cf00e61d6c2e186488c570f1c5ec82c1186a057c71084150bee18cc318814f0c5625345bd86f91a2a3c825c4c2c10792106a59ec02901a20c7a2eac76f08121daa13aca470d86290a07cc0f91482337c51c40f9803e28c46cb832713620cdc07c87f50ba903662098b8900b609d41b387b718ae3e7406c813481f328440cb8a31003e03e459e841b082e007c59e8dbd84fe2e267cf831c967b0f1c2eaca0b149903e6508819702be2cf407c857b093a0b1c20e841b00a60f1400984f91372192a07cca11032e2cf46d98a4b0b32057c00f8a3b1bce004c27c8dbd01a2038451e80f900be016c16385d5083a106c3d7836900a60e8c5268df71cd103e62ad8db3149603e451f8b89082e0da40ab8e9b074224dc46c89530f6229325c4c3a3078e2e245264db39b662e826deca11032e057c6f3801309f22cf42cc8a31003e292c6de8417083a0e8c1e383bb058e293451a80f919ba28fc4988b9500561f5c51e85d90bfd36f65258a11032e057c6f3801309f22cf42cc801f06d2014c6de83a3078e0fc45268d1d1bef1c0c6674dbd82ae28440cb8dbd0835379e62b8a109b7b) (ReplayFast.packedGroup 6 0x274c2bd8d7912f2194c3fa8a0d0e1a079c45489ee8ca7279c2bd81971ab605f432684db1842004c71389ee8a130ad419a832906660cdc4eb89df13c6274c35182c90ffa3b4447a82148a072ebc66e85a313e616ac4fb888106e60b547e889d30a12140c28b89ef05de3ab419489de8a132bc44eb82d506e6168c7e889d3175e33bc35d801f13e616ac4fb8881119a22ac32980a905de0bcc19481b70cc6277c4fd8ead1dc627bc33c855b0a11194e00f82d511562ebc677806500c6012c44b865310a221c409481ab1939194e00f82d51156275c4c6894b009a22041b9885f167a2e14631832913c6277c329880f0cb6086c4ff46538ca619644ffc9fb1af227fa59ec6631cc12bc62d18e0519a112be3d789b2895b12bc25687c295d30b043fe81970c62106c029808e952f02347548222941315a456149ad866a29324c2ca83065a2932005c69d001525fe350800a8dfb19d467886fc8ce71f3c33980c7176d258e16e883a825b3e04096831e92af2bb42d18ace92a303143dc48ef89f623ba48ac0b90a5d23be2e1847683cf079c3a548e99542167455648e794ee2bfc68b8b4a82e705cc58842ed86f638b417648e1868e22fc57088db996237442728215044522fe6108abe915303840bb8dd113d217d400948a5878e0d1c0cb8ed11b7a105a3f7c38f1cfa0bea3dcc2ff03be2eec17e47918166001c60d4787864e3c045ef8e071646306405c45cf9a660e5469981df0b9e0c023c1c4490cf9173e69981df0b9e2edc294867c8f03017c37987ee8ef72e2c52c47659e62022c4e246c398323932357c5a910551a5e2fb854b1a0e3d422fdc061093a190c25c852a8b430ab447744d58d9a13522c8c18f0025163e62384fe8aaf193c21f8b9b17d50a6e68682a2843b28c43e8801f17ca354c2b78da5164a086601b8ca683cf333405f412f825e08620bbc5f9174904be14d87650f7605dc4d685a102fe15542b4821d17ca3b0c0978af082ef168414d87651e56337c0f387bb05361d942c78c8d02ed0a6634282990d010f661a18edc825f0a6c3b2812f06760ccc2c785911b9e067473b8b36874f017427d84bf08ed0a6e1d382190536163c2b9817e853725fc3fe87bb032e17ec10e857b0536155c1ec805f058e13e43578bbd136a08547c98af10d2e0ad2357c7bb0c010a6e0cb897f0ffa04bc35d86af18e20b041e48bbd05351abe3dd86010f7626b435d897f0ffa065c1648bbd137226d410a817915e2004c04784fb17ca3e4c34bc3290b2117ee43d82188aaf12746ad429b8e561a9c3b6415b89f213f20a2c34b05920f1c6358c5505460c740c78144825f04bc3b287bb02b605de7618af0825f0e9c3dd897f0aae05dc0ad8af10d761ff40c7812f05921dd427d821905361e7c1938329083a3e4c2c8429b8aaa15842b9829b0b1e17e4630412f82ee04ba2dec5fd0bf514663f98d470a31155e35d897f02ee04cc1d3c1e719be08620bbc97f0f761a84300415b84320e9c14d87bb0ac2056c0bb897e874f056c10c897f0f760e9c2ab89ad13a2079c2b681779d7a05da2abc3a70b7a1a5c636855706391a5e1d380e9063e155e1938be4874f16f423687bb0d2e004c1eb89ad0aae16f43dd846d0d2e004c0bc86af03fe05bc07483a68d5f056c34a469782b61eec10383d5135a1a542abc97f0d42155a348c31b0d3516f63dd897f02b616f4300c16f056916f635081ff0d2d155e3dd85bc82b718044bf872702b60a6c2ab81e70bf203a42a9460192fe1c9c0ad829b01d21a4470b45bd82de2f922abc2190f7615b44bf872317f226b20adc97f0e4e08642b087bb0f3e05bc0ff815b01ba2cfc49483c50b220ccc3b2415b8f7605bc193897f0b1e011c19d815b0ec913f63f98956893f01e4635834517563ce407480e70026119c2228bbe87bb1db447a874082f71fcc613412f92fe1eec0b7812f0e46155a097c12f05361eec35d897f043215843fe8efd02ef05bc3d141338ffa1c9c4a88518825f25fc35d87fd02ee11b428c84fd043204bc3dd849f15e2037c2c7857311cd04be3dd897f0bf6063c235854d0aaa15e42c785bd182205ec1ee812f02661ee22fdc3cb0c0d16f63dd88e715e105de35d897f09fa154c2a582190af215d40bb80e9114a1c9c72580e689fb1ff42fa85f90a3105de2c7897f0d7605dc27e455797ca26b20bbc7fd02ee17d428c44fd92fe1aec3fe84fd0e4a254227ec7bb15e225fc35d84fd0a331c9c00982c10ed913f6197821d0ad225fc3dd81750c0e2f244d6449f88d611b40748d2901cd121e1a48cd28823153c2a580df19d109d625d84fc846f11ac2368e0a83cf121c57a416f82de09d41968af10a3208dc0f38e990536308410c41e78462079c28c816f04ea0cb4578849f046e315c39383270d763f3420882190aae3b7443d821c8b43308414d45579f260fc44744411893e08dc1188519064e1ff41fa8edd0c0205bc28c8275065a2bc424f81e701c23044368854e83cf08dc0b78275065a2bc424f8519064e08c435d84111d32079c3fe83f51dba24f20f3c08d1d323aa40d781e70aae0fc417d45578d4e23d2243c6c315f110460b7829b02fe05bc2b0821885372b7c3618ada846f05bc13a83350b21087656786c31595086655e86c3157105be525816f066a299a0b7ca4b02de0cb4578416f893e1464193823102de)) (q (ReplayFast.packedGroup 6 0x2cb4480804d035506965d7837300221f0467784b119c6361c025889711020b5474d85a915aa25944d58813105e20ac00f884510e62cc40448b8505e6052619b879081132ebc1b987c10b5233bc258804b112e0b5404481a480c739945964011975e00440a487af00c60a5415a42ed86e60b541af8c9d0526399214ac3730f82166467787bb05c20ccc6cb83371556097c50c86cd0af62a943c38a9f18422a6a0d2c04f1155056e202879e829322041b982d5175e018c008814902b60bbc0528db50f5e012c44b87ad16262bb467787c119c63a6c258859906e2255c409882f108a21cc5ef879117162b7a0adc7f505c20c9c19a833701f21f040ad8c7107920af420d81970f5a28a20adc3370fea1ebc3d6859912ae356c514414980c61fd40088baf06e61eec170835b1b0e056c193833506520cdc5248a7f14560f1c0cb8ed10292105c0be82c319360e8463880130546055e0ab84dd0c91056e3d7801106e62ebc6c38aef138e260400f8881170601460258baf06e633bc3e085a9052a247a008c0630f5e012c4408baf06e60b543a18cef0f821aec25881a500221ab4365812f003e056c6da8b8305de0dc448f805112220bb41d4849513663a6c4d5449585aa0a54563851701520ff671488aa87531b2c25880050db60a5428b8ac685db018c5d78cef0d76069400886ad025e0a6c0adc7f105c20c9c19a80f905921a8c0ad876d0e56004c1e58e9e85372ebc6778515003e1b2c1b98c7b0f82166425886150096220416a8db517060bbc1b88e13014a247c297885f0aaa15ec14a8005132231dc0e542958962012c44b837305aa019404488aa834b0ea414a8baf06e61f0467784b100c61fc43a1804b112e220416a801f0666318c4558db505de0dc41768b77034a20ac76c86ad1c761974358812f06ba0d841d183a5012a203c4df899d0e461a7414d43a9852a2ebc1b987c119de12c43d7804b05aa25744d18aa1003e22ac03287ad1551019632f86cb00c90a565d783730f82166403187f10f5e225c3dd82d5052a097c550850b0b122a7c1af85f70aea2ea41d18e410c8e274427c816910910a565d783730f8233bc25880630c2a012c44b888105aa0a541998c631b6a0bbc1b882730a2e384c41589ab01110a565d783730f82166403187f10a2a0a542fb85751752191c0b48f3b17bd0a560318615175e0dcc3e08cef0962012c44b888105aa0ccc6318db506e209cc709882b0a1626bc04442618af23182008c0630f5e012c44b8881175e0dcc16a80110f5a04bc57689c312fa2c0c130801f0f421f0c5c18a470b4e16a40e3882b0112379c35085bd02650046031888106e600440db8b850f5a09863f88261066e065c514426185c20cd4194833701f229f451483c71779004603187f100220f2c1e4801318e2056c27c8729058e0ff4324864b093a19f42eb8595085213aa008c0630fe21eec1308c350e3a1fac39480110cfa19dc3f8818f1cae1ebc3ab8755197e192432585251cb1098603187f10bee31c44a682c10c66106c19387ad15be307c55e40838d463bf2033c347078e30d43f5872904c1018e03187af009622045d783730f760b5467787c10d76320c4bb801f00ce0a544b68ae71b1e020c35f891f15de210c1d48b8305de06dc6f28aeb1c762b9c28a8097095202ca1d4c7af05c20cd41948333066e03e453a88e914421a8c16483c71dfa23d40c5872b11b9020e3d78083052b1ebc5d783730f82007c03189770f760b541708b91056a0c9c19a832906660cdc07c8a771546288c14a83c704462bdc24a850b1c761eb44de4065912e37343588064811316246ec81a31939019e15a8373175e019c5c88971136e1f042d487af003e018c4bb87bb19de12c4025889705aa0b84193833506520ccc19b80f914ee2a8c5118295078e1fcc1118af715f612542528d870daa142c41788ab10e6196c73140678f761ebc5d783730f82018c4bb82e115ce019c193833506520ccc19b80f914ea23a45108295078e088c575855f0929019e5d787af06e6018c03387f315de361c041c7ad15d9019e5d78ae71b1e25b41b987c119de12c40258881170609cc413884d105e21843dd889705c223a41d48549039501962c6836080c719845d78cef0f5a04ba027c2731b0a2cf2026c06b0251012e440837305aa0224052804f00960194033804d00c6020c41a82f3037e007c4c6894b112e2ebc67787c118f604bc33188ab0f6627cc2c48dd910e23f92044cbaf06e602244f98b9113ee140c1948333066e277c4f189d3193227bc61089e68a070dcc5d7808913e62e444fb8881009e012c0328067009a018c0418835003e140c4f582d517061884455850b0a1227ba310c66319dd0fde3508efc8113020c043cbaf19de02163d9812e8107007c28189eb11022ebc1b982d5010e27cc6688cef0f821aec2cc83f713ee375c329852f0aaa1e7c297855500ce0194031804f010a012c044804d06520ccc19b89df13c6274c2bb89e713de35e42ef89790c4223ac0414653814a0bcc0db8caa87ef2ebc1b980870f82166467786bb0a0627ac4f982b5066a0cdc4eb89d31dc615ec72a83f71a7e20f2284cbdf0b3233720f3c6bb19dd021e5d78cef0a0627ac35d8e150b3216744fb8509056a0ccc4f18a05010e019c0328063009e012c044804d066a0ca419b89d713be) (ReplayFast.packedGroup 6 0x7c5d7800319de0dcc3e084b1007209cc011804b112e0b54409804f10a622ac03483b70756268c0448005000e1b4a034cbaf06e61f0401c8897165a24040d185890009018e01c8023175e33bc1b987c1096209cc025882700220b5417080511156369428384ea800702141f1889711022ebc1b982d505c21f0404380030b5a04f41b88e0506be0c9c07c83a3059202cc0d8822315b2308455b4003975e33bc1b987c1096200e4139801f0046012c44b82d5102620ac417885310be21cc0558dd70422013c45580030112001400381a306ba0d841db8128800b00e45d78cef04e60dcc3e084b10096008c41788731056217c4098853112e0b540e58c7b1fca0264094806b02c2018a001c00300d200144db81cb172231ec6ea40ab8072008c5d78cef06e61f0425882730096204c4298827010e007c042889705aa0b8430a87fd032e381402781a5115603e45de83a3165a24040d180990b12384c09480690a0d025e329883c801309cc0118897175e31ec3318fe5115621cc287850d0011021e0a4801f1662271c0448aef00220b841fd8baf19de0dcc01c80870cc21ecc649408795de1aec0db8b051dc619da042c149010a007c4e38a2b166202247e88096810b2ebc1b98085003e375c108808701562e444db8088815728842548ae6810f021400f8dd7175e33bc35d8039036e25fc33b8086812f2ebc67783730f8212c401c82730046012c44082d5066e02ac2548e12810b021408f8881175e0dcc3e08e05012e09061b881a4812f1ff417083271fb6025c07c41a5803e0b54025803900462ebc1b987c119de12c402788ab04e620bc4398615112e220417785171c2602242c4800513560a6c7f2408980722ebc677827306e61f04258802300960224357411f823e021601c80230292012c5d78373003e33bc3e084b104e602140d28991144201442d48ed91056071404441a5866e2f92042c00b0109047e27c807d0ffa00e40db8baf06e60d6c67787c10d76166447a876b058e1c7c27484e309ce04bc2a28643023e19e40308555088e22bc0d2859717ba02842a941a5975e0dcc3dd8c5b07a1047e27c87fd023e23d433c82c7089612742a28060823f1bb437c849d0a89008601085af0a2e0ff44154103832e012431840978592085420d818f002601360238240809313e447a87731afe014c3a7403991020b541b982f300422e140a4804b112e2ebc67787c1096205040268661012e00e44098ed910a6211400f833711561ac41ae836102c202540d281288073220416a837305e62ebc3e08141112e33bc1358361012a38740b080390b4604a4427851b19c216ac28a83a30d96025c0818b850022012c3dd82e1066a318c19480f90166012451487b307a1012628a83a30f760d6c024821b155e097c4f089a30c8239ec70d8a9f180a126a024c5ab0a2a0e8c3dd8aff15f226dc73d8e1b00923d746028fe081670b8419a80f906520a5201cc88105aa0dcc1798897175e33bc1358361012a047c70e816107461b2c02687c102821aec08180a5170a1eec170833518c60ca419b80f90166210442681290b0a2e4401c829594ee29b476a8fda807300e450e8a9d1906086e16481b18ffa3b4201cc6a306b619dc33a81d10892028c48c8039144628a450c87210ffa06c204bc88105aa0dcc1798baf0f8205046778b850096225c28b8097043609ac70e836102c21624094885110860a5210dc0970a2e050425880211026211414a404d91020b541b982f3175e1f040a08021170a007c0268517012e086c14ac3370165086e5d783730f8233bc25880110096225c16a8841108a213440983e504d638745848361076e1624094404d91020dcc5c2833705aa22ac5d78cef025e1ab4440837305e61f040a084b1020600845c281490022012c44b82e1009a26ec5848ed9066a3c2c1358e1d01f239ec1b08b01012a196c32c88110012214c4228873052a069674d80b2809b2ebc1b987c1028233bc25880210096225c16a83e50436204c4178853108a21cc3c88fe50b460132081c14906e622045c2833714560ca453f8c6315560b541798baf0f761f0405288e10206326457088bf0293012c44b8881175e0dcc16a8cef0f82361c67184b1034a14541d485a905da2e141798021102620bc422887302910bb600f83a9112e2ebc1b980111b0e338c3e08cef0962012c2d48023105e21cc176858910c20b544558b4716790ea60d28515175e0dcc00887c119de12c4671804b11020b8400f83a90046125410883351b4a0dc4275c6151c2512561d48baf19de1b341b987c1003e338c6c38897092906960d28baf002233bc3668ce306e6361c3e08897003e0ea42758ad51662125624a813d193a0bb40d18e9310e112560118baf19de1b341b987c10962338c6c3804b112e0b54409882f009e214c43088731156072c1768099092913ae1d48023003e2ebc67786cd06e61f042588ce31b0e012c44b888105aa1c2c2d8882f109a21b443082ed009a0bbc19a81cb000e12560d18fe8809b2ebc38583730f8233bc44b82d50a2e02a4455812902c201321d4c01f175e0dcc00887c119de12c46718d870096225c44082d505c22e141798327066a0cdc010814101f2204c417882b10a6211443987910a2e02a4455804d07460a544e789271a863adc5884295876a0edc0d58d9e809b))) (q (q (ReplayFast.packedGroup 6 0x15a4218852b135506c62fa8b56826b04d45fc413f8692306209ac1b10aaa05044d789a70ada15a44db89ab1ba205dc2fa8be5028226bc0708149002604fc74c813513da0a74768413f842a24fc4d1808d027d06c64c881a5982e15cc4d34149828226bc0198031003e06944cc81bb036207ac4dd820f0fea273c386816d166a241c48183271126251c0bf8b6b0fa615541d185d90292265461f89a1091a26745d5884b1e7209060748cba82930cf4196814884370cf4196899116ae2672107c9b7178a269a0f5c1a3036206ec3fd87f51396084c4e741b1836206ea085c1dd06960b243518c03048608ec0f582911fe6083c023810b17dd07ae35181dd071a2d920ddc9a303760706761899c837705044d781bb1396268c0d28999166a0c9c19d8339132226543618187182e26dc2b389aa8377268c0d28999028226bc0dd89ab166a0c9c19d8339065626444ca899d0d8617044db41bb8f7606944cc8141135e0ad44d1832706760ce41958991132a26743618e991ba21f8440141a5834a3a9c4d141a5834a273c3fa81a2834b05044d78ea713462cd41938337065226444ce8eaf134206944e5800311fe05b40d8c9c70ffa068a0b6c01f006600d40b641a58ff6068e4db817399be269a0b0c9b70f3e15b44d3414993223a644ce4141925e269a09fc333133104f63898107084a00f209dc67b08522dc2094c6e916e610f208fc4fb1f3504562e181f281571fd434b40a98af63552053c5cf0a66112c456830081330344131409786a2399a01cc039056901466238c0a807300e40284095808e3122043c5990986339c667408589f61ff45c483cb18e2004c32484c309f901ce3518bda809f1fd41e38e1f054500e601c817e809703140394039864e00e44eb804b13c60cec195833313a6277c4ed86c313de156c02789eb00e7234c0ec824680971554193803913ae01cc4f789e70ae615a44e989eb1152277c19489db00963c0469285c31bf501ce2b089e680d70e3c4604069867e01cc0338c71032e057a031c5d91ba1012e2b48573009500e6108803900c601440bf855513ce00dc2b4857313d6274c032c34d032e330a031c81713c501464fb8e0902fd013e2b1855b009727ac06289d280731e2c4ed4021851e0ada008c34d0c61002e5048ad480130d2c5f8400585860182001c37305aa0b845d78881112e012c0088149007206dc0118003139e2c6c00f8005149a26b46d287a103760bbc58480a50012002c09c837118ce37b409d80a70df21f0c5178ad506be32740cb857b052620f456180371bca2bcc08a8e6f1622034454184a50f2a07ac1d8880f11221174438890303561a12005c00911020dcc16a8011000600144d682ef014a29343d08b09007206ec0e082e1003e36940a48b1b139e008c0db804b175e2334005802110563764455804f0f8616642d18ad515862f7c60f8ae4809f019476c40218b0a26b417780a5095a169c3e186bb0d922c5c0108ad516f6282428f4021935a293456180370cfa11247d58a2f032e15ec08a879f0ac22b94297863b01be091c2e382530e420b1c09f8d1d09ae308a005c88106e60b540088003000a26b417780a505c2007c6d28baf15e6002c01087c30b5e2b54609883c80431b243cd400b8022000c4408005149a1e84584814916362bcc0058373007206dc5d780210f861aec33b40218072008c44080110006001452681c100962bcc170801f1b4a18541b982d5135a0bbc0dd89cf1c2602a4010879a80130b840088003003e00146d2861511020dcc16a89ad05de00e452681bb03821e844e780230292012c5d78aaf19de1f04258814110263b64471805100c616cc32e8330800b004400182e104220024002806b1fee0692002c00904220044001801f0072008c0258897175e0dcc16a8aff172233bc3e082730962204c0278853115601a400280070346359a035c0110292000c58d82c9001200e4025889705aa0b843fe806b064e0cdc4938a2f043608541d18103165a24044bf81a304ce2bcc093808680d700e4008814900062c6c0358b090d460dcc5d7888105aa0bbc04a8a2f015a2b540528084812b00440a48003163601ac58486a306e600e40db888105aa0bbc56180a50ffa0b2400482110046012c44b88cd032e0d4476a810304760e8c49f8b2d02ea068c1338117039615542bd857910c22b54140843b105d01ae008800306e600e40db81491636220416a82ef00d6025405287fd0592002402581c7037e021c04b8a2f032e0d4476a8103047624fc0ba8c13022d025e00880031f4901ae1b982d5002205240018b1b112e01ac1af4089886214b2035c3a300d5021e108801f139e008c479897f0d461a845798b09010e2b0a035ced500d5021e5888807094a1b5c5a84085836e021c0428ae4810f0b245178ac3008e15cc5ef85990b8e1f0c0438b651611021e3308c6502e604ba042cb8b145d01ae7d28a2e801300440a480031636225c4408baf06e60b5417087c11c6604f41b88aff06be0cdc7fb89270746086c5174003975e000c10880090e1601aa001c01f175e0dcc00187c111020b846cb8dd71c0a0902004c01f175e0dcc00187c119de1aec01c889711020b541ad821100d616b409e83710b520d7c64e8327066e2c841998aa10746068c50c8a9d13462a8c2bd8223153e002404b8f9480d7) (ReplayFast.packedGroup 6 0x15d4017818f0bf2191c08a854d0a9612742e380df02ea11ac1638419089e37847c9808b0a6100be4d38cdf136e00c401780128063052409a8277137d00be09a89bf134e00a466f89b70382268c09986a1132a1c9c01889cf029215d43fe802f006a3d9c27684fb0066189c29584311ca612147d58e23117a07ac4c8403384360ad2018c1490382268c09a89bf0b7a17dc7748c35002500a64d381c11346007c09a89bf005e00d434e8de50cea10c401989b70ada00c428c8727139e056405d84ed1b82120c60a88b7135e235401440bb936e15b40a48135137e1a7433a84491bca28040e089a3017a1dac3b7811f0592103403080bb03c100c64d38033136e15b40188149026a26fc34e86750892379450081c1134601f46e080bd02da273c0ac8151133204ac69b416d8382268c09a817b137d05460e089a302920564702899503b60184095c189025502f609a89bf0d3a052450081c11346007c7c985d513321c8c6d2879f18b60542019c135137e1a7401881490cea11246f28a010382268c09985bd031e273c019806102b202f4095824717be3e4c4c8840518b626620acc1d103ae26547028998825702f40958158806707044d1818f00fa1ff409a89bf0d3a05241638283195e076c59c841d0fba08546ad83548063052409a89bf0d3a19d4294852502da16646f281b71402269c01889cb0382268c01989a117ae26646578dc5020226547d589908067052409a89bf0d3a19d4294852502da28044d381c113460e0c01987fd19d626da0b6c1c11346052419387b913320cd419b899502a305b44c8411f8382268c3fe89b70ada04d44df869d195e076c4cc8c2d132900ce2cc8135137e05246f281b70d3a280401889cb0382268c0198133093a063c1638caf083a3b244cc832717ae2682019c149026a26fc34e86750a4a14a450089a70382268c4db8c0b0ada0b241638995006e01847d587a302a2340c4c84031834600cc0e089a3029200c43fd87a90f4e17143d289b31386273c0b987cf0dd21bcc5db89c71ca21c1c2aa8575023d05ce0198149026a26fc0e089a30f4a273c3d389c30f5226cc2e2803116e60e441c98a01089608344e3862f0aea1c1c08fc603135d00ce0a481c11346007c09a89bf137605cc4db87a90f4e17144d989c30f562684110899504be266416a87a5139e047c4e386bd0e0e00cc131899d1286322c1d187d4823f07044d1814902e626dc2e287fb04ce1f3c5b98221132a04d408f89be84cf1aec0e089a302e626dc0a485c50f56268412f899905aa08844ca87a7138626ec09a89bf006626741a2826705021304135828517ce1bea140c52b029109ae11089950382268c0a489bb02e626dc2e287a71386097c4cc87fb0f56268416a86bb006626741a28135137e07fc44584c116e61bec16189b51ebd099e0a485550af61e7c19b899084c719440a4801f11e622ac4c7850b086213444d740338292007c019803106520c4444688f3131e1e7c218862e84bf08844ca814902e626dc2e281c113460ffc67e42218442264419e87a517ca273a110c9bb02e626dc0a487ab13421e9c4e186510af608844cc833505aa07147248cb910cd08860a48173136e17142bd81c113461fec0cb864d0f4e33f40628bb5069a3d2c69041c18382088440b8994844304d44df822112523a9c4cc4221934e088479589908443038410fcc21135d00ee1a2803a834b0b243508d9c82db04d44df86a102da2674194899903ba134a0b6c6a103fe3af43088b3f0e4d05861d68bf8829326ac43d89a682831fd403488a4805300c401a85410052177c25789ce826b007c0a089af006600d409a89cf02da06944c881610f5a270c32b81490376087c44889030d09087e4ce803300620c4416d87b1134106ee1a383c7044505260a089af029226541968335133a303c4cc4149828226bc0a487ad1386195c3d789b3003e19fc0dd899d065226643d887a5021626844d389cb137604bc16d8b750e6e26ac47f819d11e610c44cd41bb81c206ec0334161834a264409a89cf028226bc4d181610656267464681a282c305844d181a5132205044d78135139e05242fb8c8d0f6226744d083a5043e1e944e5421f8062007c0198313111e228c4468baf134621ac66c836d0b32155471783ea841f182448e416d826a273c0a089af138e05b44c88ed31346083c15a8c17065e0cdc19e856b133a26644ca849f1355083e018803507460f1c1e0899d0f5a268419789c305b60c3a0b6c16d134d06ee4f4860a82db04d44e78141135e337c4db8c8d133a2cd419589a3026a273c0a48141135e337c4db8579032e1a5a09ac033006204d44ce81bb138e05b459a890706520cac19788931332268c4c8848d1342269c3b3887b135506ee09a899d037626441978be48377068c09a899d037605240198031041e224424689a117ca0c9c194832b065a26644d1899506fe2e8a107c01f029200cc01780351032240c3448bcf0d0e270c4dd87030dba1dc43b582b10d4626541968220837705044d78579026a267400f8149006600bc01a84ed09f6269c0f58819117a240c0dd8489090a1a245e785690862270c4dd89ab0dba067424e867d1332256c0db8329043e26520f5c99d006600c4448848d13423b0c15a89a306520cb40cb838313322fd44ca41bb805e00d445e8489090a)) (q (ReplayFast.packedGroup 6 0x7c415a4169867e0854209819b02d21cb20f8c32703e2133c2698ac709d62a842848a3f067a28840cb857b006e330a284c1f1099e134c563804b144205fc2b98ab48a0f2ee41b8450385f214ba27ec1970af604546618f93165e00da275c339067628fc0258a20810b02147c944e7811a2fb20f8ca5b03e2133e5738cdf156907c6267833714420ca453a8335147e0ccc55081f109bf15ec45444cf866e28841948a75066a28fc1998aa1158e133c07089e909be138e0178b5689bf170457344d390f62ad2268c2c90c61133e5638b2b15ad132e368895083e32b5c6108ab4834306840f842a786ce0a9c12e44c18786106209ec13d05f912c61a58f54895f01742ba8e00895b185c1498f8a814f029c293867c89570b2420a8bf51dfa05ac39344a999be29da253ca7719be29ba252c0a50a59127e68f852e87e30c9c7aa826d84da28da11ac9dd06cd051627c84fb0ffa064c7c98bf502d6065449f823481b3065c1a1837f0776105c3fe80d880d3051403443cb87920f2c00983f100a613f224dcbb7018614c2060c0c116c912661a88d9289270cfc27d84f9042a109a244cb0d0fa21fe42498489032e12346d98b3b064e1262249cb0d0ff21c0c24d87cf16e6124c164877109f6122224dcb0d0ff21f4444f8393091212342478bb51676267c3c283350935124e58687f90fa21bbc3e7838f0f0a32a46fe8197092607ca244c7d10911126e3e884999f5a2d0224ac8e51741124e586870309262e8431b88e4892715545868703092a1bbc27d8cfd198a1e141648492892b155458687f916e62ed43c2848f092730b44cf448f859226d2246c1970b8a15ec08a85511f2214ba244cdfd19be2d02242ca63015a28a2241c65116b511de02f8d5088cb004c2fa8d6488bb063406e811a8877004c27c85f50bfd0a464538e6c8437242441d86b50d6e0b74248848f04920a420f5c1eb04361f6221bc88916be38f2216cdcf166e176422b84990fa510962728321081b05e449f41af835e082a08cc4690231100672f841687fb01847c9815505f90fee2d38150861714fc47f830b179d0fe61e5818a86070d3418143eb957e30845704089814a02221f3c70f03810e5e0aa839683df068c43181ee87a3234426f8ade87632d1433b408b80ba112c3c0808b0a65066623b81991c8a20021d7cb7319f50eae22f83ee87533cbc0b58169063d0e9e2728f46874b01fc3948cca83030d3c0c0437180ea14ba1b0c07f00f634ba187c2f90a650c2644f87cf1a660b1c6a2429b871e051c3e785cd00f10a4e062834f03ba0bfa147c44b061d09a606283430aee1ee210bc6a3044d069e70c88ce82f70f54742414383ee120209ec0530a65041e4ea8a2c808b30543938d0d002500f614280318036078a000c03d0cae1c343c68031008a323c000890d1216252448b8e8c808b25144a3894912363a3201ec6570e1a1e3426587d3128a250c4a4890b0d02133c4a040318e1a1e340838045191e0004487890b1272245c0bf87bd0e8a18640184001851e00f40b281a310c605ec46181c10e1a250467f8001126e24e44a4891b13822f943a38309034e085c0f740018f7e1ef40a18269094e161c0ac8001092501164a18947175e242c48d817f0f7a25043a284a70c360112083c03d051e1c343c688c5119204f40c4887d0fa60ad46518933075e250c10b8baf12160adc3df826919fd00f614786570e1a1e343ea8739020e2cd401e89451286251c25384cf12922ebc485891b138205fc3df8cff0e8e1d1430d826907ce085c23d8db8827b195c3c688b1031205942f58107027a1192147c6570e1a1e341b089471d220a3c149829b08010d86386891b12061d1c14689c086b729546778a868663152c2368f5086271c0c6ca8b0c862301fc1a2821517e50c3e375867885db073c00442e594c60ca453e40398f1a0c8418f81e900710a763f983c70fd50a6e4028916852b18ec2a64039874600e2148c1d102a109ce21f8b7f0cca09cc0e440399f6e3c9a014c029007217b2140c039005210da135c029007232ca133c03900520b920e4c0390391035601c80d484c700e440640558052015212fc0291bb108860148039141d087e0148dfe843700a401c8e1a842700a442c41eb8052202a0f0c029101d07460148808838300a401c8b42834700a401c8836831300e4014883282f700a401c881482e700a401c882c80db00a401c806c82db00e44154159807220a20a8c039104d05265228a430426292209ac6b9096a10b2076c32101da0c72099c49d1d2e3d0a08fc11f0a5504ae24e8bde823f0e9c22740bd8e5e26a205dcef51fbd019605b863b022d00d60bc8c60806702dc17e403189560112017c5f50bf2004a014c9a70052266466f89b7056a00bc10f4029934e337c4db80290382268c0a483ff132a00dc7d589910af60192014c9a7043e269c0148cdf136e052401889cf0066266401a8323132215cc5fc4035934e00a401889cf17ca0c9c0a48cdf136e15d401989991a4a07044d185c302fe15cc4c88197018a330c6fd8036805f0cd401789948063269c66f89b7006205242ba87430382268c09a89bf0fea2ea42fb8e271f6a0fe43f5403399be26dc702899517ca00be0a485750382268c1948337133a22a44c84029938e269c10f81c11346269c0148cdf136e1ff40a48135137e) (q (ReplayFast.packedGroup 6 0xff42c08ef5097e3f7c33a854506421a747cf41078522232a038c7f9071e01ac621867909561f3c0aa85d100be078c652808d0845007600e87a50f5a08c200ec7ad0f4a00740978b0f00e21cac39487e50fc6004c074831f18d21532038c01d0f4a1eb40978b0f0b0e041c5568071030a0234516833b021a1fc44e8817b07aa1192086c587003a1e943d6812f020e01c4556808d0b59041e0dd829d067e1fcc034851680e31eb43d2812f0d7601c42fb860b15fa0a64083407180e20f543ef83d7063638dc2ef876b0ee208ac35340718f4a2ab474c89d10b5900762c387ad0f4a1ec408685fd0886060c3ed86010bfa110c64b86bb003a2744310869d0232181c1038caf1b82332a00ec5fd1d32325c18c801d0a1e228419281850d3601c475081d70a8e004c12888fd0602215c1068422803b17f474c801d192e081c00980e917b2154c347816e863317f474c8c9700fa01fc2368eab0d361a4c2a9831901ce35a42158fbd04ee11d40308d7d00e104363d287ad0b0e0434221860102fe2ca4202850d0565046639a81190be505be1f887a28233139426c8607074904360bd87e50fbe0f1c3d287ad0d76161c0b78dc50232184c0868adf0d7e2b8a086c10d0d7e308455e410d821a2ab2309c6bb1b8a184c30a8b2918562aaa08cc5f30d3a0462309c6bb0c363084570861315b1186e55f8ab70c2713e41d2416f846204bc75e8ae3158205bc60f45fd82f61cd464b8e82874b371434e8caf074916f66108a588b0f0ad40bf8587041e294c5918d970676284c2438eb48b57195c38a8b8e8b0f298410780411669098632b8586841f083c2f6424994622c9415a420f84c2083c1248261191a284c784817e841f09841e387f5041e18242d5807b0bfa16f430980e91d76342400d820a8c271fd413083c70b56083c3048a3118ae2c943bd8a128b571fd413083c7041e182451885ab002629641608ed114262c945c54609868a0b2463585910835158e6bb8ed5136109862b187f5056a14446bb82b70af2065c13082a31bea004a2b1c5631aee0ad22b1c3c918e239cc3fa81970ac613e432483cb091e354a2b1c1970a22144e2bc80aa8a23182452c42b793621fd41e482bd0519092652c817f0ac6284c1248632851b0c9c7238d76841f0f1c3f9807f0e52083c1518bec8483182c120424d85c20cdc2db8003145907863d682e1003e23fc15a817f1d3a035419a833701f207846ee824903d22d5451441e1856a0ca43d28a810fa230e43d682e1056a0b9419487b114d60cd407c8e9d01aa23fc1b981e0849315546358c57078e3d740098b29032e1fd46fa804e83c30d8400f86bf1b0e195c3828b551a9624dc44d81e9051a20fc124824d1bba144428982b712b20782212c0e1166e10946e7460f85aa21fa154c20517f50a6604682a91d310356529840d1646365c19b8a1901aa180c54f40d59536186c73840078d0a0a640f7800701a90c2e60b8aa68573007c185402180420ae204ec33f013912ae35084aa844f1a7c11340018d7e00022c2c5850c25174e2c285d28bdf161430745d18b0a174200bc585002d00662c2801883e317bc0f845b58b6a07c233cc7a903e119de3db81f08ce71ecc0f840878976021a256c75d0ec112ae1a584aa85033b6c14043b18b3a0ec2113c22709590eae28583aa82071ff4081466380ba23ba32fc05d1ca114063c985008cbb1fe46c8465b8aee2d8232cc57701b50fbe28583ee8ca7007c3674183992e060a320c01f132502ce19980b28c6f0d0c54b46338fea2292135c0691d8107263fd8db2804b0094135402380460722315c02f12f504b610a812c89fb0d3427e40678fe6019a034c7f100d1188e1a08d26827f04fc72646118d3e184215dc3bd057518863918f2284c317e413042af82d60aba30ecb2b1539186e54d83271646365c52983371432334c6108a9e8c331c9c75e440d8bda0ccc74543499eba10341a4461799be2972304cc2114a90106529833b1426365c59185ed0082180e5ab802f03f60d22020ca590c3a01022f6ca5d19be29522efc55309b211421a4c0e106920c82051c63b0145175e0e78fc88b5b16b457e437180ea0dc449585308bab276415a45c799b216ce60b8a7a8a83150407a430b8c9e142c60f856108be22ac18541e183c221e2051c0b5014516c63f886488b5f0cec51745ad93fa28b22d5c9d1041e165e395801288cb13e42328555173d15060ce84bf0a82234c0c38ef11e9916563cf8595150a294a2cac33318b628622c6c5cf0ce5161e22f87968803100420d45819a8a1f3a1d8c5dd0761159e73c8abe87631e342c043618f5e07c2087c10f033508261d8869906c208222a4c5dd0a9236aa26ec4e909ba19122afc4c31d0114f62858b690a7915265d78d6e8a8b0c847998efa8a8303146d742d985b20782296c3a31915084e10986228a4b03d428dc19d097e01e228cc33f1d322eac20980e90335145e315860a8a1f0cfc18e450d8af60d0c4a8412d868e04b220cc7510ea61ff4377889f16e6172c0ca84190c920ab40bc84e9002514263fe86e3075d01ce164807289d71ff42758b730b9213ec3778649080e1dc2275c7fd09a613ac44f87631af513ae27d87fd19420ebc3b4857c89a71ff424a87cf0a8a227a002c7fb16e63a8c20a819500090efe1de83be899f0b241a5841483e3) (ReplayFast.packedGroup 6 0x1fec610817f10f6368c2aa8a710b8a372c6ad864d08963f120b2cd7713622c8c19383a302ca17f40cb87fb000a106c2e482bd0a9d05965b384a915020e8c3a1816502fe35dc5918197007e2d9c52789b1064e15542b48b2714e202ac09a892700be231c1c1828714d605bc00189430f1d05966bb8b23032e2a041d18b670e8600fc3308a4f066e26c410883270bb20594610817f10f6368c2aa8a710156249c09a826500be076c463836907060a1c13c899714d605bc3c183b514f60004172895b034616642da852919ba179408b8937126201b40b9863b110622544308873108a067c0e58fe51cb60bca0d1c64509fe135c26e86b8826b0834061812a813715e4072403f96ce35dc4d88b23064e00fc09a823b124e17f40cb809b0746105c20987fb057a29e45fc81218aaa15a42ef8b26813735dc59185fd032e00fc4d8809b0ff626d416182bd1742153a04dcd77164617f40cb81351b4208ec493803f16ce3c2c527801f064e2a0453c86cd013605fc3eb8c090ad22c9c4a2894705d20dcc5388d1b123619ac535827708fa0efc71a874c813704d46d08f0b15021b342fe861516ce293c00f89590136250c5d7887b1bd6099c06bc7b505c9026e09a8da11e162a04366823b124e007c5278e9105ca026c0b1862d0f6a29aa04dc1351b4208ec493801f0faa1c445e08a4f16ce3c2c2fe8a810d9a035c30a89591362084459183e30312026c48b8baf184216b43de802906fa0fea06bc26507ca0dec0e389371c1e346c4418431087e199c0bf8a710efe155424e84a505e5026e00f87d50e222f040d18847031221d40e086cd066e00843a684ef02b20df43df89371276346c610817f0052035c23e86651c1e1df43bf821f05d6048404d423b87d204d46d0803f1e162d9c6bb8a4f13622c8c19387bb19be29dc0cb87f5056e26d420b82b1078213d41b98a6a826b2d9c6bb8327007e2c8c4d882c90c6212a201fcb671e16293c6bb801f13622c8c1b4803f026a29fc16486a114f6193c11d8a770166065c3fe83a3062e249c1988a810722166404387c1199e0e0c4988719132e29ac5ca889510761f5c610835f02c6162c01443918ffa065c52783910bb20e6a1c8c3a3003e05fc3eb851712860ef427443318ffa2dcc1c98385113e37c427d892d011e2f5428443179aee2c8c0cb82b718e2128427c83cb0b6108ee2ff8a7a826b2d9c2548b67164604d45b98df104760a366108da284772c8c3fd8d77032e2d9c2bc81bd1b96080e43d8b4c826b2c8c01f87430d4a35dc0cb836916ce3c2c54085ad126e24e468d891b184205fc6d185550156249c09a82e51f521c1c23e8e5c826b1d0c5918b6706d216b46108da302fe15546bb819710f629c4055892704ee24c45ca8a81136204d410184ff0f6a11fa101c277032e007c20583570c9a00bc20483f503fa1ccc1018fb9062e02e47d0413593622c8c029849d058609e411d86290a961a2c09a423b964635dc0cb80ab124e007c1988c2f051900fe1b48b671e1608ec53d803f1b420e445408a790d9a16b42c987ad05c90e465b38b2316e60e446f884a887232d9c6bb8b230b6615542b48b270ada29c453b8dcb032e1fec0de403f9e1608ec53d864f16ce35dc00f8b2307c626c41938743059210e46b184d916e60e4427684b9097613ec6c08c9514ee1c0c01f856d1166117c6d18dcb169a10fc24588b9116e23cc5c08b7f1ada1a0a21cc9b116460b245278d77003e0c9c54085ff14ee02cc0cb87fd00920e8c25083bf124e29ac2e78003128605fc3eb8555087117fe5e28b66847708ec2fec53f14ed08ee78589b116460c9c2fe82bd03fa08ec0db80810c02158c14685ff1b41180603d807f142917fe59189b106d22d9c3fd83f515023a2436687031c1e352423e817e8bfb2d9c6bb8c2102fe21ec6d185550bbf29c42e8c02f04ee336a2e7c369003e16640e48053150237dc3b645ad998e2a022a7c51702fd14fe66f8b668a2f1554593802f0c8d13d65b38a810d9a1efc49c891b184205fc66f874d1b46155453b84ed005e192a274c00314d513963fd8ba10c9913663fc82c91dc21bbc44f8b73093111de170833501f111d619b8a1e88cb0cdc59a41078b4a048c083851e830b006c67e8185075d0ea67c08c4b063d0afe35182bf0ed90c762aa8915080908ae2fa846484531fdc3e787a50f5622b43ce82290d4e11da114c4f900fe0d0418e831f04560f744dc8229075108ae1a084f9045608941eb83a989ea19243218105075111963fb87cf0aea14ac5f4814b8c4a054c2ba87f70a9e3b7c0a58e6a84fb1c9c75e8d0d002613e413e876e872b0bfc1d486491a32161217ac39505ea11943508ca501da078a232c7e918fd0e662ba852b02ee004c3938045040e388c7dc811f1ca60a641cc42cb80fe13e439287710ed609fc35082ca88570d0c656405592c60152022c69d00890fc632e821487af13e4274876a80e71ff403943d585820aac3b840a1803202821d2c3a31da90c6e2aa8c6112dd0c667c984fb0bfd0c3e2188cf2861b195c22f853e8297198c45640a3833a11242bb819d1e0212fc2e98cd50296075c051429d8686300c31b42918d3a0c3433a4185888e1e020c1c3b316c505ee224867482df1a7c66441558f0601d208cc44b061e34aa086c06b03be07740eb8c43067e0e3c3e385cf072e))))) (q (q (q (ReplayFast.packedGroup 6 0x72c13b816f17f20af40fe8413055a34d47dc8f0b12d61b342cc862f0862113c2518022824b00fc1948b23136235dc002802906d202cc090c7fb136a1f3c1618ba0822f048401f83290b0e044408b821319c9045e01f832914c235dc08b812500c204840618b6719be305c52e855503710496090803f0652298460b811708962d9c3178cdf093a297208bc9b1007e0ca42c3811100520da40028d7716460c9c16181db16ce0a2408b82e5139a095443d8b4d04261e0c05c8cdf024a065c52e4125883a104c15283e102ea06443ff4117807e0ca42c38a6902223684530800114ce21ec1098b4c822326c40148369064e35dc59182c90c620492014c03f065202cc4d8803f0652161c5348b23000a044438180291dce04846488e031aee15ec5b38c211b4609dc63e816e805300fc1948b6719be297461081211aee368c2bb8111136200fc194858714d200a4350878516460b2408b8703000a0c9c0cb8d1d0c6204543e2806104f21ae4715825b1b96189c2a54029822e3c2c088803f065225542c38a69003e368464887110e1e2d9c30b86150f4e299c36687bf126e24c45ca889518421ed44cb8a51076635044c38163038200a4093858b043e20fa0b7c02f19b5045e08889b1007e0ca42c38a69022e1a8c34f8e02822f0484088803f065226c42c38a69000a35dc0bd8cc10172068c701816f022d068e00289b102221c0c59182c90eda1ff4092cb1902fd044601f832902fe08ec5b38327164626c401f801f065204841098a671aee065c0d1824b1b4205fc2aa8c211b46044401781250355068e2c38a69093a0b0c13341119aee2c8c0cb80050c8a13b46a486cd02223c2c09a8e5517be017c05c82530345099e2cc849d189a333c52883a30702104a0d5cd771646065c01f83290b0e29a4090821314ce0c9c0d58599093a313415d8a508357048401f83290b0e29a41098a671842368c6bb8b23032e092c6d0817f0aaa007c19381ab00be04d478586cd0f7e352449884ed172a2ecc32241ab851601fc4aa806109fe099415d8645132e29442ec81f10766261c6268c090b52169c4a18151112e21b46a0835d03561624685424b8242084c4d8803f0652161c5348a6702fe155400f80051aee2c8c19382c91632158c3fe81970c622d9c1d18115070630846678b6b1b4616644a187c50c5e191c5d783a1005e1efc13c82ad057e04bc71586b8847729742b68b66842700fc19480051aee2c8c5b381cb0aee337c52e81970ff6171429581bd075d072e1468b66833f17142bd852b08960eba059c53f14b900166bb803f13622c8c0028b67065214fc52e87fd0166067c10140238cca19ac32a82710045067e0cb857b022a049403040d78592227c3fc80d6817b17d47724073832e1bdc3fd80b30df612f42724005807e0ca45b38617000a26c459181970ff602cc0398ba10ff6139432f84bd00c101ce01f83290b0e3842002c6d1064e2c8c4d88005003e368401f83290b0e29a45338b6719be29740cb80730396339437b80bd14061f545a585d90746294432284bd0e020e0c46340bd807e0ca459189b10d7600145b38a6719be29744a18947175e246c610887b0e8a368c5a684ed04ee067c1ab8bc70179072e35d859900a62e9c39c83a3118d01ce591803f065226c4002858716ce299c66f8a5d032e339437b83270e0630846a7887b1b4615545a6827700e6067c4988b950396014c5d3828504f602cc46386290a96153423581750c7624fc0da41cb8b0e29a432285d9130e1ed4528419f84ee1aec3de859906ae004c0fe8fb91dae372a08bcb6719be091c52e400596ce369c5a6803f065235dc002819f0df100164d8803f0652072c1728da7169a35dc0028b23064e368430b81970af6045c37a86f309fe139208bc57b032e161c5348a67197a0004530869f041a0b0c1438d7519e2104c0fc8449127e05d405c81168397369c5a6803f065235dc3738b67033f337c0928a5c80e712f427f4005807e01cc00240b385860a1c4da40058a7e249c059803f13622c8c1938d770652368452e800514ce048409286e705ca00045b38a6102cb09dc2de412580b63fe2090cda716990016379807f00fa3b1c00240d787261262059c9b10d4614fc4d88b23059200fc1938d770652040c52e40738652161a01fcb2307c626c41938a4f1aee0cdc5b3803f01ae29fc16486a300e62a0c1b087ad0fe60b941fc80b30d761ba437c86eb1b1204e41d183c1079229ac00984c70e521dcc2768121020629da090ca810ada16746b7893b113218b4476824b024a084a059c7f305923bf447a859680e714fc0908a81136200fc06b8a7f0d462c8c1648a4f1aee007c1938a770166065c3fe863100e60e8c1c185cf132e29ac00189430fae2dac2ec87030c8e356c04185790d761b742c18deb11320b9449b86b3107d04863e889b1007e035c53f86a316460b245278d7707c60c9c6b186e909b223d40908a770166065c1988630824318546e040d796ce12a46bb8b23032e2d9c3a180d7150630840bf8da30aaa02aa06bc16501ae2dac381870d024229ea0b9c69f0af2392c2cf81f90529048601f8b671aee26c40bf8d350241035e0b98a811aee2c8c0cb8b67007e293c1938943000630840bf887b14d6368c2aa8a71026a0aec0908a7b0002035a0b9cd771646065c5b38743007e) (ReplayFast.packedGroup 6 0x171433c8111040e065c1a388db1ab6193426d82150b0a01ec200420783220ad40cfcb2501f104460bf80c9032217142aa802b0ff601cc088819f04ea18920cfc17f0aaa01cc2024111840e1012039c5c500561fec0cb807302220eba0c8c02b071e09c41ec840481931e9c15580c900561fec14f814683070d343f741479ae62f92064c2ab0192067c0a3817f0aaa00ac00f838f0f560d2c14d81831faa2e820c1c02b071e2c343f38cfd05fa1aec1ed82fb1dea108c0db8fdf138a153422b85d90f1e251468d89490cce0642064c147161a067c00f87ab054a032450582b1000a265c166822b149e060c51842b18b8a03d44b342a582fe15540b285c5005633f42af8078833f05fc15981651d1e10120a3c14702fe067c15282ab800a2f92152c02b0ff625bc14fc34d032e1fba0cfc147053e05942e280f5033d0a7e0bf82b30056354c15a838f104a35ca14dc02b00e604820a3c17f028e059214acad10ad22afa0a3c02b0ff60e3c14d814712dd01662f0895300b21f62146c02b071e33b2145c4770f3d0a264d68337145e0a1e0cb817d09c5051e0a38120850b2b3c4108e9084f714146b042798552345213ac5750a5612bc10986430c9a17d40cb8be90ec909c62ba86250b8a00ac67e806b018e157c6f74207805609dc10a857502ee004c10389ed0a1e18943fd84af1cd60c92133cbb7075d067e2ba85c5005633f42af852b089e11ac075418d8d8229a2054c02b033e15ec0c680a884ab0d046b4421b8682317a0f5c505175a166c40f41c3816e0bfa0a5c6510d8e070c333402b829600ac49e41398a0a195c5bc843f18a2199416f85a5043623c2012c6bb113e199409c802480731c4c00f85e107de118c2308b9f064e00e406889530a7a236416e82df128a07aa129ce9906861092057c5050b4a02ba128c2b3159e2b3456283ab1561037619380d51b2e3e5c06e8618849715a45374015802a3b0c6e34245950629a45e58ac2847f0cac541422b941629820dacef30c3a0ce40da4201946a180c50b41d583e2152a0dacb2b147506c647988cd11560b9c5bf414d8a0a110471c414b805605fc159896f056a052c43d8a9b1d860ce41998a6f147204fc52a414b856a2a7440b8ec3066628ec538813f14ad04d6219849108b220c208fc89f0b8a38f4295814d1dae193421487510d25017616b82d880570174015840d056900ae3d2823f0b8a00ac3fb81350c4a15d40bb814b023e3cbc37480450456191a08fc135047e00ac08f814b8aea171429586250f561fdc59b81b1018610a4228889f073210f208fc05d0b8a04d42ba852b005608fc0bb86250fee047c7978047003610a4798864d0c56052c02d843d03ca1d7c3b1856f03f608f209ac05d0a2203fe12182b48173298c52a8a5914c2142c2f08f10805708fc2e2802b0c4a15d40bb852b048a2cdc0d88429002602e410080ff054a092c09a81d50369092e11f802b048a17142ba852b166e10a40bb81b10026189405c820101fe373c1a48be90d562852122c05d056a035606a833b04890636336849a805700ac11f85c50f56092c2bd8e551b76127c29580b9018619c42258f6d041a06d412880ff07be063469c424b80ba10142ca402b8dc215ec2e2805d0a5610c43d586790f4e007c125894500563fdc15a424b9a361c2415a8c211ab1090e19980d4847f01740b2423b800a1e7a05fc0bf0fa6177456c422f8bb61774572421389721402015c02b15522a7c1bc8aaa805700ac56f8ae116662a2a015c5e1005638944f083791529017602e82b48407141c03040a78fee10f42c686f1113e1bbc06381330602113401e405d814e017446f4175839e05d20c3c50700ea149c2a38bbe8233286c19d8a9a814f084c2e6805d01ea2fb202ece8f045e171402e86d10a050176109805d00be0c9c0c3826d008e08bc08c8eb304061bcc053820c8407011c3528203047e07ec167422f8b8a084c0c3832707b20bec13681cf04531b442834213830e0c9c45683d905fa0bec063806103b209b208cc5c5064e1fdc08c88ad05fa1f3c063889e8233171419187a50f4e19e43fb8187064e017402f84fb0dde198c3e785750232084c1ca82cb0451084e3fb87cf0f4a0bd411482130e820aac6af42138ed61dc411786a68407011c352824281db07dc076417583ee3ce4190823902ea0a7c1ef41879f162764747818717d9076e19584a68397065c2bd811482e7171435d83af02e62af46828a2883731e9458b41ab98b628a20d1c07d074d06463408b0082f719f461b830082e717343fd8197022105be6108a8682cb001415a401786fe0d9c00b867682c7168c62c41038d420b2476a8ee702061c9c2d085f9169104961988ed4822f1fe41f9892d07c21f3c13a808e822315ec0de852a816715e40b7403f8af200bc04d829480531c441f34005807e0ca40598b67007e0ca40028a51022e00a41b489b11aee2c8c19381971b4e2d342bd811108260af409285d11b4504966108b66822305941df400596ce080c088803f13620ca42c38a690766045c0148369000a35dc591853f14ba04945b589870e0632442ec81cb0af609dc0b9854b0a9a05bc23580df0c760af44e68f79093a1ae47158dca824b35dc01f83290a7e29742bd8b23032e3684014812514ce0ddc4d8858714d2045c1b48211064e25144a18d1b175e)) (q (ReplayFast.packedGroup 6 0x1f9c05780bf15aa04e456140af801603ec285811f1622038c29d845f1585010e021800b015e1f4406b804701d6001401a815a81d700ac3fc838f17ea133c7658145031e227c0478ec681af00ac3fc80d6815f002c02187d100b200d4088405980561fe41c78bf5099e3b2c3d5816b113e045a021c02b00160b2401a834500b203ec3d3811f0fce03ac30a82b30cf209ec12880af16022b745488abb0bc204e405c812505aa1224021413982a200aa057c0590f4e002c08f8035005619e4128827b05661f9c1a287d102722074244871316820544057413980b21e9c005811f006a00ac33c825104f60acc3f380fb068a04e456d8a8b1566053452c8151871e2d6a0a6c6d90f3e155c4788df2827301643d3800b023e00d433c825105661f9c07d8559157a2a1c55c896100710496128827b0c2a1f9c16480b905aa010c1d28d0a81d7002c08f805901d62b3443d8aba823f2e6401540eb806a03aa07dc02b068a0e141dd8c1c80b300ac1a2800b059200d43d38679173203ec2e2848d0aa2029c05c805915ba2aec5138337183d029e015838f014d016607687d1017207947af81e900b22d4c3898b410316307a02cc40507a22414481885b128e1e7c02c847481f700ac00587a717321f9c33c83450f5600d405f80eb14c22b7454887ed0a161324244887681d72ca460b40d7832e049424740bf80560b243fc838f104a01e43778580812b178429e4035803e00ac00582c90f4a025401a86e90d463b84041805180561fe43748050810700ac3fc86a30f4e1ba404181a5023d02563d2802b0ff20e3c1a584cf17ea1eac765816b113e0bf43e782fb03b22e840cd810f04a6045a01ac00b0f4a02fc04a80eb006a053457f8a69145e2c442b88138806b00ac16480d70aee0d4407d8425005615dc07d80350cf21eac3d287f9125a17bc08b854b083a2fa43e68dca81f700ac3fc841508362dcc3e68dcb1c1a12e407d87711cea30a20a6c09513062fe2075c095017e1e941d6867901d62bfc5348b0915862b54588859b0a0a193c47b879f05c62f82075c161012b02fc015800b0ff2053404a85c50aea18942a8852b01d6081c62085fa81d703ac0d18be8829b00ac0cb80d706a215e40e481f3075d02563d28095031904e619b8b9e812b19e404a8207017e002c3d3896f02722b341198b9e827300ac3fc82c9068a040c4b78615008631ac09c801309d613e424a84d3055e192209cc02b068a1eac28287e7008e0b2410887030f3e062c2db82d505be0b7452f895514aa298421f81390d8a1b1c0a688ff11e6233413985a50a3d0536282873b1382116c0f481d1047205440db85a511ed02be0d58a62808714143f3896f115620ec45c88ff11e2232c3cf8c010316010c5128a5f06d62ae2021c7430422010c52a8a6116fe27040db81e91ebd010e4b7814d124602bc19b81591436360c021418b84ce298a08fc02b05921fe420c83dd1dc20ab427d8b730afa0eba081c18f078a106a05fc02b00160b243fc86a1017e040c4f88c150026047c32c81790315047e350802b116a0322081c0bf00161a8401587a5059201cc00283ad02062f2456a4103817e0eb4015800b05921a8403980050f4a2f2412240bf80161a8401587f9017e17142ba811f1f3613ec1d740bf801602fc01582c90d4201cc04a40bf8056035c1a88102812b25bc11d4073868a121c04a4063973e29ea005c7a500c6002c69640638456018c138802b069a0e3c76e40638cf209c4015822b00c6002c57d8abf11c215b411d40638016372411580730016007c3d381650626018c4a28949017e007c03189451292337c55e8bf904ea2ca455d863d196102fe00f8af917f22ca42438cb10c7a2bda031c7d300c602fa146c21507510446594823a81930014302407380e600ac088838f01920a3411541af853206bc046428d87b209c6005893c822309c408882710f4e08ac064800b003e369413a8b0d17da007c0bf85550ada10b455d4275803e121c7ba42718f4e08ac064800b003e2bd468b8a5d0f1629045f6848715ee10b42aa8d9a84cf0cdc5144233943a0cdc52b422b8016237a064c0c900162bd4088ccdf15710326005893d0f4e00ac0888165071e08ac0058303036e032411989451a3605fc66f84b30ace33da119c6530bba19e2064caf91c4203245f18cf684570444005802b02ca06463b3893c83072a3c5448c5d150d04460058b1e8193239c54640739bd2002e0bf8555019201cc088800a80e703240bf800b01922c2458d817f0aaa27d43d58073149a060c0c88a6901c626b41194183819201cc526802b0ff61eac54c89f516122c6c0bf855515060b6c196822b032e060c534823399f2071421b88fa84570324115817e80e703243d3817f0aaa01cc115ca2f0ae62b0a090c347084a0dba064c17f0aaa0324088802b0ff6048411581970306007c5058cb7037b15a452a4183830600aa090c17f0aaa0324088822b056606f40158df10f9204820dec02b06a2065c14681110ff61934323865f09b62edc27f858f037a19f41198c81186508ae064817f0aaa25bc088c02b0ff61714295865f0896099a064c7a7019200ac088822b04e208640bf811112dd09c60bf802b0ff6007c6068197068e1fbc65b855b1e0908ae0bf82b3040e2d5c4b74207805631ac0174111819205fc2aa802b0ff6) (q (ReplayFast.packedGroup 6 0x1ba43d58035007a001401c80cf00e20a4403580e300a100e601e8005006a00e404a8035004a1ba407187a70f4a018c64280b10ad22b0c53787491575018e01a80250dd2038c0474039806600ac01c8197004a00f400286e90cf21e9c01a8185075e14240f985d90aaa15e413d806b00c6023c5238a39147a0984522408f8f4e018c3d2808f0dfe2c2a047cb9f1f5e02c2035c69d041100e601580330ff600943d5803d000a1ba433c87a5006a25bc1aa808f0f9e0ebc01c805100e200ac01987fb004a1ba401e803506aa023c3e7836912de1eac4cb80050cf21e9c0528a47146228ec5088505015a01aa047c0250dd200ac01987fb0f561e946f88ba103920b1c0c7863f082a023c1f040a5805600cc3fd80250f5600f44cb80050dd219e43d387a5006a1f3c1d783690072014405f80a5159e2c5c2428a7d16160bbc5a78534814b25bc0588b9f1fa2289a028c0330056009437483af09f61fec3e7869d1ece1dd401784070a1100f601a8025006600ac37480370ff601440cb8347194e315c0af81c90566004c28483d70d3a0a2c01e406b8c1e221c32b80fa807b19e43d380b9014d00e627d857f10d207cc0c7840713721612012c033004a00ac01a800b176a00f401c8acb144a15ac63b8a42807b00ac1c780350b8a10f42a8889f0dde031c099803d060100e60158033004a002c5da8035007201ac6b980ae80d700ac03580a5083233f2058cad514e21d2456640af80660094005802b176a36da052c02b071e02bc24983c3005e134a01cc0250066002c0158bb50f5619e43d3838f006a303406980a5064e35cc19e82fb00d628a40588a17129e287c67e86510072345425682a9144d034e01980250cf209ec015800b176a30343d387ab0f4a00d45268a47147628d45088a3d0ca217840698a33067e04e451c40a580660094015800b176a30343d1406b8b9600ac5da8035015e310c19f8493042a108c77a8b6d092a1c9477d4025805600cc0128035001612340358a43144a3eac55c406b806a00940158033001612340cf85c50f56035c0758bdf0aea01ac052852b132e10c40788a110f3e15cc51c40f180561e9c0e282f1110a2d746f186690ca205ca075c025006a00ac019800b091a067c075406b805617143fd857500d6227c3e58195188219340178763098103ae0158033091a056a06bc035004a00ac019800b091a0922035c5c5005615d42958bdf0aa212343fd87cf075e0e4c08a85fb0eca100c15785f513122fa2012c00b0f4e19e401a802501ae01ac3d28a4c81af00943d28b0880d7009405380d703720b4c01a847700d603aa06bc035014e11dc07580d7037103ae3d28ad481af1e7c2b580b10f56035a058c7a5145d029e2c38a68804b009418280351aa5009601a802501f2025651d8fad1471009601a802514be2b2c23b8fad157100963d5802480ab092c5384025806a00945678a6308ee3eb455e4025806600ac02881970ff600d432880d7064e001423b815f0392255452b8a51014e141401b8a55194e10fc52c85e1020e00945bc80950d76034428483f1063d009621f8505005600cc328819701e21fec16e82df18ae004c27c864909c2009447888f9103604d4291805501610096328802b029631e4334802504420ebc20f8c7281af00cc01581970ff61e8c2aa80a701ae29c41a3815f0392191c01782b281af01ac2b482d5150d029e0de8a5680a300d40cf8db6806700cc028800b05ee029a019c7a500161eac3d38679006600d41d680d70dd203ac5208a4d148e28cc51d8a350bba141416d83b316de07ac07dc30f148903ae015800b0ff201441c780d70dd21f3c01983ad006a0584541832d173e2c44071c291187a33ca06bc033075a1eac3d38679006a035c5218a41149a291c5198a3b146a177432885050a41035e0d98a770b8229c205fca6914c6293c5188a510e922982038cb9f152101ae28281c50ca214743cf403380160144015833f0f4a029c62180a500d61e9c1c787f90cf201c459480bf0dd2075c0ef87cf0b3204341fe8033096a12fc2178cf308ae035c1178bf915ca2d6456a40d795b22be457b8aff07562ada05fc00b0056014433c833f014e01c413d8b290f4a1e9c1c78bf916122c5c56a8483158502be015833f00d60e3c3fc80350a1e10541638ca480e3002c028802b067e029c035838f0ff200d403886e90f9e04340d78c570089029e015838f0ff220946be830880e300ac00580510f4e1fe419f87a500d6310c1c78679006a01c43f381af014e16ec2a2846f08460e5c3e786bb17f22c2456a8565158501c6015833f00d600d403884ad04f1029e0158051006a290403581af0b7631dc51140838aaa04844c1405988ee0ad2028c7a5006a3692021c6550ccd00d600f800b006a010c3d28082808700ac00580350dd21a8c77082c900a100d600580350086016405380bf015e1e9457240bf80562ed402380ea815f029c02187a5000a1b7a053c00b005601640218035068a047c3d287a70fce2b945848ac30ac219e428580af014e04e456a40af806a2b94285800b023e2c4422f8561162e03ec182821101c629a471d8c1f107202bc18688ff066e1c542f1800680b3002c05f80d70f4a016206bc035165208ec05fc043006a1e945728043006a002c01583450f4a2c2408f867915fe08bc3c4850b0f4e) (ReplayFast.packedGroup 6 0x18400280530042025406e81e11875025623b803d066e05840f08a2e8043025415a8337066a0184002830500a6007c1f1870d0186037447f8917128605fc501822d0e2e179c54585f11566062443a802108f602d2010c26f00421d2a06ec0031349030e3868305003e080400188ff128605fc50185f10e2e15542ec85e70a96115c05a40958cee0d8415a8337000a014c04a8a2f187602ae0f88b56812b0ad419a8061000a0c1400f80010e1a025406180f90bd617a40bf853901ba23fc4a186870d022dac14b80aa81f31c3400f87d312860376001816e818719cc56f40b58d0e1a04055c1a903dd025619b800500a607c45ab86731451023e2df8bf880c305fc0088a6500b20044029808f000a299419b80611455023e2aa80530022023c0cb809517ca02ac58d409595c2158455f408f945615cc55f4061852a2afc26f856115c1014e024818d009206140248b3510ed01260b28bed02fe15540904011856a004400280dd009100460478049056a001400880f9164a0ad40028049011e00443fe8327016a065c003815f0af6072c01b811d08ba030c393801300c213e41638e690c9a014c318408f856a103415a8049000a2e6423b85ec80930ad402485870486023c0248587056a00140278476811f0ad42068049056a00141e387f30f62161c1938477059237e4083811f11be013616487f30376019c1fc89b90c1901260248a61009a187a024c08f009a0ad423b82430dc21ff416482b5000a3b542478197042a012427c86a3000e15ec6fa864d00a63472047cbed009b04b415a8005064e010401a804d14c23c5460b408186ee16a43e0404d856a0c9c09680410ffa001401a819f0592040c19b8a2701020654026896f182d0136351804d0c55020615a812d008200143fe8289064e00d419b80d7144e067c00f8007144a01442db816106e623fc60b8a1b0102062c23c868c81030ad41938005008200d4023819f000e01440b088ff0b6e0cdc5138a2501ae1ff416481030e42023c22b825b179e07a404a823916ba020449c81e70d7101061218040825b04b42f6419583ee3b32096c2b5025a0cdc51182b5066e337c50d412d825a24f20c6ca5d14c23cdc5094185866e2794513412d856a1034002832711b502d600887fd032e0d1c0af80b500fa04b205ac69d0e4e004c34a85f309f20814234876b12321be405a8d56801b0f3c006404f8fe20f1c3048729009d014602883bb0146119c007417b824e3f920b9c5e70fad05b60fe8731077a096474340a3940e31ac625405d9a361b5c333866502da06fc21a825f00ba20fa005c00b014505ae00585d282c3002c126415b801634ea0abc00b06b105460058d3c829b002c0cc414b80161bf209cc00b1e9904d60058d008267002c63741298016196a092c00b0cdd032e00580ca823f002c6c44117801629e2084c00b021104460058798821b002c1184107801611fa07dc00b0ffd03c60058a8081d7002c55640e38016299a06bc00b1459034e0058ad2817f002c58740b980162bf2058c00b163902be0058ac0815b002c57140a980160e82053c00b073d02960058a4a81333ac451740518aea31ac0284095800e0b241a284df011e3d7c12d81b7010235ac5be408f8aea152c017840f02f9022e39187f307ed01ae545802714e50146017854a80730b04009402b838200a42668e5c804b002c1684007927a002c012800714ae2b4c5688ea7153a00ac56681090f1628ec0f68a8900060782015c00714ae0ad4002823308ee121c5628c211561001e0128007005600e407f85868073002c07f8ce48057001c15a800501aa365c2438b9c800f002c00f802500a20d840038b0700c61eb401c87e70462058a003c00b00a20d8428287f50b0e007c012806b056a0c9c0028477066e1eb43d883c70fce08c400385a30056065c768817d082e0b0c63882a3074201c60ab873c800f01442c387ad000e01ae02880638b0e0ad419380051d7211da028c00b00a23a540128f53056a001423b8337007a3402028ce95056a001423b8b9d090e22ea012c025127900d63fe819702be138a012c025006a014456a82b514ae090c002847704660f1c76a405194ae35344b782b317ca090c0028477007b03844f484e28073161c16a87b1151d001e00587e706c2141400f8ac11c9e2c3c58a856917960dac0d88a81145a235c47f8c8d18ea16ac5cf8ae312be178c19a8007193d00ae0158a16806b3a547a9817f056a25bc121800508ee1ff4143402b86e61b645e94025801622ec01c85870f621c8c015802515622b4c5448003183e22345628c8d0bee15e44e88a710a9a0e8c04c4025917600e42c3802b0e461ec401280350aaa15a415980cf191a17dc4e8800314de15341d1888d013100960058024806b00d42c340398072295c56a802b17c900e645d803d1d2a00e42b48051007e2b0c7028a3880a30acc01c403f8e361a8463e8d0f007d00f6005801f11763a5401c85550ad20acc5608ab9190a04bc328878b14721a84243841114de08dc1698163006500e674a803580561e7a019c1f10a9900ae1218005002211da012cfad158100463fe82c9068a040c30c400b803e002c0158035071e00cc01286e919fa2e8416381df002205ea01ac02b0066009401c80350252002a01ac033004a00e405485c5006a022a01cc00b004a)))) (q (q (ReplayFast.packedGroup 6 0x20c01a8f52808b003c15a8327010600d4066817e806b000c01a802b00e60a3403e872508da17d40228c8908de03a2041cbed010605fa039c6a1059201ca05cc0a5067a035a007c0b9001e0ad40b289d91f1605c402a85c7056a05944ec8f8b02e20c2c02ac823065601520b8c04b000505be075832b01e1059615a815b83b63a2a06ec23f155d003e05c82b5001e0374136815b02bf057c0da4161867228ea0afc00307b2248409c80a282b7000c14c8e990af205dc1ef40dd82b603747a9415b801e03740bf8003027e25ba0a6ca2506762a9206ec0b9001e05fc00182b5064e04ec06e414b8b5e2aba09eca2706762a9a09dc003009615d40bb8d25004e0bec05382c51ebe07dc0fd862a822703ac19c80a4801f02e4007810480e301c4089410597da006e00182b504da18dc14c8e9900361e7469880e11a11003e0ad8bed127a041405c82b501f2003c19d8a27145e285c1d88a22820b24f400180b9042e2fb415a801f0ce604bc07c800f1f120cec5138a2f142e1c4c68940f98a82000a05cc105015e02e407c81508173337c05c412d944e0cbc53d411b80063e4c0c98b2f125a0ab42c8410582361b8400181050236048e27e8f528237000c08287fd056a0c9c00f8021024635cc4c28579032e00dc043c11b01be10ec160841d08360da47c983a3010e07ca08aca4d067a28ba010c105056a0c9c091812d0042045442a817e822b29c41978a1c8043000c09682c90ffa15d4692802700423d7c496893f031e045403c412d800615e40cb8ed509a204b40bc83e11f2613ec57481f2825b000c18c84d082470414015803d1175048650b832f14d504160828bec823f29041968a76821b290419e8a22820b04140bf41078a4a000a082c2b501060ee400183ad0aaa260c28d8f0082070cf42b88a4081ff000c34f84b081f3000c2b4857301a613f406b40e780060d040ff8929090e3ee4023817501cd02d64b780b5056503d620881dd027503be001834d0af62542016c0030a6614bc338802c8117000c1ff808a81d3000c19f83211756154c1e28c6c81c704bc4798baf0f7e314c071836d15362a9454e865118b9038e547865103050376025840481ab000c59484050b6a0c8a066c003165213f420240c9972625d2061c0030aea34940138277069603d4295804704260d5c00981fd1c7d02de0018e99011a081449f80b702e1030602f8078817f1aa414e40b5832e144a056c003032e0d343fa83c7013a3152054c0030aea2ea4074852b1a4a084c0a640a38646000a04fca1909aa289204cc003011e1fd42fb8575175212bc71385fb1e8a077c1c58300811f000c2bd80c5069a065c08e804b006d0226001834d018a0bfc0ef8d7d020234dc225813c810b15745ec8003018a313c48940718a66112448c406b819a000a031c00306860d84005835280c3000c062892107b20a0c123405d80060b241a581971daa0214268405980062f641e380690fe609ac5fb804d00f204142af40538006077456480c112dd010e0018197069a15e408d4041800632d469b403980061ff419f84931afa1be40d3844b0b8635c429984c500ea125c33e821505f2105c20a818f007100f601e82188077000c1a6857712a100ae3fe80030aea34940bb802b042a0f0c2fa8c25197617ec2e181d3119d00ae0018493067e15d4692850f084e017c2af85fb07aa00ba013c00303b2073c24e82028043000c16484fd069615d40c984cf17ee13ec2e1855f0a06063c6128d1d178e3d7a008c003035e2482007caa715463cdc50c400585c2000e007800300220ad40028d9701aa121c2884011800603fa007c00300820ad2001c00f00c6000a003c7f50bee15d413b854b1c4e004c279889c8007000c07182b5064e001423b803b00a5000e0308c3b00c2144415a800500c20044010800f003e11dc0138059032e01c4003857b07d600ac00186730bc230840138ab9150e1b341b9852d1811000e6108011021a007c55c8a8706b62af400182d5126219440bf8943107614dc647402b8022003c01383eb000e0c14010801f12d201ac0778ab315b6000c1b986cd013e245c4a18937126205fc7218d1b1106225404786ad0ce60254015886f011201740918fe5037e010a044c265038e127417980890cd501764378d1b06e60174140865502f502561db8172811f2b7c38487071d4901c634f8011004e07fc6ca86110c722cfc6d48d1108522e1c009814b020e0c42030c2b5064e001401d8477043a29a201dc00f004200ec01e81ff000e15d413b8177042a004c4b98f39057a11ac7af854b1ec60c4431a8414809300ec10c40218092032401083c70092083c0078c8b08ee181202cc33708ea308450d402197da007c6d2800f056a001424388de801f003c05f80e30042119406b4021801e038c02c800f0042014e0568c21015d0086029800f017e00f40028b34801f014c00882b5064e00140078a6108ee0cdc513819700422c443fa87ad078e31543d8809702fa0b0c63882a300e202a2010c00f00a60ad40028a6108ee0cdc513803d011d003e007861f001e014c15a800502fe008410c819e8043180c78a400f856a001419b8021001e01843d88c3a80c31ec404c400f856a008423b8061001e000404a892f0f6a2af204ac0010f6a2b7a007c2b5000a0eec02980a3001e17d45cb4021856a) (ReplayFast.packedGroup 6 0x166421883690f8624dc68d8fa9131e362a019c2b5000e056a011c003004600b609f8040804724f4003801b81f22fb2003c003001e001c15a801b1ae60f1c193802d0fea01a404e841b082a053c1c5817f0aaa02d40118404805b237c00dc2b5000e00b403b8003000e003c0a0801b00c62fb2016c0030036001c00782b5064e031407781ad0066000c01d80c517b2157404080891232112c01684b5085e1a3c105807f08e1006e0018007001e0ad400d804d028201da026c01b000e0ad4026811f0b820122026c003001e2f640708bec8037023c003800f00360ad4019c06519be047a00dc0850005001e00d80071175006e00d8007001e24f405a817e8037001c007805d1279001e001801b001e0ad400382270526042c46f80990dc1001e02686e1009a003c019808b000e237a026c171020e2fb2019c01b056a013409680db02ba013c01980f302fd013e001800f11be1fd42ba85f71a4a03042fd404d803605c408387788067003c1b082b5065e0b6c50d82b9143d008e2fb85fa8037008c00d86e08047000c00782b5064e0f1c79c8e1f17b21b44120401b8006003c15a8327078e3ce45ec80e11232006c0568bec8037000c70f8c5700263cd402780590216013403384551391003e15a8327004600cc13689d9001e006c0da80730005006e15a80230066003c0da82b5004600cc00d89d880e3058454e400f80060ad4011803313b209b419380c512420f641418139014e053c00781ad006e01c2007c003056a008c019826d13b224841ec8139018a003c19389350d56028c1548104806700cc45d8003056a008c0198f8b064e01e40ee8ac9180e04443c180c7008e01d40a180a680f3000c15a802300663e2c007803f088624a43ce85a101ce1b8201fc14b02660cec09a403380660ad4011807900aa353a019c003006600fa03cc00300f224f409f8f52804b009408440798006008c07c803f80962fb201eca3b067a2872011c03f117600fc01182b5007a01de024887b00cb28e41968a6e8093262c51d403d807a00fc032807700923d4a032c065007e01e2040c003034e016c0804065807a008c0078bed017e000a01ec03f117600fc7a98003001e008c3558037056a0c9c01e8077032e15e404d8043023a019406f80bd0006004c50a82a1026e0be4209403d80ee00fc011800f056a042404080cb007a261443d812481032cac0844077927a00fe0018023056a0c9c01f8d731afa01dc0d3805f01021b84041c5750419020601f88de80ef008c15a803f1ae60454007832700da237c3708277051901b605c8cf5067a052201fc2b5064e008c01b803f0006065c2dc403f97da00ce00182b5064e04a2011c0b7117602dc7a980b70046034c014c87b015d008e00180b7010600fc2bc80230d3e03d2011c0b708e605fc001800f007e15e404180b704220f8c15a8327019e0a5401489451286251c68d8baf1236008c0f881d5006619cc18d846b08da324c009863b06d2073c0fa80fd1249008e0118f190ad21b3455c4023800a38c40648ab115961b343de87bf06ee169c011847d0e8a1d343888262805302dc007829500ee033c00f8029050a32142b48ddf14dd00a600f800f016e0a5403b80cf1c861ab4036856912c22ae453786cd05b60ecc5a58673012a058c78c80290caa087c498886f024e2254127836280db020c01f8579003e003c05b829500ee033c721867f042225944108a7115961f5c5b58bc105b61b342ec8673012a00a40368865010224dc68d888f03420c54068854c81030dd43de80810b4e056205bc083007e003c15a832702e21b8400180c3093a0e2c7ea407780ee22ec03b803f00f300f47a940778006020c22183c500ee3efc01f82b5064e09dc0b8807901da3cf42e1831d02fd020e04180cd016e22ea06dc1210569033606980af0ad2054205bc0831ea60ad401f8083016e0c9c0668473001e05fc1e9829500023212066c0030af207740cb80cd0dca19f425c84bf088e19140e1802f04ae175a066c0031f2633b205bc083001e042443d80a5824a2b0a041c083007e003c15a832702e200d4370800303ba0bfc063857501820832041c083014a3d4a041c003014a020c0ee803f056a0c9c09f8c6b1e4200bc78340a58006020c6038f93071a003c010c6d10041020e01f800f010604d40528dbf02110296001800f007e020c03c85c30d4a011c31182288107000c01e804180963d4a01fcbed11be041c49e4035822e0cbc09a40218896157c020400f856a008401a800f01ba020c01f89d91f1605c46ed817e807f000c15a89d91f161a840b783270af200fc0b88c5f01c6250c32085d901b5020e01a81650043000c0108035056a02946b98123010502960018021006a003c15a83270d420b2404187fd014a011c0a287730eea1c9c08d83ff0986063c2bf81f2814b000c3fe82c90d4213f476a84d11f2613ec6c08bff0e4e05e4434408780f2000a041cbed0043000c01a82b5064e007c0108d73130a00dc04180a50ffa065c2bc8086814b00d4010893d00060ad419381291ae5020e052832d01e101f639284f70edd0116078832f01ad00d615a8035064e003c0228be700fa057c136407d97da01160018035001e0ad4193804504da01ce11182990f3a34c40708bb1016d011600184431252039c3ce85a0806b011400782b5064e)) (q (ReplayFast.packedGroup 6 0x1e7a003c0070006035c0048dbf01a50026003800301ae002400287b1000e000c005800d000a1b4404c80870b86029a006c0b90569002e00380b1000e000c0ab8bf880133b3c0754007800a1ec400188bb0006001c004800b12ce000c002804100aa02341dd8bcd0a8608d2004c0070046000c002800b0012259a005c00700350026020806500aa02341dd8bcd001a150c1b380170141001e007801d000e002c001800500221ddc02080310132021c004804900ea1114235842f186212dc24b84b5077e1cfc053841300f615d405540118016008c00e812f000a007c016807100d60f3400683a3002611b413b86911a5a1c0c2a48b6b15ea2be403b8942800f000c45d80070006005400580030022011c37086a10aea039404280ad004e07e46878c45039a08f4017849d0eb21d6c3214007800622ec001801d00221b840058007000600ac4b3401182fe000c4c14007800a010400186a10132021c03f82c9010201f405283bf0ffa001c153400b8052002c00882b5000601b408a4011802205fc0058003002a000c202800b000600d408a82b4806b008c0058003006a00ac0a34035803a04bc0058003056a0c9c6b9810d020635bc513809314510096001803d17ca2b5200dc003002b09b415a400b8016004600188ba8017002c007c0030dc1002e01480030016003c01f82b4801f002c0018005002200241dd800f044a028a008c0350569002e001800b003a00543bb802d002100560018b09029a2f92008c003056a052c7c4813d00ee23fc4a189c1084227e2005c00b000600141648099010e00240db801d0fce003c15a815d02fe199c2aa8b5d014e24e402b400f80820eec028809e80170074097400790ba016a001c007001e002c0018b2b1b19002e007800a8007000c007c00f0021002e005800702e21752001c003000e36c2008c0031ea5003e030800a8007000c00780070029000e00585790005003e0058005009a05c409580430116003a005c00b1279003e00385d48017002c003801b0ba9002e49e800b000a022c0218bed0112023c0338487040a078a005cbed127a002c003809700221752005c005001e1ec40058024801f001c07c8011001d000e1298002815f061c0014017802e000a037c06f000502b61b880028157043c00140a98a8a000a053c5070005029625580028147143c001409f8a32000a04ec1690005026e62f800281330bb400140978526000a04ac1a70005024677f8002811f09a400140098012000a046c8c10005022e1ec800280eb01d400140899242000a042cd25000502061ff800280ff0fb400140799592000a03bc4f1000501ce1ce800280e324a4001406b8886000a034c0910005019e046800280cb0e2400140639dde000a02ecc3f0005016e5f7800280b32eac0014055867e000a027c0c700050136062800280970bec001404985fa000a021c387000501061bf80028077077c001403783ae000a019c1dd000500c61a58002805b0d04001400b801600a63d88004801f001c07c85d480170014007802d000e00c400585d500061a741a1842b1cfe1bac014827c8063003c01680070baa000c0058005001e00b41a1850d1ea606bc111836505f5002e011800f17da000c005893c805b000c1a7806a801f001c007802d02260ad2016c00f000e1754016800f006601842398061006e0104018817f00060d0c2aa82b308ba02340708299007500c600180610686001400f8031044606bc1d182fb06d205fc66787b507a61c4c6424041800e01842d18071056900ee1028c6d1d8900ce01680ab1ea603540bf4031800e04c2016c93d0046003c0bf8003018a00142aa8b290a5e067425f816b073a113c02d803080530f3c6ae400f800600a4025847302fe000c016804b000e003a016c02d000500a649e801b800e006a007c05517c9001e00287b102fe000c002837f000e366400780d90ece00cc56a804917c9001e0018007000a1d9c00780d9005205fc019c56900ca0ad2014c0490569001e00180050ece07b40148003000a1d9c1bf8007078224f43fa8096800f000c00380050ece07b400f800f0046168c0bf82b30ad200cc7588ac314de2ae46918abd025e0ad439c8651060e058a019c003000a1d9c0f680070aaa0acc2b480a502da02f405940238cee0012007c00303220012003c00f006e001c0bf401d8f6a0012007c003000a0dfc3b3834d09a224f2003c003000a1d9c1bf83ad0566065c3fe804301ee037c21d400580060ad4193800f000e008c1368f8b000a07745648c07043604440a9813d014e09fc0ca801d04aa303460b401d82aa000a002c023117605fc0028003056a001c0118f8b04da0c9c01d8033001e15540238119130610142b98d25003a1eb40548a171456027c0138f89093a164c17d848103fe04f201dc023000e0ad4075833b01ad00ce01188bb02fe0ad400380231f1609b4193898302761012011c023056a0c9c019800713b200ec00781b506a6000a01dc003056a00cc19384ca8047000c0198293004605fc01d8007056a15a46e188228077001c6c64033856a001c01989d9001e00ec0208c8d0369010649e803b80060ad4019800713b20c9c062892100c224d40e98ca509cd00ce15a8023000e003c3d6803300aa05fa019c00300460ad4003816f025e00cc54980c50af6091c29785310302) (q (ReplayFast.packedGroup 3 0x35cc0328ef51fbe02a2006c2b5064e001c0018005001a008c008809b1ae609b400e800e8023003415a8327000e000c002801104da3e2c019807900c6013c0104011856a003428a80070006001402e8d7307760044370400d856a001c0018005001a35cc136803911bd0056002804100060154032809100d202ec5e6400f81fe010402a83bb00ca0244046800f179a3e0401b84531fbe0974209836702ce0062009caa715520004555401180060014020805d00aa019404880590146012c012800f012a020c7cf8037013a02bc07d8d44801f017c01d8062801b00cc351806f051e1be4027807280173afc0754009808a) (ReplayFast.packedGroup 2 0xa1ec4001800101ae0034069856b0012000400180d7001a034c0038015001500060038003056a0c9c0068001013635cc00a826c8003003415a80070006003c0a5813d002200740004011800e000c1368f8b0d46014c0bf40019f12004c000833b1455003e193800300d20014020805d0092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2430996 : (runProg 6 (evenMask 217) (s2430996,get4 s2430996 0) p2430996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h58 h60 h64 h100 h125 h188
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2430996 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3312 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,Z4004,Z935,Z935⟩,Z1624,Z2420⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3564,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1099 70),Z4075,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1820 u52 52),(R Z2615 u52 52)⟩,⟨⟨Z557,Z3787,Z557,Z557⟩,⟨(R (R Z1320 u89 89) u122 122),Z4147,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z2063 u100 100),Z2805⟩,⟨⟨Z758,Z3931,Z758,Z758⟩,Z1509,(R (R Z2274 u100 100) u124 124),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3351,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z976 u52 52),Z4023,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1644 1),(R Z2460 u64 64)⟩,⟨⟨(R u65 Z405 65),Z3615,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),Z4093,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1902 u69 69),Z2680⟩,⟨⟨Z587,Z3835,Z587,Z587⟩,(R (R Z1372 u89 89) u123 123),(R Z2140 u58 58),Z2836⟩,⟨⟨(R u1 Z795 1),Z3951,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1532,Z2334,(R (R u60 (R (R Z3076 u52 52) u58 58) 60) u188 188)⟩⟩,⟨⟨⟨Z161,Z3412,Z161,Z161⟩,⟨Z1002,Z4040,Z1002,Z1002⟩,Z1710,Z2480⟩,⟨⟨Z459,Z3661,Z459,Z459⟩,⟨Z1198,(R Z4111 u100 100),Z1198,Z1198⟩,(R u70 Z1950 70),Z2756⟩,⟨⟨(R u6 Z651 6),Z3881,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1403,Z2195,Z2858⟩,⟨⟨Z856,Z3968,Z856,Z856⟩,Z1564,Z2362,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3495,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1055 u69 69),Z4057,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1760,Z2541⟩,⟨⟨Z510,Z3735,Z510,Z510⟩,⟨Z1269,Z4128,Z1269,Z1269⟩,(R u71 Z1999 71),Z2782⟩,⟨⟨(R u7 Z700 7),(R Z3915 u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1453 u61 61),(R u60 Z2231 60),Z2898⟩,⟨⟨Z892,Z3986,Z892,Z892⟩,Z1586,Z2394,Z3247⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3318,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z945,Z4011,Z945,Z945⟩,Z1628,Z2425⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3570,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1105,Z4079,Z1105,Z1105⟩,(R Z1824 u52 52),Z2620⟩,⟨⟨Z563,Z3801,Z563,Z563⟩,⟨Z1327,Z4152,Z1327,Z1327⟩,(R u57 Z2074 57),Z2809⟩,⟨⟨Z768,Z3937,Z768,Z768⟩,Z1513,Z2283,(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3373,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z981,Z4027,Z981,Z981⟩,(R u65 Z1670 65),Z2464⟩,⟨⟨Z431,Z3627,Z431,Z431⟩,⟨(R u71 Z1153 71),Z4097,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1918 6),(R (R Z2698 u100 100) u124 124)⟩,⟨⟨(R Z602 u5 5),Z3854,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u60 Z1379 60),Z2161,Z2840⟩,⟨⟨(R u1 Z808 1),(R Z3956 u100 100),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1537,Z2339,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3427,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1013,Z4044,Z1013,Z1013⟩,Z1727,Z2485⟩,⟨⟨Z468,Z3696,Z468,Z468⟩,⟨Z1207,Z4115,Z1207,Z1207⟩,(R u7 Z1965 7),Z2761⟩,⟨⟨(R u70 Z667 70),Z3885,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1409,Z2214,(R Z2883 u64 64)⟩,⟨⟨Z866,Z3972,Z866,Z866⟩,Z1569,Z2369,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3510,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1065 6),Z4062,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1784,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z519,Z3759,Z519,Z519⟩,⟨Z1280,Z4133,Z1280,Z1280⟩,(R u71 Z2004 71),Z2790⟩,⟨⟨(R u71 Z717 71),Z3919,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,(R u60 Z2237 60),Z2904⟩,⟨⟨Z898,(R Z3992 u100 100),Z898,Z898⟩,(R Z1609 u64 64),Z2399,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z951,Z4015,Z951,Z951⟩,Z1633,Z2433⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3577,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1120 7),Z4084,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1869,Z2639⟩,⟨⟨Z572,Z3817,Z572,Z572⟩,⟨Z1346,Z4157,Z1346,Z1346⟩,(R u57 Z2081 57),Z2815⟩,⟨⟨Z777,Z3943,Z777,Z777⟩,Z1522,(R Z2302 u61 61),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3380,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z992,Z4032,Z992,Z992⟩,Z1693,Z2468⟩,⟨⟨Z442,Z3642,Z442,Z442⟩,⟨Z1163,(R Z4102 u100 100),Z1163,Z1163⟩,(R u6 Z1925 6),Z2707⟩,⟨⟨Z619,Z3873,Z619,Z619⟩,Z1386,(R (R Z2167 u105 105) u122 122),Z2845⟩,⟨⟨(R u65 Z824 65),Z3960,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1546,Z2348,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3445,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1031,Z4049,Z1031,Z1031⟩,(R Z1743 u100 100),(R u57 Z2493 57)⟩,⟨⟨Z474,Z3712,Z474,Z474⟩,⟨Z1214,Z4119,Z1214,Z1214⟩,(R u7 Z1974 7),Z2766⟩,⟨⟨(R u70 Z674 70),Z3904,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1418,(R Z2221 u123 123),Z2888⟩,⟨⟨Z875,Z3978,Z875,Z875⟩,Z1573,Z2377,Z3211⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3521,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1074 6),Z4066,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1795 u100 100),Z2583⟩,⟨⟨Z527,Z3775,Z527,Z527⟩,⟨(R Z1293 u58 58),Z4138,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2028,Z2794⟩,⟨⟨(R u71 Z726 71),Z3923,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,(R u60 Z2242 60),Z2909⟩,⟨⟨Z921,Z3996,Z921,Z921⟩,Z1615,Z2410,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3335,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z959,Z4019,Z959,Z959⟩,Z1637,Z2440⟩,⟨⟨(R u1 Z386 1),Z3596,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1129 7),Z4089,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1880,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z577,Z3828,Z577,Z577⟩,⟨Z1356,Z4163,Z1356,Z1356⟩,Z2128,Z2824⟩,⟨⟨Z786,Z3947,Z786,Z786⟩,Z1528,Z2329,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3386,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z998,(R Z4036 u100 100),Z998,Z998⟩,Z1701,Z2473⟩,⟨⟨Z451,Z3653,Z451,Z451⟩,⟨Z1189,(R Z4106 u100 100),Z1189,Z1189⟩,(R u70 Z1944 70),(R Z2749 u113 113)⟩,⟨⟨Z633,Z3877,Z633,Z633⟩,(R u60 Z1393 60),Z2175,Z2853⟩,⟨⟨Z846,Z3964,Z846,Z846⟩,Z1559,Z2358,(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3472,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1045,Z4053,Z1045,Z1045⟩,Z1748,(R u57 Z2502 57)⟩,⟨⟨Z503,Z3719,Z503,Z503⟩,⟨(R u57 Z1226 57),Z4124,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1991 71),Z2771⟩,⟨⟨Z682,Z3909,Z682,Z682⟩,(R Z1427 u124 124),Z2225,Z2894⟩,⟨⟨Z882,Z3982,Z882,Z882⟩,Z1581,Z2382,(R Z3237 u61 61)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3547,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1091 70),Z4070,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1801,(R Z2590 u113 113)⟩,⟨⟨Z551,Z3782,Z551,Z551⟩,⟨Z1312,Z4142,Z1312,Z1312⟩,Z2045,Z2801⟩,⟨⟨(R u71 Z732 71),Z3927,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1494,Z2256,(R u57 Z2921 57)⟩,⟨⟨Z928,Z4000,Z928,Z928⟩,Z1619,Z2415,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3313 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z937,Z4006,Z937,Z937⟩,Z1625,Z2421⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3566,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z4076,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1821,(R Z2616 u52 52)⟩,⟨⟨Z558,Z3789,Z558,Z558⟩,⟨(R Z1321 u122 122),Z4148,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2067 57),Z2806⟩,⟨⟨Z760,Z3932,Z760,Z760⟩,Z1510,(R (R Z2275 u100 100) u124 124),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3352,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z977 u52 52),Z4024,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1647 1),(R Z2461 u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3616,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1148 71),Z4094,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1905,Z2686⟩,⟨⟨Z590,Z3837,Z590,Z590⟩,(R Z1373 u123 123),(R Z2141 u58 58),Z2837⟩,⟨⟨(R u1 Z798 1),Z3953,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,Z2335,(R (R (R u60 (R (R Z3078 u52 52) u58 58) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨Z162,Z3415,Z162,Z162⟩,⟨Z1003,Z4041,Z1003,Z1003⟩,Z1715,Z2482⟩,⟨⟨Z460,Z3670,Z460,Z460⟩,⟨Z1200,(R Z4112 u100 100),Z1200,Z1200⟩,(R u70 Z1951 70),Z2758⟩,⟨⟨(R u6 Z653 6),Z3882,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1404,Z2201,Z2859⟩,⟨⟨Z858,Z3969,Z858,Z858⟩,Z1565,Z2366,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3501,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1056 u69 69),Z4058,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1763,Z2548⟩,⟨⟨Z512,Z3746,Z512,Z512⟩,⟨Z1271,Z4130,Z1271,Z1271⟩,(R u71 Z2000 71),Z2783⟩,⟨⟨(R u7 Z701 7),(R Z3916 u100 100),(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1454 u61 61),(R u60 Z2233 60),Z2901⟩,⟨⟨Z894,Z3989,Z894,Z894⟩,Z1587,Z2395,(R u125 Z3251 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z947,Z4012,Z947,Z947⟩,Z1629,Z2427⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3572,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1110,Z4080,Z1110,Z1110⟩,(R Z1825 u52 52),Z2626⟩,⟨⟨Z564,Z3803,Z564,Z564⟩,⟨Z1330,Z4153,Z1330,Z1330⟩,(R u57 Z2076 57),Z2810⟩,⟨⟨Z771,Z3938,Z771,Z771⟩,Z1518,Z2289,(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3375,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z984,Z4028,Z984,Z984⟩,(R u65 Z1673 65),Z2465⟩,⟨⟨Z433,Z3629,Z433,Z433⟩,⟨(R u71 Z1155 71),Z4098,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1920 6),(R (R Z2699 u100 100) u124 124)⟩,⟨⟨Z607,Z3861,Z607,Z607⟩,(R u60 Z1382 60),(R (R Z2164 u105 105) u122 122),Z2841⟩,⟨⟨(R u1 Z811 1),Z3957,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1538,Z2341,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3439,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1019,Z4046,Z1019,Z1019⟩,Z1736,Z2486⟩,⟨⟨Z469,Z3707,Z469,Z469⟩,⟨Z1210,Z4116,Z1210,Z1210⟩,(R u7 Z1967 7),Z2762⟩,⟨⟨(R u70 Z668 70),Z3899,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1412,(R (R Z2217 u105 105) u123 123),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z868,Z3975,Z868,Z868⟩,Z1570,Z2371,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3512,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1067 6),Z4063,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1786,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z521,Z3760,Z521,Z521⟩,⟨Z1283,Z4134,Z1283,Z1283⟩,Z2005,Z2791⟩,⟨⟨(R u71 Z720 71),Z3920,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1482,(R u60 Z2239 60),Z2906⟩,⟨⟨Z907,Z3993,Z907,Z907⟩,(R Z1610 u64 64),Z2401,(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z952,Z4016,Z952,Z952⟩,Z1634,Z2434⟩,⟨⟨Z368,Z3579,Z368,Z368⟩,⟨(R u7 Z1124 7),Z4085,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1874 u5 5),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z574,Z3823,Z574,Z574⟩,⟨Z1347,Z4158,Z1347,Z1347⟩,(R u57 Z2083 57),Z2817⟩,⟨⟨Z778,Z3944,Z778,Z778⟩,Z1523,(R u125 Z2305 125),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3382,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z993,Z4033,Z993,Z993⟩,Z1695,Z2470⟩,⟨⟨Z443,Z3644,Z443,Z443⟩,⟨Z1172,(R Z4103 u100 100),Z1172,Z1172⟩,(R u70 Z1938 70),Z2713⟩,⟨⟨(R Z627 u69 69),Z3874,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u60 Z1388 60),(R (R Z2168 u105 105) u122 122),Z2847⟩,⟨⟨(R u65 Z830 65),Z3961,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1547,Z2351,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3446,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1037,Z4050,Z1037,Z1037⟩,Z1744,(R u57 Z2496 57)⟩,⟨⟨Z484,Z3713,Z484,Z484⟩,⟨(R u57 Z1220 57),Z4121,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1976 7),Z2767⟩,⟨⟨(R u70 Z676 70),Z3906,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1423 u124 124),(R (R Z2222 u105 105) u123 123),Z2889⟩,⟨⟨Z876,Z3979,Z876,Z876⟩,Z1575,Z2379,(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3524,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1076 6),Z4067,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1796 u100 100),Z2586⟩,⟨⟨Z540,Z3776,Z540,Z540⟩,⟨(R Z1294 u58 58),Z4139,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2033,Z2796⟩,⟨⟨(R u71 Z727 71),Z3924,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1488,(R u60 Z2243 60),Z2910⟩,⟨⟨Z924,Z3997,Z924,Z924⟩,Z1616,Z2412,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3337,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z962,(R Z4020 u100 100),Z962,Z962⟩,Z1638,Z2446⟩,⟨⟨Z391,Z3611,Z391,Z391⟩,⟨(R u71 Z1139 71),(R Z4090 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1889,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z578,Z3829,Z578,Z578⟩,⟨Z1365,Z4164,Z1365,Z1365⟩,Z2130,Z2833⟩,⟨⟨Z787,Z3948,Z787,Z787⟩,Z1529,Z2330,(R (R (R u60 (R (R Z3073 u52 52) u58 58) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3388,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,Z4037,Z999,Z999⟩,Z1704,Z2474⟩,⟨⟨Z453,Z3654,Z453,Z453⟩,⟨Z1191,(R Z4107 u100 100),Z1191,Z1191⟩,(R u70 Z1946 70),Z2753⟩,⟨⟨(R u6 Z638 6),Z3878,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u60 Z1394 60),Z2191,Z2854⟩,⟨⟨Z847,Z3965,Z847,Z847⟩,Z1561,Z2359,Z3158⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3485,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1051 u69 69),Z4054,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1749,(R u57 Z2503 57)⟩,⟨⟨Z504,Z3721,Z504,Z504⟩,⟨(R u57 Z1229 57),Z4125,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z1993 71),Z2776⟩,⟨⟨Z686,Z3910,Z686,Z686⟩,Z1428,(R u60 Z2226 60),Z2895⟩,⟨⟨Z884,Z3983,Z884,Z884⟩,Z1582,Z2383,(R u125 Z3239 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3550,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1093 70),Z4071,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1804,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z554,Z3783,Z554,Z554⟩,⟨(R (R Z1317 u89 89) u122 122),Z4143,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2051,Z2802⟩,⟨⟨Z735,Z3928,Z735,Z735⟩,Z1499,Z2262,(R u57 Z2922 57)⟩,⟨⟨Z929,Z4001,Z929,Z929⟩,Z1620,Z2416,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3316 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z939,Z4007,Z939,Z939⟩,Z1626,Z2422⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3568,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1102 70),Z4077,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1822 u52 52),(R Z2618 u52 52)⟩,⟨⟨Z560,Z3791,Z560,Z560⟩,⟨Z1322,Z4149,Z1322,Z1322⟩,(R u57 Z2070 57),Z2807⟩,⟨⟨Z761,Z3935,Z761,Z761⟩,Z1511,Z2276,(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3353,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z978,Z4025,Z978,Z978⟩,(R u1 Z1653 1),Z2462⟩,⟨⟨Z421,Z3619,Z421,Z421⟩,⟨(R u71 Z1150 71),Z4095,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1909 6),(R (R Z2694 u100 100) u124 124)⟩,⟨⟨Z596,Z3839,Z596,Z596⟩,(R (R Z1374 u89 89) u123 123),Z2154,Z2838⟩,⟨⟨(R u1 Z802 1),Z3954,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1535,Z2336,(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨Z163,Z3417,Z163,Z163⟩,⟨Z1004,Z4042,Z1004,Z1004⟩,Z1724,Z2483⟩,⟨⟨Z463,Z3689,Z463,Z463⟩,⟨Z1202,Z4113,Z1202,Z1202⟩,Z1952,Z2759⟩,⟨⟨(R u70 Z661 70),Z3883,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1406,Z2203,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z860,Z3970,Z860,Z860⟩,Z1566,Z2367,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3505,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1057,Z4059,Z1057,Z1057⟩,Z1768,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z513,Z3756,Z513,Z513⟩,⟨Z1274,Z4131,Z1274,Z1274⟩,(R u71 Z2002 71),Z2785⟩,⟨⟨(R u7 Z706 7),Z3917,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u125 Z1458 125),Z2234,Z2902⟩,⟨⟨Z896,Z3990,Z896,Z896⟩,Z1589,Z2396,(R u125 Z3252 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z949,Z4013,Z949,Z949⟩,Z1631,Z2430⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3574,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1116 7),Z4082,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1852,Z2627⟩,⟨⟨Z565,Z3805,Z565,Z565⟩,⟨Z1344,Z4154,Z1344,Z1344⟩,(R u57 Z2078 57),Z2811⟩,⟨⟨Z772,Z3939,Z772,Z772⟩,Z1519,(R Z2297 u61 61),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3376,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z986,Z4030,Z986,Z986⟩,(R u65 Z1679 65),Z2466⟩,⟨⟨Z437,Z3633,Z437,Z437⟩,⟨(R u71 Z1156 71),Z4100,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1923 6),Z2700⟩,⟨⟨Z610,Z3866,Z610,Z610⟩,(R u60 Z1384 60),(R Z2165 u105 105),Z2843⟩,⟨⟨Z814,Z3958,Z814,Z814⟩,Z1541,Z2345,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3441,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1022,Z4047,Z1022,Z1022⟩,(R Z1741 u100 100),Z2487⟩,⟨⟨Z471,Z3708,Z471,Z471⟩,⟨Z1212,Z4117,Z1212,Z1212⟩,(R u7 Z1968 7),Z2764⟩,⟨⟨(R u70 Z670 70),Z3902,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1413,(R (R Z2219 u105 105) u123 123),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z872,Z3976,Z872,Z872⟩,Z1571,Z2372,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3517,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1071 6),Z4064,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1789,Z2579⟩,⟨⟨Z522,Z3762,Z522,Z522⟩,⟨(R Z1291 u58 58),Z4135,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2011,Z2792⟩,⟨⟨(R u71 Z721 71),Z3921,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1485,(R u60 Z2240 60),Z2907⟩,⟨⟨Z916,Z3994,Z916,Z916⟩,(R Z1613 u64 64),Z2404,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3328,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z953,Z4017,Z953,Z953⟩,Z1635,Z2435⟩,⟨⟨(R u1 Z373 1),Z3589,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1126 7),Z4086,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1875 u5 5),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z575,Z3826,Z575,Z575⟩,⟨Z1348,Z4160,Z1348,Z1348⟩,Z2117,Z2818⟩,⟨⟨Z781,Z3945,Z781,Z781⟩,Z1525,(R u125 Z2318 125),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3384,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z995,Z4034,Z995,Z995⟩,Z1696,Z2471⟩,⟨⟨Z448,Z3651,Z448,Z448⟩,⟨Z1181,(R Z4104 u100 100),Z1181,Z1181⟩,(R u70 Z1940 70),(R Z2721 u61 61)⟩,⟨⟨(R Z628 u69 69),Z3875,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u60 Z1390 60),Z2170,Z2849⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3962,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1549,Z2356,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3469,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1039,(R Z4051 u100 100),Z1039,Z1039⟩,(R Z1745 u100 100),(R u57 Z2497 57)⟩,⟨⟨Z495,Z3716,Z495,Z495⟩,⟨(R u57 Z1223 57),Z4122,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1978 7),Z2768⟩,⟨⟨(R u70 Z677 70),Z3907,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1425 u124 124),Z2223,Z2891⟩,⟨⟨Z878,Z3980,Z878,Z878⟩,Z1578,Z2380,(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3545,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1086 70),Z4068,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1797 u100 100),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z545,Z3778,Z545,Z545⟩,⟨Z1306,Z4140,Z1306,Z1306⟩,Z2035,Z2797⟩,⟨⟨(R u71 Z729 71),Z3925,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1490,Z2250,Z2911⟩,⟨⟨Z925,Z3998,Z925,Z925⟩,Z1617,Z2413,Z3300⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3339,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z965,Z4021,Z965,Z965⟩,Z1639,(R Z2456 u64 64)⟩,⟨⟨(R u65 Z396 65),Z3613,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),Z4091,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1900 u69 69),Z2674⟩,⟨⟨Z579,Z3830,Z579,Z579⟩,⟨(R (R Z1370 u89 89) u123 123),Z4167,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2132,Z2834⟩,⟨⟨Z789,Z3949,Z789,Z789⟩,Z1530,Z2332,(R (R (R u60 (R (R Z3074 u52 52) u58 58) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3390,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,Z4038,Z1000,Z1000⟩,Z1705,Z2475⟩,⟨⟨Z454,Z3656,Z454,Z454⟩,⟨Z1194,(R Z4108 u100 100),Z1194,Z1194⟩,(R u70 Z1947 70),Z2754⟩,⟨⟨(R u6 Z642 6),Z3879,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u60 Z1395 60),Z2193,Z2855⟩,⟨⟨Z849,Z3966,Z849,Z849⟩,Z1562,Z2360,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3488,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1053 u69 69),Z4055,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1752,(R u57 Z2505 57)⟩,⟨⟨Z506,Z3722,Z506,Z506⟩,⟨(R u57 Z1234 57),Z4126,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1994 71),Z2780⟩,⟨⟨(R u7 Z688 7),Z3913,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u61 61),Z2227,Z2896⟩,⟨⟨Z886,Z3984,Z886,Z886⟩,Z1583,Z2385,(R u125 Z3240 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3551,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1095 70),Z4072,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1810,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z555,Z3784,Z555,Z555⟩,⟨(R (R Z1318 u89 89) u122 122),Z4145,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z2059 u100 100),Z2803⟩,⟨⟨Z739,Z3929,Z739,Z739⟩,Z1500,(R (R Z2270 u100 100) u124 124),(R u57 Z2926 57)⟩,⟨⟨Z931,Z4002,Z931,Z931⟩,Z1621,Z2418,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3317,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,Z4008,Z942,Z942⟩,Z1627,Z2424⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3569,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1103 70),(R Z4078 u100 100),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1823 u52 52),(R Z2619 u52 52)⟩,⟨⟨Z562,Z3792,Z562,Z562⟩,⟨Z1323,Z4151,Z1323,Z1323⟩,(R u57 Z2072 57),Z2808⟩,⟨⟨Z766,Z3936,Z766,Z766⟩,Z1512,Z2278,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3372,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z980,Z4026,Z980,Z980⟩,Z1661,Z2463⟩,⟨⟨Z427,Z3620,Z427,Z427⟩,⟨(R u71 Z1152 71),Z4096,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1914 6),(R (R Z2697 u100 100) u124 124)⟩,⟨⟨Z599,Z3840,Z599,Z599⟩,Z1375,Z2158,Z2839⟩,⟨⟨(R u1 Z804 1),(R Z3955 u100 100),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1536,Z2337,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3425,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1011,Z4043,Z1011,Z1011⟩,Z1725,Z2484⟩,⟨⟨Z466,Z3690,Z466,Z466⟩,⟨Z1204,Z4114,Z1204,Z1204⟩,Z1958,Z2760⟩,⟨⟨(R u70 Z664 70),Z3884,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1407,Z2205,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z863,Z3971,Z863,Z863⟩,Z1567,Z2368,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3509,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1063 6),Z4061,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1783,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z516,Z3757,Z516,Z516⟩,⟨Z1277,Z4132,Z1277,Z1277⟩,(R u71 Z2003 71),Z2786⟩,⟨⟨(R u71 Z714 71),Z3918,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1475 u89 89),(R u60 Z2235 60),Z2903⟩,⟨⟨Z897,(R Z3991 u100 100),Z897,Z897⟩,Z1598,Z2398,(R u125 Z3253 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z950,Z4014,Z950,Z950⟩,Z1632,Z2432⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3575,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1118 7),Z4083,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1860,Z2630⟩,⟨⟨Z566,Z3806,Z566,Z566⟩,⟨Z1345,Z4156,Z1345,Z1345⟩,(R u57 Z2080 57),Z2814⟩,⟨⟨Z775,Z3942,Z775,Z775⟩,Z1520,(R Z2299 u61 61),(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3378,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z990,Z4031,Z990,Z990⟩,(R (R Z1687 u105 105) u113 113),Z2467⟩,⟨⟨Z440,Z3639,Z440,Z440⟩,⟨Z1158,Z4101,Z1158,Z1158⟩,(R u6 Z1924 6),Z2703⟩,⟨⟨Z618,Z3868,Z618,Z618⟩,(R u60 Z1385 60),(R (R Z2166 u105 105) u122 122),Z2844⟩,⟨⟨(R u65 Z821 65),Z3959,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1544,Z2346,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3443,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1027 u5 5),Z4048,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1742 u100 100),(R u57 Z2490 57)⟩,⟨⟨Z472,Z3710,Z472,Z472⟩,⟨Z1213,Z4118,Z1213,Z1213⟩,(R u7 Z1971 7),Z2765⟩,⟨⟨(R u70 Z673 70),Z3903,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1415,(R (R Z2220 u105 105) u123 123),Z2887⟩,⟨⟨Z873,Z3977,Z873,Z873⟩,Z1572,Z2374,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3519,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1073 6),(R Z4065 u100 100),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1794 u100 100),Z2580⟩,⟨⟨Z526,Z3763,Z526,Z526⟩,⟨(R Z1292 u58 58),Z4136,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2023,Z2793⟩,⟨⟨(R u71 Z723 71),Z3922,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,Z2241,Z2908⟩,⟨⟨Z919,Z3995,Z919,Z919⟩,Z1614,Z2409,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3333,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,Z4018,Z956,Z956⟩,Z1636,Z2437⟩,⟨⟨(R u1 Z377 1),Z3591,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1127 7),Z4088,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1879,(R Z2643 u113 113)⟩,⟨⟨Z576,Z3827,Z576,Z576⟩,⟨Z1354,Z4161,Z1354,Z1354⟩,Z2124,Z2823⟩,⟨⟨Z784,Z3946,Z784,Z784⟩,Z1526,(R Z2324 u105 105),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3385,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z996,Z4035,Z996,Z996⟩,Z1699,Z2472⟩,⟨⟨Z450,Z3652,Z450,Z450⟩,⟨Z1184,(R Z4105 u100 100),Z1184,Z1184⟩,(R u70 Z1941 70),(R Z2722 u61 61)⟩,⟨⟨(R Z630 u69 69),Z3876,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u60 Z1391 60),Z2171,Z2850⟩,⟨⟨Z845,Z3963,Z845,Z845⟩,Z1550,Z2357,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3470,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1043,Z4052,Z1043,Z1043⟩,Z1746,(R u57 Z2499 57)⟩,⟨⟨Z499,Z3718,Z499,Z499⟩,⟨(R u57 Z1225 57),Z4123,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1988 71),Z2770⟩,⟨⟨(R u70 Z679 70),Z3908,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1426 u124 124),Z2224,Z2892⟩,⟨⟨Z880,Z3981,Z880,Z880⟩,Z1579,Z2381,(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3546,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1089 70),Z4069,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1800,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z550,Z3780,Z550,Z550⟩,⟨Z1309,Z4141,Z1309,Z1309⟩,Z2040,Z2800⟩,⟨⟨(R u71 Z730 71),Z3926,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1491,Z2253,(R u57 Z2920 57)⟩,⟨⟨Z926,Z3999,Z926,Z926⟩,Z1618,Z2414,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3341,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z975 u52 52),Z4022,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1640,(R Z2458 u64 64)⟩,⟨⟨(R u65 Z399 65),Z3614,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),Z4092,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1901 u69 69),Z2677⟩,⟨⟨Z580,Z3833,Z580,Z580⟩,(R (R Z1371 u89 89) u123 123),(R Z2138 u58 58),Z2835⟩,⟨⟨Z792,Z3950,Z792,Z792⟩,Z1531,Z2333,(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨Z141,Z3408,Z141,Z141⟩,⟨Z1001,Z4039,Z1001,Z1001⟩,Z1707,Z2476⟩,⟨⟨Z457,Z3658,Z457,Z457⟩,⟨Z1196,(R Z4109 u100 100),Z1196,Z1196⟩,(R u70 Z1949 70),Z2755⟩,⟨⟨(R u6 Z644 6),Z3880,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1402,Z2194,Z2856⟩,⟨⟨Z854,Z3967,Z854,Z854⟩,Z1563,Z2361,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3491,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1054 u69 69),Z4056,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1754,(R u57 Z2506 57)⟩,⟨⟨Z507,Z3733,Z507,Z507⟩,⟨(R u57 Z1235 57),Z4127,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1997 71),Z2781⟩,⟨⟨(R u7 Z695 7),Z3914,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1451 u61 61),(R u60 Z2229 60),Z2897⟩,⟨⟨Z889,Z3985,Z889,Z889⟩,Z1584,Z2388,(R u125 Z3241 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3563,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1097 70),Z4073,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1817,Z2594⟩,⟨⟨Z556,Z3786,Z556,Z556⟩,⟨(R (R Z1319 u89 89) u122 122),Z4146,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z2060 u100 100),Z2804⟩,⟨⟨Z755,Z3930,Z755,Z755⟩,Z1508,(R (R Z2273 u100 100) u124 124),(R u57 Z2927 57)⟩,⟨⟨Z933,Z4003,Z933,Z933⟩,Z1623,Z2419,(R Z3311 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2430996 ok2430996)
