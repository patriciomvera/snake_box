import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2450056 : Store4 := (node (node (node (node (node (lf 17314627618) (lf 140200686117047) (lf 1153058409375531192) (lf 17314627618)) (node (lf 6241361941) (lf 1679437) (lf 3277077) (lf 6241361941)) (node (lf 1409195) (lf 16711885013) (lf 3359091) (lf 1409195)) (node (lf 101167352037526) (lf 15638012073) (lf 139651399532616) (lf 101167352037526))) (node (node (lf 1237141) (lf 141300197744825) (lf 1720444884026638398) (lf 1237141)) (node (lf 14966595743) (lf 7449862223) (lf 3375413) (lf 14966595743)) (node (lf 3288719399) (lf 120960977551514) (lf 3391869) (lf 3288719399)) (node (lf 136901614280873) (lf 139104396091565) (lf 139654620758136) (lf 136901614280873))) (node (node (lf 1237015) (lf 5704818755) (lf 141304224686273) (lf 1237015)) (node (lf 10699336765825203077155) (lf 131955422773452) (lf 3440961) (lf 10699336765825203077155)) (node (lf 62126769446959) (lf 139103053717709) (lf 98967321215016) (lf 62126769446959)) (node (lf 4362575901) (lf 17114718415) (lf 4362575901) (lf 4362575901))) (node (node (lf 88520954929289) (lf 1695943) (lf 3482023) (lf 88520954929289)) (node (lf 1324083581899038754) (lf 118761551593620) (lf 3342685) (lf 1324083581899038754)) (node (lf 1482805) (lf 1144036915530023070) (lf 139650057355316) (lf 1482805)) (node (lf 864795044384964764) (lf 203417570656306) (lf 864795044384964764) (lf 864795044384964764)))) (node (node (node (lf 13423018121) (lf 140200551833759) (lf 208915598639164) (lf 13423018121)) (node (lf 12684894365) (lf 7315628109) (lf 3490073) (lf 12684894365)) (node (lf 7315234859) (lf 16711884953) (lf 3539315) (lf 7315234859)) (node (lf 101717107974313) (lf 1117024664621220008) (lf 138552693194836) (lf 101717107974313))) (node (node (lf 1220629) (lf 141300197728441) (lf 140754603065534) (lf 1220629)) (node (lf 14966841503) (lf 13893198023) (lf 3506485) (lf 14966841503)) (node (lf 4228243495) (lf 68725718605909) (lf 3539325) (lf 4228243495)) (node (lf 136902151184537) (lf 1957999) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 12282175639) (lf 5704884293) (lf 1157564759124345024) (lf 12282175639)) (node (lf 3557072931) (lf 1744981) (lf 3227975) (lf 3557072931)) (node (lf 106114751783085) (lf 1135028616360984732) (lf 119858042454056) (lf 106114751783085)) (node (lf 8389107765) (lf 1657386792662171728) (lf 8389107765) (lf 8389107765))) (node (node (lf 7969822186296669536392) (lf 12101460473106039095304) (lf 3178765) (lf 7969822186296669536392)) (node (lf 22542605918217) (lf 14966907031) (lf 3375461) (lf 22542605918217)) (node (lf 103915996881045) (lf 195720318058532) (lf 1490998) (lf 103915996881045)) (node (lf 4362592303) (lf 2039929) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 1679517) (lf 1144019871287591070) (lf 140754468831420) (lf 1679517)) (node (lf 2214846491) (lf 15906480331) (lf 3211553) (lf 2214846491)) (node (lf 11611234469) (lf 136903761928345) (lf 3424633) (lf 11611234469)) (node (lf 106115288719513) (lf 8389533805) (lf 1966192) (lf 106115288719513))) (node (node (lf 1243022086335823893) (lf 9445602264933595545776) (lf 141304359002361) (lf 1243022086335823893)) (node (lf 1297071879269629980) (lf 16040714439) (lf 3424567) (lf 1297071879269629980)) (node (lf 12819243183) (lf 68725718556749) (lf 3441023) (lf 12819243183)) (node (lf 9150449853405433495704) (lf 69826572574767) (lf 9150449853405433495704) (lf 9150449853405433495704))) (node (node (lf 1302679) (lf 14228717765) (lf 3187075) (lf 1302679)) (node (lf 3557138469) (lf 12544182333624451366932) (lf 3490121) (lf 3557138469)) (node (lf 132504104607913) (lf 1576312102422429726) (lf 138549740404776) (lf 132504104607913)) (node (lf 68723839311901) (lf 9445818464107210014896) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 6107144219) (lf 128107132035269) (lf 3326221) (lf 6107144219)) (node (lf 6789194545579406164104) (lf 122060287819926) (lf 3506533) (lf 6789194545579406164104)) (node (lf 103366241058964) (lf 1630375) (lf 139650191573046) (lf 103366241058964)) (node (lf 4228309039) (lf 206716307161176) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 1433759) (lf 1441187619047702560) (lf 69826438225983) (lf 1433759)) (node (lf 6375596059) (lf 14832738501) (lf 3227941) (lf 6375596059)) (node (lf 12684992677) (lf 52233044189211) (lf 3539321) (lf 12684992677)) (node (lf 136901614297241) (lf 8389533805) (lf 136355548954736) (lf 136901614297241))) (node (node (lf 99516339658901) (lf 11880072519325024026691) (lf 141304358969537) (lf 99516339658901)) (node (lf 105563922088092) (lf 1513271052884099148) (lf 3522875) (lf 105563922088092)) (node (lf 16040583343) (lf 139103053766869) (lf 100065759117336) (lf 16040583343)) (node (lf 1414164371210584090) (lf 16175194319) (lf 1414164371210584090) (lf 1414164371210584090))) (node (node (lf 18143619768341) (lf 179225630400578) (lf 3293443) (lf 18143619768341)) (node (lf 12080971941) (lf 121510330671253) (lf 3424597) (lf 12080971941)) (node (lf 434227) (lf 140202699612367) (lf 1474612) (lf 434227)) (node (lf 139101174472877) (lf 9445818463007429755056) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 2214830107) (lf 8560262138234951729288) (lf 3260687) (lf 2214830107)) (node (lf 8560118009301034123400) (lf 48933972287513) (lf 3408241) (lf 8560118009301034123400)) (node (lf 11437512780695877238806) (lf 16175145161) (lf 136352327729216) (lf 11437512780695877238806)) (node (lf 8523341855) (lf 140754200363224) (lf 8523341855) (lf 8523341855))))) (node (node (node (node (lf 40134926082057) (lf 140200686117039) (lf 2072701) (lf 40134926082057)) (node (lf 6241624093) (lf 5436448837) (lf 3227927) (lf 6241624093)) (node (lf 1425579) (lf 14564368537) (lf 3391859) (lf 1425579)) (node (lf 855785096552431766) (lf 136905372803273) (lf 1736788) (lf 855785096552431766))) (node (node (lf 1269909) (lf 141300197744817) (lf 141304358887647) (lf 1269909)) (node (lf 12819095707) (lf 14027448523) (lf 3391797) (lf 12819095707)) (node (lf 4228259887) (lf 122060489179290) (lf 3416479) (lf 4228259887)) (node (lf 136901614280857) (lf 138554573168844) (lf 139654889193596) (lf 136901614280857))) (node (node (lf 30238650343447) (lf 46734412161093) (lf 141303956250817) (lf 30238650343447)) (node (lf 1351717) (lf 6107603027) (lf 3522881) (lf 1351717)) (node (lf 35737416605737) (lf 139103053717661) (lf 100066832859176) (lf 35737416605737)) (node (lf 8389140541) (lf 17114718383) (lf 8389140541) (lf 8389140541))) (node (node (lf 101715094462601) (lf 1646665) (lf 3514795) (lf 101715094462601)) (node (lf 11745435815) (lf 120960574849172) (lf 3318163) (lf 11745435815)) (node (lf 1387141674136125476) (lf 23891640388) (lf 105565330604086) (lf 1387141674136125476)) (node (lf 1135012671898615964) (lf 8523817079) (lf 1135012671898615964) (lf 1135012671898615964)))) (node (node (node (lf 13423149193) (lf 864796144030826654) (lf 1711436585126035516) (lf 13423149193)) (node (lf 14832378013) (lf 14027432139) (lf 3162395) (lf 14832378013)) (node (lf 3288703013) (lf 136903762026697) (lf 3252619) (lf 3288703013)) (node (lf 101717107974297) (lf 7449976875) (lf 139652204838996) (lf 101717107974297))) (node (node (lf 29139004497941) (lf 141300197728433) (lf 140754602934462) (lf 29139004497941)) (node (lf 35736342749209) (lf 14966972619) (lf 3522869) (lf 35736342749209)) (node (lf 7449468967) (lf 51133398294557) (lf 3359103) (lf 7449468967)) (node (lf 136901614182553) (lf 8523751535) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 1253527) (lf 117111747322053) (lf 1157564758855909568) (lf 1253527)) (node (lf 29140078370853) (lf 51132995624981) (lf 3342663) (lf 29140078370853)) (node (lf 106114751783081) (lf 1826911) (lf 1376296) (lf 106114751783081)) (node (lf 8389107757) (lf 1657386792662171696) (lf 8389107757) (lf 8389107757))) (node (node (lf 7969822190145161576584) (lf 12101460473106039078920) (lf 3195149) (lf 7969822190145161576584)) (node (lf 1333091880732508196) (lf 14899937478) (lf 3391845) (lf 1333091880732508196)) (node (lf 103366442524836) (lf 195720318058532) (lf 131953610063926) (lf 103366442524836)) (node (lf 8523358271) (lf 206716307161176) (lf 8523358271) (lf 8523358271)))) (node (node (node (lf 1679533) (lf 1144019320927797406) (lf 140754468700348) (lf 1679533)) (node (lf 4228128799) (lf 14027432133) (lf 3277089) (lf 4228128799)) (node (lf 11879686309) (lf 1117012018828214424) (lf 3449251) (lf 11879686309)) (node (lf 136902151184567) (lf 1024109) (lf 2031736) (lf 136902151184567))) (node (node (lf 1243039680132513813) (lf 9445602264933595480224) (lf 141304359002353) (lf 1243039680132513813)) (node (lf 106113677910169) (lf 16040845519) (lf 3359035) (lf 106113677910169)) (node (lf 16040468655) (lf 68725718556701) (lf 3473791) (lf 16040468655)) (node (lf 11584834534455200006170) (lf 8523735119) (lf 11584834534455200006170) (lf 11584834534455200006170))) (node (node (lf 1499287) (lf 14228750533) (lf 3195139) (lf 1499287)) (node (lf 10773132750418941878306) (lf 12544200348022960848916) (lf 3178833) (lf 10773132750418941878306)) (node (lf 864788446912544936) (lf 14967070927) (lf 139649252048936) (lf 864788446912544936)) (node (lf 106115557138605) (lf 8892402629997261095088) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 1270064574955225115) (lf 128107668906181) (lf 3162383) (lf 1270064574955225115)) (node (lf 8560118009301034123428) (lf 14899789974) (lf 3539301) (lf 8560118009301034123428)) (node (lf 846777897163456660) (lf 16040648871) (lf 116561118134336) (lf 846777897163456660)) (node (lf 4228309023) (lf 25233924184) (lf 4228309023) (lf 4228309023)))) (node (node (node (lf 1695903) (lf 1441187618913386528) (lf 1720444884563640414) (lf 1695903)) (node (lf 6375596055) (lf 15906480325) (lf 3309863) (lf 6375596055)) (node (lf 15906218149) (lf 52232909905947) (lf 3187075) (lf 15906218149)) (node (lf 106115288703145) (lf 68727060930605) (lf 138554572243056) (lf 106115288703145))) (node (node (lf 117110136316053) (lf 1613893) (lf 141304358904001) (lf 117110136316053)) (node (lf 105563922088088) (lf 132505178595529) (lf 3350935) (lf 105563922088088)) (node (lf 8781505959783715651750) (lf 121510733455517) (lf 1245208) (lf 8781505959783715651750)) (node (lf 1548349) (lf 16175194287) (lf 1548349) (lf 1548349))) (node (node (lf 10330573015638421438472) (lf 13893181639) (lf 3350935) (lf 10330573015638421438472)) (node (lf 12081004709) (lf 120960776315076) (lf 3473749) (lf 12081004709)) (node (lf 450611) (lf 140202699612319) (lf 131953475846196) (lf 450611)) (node (lf 139101174472861) (lf 974931) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 1946378261) (lf 8560262142083443769480) (lf 3326223) (lf 1946378261)) (node (lf 8560118009301034107016) (lf 66526426865689) (lf 3441009) (lf 8560118009301034107016)) (node (lf 93696104730988573316399126) (lf 16175145129) (lf 138551351017536) (lf 93696104730988573316399126)) (node (lf 69823216672799) (lf 140754200363192) (lf 69823216672799) (lf 69823216672799))))) (node (node (node (node (lf 110512261243017) (lf 140200686117023) (lf 208915598770268) (lf 110512261243017)) (node (lf 12684861595) (lf 6241755205) (lf 3408153) (lf 12684861595)) (node (lf 1417261) (lf 16711885001) (lf 3473779) (lf 1417261)) (node (lf 104465886920854) (lf 136905372803241) (lf 131955623329876) (lf 104465886920854))) (node (node (lf 1269911) (lf 141300197744801) (lf 141304358756543) (lf 1269911)) (node (lf 14966579355) (lf 14966989007) (lf 3424565) (lf 14966579355)) (node (lf 7449485359) (lf 1810525) (lf 3441021) (lf 7449485359)) (node (lf 106115288604825) (lf 138554573168812) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 152834129723415) (lf 5167980613) (lf 1157564759124410608) (lf 152834129723415)) (node (lf 29139809902627) (lf 5704933443) (lf 3547567) (lf 29139809902627)) (node (lf 62126769446957) (lf 995415378645057692) (lf 105564391079976) (lf 62126769446957)) (node (lf 4094074925) (lf 1974385) (lf 4094074925) (lf 4094074925))) (node (node (lf 6789122479188201341064) (lf 48933703852101) (lf 3547567) (lf 6789122479188201341064)) (node (lf 12282306727) (lf 14967054535) (lf 3342687) (lf 12282306727)) (node (lf 1387141674136125460) (lf 23891640356) (lf 109963377180726) (lf 1387141674136125460)) (node (lf 1564735) (lf 8121147447) (lf 1564735) (lf 1564735)))) (node (node (node (lf 147339658756124) (lf 1144019871287656622) (lf 1711436585126035516) (lf 147339658756124)) (node (lf 12684861589) (lf 13758980293) (lf 3195163) (lf 12684861589)) (node (lf 7315267629) (lf 119311307448473) (lf 3375481) (lf 7315267629)) (node (lf 136901614297269) (lf 1941613) (lf 1785946) (lf 136901614297269))) (node (node (lf 46732801155093) (lf 141300197728417) (lf 1153061708313116862) (lf 46732801155093)) (node (lf 35736342732825) (lf 16040714443) (lf 3359031) (lf 35736342732825)) (node (lf 7449600047) (lf 68725718605901) (lf 3383707) (lf 7449600047)) (node (lf 7084382990303170461848) (lf 7584211023) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 10671562903) (lf 116561924391109) (lf 1157563659344281792) (lf 10671562903)) (node (lf 3020234789) (lf 12544200349672429731908) (lf 3424585) (lf 3020234789)) (node (lf 132503030849705) (lf 69825364451407) (lf 131952670539816) (lf 132503030849705)) (node (lf 68723839311925) (lf 1657386792527724592) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 7969822190145161560200) (lf 128106595147973) (lf 3244301) (lf 7969822190145161560200)) (node (lf 1333091880732491784) (lf 14899937430) (lf 3424613) (lf 1333091880732491784)) (node (lf 103366442524820) (lf 1908935) (lf 136351656640566) (lf 103366442524820)) (node (lf 69823350956087) (lf 25233924214) (lf 69823350956087) (lf 69823350956087)))) (node (node (node (lf 13691617436) (lf 1581121) (lf 139104060407996) (lf 13691617436)) (node (lf 6375612447) (lf 14832771277) (lf 3391779) (lf 6375612447)) (node (lf 12685025453) (lf 1794139) (lf 3473785) (lf 12685025453)) (node (lf 101717107875993) (lf 893005) (lf 2064508) (lf 101717107875993))) (node (node (lf 12147957909) (lf 9445602263833815416992) (lf 141304359002305) (lf 12147957909)) (node (lf 106113677893785) (lf 62127843434569) (lf 3391803) (lf 106113677893785)) (node (lf 12819226791) (lf 12839352759550854397980) (lf 3539327) (lf 12819226791)) (node (lf 1414164371881738282) (lf 8523735087) (lf 1414164371881738282) (lf 1414164371881738282))) (node (node (lf 12282224791) (lf 1630279) (lf 3219847) (lf 12282224791)) (node (lf 99517413531813) (lf 121510599237829) (lf 3342673) (lf 99517413531813)) (node (lf 1080969475564880044) (lf 17114587355) (lf 100067638165556) (lf 1080969475564880044)) (node (lf 106115557138589) (lf 9445818464107209818288) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 14698143899) (lf 8560262142083443769540) (lf 3211535) (lf 14698143899)) (node (lf 8560081976655523119240) (lf 1777753) (lf 3285391) (lf 8560081976655523119240)) (node (lf 11437512784544503578662) (lf 130857454583974) (lf 1572928) (lf 11437512784544503578662)) (node (lf 8523341879) (lf 141303956185305) (lf 8523341879) (lf 8523341879)))) (node (node (node (lf 1695919) (lf 141300197744829) (lf 1720444884563640382) (lf 1695919)) (node (lf 10805829783) (lf 15906611405) (lf 3457321) (lf 10805829783)) (node (lf 15906349229) (lf 122060556427466) (lf 3219847) (lf 15906349229)) (node (lf 106115288703129) (lf 8389500973) (lf 139654083887216) (lf 106115288703129))) (node (node (lf 117110136348821) (lf 4899512387) (lf 141304224751857) (lf 117110136348821)) (node (lf 2617548835) (lf 132505178579145) (lf 3375425) (lf 2617548835)) (node (lf 1450033) (lf 139103053766861) (lf 136349643374616) (lf 1450033)) (node (lf 4362575925) (lf 140203907735759) (lf 4362575925) (lf 4362575925))) (node (node (lf 88520954929301) (lf 13893181639) (lf 3416479) (lf 88520954929301)) (node (lf 1368103) (lf 990910679573102740) (lf 3490133) (lf 1368103)) (node (lf 3691405347) (lf 17114587343) (lf 136351522422836) (lf 3691405347)) (node (lf 139100905971885) (lf 974899) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 6241361947) (lf 6107521091) (lf 3178773) (lf 6241361947)) (node (lf 385067) (lf 66526426767385) (lf 3457393) (lf 385067)) (node (lf 104465954168998) (lf 16712016073) (lf 139650862661696) (lf 104465954168998)) (node (lf 106115691372719) (lf 140754200232120) (lf 106115691372719) (lf 106115691372719))))) (node (node (node (node (lf 11275534473) (lf 140200551833775) (lf 208915598770236) (lf 11275534473)) (node (lf 10805813397) (lf 7315497029) (lf 3424537) (lf 10805813397)) (node (lf 3288703019) (lf 14564270233) (lf 3506547) (lf 3288703019)) (node (lf 106115288719541) (lf 136904835670185) (lf 136353669906516) (lf 106115288719541))) (node (node (lf 10335994004) (lf 106115557171377) (lf 140754603065566) (lf 10335994004)) (node (lf 12819095703) (lf 16040730831) (lf 3473717) (lf 12819095703)) (node (lf 7449468971) (lf 51133398294605) (lf 3473789) (lf 7449468971)) (node (lf 136902151184553) (lf 131957301805228) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 10671562903) (lf 5704851525) (lf 1157564759124410560) (lf 10671562903)) (node (lf 2751766563) (lf 6107586627) (lf 3490115) (lf 2751766563)) (node (lf 62126769446953) (lf 1135028616763637916) (lf 116559507521576) (lf 62126769446953)) (node (lf 4094074909) (lf 62129856946225) (lf 4094074909) (lf 4094074909))) (node (node (lf 7969822190145161576596) (lf 12101460469257547055112) (lf 3383707) (lf 7969822190145161576596)) (node (lf 12282355879) (lf 14967054487) (lf 3514795) (lf 12282355879)) (node (lf 1387137825643986964) (lf 23891312676) (lf 116560447045686) (lf 1387137825643986964)) (node (lf 4362592311) (lf 8523800631) (lf 4362592311) (lf 4362592311)))) (node (node (node (lf 1417373) (lf 1144019871287656606) (lf 140754468831452) (lf 1417373)) (node (lf 14832607389) (lf 14832738507) (lf 3277083) (lf 14832607389)) (node (lf 4094009381) (lf 136903762026649) (lf 3408249) (lf 4094009381)) (node (lf 106115288719529) (lf 925805) (lf 139652607492186) (lf 106115288719529))) (node (node (lf 46732801187861) (lf 7121298999747529801888) (lf 140203706269886) (lf 46732801187861)) (node (lf 1297054836638056472) (lf 14966972615) (lf 3408183) (lf 1297054836638056472)) (node (lf 91277957943850287122169894) (lf 68725718605853) (lf 3408255) (lf 91277957943850287122169894)) (node (lf 9150449853405433594008) (lf 7584210991) (lf 9150449853405433594008) (lf 9150449853405433594008))) (node (node (lf 12282175639) (lf 13691846853) (lf 3162371) (lf 12282175639)) (node (lf 3557105701) (lf 12544200349672429731860) (lf 3457353) (lf 3557105701)) (node (lf 106114751766697) (lf 69825364451359) (lf 136350717116456) (lf 106114751766697)) (node (lf 68723839311917) (lf 9445818464107210014928) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 1269787) (lf 119311039013061) (lf 3260685) (lf 1269787)) (node (lf 101716168335497) (lf 14497136790) (lf 3457381) (lf 101716168335497)) (node (lf 101167217803412) (lf 1908903) (lf 138550679928886) (lf 101167217803412)) (node (lf 69823350956063) (lf 206716307161176) (lf 69823350956063) (lf 69823350956063)))) (node (node (node (lf 148439304618014) (lf 1441187619047702576) (lf 2089087) (lf 148439304618014)) (node (lf 2080595991) (lf 15906513101) (lf 3178789) (lf 2080595991)) (node (lf 15906250925) (lf 52233044189267) (lf 3506553) (lf 15906250925)) (node (lf 136901614297257) (lf 892973) (lf 2080894) (lf 136901614297257))) (node (node (lf 14295670933) (lf 5570601027) (lf 141304358969585) (lf 14295670933)) (node (lf 88521290514584) (lf 62127843418185) (lf 3440955) (lf 88521290514584)) (node (lf 16040452263) (lf 121510733455565) (lf 92369177608216) (lf 16040452263)) (node (lf 1414164371881738266) (lf 17114734831) (lf 1414164371881738266) (lf 1414164371881738266))) (node (node (lf 1253401) (lf 179225630408775) (lf 3227907) (lf 1253401)) (node (lf 11544101029) (lf 119311307415701) (lf 3391829) (lf 11544101029)) (node (lf 3691421747) (lf 14967070879) (lf 105565196386356) (lf 3691421747)) (node (lf 139101174472885) (lf 9445818464106941382832) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 119857371906203) (lf 8560226109437932765320) (lf 3244303) (lf 119857371906203)) (node (lf 8560118005452542083208) (lf 66526426865737) (lf 3375473) (lf 8560118005452542083208)) (node (lf 11437512784544503578646) (lf 16712081641) (lf 131954281152576) (lf 11437512784544503578646)) (node (lf 8523341871) (lf 136904835801273) (lf 8523341871) (lf 8523341871)))) (node (node (node (lf 13825851550) (lf 106115691389105) (lf 1720444884563509310) (lf 13825851550)) (node (lf 12819112095) (lf 5436465223) (lf 3440943) (lf 12819112095)) (node (lf 8707709976289488486564) (lf 122060556427418) (lf 3375485) (lf 8707709976289488486564)) (node (lf 136902151184565) (lf 139104396091597) (lf 138555109113976) (lf 136902151184565))) (node (node (lf 954862087519273109) (lf 46734412128323) (lf 141304224751809) (lf 954862087519273109)) (node (lf 3422871587) (lf 114912791199944) (lf 3408193) (lf 3422871587)) (node (lf 35737416622121) (lf 139103053766813) (lf 139648178307096) (lf 35737416622121)) (node (lf 4362575917) (lf 140203907735727) (lf 4362575917) (lf 4362575917))) (node (node (lf 84122774184073) (lf 1646791) (lf 3449251) (lf 84122774184073)) (node (lf 30239724216359) (lf 120960776315028) (lf 3277149) (lf 30239724216359)) (node (lf 417827) (lf 17114587295) (lf 138550545711156) (lf 417827)) (node (lf 139100905971869) (lf 679987) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 6241394717) (lf 13826097355) (lf 3227925) (lf 6241394717)) (node (lf 352291) (lf 14564368585) (lf 3482023) (lf 352291)) (node (lf 104465954168982) (lf 16712016041) (lf 1638472) (lf 104465954168982)) (node (lf 106115691372703) (lf 136904768684216) (lf 106115691372703) (lf 106115691372703))))))
set_option maxRecDepth 524288 in
private def p2450056 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x142e1ae82af86be007a152c2a5055e09ea137c26f04e60f4a0eac03d03aa05b2284c3eb07c60f942b840ed800603b2283c1eb03ea158a281c41f08f61b9a280c39306c511ee1f3847a89eb164c2bf82fd0a75139e0e4839909c6191420344e3819e176a263c037098b05bc0b6811901ad12ee1be83fe897305640678162896b079c10b400d89760032000c4e30001005e27a801688b313d422c44578a16115a24cc50b0931120e285848288ff142c23f449f8a46140a060c5230181125629184b488df14b42374479898a12e211cc4e704710f8628483e088e3141c1f0446f8a020f8211cc4c7047104be24f812e81831254060401788f2005a006c471001911b6236800c88b311bc006400188b2000222bc45700011b261cc86c88cdb1104336442d887610b2317c28d04fd13de27b841c854f0f4415383d88a4314841f74513800a01b2252c51309491486290850e88e710443178412825b11cc00b412b825a04ac0ba445388a60002091c123024205d2377c02902c914862918521080d16e62dc80168ddb0d5421743a58796101c30984f887470e8c00983a48dd703940be46e982b607d40db46e783d6158a372c011001e0e9a107c31f063a047404285cd00290836107801904191b8e2a585910b2e051c0f5821686870d0c1a080148dc3004400981e08dbf10dc1fc46dd82b61a2236dc3850d31140e28183e08dab1b5421b83b70d7e18ec1bb842906be1b6617286d78c7a0dd236ac35d0b9518a618286288bab04540f0451b86020b7a282c2470baa0d8c2e1850488e7146c23946d3811a191a368c15902c51b3e21884268d9b0e4c20243cd828e0f32365c399048e101432182cc89b3144c26c46c9880a16a41b244ed8a2613b2243c513090d1b1e21c83fc8d8b07d40bb44cd8a261332361c2ff0b611b0601b816c8d2f056c34b46bf88660edc21346bd8082174a27fc61507e513f627f84fc8d770fac33182cc8d7307ac20e46b7871e0d9223bc477002d14ae1c884048a23010401344f78a5614b427b406b833201aa22fc45f0a220fca358c0290d611ad601b81708d670db417746b184760b8232fc3090cbd1abe12f837d060a09ea356c30507fd12c628984b08d57033c0b184a70bb11aa61f183ec8d4f013c03546a585f60fba351c1eb083d1a860a383ca8d3f091c166469d8756106a34dc19703011a660d083fa89d70fbc287845d88ba13ac1b2465986ca196427544c38d0a091c277446588ca130a2d4c5a909d91a5e0f381768d2b0e3420a46938726101a348c377087a0fea28ec38f06c5114e28e845282f3056c0bc446b88d6005a347c15702ed00ae01581648d1b05640de81628d170e3c342468983ce05d2234c46900191a1e0e484088d0b091c1b146838392101a228c4ef06c5113e228844e8d030734204467f805a05922d5c3630b5613b233ec4a706c919ee0f584208cf30a341294619888219dc2fe839f0c3119de20984110ceb0d0c323467381ca03e22fec1db0bf9093614c824c8ce30c142bf466f8532094a336c66907420e7c2e080150cd7076c2094669881e10440ec85c08ccf000c02d4665813a029c11945c1867e1702216c203077e10b2330c1d702d918be045829d0c5d133e27f84ce89471984251466389ae143a330c45d0a1e0fb232fc1a307f919762fa851e8cb70c241ff465988ba195e28783f28c07066c301447b83ea107a22dc01708b611ea32ac18d07fd194e0eb84128ca317d4274464f826a0842326c37f0bf1192e27785d88c930e7c1ec4647873e18ba322c5a90949190e2d484d88c830d7431fc3c1084d137607284dc8c7b04d400f463b86ee0fe231cc18d07f918de31984be8c6b067c1fe46338a46128a318c52309d518be1d080148913139c244462d84be0bba315c37d07f118a61c183f88c4f117c288448b8a36122a312c3870bf1188e20f82a1083911d600b807308ea123628e848c8c430fbc2fb841e8c3f06340bf449d83861022230c461093918761bf81a707f5186e1db84288c330d0420746178812185628786138a461482308c30107fd183e18083fc8c1b067c1fd460b860a0fe2304c4ad0941181e1a582ec8c0b056c0ba460382a208d2300c50f07dd12ae23284aa8bff069c0a880f88bfb076400a44dd83120602231c46309b913be16884db89de13fc26d45fb89ba139c25444d78a46135a2fcc1a107fd129e2e184a68bef14342fac52d0a5517ce1b385c907e113ee288851309f517c61aa82f28bdf064c1fd44b3836a119e23384b28bdb10fc0c983fc8bd7097c2f344d188c613422f4c19f08860fea264c50b0991179e17f82ee8bcb0fc42e3c5c70945178e0c681808bc30de41ba45df83ae10422eec25f060a0bba2edc1590392058a2ecc24706cd175e0b881d383aa074c00a45d585860f822e6c28f0b99174e18082ec80b3055c295853108ce117c25084bd0962059410c805902ed17461f1841c8b9f10dc21345cd8522103a2e5c3bd0866109a2e4c4eb0b8f148c28745c58a7600b42ac45c388c213ba2e0c33d002911ae23a8455801a115423545bf81c604ea227c44f000116f6000800d089e146c23445bb8a1a12b629684ac8b7311cc28d84d28b6f0f9c0fa841c8b6b0e642d9c1cd080d16c612f82ea8b5f091c2bf45ad88ea005a2d5c4050b53117c29245a7809e0bba2d2c03b05c1) (q (ReplayFast.packedGroup 6 0x107a18cc1c902b219fc25084ab08ce14a40db868701320ca422942b782b20c9418c851b036e00a415b43ef80ca01f41ca85910b2a139c2a54395887e10f42ba859103d606f437184bd0bea071a134c64502c909661bb83fe847f0ddc30841f9894a0592065c5310a5e129430980ca82cf06a4084406b809e0c240354109862212ea075c1eb037a1bc2062c1f90639019620080650a62189c1f6859280cb056403e80650b2a152c2c980eb0696042429d86fb060615a406282ed008205dc2dd83ec82130d2c1ca858d069e0d3402b859302b21b0c2bf84f500060fc411f850f0a2a18c431984cf00561bdc0848167083904260fb81eb021211dc2ba84550992110412c82690b210e562c98339063e008c16f82e305ea08ec1f8850f0c62128c38081bb0d2903ae075807c844b0954001826682cf0ecc0b341f9814a0c8200bc0170925059e06786d080cb01f42ca859300ca03ae20f81eb0aea110434e859080cb152c2c1815900ca00b417d83ef0a1e18cc067816680cb160c03e80650a4503160fa86f90ad1019629d834b0b060c5407581f907de0314287849500ca1074311820f037a15d42208182841f05640db81b501321bfa032c325069607d40f585690aea0c7c011806481d70bd417b85b10afd03162a58583018a15d4220859101d6071e1d5841c81d714ec0f281f5041e15a2062c3ef0a1e125431984d7047e07e40ac81eb037a1a3420e8623036a06dc0628127013203aa0c8c28908a9019602782ed060e002c027819100ca0894379402b82b2071c015420f83221bca0fcc3ef0b8e00ba03ec07d0ab104260fc81f70b5903060ad86c4812f0c142d8407d8b2e152c03e8159018207242c6809709c6128425584670bea14a40db841f06321a1a04bc58d03ea07ac2b48575072a064c04b860f0b05025e19486870916149203ec07d0b2d01ce04b8072819705940148687064a146a03ec20f062a03042a580cb00f705640e4807d0a4a147c25284670bea05940db841d083e188c03d83b5013211d203ec15903921a1c203828902120cd403e8081036e0ade0b284a5096d032e0f5857503ea15a42c180cb0966164a134c2b704d10cd619a845909bd032e06585250c4e1aa2065c1c902b21a1c20380cb010215140b240cb85120cd4270800d0196151625585190d51139624a81b68213056408444b38326183a247c0cb08b2123c039423f8bca032a107c5970182083c2a5823f0966107c2458530896705640e48099036e12dc245c4a509c508fe2a58315091605640e483b5047e1072245c54b062a05640e484530c4608fe298852f094a184c24a802f01961a1c0db8331047e122c234445382b2072400b812d091e114c343840706620ccc23481098196042425984a088a70564292851f094a119c11f81b68803152c1cac1c9072908fe0178072841f03040fc81f503d6083c2b4857503261c0c2ba854b02b20724076853b005a059425585290d0e101c1988333039205640b284a9091215d40c984e7073a164422a84910162199c2bf867107061002107c5930d5205640e4850f0a1a184c319868702ca0b2c23740eb825a03ac2d640c181821562075c469047e114a060c0c102b2165c2ca80eb0b060ce43158413041e164c0dd834b0a9a1512075c5970a960c54075857508c312e40de81eb02b2128423385f5036e06d420e841f0132049c150835188b613941a843958946164a075c0cf01d619a41c6836509e612ac1ca40eb819e05642c984a303760fb428785150a1a18cc23085f502ce00b429d80eb083a19b40c1c3ab0b2103ae0f281f50ad20644118813d01d6037402781828c0f12bc2978177083e010430347098afa079c2b84707809e120a382c2c505e618b61a9801e89070c1c31642c584c2007a11fc2c5047e0b32022c1770256120c022470385ea0ff2017c159038e00bc0b24233814208ca373c00304d51b461da86e68a8b151419c841303761c0c38284a3819e128c36847058cda1a742cc47038672104c207811d03c2083c042808d06421bf41714701819e0daa2a2c339082606ec0ac854f0a8a153638085308a8b0ce4107834b083e07ac2a2866d0a991c06252862702ca0fbc01482f505bd1bfe0938474841f104c107840e8dfb0aac317462b8672104c207811d0c56023400a85cd0d7b008c190462b86720b7c171830b08370a6c12740c18ab2030420d85930b06148e2c682c302b2113e1f6849f0a1d106e06085830b1a0b0c2a58159072a11bc2504395819e05640b384b9005a15d4076853a819705640654367860a18aa0e2c2c5089d03b618485228183165c2a5858d0ab2033c0ac86bd0b260fb428785150c6218cc23086d1038e071420d836706ca0d341a7830305fe0e5429d857f08da11a407680c1024204b235ec30107fa1ac418081590a96033c2cb8367095e12fc29786fd0aea064c2b4847b03ea05dc1a586bc8dfb06f41bb86e28183056437b8457019203fc060441b819e0fb4287850d0c6218cc2fa836508361b42358c30107f10d9e318863306ce1ac40b346fb86061be602782ec8def0b1c24f46f5837a0592379c04f02fd032e0e280cb02c51bc60a382168dcf0d942d6839508a9106e20f841b07660e541cb81c703f207dc23545db86ee0fea2a6c69d0a9914b60ac849e8a4706a41fe4483890611da25cc1bd0971) (ReplayFast.packedGroup 6 0x1ddc0fe862d042109c61f183930a4108463bb81fd058a1d4209ac76d0f021ddc0f28211041a04e409a868304e211241a5823b07aa146c180863906fe00a41ee857b0b461544247859a87bb1dec057839307ba16f41b184e90bea0eac21045bd8a9a156a1eac34b047607cc1c9844704e60b9417385bd09ba1dfc259806f07a9111e259802305bd09c63bb876d042204c409c801d04e2111a341c01d0c5e0c721eac3dd07c61a0c2ae421f85ea08ec13883d5043e0fd410e816d06f61d8c3b880ae8edb0d543b5427184e20a4c15f476b863a18bc14682a90ed6093a06cc0d9023d1d9e3b68783083e14c431383ed0ecd1e0612882730cf20c843c08785804a0bba3c1c5010b45157e2af857b09721542008c0110026078a3c0c26d04a11dfe1c9877b083e1df629884ed06c51dee2b0859d0afa1de628085a90b691dde05480a3063d1dbe1c9876e8eeb13a42fa841f0ee70f9c2b4477187c60f9c2b6476f871e166a3b6c4e90b8617d428a841f07da16823b5c27305d518ae31583ea8ed3061c0b547678a02167a10fc221043e0f523b2c19d09451d8e2b085a10aa60f8c06785f28def06840b541f38b36168c37b859e82f70f9c0bd41f183e207cc2d6476183ba0e8420844b3896618bc19043f187c60b8c16d802905ea0fc23afc29903a51d7606a81728eb70c0c37845bd87120dd2038c0710b791d0e01d873c8a8b097c2a247218a161b0a34fc3db0d3d0f96219874287c70f941f1856884370e3c10d43e387c60dce1b98721084a0d7c1ae801f0eb3039c39347218e420dcc1ae83c3055d0dce3a88373040e082416243738ea210bc1b987268d070724341846188c206da399c75106be1cca39fc3c10e7d1cce39987508eaf06f433f475580a617aa3a9c13107a91d4602982f283ff07fc0fe801e8e9f0ee41dd801e89331264236474d86be01541b982f28cc70edc376463783121baa1d2c14707490ae613382b904d5171e07c80f7022605522a2c38106e90f8e1f1859683230ed42a2407f839a130429285310b8e08642d98681021a198c03f819082c7085c31b81628e97110c31447498332065c003474786020baa3a1c6770e861044207834103bd1d16209840f0e870e7c0ef4741878610a22ecc10f0bb11cfe12e83748d4f0654353433b86760cdc00a473d86060b8239dc08909451ce60ef84110e6f046c0b8473586b20d6c00f473386ba007a2bbc59d03da15da398c11d023605ca13bc37d04ee09d418880068e4310a4213864101521c82397c2ad0e5b0c8c01285f08e5700842624729866e0c82393c05303091c961e1842e8e470824390c207003d0ef61de842682f707d40ad817a8e3f014403a80268e3b1974351471b82b61552147c28f04fd0d2600783488547160c194858c85170a8c14582c0817702e405d8087000a01a2129c27904f60a4c1294137826e007a247c38f091d005e0b0801681a30e5c0684017882e005a37fc2f70dfd11e60ac84788a9b07242a64719838612d238bc1a30cb51c5628d87138042174a388c1ab07fd1c3e1f380ae8e1b06ac27d412983861aa409484b48e170dfc1fd4703817a0d92275c38f09d5190e187825889f313e41f644f7875613dc350444787aa0ddc22345e58c861792354c1c3080d073e0e7821688bf117c29845f787c607b435485f708391bfe12385f28df70e4c1b246f787c60e6a2d5c3990b55032606485bc8de300ec16f43d182a20f4233ec0cf0cfa12e2373c385032e0fea371c465042d1b1618082da8d6f0b1c22b4695886a1904344801f06be1a36102842a8d1310d4336c3c3040610a2331c41d0c46024c09285ac8ca315ec344856e8a3b0fb42e4851c896712cc18f424d84e60932045c08b016d19160b681710342035a206c1cd081918ae33182d089c300b427044ef80061b9c15c826689c3091c27784e08c0310cc215447586fe11d204ac0e50301024e0498095083d04a630984be824304a409040bf817e02f40b141218242085a15cc29f057117ee21e863a8bcb0b0c19482ce8bb3042c10b45c7839a085a2ddc41f0c460d422a6c269080d15161d9812c83f70f9c0fd81770136107a29ac3e703f6010e02181768a47127c30044fb86fe0ffa23cc2c3005a11e2189c2f305da097c18944f98a1a17d435c4497877a0d7421341c5838a125c06944e3809a02e2270c0cf0bb1137e0d583fc896b051c25a44c98982085a25ec06d00d2027405c44bb870e0ffa259c2ab064103460688364894700ec0b641df83ba077c00a4493879213ec1f6448f87560d8c10dc6a10c6213e20e8c1d1015a086a245c4ed06c911e60e4832902ca17ec167447581ca065c07b407d849601f21f8c3f10b8e0592230c4790a51114e231847087df09b412743b1819e1ada1cdc51d0ca21a720fbc1f7076210721cac327059902be05785588633072c1cd8406856f0a3412740cb86961b0a057c0170b2d024618385b080fb0bfc16d407b86060b7a032c33905bd005e0ac807d00ca152c1ca859503920fbc221857503d601ec2c18091083e188c20e83b50632032c292851f0a5212942338465005e06dc10c8099002e02ba065c68706521182048c1c902b214c42978535094a184c24a8465005e1a1c0db821906520cc4048848e80f707ac0e482c9019601ec15b86870a4a100625284b8819707ac0e481590196))) (q (ReplayFast.packedGroup 6 0x18aa08fc2050a9e195a081c01b0aad036621784270d1a0e8c2af844d043a08841118103098e0362081c3a305aa040c08f80c309fe1664364859e89ff166c27f855a8c5f0c7400e862f0c551cd620285948b3713ac2cd455f87861c9421382030899153e31986130d9a157a102c2050a9e1cd42ae867d0af112ce21984b28dbb15a436e857487bb0f742bd47358726167a388c3550d85129e25c84a707611a361aa85d30e8e09842edc025051d1696071837484d315a413485588aaf10bc051828e83f30f040fc440d886e176a134c157039a09a206cc10301b10dbe1b781808583081c217426984d2103209bc01f026e1c4209ac30f0de200ec0d18557061e068c2d2813507fd09d6160827486170c2c1c383f886b30d6431f435b88720d6c34641098346042205cc08701711cc622185ee80c7097c182825305de0ffc03180068cff0eac2c240f3834e038c0a580f28b0310fc30e453f8b1616042b0855309c214fa25dc1830b2d102608d80da87b3055c33f43cf834e110c1c283fa82a70c1425d413387b20f3c09981528597055c0e681ed0c0e184c319849f05961022397c27b04f20a4c160472d8b0615d429d87570ab11ca60d5865a8e3b1644345857e851f0c8c147831e8e2304cc07c464984d210221dec4370db50c4618883870e21081621d871d077a1cd410286488e3b10ec21583bd040919261df842885970b2c0b24211887a0e1410842bd857a192227bc38f09ed083e150820e8da30ecc368460787ce181a291c3e30a45094620b8250888f0f8c22345f387c617ca040c3e30101124e1f184928d77004c39c43d587c61aea16cc2d907a9138617c84e08a9b0d54396415982b21532275c3e309d514761f1851c8dff0f8c37f40c187ce0302352c3e30d490fae1f183ea87db0f8c1f6471b830e1982153c3d9054e0afa384c22b01f51b1e21c83fa823307ac08c469d806a05b2108c1ab07f507e6108842e8233070c0ac802d00ff07e403f4011804605b40b780110231126624c81b68d070a7414a83d88cd3033c0b1445388a60b32325c43d0ec217043a24639833e1b1a316c24702da05ac01480c30c9511860ad81c30d52079c2304285867218aa108c01b0421046608c80850029073e14281ce835f03540d742b185621cba1a4c349063d08161018205003d18ae18f802305c5172610384288b7b0e4c35485748aef0d54213449d893a15d217dc2fb0b05155e398833a81131d0c2ab875f0ec9021e043808902d9155e18686f0846702a411944b3867219dc20786470da6021425982e28a1305642ac439d873a072c20345078d0e156224cc09906a10a260ef8414839f0a241b141438286073a0bfc1ff02fd11ae01b82e288971ae42b9444786060faa1d2c1c307490fd6056846a877b0d641de434980260d22181c3030b050fbe2838708871310fc3344251883e1a74128430385ee15fa128c5770ad504d609a825106fa0adc127829906021af416f427386020b5a136c54b091e15d20bec0e702f9094609a837d04a109360c684c484531c7424e421f893a197435c41f38aae10220d7c18902d503c600481af01e1034e24c80d2810318ac04086ba83b306c42624135826a18e41fa81f3043e1054223840f04e6112c1c481d703b208a411580db060600241b780f0843f04d431c878083e704d431c876c826b0fd409a826d03e60a641c0824e83e7093411d85bd0a1212cc223834b05ea00943b881f3043d0b5606a816a83e707cc21287670e520faa126c5c9053209341f782d48b9316f41aa85088b7b0e04128426d87ea08ec1c4827304da17243168447064a16f43a983e305d60bbc1a580530ec50ab6156862e8c5b0e2413682730cde19e43c283208b930fd431683888b430084177457182b21c6a1fac3790d0618e43b5834b0b9204d415b82510642105430c806f004a06ec011806505ea1dc421283f50a0614c42978627092a0fcc374856c87eb10942d085710afa0fb40ad81e707e91dc61b781848ecf167c2b683930efa11ea3b1c76707da1d8c394c50f0c621402341c6830b9204d41bc834b04760adc12782510e520094052802306f6004c06b8775084a1dc405784c702e206740084775830a1c1607387048ee310942cb84f50ee215b40fa87668ee310941f5850f0ece18c4280876383ea15ba3a9c5a30f0616a4366421f8b42087c3c1468386f2198e15b824f05320c7231cc3390cdd18b6139826d05a9172609a866285ab0d54175424d85aa09322adc6870a56156a109c01b0425155e0e481c30aad148614c824e826b148409a829906fa093a290c5c9069618b409a852106720c940f2823b0c721dbc0f984050a4a147c27685f50f06107c1f185bc8c7304d414c8379049d04e609c875284270074109462d86aa1726290813505aa0a64127826d05d516f62cf85ab0b31154621f80ec8a4319bc09a4509863a0c7c15b802304e60b7a272c02505e510961f187710b410fd6272850e87bb05640de81b68423007410541358f02079409a84b3081e008c03282f504e60fd415b831d069610942cb81fd083e14c431383f30b2507f61f18592826b1ddc3b68135042207f4109868303fa079411d834b0ede165c3ba836285af00dc16f421f8b921422108c1350eda1e043bb82110426007409c8131088e0b5c10f43d5804612ca108c13503fb) (q (ReplayFast.packedGroup 6 0x8261bf8728840f00d433041d583aa0a6c14e846a83e3066c1bf87090c1907560cd81d503a609e2091c35d06be097c1e0801e8207117c23d404382b60f241e582b5024607c402185ac8177040c29240a1840e0824191801e800b001437c804f0d4e028405d426b831a05b2133c30104be0df43618259854a1cba11fc19f002108a61c285fe80ff07b40ab807e843f0bd416d40df81be0ff209ac1a10021037e1ff8385089102e6008800d031a037a034c301034600f401d813500d201b421f84e280d7068c03586f3013e02e20f9c05309b9060630b83ec81db110c0764135861e00f409a87430de20a641a34127880a16a43804099801a0ddc2f480990b2e127421b86df0a4a13b418286b1017a140204cc417002206341bb85e907de100c0068099093a15a4309815b0c0d026600881a1031a105c1808098802300341bb85e904b21034348823f024e00420a1c1c107a5049e2ba85970b2a1274292851f038613642fa846702860c5426c81eb0b060bd438b83050ce2059434f83df0d72188c0da81270931050e2c1858d0e2e0c141618164802308fc2c1869106ee096417a840d001a17a42ca85750b2e19c424e85250452136434f400d86ee003432a8301001a063434881cd06ee195400882e706ae1c140c0401186ee0c94006818d0d2207342f4801082570254173831e801b0ddc2f4800d03420ef42fc8691060215a409581430b7a147c2fa847b0b2d050e0e6832506960046008831e825700340d086910b29003619282730019041e29884b101810036006801d0daa0732006c5830ad2152c1bb83c50132165c38b864b0bf60f9c29d858d05ea0c1433882c3064e0cac05e800302b61414238839709a2003426a82b881bf02642fd830505ea192c2cb85690b06163405e83e70586056c229409986ee17a438b83c50aea165c2a5853b0ad2160c2ca83e703da07cc18a815b038604ac19880df096e130429881b70286140c3118099027d037e2b4815b07ce14ec2c184b1099a1b74083853501be01042ee857f017a0694001826704d60ae414f85b8825715a40ad83e70aea1274114821f0a4a0a84258853502560d420f9c3770bd216542c18717039a1634161849d0a4a136403181658b0602f40d282cc823f12c40bd4065870a17e2028c0650696174c020811f03e60c9428d8029051e1824028411f85621492032c30100ca00a416f83250ee6047a07ac30101ea0b7c0aac52105c103d607a834b0e2503d600c830107fe069c014859700cb15a41f385030a6212942ca80518ae215640e4816480330c041108271086210fc1bf83ff0bf2065c02880190682093c17080290042174c1a585710b2e094429884a50ab21bd42ba401986fe1ca4138843106020ffc02880090bf210fc11086c5056e0194149825504c2093c009871506c200640aa837101e90ac6258828f8ee60a3a128c25107ce15ac2b183ab0cf5095612a82ee8527093c00980da851f15642ba856903da1a3a13cc2d50029019603283390d7909c61bf86b084ab008416f8341049d08861c2843d0d6101462f586c3004201440328361054a0acc07785448403033c1cc848a839b0a8c2ca41a58afe0be429d407f839a01fa0a7c029098904fe10b8219027e0fd207bc0f901ee053c06d4047860e011c0d28005006a01a20e2c29d0689011e18381a5000a0e040fc8047003e097401081c483f3038c0a580f8838b0694002851304f609e405a829303a61d7400a403d807a068c187873b00d906ce161858e823f140c32e81f2821714c4081c62707d9036600e859681470efc2e4401d86aa007405181030366042c1aa801d023e0d6c00d80d8837f0dfc34c401d821600740df8439085e007a0dfc01d06aa18fc00f410b8b260d5408582b10dda06fc100842e837f042c1aa82b1084e07e40df82eb05ea17c402086ed043a08840f2811f004a008418f832502da0f8c19b83ea837f0984085411f82160074130873306aa042c1ac843503f1029e17d853a8147029c051811f0be106ce3a68726821700741aa83a2820f15a40f3817681d3042c1cb8658817b16bc2c1401d817a0d541e187250d9e081c101801d01b30a3c0378460817b164c06c8355037e11341df86ed03ca0b04216801d04e2176c14785f100de095412f81b307c60fac28785150a1a14643098495099e12b423285bd0afe15bc2bd83dd048e056c08386ff093e099c32880bd01d20712230c5950ad215d41c98460889b0d542af81bf86aa1afc0df41e78ad2079c2ba427185ea176c17641bf803a0d5406c85db0be20bb412f82f507d6143c318833a836716242b981c304e1041e0df8217020e06ca1e9c1bf08a909c62c382710b110f061c085a4876315641d8854a86771c742c143378ae2143c2868613095a05dc2b786870aa90c8e072873e823f047c1914205876e178208fc2a9051d036638880d8823b0a240ef873681e31b8420a40d986aa03641db810306aa03641db86ed040a148419b833b064a15dc21d84b30d1a10bc00f863d057e0f04103813107a60a3c2ed802302360474176873d0d6a03c417a811e885f0d54130875103f10f0619b836d04fe153206cc35501b20f041e183a3803e0a1603a828e81b30d541d1826105d6198c17a862b050a0c9406c833a87470d54081868d003e157c19c862e840b0d5418e82b706aa) (ReplayFast.packedGroup 6 0xeac021854b074a15d40c98177003601540bf4177832605dc0ff817d003d05de1a982610ea1010e2cb857f0ad2160c1f385b706660cc4298852f0a6614ec258861309fa010c18c8454801b0c0400683050612003c2cb817706020e4c1bb800d0612003c39881e0801f003c151417b837609aa0b7c3990d5105a62a085490a8e11e429b41538316128a073c0e70309052e3a786d6826f143425680c0826b057424f413182b6148a096c0930161047e1a781ef083d045e01682ae80cb0c1412f8293000e069c27d40518602016c03283cf00a104561508125025903e61828625000e0df412f8292800b0654183800481c3126c07040f7886210a2017c02f041d01fe1f3807e81eb142439640f185ee03c205cc135017100fe09e81f3007d03ce1c883a481e30b0c193824307a903be0d2858281cb04f42b44069801601a432f40db88620fe2062c04b0905022e01d84bc80df01bc180808a813f102406d8013054d022e1bf8025003a13ec1fc81a7013e11241dd83b90115027e27d81a7004a0dfc1fc801d013e0314045825d06ea03bc13d82bb0891022e045801e818b027c0718544813f01bc27d81970c9a0dfc00e80f4811b0c3c386406f8412003e00783cf00de00fc2b880250b2a16f414f8524807f0dfc0cb8153001211d4339811301b5003e0078025003a11242ca8367052a16f2007c37f034e023404f800f01f603cc004801f06ae025a007c1a700de0dfc06d800f007e054c00481f90e3e007a04fc08d034e01bc1bf802506a6098404b84e5001203ec1a480da811b069c037837f003a00940a5861d04461bac0a9808b0b2e00242ca8569003e0b1407b835305e6139406e8041063e0c942ad811f0a49022e1ab801b050901be00e8597011601bc322802109ba15a409a81a102a6095429881830b6d01be012801d026a0dfc34c8449011a1dbc0d081bb02d208ac10e863702a6165c004859501f2101c06e85250a3e12c423385690dd205ec0378510811b022c01281a10dee05bc04681e303e2054c004408b86fe1a6409a801d004a004c06a86f703a61122012c0250b82022c0ee809f01aa1bda045c08b013e0dfc062857101ca04c2062c09f01160094078805b0566164419e80c50b0615fc14d868a818b0dfc04b825f060a19bc1a98274813f022c00e805b05660314136408b81e2009419e85c1056600741c4843f0bfa045c30e808b0326067c1b382b8811708d4118809f011503c62a88137004a170407881dd0d3903c609e80f100b60acc00e8209022904de078801d0566016c0d481ab0332068c08ac0af0ee604542ce4025826e009409ec1990612169c1b6865a826f007415980250aa2016c0788591022b0cec1f784e90bea165c2b483e7038d03c618880c585660df40314025818a09440d0815305660314128864d03420dfc0128297003a03c40048575026e0c7c179802306e2045407c81bb027a0fbc02d827784aa1322128c297018a03c400e805b0b22165c1f787730257152c27b8574804b0acc02d8297018a00740788041004a0c8418f867905160d2c17482e70c9a09dc2cb82510a6213b425880c10b0615ac345856481e30634078872b004a0dfc09585f881e3007430f85e30eee193a062c29700b60acc00e80f10642031418e802504fe1774382869b04db16442cb85830afe091c136427f8696016c159801d0b2e177412882550a6103c614b80f104fe0aac15484e5063d03c614880f0852f0acc00e8389087e18742098653000e17f42e682970642009415a86af0573165c0bbc0af07b60f9c0bb42b583260dbc2f7429b853613ca159c33905660b6428d42b386721b12093c247024d0ac63878596840316d41008524824f0e6409342af85461794340429d89c2152a14ac52504ab13b419d422783c208861c7859082631ca402d819702a6002407c85c702621c9a108c0b70862165a02dc37700b5076e2a482c30a8d06ce177825500420b820bbc5550a86159c29c84e10ac904ce1618582811f160c2a5857f0a7613842ac405b887a04cc047864700b6104c0ed8745044d04ce21e808f00b6104c3698133061606ca099c211011e191c21e805b08261b9c36a83f905ea1d142b88085073e0884099862902ee0a5418b858c82ef10f402d8745011e191c20981db0dce1b541f78211073e021411081330ad20f6c2b886d3053a14440bb429f894a1cb214ec3ef096214c420f422186420c7c155827e8423023c323843d00b6104c0ed86e70daa08443a282210b2e15a41f3857107c20a6e255872c8367106c171405b811e0e841a185c1064a10f41fd83f905ea016c0d981970ae21b541828597052b15a41f3858d0b0602f41618452815310a405484268367023c21e81b30bde016c113c38d03c315642a5867d0ae906ce02d843d07f2023c1d083430b820e340d983050daa15c42b481e10b1a15fc282858283c30f6c1f3853e83670c241fc405b887a023c1d0834300b504ce0d9858a822b06840b6408f887a103c208808f07f204cc00a8115060a0a9a099c43d07f6023c0098683052a089c09986db03c1071620981c508210a4e12c82ea851f10c432f405b8db61b5405c40338066016a09bc35306ae0b9409b85a5003d09e6320842b0e820aba139c15707ce11ba05bc3870c15021e04380b684e311ec2b440a7814e164a08dc11b01ad)))) (q (q (ReplayFast.packedGroup 6 0xb42c883990afe0b24036858d003a003c2ac80ef067613a42e184c30bea149c014801b02f6101a036c02d05920b0c194833b09b60592016c089001e08fc2ac400f80120b24077853b011215fc0b0800f00ee165c0368509039203dc24284af005a15a401f86ab0a9500b60b08509005a08541f383d90a6a03040fa86050942037423382290dd2152c333807900e602c4246849080db0224036800e80ef0224007801d0b1a01b61618090801f05842c88077001e16440b0853b0afe165c036850901ee12bc29780170ad200fc14e401783ea14d41f381f70b75003e29d802d05920f6c1ef82c30b1a00742cb80170392003c3244091801214ec2bf809f05390226164857501121564048853b01de1714050859701ea046425483db08c602ce05e82d08143007423c858c81230224048859100c2165c18480e5011215642ba83e705950226050801d0b1a0224030859081430b2405e85750806165c05c80fb0b22123c2a540918aea0b242ac80bd0ef10226044857506520b0c2bf81a30d960e6417a840507fe14a41bf8465027a152c38c856880db0c54164806d0aea02442ac80a10a7603bc08b40a1812215642018417078a01b4224857506520b0c2bf82010d96152c17a84de8123100c20b83c500da112432f808986520b0c2bf82c901de1b2a036c32905860b24044852509b2059404880890a4a1364276819f06520b0c2bf82c9017a1b2c1cc82d305ea0dac014864d0c6a030c0058173045a01b2048c3290afe156404881270412152a048c32905860b2407785c5059e1364292850681130ca42954077859203bc00e858d05860b2415185c5059e1364292852a80e30554050406784be10dc3a3872104ce108c1e0800680c310dc1bb83b70c7601842e7849706be0b940a54061886e186a000c00101c1017e20886e50389017603881b68087010c286404d861a0b72023c13707d900e6044816701fa00e40dd81cd0302165201cc19d02d600e4009804701ad00e607e830700ba00e412f8091009a02cc1b081770549013612f830705de024407e805d00720c1c023819d009a0d84152805f02e6035c0ce81730226084c1174039833a0244285835f040600e405a8015029208c421d806105d201dc01a802680c30c1c177806104b100e62858203008e06741178149002a00e406b817280bb15a40ce8067016a00540be8169016a00540ce850b0292080c118842307da1434256825f0292067418383e300ba0bbc0888041027603740bc417d816603f40b38307033a0f8c1f483ed0a1a17d41bc8597088a05a41a58361083e096c0f2805d022608c20b4c25f02d1017602e817280cf0c1c0ce806681fb0c1c07e85b080cf00d40258066808b0f8c0ad85b708f607d40fd82a1008905de03082ee80bb01741774169860e0bc402e816c81fb0d2c2b4825f003a165c18382ef008203f20b3c19d040d057e0c78053012905561be806582ce01920a7c15d08ad05060c484dd004205b2097c37f0c21048e1c784928243075c3b441078726036207dc0b9089206fa04fc1a7088605441c286db013e03ea07ec10708f503de30981c90d25038e1bd83d081b708dc24f40d981761012066c15f08dd02ae28c84650c4e050409081e9075e03f409740a188920d9a034c10900d1025e05081970dd5022e2c881830116025c055819f034e03343588439087e168c2b084e70aa5033604b80ab0352022c03281a7033e16440c183a901b203bc2cb80db0b2a03340b440ab8116025c36384ba812f022c04b861107f612ec00e8431039a1dbc0a7808b012e18441ff83050675025e25d80f7003a038c1d4876f02aa02ac19d8123012d02ae07b84bb003a038c055876f02aa0ec42c84155839a053a055c4bb01ee007407181cd0ede02ac0a7c5c30a4e1cd2055c0e3015603e419d40e381ee12ec055808b0752038c1ba825f025200a401b85950ede04ce0ac855882530c040aa851a81c70c041b882eb0b42142c28d82e101c60a640038267049d03de04583a90976036e06d84310d9e03dc05486410db102ae04583090156036c25d40ab8aea16540d5813d0b220e442b481290a95022e1be857f01160ea425d86cf0a161a242ba808b097610c40a7817706da00941bf837d0b1a02ac01484c50d760fdc32281b3037616442a58569067613cc23284b48157022c1d484bb0d9e142c344817706fe0df40be84c5006e164409984310cbe03bc055417d81160ea425d80f7086205dc1b6837f0cbe0df40f2802507ee05f40d986bb01de19140dd82770b22051c1e381db0986151a0bec3f700421aca0bbc08b075212ec367850b0d120dfc113414f875212ec04584310d9e172428540ab8a9615d42c180bd071e129c228814f0ab1022e045818301b1022e04584bb075202aa066c4e70ab102ae21c80ab0cda142a055c439084d022e1bf8591011616542a5857504021562045c76f06fa0dfc00583ad075e16542bf8575011614ec01e81cd017a16aa045c37f0a9616340b080ab06520cbc196816f0006149429384ed090e13f437d836301160f32055c003028e16ac3668245048e1494293852909da121c27e84650df60f340e8808b819a099422c8455090216b40558032807b068c187803d0115015601b824c808717d400dc5690b2e12ec2db400d86020c2418285970546003c00685910722) (q (ReplayFast.packedGroup 6 0xe7c10681dd004e040401b82e3009201f403a8069000e017c3a7814d0b7d009e04282de8027013c01280868017018c01383e50096004c0058342802700ec026841500260e9a025c02706e600dc01383e500c602c420a82e30496028c1d3402780c6009c02585ea804f018c01b808d00ca0d0c17f80a300a6179c176802704b60294044407d80fa1bf4035408d8132018a042c08d010a0b6a031c0a10682018c127874280c7018c1b980a68163028c1a14063801a02c402b81530b2e15a403183ec81630284012800d0686029c0d783f3020a019401b817101861464232850d0bea143c318802507c6165c2ba853b0a9617cc08f865903d61ae41438623027e070436840a781420d0c01b80a2810f0f8c2cb83f30a1a17d425d8569010e1072051c0a302e1026e2cb809b0ae9028e06a80068143105420d846a813f14342fa809d8aea0f8c25d86b881370fbc012856902b60fb408185f70a46143c1a7834d06360ed424a81b908ee03fc35b404d80760132005c00b0bd5026617f82d6801700dc005404d84960132033c51d0b21018615b82e2802b019c030801480bf017c02d801e812f104420780610bf9025601a80530079023e22085de811b008c03e40858dfa008c03540498dfa0a3415b82ad00d60a2413780850ba900d60c58049012a00d2045c3e30c41004e009811c81130c541b0407d8642163203ac31d0b1901ae18f858c80d301d42c64067867e1632032c3390b19018619e858c80bf0d5c2c6405b86a6163202ac7730a0501460c3817e807f065401f404f868201f201fc04f0129001e00381d8807b001c189402d800e029a015c007084900a600381fc804b001c27a401d800e15e200dc0070ad90066003855c8023001c29e400d800e164a002c007014e0014181400b800e05b40b880d50096014c0d84007800e00640058301033e1934263400b801a001c2a8800a801b00640038583001a1654012858d0586004413181d701de067c3164019803200441318007003a006c2c08551015e0f6c047401b8036165200ec00700361a542ca401b8112006600383010036165400c85ed0ad21a54158401b8022098c0948393005204ca00bc6310c661174068802b019100462bf8065000d003e00e858c801702242ca4007802e001c2ac854b0aea006c2c8800b0b2e03ac20084c08017004400b800b00ae001c1b981ac800f00b42cb800b00ae005c003800f007e006c045803c807f00dc094403d8016015c00b8007005a165c007801b0b22152c2ba821b067500b6008818d0ad20f9c0f3801b0b22005c095401b8aea005c02d8595001a160c030859703d60044005854b00ae006c2848559035a03dc297802d08420d2c02985d2805b10040f5805b0b2a070c25b8525036a0e2c2d9401b80b602642ca40118aea006c2cb81eb002e152c00885090ab206f40678163028e164402d83770b2a184404440118aea006c2cb81eb002e152c0088591012e00442c8800b00ae03e400d8597002e152c2ba802d017a123a016c01700a9006e2ba80170a9600b430784370862006c2ca402d802e152c2ba8583001a165402d8591028e160c006859508620ff4182805b003a09e419d805f03ca13cc0dd86e28037164404580f2802f005c016803d0b0600342ca801b058600942c6401b805a165c00b803d0b0600342ca803f0ad20f9c0ad805b093e14bc00d403d80320c0406f402d802e00b400b8595001a04bc2c1402d88621c2a00bc00b00ae068401685950032160c07a85c50952118c00b8417003a163410882c301de02ca00bc00b00ae06840168595003203d42508467095a17d402d85910aea15640de8509032e15a42cb847b002e09cc18d86e8805b065c0068583060200b41c286df00a2165a016c00d0b060c040d0855901ee065c2b4800b00ae15d42c88399005a05642cb80290252019c05b400b8016082429d400b80d200f402d85910aea152c29d8109001602342cb81eb00d6025e2b483e709ed023601e828f0a7501a629d813d03ce152c01e805b0b2215d42ac81bd0a12051c334403d8a7615d42ca800d0b0602342a5803d097e01a42ac80970ad2066432184e70b21025e2a5800d0b060c3c38c859106ee1b7c158408d8a761654006808d0b0500f629d800d0b060c3c2ba861301ee15640d1803d07fe002c1c1816f0b21024637d80c70d6d0226006858280cb0d9c1be844300c9021e0f6857480ff0f8c03cc10b0d45011e04d804680ef061c0ff822f010e02740bf40738e0605740ba40718866028c28586010b961c8a018c2d1010200c2037c25f05e501b612f820480c7143425685f5008900d601a84c4805b055c0f68606801f0df41b3830504be10dc149400d801a0df401682c90546003c2c88399001a100c1b3807108721ab420285750116149c27e86a10a96025c06281a10b8a09a2016c00f001a100c00e8070801f00341648383060a1ab4007874904be094a007c00d07060c1436f82c9001e02e42ac400f801a0e0c18286df0b2e1d2c2ba85690592058403f85c50622018a006c00d011203b41c9800d06120224164833b0b86149c0078597003a18e415185590392102a007c2c9067613a42fa800d082e04f400d400d805a01b42c682c9001e01bc2a583db003a165c2c880ef0a7615fc05e833b0b560e6c278800d0696134411282ea801f) (ReplayFast.packedGroup 5 0x19c091850f01b60a0c00b400b82060d2c00d400780860fb2002c02105bd0006006800506e615a400080070aea0c0c01683e307da143425686970082120a003c00506e6001400780070586004a003c0010b05001600685970aea01fc00580010aea0f8c00284f90b060b0c2ba834f069a0f8c1e28419076a064422d847708fa134c26580070ad200440ab844e800f160c2ba8007005a1c1c18140118b060fb416183e30a1e145428b85190c62135c24f8135099e11940a7824104fa08e412b82f701e21bfc0188081002213bc069401d807e02ba00dc50d0bea12b406080450082015c01e4011872e17641b2400b8002160c2ba83e3002215641f6850f0a1a18cc24a85f50016006c35c4011869602542b485f707660ed40238350800b00342cb8001000a00442988627088e1a94062853a802302742cb400587c6161433f85730022112c0f5853109ee189c2a3800507d5001e16183eb0a1a17d41f1811f0a1e135c00383e307d6143406685f50c46174428c84650a1e18c41da819108ee16b422b81430482085c0408363021a11a200dc1bd005d00661618130802319fc2fb8566800f0b0c124839480030034003801106e60004003801106e615c42ac84330c360edc33b86410152082c0dd86e10c7a01b412782bf07e219d409c40018ab2003c00c82c707c600041f640198ae20f8c22740018a1e18cc28684ad0aea1b742c884b9037a02ac05f80008023165c00680110196042c3aa80548023165c0068011000e00641f185090aea156400581bd07da143c24a81b7063614b2008c00d00ca008c00883e300be0d2c032802705ea0b9c1f5850d0bea107c0f280e680330f8c03c85748023001c0328023069600ac2b883ef0076007400c801b037a1a8c02c853100221294377807a80770194011834b021609c2011c06b00ea008c030400b809215d2003c00b03be0d043ad8006802704c42b44007800e0dcc00581df009e15d40058013004a00340ef83f3050206ec01d804983d6165a01dc50d0a3217d423282170432165c01283e3023e107c2e8853b022a02b407484688027001c00980250016077c1a0800d009215f401d808b069600dc03080748093002c0038013001a00941f981bb009600ee0f281df00760e7c1a080370eb20b8c02f804900e9012e28685190bea119410b82190b2e0f8c20f85d10c46024c092835080770d040134013804a00342cb809f07e5001e00383e50016077c006804f001e0a040dd81e70aea00941f9851908ca1434256850f092a18c41f182170b2205142bf856900ce088411e807302b60172003c00b03be013c006809b001a002c0ef83410026))) (q (q (ReplayFast.packedGroup 4 0x184c003818702be0e4c00c872b00de016c0284005800e0bfc01b800500120e4c17082990a4a08ec2eb84ed01860da2010c035000d007e1f686150d2500761f6850f0c2616f200dc161000d006620283290b05001e003800c802b0edc21d80e2800f001c1f6400985fe17ac3668021064a0b7a002c5eb05fe0012001c3e305fa000c004401181060d940e7810f0669002628b84890a1a17d422a846d092211fc0968032800f143c2ac80f700031654014800d0012000430c80068013003400080090022005c00380150ad200642c14017805a00e418140118022006a004c017003a000409080090236023a00ec01700e2006e0578009802e0024000844103ae11cc30140098002005c30c801706f600040a884410012031412f82bd0bfa006c3a783d707820aec00f401b8cca08cc01e40098b06003400b8303000205441bd80090036005600084410029006e2ac85690586006a00ac0970742191c00a866a8037055c2914009831e00fc0048672802f0034003c00700231a5400040078b22000400881d7000e005c0a9812101861c1c18184ea802f001c00b80010022048438d81d701ae044c03b826100360bd42d0401b800e00440008121018613aa00bc007000200440eb81408023004400383e3003900461f1853b097608842ac850907da) (ReplayFast.packedGroup 3 0xcbc19686310c26101c0e581bb08da002c003800f0eb615a4012854b012204c2008c00703aa0052001c01d000a000c083839300120e4c1f6850f0c26101c318857f0d0a0042004c3030011000e00c8017042a0e4c1f680d9000e0c94164875b0a1e184c00280028033001c0cd839307da143c309840703761b0200bc0bb05920e4c366840707260fb428786310021002e003876901861bea001c01b065e0cb42a5853b0b2e15fc1ce8002800b00740028373002e001c01c802d0016003a00bc393000e0bfc16b832501b1002e1c9800987d6185400c4005800e0014004801707d6165c00585688013008401683eb0a1e)) (q (ReplayFast.packedGroup 1 0x7c1f680d90376020c2878325065a18c4309859100ce152c005831904760d94236821f018e1adc0094007800a000c008800f07260fb406c850f064a) (ReplayFast.packedGroup 0 0x68001003a001c001800f000a0e4c00440078032001c001800f0726)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2450056 : (runProg 5 (evenMask 217) (s2450056,get4 s2450056 0) p2450056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h29 h48 h52 h58 h64 h107 h112 h113 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u49 := (R u113 Z2488 113)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u114 := (R u121 (R u115 (R u113 Z2516 113) 115) 121)
  have u117 := (R u121 (R u115 (R u113 Z2525 113) 115) 121)
  have u97 := (R u121 (R u115 (R u113 Z2528 113) 115) 121)
  have u81 := (R u121 (R u115 (R u113 Z2529 113) 115) 121)
  have u50 := (R (R (R Z4140 u48 48) u112 112) u114 114)
  have u53 := (R (R (R Z4142 u48 48) u112 112) u117 117)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z368 73)
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s2450056 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z1567,(R Z3103 u123 123),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,⟨(R u6 Z651 6),Z1905,Z3417,(R u6 Z651 6)⟩,⟨(R (R (R (R Z1055 u69 69) u81 81) u93 93) u117 117),(R u107 Z2252 107),Z3833,(R (R (R (R Z1055 u69 69) u81 81) u93 93) u117 117)⟩,⟨(R (R Z1372 u89 89) u123 123),(R u115 Z2683 115),Z4112,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z396 65) 73),Z1620,(R (R Z3235 u61 61) u64 64),(R u73 (R u65 Z396 65) 73)⟩,⟨(R u71 Z721 71),(R u7 Z1978 7),Z3563,(R u71 Z721 71)⟩,⟨(R u7 Z1116 7),(R (R Z2327 u105 105) u125 125),Z3874,(R u7 Z1116 7)⟩,⟨Z1416,Z2794,Z4166,Z1416⟩⟩,⟨⟨Z474,(R u50 Z1701 50),Z3305,Z474⟩,⟨(R Z814 u49 49),(R (R Z2061 u72 72) u112 112),Z3616,(R Z814 u49 49)⟩,⟨Z1172,Z2372,Z4032,Z1172⟩,⟨(R u29 Z1484 29),(R u115 Z2849 115),(R u29 Z1484 29),(R u29 Z1484 29)⟩⟩,⟨⟨Z558,(R u115 (R u107 Z1789 107) 115),Z3335,Z558⟩,⟨(R (R Z921 u3 3) u51 51),(R (R Z2167 u105 105) u122 122),Z3749,(R (R Z921 u3 3) u51 51)⟩,⟨Z1269,(R Z2432 u112 112),Z4062,Z1269⟩,⟨(R Z1528 u93 93),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u61 61),(R Z1528 u93 93),(R Z1528 u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1579,(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z673 70),(R u6 Z1925 6),Z3437,(R u70 Z673 70)⟩,⟨(R u6 Z1067 6),(R u107 Z2259 107),Z3841,(R u6 Z1067 6)⟩,⟨Z1403,(R Z2699 u114 114),Z4121,Z1403⟩⟩,⟨⟨Z421,Z1626,(R (R Z3259 u123 123) u125 125),Z421⟩,⟨(R u71 Z732 71),(R u71 Z1997 71),Z3569,(R u71 Z732 71)⟩,⟨(R u7 Z1127 7),Z2335,Z3879,(R u7 Z1127 7)⟩,⟨Z1420,Z2806,Z1420,Z1420⟩⟩,⟨⟨(R u73 Z503 73),(R u50 Z1710 50),(R Z3314 u112 112),(R u73 Z503 73)⟩,⟨(R u50 Z854 50),Z2117,Z3645,(R u50 Z854 50)⟩,⟨Z1191,(R Z2381 u112 112),Z4039,Z1191⟩,⟨(R u29 Z1488 29),(R (R Z2880 u52 52) u64 64),(R u29 Z1488 29),(R u29 Z1488 29)⟩⟩,⟨⟨Z577,(R Z1824 u52 52),Z3372,Z577⟩,⟨Z954,(R u107 Z2214 107),Z3775,Z954⟩,⟨Z1312,(R (R u50 (R Z2566 u49 49) 50) u58 58),(R (R Z4069 u48 48) u112 112),Z1312⟩,⟨(R u29 Z1536 29),Z3052,(R u29 Z1536 29),(R u29 Z1536 29)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1584 u93 93),(R (R Z3206 u122 122) u125 125),(R u70 Z278 70)⟩,⟨(R u7 Z688 7),(R u70 Z1941 70),Z3470,(R u7 Z688 7)⟩,⟨(R u70 Z1089 70),Z2269,Z3860,(R u70 Z1089 70)⟩,⟨Z1407,(R u53 Z2755 53),(R (R Z4143 u48 48) u112 112),Z1407⟩⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z1635,Z3291,(R (R Z442 u2 2) u9 9)⟩,⟨(R (R Z763 u8 8) u48 48),(R u71 Z2003 71),Z3575,(R (R Z763 u8 8) u48 48)⟩,⟨(R u71 Z1144 71),Z2346,Z3883,(R u71 Z1144 71)⟩,⟨Z1426,Z2815,Z1426,Z1426⟩⟩,⟨⟨(R u107 (R u73 Z513 73) 107),(R (R (R Z1743 u66 66) u97 97) u114 114),Z3318,(R u107 (R u73 Z513 73) 107)⟩,⟨(R u50 Z863 50),(R Z2141 u58 58),Z3658,(R u50 Z863 50)⟩,⟨Z1207,(R (R Z2404 u43 43) u48 48),Z4046,Z1207⟩,⟨Z1497,Z2907,Z1497,Z1497⟩⟩,⟨⟨(R u29 Z590 29),Z1837,Z3380,(R u29 Z590 29)⟩,⟨Z998,(R (R u107 Z2221 107) u123 123),Z3782,Z998⟩,⟨(R (R Z1320 u89 89) u122 122),(R u115 (R u113 Z2636 113) 115),Z4076,(R (R Z1320 u89 89) u122 122)⟩,⟨(R u29 Z1545 29),(R (R (R Z3076 u28 28) u52 52) u58 58),(R u29 Z1545 29),(R u29 Z1545 29)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z1610 u28 28) u64 64),Z3231,(R u71 Z311 71)⟩,⟨(R u7 Z701 7),(R u70 Z1949 70),Z3491,(R u7 Z701 7)⟩,⟨(R u70 Z1100 70),Z2280,Z3864,(R u70 Z1100 70)⟩,⟨Z1411,(R u50 Z2764 50),Z4162,Z1411⟩⟩,⟨⟨Z459,(R Z1661 u49 49),Z3297,Z459⟩,⟨(R (R Z789 u72 72) u112 112),(R (R Z2035 u8 8) u48 48),Z3596,(R (R Z789 u72 72) u112 112)⟩,⟨(R u71 Z1156 71),Z2361,Z4017,(R u71 Z1156 71)⟩,⟨(R (R u29 Z1454 29) u61 61),(R u115 Z2838 115),(R (R u29 Z1454 29) u61 61),(R (R u29 Z1454 29) u61 61)⟩⟩,⟨⟨Z528,(R (R (R Z1772 u3 3) u43 43) u51 51),Z3325,Z528⟩,⟨(R (R (R Z895 u66 66) u81 81) u114 114),Z2161,Z3710,(R (R (R Z895 u66 66) u81 81) u114 114)⟩,⟨(R u57 (R u29 Z1223 29) 57),Z2422,(R (R Z4055 u48 48) u112 112),(R u57 (R u29 Z1223 29) 57)⟩,⟨Z1522,Z2911,Z1522,Z1522⟩⟩,⟨⟨(R u6 Z635 6),Z1849,Z3386,(R u6 Z635 6)⟩,⟨Z1002,Z2238,Z3827,Z1002⟩,⟨(R Z1346 u28 28),(R u115 Z2679 115),Z4099,(R Z1346 u28 28)⟩,⟨(R u29 Z1550 29),(R (R Z3099 u122 122) u123 123),(R u29 Z1550 29),(R u29 Z1550 29)⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z1569,Z3158,Z161⟩,⟨(R u6 Z653 6),(R u6 Z1918 6),Z3425,(R u6 Z653 6)⟩,⟨(R (R (R (R Z1056 u69 69) u81 81) u93 93) u117 117),(R u107 Z2253 107),Z3835,(R (R (R (R Z1056 u69 69) u81 81) u93 93) u117 117)⟩,⟨(R Z1373 u123 123),Z2690,(R (R Z4115 u48 48) u112 112),(R Z1373 u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z399 65) 73),Z1622,Z3245,(R u73 (R u65 Z399 65) 73)⟩,⟨(R u71 Z726 71),(R u71 Z1988 71),Z3564,(R u71 Z726 71)⟩,⟨(R u7 Z1118 7),(R (R Z2328 u105 105) u125 125),Z3875,(R u7 Z1118 7)⟩,⟨Z1417,(R (R Z2800 u114 114) u117 117),Z4167,Z1417⟩⟩,⟨⟨Z480,Z1704,Z3308,Z480⟩,⟨Z845,(R u57 Z2070 57),Z3619,Z845⟩,⟨Z1174,Z2374,Z4033,Z1174⟩,⟨(R u29 Z1485 29),(R u115 Z2850 115),(R u29 Z1485 29),(R u29 Z1485 29)⟩⟩,⟨⟨Z561,Z1799,Z3337,Z561⟩,⟨(R u115 Z931 115),(R (R Z2168 u105 105) u122 122),Z3756,(R u115 Z931 115)⟩,⟨(R (R Z1291 u28 28) u58 58),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z4064,(R (R Z1291 u28 28) u58 58)⟩,⟨(R Z1531 u93 93),(R u57 Z3000 57),(R Z1531 u93 93),(R Z1531 u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z1581 u93 93),(R (R Z3183 u58 58) u61 61),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z674 70),(R u70 Z1935 70),Z3441,(R u70 Z674 70)⟩,⟨(R u6 Z1069 6),Z2263,Z3854,(R u6 Z1069 6)⟩,⟨Z1404,(R u53 Z2704 53),Z4122,Z1404⟩⟩,⟨⟨Z433,Z1628,(R (R Z3260 u123 123) u125 125),Z433⟩,⟨Z745,(R u71 Z1999 71),Z3570,Z745⟩,⟨(R u7 Z1129 7),Z2336,Z3880,(R u7 Z1129 7)⟩,⟨Z1421,(R u53 Z2808 53),Z1421,Z1421⟩⟩,⟨⟨(R u107 (R u73 Z504 73) 107),Z1730,(R Z3315 u112 112),(R u107 (R u73 Z504 73) 107)⟩,⟨Z856,Z2124,Z3651,Z856⟩,⟨Z1194,Z2382,(R (R Z4040 u48 48) u112 112),Z1194⟩,⟨(R u29 Z1490 29),(R (R Z2881 u52 52) u64 64),(R u29 Z1490 29),(R u29 Z1490 29)⟩⟩,⟨⟨Z578,(R Z1825 u52 52),Z3373,Z578⟩,⟨(R (R Z973 u28 28) u52 52),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3776,(R (R Z973 u28 28) u52 52)⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R (R u50 Z2567 50) u52 52) u58 58),Z4073,(R (R Z1317 u89 89) u122 122)⟩,⟨(R u29 Z1538 29),(R (R (R Z3073 u52 52) u58 58) u64 64),(R u29 Z1538 29),(R u29 Z1538 29)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1586 u93 93),(R (R Z3207 u122 122) u125 125),(R u70 Z279 70)⟩,⟨(R u7 Z694 7),(R u70 Z1944 70),Z3472,(R u7 Z694 7)⟩,⟨(R u70 Z1095 70),(R Z2275 u112 112),Z3861,(R u70 Z1095 70)⟩,⟨Z1408,(R u53 (R u50 Z2758 50) 53),(R (R Z4144 u48 48) u112 112),Z1408⟩⟩,⟨⟨(R (R Z446 u2 2) u9 9),Z1637,Z3292,(R (R Z446 u2 2) u9 9)⟩,⟨Z771,(R u71 Z2004 71),Z3589,Z771⟩,⟨(R u71 Z1146 71),Z2348,Z3884,(R u71 Z1146 71)⟩,⟨(R u29 Z1449 29),(R u53 Z2820 53),(R u29 Z1449 29),(R u29 Z1449 29)⟩⟩,⟨⟨(R u107 (R u73 Z516 73) 107),(R (R (R Z1744 u66 66) u97 97) u114 114),Z3319,(R u107 (R u73 Z516 73) 107)⟩,⟨(R Z866 u2 2),(R Z2142 u58 58),Z3689,(R Z866 u2 2)⟩,⟨(R Z1210 u72 72),(R u107 Z2419 107),Z4047,(R Z1210 u72 72)⟩,⟨Z1518,Z2908,Z1518,Z1518⟩⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z1839,Z3382,(R (R Z602 u5 5) u9 9)⟩,⟨Z999,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3783,Z999⟩,⟨(R Z1321 u122 122),(R u115 Z2639 115),Z4091,(R Z1321 u122 122)⟩,⟨(R u29 Z1546 29),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),(R u29 Z1546 29),(R u29 Z1546 29)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z1613 u28 28) u64 64),(R (R Z3232 u61 61) u64 64),(R u71 Z312 71)⟩,⟨(R u7 Z704 7),(R u70 Z1950 70),Z3505,(R u7 Z704 7)⟩,⟨(R u70 Z1102 70),Z2289,Z3866,(R u70 Z1102 70)⟩,⟨Z1412,Z2768,Z4163,Z1412⟩⟩,⟨⟨Z463,Z1693,Z3299,Z463⟩,⟨(R (R Z790 u72 72) u112 112),Z2043,Z3613,(R (R Z790 u72 72) u112 112)⟩,⟨Z1158,Z2362,(R (R Z4024 u48 48) u112 112),Z1158⟩,⟨Z1481,(R u115 Z2839 115),Z1481,Z1481⟩⟩,⟨⟨(R Z553 u28 28),(R u107 Z1777 107),Z3328,(R Z553 u28 28)⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),(R (R Z2164 u105 105) u122 122),Z3712,(R (R (R Z896 u66 66) u81 81) u114 114)⟩,⟨(R u57 (R u29 Z1229 29) 57),Z2424,Z4059,(R u57 (R u29 Z1229 29) 57)⟩,⟨Z1523,(R u57 Z2921 57),Z1523,Z1523⟩⟩,⟨⟨(R u6 Z638 6),Z1850,Z3390,(R u6 Z638 6)⟩,⟨Z1003,Z2239,Z3828,Z1003⟩,⟨Z1348,(R u115 Z2680 115),Z4100,Z1348⟩,⟨Z1553,(R (R Z3100 u122 122) u123 123),Z1553,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z1570,(R (R (R Z3179 u58 58) u61 61) u64 64),Z187⟩,⟨(R u70 Z667 70),(R u6 Z1923 6),Z3433,(R u70 Z667 70)⟩,⟨Z1057,(R u107 Z2257 107),Z3839,Z1057⟩,⟨(R (R Z1374 u89 89) u123 123),Z2691,Z4119,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z405 65) 73),Z1623,Z3247,(R u73 (R u65 Z405 65) 73)⟩,⟨(R u71 Z727 71),(R u71 Z1993 71),Z3566,(R u71 Z727 71)⟩,⟨(R u7 Z1120 7),Z2329,Z3876,(R u7 Z1120 7)⟩,⟨Z1418,(R (R Z2801 u114 114) u117 117),Z1418,Z1418⟩⟩,⟨⟨(R (R (R Z496 u3 3) u9 9) u43 43),(R u50 Z1705 50),(R Z3311 u112 112),(R (R (R Z496 u3 3) u9 9) u43 43)⟩,⟨Z847,(R u57 Z2072 57),Z3620,Z847⟩,⟨Z1178,(R Z2377 u112 112),Z4035,Z1178⟩,⟨(R u29 Z1486 29),Z2859,(R u29 Z1486 29),(R u29 Z1486 29)⟩⟩,⟨⟨Z574,Z1810,Z3339,Z574⟩,⟨(R u115 Z933 115),(R u107 Z2201 107),Z3757,(R u115 Z933 115)⟩,⟨(R (R Z1292 u28 28) u58 58),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z4065,(R (R Z1292 u28 28) u58 58)⟩,⟨Z1534,(R u57 Z3003 57),Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1582 u93 93),(R (R Z3184 u58 58) u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z676 70),(R u70 Z1938 70),Z3443,(R u70 Z676 70)⟩,⟨(R u6 Z1073 6),Z2264,Z3858,(R u6 Z1073 6)⟩,⟨Z1405,Z2753,(R (R Z4132 u48 48) u112 112),Z1405⟩⟩,⟨⟨Z437,Z1629,(R Z3262 u123 123),Z437⟩,⟨Z751,(R u71 Z2000 71),Z3572,Z751⟩,⟨(R u7 Z1130 7),Z2337,Z3881,(R u7 Z1130 7)⟩,⟨Z1422,(R u53 Z2809 53),Z1422,Z1422⟩⟩,⟨⟨(R u107 Z507 107),(R (R Z1741 u66 66) u97 97),(R Z3316 u112 112),(R u107 Z507 107)⟩,⟨(R u50 Z858 50),(R Z2138 u58 58),Z3654,(R u50 Z858 50)⟩,⟨Z1196,Z2396,Z4044,Z1196⟩,⟨Z1494,(R (R Z2885 u52 52) u64 64),Z1494,Z1494⟩⟩,⟨⟨Z579,Z1828,Z3375,Z579⟩,⟨(R (R Z977 u28 28) u52 52),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3778,(R (R Z977 u28 28) u52 52)⟩,⟨(R (R Z1318 u89 89) u122 122),(R u115 (R u113 Z2623 113) 115),Z4074,(R (R Z1318 u89 89) u122 122)⟩,⟨Z1541,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1587,(R (R Z3209 u122 122) u125 125),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z695 7),(R u70 Z1946 70),Z3479,(R u7 Z695 7)⟩,⟨(R u70 Z1097 70),Z2276,Z3862,(R u70 Z1097 70)⟩,⟨Z1409,(R u53 (R u50 Z2759 50) 53),(R (R Z4145 u48 48) u112 112),Z1409⟩⟩,⟨⟨(R u73 Z450 73),Z1639,Z3294,(R u73 Z450 73)⟩,⟨Z777,Z2017,Z3591,Z777⟩,⟨(R u71 Z1153 71),(R Z2351 u48 48),Z3886,(R u71 Z1153 71)⟩,⟨(R (R u29 Z1450 29) u61 61),(R u53 Z2821 53),(R (R u29 Z1450 29) u61 61),(R (R u29 Z1450 29) u61 61)⟩⟩,⟨⟨(R u107 Z519 107),Z1746,Z3320,(R u107 Z519 107)⟩,⟨Z882,Z2154,Z3696,Z882⟩,⟨(R Z1213 u72 72),(R u107 Z2420 107),Z4048,(R Z1213 u72 72)⟩,⟨Z1519,Z2909,Z1519,Z1519⟩⟩,⟨⟨(R u73 Z619 73),Z1846,Z3384,(R u73 Z619 73)⟩,⟨Z1000,Z2223,Z3823,Z1000⟩,⟨(R Z1344 u28 28),(R (R u115 Z2645 115) u123 123),(R (R Z4094 u48 48) u112 112),(R Z1344 u28 28)⟩,⟨(R u29 Z1547 29),Z3095,(R u29 Z1547 29),(R u29 Z1547 29)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1617,(R (R Z3233 u61 61) u64 64),(R u71 Z313 71)⟩,⟨(R u71 Z717 71),(R u70 Z1951 70),Z3512,(R u71 Z717 71)⟩,⟨(R u70 Z1103 70),(R (R Z2323 u105 105) u125 125),Z3868,(R u70 Z1103 70)⟩,⟨Z1413,(R u50 Z2771 50),Z4164,Z1413⟩⟩,⟨⟨Z466,(R u50 Z1696 50),Z3301,Z466⟩,⟨(R u1 Z795 1),Z2049,Z3614,(R u1 Z795 1)⟩,⟨Z1163,Z2363,Z4029,Z1163⟩,⟨(R u29 Z1482 29),Z2840,(R u29 Z1482 29),(R u29 Z1482 29)⟩⟩,⟨⟨Z554,(R u115 Z1778 115),Z3331,Z554⟩,⟨Z898,(R Z2165 u105 105),Z3713,Z898⟩,⟨(R u57 Z1231 57),(R u107 Z2425 107),Z4060,(R u57 Z1231 57)⟩,⟨Z1525,(R u57 Z2922 57),Z1525,Z1525⟩⟩,⟨⟨(R u6 Z642 6),(R u53 Z1869 53),Z3412,(R u6 Z642 6)⟩,⟨(R u53 (R u29 Z1019 29) 53),Z2243,Z3829,(R u53 (R u29 Z1019 29) 53)⟩,⟨(R (R Z1370 u89 89) u123 123),(R u115 Z2681 115),Z4101,(R (R Z1370 u89 89) u123 123)⟩,⟨Z1565,(R (R Z3101 u122 122) u123 123),Z1565,Z1565⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1578,(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z670 70),(R u6 Z1924 6),Z3434,(R u70 Z670 70)⟩,⟨(R u6 Z1060 6),(R u107 Z2258 107),Z3840,(R u6 Z1060 6)⟩,⟨Z1402,Z2693,Z4120,Z1402⟩⟩,⟨⟨(R (R (R u73 Z417 73) u89 89) u105 105),Z1624,(R (R Z3258 u123 123) u125 125),(R (R (R u73 Z417 73) u89 89) u105 105)⟩,⟨(R u71 Z729 71),(R u71 Z1994 71),Z3568,(R u71 Z729 71)⟩,⟨(R u7 Z1126 7),Z2334,Z3877,(R u7 Z1126 7)⟩,⟨Z1419,(R (R Z2802 u114 114) u117 117),Z1419,Z1419⟩⟩,⟨⟨(R u73 Z501 73),(R u50 Z1707 50),(R Z3313 u112 112),(R u73 Z501 73)⟩,⟨(R u50 Z849 50),(R u57 Z2081 57),Z3629,(R u50 Z849 50)⟩,⟨Z1181,(R Z2379 u112 112),Z4037,Z1181⟩,⟨(R u29 Z1487 29),Z2863,(R u29 Z1487 29),(R u29 Z1487 29)⟩⟩,⟨⟨Z576,(R Z1823 u52 52),Z3341,Z576⟩,⟨(R u115 Z942 115),(R u107 Z2203 107),Z3763,(R u115 Z942 115)⟩,⟨(R (R Z1293 u28 28) u58 58),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z4066,(R (R Z1293 u28 28) u58 58)⟩,⟨(R u29 Z1535 29),(R u57 Z3012 57),(R u29 Z1535 29),(R u29 Z1535 29)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1583 u93 93),(R (R Z3205 u122 122) u125 125),(R u70 Z277 70)⟩,⟨(R u70 Z679 70),(R u70 Z1940 70),Z3446,(R u70 Z679 70)⟩,⟨(R u6 Z1074 6),Z2265,Z3859,(R u6 Z1074 6)⟩,⟨Z1406,(R u53 (R u50 Z2754 50) 53),Z4139,Z1406⟩⟩,⟨⟨Z440,Z1634,(R (R Z3263 u123 123) u125 125),Z440⟩,⟨(R (R Z761 u8 8) u48 48),(R u71 Z2002 71),Z3574,(R (R Z761 u8 8) u48 48)⟩,⟨Z1132,Z2339,Z3882,Z1132⟩,⟨Z1424,(R u53 Z2810 53),Z1424,Z1424⟩⟩,⟨⟨(R u107 Z510 107),(R (R (R Z1742 u66 66) u97 97) u114 114),Z3317,(R u107 Z510 107)⟩,⟨(R u50 Z860 50),(R Z2140 u58 58),Z3656,(R u50 Z860 50)⟩,⟨Z1200,Z2398,Z4045,Z1200⟩,⟨Z1496,Z2906,Z1496,Z1496⟩⟩,⟨⟨Z580,Z1836,Z3376,Z580⟩,⟨Z985,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3780,Z985⟩,⟨(R (R Z1319 u89 89) u122 122),(R u115 (R u113 Z2624 113) 115),Z4075,(R (R Z1319 u89 89) u122 122)⟩,⟨Z1544,(R (R (R Z3075 u28 28) u58 58) u64 64),Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1609 u28 28) u64 64),Z3211,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z697 7),(R u70 Z1947 70),Z3488,(R u7 Z697 7)⟩,⟨(R u70 Z1099 70),Z2277,Z3863,(R u70 Z1099 70)⟩,⟨Z1410,(R u53 (R u50 Z2760 50) 53),(R (R Z4146 u48 48) u112 112),Z1410⟩⟩,⟨⟨(R u73 Z457 73),(R u1 Z1649 1),Z3295,(R u73 Z457 73)⟩,⟨(R (R Z787 u72 72) u112 112),Z2023,Z3593,(R (R Z787 u72 72) u112 112)⟩,⟨(R u71 Z1155 71),Z2360,Z4015,(R u71 Z1155 71)⟩,⟨(R (R u29 Z1451 29) u61 61),(R u115 Z2837 115),(R (R u29 Z1451 29) u61 61),(R (R u29 Z1451 29) u61 61)⟩⟩,⟨⟨Z527,(R (R (R Z1771 u3 3) u43 43) u51 51),Z3321,Z527⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),Z2158,Z3708,(R (R (R Z894 u66 66) u81 81) u114 114)⟩,⟨(R u57 Z1220 57),(R u107 Z2421 107),Z4050,(R u57 Z1220 57)⟩,⟨Z1520,Z2910,Z1520,Z1520⟩⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z1848,Z3385,(R (R Z630 u69 69) u93 93)⟩,⟨Z1001,Z2237,Z3826,Z1001⟩,⟨(R Z1345 u28 28),(R u115 Z2678 115),Z4098,(R Z1345 u28 28)⟩,⟨(R u29 Z1549 29),Z3098,(R u29 Z1549 29),(R u29 Z1549 29)⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1618,(R (R Z3234 u61 61) u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z720 71),(R u7 Z1965 7),Z3539,(R u71 Z720 71)⟩,⟨Z1105,(R (R Z2325 u105 105) u125 125),Z3873,Z1105⟩,⟨Z1414,Z2793,Z4165,Z1414⟩⟩,⟨⟨(R Z473 u66 66),Z1698,Z3303,(R Z473 u66 66)⟩,⟨(R u1 Z806 1),(R (R Z2059 u72 72) u112 112),Z3615,(R u1 Z806 1)⟩,⟨Z1168,Z2365,Z4031,Z1168⟩,⟨(R u29 Z1483 29),Z2841,(R u29 Z1483 29),(R u29 Z1483 29)⟩⟩,⟨⟨Z555,(R u115 (R u107 Z1780 107) 115),Z3333,Z555⟩,⟨Z903,(R (R Z2166 u105 105) u122 122),Z3746,Z903⟩,⟨(R u57 (R u29 Z1234 29) 57),(R u107 Z2427 107),Z4061,(R u57 (R u29 Z1234 29) 57)⟩,⟨Z1526,(R u57 Z2928 57),Z1526,Z1526⟩⟩,⟨⟨(R u6 Z648 6),(R (R (R Z1901 u69 69) u97 97) u117 117),Z3415,(R u6 Z648 6)⟩,⟨(R u53 (R u29 Z1022 29) 53),(R u107 Z2251 107),Z3830,(R u53 (R u29 Z1022 29) 53)⟩,⟨(R (R Z1371 u89 89) u123 123),(R u115 Z2682 115),(R (R Z4105 u48 48) u112 112),(R (R Z1371 u89 89) u123 123)⟩,⟨Z1566,(R (R Z3102 u122 122) u123 123),Z1566,Z1566⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2450056 ok2450056)
