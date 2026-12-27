import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13651140118577370775602) (lf 286739) (lf 286739)) (node (lf 128104984289447) (lf 3441021) (lf 128104984289447) (lf 128104984289447)) (lf 35738356228129) (lf 123709890977949)) (node (node (lf 100615582834835) (lf 140754602934462) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226795) (lf 131953610063926) (lf 12819226795) (lf 12819226795)) (lf 127008023044291) (lf 141302345474257)) (node (node (lf 6241624093) (lf 3490073) (lf 6241624093) (lf 6241624093)) (node (lf 66524816023607) (lf 138553498501216) (lf 66524816023607) (lf 66524816023607)) (lf 15906611405) (lf 62129454227529)) (node (node (lf 11476983971) (lf 3227975) (lf 11476983971) (lf 11476983971)) (lf 68723839311925) (lf 122609976533143) (lf 1957999))) (node (node (node (lf 13423149193) (lf 7986798647) (lf 13423149193) (lf 13423149193)) (node (lf 1342097980676988962) (lf 109961363914776) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 106115557105825) (lf 69825498701903)) (node (node (lf 13745439023113) (lf 141304224686273) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751783081) (lf 109964048269376) (lf 106114751783081) (lf 106114751783081)) (lf 128107132035271) (lf 13060754226330580041762)) (node (node (lf 6375612447) (lf 3326247) (lf 6375612447) (lf 6375612447)) (node (lf 106115288719541) (lf 139654889193596) (lf 106115288719541) (lf 106115288719541)) (lf 14966972619) (lf 136904835915977)) (node (node (lf 99517413531813) (lf 3539287) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472885) (lf 66526426767385) (lf 140203907735759))) (node (node (node (lf 1812111379) (lf 1153058409375531192) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 1376296) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 123710025162911)) (node (node (lf 7969822186296669536392) (lf 3326211) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 131954818023496) (lf 1482805) (lf 1482805)) (lf 8560262142083443753096) (lf 1062977070777794724)) (node (node (lf 14966841503) (lf 3424565) (lf 14966841503) (lf 14966841503)) (lf 136902151184553) (lf 114912858317001) (lf 9150666052578913616040)) (node (node (lf 96218610196643) (lf 3309923) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956079) (lf 1117012018962432152) (lf 62129454063665))) (node (node (node (lf 99516339626131) (lf 141304224653533) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709976289488486564) (lf 123157382692916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 53332690051153)) (node (node (lf 120407194820755) (lf 3162383) (lf 120407194820755) (lf 120407194820755)) (node (lf 93696104730989123407855638) (lf 126458199326806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6241755211) (lf 130857454854342)) (node (node (lf 123705863938201) (lf 3522875) (lf 123705863938201) (lf 123705863938201)) (lf 105015911211163) (lf 6107586627) (lf 68726792429613)) (node (node (lf 31339370061861) (lf 3408241) (lf 31339370061861) (lf 31339370061861)) (lf 140200686117039) (lf 122060556427466) (lf 132506789224625)))) (node (node (node (node (lf 1335443) (lf 2072805) (lf 1335443) (lf 1335443)) (node (lf 97318121808009) (lf 3359103) (lf 97318121808009) (lf 97318121808009)) (lf 11806208975238779568176) (lf 139103322218653)) (node (node (lf 118209782161559) (lf 141304359002361) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040583343) (lf 105565599039546) (lf 16040583343) (lf 16040583343)) (lf 1035945575865450695) (lf 141302345375905)) (node (node (lf 14832345243) (lf 3277083) (lf 14832345243) (lf 14832345243)) (node (lf 35737953542185) (lf 136354743648356) (lf 35737953542185) (lf 35737953542185)) (lf 5436465223) (lf 57731139051561)) (node (node (lf 29140078338083) (lf 3178833) (lf 29140078338083) (lf 29140078338083)) (lf 68723570810909) (lf 999917878962077846) (lf 69826572574799))) (node (node (node (lf 147339658756124) (lf 66528373178424) (lf 147339658756124) (lf 147339658756124)) (node (lf 102815948431523) (lf 123155503644696) (lf 102815948431523) (lf 102815948431523)) (lf 141300197630113) (lf 52232909938719)) (node (node (lf 84628054252200188107210760) (lf 141303956119745) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132503030833321) (lf 123158187999296) (lf 132503030833321) (lf 132503030833321)) (lf 128106595147913) (lf 13134568226422340206660)) (node (node (lf 4228112407) (lf 3457321) (lf 4228112407) (lf 4228112407)) (lf 106115288719529) (lf 16040845519) (lf 132506789388489)) (node (node (lf 1026915284316102818) (lf 3391835) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9298023808194401697948) (lf 136904298930391) (lf 16040911023))) (node (node (node (lf 5570256915) (lf 8523833435) (lf 5570256915) (lf 5570256915)) (node (lf 7315234853) (lf 126455112319016) (lf 7315234853) (lf 7315234853)) (lf 1613893) (lf 140202699612375)) (node (node (lf 50031738724379) (lf 3482023) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782356) (lf 1753174) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 113813212455107) (lf 61029942616103)) (node (node (lf 53330676293663) (lf 3359031) (lf 53330676293663) (lf 53330676293663)) (lf 9150449853405433594024) (lf 132506252353743) (lf 16040681643)) (node (node (lf 127005338443943) (lf 3424613) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705567) (lf 52233044189211) (lf 13577312605488242360368))) (node (node (node (lf 98966516703378) (lf 69826438225983) (lf 98966516703378) (lf 98966516703378)) (node (lf 4228259887) (lf 136351522422836) (lf 4228259887) (lf 4228259887)) (lf 56630687883331) (lf 53332555735073)) (node (node (lf 981871590655615122) (lf 3293455) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954168998) (lf 139652339056726) (lf 104465954168998) (lf 104465954168998)) (lf 6241755205) (lf 130857387475110)) (node (node (lf 1008894837821505688) (lf 3375425) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 103366643761306) (lf 52232775721031) (lf 16175177933)) (node (node (lf 89462576903014139050622984) (lf 3359091) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551866551) (lf 120960977551514) (lf 9445818464107209818288)))) (node (node (node (node (lf 1122313) (lf 8523817079) (lf 1122313) (lf 1122313)) (node (lf 128104984289417) (lf 3473791) (lf 128104984289417) (lf 128104984289417)) (lf 106115691421873) (lf 1135030266232406172)) (node (node (lf 118209782210711) (lf 141304358969585) (lf 118209782210711) (lf 118209782210711)) (node (lf 62125695672361) (lf 119859250413626) (lf 62125695672361) (lf 62125695672361)) (lf 48933703852103) (lf 9445746397716005126304)) (node (node (lf 12684861589) (lf 3391779) (lf 12684861589) (lf 12684861589)) (node (lf 66524279119913) (lf 136354877866086) (lf 66524279119913) (lf 66524279119913)) (lf 6375989319) (lf 108807751456828358694338600)) (node (node (lf 55528894308389) (lf 3227987) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187741) (lf 66526963769431) (lf 13503521126143398363182))) (node (node (node (lf 13691617436) (lf 17249018089) (lf 13691617436) (lf 13691617436)) (node (lf 11745452195) (lf 136349643374616) (lf 11745452195) (lf 11745452195)) (lf 9445602264933595480224) (lf 69825364418591)) (node (node (lf 119307817394327) (lf 9482770506746634698944) (lf 119307817394327) (lf 119307817394327)) (node (lf 1080961229026328744) (lf 136352327729216) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 128106595131529) (lf 15906709733)) (node (node (lf 10805829783) (lf 3244331) (lf 10805829783) (lf 10805829783)) (lf 136901614297257) (lf 53331750412361) (lf 136905372803273)) (node (node (lf 56627600613411) (lf 3342687) (lf 56627600613411) (lf 56627600613411)) (lf 1564735) (lf 136903762043033) (lf 140203773452463))) (node (node (node (lf 84672462880915) (lf 1711436586065690716) (lf 84672462880915) (lf 84672462880915)) (node (lf 12684992683) (lf 139649252048936) (lf 12684992683) (lf 12684992683)) (lf 112713432342723) (lf 140202699579599)) (node (node (lf 10404368998033204142098) (lf 3227913) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996881045) (lf 1884262) (lf 103915996881045) (lf 103915996881045)) (lf 13758980291) (lf 108203214782563847118798918)) (node (node (lf 53330676293657) (lf 3506487) (lf 53330676293657) (lf 53330676293657)) (lf 33539064487963) (lf 132506252353737) (lf 130857723052202)) (node (node (lf 127005875298467) (lf 3408231) (lf 127005875298467) (lf 127005875298467)) (lf 96114251527134608856825886) (lf 104576584825608357357961242) (lf 132507192074449))) (node (node (node (lf 47830836387863) (lf 14093884496544365527102) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 105565330604086) (lf 4228243495) (lf 4228243495)) (lf 113812943986883) (lf 12986944728738332016672)) (node (node (lf 2214830107) (lf 3227925) (lf 2214830107) (lf 2214830107)) (node (lf 104465886920854) (lf 131956025983066) (lf 104465886920854) (lf 104465886920854)) (lf 13758980293) (lf 57731273498697)) (node (node (lf 2885984291) (lf 3522881) (lf 2885984291) (lf 2885984291)) (lf 68723839311931) (lf 103367511432038939215151174) (lf 15906676909)) (node (node (lf 89464347826477860678582280) (lf 3539315) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551833759) (lf 53332555816989) (lf 974947)))) (node (node (node (node (lf 145140367032329) (lf 8523800679) (lf 145140367032329) (lf 145140367032329)) (node (lf 8560118005452542083208) (lf 98966247473176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691323553) (lf 69825498701915)) (node (node (lf 963870386419859607) (lf 141304358904001) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11216124826914795126824) (lf 131953878499386) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 99135754527527676485877768) (lf 6778806339)) (node (node (lf 1302559) (lf 3162407) (lf 1302559) (lf 1302559)) (node (lf 66524816023577) (lf 138554572243056) (lf 66524816023577) (lf 66524816023577)) (lf 14027448519) (lf 128108608659625)) (node (node (lf 95119098552483) (lf 3408215) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021045) (lf 66526426882073) (lf 16175194287))) (node (node (node (lf 1695903) (lf 16712016057) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 100066832859176) (lf 1417261) (lf 1417261)) (lf 5033730115) (lf 140202833862875)) (node (node (lf 101715631349897) (lf 3195139) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557187619) (lf 117661166649416) (lf 3557187619) (lf 3557187619)) (lf 7969930299079227113608) (lf 15638241445)) (node (node (lf 12819095707) (lf 3244337) (lf 12819095707) (lf 12819095707)) (lf 136902151184565) (lf 62128917192781) (lf 9150666052579048063176)) (node (node (lf 56628540203047) (lf 3473761) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956091) (lf 136903761928345) (lf 62129856946257))) (node (node (node (lf 29139004497941) (lf 14020088513050138345532) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 109963242962996) (lf 15906250925) (lf 15906250925)) (lf 112163609419970) (lf 9371954918370892693662)) (node (node (lf 102814874558611) (lf 3244301) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638441930791) (lf 2080894) (lf 34638441930791) (lf 34638441930791)) (lf 14698537163) (lf 108203214782563847118569510)) (node (node (lf 106113677910169) (lf 3359035) (lf 106113677910169) (lf 106113677910169)) (lf 94905178124558541550600218) (lf 1080987069898670280) (lf 68727060930661)) (node (node (lf 1035927981531660455) (lf 3309933) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 140200686117051) (lf 122610379350219) (lf 132507057856721))) (node (node (node (lf 10256632915856673923090) (lf 141304358887615) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11879702695) (lf 119858981978166) (lf 11879702695) (lf 11879702695)) (lf 127007486189767) (lf 123710025113761)) (node (node (lf 4093911069) (lf 3227927) (lf 4093911069) (lf 4093911069)) (node (lf 31339772813337) (lf 125359358771296) (lf 31339772813337) (lf 31339772813337)) (lf 14832771277) (lf 66527500755017)) (node (node (lf 6644129827) (lf 3227973) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 103367511432038389123694614) (lf 132507057823917)) (node (node (lf 92919941079177) (lf 3219847) (lf 92919941079177) (lf 92919941079177)) (lf 9371810785588751483038) (lf 68725987057693) (lf 1007667))))) (node (node (node (node (node (lf 548883) (lf 2072825) (lf 548883) (lf 548883)) (node (lf 101716168335497) (lf 3473789) (lf 101716168335497) (lf 101716168335497)) (lf 35738356162593) (lf 139103053766861)) (node (node (lf 118207768879251) (lf 1153061708313116862) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452267) (lf 136351656640566) (lf 16040452267) (lf 16040452267)) (lf 127008023109831) (lf 141302345474209)) (node (node (lf 10805813403) (lf 3162395) (lf 10805813403) (lf 10805813403)) (node (lf 31339772715033) (lf 139653010145376) (lf 31339772715033) (lf 31339772715033)) (lf 8707854109071898132676) (lf 62129454227497)) (node (node (lf 93469629776035) (lf 3342663) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311917) (lf 122060287959238) (lf 69826572574823))) (node (node (node (lf 368669) (lf 7986667575) (lf 368669) (lf 368669)) (node (lf 1342104577880981547) (lf 1245208) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 141300197728433) (lf 69825498701855)) (node (node (lf 31338296188951) (lf 141304224555201) (lf 31338296188951) (lf 31338296188951)) (node (lf 132503030849705) (lf 1572928) (lf 132503030849705) (lf 132503030849705)) (lf 114912455614601) (lf 1876069)) (node (node (lf 2080595991) (lf 3375401) (lf 2080595991) (lf 2080595991)) (lf 101717107974313) (lf 16040714443) (lf 136904835915945)) (node (node (lf 125905692598437) (lf 3211609) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472877) (lf 12691792317210438467608) (lf 140203907735727))) (node (node (node (lf 3422724115) (lf 8523849851) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 117659019165736) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 140202833862863)) (node (node (lf 7969822190145161576584) (lf 3350935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538930286629) (lf 136352864600136) (lf 33538930286629) (lf 33538930286629)) (lf 1663051) (lf 1892455)) (node (node (lf 8191210140627843104918) (lf 3473717) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184537) (lf 123709085573325) (lf 16040960203)) (node (node (lf 100616656707747) (lf 3342691) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956063) (lf 1117015867454455960) (lf 13577312605488510992464))) (node (node (node (lf 99516339658901) (lf 16980484317) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 125356405981236) (lf 1433647) (lf 1433647)) (lf 47833655337027) (lf 53332690051105)) (node (node (lf 120409073901723) (lf 3211535) (lf 120409073901723) (lf 120409073901723)) (node (lf 93696104703966975552176150) (lf 131955757547606) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 5436448837) (lf 130857454854310)) (node (node (lf 123708011454621) (lf 3277117) (lf 123708011454621) (lf 123708011454621)) (lf 104466222637226) (lf 6107586579) (lf 13429734148748914294828)) (node (node (lf 57727649128485) (lf 3441009) (lf 57727649128485) (lf 57727649128485)) (lf 140200686117023) (lf 999920078253801626) (lf 9445818464107210014928)))) (node (node (node (node (lf 1597587) (lf 2072757) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 3383707) (lf 128104984289445) (lf 128104984289445)) (lf 11806208975238779568160) (lf 1135030266232520908)) (node (node (lf 100615985488019) (lf 141304359002353) (lf 100615985488019) (lf 100615985488019)) (node (lf 1450033) (lf 109963645616186) (lf 1450033) (lf 1450033)) (lf 1035945575865442498) (lf 9445746397716005191888)) (node (node (lf 10805813397) (lf 3178785) (lf 10805813397) (lf 10805813397)) (node (lf 35737953542169) (lf 138553766936676) (lf 35737953542169) (lf 35737953542169)) (lf 6376005711) (lf 66528037642313)) (node (node (lf 55528894275619) (lf 3211601) (lf 55528894275619) (lf 55528894275619)) (lf 95507501207548606221221916) (lf 122060220711062) (lf 69826572574767))) (node (node (node (lf 1417373) (lf 66528373047352) (lf 1417373) (lf 1417373)) (node (lf 11611234467) (lf 125354526933016) (lf 11611234467) (lf 11611234467)) (lf 7121298999747529801888) (lf 69825364451407)) (node (node (lf 84628054252200188107194376) (lf 141303419248833) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132504104607917) (lf 125357211287616) (lf 132504104607917) (lf 132504104607917)) (lf 119311039013061) (lf 13134568226422340206628)) (node (node (lf 6375596055) (lf 3522857) (lf 6375596055) (lf 6375596055)) (lf 106115288719513) (lf 8781650092566125297862) (lf 132506789388457)) (node (node (lf 1026919682631049378) (lf 3490139) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9298023808194401632412) (lf 123709622509721) (lf 17114718415))) (node (node (node (lf 10134659219) (lf 8523833403) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 131952670539816) (lf 7315365933) (lf 7315365933)) (lf 55530236715075) (lf 122610245099679)) (node (node (lf 50031738740763) (lf 3547567) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363446580124630417428) (lf 1785946) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410416455883) (lf 61029808365639)) (node (node (lf 35736342732825) (lf 3408183) (lf 35736342732825) (lf 35736342732825)) (lf 9150418326558640242840) (lf 123709085556937) (lf 15973843146)) (node (node (lf 127005875314855) (lf 3457381) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672815) (lf 51133398278171) (lf 13577312604388730732592))) (node (node (node (lf 98966516727957) (lf 14093884496544902529118) (lf 98966516727957) (lf 98966516727957)) (node (lf 7449485359) (lf 138550545711156) (lf 7449485359) (lf 7449485359)) (lf 56630687948871) (lf 12986944728738600517712)) (node (node (lf 981886983952629915) (lf 3326223) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104465954168982) (lf 123159932829786) (lf 104465954168982) (lf 104465954168982)) (lf 7315497029) (lf 1908841)) (node (node (lf 1008911880453079196) (lf 3408193) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 104466155389082) (lf 52232775720983) (lf 16175177901)) (node (node (lf 89464347826477860678582308) (lf 3391859) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866543) (lf 122060489179290) (lf 9445818464106941382832)))) (node (node (node (node (lf 40134926082057) (lf 8121147495) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 3506559) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389105) (lf 1826911)) (node (node (lf 819742003801809042) (lf 141304358969569) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 62126769446957) (lf 123157785346106) (lf 62126769446957) (lf 62126769446957)) (lf 48933703852101) (lf 9445746397715736690848)) (node (node (lf 14832345237) (lf 3178789) (lf 14832345237) (lf 14832345237)) (node (lf 66524279119897) (lf 138553901154406) (lf 66524279119897) (lf 66524279119897)) (lf 7449731143) (lf 132506789404901)) (node (node (lf 55528894341157) (lf 3277139) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472891) (lf 53332287348761) (lf 16175194343))) (node (node (node (lf 385055) (lf 17249018073) (lf 385055) (lf 385055)) (node (lf 12550791339) (lf 138548666662936) (lf 12550791339) (lf 12550791339)) (lf 9445602264933327044768) (lf 105784551419033653416149022)) (node (node (lf 101715094462601) (lf 9482761497348356702400) (lf 101715094462601) (lf 101715094462601)) (node (lf 1080969475564880044) (lf 138551351017536) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 128107668971721) (lf 130307766132933)) (node (node (lf 12819112095) (lf 3309867) (lf 12819112095) (lf 12819112095)) (lf 136901614297241) (lf 62128917192783) (lf 136905372803241)) (node (node (lf 56628003282983) (lf 3375457) (lf 56628003282983) (lf 56628003282983)) (lf 35738356244535) (lf 136904298930377) (lf 9372026984762097385646))) (node (node (node (lf 1220629) (lf 1711436586065690684) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 100067638165556) (lf 15906218155) (lf 15906218155)) (lf 125907571876035) (lf 140202699579551)) (node (node (lf 87421711769747) (lf 3293449) (lf 87421711769747) (lf 87421711769747)) (node (lf 12148056213) (lf 1966192) (lf 12148056213) (lf 12148056213)) (lf 14698520779) (lf 108203214782563847118798886)) (node (node (lf 10625612834976808796184) (lf 3522871) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 34638576115739) (lf 1008921229322191048) (lf 15839346858)) (node (node (lf 127005875364007) (lf 3424615) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405495) (lf 104576584825608357357895706) (lf 132507192074417))) (node (node (node (lf 47832447000599) (lf 14093884494345342271550) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468967) (lf 109963377180726) (lf 7449468967) (lf 7449468967)) (lf 118210990497987) (lf 12986944727638820388896)) (node (node (lf 1946378261) (lf 3277077) (lf 1946378261) (lf 1946378261)) (node (lf 1515577) (lf 136354072559706) (lf 1515577) (lf 1515577)) (lf 14832738507) (lf 57731273498665)) (node (node (lf 6644080675) (lf 3547567) (lf 6644080675) (lf 6644080675)) (lf 33539064504365) (lf 103367511432038939215151126) (lf 16980484301)) (node (node (lf 89464347826477860678565896) (lf 3252619) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7084410014100092207262) (lf 68725718605901) (lf 974931)))) (node (node (node (node (lf 110512261243017) (lf 8523800663) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 100065759117336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744817) (lf 53332690034719)) (node (node (lf 963870386419851410) (lf 141304358772929) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11216124835161333678124) (lf 136351925076026) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 119310502125765) (lf 6778806307)) (node (node (lf 2214846491) (lf 3211559) (lf 2214846491) (lf 2214846491)) (node (lf 66524279021593) (lf 139654083887216) (lf 66524279021593) (lf 66524279021593)) (lf 14966989007) (lf 136905372803303)) (node (node (lf 99517145063587) (lf 3424599) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021037) (lf 66526963769417) (lf 140203907735783))) (node (node (node (lf 1695919) (lf 16711884985) (lf 1695919) (lf 1695919)) (node (lf 3288703019) (lf 102265856147496) (lf 3288703019) (lf 3288703019)) (lf 5570601027) (lf 123710025195679)) (node (node (lf 6789122479188201341064) (lf 3219847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 123158724870216) (lf 3557187603) (lf 3557187603)) (lf 8560226109437932765320) (lf 128108474179749)) (node (node (lf 14966579355) (lf 3309873) (lf 14966579355) (lf 14966579355)) (lf 101716973658265) (lf 62128917192777) (lf 9150666052579048063144)) (node (node (lf 10846928735012546469922) (lf 3490145) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 35738356211759) (lf 1117015867454570696) (lf 62129856913489))) (node (node (node (lf 1243008891927830546) (lf 1711436585126035516) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 12684992677) (lf 1474612) (lf 12684992677) (lf 12684992677)) (lf 1026932878649893058) (lf 9371950412022486253726)) (node (node (lf 120407060603027) (lf 3260685) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772698647) (lf 119861129461846) (lf 31339772698647) (lf 31339772698647)) (lf 14698504387) (lf 108203214782563297027211302)) (node (node (lf 123705863954585) (lf 3391803) (lf 123705863954585) (lf 123705863954585)) (lf 94905178115550791936065562) (lf 6107619411) (lf 68727060930637)) (node (node (lf 1035927981531652258) (lf 3285391) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 106115691372719) (lf 122610379350171) (lf 141303419347153))) (node (node (node (lf 10256777031044749778962) (lf 141304358756543) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12819243183) (lf 123157516910646) (lf 12819243183) (lf 12819243183)) (lf 127008023060679) (lf 141302345490593)) (node (node (lf 6241394717) (lf 3277079) (lf 6241394717) (lf 6241394717)) (node (lf 66524279136309) (lf 126458870415456) (lf 66524279136309) (lf 66524279136309)) (lf 15906513101) (lf 66527500754985)) (node (node (lf 87650737709102135901454371) (lf 3293509) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860061) (lf 122610110881991) (lf 139104396091597)) (node (node (lf 128104447402149) (lf 3375485) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588483047582) (lf 12839366271999406604316) (lf 811091))))) (node (node (node (node (node (lf 548899) (lf 2040037) (lf 548899) (lf 548899)) (node (lf 128105521160359) (lf 3506557) (lf 128105521160359) (lf 128105521160359)) (lf 35738221944865) (lf 139103053766813)) (node (node (lf 100615985504407) (lf 1153061708313116862) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226791) (lf 138550679928886) (lf 12819226791) (lf 12819226791)) (lf 963883583378350274) (lf 123709622460577)) (node (node (lf 10537361557) (lf 3195163) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136297) (lf 126459138850916) (lf 66524279136297) (lf 66524279136297)) (lf 1695823) (lf 66527500738633)) (node (node (lf 1351717) (lf 3424585) (lf 1351717) (lf 1351717)) (lf 68723839311901) (lf 122060287959190) (lf 62129856897103))) (node (node (node (lf 630813) (lf 2039929) (lf 630813) (lf 630813)) (node (lf 102816082665643) (lf 117657945423896) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728417) (lf 52232909938767)) (node (node (lf 48930482233365) (lf 141303956250849) (lf 48930482233365) (lf 48930482233365)) (node (lf 132504104607919) (lf 117660629778496) (lf 132504104607919) (lf 132504104607919)) (lf 128107668906183) (lf 59930430972003)) (node (node (lf 4228112411) (lf 3408169) (lf 4228112411) (lf 4228112411)) (lf 101717107974297) (lf 14966972615) (lf 128108608430249)) (node (node (lf 125906229469349) (lf 3277145) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472861) (lf 12691900403601495359512) (lf 17114718439))) (node (node (node (lf 5570207763) (lf 8389615707) (lf 5570207763) (lf 5570207763)) (node (lf 7315267629) (lf 123156577386536) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 140202833862815)) (node (node (lf 7969822190145161560200) (lf 3416479) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661720085) (lf 138551887888456) (lf 33538661720085) (lf 33538661720085)) (lf 50033081294923) (lf 61029942616163)) (node (node (lf 1318945) (lf 3506485) (lf 1318945) (lf 1318945)) (lf 136901614182553) (lf 123709085573321) (lf 16040960171)) (node (node (lf 127004935774371) (lf 3375461) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705591) (lf 1794139) (lf 13577312605488510992432))) (node (node (node (lf 85772108734610) (lf 1153060608667254972) (lf 85772108734610) (lf 85772108734610)) (node (lf 3288719403) (lf 126455917625396) (lf 3288719403) (lf 3288719403)) (lf 56630151028807) (lf 53332690018385)) (node (node (lf 120409073868947) (lf 3244303) (lf 120409073868947) (lf 120409073868947)) (node (lf 93696104730988573316399126) (lf 136353804124246) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6241787981) (lf 1071984270166769830)) (node (node (lf 123708011454617) (lf 3277119) (lf 123708011454617) (lf 123708011454617)) (lf 104466222637210) (lf 12470404365078690807826) (lf 16175177957)) (node (node (lf 57728186064937) (lf 3457393) (lf 57728186064937) (lf 57728186064937)) (lf 105015911309487) (lf 122060556427418) (lf 9445818464107210014896)))) (node (node (node (node (lf 1597603) (lf 1876149) (lf 1597603) (lf 1597603)) (node (lf 101716705222793) (lf 3408255) (lf 101716705222793) (lf 101716705222793)) (lf 11806208975238511067168) (lf 1135030266232520860)) (node (node (lf 118208171532435) (lf 141304359002337) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416622121) (lf 1523770) (lf 35737416622121) (lf 35737416622121)) (lf 1646665) (lf 8302034753247350751392)) (node (node (lf 12684894365) (lf 3211553) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023605) (lf 139653278580836) (lf 66524816023605) (lf 66524816023605)) (lf 7449747535) (lf 66528037642281)) (node (node (lf 29140078370853) (lf 3244369) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187765) (lf 1777753) (lf 69826438291535))) (node (node (node (lf 1679517) (lf 545000433077911608) (lf 1679517) (lf 1679517)) (node (lf 12550774955) (lf 126454038577176) (lf 12550774955) (lf 12550774955)) (lf 9445602264933595545776) (lf 69825364451359)) (node (node (lf 88520954929301) (lf 9482770506747171700960) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607913) (lf 126456722931776) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035269) (lf 13134550210374361710628)) (node (node (lf 6375858207) (lf 3162411) (lf 6375858207) (lf 6375858207)) (lf 136902151184567) (lf 1712209) (lf 136904835899561)) (node (node (lf 1026919682631073957) (lf 3277149) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9298010295745849426076) (lf 136903762043081) (lf 17114718383))) (node (node (node (lf 10403094675) (lf 8255135803) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 136350717116456) (lf 11879686315) (lf 11879686315)) (lf 55530505183301) (lf 140202699612367)) (node (node (lf 50031738707987) (lf 3383707) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464594523139899412) (lf 1835104) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13893214411) (lf 61029808365607)) (node (node (lf 53328528777241) (lf 3424567) (lf 53328528777241) (lf 53328528777241)) (lf 9150449853405299277976) (lf 132505178579145) (lf 15973843114)) (node (node (lf 100617059360931) (lf 3539301) (lf 100617059360931) (lf 100617059360931)) (lf 69823216672799) (lf 52232909905947) (lf 141303419363565))) (node (node (node (lf 1237015) (lf 14093884496544902529086) (lf 1237015) (lf 1237015)) (node (lf 4228243499) (lf 139650057355316) (lf 4228243499) (lf 4228243499)) (lf 12027664488512367419458) (lf 12986944728738600517664)) (node (node (lf 981886983952621714) (lf 3178773) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101167352037526) (lf 125358956118106) (lf 101167352037526) (lf 101167352037526)) (lf 7315628109) (lf 62129454243941)) (node (node (lf 1008911880453079192) (lf 3440961) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1548349) (lf 52232641470535) (lf 16980484325)) (node (node (lf 89464347790445215167578120) (lf 3424627) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551866527) (lf 1810525) (lf 9445818463007429755056)))) (node (node (node (node (lf 145138219417609) (lf 8121147479) (lf 145138219417609) (lf 145138219417609)) (node (lf 8560118009301034123428) (lf 3539327) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389089) (lf 53332690034775)) (node (node (lf 963857191877664914) (lf 141304358969537) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 62126769446953) (lf 125356808634426) (lf 62126769446953) (lf 62126769446953)) (lf 44535120437257) (lf 9445746396616225063072)) (node (node (lf 14832607389) (lf 3227941) (lf 14832607389) (lf 14832607389)) (node (lf 35737953443865) (lf 139653412798566) (lf 35737953443865) (lf 35737953443865)) (lf 7449862223) (lf 136904835916005)) (node (node (lf 10773132750418941878306) (lf 3342675) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 103916399665325) (lf 66526426882121) (lf 17114734831))) (node (node (node (lf 148439304618014) (lf 17249018041) (lf 148439304618014) (lf 148439304618014)) (node (lf 12550758563) (lf 139648178307096) (lf 12550758563) (lf 12550758563)) (lf 9445602263833815416992) (lf 123710025195735)) (node (node (lf 88520954912905) (lf 3162371) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691421747) (lf 139650862661696) (lf 3691421747) (lf 3691421747)) (lf 128107132035209) (lf 130307766132901)) (node (node (lf 14966595743) (lf 3178801) (lf 14966595743) (lf 14966595743)) (lf 106115288703145) (lf 53331750395977) (lf 132506789159081)) (node (node (lf 56628540153895) (lf 3408225) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244527) (lf 123709622395033) (lf 1974385))) (node (node (node (lf 29138736029715) (lf 1711436586065559612) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 102266661453876) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 8265145767599913156766)) (node (node (lf 102815008792731) (lf 3178765) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163456660) (lf 2031736) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410416439491) (lf 108202919607636519910162470)) (node (node (lf 10625756950164884652056) (lf 3178809) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 94905178124558541550665770) (lf 1080978823360118984) (lf 15973564586)) (node (node (lf 819750800968704162) (lf 3457383) (lf 819750800968704162) (lf 819750800968704162)) (lf 106115691405487) (lf 104576584816600607743361050) (lf 141303419363537))) (node (node (node (lf 47832446984211) (lf 115457101795695841518534718) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449600047) (lf 1490998) (lf 7449600047) (lf 7449600047)) (lf 127007083520195) (lf 141302345490649)) (node (node (lf 6241361947) (lf 3162391) (lf 6241361947) (lf 6241361947)) (node (lf 35737953558581) (lf 138553095848026) (lf 35737953558581) (lf 35737953558581)) (lf 15906480331) (lf 66528037642343)) (node (node (lf 3422871587) (lf 3178821) (lf 3422871587) (lf 3422871587)) (lf 33539064504349) (lf 103367511405016791359471638) (lf 16980484269)) (node (node (lf 97318121824421) (lf 3449251) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751548590) (lf 68725718605853) (lf 974899)))) (node (node (node (node (lf 11275534473) (lf 8523800631) (lf 11275534473) (lf 11275534473)) (node (lf 8560118009301034107016) (lf 102264782405656) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171377) (lf 53332690001999)) (node (node (lf 1253401) (lf 141304224751809) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333661736) (lf 138550948364346) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 128106595147973) (lf 6913024067)) (node (node (lf 2214846487) (lf 3227943) (lf 2214846487) (lf 2214846487)) (node (lf 94298575369917379513745432) (lf 138555109113976) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 16040730831) (lf 132506789404873)) (node (node (lf 125905424130211) (lf 3473751) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138605) (lf 53332287234073) (lf 132507192058063))) (node (node (node (lf 13825851550) (lf 141303956185305) (lf 13825851550) (lf 13825851550)) (node (lf 3020251173) (lf 105564391079976) (lf 3020251173) (lf 3020251173)) (lf 5570617411) (lf 123710025162959)) (node (node (lf 7969714099905612644488) (lf 3227907) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959873587) (lf 125357748158536) (lf 3959873587) (lf 3959873587)) (lf 8560262138234951729288) (lf 15906676933)) (node (node (lf 12819095703) (lf 3375413) (lf 12819095703) (lf 12819095703)) (lf 136901614280857) (lf 12396644407632502292552) (lf 8855486620552901755048)) (node (node (lf 10847144907794660253730) (lf 3514795) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 35738356211743) (lf 1008925627905540248) (lf 62129856913457))) (node (node (node (lf 86321931657363) (lf 17249050861) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 117659824472116) (lf 15906218149) (lf 15906218149)) (lf 125358017388738) (lf 1843297)) (node (node (lf 120409073885339) (lf 3293453) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 123159664394326) (lf 34638307581975) (lf 34638307581975)) (lf 981897982156300482) (lf 131407277777095)) (node (node (lf 123708011454623) (lf 3440955) (lf 123708011454623) (lf 123708011454623)) (lf 105016045559979) (lf 5839151171) (lf 68727060930605)) (node (node (lf 1384489) (lf 3309935) (lf 1384489) (lf 1384489)) (lf 106115691372703) (lf 121510733373595) (lf 141303419347121))) (node (node (node (lf 10256777044239291965458) (lf 140754603065566) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16040468655) (lf 125356540198966) (lf 16040468655) (lf 16040468655)) (lf 118211393151171) (lf 141302345474265)) (node (node (lf 4093878293) (lf 3375385) (lf 4093878293) (lf 4093878293)) (node (lf 35737953558569) (lf 131956428636256) (lf 35737953558569) (lf 35737953558569)) (lf 14832738501) (lf 57731273269289)) (node (node (lf 11208532131) (lf 3342661) (lf 11208532131) (lf 11208532131)) (lf 35738221977645) (lf 122610110881943) (lf 139104396091565)) (node (node (lf 101716705222823) (lf 3391869) (lf 101716705222823) (lf 101716705222823)) (lf 9371806279240076607646) (lf 123709890977997) (lf 811059))))) (node (node (node (node (node (lf 141841429446674) (lf 2039989) (lf 141841429446674) (lf 141841429446674)) (node (lf 128104447402121) (lf 3539325) (lf 128104447402121) (lf 128104447402121)) (lf 96716463925156082222497824) (lf 139103322218701)) (node (node (lf 118208171548823) (lf 140203706269886) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452263) (lf 139650191573046) (lf 16040452263) (lf 16040452263)) (lf 1035941177416278210) (lf 141302345441441)) (node (node (lf 12684861595) (lf 3244315) (lf 12684861595) (lf 12684861595)) (node (lf 66524279136281) (lf 131956697071716) (lf 66524279136281) (lf 66524279136281)) (lf 5436465227) (lf 66527500738601)) (node (node (lf 29139809902627) (lf 3195211) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 118761685827734) (lf 62129856897071))) (node (node (node (lf 630829) (lf 66528373178456) (lf 630829) (lf 630829)) (node (lf 11745468587) (lf 119856968712216) (lf 11745468587) (lf 11745468587)) (lf 141300197695649) (lf 69825364451415)) (node (node (lf 84628054252200188107210772) (lf 141303956250817) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106114751766697) (lf 119859653066816) (lf 106114751766697) (lf 106114751766697)) (lf 119310502125705) (lf 59930162520101)) (node (node (lf 6375596059) (lf 3424553) (lf 6375596059) (lf 6375596059)) (lf 136901614297269) (lf 16040714439) (lf 136905372803301)) (node (node (lf 810742502202319010) (lf 3359067) (lf 810742502202319010) (lf 810742502202319010)) (lf 9298023808194401697964) (lf 123709622509769) (lf 16040911055))) (node (node (node (lf 1812127763) (lf 8389615675) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 125355600674856) (lf 4094009381) (lf 4094009381)) (lf 111063963566275) (lf 122610245099727)) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782372) (lf 139651399532616) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1486230763086635074) (lf 57731273482279)) (node (node (lf 35736342749209) (lf 3522869) (lf 35736342749209) (lf 35736342749209)) (lf 7084382990303170461848) (lf 132505178595529) (lf 15906463915)) (node (node (lf 100617059377319) (lf 3391845) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705583) (lf 52233044189267) (lf 13577312605488510795824))) (node (node (node (lf 98966248267922) (lf 2089087) (lf 98966248267922) (lf 98966248267922)) (node (lf 3288719399) (lf 131953475846196) (lf 3288719399) (lf 3288719399)) (lf 56630687899719) (lf 53332555800609)) (node (node (lf 837756402579759250) (lf 3260687) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015642742935) (lf 138552827412566) (lf 105015642742935) (lf 105015642742935)) (lf 7315529805) (lf 127558852591782)) (node (node (lf 864779649745649816) (lf 3350935) (lf 864779649745649816) (lf 864779649745649816)) (lf 855787295844155546) (lf 1761367) (lf 16980517101)) (node (node (lf 57727649128457) (lf 3482023) (lf 57727649128457) (lf 57727649128457)) (lf 105015911309471) (lf 999920078253801626) (lf 8892402629997261095088)))) (node (node (node (node (lf 13020446866) (lf 138555109966004) (lf 13020446866) (lf 13020446866)) (node (lf 128105521225897) (lf 3441023) (lf 128105521225897) (lf 128105521225897)) (lf 11806208974138999439392) (lf 1135028616763637916)) (node (node (lf 118209782145171) (lf 141304359002305) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446959) (lf 117660227125306) (lf 62126769446959) (lf 62126769446959)) (lf 44535120453701) (lf 9445746397716005191840)) (node (node (lf 14832378013) (lf 3277089) (lf 14832378013) (lf 14832378013)) (node (lf 31339638497305) (lf 131956831289446) (lf 31339638497305) (lf 31339638497305)) (lf 7449731147) (lf 66527500509225)) (node (node (lf 55528357437477) (lf 3342673) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187757) (lf 53332287348809) (lf 69826438291503))) (node (node (node (lf 1679533) (lf 66527433523256) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 131951596797976) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545760) (lf 69825364418639)) (node (node (lf 119307280507029) (lf 9482770506747171700928) (lf 119307280507029) (lf 119307280507029)) (node (lf 864788446912544936) (lf 131954281152576) (lf 864788446912544936) (lf 864788446912544936)) (lf 128107668906181) (lf 13134568226422339960868)) (node (node (lf 10805829787) (lf 3195179) (lf 10805829787) (lf 10805829787)) (lf 101717107875993) (lf 53331750412365) (lf 128108474212521)) (node (node (lf 1368103) (lf 3318163) (lf 1368103) (lf 1368103)) (lf 9298023808193998979228) (lf 119311441666201) (lf 140203773452495))) (node (node (node (lf 10403111059) (lf 2072701) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 138549740404776) (lf 11611234469) (lf 11611234469)) (lf 1459208065542299714) (lf 140202699612319)) (node (node (lf 10404224882845128286226) (lf 3178761) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608667668) (lf 1867876) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410282221763) (lf 65428391780423)) (node (node (lf 53330676293661) (lf 3473719) (lf 53330676293661) (lf 53330676293661)) (lf 1531963) (lf 132506252353741) (lf 130857723052202)) (node (node (lf 127005338427555) (lf 3359079) (lf 127005338427555) (lf 127005338427555)) (lf 96111964126363120197550110) (lf 104576584825608357357961290) (lf 141303419363561))) (node (node (node (lf 30238650343447) (lf 14093884496544902398014) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468971) (lf 102266795671606) (lf 7449468971) (lf 7449468971)) (lf 12027736546106405347394) (lf 12986944728738600452128)) (node (node (lf 1286173) (lf 3195157) (lf 1286173) (lf 1286173)) (node (lf 855785096552431766) (lf 126458467762266) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027432139) (lf 66527500755045)) (node (node (lf 2617548835) (lf 3473729) (lf 2617548835) (lf 2617548835)) (lf 35738222026805) (lf 52232641470487) (lf 15906676941)) (node (node (lf 89464347826474012186542088) (lf 3506547) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551833775) (lf 68725987057755) (lf 1007735)))) (node (node (node (node (lf 145140366901257) (lf 8121147447) (lf 145140366901257) (lf 145140366901257)) (node (lf 8560081976655523119240) (lf 92369177608216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744825) (lf 53332690034767)) (node (node (lf 963870386017198226) (lf 141304358904033) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11215908654132681343016) (lf 126456320278586) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 57730333745161) (lf 6913040483)) (node (node (lf 8117414157133615939732) (lf 3309861) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023593) (lf 136355548954736) (lf 66524816023593) (lf 66524816023593)) (lf 14027448523) (lf 128108608659657)) (node (node (lf 10773348923201055662114) (lf 3359063) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 103916399665309) (lf 48934106505241) (lf 16175194319))) (node (node (node (lf 1433759) (lf 16712016089) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 98967321215016) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 123710025195727)) (node (node (lf 101715094446217) (lf 3187075) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959857203) (lf 1638472) (lf 3959857203) (lf 3959857203)) (lf 8560262142083443769540) (lf 15638241477)) (node (node (lf 10671579287) (lf 3211569) (lf 10671579287) (lf 10671579287)) (lf 106115288703129) (lf 62127843418185) (lf 136904835670185)) (node (node (lf 56628540137507) (lf 3440993) (lf 56628540137507) (lf 56628540137507)) (lf 35738356244511) (lf 136904298930329) (lf 62129856946281))) (node (node (node (lf 29139004465171) (lf 14020088513050138345532) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685025453) (lf 105565196386356) (lf 12685025453) (lf 12685025453)) (lf 125907840344261) (lf 9371954918371161129118)) (node (node (lf 120407194837147) (lf 3195149) (lf 120407194837147) (lf 120407194837147)) (node (lf 1499191) (lf 2064508) (lf 1499191) (lf 1499191)) (lf 13893198019) (lf 108203214755541699262988326)) (node (node (lf 106113677910173) (lf 3277113) (lf 106113677910173) (lf 106113677910173)) (lf 94905178124558541550665754) (lf 1080987069898670284) (lf 1941613)) (node (node (lf 1035923583082487970) (lf 3178857) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 106115691405471) (lf 104576584825607806998102042) (lf 141303419347177))) (node (node (node (lf 47832447049751) (lf 141304358887647) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702699) (lf 117659958689846) (lf 11879702699) (lf 11879702699)) (lf 118211393167559) (lf 141302345490641)) (node (node (lf 2214830101) (lf 3211543) (lf 2214830101) (lf 2214830101)) (node (lf 31339772813353) (lf 139652607492186) (lf 31339772813353) (lf 31339772813353)) (lf 14027432133) (lf 62129454243913)) (node (node (lf 6644097059) (lf 3195205) (lf 6644097059) (lf 6644097059)) (lf 68723570860085) (lf 103367511432038939215052822) (lf 132507057823949)) (node (node (lf 101716168335525) (lf 3187075) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588751548574) (lf 68725987057741) (lf 1007699)))) (node (node (node (node (lf 13423018121) (lf 7986798679) (lf 13423018121) (lf 13423018121)) (node (lf 1400875) (lf 105563317338136) (lf 1400875) (lf 1400875)) (lf 141300197728441) (lf 69825498701911)) (node (node (lf 18143619768341) (lf 141304224686305) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849709) (lf 139650460008506) (lf 132503030849709) (lf 132503030849709)) (lf 119311039013063) (lf 6913024035)) (node (node (lf 4228128799) (lf 3309863) (lf 4228128799) (lf 4228128799)) (node (lf 94300641436780481776779288) (lf 139654620758136) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 13893198023) (lf 132506789404841)) (node (node (lf 99517413499043) (lf 3490135) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138589) (lf 66526963769369) (lf 132507192058031))) (node (node (node (lf 1543675923) (lf 141303956185273) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 109962437656616) (lf 7315234859) (lf 7315234859)) (lf 6644392003) (lf 140202833862871)) (node (node (lf 7969822190145161576596) (lf 3260675) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959840787) (lf 126457259802696) (lf 3959840787) (lf 3959840787)) (lf 8560262142083443769480) (lf 15906676901)) (node (node (lf 14966579351) (lf 3391797) (lf 14966579351) (lf 14966579351)) (lf 106115288604825) (lf 12396716465226540220488) (lf 9150634525732254580904)) (node (node (lf 10847144912193109418018) (lf 3195235) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 69823350956087) (lf 1117015867454570648) (lf 62129856716849))) (node (node (node (lf 99516071190675) (lf 17249050845) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 119858847760436) (lf 15906349229) (lf 15906349229)) (lf 125358017413317) (lf 53332690051161)) (node (node (lf 102815008776339) (lf 3326221) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730989123407855654) (lf 125358687682646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5436448843) (lf 131407143297191)) (node (node (lf 106113677893785) (lf 3506491) (lf 106113677893785) (lf 106113677893785)) (lf 103916399583387) (lf 5839151123) (lf 68726792429645)) (node (node (lf 26940786663461) (lf 3375473) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117047) (lf 122610245001371) (lf 141303419314385))) (node (node (node (lf 87421443301523) (lf 140754603065534) (lf 87421443301523) (lf 87421443301523)) (node (lf 11745452199) (lf 126456051843126) (lf 11745452199) (lf 11745452199)) (lf 127007486173379) (lf 123709890961569)) (node (node (lf 6241361941) (lf 3424537) (lf 6241361941) (lf 6241361941)) (node (lf 35737953558553) (lf 136354475212896) (lf 35737953558553) (lf 35737953558553)) (lf 15906480325) (lf 66528037642341)) (node (node (lf 11476967587) (lf 3162439) (lf 11476967587) (lf 11476967587)) (lf 35738221977629) (lf 119311441649815) (lf 9298240007367613317292)) (node (node (lf 97318121824393) (lf 3416479) (lf 97318121824393) (lf 97318121824393)) (lf 1581121) (lf 139103322218715) (lf 679987))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ec3354d19877e31cc68bc2df1a2b283c689c9f5129934465078d0f93ea274a686c0890656030a685c089018534264cf89bd12a1341e03580509a0b26644ff89ea9a070c644154d0186da215267ec191059d265e4118cfc919b265c46689b30cd933fe0a8866c99fb01cc2b94cfb8f021f9a67cc7810da133de3c0887c97a31bbc5e84cf583a21ba2679c1d10dcd25c620588cb919625c2678c61f10d533be15e82e096972d2c4e44ced8a761f2a675c8130dde209a674c44d0d51339e1d982e0917327e445c4b7996f200d2672c07305c5338e15a82e099c301641644cdf86de102a66ec30d056e0dbc16348d591aa00a266dc3df16e7072c6674b4f969e235a45bc8b716e53366233857099af0f7c21949dd870221523c8c0350f2223a44d789dc90e30ee443843a9888613c422e43a7875200ac1d34c4b8a9e312a66ac32919a7072c10d4bdf874a2f7a668c79f039e1b8a667c32905d133360b186090d1d332e43e888107c62f02646c4831919332627e8458998b120466286e10b161e7c3ce8cc7812200f2662c00d0902330e37086e70f3e0752660c4fd08b932fe3cf87ea997b32ec55f8709149132ee37886f3147d32e62c2849f0b1532de098813d0861180e3028602996b148c28b87ea910b0f843d1888499671e842a387ea99630f7c4404caf867e05940614cad8b6a1a4a655c4790dc132a63878317105d329e31e868a976f1e7c5db4ca58e3a1b8a626c5951899328e4098c8899430c345f34c9f8fda09f43f14c9d9026209a64dc19b1933070410c4c9788ee161a64ac1c305d9324e4098c918df2209a647c4770b1132363ce86e099171bac4144c898df220a2643c58d1055321640b882899070f1461d4c8190261bbc4144c7f8e0e20a263ec1af0dc531ee386882898f32f644fd4c778f2a2eb263acc6d124531ce40e83bf10dd31c65e7857098df27d44cd4c6d9416265a635cbc713890f3e01a83cf12cb239c4ed896498d3119c3684c67862620aa632c811104d318e3cd887c985b142c6164beb866a30424d8c33517d523ae4d888c3806a230c4754c61876230ea62fc37706ad3176072836a8eef1ddc0184c5b8df620a262cc28306c5315e40888289257232c4954c5590321e34435492793ea249a629cc4710a9314623d8586989f1dec3f64c4d902a209a625c7770fd91df63bd877c98930f7c5f84c4796962502622c7830d2e1b42621c6970dad31061e982ea987f072c3714c3d87d20d9261dc61f103621ba61cc651186f1ebc43e4c3588f61b825eec1cb17b930ce142803c986324fc4b54c2f8ce230b6286886a927f27fc49f4c2b8b4e1612614c6350b09309e4ff89c68efb1df40184c2596d6248a611c9bd120124a631f8880919324a4464840c98430db41b24c1f9292282c4b44c1d926a240e4fb8902983721bc28a886c9833194401e4c17806a0344471890593f2241260ac7590dda2f12609c78910d53046156843292df0cc417548c9919225ba607c70d105d30361b88854981723244944c09900224f450589e8980f191c602c4d90bd5300e1c983649803184c4354bff8f3621fa5fec9ff13f9231646289fd10a92fee0e582ec97f32dac49e4bf787b22d825fac61910dd2fce309858497e30c841754bef8c96162a5f6c81710552fae156843497d31e043714be7902a20aa5f2c4db0bd52f8e465894697c30d04156821a97bf0e8c0184bdd86460bb25edc9cb12852f665058a0897af19242c54bd58bde215248ec9f312392f4e1aa8959919a25625e8c81310592f3e4cd89f5141d2f3623d86e6930327cc4c048bb806a22ec4714bcb88c21b9a45dc8bb125e08825e4c2b706ee0b1a5e3ca0b139d2f1634b86aa97871d6c3ae8028918f0ad45048a0f119a231c49e8969129a0b24205809f05c12f062938bae977f1ec45dec52700792eee11a87549773071439186e6976f1e7401e4bb58f261d525d9c81110d92ec62918baf851200f25d6c89110f9133e06e80e501c6133c0078229045e00c4265803c899f037407184cf09aa00c4112803c975713d42f44ba987da0fac01e4ba78f422e96445887c974701dc03a8b529743253c4eac9e713a92e7e06a8364973b0fb432988869737003c5ccc0e50bc92e5e1eb8364939723244e54b9580e60b825c9c1b505bd2e4629485e0971f14043a54b8d8c9e193401e4b8b861a20a25c4c88b170f1e5443f4b6d800e064c5b646038c0600c25c2c3eb06d52e0e3a6875504be13d40184b8196ce1d325bfc4d300612df63d68b7b8f5600f25bcc8e316ef00a45bac8bb11ad2dce45a800696e3136c3a94b6f800e2db601488b513ee23525b5ca0b12912da647089f713112d9e3ba877300612d9626c8b638c9a17825b0c38d06c92d7e40e83c510d92d763ac8b5b8702214a5acc47b0b052d5e26a844696ab217c4404b53836e06e45a8c007006a22e44fc88e2969f22ec5a6c8e300692d2e4638a009693110c3a54b478112161a5a2c6f5102620a25a1c1cb0dcd2d0637f8828967f2c944154b3d8dea209a59dca650dea299a59cc30d14e12cde5388b35862e28e2599cad10dea2b4a598cb3115ba166c55c4b318b22165455d4b2f94e6165453b4b2d965629c41868a5296570bec1808a5696532c9c5848b110dda2c5a593cb27160a1bd45834b278dde1bfc5874b2595aa2c8e56485911599) (ReplayFast.packedGroup 6 0x15440b18de09c0304bc08181689be3115c0184ded803605942da80c29b872b54564858d164a1664511801b195d327634b878315aa2b242c68b250b2a16644518ab714462b5c00d88430eb2271c62284610ad221ac5078a1113ea279c4e489e50d521f0c2248c6b8a5a12e24e3c9d1139e27fc50589c713be1aac3e281850516084a2bec32905d2072c5688c9d15aa38042be86eb18d620144208acf0de21bb455b8ad30b6616e41568dde98d715f419482e903962b4464e8e0315a915f6700857d15920ca46208c9d15aa0ba40e38ded15b2370c0e58ad1038606bc0368c6b1be220147028ad30e660ab4420842d0162201c086838f02d206ac2d9801f043938166f88329188201b417481af03962b4464e8ad5038e37b456c8dc30afa2b246358e01159e37244e889ff13fa381442080b11006025456b804f10861d641b2836d10a53816567832918820ba40e38c9d15aa37b456c8201085a0db41c98ad710861d644294e018652310464e8ad505d2072c56881311be2380c21982ad1c01380e4538e0195a637f63768d569be315f456483291882327456a82e9038e37b456c8dc303962b440d7806d18d610cc217828b055a0db456983930f062b5c4028843159e371e3ac8ddc98d7206419488a71152371c5698acd141e1e0c30f89f51336274c2b987fb0da515f61948c4105d2071c64e8ad51bda2b640e58ad1038606bc048808f007a003c6358ab70afa1bc46abc805159d15f61948c4101120ba40d781cb15a2327456a81c71bda2b640e18091007a023c0078c6b003e11f440c8d570b5215f45668df1106620144018807159e2b5c34b88431bfa1b4c4e989f5141e21ac30c8acb09aa17842238dff89fa117a6fec7810f062b4c15687e5043a1dac0d54df59b921f0c698cd31139d37c641e82011bbf10cc216810d02d1355e40c85830c26191c56588491bbe210445388051aad377e40c872d0e66355e5678ad30f06355c6e44c6b88fa206439b85ad1be221042c188a7113a20142908ad315ae111c56787830dda1d642248c6a9b870ca417481cb15a2070c0e381af0b1a37d45648dfb1446370c55b858f159a22a40b28841040210ca6e1c3291bea2b246fd8a23103e163439b8ddf10822b3c45386971b8e2b4c50787830dda370a6fdc58d0b26165c5668ab7115237e639b88409bdb22546f64df58b1a0ca40448091011e37cc511803d001e2b6423e88190b0618f428d8acd0b3a2adc39b8df1108212dc453889d100a11245698ad7159e1e0c3ac86ed18d5327619482e90386071c6208825193a16346fa8ac9164a16542cc8ab71446020400d8da302ca003c062803d08e2151425f8201085637de1c6839100d137d62c680890122023c511803d001e167c23e8acd0c7a160a6f9c091011e00f4007865108fa160a6f8c697159e114c6f7c4d7088d37b643f88811bd714a46f4c13f0079379e2ad8aca9bcb319c5114de3915615443f54c9d86520ba40e58ad11026070c0e38c41193a1bac59986ef0df22b3c55b880d14b6319c51180810036368c007803d08e2114c2a384ba9bc31ddc3f64ddf8652020400d8da3001e00f42388453097937763e28ddb90a637665fe89e09baf0dac1b181071705375617982fb14b60e342154dd3806a363c46747778ef21dda6e8c80315ad373e18682fb15460f4c53a4dcd8f4a2b426e5c6ab0d5e1a642274dc98d2e20643c186d29b8f229c44e88a9112a2b4c56b8acd15b2210c6c08c3b0f060ec45688dc583960ba26e1c9f513a61b4a6e0c2bd078a0d5a6dfcb5f10da36f61dc8a709b7736ec40e882315d136ee53b881b150d36e640a881714ed36de58a881b15c136d60e882f087ef11e437343f587ee00dc1fa4db3940226dc2fc885501f219b26d8c3cd1b5f18c44374dad80e6165c2ba4dab890a146429387e69b530f9c5e046098c0e18240184da78c3a19c428485709b4b05041fc4da387ba02141754da189f6154a6cfc2fd057a36761d982de93d727ac4004d9b8f460fac43f4d9987e222026cbc2b7056a29ba635cc6b0da5364e01e8ba91b2536561f88d938ca622025edc19117b6348a6c8c13d0b15363e4fb88e097b72f6c1634d8d8da231ae63586a89a0b200468285709b17221c43e83d91165362615b82c69ab3207c6ac4d87911221f26c2ca0110b1360e15a8b949b03210c6784d7f908621426bec2950f9535ee37686a89af327d44e44d7793ea23fa6b3cd67142135d61df8d6d856a277417a8d6c9ae7210c3ac8c451a7221426b8c499140235be4fa89849adb28046b5cd1305c135a64b989529acf27543684d658f4a21f26b1c7810e99358619f842a9abf024c6aec04f06c9356e230858298c7222c6314d598ae21b444cec9d51339346e2c78d1a9aaf34444354d55838a1b8a6a9c7810e9535462d0882e9a9f279c4f24d4d9a7a15c26a5c3b910d9352639487ec97470b845d182de91cb239401a4d478e1e20ba6a2c7810fd126ee4de89ba919b054446689969a87211c1bb88549a830c045f64c0d908e303269fc3e910fd34f663689b29a7716645f34d39978e27ea69bcbe3058d34d63e18d33941234c650589de9a5f31e442a4d2d98f221aa695c66d10aa34a65fe89b49a4f1c2c4134d25856a0b1a67cc46119f1340e2cf8d029a4706445e24d218dfe209a68fc1df0f8934760da86d29a37)) (q (ReplayFast.packedGroup 6 0x159c7178e4906da0e341c98a5b15ae389472cc57d14ea0ad45678823112a229c7268ad915a6288c421875900e60be44298a0113ea25044a682c71caf0b8c0c281af0429392604b857d14ea1d3c41185671c92389272ac7a70dc1392671788a91c9a3002717c0970afa29d43a788230ace1cdc712cad51b86209a70ac01b0981025e2be8a75012e32764068a5b0e9e208c7174097812e108c3a785670afa3574712809a812f2b3c64e857d14ea1d3c41185671c2a2b6404b857d0e9e29d44118e4915a622ac7214e4995aa15f43a785671caa29d441187b5115a392400d85b502ca03142158df7809637da72ac3931ca710ac6ae81310135025e567806d0afa29d4453889d15a62b5c42187591c9a288c04b8099001204c4403842b14b60db41c782b505f2214c0d58a01042a39464fa81af129a0b8a726c01b043a086c4038e4c9c9f37ec4038a230036087410d8e4d82fa06ac12d824f06c5392e3c1882307fe22744548ad7159a210c3ac8d81141e28345088e0713ea27fc4f389791392274c4fe89e513e62f146e488530f8a24e40dc8247052d38562be8a750e9e208c2b388951c29391e3d28886993b15f453a874f1046159c39287370e6a2b445698e470402327470a8ad8993b2b542b38c9d104d385670a8ad49c8f1cdc56a857d14ea1d3c4118e431c8e39265118599104d391e39b8ad50afa29d43a7882302ca39166ea88289c872b542b38e129c2b226c709cb25104d1d3e2be8a750e9e20344028a5b15aa0bec642474f95921d3c568847b0afa29d4709897f15aa205c70a8e429c4f10b42198391026a05a270acac91c2625fc56a874f15a21c942be8a75102e11ec72282a11c4e3852722c47b0e4a10b42198e31071a0e441c78131012605a400485a70356160c10a863d039200f2709cac90e9e2b4423d857d14ea384c71f8ad5102e390e2c38e418b1a209a716c7810dc1384e709842305422b243a78ad10e4a11ec2be8e271c5938ee0d782e29c4f16bc00d8087097e00f428d85829c272b243a78ad108f615f453a8e2715b220747188a231c76384c71fc5ad0b0d38ee564874f15a238c4511857d14ea2b6440e8e131bd71c9423d85ad0dce1b842c181c91bd538c6392847b0b5e006c10d84bf0392161c2c180870a3600f2713cac90e9e2b4444a8e270e4a11ec2d7801b0436072471d88770b051d3e2be8a75104238c43a74e3d904206dc34f86d29be31cbc2d7801b02be37c4260496588ae1b021e8c7850f0e00d44b283d09beb16bc00d80c10186014c21482cb030a08723a7c57d14ea20845648df514461d3c4bf8e139c262b52711ce0106c925fe39b85ad10811d3e6fa8acf0e9e15f453a882112fe388c56a4b698a7e2da401a4e3b973a30644434e37846a0d8a715c5290079389e447889b1802382e1c6880e98030d94700842a92ff2b2424685ad112a229c44e8ad915a62b5c3c188430eb216144bf8c009beb2b3c3a78ac9091a16bc00d80c302b2382c7138ad71bf22b54715857d14ea20845648df515b222043288b411b260bec1508a5b071a10b2705c5af0036030c2be86c3085210947058735043608740be81db04fe0d8a705c5af00360304061810b084a38dc56a8ded0afa29d44108ad31c1622b45a082fb1c73202c52d4e0b81860564060857d14ea20845a082fb14b62d8402f8e0b0b0938de40380691c6b01341b2474f8afa29d44108e310e9d38ce0c282c69c63203452d8e2f900a386c56a4e2d9aba024c712c13706c938261b684231c491d3e2be8a7510422b3c7048ad50e9e3852708c78310861d643e2885305160db4216474f8e9e2b3c7088ad90afa29d47048ad515921234043801b1c4e2b5c6fa8e2b95a60ab439a842d043a086c1c6838f1c5305f40d54e27803616bc1c9842d085e0a84153815f007a00c423b85410972114466084ff10c937d62be8a751042210c3ac8df516822b3417d816514b60e34217474f8afa29d45678e0915aa1d3c51183070afa29d441088289c4b0b1c0c282149abf04c42128d5e9c47208470a4e2195960d8c1b284cf0bc131ae30985828e9f15f43618ac90b5e006c0418c6b15a60ab439a821d043605f400781db08e609fc14384bd097e0ea43ed874e9beb1e0c410897f10da21ac5a0882705b219946fa4c6b959e38442be8a751c122b544108c6b15ae387e4058e1d94b6386e17d882898d72b6456485af1042210c3ac8c6a9c232b247088e1990fe220470bc65316f938462be8a751c122b544108ac91c2238565118e13860e20a2708c89915a615f453a8821010e020c5a082fb14b62d847058b7d110d382e3248e0b02be03a2707c649110d383614581af0425382e44c8ad30afa29d4328803d054237545a04e0980da2084564848d03ba1cdc2d68841100e229c44a889d1152296c5698ad915ae2b343c188430eb231ac51182f912fe21b443583cd0796184c31080350b06238423089f7188a35cc46789cf0cc6197c00c8a0b11fa02a24bfc7830d2e283c5088e0713ea279c4ba89c913a627944fb86a9188a1f0c4bf84370a1211b2635c7830d2e021c00d808318d621ac309858308c211dc2398c45007a003c0e089c698d71e0c34b8a0f142227d44f389c913a627943548c450f8611242308c6a9c0f1e0c34b8a0f142227d44f389c913a627943548c450f86138c21b844e9c0b) (q (ReplayFast.packedGroup 6 0x29d41628ac91046006455b880510822b3c403875914b60ad44718985159a16dc511801f00e60be44dc836d1bba0a2c6e949b9885a0d8c14582a70f8a25244f18e510431261629d8d351b01238e2be8a75139e0d0400a880714b60ad44018ad7100a2b3c3ac88410b1a31ac56c8843058a2b244118019156e1e043c587830f122b4437086e31bae11840d781c5045a06ac4c28acd0b6e288c00f807305f2271c10e82e30c620a2c4a5894f006a27fc4f388e313fa27944fc88530f96235c1c483870a6e00a24c2c8430a76187c4dc836d10a6280450189f513ce26144f2849919da00446a6c28b043926e6216842f051605143e5867113ca279c4dc4c6b802a0b145648019156e15f453a887f100a2b3c635879515a5341e09a843298d721fc6358dcc939f0d0400a880315ae15f453a82c51592208c00c8ab70e5a1c8c3998acf15a22b4c2338c6b15b231144e889cf13fe282c4fe89df1c2131ae233869710062b5c3ac882310fe22043c08d8d0da2273c50589df0f86184c233853b09262b346ac86391bcd00562be8a75058a2b244118019156e2254453889d11522b645698ad7159a14ec00a8d811422279c4f287c3119f1d646ab4015912a2b641628ac911522b3430f8019156e163c4538ad30afa29d4411834103ba1e043c587830f122b4439186e10dc611840d781c9038a201c52d89c71446233c00a49c7856a208c03982f905c634242bb48cf912a2b644548acd114e2b4c29d858f113a2b5c421834106da0e3c2118805159e06ac3ac821d10a600446b8466997fa266200ac461112a2b644548acd0c3e229c569853b0b1e00540078e3506ca35740728833017e2b2c0a2855b1a9a19c200ac09d08c211fc222803d0e9604640ac8757006a10ac470828b13ee1f2c46789e3002a27d44c28498858b0d0400c8e21100a0b145698733055a210421684330b5216c4403838f1c020b7600f836b12920872162c3411c422014567880315ae341c00c8ab70afa29d470c8ad910861d6472682c5108216a456686690a760db46ed42c5803215f453a8ab71a0e388470c8ad90682200c56b8805159e393400f8a230eb2210c40e8723100e2b4452d8697058a2b342d48c6b05ba0db44298a0111ff27d44e489d30d52123c62242dd8d2e10b421782a10402057401e89c70c7a356c62242c58a76167417c8697103a210c3ac87c313c627844ef89f513fe282c4e488ff13a627f450486ab1b92214c428886d10d60b1433182dd014d393640e8341100a2b3c2d888410e46200c5688ad718d6210c3ac853b159a0594219842f05160db46ee4e199c4238626edcddb0f8538866838019156e15f453a8895114e22744548ad915a62b5c566881d0a76210c4028acf0eb21f0c4f089df13fe282c4fe8a0910a62144435836d0bda17bc3098e2098d7355c42187590f86278c4ef89f51416274c5048c4508c231aa683c3410f0239342bf8ad30e660ab43f2842d0fd60e441c784fb006115fe3c0887f15b20d043c18ad10e46210440386e10dc616a42d8857f1bae12040e2866906be003c1c88d069c9b1e0400c8ab70afa29d41ff81dd112a229c44e88a915b22b4c56b8acd0f161e0c3c488430a762b4439186e10dc6120c24081c9038a00f40078119011a037c403803500a220141b28a5b11c2014c567836d056a27dc3ac893510a6280450189f513ce25044f282cd0f96064c14b4e439086214a71dc697159d31ae635886a92f710dc4bd48b99172001a6fdce23086125ee3e287c3052e138c49d844f135e25ea00cc57d14ea00641a08ad5102e0bcc4144df78bda17825cfc7810eca1d3411687e7046615342a38031173e00f25bac29700522dd449b4ded93e625e264ec7810f062e3661a8ad092ef09a413382de803315f453a8c9d003125464028ad48e9f27e44bb46699c4610ba04bc01b1bee37b200ccacf0afa29d43a788231c86288c4a8801915aa1664183882c80330ab456982a1051615f453a874f00e6025c411848d0e6e37ec42088030b662b5c566875900322b6443f88810f02184c5c687c51596278c2ad89f5133615ca00cc2ad15a60a2c41180190cd21e043c186e315a125462be8a750e9e390c5118097104610b41c68a5b05f2240456a8599105924062be8a75144610b41c68a5b05f20ad42198145071e0db403988230e6e393c4208dd30b66004470080a906d624044a489bd042a254471d4e43812e15f453a874f0ace392c7218dc3104634ca721c0971c96006c2be8a750e9e208c7218df78b6a05940628df7085d392e39b8e2f8b722102712c7371c990136026810500d125260bf81aa91fb006c05d4097812e15f453a874f1046159c4a488fd159d2fa60c083629293252404b857d14ea1d3c41185671c5e2fa47124e359c6a003a699c82715a92fa61568ad308520a2c411848d03ba225444e88a915b22b5c5668e4b0eb22b4472d8a2300322fa4334cd811a661f1200cc0730b26210c1568ad30516208c0ee81af100e296c15a82f905c6252c4a7801913fe279c4fe89e510a219a43e54e5b803616e40614e49908a17bc4284dd3856a087410d8185035e0b1c5fc82e2929315f453a8e49012e1d3c411856711fb2014712401980e6187c42188231292254c5058973136623f450a8671015236046d8853300321e2c6e94e49812e15f453a874f1046) (ReplayFast.packedGroup 6 0x2ccc375876506c61d2c3f38233045a145c2a6803d02ae00c26f5c89915a6398c2128e648e2300544538ad31cd2229c569889d15ae0d0445480150dd6201456786ed15a23894600836d071a296c72c8ac90aff37ac23d8e3e81bf005437587810e22037c15682a715a615fc56a8b330e161bfc55b8acf1ce60e4401884570ede1b040fa86e29ce70a844eb4e71820610ba2bfc781002a1bac2be8a75068215fc43f8ac915b21e0c568880510821b8c3708807159e16340d7846114b61c0455b8e4b0b66288c5668a098c3e271a06fc7110f02005437580df07220e3c01889b915a6282455b8e338e161c0469dcd5715a9282600a87110f021bac06f8391071e00c44dc8ad30f6e0e3452d839315ae15f453a82b506da282456a82fb0dfe2b3c22b887f15b2210c4298a010ede27d436089411c6528261a0857f12032b244028e4b1201037e3888781002a1bac216834115aa037c55b870b0e0a282456940df802a1bac3c08711085a0cfc06f8dfb1bc62b4a06fc0150e2210b41a08ad50f020cfc43f8ad914460bcc3758dfb01be34ec5644e6f8f02399e3758ad116661bbc504c7e50eca2b3a388c0150dd615f453a871115a60ab444c88a711562b6456a8acd103a28241c88425071e37540188e67156e166c4154e678f02153400c87e69bcb11ec25b4a098e222b4c4538ad511560ab43c080150dd628242468705159e1d9464ec74b0fce2e7e28b84ef0aa5282655b8781002a1bac5048ad106c608cc4eb4a098e222b4c4538ad5055a005437586ef173e2b3a388c781002a1bac38882a10846398c56c878315a2259456a870b156e275e1b1823511c21b824b2c6eb0dc61b845f48e6911c311e423a89ce8e2300543db87810dd615f453a8de506da0e341c98391084a0e3c52d8ad700620ad47328ad91086214c50089f512821c4438586ff1baa0b1c55b8acf030a1dbc4b247119bca0e4c56b80150f6e0e3452d836d0f0210947328ad91086214c4fd8a0b14121e243c5857d14ea207420f8ad511522b34726803511c227dc4eb8e670f062b5400a86eb03ba2adc3888c9d0d4639b672c8ac89ccb1ed400a86eb0afa29d444a889b15aa2ccc3858dd5156e1b8423d8e5395922c945f34de58f020054375857d14ea398c56c881d0f062b4473280df11522b2456a8de5067e0cd45118a5b0b32319a6f2c0150f02398c56c878315a239944548ad50dfe2b3c3858ab70dd6037c2be8a75103a10ac4068e5302ca296c6e18de49ccb398c3da80151cca2b5445686ff1cd720245674e65802a1bac1a0842b0dc61b840e48e651cd32adc733c7011aad399623c803d025e0d92731c7b5002a1bac44a8ad516661c2c55b88870dc61b840e48479007a394609d83649c3b156c564454380aa029a00cc7690ed600c200ac01515aa006455b8543067e288c2d0833514b615f453a881718cd2f0e1168362969f210c3c4878b178639345a78e508a87005456a857d14ea205c70e8e63159a005456a85430afa29d440b8019156e0e342178165144616844134e63802a2b542be8a75102e0064730c67f156d363e6c780349787210c7268e5d1785397e31c888091c7190c44145438afa29d400a8ad5102e150c5698019156e22ac4714e5d8bf20e2442a4e5190a621441c483870bee00a2727c27504e60b7a726c3cd1c43188c43745438afa29d400a8ad5102e006455b8543067e0cd45118a5b0b42319a5e1cb4f1785384602c83890591150e2be8a75002a2b5440b8019156e150c7084dcd81fe0b222a1c01515aa15f453a881700322adc2a18e20939f386401e42d9902e278c4ef89f51416274c504882917660bec16c8a5b1b9220345674543802a2b542be8a75102e150c3ac8dcd159d19ee2f08aca8a87150c4e78ad90f6a005442788ad01be210c56a857d14ea205c33d828b05421f144f189df13ea282c4e98a091052209c5d9886b05f60c1c16c858d0c26296c511880d159e37245688e458b0616142418e35810e00f206fc7810f062b4437086e3090612040e481c5007a003c320815d01be02340a14543802a2b542be8a75102e006455b85431c432b5c45188e29c3331ac1b248dd805226bc46e4543802a2b542be8a75102e006455b85431c232b242ca88269c17214c3e28243052d357e3138d5d8ab615c22a1c015139e2b6442787b5115a35744218ad50afa29d440b8d5f05160a8415384290422382c38c8acf0eb21f144f089df13fe282c4fe8a091682209c428886b05f60c1c2c685ed0c26296c5118caf018a1a3403180870062150c01e4e0b802a2b543da857d14ea205c00c87391b9b203470e4d7182261a326afc015139e213c3da88ad15aa15f433dca75102e19ec2128e449abb15f43c0878315a21c64705867b054208043748483090200f46eb8365046a31ae06f800e8cf710ac33d868702ca357c2c249cf802a2b542be8a75102e006455b889b11c72b3433fc59b104d0b162f78aca802b00642be8a7506820b1400a880315ae273c6358ad911c62b4c156842d08660db41c8838f00622b2441182ad1372210c5648341108219fc50689ff13fa214c3ab87ed0f321e5c342803d02b216f233fc9b90f02210c4358d810c26189c5668acb0cfe1a142f084f50fd9356e34287ec93731f9427d87ea930b203452d48e3868200544018ad718d62b6442189cf0afa)))) (q (q (ReplayFast.packedGroup 6 0x2b344518ad710861d645d982d9141e23fc3e1441d8dde207433f420395a200541ec8ad901be2b541e98a75091a080c56b82dd8dde207470f4203802a0f6456c8ad30f061a5c56a86ef07a629d440e83d507ae00f428283b1109e210c3ac88ad17660b643e18e070cba283c506897913ea27fc4f989c913fa2634354885109d214f206fcad1002a0f4c53a83d915b220741d883ff03ba229c44e88a915a62b5c5668783108621b45078a0d142227d44ff89e71392274c4fe89e51aae025e4218783103a1bb46e486970eb22f1462281b90f861aa442982470a7625ea00ac015012e2adc06f82ad1c662b4a06fc097156e037c5688675002a10741018097156e037c5688675002a1bac1a0842d08662014403838f159e1c045698bb7025e056416e4203812e2adc06f8ad10cea0054101841d95aa1c2c6004203812e2adc00a8d570e0a1c0456a88a715a5037e00a86f90de234ea04bc425012e10841c68a5b07262b5c2be8a75056a0e3c1c8803106da1a1406f80150dd6080c567880508ae2b54388881705f62b6420e847b13ae1dbc2a586c11bd6061469b441d88ae1b9c0ff81f50f99080e04b82ad15a6109420e838d14b60e4c56b841f0d0a19d406f80150dd615f453a86ff15aa21042d98acd12ca1e9456c4097883e1a1433a801512022b5404b8c59159d025e20f8685120210941c7839100620e3452d80150dd615f422b8097067e288c53a8ad505f6205c101847b1c7e2b22101c4570dce07dc10187cd8d8213ec25d4097883e240421987cd084a0e3452d857d14ea2b5417d838f072200c420f8685002a1bac04b815d0a962cfc23d85a7096d1f3620f84330d0a2404212838d14b615f453a8ad505f6205c1c889d708f638c40b48e270262162a267c84315ad109633a8685083e005437584250f262382212c341085e210472585b31c45107e3428675002a1bac2be8a75099e0e4c1c88425071e108c0188bcb15aa205c6ea8dc3159e115c20f8de10faa1f3436089d708f61b9c0fc84ba883f133c1c8838f0062005406f86750d0a0db420f842307262b5c5e5857d14ea2b5440b84251baa370c5678457071a296c15a86eb1136152c56c8deb12e6251c70486df190e12da6f5c843102e281c50a885517da21ac2f6858d0c261a326f0c7a51159370e56a8c598dfe30063c98ad29797133c1c98ad7071a296c211841f06da1a1400a86eb0afe201473644cf8d0a19d43c984ce967f2cfc53a44cf899e23862be8a7515aa005456986ff159e374c33a8c5906ca23841b14b3f81322cfa470c6850cea15f453a87a7046a00f4470813b026e162c59fcad5102e370c41547118d0a1e9433a44cf912a229c44e88a915ae201456c80df159a15f453a881d0d0a15fc5648d81141a27fc4fe8ad3108619d456787590e220a8442885ed0bde2b2c1b28363099e038c71585e09413006c0624965856a20742c685ad0b722b24511861f1b0201cc17c8a0f13ea25344cd82e30aee06bc5e54711868238946004685802a1bac56886850e220e441c7803112ca2b5459986ef055a15346f08ace92cb1bac6fe8ad3055a15343b487ec8e231a1456880150dd61c4456a8b330dde0ab456784311c0a10b419f8dfa8e230d046f5842c8d0b15f453a8ad1104219d406f80150dd61a1456a8b330dde226445088ab0f9a2b3c56c8ad7159a374c421871106da0e341c8838f14b600c415a84570d820614163894712e6281c50a885517da197c4354711802a1a1456a8b33115615f453a8ad110421bbc5678dd313ae19d43ea82ad0afa29d46e98acd002a1bac732842b1802006c6f881a304391a165688e03002919d600a86eb0afa29d433a8711156e2594568887f15b220743428ad50e161c145698acf055a1f946e987eb0eee0e44218816313ae32346d04685956e1bac1a0880510822b3c370870115a60ab43f287eb08661a1428c8da092cb005437586f70df21bc45698ad5159e0ab43f283410eee0e4421647118cea0054375857d14ea25941c68a5b167e0ab420e871110fe2b6440e8a0915aa0bec61a8ac913ae025c5118e3f8b3220aa504c97f1082392c564858d0b66288c37186e1159a06bc2308a08967f25941c68a5b0afa29d41c78391006219d400a86eb13722b4c388887f15b220744808ad50dfe0bec5678c3513ae115c37186e1039211e401e815d086607dc3b786c093af2cfc56a4901868225fc4804965802a1bac4b282ad13ae1c424b2c675002a1bac216834115aa275c7334675802a19d415682a108462b4c71f8e75156e1c2c4b28ad49ceb00543758e3f0cea108c4eb4e3f8cea37ae156871195a600545688b330dda34ea33ac0150afa29d43888ad5102e19d455b870b0e0a2b4c56788ab159a166c4158dd385f6261233ac57d14ea1c4456a8817002a1bac6f58e3f071a0e4c1c8841f084a0e3c52d8dd5006239d46e986749cef0b1c6f2c9f51281374e56a88ab0a9a1f9c27f882b0b1a3794592467595aa39d440b86eb15a622b437f8acf08ae152c1b68b8304661dbc1af874b0d821b8c370851f03f200f46e984c100da19d40a14e758dd62b4459986ef0a9a2b3c739c7770fcd38fe71f80150dd6275e37181c913ad39a63138aca9c7f15f453a871115aa205c00a8b3311562b3471f82f31ccb0cfc731ca231cb3167c4154e3f802a2b443778acf0856) (q (ReplayFast.packedGroup 6 0x80c4058a5b056a0bec2be83f705b915f640e857c8aff120c374420395aa025c06f801507a629d41ec8ad9103a0f541eb803d07622b5c42182031766283450889ff13ce27f44f2857f159e1c646e988290e16395423c8ab68aff1bfc3ac8b41104e21443e183070b1a17b42968a2302ca1a52101c01507b22b6456a809707a629d440e83d507ae00f42bf8097002a0f6456c8ad715aa0f4c53a881d07aa0f5c01e83b107fe0d3c4068acf040619d455b45e78d221a2c0b285c085b30b0c56a8ad3012e00541e98a7507b22b6440e83d507ae00f41d882d915ae179c4058a5b056a0bec20f83f7941e27d44a682df105206bc375870b07ee2ada20fc3b110da212456587a7083d179e40e880b0aff296c17d857d99161f3220fc4d90e961d545b383610c0a17a216cc65d15aa025c00a83d314ea0f6456c881d07aa0f5c01e83b107fe0d3c16c8acf0e32374c4eb84831ca90b6640e86ff04063982161cad3012e037c00a83d314ea0f6456c881d07aa0f5c01e83b1100a1c8c4018807159e210456b8a5b0586210c15a82d9159a16dc2d48a2315920be403982e11296254c4ff897313fa2854428886d10de17b471686130c4e147c33d42d995ae210c5678ad3103a0ec42f3841f13ea2adc4cd87010a7615fa04bc09715a2037c00a83d314ea0f6456c881d07aa0f5c01e83b105b22b342a488d715aa23fc470833f082a0cd45118a5b056a24042be8941929a0b8441580730b1a2b2431e869292030ab440e8e6f1051238647f801507aa0f5c01e82ad07a629d41ec8ad9103a238441486eb0dde1c443bb8ace91ff00541e98a751b9e0c1c52d8a23071a05944d848e18722058c21a48d7855a0d04402873310821c4440385b70b66007c10e821b04ba38a216cc01507a629d41ec8ad9103a0b641798341067e398c56a42d995a200541e98a7507b22b6440e82d915ae2024401880b159e2b5452d86ef1c35109626c874a85b3025c1568ad101be00541e98a7507b22b6440e83d507ae00f416c8ad5084a2b3c6e9872b10561c442cf877714460e4444ec15f0869109656a865d084a33ac2cd8ab685b300541ec8ad91086025c15680df07a629d440e83d507ae00f41d888050e6632d440382d910da28344ff89fd0e221d5c42885ed0bde2b2c2f088738a52146c3f547118fca14743f642d9855a00541ea83d7007a32d41e987810fca1dac5dd81ab03b6085204bcad115a6037c3888ad5012e2b3416c82f3168915f64fa8a0f1766210c16e8ad685b32ccc568801515a60b6456b8b451b9e38e216ecbb310e621243098acb09b217fc2f042d9802a0f6456c878307a629d442182d9168a373c1838dd314b6288c567838d02ca1d6421a828b0f89025e5688ad30e222b54599801507b22b641e98a75012e2b5c2be82dd159d15f600a83d915b20f4c53a8dd30af9025e00a83d915b21e0c1e98a7507620ffc0ee884317660b645078a0d13ea27fc4e489d313fa2d1404b8dd3159d1c4606f801507a629d41ec8ad9103a0ec41a08711156e25fc72587371592288c42080731006201c2d98ad714b62b3415a85e705f235aa388c805159e0b0c6e886970dda00541ec8ad90f060f4c53a881d0762210c4368a0f142227d44f389c913a627943548c450837123c3e142c38eb2374206fc0df0e222b3a06fc015083622ac06f871f05862b541ea83d7007a0f4c53a8dd3191a394a388c01507b22b6420d88ab01be1c7c1eb8bb705862b541e98a75103a0f5401e8c8d0dc22c9423c8ab70e0a209a20dc01505862b5406f83d507ae00f41e98a7508361c646e987111ca91f36716871188f2120c342cab7159216545f3441b95a62b3c20d8acd069e0ffc00a83b107a629d41ea83d7007a0f6456c80df05862b5456788a315ae080c55b881d0ceb1bfc5a08827060e16342ca8a23159218f472242038eb2210c37f881d03ba123423c87251c5a2ecc5078a0d142227d44ff89e7139225344fe89e510a2080c27287c288370b0c56a8ad30dfe005420b80df08360f4c53a83d915b2207433a8e608cff13643d3874a8ceb197456a86ff103a2d044138307164a38c451142c3900a0b0a2f3c843103a28045078b4f10d9107e23c8e2d12c90b0e4548acd002a0f6456c88a715a6227456b83d314ea207442180df0e460f541eb803d07622b3c3ac82c3156e1c0429d841f13ea266c2bfc57f1a6a21b22bfc7811c5a118428f84830a4a2b243aa874b0b1e187c1b0822d0efe15c4280855b0bce2b2a20fc9e3141e1f0c61d8e2d09062b22161c8430e460ec42bf8479159230ec50689ff13fa21442f685ef15961b845d88b9084071d64428885302021f14121802911b6235c46c89db13f227cc4b1893712f20e2c7058dcb056a0b0c4bb40df802a105c1e98a7507b22b6440e83d507ae00f41d88ad101be2b541018acf101a374c52d857d0e56107c6448ab6883f228456b884311562b3415a8ad5103a151c20f8a0f13ea25044a682e1105601b4592859f1bea288a2bec81d166620a2101c01501be2b5456883d314ea0f6456c881d07aa0f5c01e86ef040622ac5668e61084b2b3456a87350a8e33ac2c68b250b3e11dc5118421803612fa20fcbb3187621bc3c08ac90c26186423b841d95961364295420395a21a5c06f8ad50dde00541e98a7507b22b6440e83b115a61e0c1018ab7083a) (ReplayFast.packedGroup 6 0x250c605801783d607a424b80169d87283c4db890d1d862d32763c82b15a93b1650789b71212240c46d890b0c423b0e61681530ce13b06499822097a7392c11f8bd312793afe6288c8d186a021c3cf803c9d7b16c47314ebb900a2be275cc731108131c63178c7118a93ade336886b0cd60514286842f0866363c12b890b075a03bc0a94e9b8c423a6a75ac71d18693ace34d869911713ac639487e49d5f011c03e4ead830208da5f9c94b141a0b84437806d17e53aae1a185b11d532404044858505d6191c753c3db00793a9655a83b3150d3a8e0448c509d43191c01e4c518b5e314274fc48300793a7606385e49d3730b43354e9986860cb450d4e978b5a130274ac22b0e993a4e1b7814908153a4609a84309d1f0b2407983569d1b2414497822106b601040684e6b95aa0c4473544eb83221a5c47f878f09d53a2e0a9866e9d1306443574e29942a232c506895b141e379415b83b906de38a2743c26f182d3a0661d8e8106ad39f673e8a5a9d0b11ec38e8e838f261b82740c961142939fe57d878315f939f673e8e7a9c970adc7254e7d94820c4456b8e6b90521c1c7354e7b9cf22b5a5fccbf913cd39e64018ad49ceb14ec2ce866a9cdf158c45e4e6d862231fa275c6ad169a13ac5bb4e679b6220a2732c70f1579398e04485849cc315844d44e5b836606c45a845358a6a19aa72cc32b1c9b02241754e4b86e639160c682c69c7f2b34719c58f156d38c64658a149ab3119c6ac4e2d852a0c242044e2985920d5c16c840b01e2010408d80d100b623c44834e27941a21aa712c7150dc1388e28c85529c3f0f241e38b789c37016c45f88f29c1703345b74e0991e22362703caf915be18545764e05909a2b2a4e0c2951381380e56c881b159137f6586881b15bd37ee425884d15ed37d65d889a9141937c60a988c1121d37ae52f861514b937865668acb0c2a2b226eac7a515c1374e48681529b871a646e14dcf948237261888a5a9b871a6c5a84dbd8ab615ca6dccdb9062e0c3451b4db9947a0c4452b4db19b620c141888a529b6328dc17d8a389b5b0c4441549e786de279a6d1cda31b5a2bac3138adc9b5b186430f8ada9b472c0c574861515ed300615e82de979730045e54d8d95fe17bc5794d818ca235ce329803c9ad7146c29284be9a770ecc1b884089a6f08d46eb4d358a7214cc5bc4d2399d62b82255c4ab095e1f9a68ccd1914720c6c50d4d19860e0c1450b4ccd904e204440b8a86996b0a0c14381829943073c3744c9180321d2a644c03b0a421d544e18236990f1c743704c839b72209a04cc13f013131660a8866e988b14942454c0387720f145384c0190de2ec46de4bdb8276039a5e5ca8918e629ba5d8c81d078a21ba5d1c0370cb12e463e787d70e952d7e4238843153d2d3e3fb87f90ae62cfe68482e293e727cc59f859b0b4228a259fcabb0b3e28824f9caff1462167456149ef93e627ba548c7030e1a2c2217ec2fd14720bfc50b42fd862a0bf450d4a0b95f2167c51549ff944e01cc53c49f393e62b742cc8a2893fb023c17549f9908a211c54849f7856209644fac24d0e9927ce2c8859f144927c63ac8a6293df2bfc5728593146127b61bb88470eb227a4623885293d71d2c4e1877e834f05fc0d349e983222f224f3c2b713cb0c240c882c693b70ecc17e84089393136c22349c38e96094c3aa49c1904227020d3c24f034d270615e83b305fa06d416f8c1f081126fe0c78bc4937b204c4e449af8de62f6a4a9c6ed12a5259e1e98c0287ef09dc1fb402992ce00a2003c967000d24864b38920806b26bc01a48d3935e234a46dc9db11b523064ed88c0917f276c45f48df93e6237a45ec9f3117924564f9891491f327cc47c48f193e623c2468c9f311a11a864fc86a0930f27e44c3492f93f224ba477c9f911dd24b64fb892c923327dc48c48f593ee23d24c9c9f5132526a64ff89ea82f727fc0bd49a793fe26a24adc9ff12b52646505899092e7282c4d3496192e625824d5c9bd1355267e4de899e900327c4400499593de20024c9c9ed100126464f488008d4326fc350491193861a82474c9c10d4115964c9856491cf26542b248df932215920bdc91102f500d6474803491b7239c01a402991be00a246cc8d90051230646d8028800f230400348bf917e001a45ec8bd000d275e4108ba293a71bb46b948c785f2231a1e8c78307a127262ca8c909337207468c498d8d2e36324bdc81d1c9925e640e8db092ef208c6d64965903636024a9c819188921c64258870929b212c6414949868a392a4a3c6ed1b9125061a28e5a92030cac6d148ff8de6348a442c899110923864518ccc91af164465048b590962d7a3e6c84316b519d64218bb28afb093c4a444cf8b52160a20fc6970d3a1a7c0038197116a27dc48943f7849a0aca16cc1510616102a161c1150c22080e01783ae81bf006c06140978a8212e200ac01507aa0f5c01e80df012e080c1568bb70e3e1fac28c86e084072b4c04b80df002a0f4c53a83d915b220741ea83d7007a0ec410182f306820cfc20a833515aa288c52d82b505862b3416c83f713ea283c436841f099d0fde4a088290a8a0b763858ab685b32b5417987810f9a1c9410286e90a32120c29285c10d250b0e40e8e5884072b4c04b801507a629d41ec8ad9103a0f541eb803d07620b0c56a82d9159a))) (q (ReplayFast.packedGroup 6 0x184c75e8da2921b29045668005069e39f45af890c924317bc30c891b9a86244663c886e921b243456585ef1a8614be2978a00921b2b2c56a85ef0c32350c4fd8bd91056315c435859b164a1bac37d8781171a2ada002c00515b11876096861d1699241e34b86f30d5907a609281e891f709b41104005800a2b322fdcde512b9005e2fd88c11359001673e800514820d3c5af80168247237409148f5856e0ddc47a45358b3e319a091c1e9126600cc11040178b8a0adc1bb85130a6a0bcc17b8309061e29d45518a231d562b2430f8c3b141e28346f28c6f17fa256c6a18e5d10a60d5c2fb86a111aa230446c890311e6005c2c68e331aae21043ac873115a5005e00b805b01a20b3409181870aee15cc21e88bc8a6b0adc1bb853514ea1a9447ace5d140227ec6f289591d1d1a962e282b706ee1a944378a0f141a37946898bfd12b60b846a18357024617dc0f446a58b8a0adc30f86a511a22b245fe8a230b622fca29ac5c5056e23d461d886f0a6a23a446848f58a5e283a474ce5d188e3842468c6210c460adc1bb86a5140227ec6f2895917b20b241ab835510da015474346a58c42188c15b83771a86214c2fb86a516ee23745a689d911a221b45078a0d1bca256c0f4835691a30adc1bb826f0f160d543b1895d1bca27a2352c2b717a5150e704805a8a6b288c16b85c50aca2b243098eab10de38a4551451395aa0c444158c570b3e166c59286eb0df61c345118ab715a23afc5694005800a2902284ca05047b26ec336418d8bee14d203cc171047a0882002c34f1cfa2d7c2a18005061e0bcc1dc83c506ee29d45518a231d562b2403c858d1c6621046ab86eb0e621c840c88ad315a21d645e28b4b10a501e630f83b915460f141e383c907620adc1bb884f069e142450089fb140a37946378bd9137621ac75b85f70bf21a940c682cd0d8a016c47688f51b1e01e428985768d8b00fc2af85728d4b2ddc47d8b4c8a13187c1dc83c5078e0f241bb8d431cba214c2fb87570d422ddc47b890d1d862d340a98c6f0d4a284c4dd86711b4e14242af80790aed1a96362886a8d431d846ab45439cfa0d3c5af800506222b5224bc8db0d4a23cc000805a808f06341664005800a011c24b852f9bca27a46ab44978b8a25745008a0f0a5e350c4a1893d0cbe302c35040478b8a011c2a18377056e37941648e111b12061c72583c7079223a44fd8a0512b22f644dd8497078e0f2415b83770bee2342474c377056e379470889e91c9636241e383c91a86214c2fb81e911aa23746c789d90c4223a41ad8961142a21ac3c4876291d3379470885f711aa24b445dc1870441150e6f28377056e0b241e285c50a8628144dd88e90bf203dc45d866c91d3150c50289bb13f62f644ac8de51c960ee41e383c911d223ee3108e9b185a17dc6f8867091d30ddc6f28d89030e0adc1648e4b0d49150e1bb8de51b12061c15b8e4b07720f1c1e48d431cba17dc0f488d516ee24b448681531b1e1884110835b12be25844dd8a15185d011e2e2895d1402283c2978943127a25146058c23008e350c2fb837710a639742e285430d4321ac1bb88530eae0ee41e285c50d421b1653a8aa3065a1b12350c3c70792236c5a689090d411b163c0850518aa1e245688ad30e361b843f1874b108213bc24f85528a870f1c1e283c9056e188430f866311b62d3448488fb16ee08fc1ad80d11d5e150a023ca011a8617dc1bb88531cba011a350cd430bee0ddc4298e5d07920adc5bb818d047e1d84122835b01a20124000800313221a8436286cd03d5011e1dc83c50b8a29d45518a23008e3aac56448bb8c26187c2b2ca7514463af4564452f94021592002c377056e00145008de5059236240c38e4b140a26ec4fd8bd912b20f1c1e485c51d8e2b5462b852f0e1a00942fc80f701e60d6c2cd88bb0cde237e6168b689177188445d452f86ee28046f28d89030e0adc1648e4b140a26ec4fd8bd912b20f1c1e4852f0bee125a297c59f07720f1c1e4852f16ee24345a681530c4230b4337452f8b3e0ee41e383c9056e0ddc46986a50a5e19bc7468dd291a70f1c1e482b706ee188435248d19d361a967468b4c800b0adc1bb8d431cba17dc0028de51b12392c16489e9030e237446088f31d8e2b542cf805b000601144c98c570df623a224bc1e9092d00160028ec70b3e2b522b2c95d1a8617dc72e83c707920adc1bb8d891c9607a40c3849791ba3b041ad4005800a159c6a185f706ee214c72e85c5164a011e30f895d07720f1c1e482b71d8a3b0c5bb8e4b047e24f41ad8c6d01a2005e2af80470ae50016507895d1a8617dc1bb88531cba0f1c1e485c5056e0014763865f10d6005c1ad823f16ee23745a6893313b21e24110876302f230244f4401790d60ee41e383c507920adc1bb81e9128624f46058991092e06343b082450aca034400080030d4a3154474891111a624840df80168d4b00d447288e911a21b3400b4565920e2424468891d11b6315400b8177037d125e5bb88dd1182246c49b8b4d13b2242462a878901a20a6c3b1800103221a940df81ea83d30adc72582c91182010448480d0800b3b1c507895d1a8617dc1bb88531cba0f1c15b865f03d20d6c11f88dd118224cc1108001000a15920f4c3c7078a0f2402480d1120e2424468891d11be236c460800518aa06347258245037e) (q (ReplayFast.packedGroup 6 0x6c25e44c7898e1af23a7c5b514451af635e8e6d15a91af656786bd05221ee41a7874f109e24341d388ab078a0ec43e38021130d26b60b280c4930f0e9c53a8a230656059421980c504ae04441d647c785221ee41a7884f074e22ac2a88a7514460cac0b284330d2a095c08a83ac8c5718ac62a46bd869e1d3c427890d074e1f1c04e801d05221af43dc490d898e2432493c7930dc524361dc8aa30e9e213c14887b9101e22ac1e283b114ea2434755801d0f8e1af6455884b0aa21ca426086bd08ae1f8c3f68781055600c40b186950d2617b43098d2d1a8524367578a7491d7152465348cf8b42165c57247c7861e2b5455b85a110551d3e6e88b68898f36b456a44978a9e1a5224ac2ab0fd10a4602b8a40837f1bfc523417982e6065a02bce090f72359c0df8ad300ae0ddc42582b70cba0a445068ebb1836355c0c887030eb2214c50089fb1af237944ac86ab059a0d541ab81790d32049c0208b5085230ddc42582b717fa256c6a18853121e1f1c1ab875b03cb03d400b405795a606fc24a886906ee212c15b8d5703221c0c3ac88531bba280450189fb052235e46f28d4f17b21aac74482cd03ca30b427189ad16ee015c75944959d922b4a0f6c30f144506fe1bb884b15a606fc4378a0d17fa233a0dfcad31d96212c4fd8bd910d61e243c18ec9061e0f1c1e283c906ee355c3ac8a011af21c0c0c886ab0d321fec7448de5056e0b344fd897312b2280c6a78b4d037e23bc4c3890d11d613a426341bf9af21c0c0c886ab0d321a6c7448de5056e0b344938b4d11ca1d3c759891d00ae06fc24b80270522113c3e5849503d93b2e4258377119f233c4294ec993da355a3e3c62d0c560ddc42582b71a86243c2e485f30bea0d5c5bb8961169a285475d41e58f8607943e34dad8b1a36b23b1c8dd0ec5359e6b38ad29d8f27ec4b985ce9d8b258450348eb819a032402d445b893a110422d463391d618ca761c4450a3e1212704cdd11c122902760c6411d7f18f401e4ebd832207ba75dc84b078e3ade3c5886c9d5f288c755c165065610ba753c1650b5634320f9c1f303de099c14d4e099ace382274cc5ff0c6a1a3a6b3cd6715a9263e014898e9c132c5c7048b189d0f05742184e4b8b56398a714c31106122ac2704c31118fe20245834df18b4e2d626b3c31118f5347e2c7846712871b443fd8570925f17e41bd8854924300f46e1800e921f0de447ac75d10a523a64a387591a3e2f12469c08f001d23461ee8ea68f731ee452d48bb888613c422d47bb8e9e2ddc0c7c18f1b951ee60018ad88d8b14246a146a5829e03fc33645139be20552091cde50591000e0018acc808f1d6475d400380062902002cbfd1295000e7558513000a000c02388a70246212c4908aa315960c2471488f510de30ec35286130ac9048e187884b12422a8c0918e2910dd011e02386c50c3e184c42589211596159417b88f50d491b161bb884b10de28345fe88ba808f212c4908047024621ba0f4cc471a85048e187884b056e23a449088d0808f0c3c15b88e906ee283c5068de517fa256c5e48e4b1a860d5c1aa81870bee048a001c3b915460f1445380030c26187c023856481e3311c164404790960adc18788e90c320ddc0238d43140227ec6f2895917920b2472588d2808f212c15b830f11d221a431085f70cc2250c5694003878a07a474c8d67109627ec5ec886b140231bc6f280f10046011c1e383c507920ec453a8ad314461e243c189ad118623bc4c18e4d00b62b242af80030b1e1b12078cd67140a26ec42589fb17b221ac1bb8a011bca25646bc8e87109621ac1dc83c7078a0f241d88a7515a6288c3c489ad11b624bc3a7890f1c9a2b247048d1b004a03c433787bb0f72201456781911b953a1e2fc85f71c3e1e245694d6786ee212c45dc8530a5f233c56941e9861e14bc42582b7061e23a41e383771a86214c2fb85ef15a61d7470f88dd0f1224cc4358a0f141a37944ad8bc903d222ea232c78d08ca359c62a4943935a387c74382910eba250c6a787c691a7061c46949d991ba06443b1c9d90ec503c601182b701ee03c445d82cc9d5737442894e8f8e9621842f04e8d8b5a2d62745c97313653a1e1878bd31c962dda73ec3b91c5b0dbc7164373877221ba023c2b706e6011a719ce330bc1144e2898acc9cd70c4452045138a262902270c5f109c139761dc85d786de0b62270c0c90ba111be2e884e10bad000e02d8003007e11bc2bc44c7898e175a719c13b0bd1382669a8e8a82a7054c6f8c8db121d374e0e986e89b9b130c3a54dc3839a0ba26d3c6e115c133864ad896a86eb0adc1ba48bb91760d6a617c71718690dd61ba8dcc981713b45bb4bd3856e0dd46704b8d843e1d325b4ce6b15ad00160028a5a937f0de4429823f06a926b61e483c71699257e3b089be86b321bc1e383c910aa21443358e9b06f2139c5bc42bf86aa0d6415f80d0923701b42c2490d940227ec4b985d10b9e03341a9850f1b86264a365c37102a2102a002cad9148224340028e7d05ee0c4418786cb159a0d3c5af892114f22bcc513895f058a246a365cacd121a0c3c184831105ee0bcc0028e7d078e0f241d882b7069e2d7c4278ad5058a350c50089fb140a31bc5ec89bb159618644358a751546288c75b858d10820bac03680891592156c719857913261c843658ad092bf) (ReplayFast.packedGroup 6 0x33aa7d9c00d08b90b8e15a82e29f630c646a8416f8d3605bc3554faf87be333a652c79b19493eb6408878f0cea09c47d44c2585c630940f74fab9a5e21b27d4c6970da531fe18b8c7e9f4f11142434f658ab6189c4c647c5851e3d923aec75d05261f127d2c61310f93e8e2618fa080e301c431885729f431d5c3a54f9f908e0dc4429450b8a1614543e14f9d89b61782693c8111a4d2d0e38c8b42840b0bc410282ea9f3703941b4498f931e14fa7c9c7591f261aa27cccf1108153e5e07285e89f2b34444364f939396280c4284129904204a27c8c2f7135d2e564d4894b17293e3e06280c30096026a474c4bf11d213027c6c48b088a1d2a22ac76f08aa1d2c29384469f170ab43f24f6f8e323dba7c4c3a516cd3e1e1768f1305d53e1611a8752872f0e541cb8030999b1bfc6664eb787d631b63d6888693c708cc1b182890e99250e1348eb68aef2f1c63689430ae215dc3c687fb0aba157c4f14943978e31b44a14d598b2e35627c1c501022a00c2737c5611cdd1ab608180e889cb35e46f284e50d5933a638f853183921b8a0c6c75f19d103e60c6866b0cda14c407c8b789f0311d43734f7f911e30e47bc8f7d807a194c7bdc3e311013de64478f778f623dd61f0887e9ee7228415687ec9ee321b460d812104d62d326cecab3153a36745424f6f8e3e1dfa7b6c55111561a527b5c6a709c93da615a82f505bd3d9e51b8a6514a6299c52b89c114a93d961498b7882530bdc0944f639092189c4354f6189e213727afc24f046d3d7608584309eb70e0442d4f5983160ae41654f5786623d56399884083d307a45e44ecf8f523b3a7a9c7a510fd3d46445887e9e9f1e4c3a54f4d826e02527a5c71f187d3d2632585849dd718e47754f478112398c2c585af090d3d161b782b7135d3d0e316886e9e8302441784ef79dee075a653c3df194d3bde1438ef69e73156c79c4f3f85161f9a79ec44b0d321ab279dc1af04313ce631385729e6f1bac4174f35828a23f2799c8490c4e21ba798c88b11013cbe2ad86150ae53cb637588269e5713643cb874a9e531784793c5290e953c963d5864d110d048608f812110dd3c8e36f858a9e431ba478fc2e70b153c7613d82b29e37221c3e788809e330cac0448c409e2f02242d58c289e2b0fa44434ec991323b22789c28503ad377614a83811bb93c465fe896a9e1f211c4294f0d91320f7c43f426784e2099a785c17502de0b1a133c26708113c2601f8b6e9e0f14ec3e44e4586fa3912120c37d058e09042044f058f2a22ca781c71f0dc53c0642289dc9dff08cc1b54efd922a065a77dc5110da13be64b58bfd13b93bde13f874c9deb149c2c14ef385120fea5c2c2331709266e424862713353bc61c084089ddf208c15a82f5077a01dc1704eed8c863bae44b887c99bf0bd41d98cde9dd3280442a4ee790de306c3194ee58b52161275cc8a71d713b8e07888529dc307543714edf83aa1ba2095c81d079a0b84095886e9d131d7c74484e910a123d61c388f49dbb20741e6806f05c126b630c884910de17441d880c706c9258e2db89ac871723044b1838a9db7038c2f5874906d53b661c983629daf0e341b14e93876e3a4a710c84b0792388276ac88d10f93b4e2d785849a37185468d42ef838e0f6c1774ed18796393c5d94ecf84661d32766c3bf05bd352e4258d4a9d97210c4ee4ec987be2ffa757c643174d3aae34c869b116d382642187831bb9276e14a89da9a63064438182950a6e25b42044d2990462e5266cc7670e9530b63908484978b0e043398d2910b52db61ec88951101278e36b80711cb5277e4c889fa93a704dc2f2499d82720fca4c6c81f19b126263b8876f0061261e4ce86d693071cc4260494788d211ac5a848019ad2200249bc551097d23a6220848a9187154434a43d186ca09441b54129856a1bb434b88ff135e06d44e28381178e2dac36982e305be04a41e847bb86e22702330c3810612064429b453d8a7a1eec4c545379af2379435584e58ffa0b1a271c13502cd123e1f48362883717942f5811509e600c2121c18b16d904b61c3876110a5040642187590d2e1bb440c8783083621b4435812d1a62090c368898d13a6274468784e9184e2ff44f18bc510a61f0c080824711aa30b46c742438f062064421841b10da34c443586ed0d2e1d6412189e313c235e45fe8bc50d52214442984e90202091c247424390861e0c40c841b10d61444121886d1a6204b437686970eb21f0c6c788c31312260c27186a91396280c42884e50cc214f2271c511086e138c236861f0a79106e3c186ed0d2e210c3ac8a0f141a28446bc8d0f17fa353c5e286a9128e23a442888530f8a091c0b784e904ce04045bb88dd126e245c14b87cd0329090e3c188190dda1a5c4218759048621ac5078a111af2353c20d86a88487090c3c188190dda1a5c421875913c627844ef8d7917fa2f645e286a910a2214c4368247089a0404698848f96ee261a121c78310321bb434b88430eb21f0c3e28537091e1aa44e289cb17b2280c436885110a634c44c3810104862dda698c7830dda1d641388269128e34c43e24dad8ca2359e3d78886994f226c4944b69826e024a4c3c511025a2d32231c55d08c615d2486c05505760b223e3c381061637946bc82cf058e016402a87fd05721aac356875f0ec2112c5b746bd8e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x3e2a489c91912250a4e1c18293081141c60b28692a0df24b446a506d88ee00f2835c7a110f941a639a87eca0cf006c25c5065855610d2831c08d001d418609e8050841b083400e505f9e22303282ecb9f0fc5416e50688b4a0b301fc0075057906e20c4345505586623712829c80714b534b64218d7f103a34b2828c32d2095413e3dc8a54a09b0404533504b827e05041755049849a0aba823c1c7199d41166a58c791f3d410e0e28218a08302340708050a07f074c3714f678b5a3d9a81ec1410dc61b842928c32a0773e7c81ccc7906e540de5fe8f9ea06b2f644b9886f10d6173c13a850f0f2130b661686e2a0671364818c4db090940b63cb803ca0571cc42a885b31d721a2c1a18341003a40a64c184bf088233027f7c7311fdd409e1f18b7a9fdf16cc25b4feb94aa0af45294f6796b214ba673c2f519cd277e4ef88509d6f2a6454a8a3b152e04a45374e5794ae29541b88f66977b04f41f949f18bd6178408480e68a5f201440188070b0616146b688310a5e40748108bbd0a3e3d7c22284c113e2221c09e8c331fda00f4140827b1cae020c00d800f030606b412e90289caf160c222851f0b0a35b441a8831100a200c4038eb7003a2da400482150bca06ac2798d25805618424f8c803100a160c2c28d6d0a5e40744189021177a3d7c260851f106a225403685671ba22efc40388791fd600dc0488087026e00742f284d30e9217b4308836b00560acc72b8d2513e2299a692c8052046365c7f78d43140234946ab8759155d408e54c87591529395e72b8a0110a2211c52a8f5b1511395e52d8d971fde2a8c692cd131bca0e0417a8e571a493c0602780e69adb22047fc887c8a5f37442c18bbf100a200c40388951ada14bc8114d6d858a3c0450388cb1402343c2c2806d0b0611842b3851f088a1374016802f09ea0ebc814878110f21d243d6902706c600f404880871ada295c5298a1914aa0bfc1d986caa053221c3a6813d050200f2780d02920561d645318aab1e022bb2815ca67155e3c04578452f8a5e3742812c75915a5408e6e88bbd058a20d4418889508c22efc4028807205228046bc8d0f2046355c8159025007a149c80387550afa0fdc52d8ad111fe40b4817c6f10dda2b02816c6970dae06bc10a8a40a04b343c2c2806d0ace04f409b88870f021d141b58d6d14ce40945324d6d93f20b147f78aa31ada0ecc546502b8f5a221c1408754a047355c4038dd1112a2ef416290291402343c2308bbf15a22b4c34b86ed204540a6428884514be3d6c5534d7b8d2e35ea7f3cfe71545409e57d8af915fa409634b86ed0da10b161628acc9d6f00f400780931fda370a5dec585100617ac2f08137009e042430880e70a021d2c75b8bbca047354c3685021a03e17ac2f0810909f2184280fc51709de155a80ec3a90bd6178408484fd0c21406e0438584a033071c174501782d605b4085801b018140561198dd6a02704441d7501186620dac0c081d6a01f04fc7f9500d87de4022805c651200940263d6887ea00f1944801c4770b053ff62458ff7897a12fc27b845c9cf7224c7fe8928977f374473d87ef177e3fdc3288ad11042400c802c7ab10f9400e32883b1100a201c4498895112220cc5668acf15a629d452d8aa316ba398c1c08a071446232c16c500187c63ffe1f0803c9fef39ec7fb8ad09ffb16a431f858510fa160c7fcc13d17813fde7fe8fed87e23bd61f7803c977f39ec5df8ac89cf739ec7f68ac90ca2220444388331de93fb64018ad7100e2b4473d8fed112a20d47fb8ff9110e3ff4175813f007a07340e38fff14b62a8c52087ef16b628046bc88ff1aad3ffe3ab8ef69ffb208453a4ffb803608727fbc8211fed3fe67f68833106a208443b8fef1fe63fde1748a749feb006c10d4ff3850e00f27f8c0910b093fbe5648585012229d27f6cac9110221fc3298feb8f5a00f2094c7590251131e16084c680af077402b429190ce0a42001c2c10005360e2cf8fe88c1b0be46c1460b8c1600b430644c783ba131a698c3091a61015e43380569a3f207c68f429185820a424dfc847137d000e433800288ab132422a4b4f90462d3a6dfc84b1b7d3fa618c882e9fcb20444354071903601c21b9c84b06e53b3640e8ecc9b07208c6c14f4586123d12722c3091c8924be423892e921f211c48744e1909a1382644c52919113f364238fcc92bf1bcc4af4ce98f3e33a2799c81b1e653ce640d8f388c5721243154bb190962ec26e0c84b1b813e9e3d286e885df0ca41774ead84fe3ab27afc51f1f4d05fe0bf8f5e96d3013c5b44e7b903e2b425dfc81f15a2208c53a8e7b07e20f7c1f783e9177e3fa455188071fca296a7f4c3ef07e23f8a7f2c03d1fca3f9e6ab8a41151a2b4c18489ec9fcb2eb438d85250dc132ae655803c977f072c3918c3f177e1b9a7a6c04f1e993f8e3d7803c9cf7205473d4fe1950a200c5414fdf86420f7c1744fdd878a3002692c2f51a493f6e30c85ef0cd53f6616382cf0576016a7ebc3e905d13f56044832505d93f4e42383771dc53f464638c729f9f188462a4fcd86ee214a7e5c3bf1ed13f260bf81a89f8f08d43a64fc5839602241764fc38cc228045ad87ef10513f060e182e89f7f00240344cef876633ba7dec5df06c909a6205840f04d20a627ddc79511323ee61ec887e9f6f1cdc2604fb58b3e) (q (ReplayFast.packedGroup 6 0x28b40f88b0f21d2169c55f870b1aa2204c6d681f102d643a42d38fb10c7e3cdc872803c9f632afc5878a2d07be2ab43858fb0a1d307c4874900703e218fc01e8c6d87de31b2874c8131b5a2c3c0b58a2d03e22afc38590e9007a0fbc79b8d5194920c6c6a850e98c7e43a42c18527110d43a64098b0f0e1605ac51683df1f622ab2873c21b0432095415950e58f56221a79bc323203136b60f883ab1b5a1ba424185811e6d36b60f882e703a636b401e50e397fa3922868c6e303a632aa79bd0d1007932a64f7882e97f71464242468783a60fbc17443ab8f5e1ec401e416b82d602240f8c815159105ae65483ab1a8e0c9440a882518920bb41758bfb035e074c0e883b107e2003c619847f0f5e1b843758ce1154a290c18b816b03e2190c35a41f1904a07c43438c8710162326459887c8d0f00842dd80c083e3290c552882503e21a1c43e41f1862e1b843758c870b6a2b8c06080bf052a00440a288c903e11ad6592882e82d7351c654832505da074417583f118661ad464488151a8e32a419282ed03a60eac0e8800f05d60fc4619847f19c231245528bfb0f5e1b840b5858d102a290c18b8f3682d7351c654832517f60bb40e982eb07e20eac0e8800f186611fc62490e300c61ebc3708825018605ac87290e70a561a2443e50e78a2e135426490e7101a1d02873cba7112e183c34550e5a182151429583a90971438e3d7847f0dc200842588dee99c336042c54ca9902620545708d47064a39341f883ef007a19441ef8aad01123f541d58e630b1616342d7847d157e003c0e18ca914910eae6a386b5064a204c40a88250012020402f8c4905da0bac1f88c3319c22b847c3865100a2398c2c585ab0a32149c872820703f207fc16a8107101621f445983ab1ff21f9a670c32501020bb41758d4707e230cc1f78c490d6a20540e590e3154a290c18b8ce08d0f008406080bb0d0e16ea670c32501020bb417583f118661ebc0e58c4900be002402890e721ca338423c8020a1cf0fc4326880d01d600ac08381a905a9338602f808100a2031c624832505da0bac1f783f11866438c5528a8f0f5e072c1d890e50042290c3fa87ef1016321c5738ae306e20a541ab8ce10811439606080bb020605ac343887ca1c73a7c328858a9a8f204456c46b5864a204c4088815104a1ad45748b151c9a3f5404481d303960f9c74f90e314a23a8c2c38ac70b1a351a35ac32507d23f5c1758e4d010a020457081d31b8a074401e800f08fe1ebc78a887f0dc2193432185210d6a0e341cc8b9111651ad61928c3d01d200ac03182d50e961ad40d450e385e62ba45288e4d062e0f4c55a508f8c76423a870c79921bf0a8c3f350dd84f20ac286dc3e310fd3c266cd887f16ff1e8401e4913873e0e7401842678bca178406e8b7e83bf0e041338409058e09040ef81bd1226065a366c843077e2074366869d1e11302e1c0884312da28045078ef108161f344ee82451ee203ec60550d99a26264c34e89d6a1af270c7564c31881230c41634bc387362f0a86ad0d5143e0c0450d50d586320c1c53844e38d2a138c3454f0987020bd415a886d141e283450a8de51a262ff446582df05c227745ad824105923c2c07f84ed1e1137666768dd91f3d434e40588b2a1a30fbc84350cf97fa2f52604c9e70d2e3022866c2310079432e37486e321931c5c24250c787663da2862c7df0d1d430e1c8838f0061430638b8caaa17f0f4c174479190222ecc60d8790a17b1e5c3cc803ca05b1d2c3a9828320592f562e289f917a90e2e1c58a470df62c121c5c6ef0e0e2922125c24b071542ee85d8b0b10062c2285dc809100a2c7285cd05314d220345844c5b9026316a85bc36306ca08b406e8030a16b1c743ce86e588f21b92859c6970dde1aa2685c32f1a1542c61868b44a15f096c0d549e58fea2792856c30b121942ae327803c8133160404c4c8586023212853c68f0d2613e42aa4ff984be097416a498f9e223e7a352c66b0d4a263a7f4c5830b1616bc0494bed85da1b9c7fc86e297cf163459e87b5104a2ab45f68ae117ce20541868827167620345944bed8b1a2cf455687b5104a213c8558b151fd2429c4598bec9fd316342d385ab157e28b43858fe8a157163459e88111a4e20ac55f83190b5e28b25f6c58d167a2ab46a08a7f17da42a67f68880a14f2fb42c68b3d155a350453f87b5104a213c329863f007a22cc8064bed8f6a20944278bed0b5622cc80550a59bb21f0a5f6c6510b1a2cf45568d4114fe1ed4412884f145a0c64417870b157e169c23b88b3110221f41f48bed2147148c850c5eb17ae178482fc1091e012cf64098b3c97db0ec42c68bed105e2d143858a2d14fe2ab455f83e90b4e2a5c1628afb20be1b2a84fc04b012539460a08e50a13b0a1c0ea509b8016002422e802f035542662c7898c95ef4264590884515ed4266421884915e9425e3a9874b050608da47bc8ef11ed42561408236a12706d437e86d69eab0d044538f54a123147c22284dca11f134c018860101ae1792846c7230dc52f363928bcca117023c1785089833a32d2843c7b1110d421634786910b4e1552780c1371e01420e34787db0d19420638986e2a0ff03741b4507d851241ee0a0803c992f022464b50798c7a400a7fac7351fe941de09e803ca0eb01440075073828204e42f249199156) (ReplayFast.packedGroup 6 0x1fd43f987ef00ca351c0f883b518322974521831104c61ed43cd87f10c263c3455280ab10fe222c44b8ae715ba0e042898adf0e261b8c37081d30a4a00f43278adb0bde277450089fb140a37944b989bb1c8a0b242e78b23105e19ac38784df0a0e1a92289c81500ca306452e8d4704c60ed43cd81f114861fc4055887f112e0c4441287070d6902ae3cd831107de0fc401e85250c8602ac64385128fe3205460c8d47076a098c3cd888707de0fc401e887d112e2b7444c8aa51e2a2a3c6318ae703e2290c0328a5d062202ac3f88adf03223f0c0f487570bde19fc56d47f1902a07c460c8a43076a351c131879b110e0fbc1f8803d0156019452e887d112e0c448608513966220ba1ccc7f10731098e131881503e230645218ae30e1a019452e83110a1b209435a439983221aaa131c399102a07c460c8a4315c61c346a383b500ca297418887f50fde19746508ce10c8600f413181d307de21fc446889b15ce2a941c082951ae62d6c6ee8ee31406281c6a788cb105e35f4204840f0a1a03dc052811f0a2535ce3ab875915be3e9c3a586e3088a4322670c7f50fde21f44438f151daa226c1d88a8f15ce2a94716837712d62ff44ad8b5b171b0d543ab8b8c99430fc432288868733205460c83991a8d30661da8d4711f323e43288c1910f621dc6b981d305e241f42c08ca0983323e432886530f4a3bd443f48f9983223e48784c19983233841f783f11d3d338660c88870dbe422a47cc8f9110e434c6da90e50b1523e61f783f110f223e474f800f19c20b9c37450f1987242a2876c3771f9a43a676283569ea3226444048138f463d420f8c81303e22b427a0c1c71f5d238e1f8803c83e3351c0f881cb1e8243a40e588e2a1d70a841094ce1807a11f467046e58f5e1b925e6c1cb17993c0e3cd8f02a1d323e41f787b10dd20bc42c09086a1cb120400750d381220eaa471cf4120fa0fbc471507d9e82422c1d58fe39aee003a7a0c3f11e813ec61c0840a9e47060c0074df787ca0f9c01e4dd59fe61b9a6c1c3dd07b63a7a6bbc4810dd1359e1e983649aa3072c194871f17da2dca408c27b0fd10196408806515b132a6294907c9833023c2c54c0f8f521e9c01e4b278fd61f8c12c82ae80fb14b43f5406580fa0fc4032809105e2194c409888702d62b4211ec91511b105ae32980911e45019640a806510162b9a032c07d07e220544098ae103ce05ac11e8aa517e20c8409f808b02620ba4032839d164e1e6c44c8882964f20545128a430636209457190dd0e1a10cc44d8ca895df136c84b4065885e10ac44c90dd0056095403282d4847b205403e83f102d6289441287ef15de08f4309813b0c8a193c4f78add15b605442f7866d136a2ff4606885518422a3a577c8150733204c6ea423d80fa0fc444341e78646371203ec81515920e6403e83ef047a18fc0f383b491f30744471c03d0f5e15fa1dac81315a10e6603e83ef07d20ec411e8c4902d6204c40a8399145a2b845568afb152e00f418c865110162c4c36590cf12d62bbc5fe8bd7181a147c6fb439980fa0fbc11e8c4902d620541cc8a25154a2b7418c8bdd1486303c571879b076a00f21ccc07d07de08f41cc887b03cd0e6603e83ef07323f8c43e439980fa0fbc60c40a983a600f43d788e280fb08f4178807d0152074c01e864321c902a6409881515c218fc876407d847a0bac19182f305e231240b58813102a02a430988f9145a2b845568a4915f61944324803d1fe62bbc13f81510b3e204c40b881510fe2c9c589807d07320d8a593c88b164d23e60e9803d0f5e19445128a4315ba21fc47c888b181e2b8a47ccadd154a209445983b58156360a054c23d05d60c8c17982f1189205ac05481d31ace00f20f3ce9f0b1502ae375870f191a32ac55c40a9902620945168afb1aa23ec203ec5ef0b3e054454b8371219e2f541db83b5140228145038d771376232c417866d081e185c0f388e5015202ac47c803f00f93ec64408887116636b63d08ff29aa329247988b27981e2c3a11ec16b102620940f88dad145a354457d859f21d608f45938aad02a23ec4309864915de0e641b280c721a617bc87450d38fe61fbc3368e8b0ba10e663f7836d07322c4c2f78d2a9f63220478a8fb121a52c9e190838d05d20d8c13f90f2847b204c6d690eb02d628b40f8823d063643d2264c4c90a5613dc223423da1d635446d681f102d6204c11e8aad06420ba459388991f62220c328803d04f210b42198169873e05a2593cdad102605ac6a88a2d15f6167c417880d164d43b644390e51fe508f64098dad21d605ac5168d5115f607c441283ff21e208f4577864921d908f64098dad1aa22bec0b58a2d0b3e05440f890eb21e2202c11e50f594923cdc879c03d0ca2439211ec3ff10262a5c57d8825162622cc1b88bd50bde22045028613047943c60a888130b3e3ec47078aef152e221c43f861311162c4c1b88bd50bde1422876c80b11662202607c59f181d43ae4098dad1aa22bec0b58a2d03e21fd43f783b107d20fbc1ef8a97007a2ab4328831921d643b45d38b1306e21b2c867896b15de2ff44ad90ef981a0d5c2f68e9ca1db209486950eb90262ab418c803d0ca22a5c6b6887d0a46428457790cf21d3202c58950cf86e21b2c867896a9aa307c431f8d51112e21f47d8c7a316fd35460b588131b5a))) (q (ReplayFast.packedGroup 6 0x479609f8050a27f1e8c44c913e91771c7438f88baa3c70c4441451e185ee004c0398c24a3bf149429486e8a3bb08bc0e7803ca29b453452745e79156179a8ebc23506d5457e8af8f96a3a73b3c01e4f9797b6474c7cb91d6845f08bc01e51db957e165457051d98f2a43c28ebcf85001d47563a591930f65474e35b83a8974700ec5d151d182022a528e7c1d305d13ade75b8a54a39b2c145248aad13ce29928e5c005181947265238aab0f7629f27c9ca8d159e2b5c5688f9315a53d165208aa314b61d647a24e3f9c7e2b224e0c9c11565397e4498e5e97b71adc5ed5039a07230328e3cb5f10a947165af8855229e2a7c52a8ecb1511470e41491c1862e29026cfc1b51b3d46fe42a914f14aa277454451bda29e467c52a51bb810a00f28dcc2f3018546de31a85e0a2df1f8421948cfa2de233c2cc8ab8a36b2a641488a66a367013c00751b1a24a4512752cea5153d456654b83b91559440609f9158963f440458f5159826e178a656ccad0e9933c66788d4b153a45645494f2989b23ca2791d0cd1e4546be8668182a35b136479351ab84ae0eb28d4c4d90c6e1782791c74d1fe63c8a8d3c355024a03428d2cae1132e28b2122c7c9048a1f0a8d1cad523432b242cc8a2291f70d6c47d8356a2ef211c8bb5189807a036c8c4519f87022a22738c1071ce14676539898d14fd42665688ac9159a426455b4f5d82223d728cdc0db001d065611e8194a32b465453a5199857a2a0a8cbd11915a9012e025800e97b733041d48bdb0bc146561d98aa2a3271d2c1418752a3230bec1898a1aa3134624018518f952e2ec453f518d965620a25edccc108ba0ea4016802f17b5462e0cc8182a04700dc3d9485b90b621544239022a3131eb48c3c2270e994616070800ea3072a6c5848b1d16223e4c58b51818eb23f32895c1c705d20bc4197912aa2ff0404557517d9f9a29828bdca89077e29ba8bcc15d1ed945de1bb835aa2eb43343a6517384561d4a5edc5e917b6002484b4f4f81ae03848b9803099e32ad45528aa9222a33c245dc8bb1e9e1cfa8b9ce95001d3fae6cb8feaa2e30f1453a516f944a16545104b2b96562ce4529516d953a0f14542516b953a0ee4559514d832229aa89fc2a50fd138ae58e8a4f150a0c148a646bba27e1aec221875322262d241b085eb028238aa8b4ca7d05f6298a8b3c22d0ea545963249161178221f28b1cae714d62a143068a32a2c319242c146bb8d76457e35b8cc0a2bb444c116874d0ea613643d9513f8d6e44fa8adc5d90e9614a43d9515992ca2a3a762c847229e3b146a14e579cae29aa8abc30518b5450e00584db228545563008030a2a727ec5ec882710da2c7a8a4c03922914546144887c882f2c944139132882b105420b8692a28b2a3456c829114b541c644d9070a27f1aec8a285d9227e0504660800d191200f24e0c36f13813b167628354a29f0ddc1b88a569f27211c34b8f92a29b2c4c58e8c5b149d452e54a8c0d155520461448810a29300ec1fe49c1953a2a145598b13163227045275147904e2c228a2c6bb19820ea400591438bd6042409c80e68d771adc35d5103860220a235dc6bb07521d4c1b085e88d771adc35d9102a28329f41838a2aa2070ea4881913f007a32242f0513f85121d2a89ec03d0a423e5a785cf0b03bd44ee15b90eca273162c2c185b116d12cc60328b31163d44de55b8595159144d62ca8ab688b313c42218458a2672a6c58f829114d144c654e8b21052229aa897c2b706de0d5a896c03b07e544ae02780949dbf1c8c76f4b3996722a0c17a8ab096732cac59c512991421fa2892c065224a2c7a893c0651622206458f512590362b924e5c6a913962a345018f9e820b013c5b481050189448e40c8ad0a243019488fcdb9105112b625684f708bd4476555838114c544168888a8710422c520cfc19f04c143fe03291189663019440e8a828d7744140068b3121fe1aec5d4911d007a038c0a085e309a608d422c874d0e2e1ca43d9511d850a08be1178182a2370fb401e50ffa1fe2cc288cd0d51051445e5218c7f15492cc635b8b30a22b2d7c4258a9ca2270a24140874c9663003422e83a9005a2cc2888c819103a29fa598cb312207050409c85e2966300248814105820a039a2c7cb3115862b942c78afea21f0adc62f51058d6e4412886c065221a2b92464c3df11911276257849d0b054436032881f16214416882803907520024006845d005a440e07385e89b6f440c6db8ae8a2172cc4413510996422b9c30f8b00a1fb43f456f510796362b8c30f8afc9b6f20646db51058d6e43fa881c81f1b6d4406572861f15fd43fe1d48f84a1fb187c57c50fb9592288c2c98acca1f343e4411882115c143e653b881f14fd43de1868c5aa1eb2d6c55150f380ca2a0c4118ae4a1e300c42698c90a1a71d343b48019072e41fa864c13d026e0daa83ec137009e026a7e1c02d005e0eb27d1c8ab20e1391603288289c17069419a82d4892f22ac24b4ddd89ee13f434a4d7d80ca209a6b9c2a11a8f0f6c2194ce1855a1c7c10d4cad8fd21f8c13b824d0e560aba631c451097630662778446902f066c82148158aa232b23f9d0d5105d1fc637086e90e32075235ac1a105a91a967d185ce8a271c6437143b58192382a131c28503a907c62c6858281570ea425d406580ca205c53a4065902a) (q (ReplayFast.packedGroup 6 0x68415491150c26449c68082610456089c00792350bd613647af803d104e485c2c6808d0b1148d60709234a167184c3a78735224e1bac859876b1f2e47da91fc4d31f0948f60898030a1671bac893874f0e6a42cc8fb5061a32e418401e523b89b63cac692845aa473044c16a523781ba17aa859c61311761d3c40783951f2d262e2a790b2872b0e54154822d034209820a4c98b029148d6795803ca46703948cb8c0706d6192c918c233007948be6f28c0aa45b1e3423586d08e9f1d3c56a522b86420ba25a5c3d50a7f0f5c01e4149969a14fc0a4866e8707257c5a58382833f08ac0cf522989b64832912cf1914a93aa686190b69917134c2a685028e9f22ec5678a41244a1d3c89386eb1546322c1798305063629d451188270b1a3aa45925227925e387a912d12718fd1d3e45d873f0aa2488c91282f3062e0c4418d8aa314b6288c3a788ab122605947b6843505563e4a912d127191512be00c84ae8c072f0c30152238ed2105c85943838ec20e0c7214921864211dc23988d1124106ce0d9878f1f5148861168030a1671da426985fd0a0513a65fe8c270ebe42cc2748d7e9f93180c133456d849e3f2221ec5110ada10f4236521f9156059440a521d8aa2169c34544eb8f1a13aa90dc3d306c5484e239800e8b43288c2d08ab6a41f234417551e3915616348fd868f0d16058c8d8c54f00613ef618b8319142d22ee45d8ad4924327f44904f238bd604244c448e78102003a45dc80d1175001e00388e691773ef445d84b1224e1bac909872f1cce478c3dc91b10c6a1ac435c920f1e45478e375872f1476478c52a4f239e4612962c584a50b09484e7de91270dd6484c41391f5226e486631a92149e47023c048800f1e4613648d689f0a427449c3759212a42f44dc41352158b1a160c73185851ebe27cc2f085eb0c023c02909c8292423296c17d8a74a3cb036c2f251d586ee0adc1aa46b386220c6c50c44b18d6612c27dec6b11f790e3e1c7825306c5457645684348cd319a44ee513da27a2e6287bc64d20d53ef640488bb21ee46b47de911320f53ef68d691d509b6176426991e51f7943de45d8417241e43dc35c87b3001d43de0729197173217ac8ae911309a6136401890f70079483e26d84470e96149c8ea47b39f0a08d40c184d90e9a0a1c3d9520d88e6111a8fdcf9323e946e60b2868ca32f03945cc83d106ca17ac7c9811509e618428c1c0e322ab0f4420d8364a2a71a44259868ea28f349401e48bb91762b5287bc13d21ed22ee40688baa1ef044c02848bb8e56449c37588ba9f2f099c7c9c5fd22a937262d58fa29a4b444c5d14bdb9ebe162a5d1c79920292d561ea91fa917729046e488288d770e1c42a46b78f1e363a14dcd8f126a0a6a302c02f1a4912be24a8030895b1bac88f42299626293c58e8ab321ee29aa112c5eb01ca08a4112800f08fa116a20bcf9709fa12c47c986bb09622e8c723841688b700f407185ea882f12c47cb845b09fa1adc22f87250e3a17fc2568bdb088218145d184430bd63c0400580e717de44943758416895b3e5c22d86030d6e484a22dc4b117463e5c27e85ed0d761adc22d920f17b6002c22185eb02123c040738031025e2fbc5a48b7111761e04128824d224a1bac256845f203a2b5c25787250d262d7c8d888af17e210ac179833723462b64906914710521d645418a9b1afe0f148a944b196aa200c2584b559f2e2e8c25886bb16aa1adc1d48f9709fa11745d184b10bd61814005918301ce00e48ea86b707523e5c27e845d174612c42f5800b0c0a460c073812f006e116c22f84af0b063c04301800d0d762d245b887d304a2465a8c1c6b707523e5c25891670c0512c635b8ba30d7612c49088e5f203912c635b8f9709fa1174005845f096212bc25683a908b62e8c2f686bb08921bac80e85eb0c0248448af910d241e3c04073812f0d26225c8c18827105246e48d152138752459a908cf9709fa1adc22e8ba3203a18041d485eb0016117c25784ad241e039c01c812f0d262e448ea520f9f2e13f435b83a91746407430091670061300e6018ea4a41b209c58b520b80ca2c444108a82a4132b3429d8ab6a2bf24a433e9160a2b729040da8a7498d31a5c6344f938e2a1c8422f4ba3a2be3e5c2ec9209174619243238f930e4247527c9cf9709fa1adc22f4367a1860d9a5d1d15f10062e8c35d915f1cbe48247cb85db09fa17b422486eb0c22045435b845f0e420d947c94ba3a412457c7cb84fd0d6e482c5d1845f0e42456a905cf970bb2464c9015209a2be3e5c27e87270e62117a330c6611401457e8af800d00163e5c2ec84fd0d761bac5a48b71235a464c9019207007a193c09f81352412425c0158251049a18448cb91d50d6e117c3929125082f202c20b5197a12e00ac89286eb17221e4c404880b0862117c03484af09621cd405e81d705e2465a904c22d0062045472852078c8e192c01e520590361ee2901c637240318ec01e51ff906210b28fec36304ee10b28fdc2a508614316862868ca3f30c1453a51f7904e47d655b859b1599339653a8ce5144547ce52d91f1832229027cbcf9708863ca28f7cb3723db0c041828a3ca3d7165455251e9849a0d8a794ce331e52464c01e51e79122366a8f2d1e70bbe475c1b5822d046600c4088800f23ca44f27decfbd23a9479e2f4835f0ea5) (ReplayFast.packedGroup 6 0x238a688c49d10fa03824c5c4d913d521e624e806501c21bac8ec468385123ffc5e090a300791276070900111363444256873b00ca1bac24e87ad10f2209c2c686832346262c344c03d010a0812341c0650b0a00f4048808722311276070900111363444256873b0e7201943758887093a209c414858d23460bcc00d8b2b0d061a247ce85e109160ea48334b2b89523bd47c744a9826604f4061449d895a1ce439d806501c21bac24e85a724523ffc8b08c33007a12a413d83ef105244641798b2b1c82066c1095001895a344439c80e120021eb403286eb104e2d845928e350949497e19a819b05a940062568d1120012e3e2698b8ea00322cc0709001110d494e1f1803ca4170a9c215513f82620baa833c58d20ce468a688c4ad01c21eac26c8d11221627aa89dc8472275442e28085e09a23136407087ab0e9512b62568ad49a032c4490592529743119c6cf8ba1212532b61f69197001d12b6070925f0c7212b439486490dd6019488544958f2a1d946808d110e9a45d46568495227e08da92fc0e124be12ca672cad122b6339292fc0e1095a225c92ec729249d475642391d4a4b71d9c8895259911612ca92bc7a310fd3e4615e83771f21495600c8f2a895b12b456a52539b3e2a0a5c6c371108e2ff44ad8b8d1f3d49461d8888293d30c444f44f0987d23c22927c0650dd647da926c0650dd64632796c0651e5949164f38a40a4332b445648c69156d47668ec8826a42b0fbc43f51d98b1a2c948b086491ada16127ffc649027a04e42f584a517b53ca619f84329e370fac787cd37001d3a668a78f0e983b034460e829881cf466c0734d11896619342a94d01805a00bc8ec44b38f2a21f2257c4db1e5112b6256873501c2340444580650dd647dc3ca863910f912b607084ad0f2a226425990f71ffe21fa256c4af00ca12b2680c80f095f03843ca80650dd6344425787d70bb2384a645c8530bb7211c54645d98c9221f2257cd1101c21e5403286eb242a226425992191a0212ba259c3e30c9e220a257c0e11a22485420b85d90e7e322c48984af096600747dd802b15de1e542ed874c896700ac19b806302be4912257d215082e176439f8c8b01c22264688879500ca1bac25784a10966458470945dba12a176a5b0c0651716209a2edc0e11e3621fc7078c450fbe3a622eccd1101c2202c3ca92150c0a22642ed874d0e9617644418b612129491644c89b105aa10bc0d48b6187c648622edc3d91106176c5b052159a22019437591f715462b3c032873518fe2902775c083001d3a662df84b89c83192400780830949344607087951dd503860708ad49717288c2cf8acc81c3038492291270dd6296c41483131445254e530859f143122ee1168f9a81c3038456a46239a22254a070d1270dd6390445d80e10e761ce490a8b8b1d32449c3758e131176038439d87391716006c92291270dd620a49088d0d0112398c0ac8622a49703940074e99867e006c2ff88a302ca16d48a98e990c6e18ec7c78d7300792e2e5c58ad4a44708cc1b44b8ba48a038489386eb1716488c92290b194b642c45514b8b8dd62e2a924caad061a2992923c2e9231949164059214a46b16d419d806302c2282290ad21515b1489e0808afca1d700f40e0c1c121d52e2e5578b8b14cd488e5328b8b1559485e8fd8acea42b2b4445d8acf01c247ee569810115ad478e571810115cd440e022805a9d431da491f40e181c22b62748c1411d2133e683f80dd05020d923a7d0c307aa10c235bc3350342084a070cad501c21d3c89386b70e6a1bac8fb86eb0ece202c31b863b105200f417992112226406235bc0e10e9e449c37587350d6e47da497c3291f8227f400747d186de0c3420446b78ece17fc44f86b710ca3cac2f28107006209445c187d10f321a443e7c12f0079188e1778ea0872b0f4c75440e195aa22ec40788bb159e2b443a78735224e1bac8fb839501c222ec3a78735224e1bac35b845f125e1a5c893802b0ed60aa43118a0f1a1e209c90b858d0b4218d490a8cf914ea48d488187cf073a2a8a311d11510de0ec43118a8d1e2f0dcc55146238552188a497d2170c6a3c5a3ecc2ad066a22ac489842c8d6f153c9114623866a0e74455842c872b1d3c39a91270dd60e548fb86eb0c6a485a1cac74f072a1f622fbc5f70ebe35fa070c0e115a90e563b583948c43210c3108623125e489c46a86b710d90de63b083791c853c5e413921723ea16848f18f17131729d48818aa28fb31cd489386eb104e485c2c691f523f646dc7af858281c3038400c876b0fb21f5c3a78735224e1bac30991f71f261a4408185e481c3038420b86130e9e1cd489386eb104e16348fa85a123f643144c581610061490e09688d4a4333cac90c803c95df003457752198f3245d274ac8ab136133e626d844719f23242070c0e1224e1bac3a78d018e6a47da070cd01224e03823e7c19904560982070c6131f3a1bac070800f104e3a542c687cf0fa21a2a070c5e52352038401e90bd230d340645d85ed1a02203a859c33f02ca10d2680d0b30c261d3c39a91270dd634044fd8bd9104e485c2c68a8d0b42486453a88b50f023a5491a924189b6270a91ac00f01061612680c6eb224e1d3c39a90b3222a2b5c0d082a90056184c680923504c2136c1138f2b172217ac648803d0fa204bc7208692a46b)))) (q (q (ReplayFast.packedGroup 6 0x317e5808af915f6489c581462195a22b64310921697f302342d88e41175f16e400d901d204213024b0c993181518863108acc8247048c605462195a23ffc56b8ad9100e2fe45d78b5f151a2b3c5518a5b056e0ee42f280c718be43b44ad89610ebe1d845068a070c420dca5fcc80717f20d041968c31a20a43a25fccacd175e2fe404688a7108216b42f285e122c23d7c2c580911e0239c41ed84d900792fe66db808d114e21045d7880720a617942f080c715922fe42dc8e0115ae2a3415b8b5f06ee2b6487482ad08660ec47404bf99b6e43a415684d309b2154c3f687430fd52ebe6b68acd1862229c2f68baf100e20cc41a8e410b0a371c27986110226043c54687b914122fe25d7cc31114e17b45d74c319ada30c44038d9d011a21042f68acd151a43a41a28bf89b3b201c2f68d9d0b622b345fc8a8c9b3b17b45668baf975e2a32618cc311adb448c56c4c31900e0234618834121d130c651c82ad22312fe656b8ad914462a8c52d91c51e2239725d7cad715b22b24551861f20712e865468acf15921a5c5d04a39938228e430849c18a02270251cc115021e10d24e0c4f90fd924a602680ba8dfb1bf452340a79196175a046c08d1006029a42cce311cb91cf63dc8a9684870a5461840a795a2023440280a6800f062c00340a7a146029c04691710e7a090c42c8737094a16b403685831ada225472b89c11252383458349c193822a72494ce571fd63adc56987591d3228046bc8d1311fe28e451e882119cd21665d7808c8487428c39e8feb22e2029c04690f904861cdc42c8a9d1616293c5428a6b05ee06d454c8ab317f2367242cc08d0e6e21645838a991c192166046873715a61d64226ca8d14b629047c88a7484872b5c567873d2146029c375885915a62a3434b8847229e1d647f58a5b154629d455b8b5d05ea24a450089cb0a6e3f4c02080f3089611341214859a2e22a64046483f908e296c90c837713a22ff442c473da2e2023485180a7128a20fc39e8e5f112621f48c4c3f107de2dea41fc08d231212942d6808f0122160c23b84731ada00f4007883f07de370a8c4c08d1c8220f4440900d2016238a39ec73d15ae45ce56787371e8b2b4c7a28a8c8e7b1bac39e833115ae00465678e3f159200445464c2398462b4a8b8c0a7204d45be6118acea2c317942f08f5f2271457e8da8b1aa23f0a4453150238072408a88ac5010efd409e90b8ad89fff206456c4e0da3922a5268fcd0f18de2b34564861f1a3d2ebe720883d110221f47ff900b175d34e63ac8a8d1546486469c8f9e9adf1ae401e4c2382022b62393d0a510a112663938a9e8023207c5668ad3156e2a8c29d875908ce3e7c5008a031af235bc6878d4f182a12646218ced030a00447064a99912a220443e83e1204d251644a8cb08e4f474454c40a795a2023463b8ad915ae02343938acf011a447c63b9115014e428c5468733103215be5208a5b1546279c18483b9245d029e546808d0e623b544038ab7014e3fac2b78ac910321ccc3758577948229d48ad8a5b23e64784511456f914a1cc43998021068605942db80c30d263e3c09e916e814f19742e2915f15921ccc375846722a6016634b88191482296c8f98a23056e0ddc18789af1b1207a4350875f127a251400b85771322308c02c80fb0ade029a8afc32d0e621ccc01081650b6e030c06290c50102180403451538b2e288a896c17d001d39067208584a23f023463b88190e66446640390e98f722a32851c8070119417e40387b8a00328047214f23a2e22a3276ac5a9185239062c18f5f1b8d132e2fe84cb0bc12e865518ab714ea2e845204e1385ee29a233ed1b70cfa371e2f0905f0bd53286447888093af46142f2408d811a2b52494c2bd108e0dc47cf83b321d11f3e14787871b8d1ce65688ac913ae29d22ffc039225908161f7888681cf0c6450c408d811a12b407388090e75039e0468809011a12b4070873901ce22342ff91531daa1eac3d687cf0bc9039e046806501c21bac073888f23b1039e07080e70f5a1eac046880b12521794102924c93a71bac7224205807a41cc09b82049253023407080650dd6217c8ec4749876634a2258d229001d1276447887c81cf0234070887d110e217c42e8e8f0bca3e745b2907309a646248ba80e6841f226c658408d811a127407086eb041e12c44068ca10f5a019401e911f0d73226c7bd45e393121d0c30085e289631eac26c8489904e3e4c2f0420f9942038424e86b10dd60234397880d084a1eb401e8d11096224a424489c91c261d2435c806513a6220444d83a704c2083c10092469c2717ac8b9918493a701941f183f1231924a67ff892913a63d7c2f585e1026e19f633e8c2893a7162c8af89d29943038424e86b1084a203404688872226038443e889b00ca1bac01e8ca1231910963d584249a233e4c84785e08bc7035c2f14b2b82c21a32464c52721451a0e0328e12811b1a0c24e84b100ca038437587ab0f5a493c39786b91c2648a4252803d026e0234048800f0bd607643a4818290f3181426d8f9d1e462bba341c0e1095a1a0c24e86eb249e1cbc032880d1ccd209e26c89c28d072324443449d81c212b439c849d10f21cec03286eb1a221a0c3d58827105216348d182f300363904440828909522cac0b283f29deb0a2492946838d062202720c8810512) (q (ReplayFast.packedGroup 6 0x40bc6e88a8d0ade193422682c115a619c44028ad31546029c5678f450eb21bb400889cb22e616e44a4801b089221dc25e84c11f1a13ec2ab467195460b048a786131aae288c185884716ba1d6437687cf1402281450385371bca26ec4658193159a43ec511830b02a22f4c7498d350ce11136546844d0adf211c15b86130b8a2a8c56c8ac9159a40e41b9903b077217b427685f9141e28344c98bfd12b6157c70089bf018e23542f489030a42034408c8658889b193432782c111221e5443f90610ade0fcc13d8805159e11343998731174111363f287eb0eae36844a4844ca0c3403401e44698aba11a46825035854e068c6a644218b6a1544210502f800e2b52627c54d189d40ae0ac843289d71bcc2755027869e433a344cf370d113b161608ec488d7207c2354c698de231a20d9c81903652fd60328bf498731e942ec8f53187221f43299026a0531e94449887d0c72190c43f8141204f30cc374803d05021d5488984f521213ffe41190d89ff7212481a4bf3903a2fca5d7c8ab175d125668f84949fdf03948304cf190ce33c2762c2b71d8931c603291c2898f219c263446b88d631c2232c81908c91f3e37687ce9fcf01948fb4fd387aa47f2082c1370209399e0328e669f5b019488b4f91806e44aa7c1c8a7205514be73d852e9ecf3f9c8294f618dde3eb202bc2c100ad178e31d85e29e770f746674c69903e31a268ec8211a3906ce37981b297eb21245fa4f1b9042424a780ce7b1ecd3bd632490a09dab0adc7e94d2180ca3482736c0651cd931ee0328c7a9a0701946814eb78f5a3c6a35cc6450d711ade15386b69d330adc8bb4e81a2863e726cfc8211b3d3806423910e9ae70ca46b94c978b5e325a6b7c5511fdd31fe0328c7e8a6b019429a4c6783a63a7a601c06518cd20b6032882c905701944154b4180ca2d0259cc34f180520fe1ff883e919f0b0459c46ad904a233a097c12f0d59110e2218f609ab7097c7c14d4d867e3fea69cc785169934a659e8a669a3f1d947954d15808223ea003c803000d33b68d28a7e99cf2b245518a230bb629d2388c7ed0e22154a003c805000d32ee43e888121ee1e8c7064c8b9fe6086a611c7830dee347a5fccb5f15a22b6452d8a7515a63c8c51187830c1a3454436494595b22b3452d8a751e46288c4a68d150c1924362db88c4867b16dc19e8840918b0d14420483f8c3a0bfc50c4749a32605fc3a946cb8bfe221a2bbc10f028515be8ca8a751546288c17f8acd15922a8c53a8a230d96307c2ed4007800e2b5a20ac8a50aa215bc4204339900e29aa003cacf15a2105400383391cf647ec56c4415867215dc20a8b05160e2a648b74415951a10545684621915216dc1a18840882b15dc19c8415128a308a20ac0070aee0ce420a902f21f222a456981010eb22b6472f887d07c21e046b785230bc217b4403883e882b001c2bb8339011a308c45485b31082397c35c83e1082a151401e45db857a0bfc3a445778672001c0468a8d15a22b3c56991fb15922a8c42386ed0d2e1d6456c881f06e2224c43e88530f0228045018d391af2343c6a785b30d521b443e1844908c214b425b4339800e0ce4310456f8ade1a4c345810f0262059a2b7c8a50aa2205434580b920510ce64528ad1159e15bc196902b06720d041a18a751fd62adc65d88210aee3b54564456f959e2b4454682f31546322c2ed858500da201c8298e7b056e2b6440c83b90ade302c1988d1319ce29d22edca8d159e2b44564881f17f22b44564881f151a322c5518371108e0bcc452865d14ea465415e890d0bb6154434585ed118924365678a8d067a0d1448648c5944634a4462894a99172b3c568865d0b6616a42db8ac9103e176c5fcc327066224362b7890c8c432a34003808d114a21042d4862118ee16dc2d9801f0cba17144038baf15a22b3c403858d00b332ec4238ab715922b642338058975f0ab410d821d02fa42bc0d5843504ba356a4bcc6971296253c68989a913aa283c2ae855f245a310c4bc8b528c431884003490d98ee2b62310c08d114a21042db85a90b66201c8298c771b6e355c568801f1546288c55b8ac915b20c2c23386f10ade0ee46058d0f0f8e310c0c28f3a8bb717142ed461d85ea0be450f45db908e2b445678aa31446465453a8ab715921a5c1b882bd05fe1bc4694894b184e2ff44ad818d181a07964df81e506ad001e0038dd088772b3c52d8ad313da2902003ca8d0c42001c8298e0106ee10ec4fd8c8b15a61d64567443b908e22548298881076221f44ac910f018e17ac2918ef4800f37444038e01000e2b44053ca8d159e2b345518a5b15a63d144238b5d06620d145039195014e288a003ce010c4202342ed8f671c8216c456880070fde2b4c00f8a8d159e2b345518a5b1e8a2adc511914f0eb21bb45ae830b1402280c29b8d4f030a353467640078bb6159c70085c5151a2b3c5518a5b15a63d148a788470eb21a5c3768b5d056e2fe45008a231af237944c9830b121a3054354843b000d176e3108bbf159a2b442ed8e01011a2a345678ac91546296c5698f45229e1a5c3768b5d056e1f3c0088a01140a281c5d78d791bca264c4dd88cb21f6288c60a855d0abe0c2c16c8bd302a2064c0c588b91d2634d430e86709caf0af44008d9e9c1b16b401e8139027a2f6c2f54e0198ee18826ced02715a1) (ReplayFast.packedGroup 6 0x1e66401912b179624441e6880521a61e6487bc6470c9600f41ea8ba2a1db192c323910f24651e661e691610c0a43dc876800d046a1e6483081ad090e060c89c81d90836488a876d0ed0ed248ec00750ed879a43b48b0512b802a2442887c3d5007943de91980e507ae0f54603803ca1db18447c2c0dd0bd633e626d800e979724441e983cd065a310404882e91796191c01e8ff320292f2e5e5891107a60cb41748ea9005e134c13385011f0a3bda5e5c3cd12220cb4620809107a627f48768edb1f8200f400784d508fa17ac2f080dd1006184427e89c892230f3467c80070c26200c48890530c96434c56b910516be43dc5068bcb15b143de5af8bfd12b643d43ab8a8d1672475410f90bd0e9924464038cf912222b64568881921d11ce604483330e7124464019053079a33e4003864b0c8e184c198803d038e0ba41d8803d15b22b5c889875715a2206448842a3854640be0e3821a8e731ce47264cf9a21e434c1e6880320a6201c402912b15ae441467c86130c8e192c87b902f007944ae869880710060f3467c920707ca2e8a891c7ed0fc609f4157510f95b2201c8875119a27217aa88bc2a30435443e887910521a6200c1e6905319f2184c323864b21ef2a8c53a8ad7007a0efc6928757122133e667c90f6a21f0f3486983311db6200c40390ed21ef4184815803ca1db0cc476d9206a147061410b4f45956e16745114ce58b0616147af8ce48aaf12fc25e84f70aad367e5558a7d1b3e291a78dcaa314460bfc53a4ce39546338c52d497f866225fa76dc3e52031338e17a8ce29a3b068c3604d178b0616142228ce596d217aa4f1c8031b391ece3d989e3192b096c0d64a3984ba06b24eac5831ebe17824bdc27d043525e612f83ae92cb097c5d5495f811232524a7c4ff08bd1ce661982ec88d3201c52e43cd879a2b22232cd1710d910960788854879b428c4128c9f1e8a36dc40284252146200c4128c9f1db62b448298465079a2b32232c803114e0ab4399834110e628e483082670bca1dac0719146879b2b3c56b8a4115b229d434b86f305ee210c30f82b5079a272c87d8ce51296253c6898c2713aa283c6d9895f1a3a25ec27543cd94ea0ad4566861f10860bdc37986971c7e2adc234846708ca25e478d873913a2275468783cd184e28446d9895f09d6259276dc425104a327c1e9832d05d23aa4016802f0ed248fc8788ef7217a1ccc4398edaa14720144128c9f1006428c869c8031d4320146ce4799846a1e648698797007a038c1b48ea1072d436602f807f00a11e663cc823321a53c1e5c7803097571dfc88a8baa884b201c212440d8dee3c1a147c3bb051e1032366c2b505ea1b344b050cf87da2202857c2b51325109640284249d9b29041848a7522b60ad4766414d829a19b2212c803084942ae01e8cad87da32b2851c55f21432ea46568f2b807a3ade75b80e5170932b607191d7006e193c656845b89b6116a75bc7ad04663adc26d87548abf193479284d90f562d8c2f58605222a0d843a844259e5636747958825193e1e142af8b65084a424e30291148abf157c01e478587d61eb480a455f8c9e40aa2aecd0f1a260ad477789930aba157c4a388bd0da21e1447250119ca20f448098050a0130bac80882f09f1b21bc43583b10f0234da4b0c843056a0efc17a89609e57200c8298f8d2126402456c85210c2636dc4128c9f24aa3cac06e87570bd20b0c1b283b115ae2446421891121e9424e8048825193e418626c923724a940267c68803104a327c83086591ca204ec09f814105860dac1e885e9075e04440289008a0c3209464f8803205600f467ccd250ed6006413382c319f140be55a8a8705ea0ad41c08b0d162a29444d787571a4940ae01b80e30bca17ac27982c30c220da40898fef2013136c11a800e9f1b209464f8f45a3ce224487b90ab18ed3ac68f18ade9bf316dc7c74df5908e212c5904da1a2fe2aaa69ac84b057a37d2683c21d043209e40ed4c9f95aa2fe4829450982a21422611c3ef0add2fe60088ad4892b1eb444c82a50eca3ac424a48c5a4b6204a461c3411bf11b363668ecc8023004456841e58e662312008ca8d1006004202cc5b31185004681780110c7218dc31d8613058201640f24bd3803a23a202cc03d15ae2b6402c8805242d01662e28d57054a22a45e980590c4205941a185b70e6610cc01083db1f1d0166351865d003e01643998bae80b32adc564915300b12ebe1a08baf1ea92f4e15287310f32378a0f2cdb70cba17140f24ba1914a1cc42a88c9e83cb0adc5518ad915ae0dbc4259039077240ec1b984ed141a2ff44ad81e480230044338c67115a121ce4538341055a21cc32c81411a0d25be4028ade928b1fac6d087e48ce31a5c6ab401195a240bc0088ac9128a36dc338861305822a345698ad910961e0c4358a0f141a308c5fe8ab710062e848a28659089a25ba5d0cad71f9a1d5c8d6496f828204fc40182c115ae45144b78bf8928b19343278895007a21de1f090088ce3229c43b8db721ee19c243bca8d058221dc4a249cb868616e475c48778686229c43b87b9055a1ccc4398659028240aa4a2c2c110ee229c56489450f720ab4399887320a2196243bc64d0ce3193c01e83e10add00460088bbf1b6d15be4489256889b16e400d87371ad6196409f81351281029e3b291128023))) (q (ReplayFast.packedGroup 6 0x24461418c5c882f149429486e08823200c00380050822105c40284890dbb038c0a091d6891324a401e4417800e201c208800509121c544a08929007a038c488800f09b638cc849874b082e1b744e44941800e122438a8411000a4804494cecf0f5208cc3aa85df12ca488a244c4890822001400389290cb210546d5923321c924a62448807000a038c161c1411222003c26d8e3305860d92488c13f0282404245dc8550eb24472267c6591d3e1052244c0070822001431d8dab2402116e3d482330eaa317467c441384fa09e4371428384fe0a0c37144119006001c51c8007000a14942948e250a4218dc01d80390cfe27ac84984ff227a2d5c00742678906133a002c0070822099c00243cd8c4222a42d984bf11860072133c4d90f4e1222002c411000e00143c98f97048708b43b5874c800b1044003800504861c8440182671f2e20c441b90a7026600f48ee825d1d9d099e22d8ce48487001411a84111006001c4128f97100e00ac829880504ce0ec46d583e707ae038c2f283690bda0db45c1825b0f02060c0e286df0486133c6dd891084cf116c69b825d23b9001600380050e421c54208880304ce3e5c2aa83cd08262e6445d803d1ab63b3a209cba3001e136c4f543cd9f2e00ac4038803006e0f347d5800f1fde04cc03588310b6e1a4a002c4111006001c1338f97100e00ac2098037079a3eac0078fef027a0f5c03580050b6230a2209cdab232e34dc007877109b600f43d489ea800b001c208880304ce201c7cb802b082636ec1168825006e0f347d5800f20e63fbc1d8813d026622ec2f6806b06da2e0c82988050f02001437384851282090c488cdf916362ad45288b0d0eb234c2121d0bb16323f845278ab3229a0ad417a8242800b20148298dbb035e2b5c6fc8b1b156a2a1c58687591ed200147ad4413882636ac69b8979216d104e1f38faa8823001c488871b17d23c3c004800d19a2397c01c879d191a004465586e1038a07440c08bfb00420fec04d8807114e1fac20c8413082221041b489290b793d7e36f87e6840700b41014f0f800e244438d8e5f0f3a089437085eb08fe492a72fc91110062fa4003871b1e1d28e626c87a71775244600389111006201433f84d921261782488cbe91696001c7af87150e4624444018007100e397c01e91dd14723b3a7afcbe91006001c787cdab07ae397e403902a92232fa4003891107ae397c6d549119222397e003871510062fa472f80e506c2003c7ce909316e1397e003871510062fa42f585e509e6136c84986112226044c7f7800e9223200c5f480071b56201c4884dab882a30cc5e086e29a23044c9118fee97d3001c688871b17d2323472f4be99a22200c8cb80070e36397c01c803b0f3a00441128cab0dc211fc28c800f038a06045f4836b01ba36ac45390c322161f8a6d5c71b1bbe36ac40389789cbf001c38d8e5f19a2460c01e4e5f9006001c8cb8d371f0a00625abc47f16ad38de71b800e9a23344440280071e1e344472f80069e1f19fc30190929cbf2e643d38f9d1e1d344640188051a22424c72f4d119006344272fc0071a6f116c8e94d11a32e001c22d8f9d001e339669b8ba38f5200f220ac6e71fe61b82112c5230a3e1b82008c6e30a4e1b9a003c011045e18e444980071cbe18e443e87ab17510046117882520a608940088635000d08961178ba30c6a16a42678585209a10544548225200600f41ea8d10844b18d42c2904d13aa3d7c2fe8f93218608941b183d307aa339401e81651a4b14643494415845e2e8c31a85a90b0a201469290d30e621052826c0e3027a4552692c22f174618d42678f5f0bd6038c2d489d51f260894300904d21a534461338ea8974708bc688863b0c6e184c8698803007a36dc5d18d2504660ec43ab801915ae2b64758907e9a23434c401822f1f2e1dac6928d10921b2294399890c9a23418401e8db701c6116c68885e5076208b43b585ed15ae0da43a68ad906da1e046fc50e986623b6a133c02f0bfa099a826d0bd00321d425e9c8a90b66230c3108bd29de72db45194d179de6345c1fd4fab8c76116a37eccbd0dfa2af25d7c8a50e662ebc486801e8dfb1bf45824eb186da3836421886f18f2390a6fcc8431f55377e157824d04ae0d8a6d0c25d0355345e13d87ea997727dc2164c8b868605946fc4c31845a26243a94bcb9d622b825b6ca2d145e040451547999b422ab22ecc121081514be15a82f50849116e1e680e3232e475c00743cd806e00e422d422f879a08bc324800716da200c403852f1222224465d9165110114be32488030a5e2f2c41985d911020fac1f48bc10f3238325e5c0391959244601c902a8f33148c88c422f879a244411780070c8e192c4038bcb0b5a434c3cc8f5518612f2e40383cd045e001c32586471222434c3cc910521d2229c1a08f55055a1ccc2d88945003e322a3ccc8a7065a1ce43cc803c8f6729945368a6b209a298a3ccc2a507b6377a258c02d00561dfa1c7c2870ea908be4018bcb12220f343cc85ad045e272c87b85852006345c5b4910f22aa00241eb8092845f0f343cc8803225624441c786470c9643b44038805007a0f5411990151d523fcc01784d3035a1d4c11784ff09610e3e2d685830b0a11dc239910f046a43244038805007a0f543d99015071e06b465a510f801e012c91983d51fdd) (q (ReplayFast.packedGroup 6 0x3d44719485d964a21725fdcb25040a074c723803d07c6443a324c18103a9127624e87ab03a61364747887c8baf2b345518a5b0bae288a24ec809093a074c102864917d3238c723449d901212743d281d30c934964326449d8c92074c24e82050f3e0fcc43e8b6390be41ca3cfc20503a61e7c5b190aa8f3f21843cf803c96c71eac26c8b630bd6181406e8f0697572e3c30848618f5621f426c8b631f9221841168750966b35340be81da965b1e6c85d4b0795f633ac57c4a918396144a4edc0851eb51ec6385870d147d06fe0df8b1720562c1a0dfca91037e293224ac261162e116e583870515810986596826115850816102800703a6001401b87b1210e21f41f783e1106230a2102c20515a90c9e00589da840b0c9c0e987ad040a12544428b351c1e21f422d80a717032b445518a75159e1bbc642445b88b61f5c8894b35964a44e224ac1d30f5a12545fd487386e243ba42ecb811ac112560e98eb70f5a21f424a8037007621748ba449590e61eb4443887d050212548894873806e21cc0074b2d8dfe30da4edc4731fd10c9e2b389db064e3adc64f43278ace2c940e98b35064e1e8c442820513db20ac4068b2c864f074c19389ec895b12b45684b3583a6159c5928b350f462214102910e970333ac4158a7d166f0c045554b3593b6159c32649ed8f5a2fea4edc3270ace074c6029087050a00dc01d845b194a33422b7c30116690c9e0e9856f10120c9c2b38eb7193e19365928e328c93074c443456f8f462e92055d01f015512565c0886123c90c9e2b381d3210e0fbc7bc8b25221e2b520e9c64f0c9a00f424a8007105e19247a98889112a15bc3d68eb7151a2b4c5518ad71482276c0e983270dc6296c38a830913da2b3a4edc495000e19247a98895154615bc569882f14823adc546888915ae0dc43d68a75232a0af44ed8b8d12d520be39185308c93001c3d6864f0c9a192414282811b563e9c3aa87212061177e6758ade892b3adc32485df193e2c945688495095b2cf456944959d6e12b42ef8ad10c92327c592864f092a1a0e6758ace8bbf2b543248b250f5a177c0e98fee8bbf12b45f486830c922c943d68d7d10561bac179853105061b8c6d88d190e9a1d540e784db0bbe003c406805f1ff22eaa341c88f10ed12b63248b251d6e2cdc64f8683105e12b43248eb7193e443c1f78ad11afa1be437d8ab71482418479b8a231806296a89ccaa52257350453b510f954623166a08a74905f2c94459900d166620ba341c8c5166e1a0c4048b288d073adc3248b370d06327a417caa314ea0c044174b378c922c948878ad519d21eb46be882b0dd647b437181d3166d443e3248b250c9e193488788b31ea636ac88ec6eb223335f456a510f95aa19245928d7d0dd614c44058c1e84bf10b421990c31226097c08683aca1ef2bec37c8abaa1e335f4736cea9157e1c1458246879cda2902193c3270d0d43b69048ad2a1a70c344154f2b9e562afc3858b0e88b700dc01d845a9e231f7478850bb913221f285bc1cb0dc941fe1c58e44a0c30cbc00d82a2a0a30e2c8904d9f9b3e2a52826c01b11d140ae3838a4aa02300e426c89f097f72fec44340df867e037a7f9c475088d3fbe79686e29fc3464441549e793ce29327d5c75922753d3e7ce85e10bca134c06b80191e9d3e16707887d07c622ca7bbcf9d0bca121c09b8bd69ac3358453f4f1184ee1d32149c90f1e220a4a7adc32505d53cae37a86f915813c3e179882a9dc30aa40d0821c99f714b467d4ea98dde397e37c8abc9c672ca46be4e258552087412e87e69ac335045564d37965a20aa698c42f235610ca697ce6d149d33e62c18ce58b1a35f2668c7a519a2136c2428fa7186609fc7a987d70e9933462678b9105023d4a62ed0d5105530de3858abc9853221c3658daa983f36e441542618e022c220fbc2a7085607dc1304c058f62421c5fdc87d07c222ca5f4c8991eed2eb68be8a92974705646b04b998e0a1c1c51f4b5788ea12da58dc14f08151b2e3d786ca94731e6c5d6452f870214ba078c3811eb60ad417a80f092f700f47f9897a93ef0b8460f8fb09317473454b49798c9a30da4b2c417044a17aa298c7a90a6125063d3898a9253072c198891197da3712439c4db13e1133e3d48754800b0014267864f0f3f0fb48c146dd912a0f647a944cf800a133c3268f2a899f001400386790dba133c01e8831186d1b7600380050cf20394602803c8cf30fac84344cf899e00f451c8006899f0014003800f06be116e6d5908700790d7e3d7847f0dc10b0e8148006800b001422d863b000e0d7c38d82c30c9621cc0a080e3006e41443c991d71dc1116e003800506be1c6c20b845b0913334401e445b8586001c1af871b114e001420b841508b619642408dab099e2444007445b882e48043cf82a5197e26e433c874e86bf2014002835f0c960b0c8288dbb0282038c40186131ca23aa41e8836d09a62eac719874b0bda1e0456b8ad90823210c697886a86bf200c002800708221c54494835f147200f21afc007000a0b0c40184110e2a24a401e88030e2a24a439191df0a4214a433f882703aa1d544fb8bab07a60cb41af91fe8823105c40284888587001400384110e36105c1618cd10dba00f2161c007000a104438d84171006201c3c9824321e2037422d863b0585116e6d5845b0079) (ReplayFast.packedGroup 6 0x151c45643a9834a1c9400d83a909352bbe0e482a104352bb603f800f08ea318a372c0af034a1c9419f801b102e02c416a89f5007a01fc09e800f085611d4255c1f50dcd126e23c854109750ea605781a5101a0e84392833f0036205c05885af0b6a16e4228849b09fe13f4007867d0102013c40583a905aa27d401e80110dc207d43ce915c87530ea489287250b1a0db41c686e5043607241fe8433115a2edc25546e580da0ab42f48aec8743069439285af015e16d42dc858d00da0cfc0e98cdb21e61b9416a8d4d06da0e841c682ad101a2bb65768b0b1632348458e46e5834a1c9419f801b102e2bbc15081f50dc92bbe392821b03920eac1f1813f1c8d2bb642d8a0118de2bb45778d2115e62b947978afe95df2bc457e8f2f15c52bb65768af91e5e2b7a1d5c3ab19551b96372803d00fe3e0400741a5834a0cfc40680b10b72163488e899d055a22646598ff517d60f8c619499d9652446242dc2c510b5069619f80af101a26740d282d5074236720d2c99d034a202c6ce499d81620cfc00d82ad0e6a3fd46a6817d05ce244c0cd81a515de003c40584511b3a006c39a854d133a12ea577c1a5067e006c040880b1b3a1cd42a6899d0336069425d84ff1016367415687e704360a1c0ed42e793ea086c21582e703b527d601d80370542086c619842a93db0cfc00d8a09097e12f40af84f70d6b244c35a8030933b0cfc00d899d010611dc2398087001e326c01e499d867e006c4ce821b1a9a05f444689010102071c01e8471128122360ed803b006e22324cec2ad101620346ce497997962ba24a0c00f013624a60cd81c304312236245800b013521e609e83fc8cfb01fc0ac88fc8c7337140e58bec8997147429486928967020c7f1439b9c6a1612161c381052a3be4204411f9a26302a08ec11f023a0b820e9c39b0586074a1cdcad503a618e4265900509960e6c0e9863909662b4a327c76b13ea1f921cdc4cb03a618e43da8d650cfa0e6c3278877125119f61ff81d30c7235943da864f073740341cd44cb83a6225c569894109b225e40e9867d1136132c551467d83a618e433e44cb83a622344a0899d1136225c43c89ed0dea25e40e98639011a3c9474084cb167a2f9c8588c712342203422e91370a8a38524f6c94103a6225c44d888d15a221e601d89790072074c31c87ab1e4a0fcc43c8a9121821ec4638497989b21eac0e9863917763e5c2f59241249525060e9889715a6074c44d8aa3128225e40e9863918da00f41f88b45061a0c6452d89db144525e60e9863915a2391c1f78be8928325040e988971136193e3278aa2928329d40e9889b111a42845518979060226740e986391c8e0ec43d2806512822a324cec1d3111a2b5a4bcc2bd151925065c68c8512961bac63e8c0087370e6c01e4929807a1ae455148c9a1aa2f4241ec3e911011b2e51e831b143d193e53a8b331909170e0ac8f288737193c6cc42058f4648520e9c39b100a0e6c0e980070f4a21f444a8e471472170c002820510f226745de86cb0bca1614464883d0dc51b2e1cd8005040a074c0038e470f4a21f444a85c3147221e44ce86cb0e421b8c46485e4887710ec54648c98c0a424c756874c90f32fa426c867f22162502365c39b03a6001c3d2887d000a391c74086cb090a20c437046cb800a001c4bc88950d952186222848490bf1c8c494477995ae2b4c56790ed0ef22ada413c72119551de638087268b87200c1cd455f933e15d21cdc39b15a912763bc87e68737074c1cd849d0abe23242e18c0716ca404406d8baa8abf170c1cd81d30abe1eac68f8d8a8f3f1c4c370455f8b860e6c24e87ab09b2301c792855f177603740728361001e00645b845c390120e6c24e81d3174e13644308ef508ee120c5948fe6884f338c53a439b893a08140e9803d073632b43cf808d104e0fc4048888117f631245eb8585101e217c2e1849b05d60bc4194842703ae050c0be80d713121b02413c79f0736074c102849d007a27b442f8b8b03a6081401e879f1852209a42fccad010e217c5eb8f7710f2121a4f6c79f0736074c102849d007a209c1f18f5113da2e2c0e98205007a1e7c41383e31809170e2e18e4093db32b4043885f17ae3ddc2438605222a2bba413c79f03a6081424e803d073632b45fd8e81027a2f5c2c284870b1a217c62e479f83a6081424e803d0736391c3d2813d026604e47c28eb517ae16142f585e50b86134c3088113208243943cf91f500423c3c05d479f838a3c0a1cdc1d3093a081401e839b104e3a043cf813d17ae121c42f85850b1a0fc41f18c5c904f202424e81d30f3e4964102803d1652209c0488ce50b09209e3cf81d324b22ca424e8ca1040a00f441390ff10bf021c76948278f3e12740e98881040a00f442f8f768f3f074c102849d007a391c5b18c388eeb3c3c17546838d062b421cdcfc90eea08b41cd8f9b16e2446c71b449d893a2b52326c4d9176a209c5c88ead0dc512760e9879f093a1eac79284d9104e1d5484a80092021127610281d30c9a2fa424e83df1ea22c94256449d83a6081424e864d83a60814592864d13da30de01e8c2987c63d4425649eda4a6391a42ecd411509193659289ed040a074c42e8be918520f7c7a8864c9853074c102885d093b12744718bfb910e3c14440485d840a2fec42e925317f6217459281d3180b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ce644a8b3590ee402c7be4aef8eb23922339c1510b3a19ca576c61906e5144662a878d0a221b624f6c7fd05720aec45e8e5b11ca1e3c36949cd97e21ee24cec259056509a6032830d1815052e0a58268842f093410b498f8aa21cd425f4941855a1cd46f14937856e3022466c615119924ae3998be0911b16cc39889369107154425c4875822a183a041c0870106122400748578b0204fc20a47f18b5a11ec39087d58b06105c20a813f0b0d1b964c78d3a8dbf427437346b798a23ad40438bb68d132d0c24081cb0e320044548908b001e36d48448cc68cfb283c43a416791d200e46b5868b0d26043c0b34659915216cc46146558c3e185454381d314f114de29b90008a132aac5158509229517c685a803c8bbf2b7457385ef15b5170e2208cc28a832b640e984f79bce2b2225ecea5167245ea25dc9ff15b512ae53c83bf154d126e5128add19fe2a92214c413197d10661b8885687531904772438f9daa467c771425d87a2404c1b2425b9b7e45ec436424f83221c0c3ac853681430ad44e289cd16d624ac5f182e303de0284165414d8be205320fbc2c515ad069673182ed05d6190431e8c3282470e0409141a39d5a0e3a0d0c13f010102c661f8b4307ba2f02056c47508a612ea04bc01b067e2bbc03f82ad19c2353401e8159012e00ac12e824f04b6068c0fb8435095204f405d8069213602b436f849f1c4902b625d87d5190d025e00d807f055a0cfc6708d4d038a025c0ac8cd515de00c40d580ad225a11d422984bb0162170c21a813d022202ea058c7d50fe102b619f805d0cf9025e016802f0a9a06ac22b87771ebe12ea03fc33f003601fc05881a50e4a2bbc40b81a10062025c1568ce11a9a0ea401e81590176017c056847522590ea62a6849b0f3a13fc3f3409780360694392833f15de025c02f867d013700f423c8e54812f02c40d08031034a0cfc00d8725102e026c04b8475001d025e0d2833f00361c9440b800f012e006c0d287250b6a20340558ff28343069439281a085cf2b3c3778ad083b7163488c41a5812e16e42c6880d034907062ef8ae0834b1a0c56a40b180fe0cfc031815f11f902be19f801b166a086a056c33f00363b84018801b0a9a12ec04dc451001d025e03f833f0036030465780b101be017c0ac8097034a02b40e0809b015e069403f80df02b2006c19f872515de00f2057c0af11d212f42ab84f71dc200c2057c72f0e6a1cdc057409b80fe006c19f80c100be025c06f8159034a02b40e08caf083201fc06f801b067e030402f81a502b202b40078475007a0bbc04d41c1a42616220d2c09700fe323c0d280b100361c9423c84bf0a8200c40d0c1a1054e35320d2c2c120a601fc00d833f0182017c65783a9034a203405741a5867e006c15685470436353425f817d08e2003a057cb251339025e405807f003632bc04b8d6b0dd61cbc39a87250e6e367432882e6812f01fc06f815900360cfc060805f195e02040569213003601fc06f8159195e025a056c19b21d5025e2c380818caa074c32c407f901602b40d28087010601fc040873701c202bc05880e901120cfc00d81c1012e0a8414282130d6e066c018800f08a213449064097807a0ff423b838d06d208b411a8031001e114404b41c187c2401c01e40b1867e018c0af8a08815b06940438083015e0cfc00d81db038211cc25c8c19015e0cfc0568a0902be1ad2056c33f00c602b405841c1801e066c0e0803d08ee12e428d900283b70694043808300fe020439a872f015e0cfc00d8429015a057c0ed803d0d6a1144007819b0381128635b803088530694040872f00fe021c39a80af067e006c504806301621144025819b038200f40edd0071b39069619f81a5010a076c03180ad085212842a2854b007a0f6c05844a1815e02040d2880b08521cd4397807f1b3a41c41ef86430d1110a604084198e6e0ea637582e683b701fc0408737221a1bac057833f03b628221d0cacf15aa348456941a580fe020439b910d0dd602bc19f801b034a3e3c0edc165164a34ca070c1d301c1069604087370e5e1cd403f80af067e006c09e8159027e282403180b1005e069425081db074218248388d9c87432c942568ad483b704fc01b80390d1a2c9440581db1b39069609e80b10e6e1bac0d2804b08a212e42a582e6834b04f4058813f0e6e1cbc375800d034a0b9e592911883b730dc56a41a58a9612e4660868c810301fc057801b010200e4043880d034a00347fe41a5815e0cfc0408159141201fc042801b01370b4c683408180fe02bc19f801b013628244f6880d034a00f423b8d6b08e2149c4a080090102202c0ed821b055a10a420c88831b39069605789ed00fe0cfc00d82a11a9a086c0cd81c7111a020c909409b80fe02bc19f801b00be018c05682e70096069425e847108e600f404d82a1205d0b9e006819b101a326401e894108ee3fda0d2c04b08a2244c01882a705cd01fe057833f00361c94577807f007a11e44f684bf00be147461f8c35013501fe392833f0036205c057807f027a05640078a0908ea018c25f84bd09ee02c6489920b006102be19f801b034a1c9440b80af00721b945768912815f006c19f81a50e4a2bbc1d080af016216bc2da85b9007a11e41d4891316c612ac16a4b6392261c94577803d08f2203466a809b0016202c22e84350976) (ReplayFast.packedGroup 6 0x10bc216810f04b200c2288c5670cba18542889106929f277482941a581120692288c1d315e10a6e2f7894e83d71bcc0da89251296274450681eb025606cc288829a96df06d417b86f31d79047e08f8f68887317442e780f308722dba4fecc53058d1ce660583811ced160619985b11cc62d1c39c89fd0b011ce62d88b470906398c0a0873893cb0e7c2154581a1ca16046da499d828236aa388c7ef0702277462389e48bc320140038e750bc220bc01e40ab843a08641fb8279056626740178753212202aa0d5cda1035600bc388461d8c3a286c529830b14e1195653d865514ed39d62d880871e9137ae6f58c349cc3120437041d9850a076272dc63f10f9093e1848b5d0702093c50047998f322aca72ac133214d39067798a349c6f2b645688819228938d6328906a907f27e48df4727908a1c9a30ec83f0c3a295a5b2cf530f4a35940a0808116ca32242928cf49c2b0adc4ca498788ce261c4c646078c0e2f7a0edc1db159537ee53b855b14f1238e565884d11c524de5368b0d153e2ad45288b151bf624da471cacf151a29045688a5b126e2a8a409ceaf102608144714813902619147984e0f90fe050443e4e0b953e0adc536408b8116003a5b5c45d096d262e7f58de516d6262a6f7c28704f21f926f5c5ad0e4211ec7468de98a52082a6f3c8951f71378e0b288ab0869374e1028cb088471f9c21187e29b7f34ec43f4d9f885647a46c8d0dd05d10e8e30483a320c9351e1528d46996332c435c8d909b3305942da86948dbf1b7c3704d95914621926c8c6430079362e805900d1b2a00f252eca5d1bd6187c0e98a6c96072aa45818d4b152535860a080809a7b0abc3f3406180c2003a322c6430c8934ee29480809a6710bc21a827b05611916322803c9a5b14946f4455f8abe2652488c1cb0e3e244268fcec710a1346e2c684b698030af44008c009a0f1d3429187528aff1e9c2bf4cff8e9a1d5427a84dc99cb21f443f8d9b20f527fe2b885750c2a27fa65fc32918810f961f28efe996b00e401d83f8840308045664bc195822b1455e8101157d0fee1b4836302720fea5cdc7831ec52e2e55b8acb159a2b2427b8e3f1a3634f44c646738a7619ca4bdc9bb1ce9253e30c8d2c84bb3e745cd404d809a097242bcad9159a2b2c8768fda8e8b08d41b443c78f1e0f1c5d946ad8d3a398210bd0e7006e25ea0ccc199042e462a2d0c1cf196a1b8a29fc4810967160c31e820b8b0e215c2c140938d5a2b9451885971585023e16991a3041616342c38583027e18f4047803d01261ea46e942d397162b52047cad504120b4c39291a30b1a082c2c3808f1a32274a1d0c03d03aa477a169c58d04161f548d142538e2e084620b84148417468c23d82098b422b520fdc4f5212232fa0edc619159902d655d8619158d01464058ce5131201fc19a805100be076c0fd800f100e07140cd818304a61d14371877f222a13ec1048483219a02d42c683a0816b021c0ac85850186050410880b4841312142928d070b1a46e42c74207827e3e3a100d0ed0cd507ee0ed8481101633944c4807f100e2b5489b826083eb005475641db80a2017c03f880b19ca26244a781db0f4e1ba40e28def001d076e19a81f50dc21ba437587230392081c100803d03b612a20fac05100fe202c6728989129e1d0c3a2805f05a6111c00781c5030503ae1eb836280a30cd416a81f502b2014460781fa80a307d40ac8165066a202c67286b509ea26247fc807f00a2120c71f88071a0d014692f8335007a14fc3d482a1039220bc2678233085a22b40e98e4701d6020487284b300a107d619a880b19ca1ad427a82d513123fe488a807f129e1d5c5e082a1041607d410486e3002202ec06287810f4a00f4880858d1a0e258c67f4d0b9e462b625e0c33524be10ac5e08d0b0a7e1e9c3aa8015212907ee37081fb0dd114fe29f84cf0079342e09c90d897830cd4215925f00fe003c403844708fe14fc3aa8bc1027a02fc2c68d068a7f4254140853e9a0f098456a4cff95ee07dc3bc4ce5805a00ac1cf80631c161dfa130c2611af902d621580b5042508060e48201174600f2671ca35060e2a1a668c307145d282e5058cd099ab05046c84ccd999a33468a0882a88b71c7c156821484c3098422d4cc38d5a35f265fc7430dc132ce3c987690fce32be277874a995b1da42a787e29943430c1eb8430993f05942da80de9937072c38f892699330d0c2d88840991f1a4434785510b8131f6760858a980f228c5ef842e8bc3301c26c86470bc204243d3867f138649545b3911498e31e7444c8d651f7614848ef90d71769318e23c8c86986f1c7c0ea450995f22c2c703850898532b3c37f8ad2983309341584c11951e0af453b4c09864a39324c7c5b50036263a2a1c15b0d1903f60c580011eb20b1c07e8542980b2ad40e98aa687df0fbc1f890b700792fa64b989fa97cf287c406831314ad2f8e00d8e630112342c09a901697c32a4434481cb16862f0409e82ec97af1c142cdc59b1af92f2e0e98bcb0e9a1d2c84a802f21212f2e0e9876f0ee2424484a875484eb21ac13a886e977b0cfc60845918b2219b2393c53b0bde1c9a5d5c6b9112621dc5d3c03d0c8640125c8ca8714ee36ec7b14b8d915221025b8c2c106de0b1c8f98ace96d7344c4c986971b3d2d962ff887f0a5222025b1c01b1f6d)) (q (ReplayFast.packedGroup 6 0x138a686c5af0036418468681591cc635ac01e4daf91560ab42a890689b5b00145464971912e366c1c2c64510f903ee1c280650cea37e450a80fb12e13586674803c9abf206c6af4d358f3a318a334c55b0bde19a42b84d1182261842676c19b08b5335e1978fc48423161c2c180870421020e2408483010532c61c58d7c995716d47b64c5591a23022629c8ab122610bc2168163186b0aac0184c2191321e6c7dc4137984204dc0044c21a36604dc0744c139136335a5fccc550f1a3bea5f5cbed05d106962d581a497cf0bec15a812a97c71e4c5dec9270c9e3ab25d3c71f055a3e2c3f388ab173d2e6e0328ed084d30efc1344b938c5a0f0c4374b8d91363d046584b8982ca22ac5de41a5865606925accc3508f637a45ac4b7f8aa222ac2148bb719552d7e0e58b7306522fb25abc31910552cae1968b8c964314846b046658ab6199204ac13d0129180e3178c128a5b180c2964b03914a2102330c66116b5294e0b2832b0865204e40987950ece2e248898e0f07e5145628a826b1b1d27de7ea8e4b038e3b020b4c2ad11320f7c62489f717d604c40b449f787be0ca421649f1855a154439a87670fd927b62748f6116f10fc61e18dae840b0814322888110fa0fc45bf4657866616042d880891c9a001c2c38e630a4a050432b49e58122162c6da8481230927566758a9481631c640588b7293133c344808dad1f5d261e19785af17c5261653e86ff1501259e444887e91af1a5c46b455d904215721acc84306b121ce3fa89ec8d9b211c43945e390421b3208fc2f5023d0c0e1ff85e281430c0c0504951856a27da2b9c5670ae5235e40f89868c9b1e4c3264465903a1192130c82504c10b0e18482c28b8700342e148cd903a34d2457c81917350f1e42583c68f7720845c94419908e106213ec27d1e21036640d8f6281a71e943a5400f81b2003a033c0d3001d017602e800e80bf017c007400b8016019a034c00b00d103a600580e881db002c0764009801203a204ac00901291dce1f88c328b1311dc2d785888ee32d1472286fb14951dbe19a89e48edb00ec01b808118d91d1e44d900d19611d1656b884515951d0e57a8b010c2a2b9a35fcf4515991ac6867803c8ccb164c4664573a1f233b48ce8573131a01cc5104603a01a0fc45d345e395c629dc5738ae1151e290c3dd8aa48aaf224c29683ed07d62e9a296c893110221fc243c7ad0c89115656b8acb151a288c5519027159910c64fc8850842f189c53b83bf15490416590913110362b9a008c01112a10396298809a81b7414c534401194b60394546876d03a6036c0328825020a1dc43b787b91ede10c400882d3105635f46019191061a1c2c0e58be7144214c479d809a80231dbc3b8876d020a019441281d301b61ee47b78765002216348fa8b25003630bc23d87a70aad0046082806503a61db406d87b908621dbc3b88f6f0eca20ac6be82f305f60c34385801105f60bcc22a8a74802329c45508c3f0396006c008821688ab02c46e244318eca2b4a082c1d30eda1d9406d80e513121dbc0828ad3104a10c41698b3d145a300c532443195a22b6456b86f5104a22b40e6875708aa121c1d88431067e38da243c78300ca21b45068a8d17fa3f3452d44558f061bd403291bd10a6376c4fd8bd9167a21ac3328b0288631d5c0af825f085e0a2c1b68e08872b2bec29a8a2c846345b48b14105800e2b5206dc76515a6041406d80e50d4608c4082880503a6036c893876d01ca26243b88ad103a63e4c0e683950837074c56c43958eae106c1ca8ad688371e0c37a8a0313f6353c5ec8b3d0f8621ac2c691a30a5a184c5954395951a1d5c7e6898484bb2d1456841058ee23e4c4c491b70c6a04142f284db233508c65fc90b8839b37d45af8a9c820b201406d87711f2603940e989890ede1db43b291b70c6a46a484787470bca00f40819085115e073431a85e5001a074c893880d039e2da42d589d50b061a34251810505e60cfc899915f04622d1458a4231846231ec51d42318522294c51b915714c9073e2c2858b0b4e121a0e6c1cd0d7e060a06dc0db046213643a1825d007a073c35886e284bb08c43b8908e8463036c00487711f2603948db823104ba1d547568395007218dc4f84395801a432a12ec7a70bc600f2118c231099d036e3b88f9301b6003c7ce920309b6133c358828281b71db40e988050ee23e4c07289890eae036c2f291a90bd2184c31a863b0e8600f440686b1207e2b5c8928a8d14b62b6468583771c19039640281d315b2039412e898901ba1dc47c985e903a618d4892876d0c26106c56b425d95aa09740e9876d0eca22b440680e50c261dc44c4876f00ca03740e9875715a6296c56c884308360e541d884551c8627ec5ec8fe50f021e0c3aa8ad104662b341d881d315b214d4511843115460c341df88d7105629d45648ea323e910c6861801502be0ac4218445581ba30821cac1d315b2296c0328e0d07022a8c1ca80151cce1c34520441b8eae1d1c1b5836907623ac212ec76d15ad03964c480dd0ee2039420d874481cb262406e8be50ee21db412e80e5001e356c68840e584ba13642f5810901ca00c422a800e895f114c5ab412f82ca16d4346404f87a63b644b383931fa610b42178e71183209340188c411f82013c007812f0ee6180c257427985d209e46584af18a02) (q (ReplayFast.packedGroup 6 0x288c3e6830f148113162628aa2822b13145518bfd022a17223e6d1f1179104565fe811511520d3c4028acf23022b4c38d87931d062f8c3aa8cad2121172642781ed83ee350a08acd5715a213144338847056e040440c869713522a8c5658bfd15a6350c45384f712b624fc4238377109e0adc160834f03ee172c2bd83571eaa0ec48f98a41022a07b46c444c592b62ff442382b70f9a0ee4765875723aa380410f84c50b922af4568800710321a5c4c58aca8b9313143da8bfd1d96256c1dc8e0101ea1f3427682b7137e1d8a262cbfd1d96256c1dc8e0101ea1f3427691d5056e26fc49f884706ee131402088dd11b2235448b893311e2240c5698b5d0b923624185805a8b9305c40cb8ecb01ea0ee45698e2d00f225a4019878b17b203442e48870898b0b24166830902e22b4c46e8b5d0989262e2e589a893071ae485e893790ee0e12353c71f1f1505e63538178911b0a9445581651bc610cc6ad881090eb00bc015860e90db3f547898e4c8d33217c003467d80d601a447382ea8b87240485e4523950e0c1452844e38e3e0382265c5330c2e19aa262c917032d08560e582148783473c8dd82ea876b1a6406683b51d6613145a6421790d6085c43641b383661e3c1e08f94895728345fe8acd15ae2b2c5778ace839b2bdc00281cc842f085c25544578a96115c26044b59cd22b22220c6bb0e990cf65008d79073106b654681cd06ee10920d1c7210b6601642a889cb100a0f3400e8b7f08ea13046609178822b18841a18165086610bc7e1825700620454088869512c612d401040b98e9a1d4c29184dc816f200c57b40b38b66130425f84411995016639888a50aa202dc02c802f09fe448a02cc0b709c616cc39888a51082154405980590d1602e40ad81611ad6223401e844117421ddc22e40b3816e16cc39888a51082138c199833d0aa2200c1ce88051982170c2208007111a2bdc43a80b30172161c349867d0076132c59340b78e6222942a880b708521e4c59340b78e6222942a885b31082138c4c180b90d2a262c4028d6f0d26149405980b706660cf4401839d000e2bdc84888750c1e00ac08481ad0cfa11cc3209075007a345c8eb81a3235d19f6882861309ee196c01b8e51164e24dc3c0867c931700bc28091228cfb12f44c5867c89c7154445287310b66007444684c10882138c665c80508b919e601d8037010219e21f7c3ef03cd259e6c3899d12cd32a644a8c6990fe40f443e4aed8a4a361a42cc6e109061614443813d1b550fc642c8aec80e3206c1f88bcf00e1314604f8fb0828f0f0c0a38fb0987f31047a68d6692f717bc6bf861912f628124f2c24f20a5275e0448e4d1f0e08d46fb8589195214843aa4857940a26ec42b457b8b522e541628005151a2b642f6857b14ea207482f457b8b5208bc41b857b0f4e1ea4903803d0bca04e44f2457b8dc6398437081d10af6275c6334c05903a1ee25cac2c5045e17b45ca8bab8e4633a46469207007a1e4c7a74b958bda0b140028a8d15b208bc42f8a75078a2b4c41792070bca201482980c71f562b3a55ec7930e9927e63928cd291c70f7c195816514a610bc12b8d909127185430f8c048f0f016c0008d148d770a0c82487e68d6317bc35d463f98a216bc23d8c2f0e2e021c2c185291ba90fae43e887f07d636022abc6450d610e76402839c8a5b17d446c44b98c7e160c69290a6890f1e1c69c439d91c6121c25c88e3073a224c440828918ee2dec01c8e548973238c24384b886c70db41bb8363151912e6471852d11260e7446181d31006220435c8ccb051200f42a284cb0d1641c40b1801d0c1e13f425c452d8aae2a344338e7b0a82201c4718abd05122b3c1ce889303a614b4814879507e643e46e8813313f246f434785ed172a25247748e7b1a26339a5cad1bd15a6262c3ac8d84957b224c440499f851241da471c80711c524a63ac8f9e91c7224c55e8acf205224a45ca90531cf637445df887f10fa184c32283e1133e238c34b8ad091c70f840e989f9151a219c2a089a91296238c449894919cd267e0e989f910ce15045678ad10d2e264c5008ab715922a344fc86971c2a267c4c6915311c62a8c4868b5d15a52e5644989a09253224c55e89291fd52af643f887d07d619124d0c87d242a1912149c15d0079088641082f5052630044d48993132206e40db896b12ba280449e8cdf06aa2d6c16480f704421d6c837439da0520e724bbc82317290e762d48ac9073a24a6449852c873b20141ce4573900e295a1cec5a90aae2a3443385410b6616dc1ce8abd160a29f4515846712ee26846b485db17562aaa1cecad103a616a443385410aae2a3487c869714ea0af41ce8e0513510e76449858d0b5216dc2d988670a820e742b9861313a22adc67b8c68873b1a5c2d490f914ea26846b489990aae2a3443385a90a8216dc0e982bd135221345d58a270bb62a9a158c15d085e10cc1ce82b08f67298c5338a370e06219c3d9905314d2019462b8e6722421ee4359829181123a9c6288020820b2b4c5468867020a24a4829875905223f3440d8a01148635e438183989253219c6fe911e841b1c8c61f41678e6215442d987ed108208340b34421803624a42a885b508421304220805f11ce03026f4c6411fe117661e185d89bb73e6442a4db59122479c6c9ce351b25138e016854f09fa) (ReplayFast.packedGroup 6 0x2542166c891052f1e6c634426d8b1a20aa124c89b097108f644b89711b361e842ab4215855a0cfc7fa400f801e00c2097c165065216d43978c9f0036282481a808508ae00c4088811313ea00f42a28d6b025d06ae19181cb03ce1c945f6417d83963c0a0bcc5ed0a0235146fc41718e56312a07fce71026d03d63b28abc81df1e4c3b3874d0e961f943f1864f04ee145c27782af007a2f7c018886502122e5c5f140d192860a5a02bc3371bc501261538030808b0d0445382ad0e6624ac403821d02fa06aa019c17915b2011443b806517fa211c1bb803310aa24fc1608db90006172c34e404590ee2ff442383770066215449f81dd008a2c9c1ba404590ee01945fe8fcd108e0ddc42a84ed008a09244ad82b7118208f448480488067015c06880e1008a256c5fe884706ee3f3442a824909da03bc07a91d502e227645fe8fcd108e0ddc42a84ed008a092446c81ed00ae2c5c0c28179056e293411e80ff076e00cc4d440f5808a2ff47e6884706ee2154276824901c2034407788c112ae23cc0f68057162e02741ff818502f224fc15b83c515060cac07a8a4d047a0c7c07f82c9220626a207ac3c515060ec42638e4d224903be0f68057162e256c49f884706ee213c15b82c1069e03bc2fc80f506ea2bfc1ab82f3115605941d88d3081a303841ff8045030a07b44ad893f17fa211c1bb82b710aa09b406885f90bea03d41ba85cb06ae0bcc52083b1055a0bec20d8aeb09c639346a6821515ba2aec87b8c4c81a32ff47e6884706ee21542768045049201944ad82b71182242422d800303ba08f4024c9a9059a00cc000817106aa0d6c1e480d0806701145fe8fcd0492211c1bb885509da237449988c11212256c15b88fb00920344019812516f5116e2e5867e81c3015c56980e108b62ff42e4445b8b8a21dc5118bfd1f9a211c1bb885509da0114124893f056e0c4c7088535002d0856194821481ff2cc489383290396116a070c8770a5a038449f8bfd108e0ddc427834f10aa172c07f869d86ea19fa07fc8ab05820bcc8c880ff148119fe0328847008a2ff41bb88551f9a13b4124865d059a005a2e5c04517fa3f34124884706ee21542768057127e172a296c04500ae24fc5fe884706ee21dc7e6885509da092429685cb93d20c441ba87628a5b01940f685cb142e0b342718a26859b01145fe8fcd0492211c1bb885509da0edc29640e191561524166867f03da00e4022805717fa211c1bb8fcd10aa1d5c276824901c22bcc2fa8763217a06443f482ad149919fe022805703da2ff4423837700ca3f3442a84ed049203842e58a270bea1d8c46c8191076d172e375831318ad03863ab867f01c10b362a488ab17fa3f343ab87970fc508fe05d80bf0b6a008207fc2ad11a210cc4c1815d1b5e00f400f82a2808b24fc15b8377059a015c5fe88471f9a215427680ff008a1a8c11f876285f70c4452082fb0d3908fe49f82b706ee0b34423895b17fa3f3411f835b008226fc09283b110aa03fc1368d89109e0d3c43b831119ba0bec1898a4100b623b448180d10b8a2f542e5869d94f629c45c491908b97288c55181f7055a106e4558a52825b022c01e4045927e0adc1bb82cd17fa211c42a80ff1b1207b434e841b008a04b402d831315a904b65fe884706ee21547e684ed02f2256c15b88ed11e6240c460812d047e26fc586835b0792172c068469d97fa3f3449f82b706ee0b34423885501fe13b41368d8902f207b44ad80651662449c5848c9b025a293446088dd061e1e1a20dc93f056e0ddc1668bfd108e215407f8fcd09da36240f689a908360c4c02a8b091d56490a20dc847056e26a45fe8fcd127e0ddc166885501fe13b41368d8900ae07b44ad82c108362c243b1831122d208fc5208c9b06b62c14020869f0d3a386a20dcbfd108e0ddc42a80ff1f9a13b44ad82b7025a21c2136cad300af07b456a841b17fa05e43da8fcd0eb2211c47a837710aa256c032898b15b2015c48b80f51d3209b40b88efd1261245e5fe8fcd0eb2211c1bb885509da23d44ad82b71182237411e8909122e24cc4d4819704da01240b891a693172ff4423837710aa3f3427688f512b624fc15b8d89059a0c4c07f8871918223743c3c8f312661e1a20dcbfd108e0ddc0f681790f6a21547e684ed11ea256c49f82b70bea2b5456c88c111ba236403288f31266015c1db8d89059a0c4c3c343b797fa211c1bb88550bea3f34276895b056e21c457b417992b624fc5fe884706ee0adc4c5841b1f9a2154276887700ca2c9c5e482c906ea092446088dd1212245c4998aa315a609b402083b702f203421dbc033076e2dee03c91d482f3172c4d48c7b02f109b64238377056e0d5c74c826d00f12c9e1868aa295ef08f44d4487783da2b5235cc89b10ee1ae2543c89b0f4a24da20dc41b150e1ae644d89370d722dea543c41b113621da4c5cbfd108e0ddc7e687570836225c4ad82b70f2a1d3410f898b24a20d524c5c41b112e2ff47e687950c8a21fc3ab9112930710b47e1825e92d31e543a648f1912e260a438c5cb1cde05c474c441b97fa211c0e9884f06ee07dc42a423d849208f40bc41ed822a2b6420d8bfd109e0e740f6441b822a106a20bc417133913161a78fcd0eae1e4c4384115898a04540038bfd069e3f343ab8d5723022b4c3c988a70e3621c65de874c8f9b)))) (q (q (ReplayFast.packedGroup 6 0x229c74182ad093e1faa078c067100e201439180f10f26229c74182ad175e06664a285190fd503c6391806701e21884039885f0156200c8298ad902622a3456b80e11296288c5648a751e461832098c01500cd03c6055885f20a6200c402807315b21c8c07887810dc204c430990fd221221a46d191070eb20014546913b018e2f944b28484826301cc56c885f00ce066453a8bb102610666033880320a6283417d8131802a2a32078c8031b76073482980f1000a2a3408582fb1419042e45a865510d503c671f81cd1b4607dc4358a1313760802055c0670682200c03981cd100e20bc3918deb0156326431085b1114e2b4c10885e10902120c0fb803d010e05642c280c3017e267407887810dc607140ff805d17462e0c1288015075902ae3918deb00ce201c401880500e62b64417801f01561204241803d008a042c3258131033206b43c086e3038a46142f585e520ea134c68841ad90062b5c5698803039a2e54078419980e6201440380670e4637ac00f80450156120c417803d15b2217c085864b02622b4c4018481039a2da483185e5038a17b4846878101e104c60ae8130808b2ebc022410b8216057432081318b5222a4853410b90062b4c5118ad7159a2b2c55b8d570eb225ea078c803100a2b5c6ab87590ef102ae3918067100601cc0e6885f20a6201456c882f17723a0c37386e1035e1e043d3803d041616a40558015151a365c085837722da2a140788a3282172a3408589fb17b222d453a410b9b2e288c42d916d150a03c617c846481572fbc3258b6917ca418a033c80300e60734403880515b220bc39180671d061b8456987a7007a02ac6f5820b0b5216c40d6810b0c9640744e440ab8e46019c37087810dce06bc42f807310063a0c56981cd15b236ec0788a0d17fa0c7a033c80300e6073442f880720a6201456c87230156019c6dd8131124e06bc0cc800515ae13dc53a8aa3056a18741c08fcb12962ff449f89a91c863dac56741319b76073456c8ad302621e0437181af033200141ad821683332a3456b81ed1296339a098cad31b76073412d4067815620bc3918481090637ac01e801f00ce042c32085a90752418c09881c5214e20d4873410b90be01cc401880715a61c8c6f5801f0c3a0734829880515b220bc0d680050216365c56b91bd038a06645ca89fd0566428a0d6c6bf03ee2b5c42b820c8217418c30e81cd000a46146cb8ad7237a41d45ca80530849019e417803d10be200c03987230f26249c0e290630752019c002864b175646141fa8b8f0aee1842033c80320c60ea43c98deb100e18740e6905303ee2b5c0d685851066042c0338c9100324172085c945051641d4035802d0216154c0a187e307621d5c87a8a0711963bc455141ad900e414c401903d027641d4029804d1b2e06b2055c85f00e620bc391834505fe1b8c0d781c5015624341af8e611d3e16c473a80870b0a04ec09a9075018601740ff8c91196642421afc80315b236ec56b8aa320a60d7c4a58fcb14e90d7e8298bfd03da3b2c5468005058902ae8298ad915a602ac6dd831f06b728046898a751f962a8a18fcdbb100607348298805042e001454684bd15ae07b48c0894b15563da453e4217842e2bd45598a8515ce0ad417a899a815702ac74f42ff90060734829880515b21e043c987a715a600f40558dbb04b703c45068bfd04b50bee0f68ad684b72b5c10bcaa316ba2b3a106c8bb1afd03c610b800504b502ae40185b1010e21041d488b080e720bc39181d3073a1e94654820d0dc21b8c23081af038a0c7c1db8073068a0bec078880520a6201c17f80ab067315f46d0874c85ff2a34433854103a60e740fb8e3f15ae07b4564894b06b60ce432a90c7154503c603987230f4a0d1417d8ad3076e20bc654820d0dc6071418f839d03a62014829880718d220cc17f8ad71c7e2b24433854103a607dc3d286e3035e1b84230835b0672184c32a8e071c8e0ad43ac83b107da00f4112835f0eaa0d84078805320ea01b42ba8d0905c903c6078889315990ce619c857086b7208c53a433998de26dc10042ff8036026c05584a90afa375a17dc89118d101ce39187a5076e20bc10686e3063e06bc3708461073a074c1ad807315ce2c0457a8a8508360ce2039c35b073a1c8c3d28ca9041a1b8423086e3035e20bc18f81d300e62a9c5758adb097629e417d880714bd0bee411815106ea0bec30983b11c8d01ce1ad839d0e461e94654820d0dc2118437181af105e0c7c1db81d300e60bfc6fd865514e229ec53b85ef02a2164c33689b517fa269c2e784c31c921d5c06942ff86b61c8c3d2882f19521b8c18f81af0dc211841ce82ff15522a9420d857285ff0e74566835b05fe0e7439187a51952083437084610dc606bc417831f076e074c03985ef0cca43ec22d849b0c26391c51c83b115c619cc55c809b07da409c546445b8bde19944da8bfd13ba11a21adc39d0e461e94654820d0dc2118437181af105e0c7c1db81d300e6287c5128a29144e286c51986151046201c50c90fb0cd101ce0398a27108a28ca039c073108a0d6c55382ff14f101ce5738b0115661d0c54280730b260bfc5a7441b8c2a0dd21dbc6e115da259a1bac593138d0d6e3fc87f70fde21145668adb097629e45138593167e27fa18fc7a51b0230e441988588157006c05542fb85ea) (q (ReplayFast.packedGroup 6 0x40fc01e80031e9e17b47628711043e03d487e408d83a636dc82f404783a6004442788b1193608ba008c613008e31dc6d18dad008e184c63b8da315b20fd4427834f0772004432a8dbb011a0af43c08cf1141a2ff44ad86cc8023184c63b8ad90772368c403809b03da25ac20c82210f720c2440d8db71f623bc456e828b0cc61c442ab801121f9106664d8006811b0fd4023861318ee2b646d1808d0caa36ec403809b05ea001c1a789270c9e06bc7568fdd157a252c3ab9036882f41ac854438f95f6105c5704221948a105c52140478c26011c1108d651b450886023849f109e074c56c8805100e04160168104808f011c0038da2808f12dc20b8ae1094e0fd424f8a8d06e2211c023884f0c26074c44084e31596177c1d88655182210644038a01140e29746f28d1311960bd41c7913b13fa090402085cd083e088225bc3f5093e2a3442380470c262b742af8ad903a6220443e8d6515960ec43d684b715f6156c3128655057a201c5308bad05ea3ffc500455f900a127c02383f515ba206c546884f208a1e0473f808d0dc63e7c4fd8959077215d44338da30c263a742af4575a12618147568d628abf3804829449f800a184c24f8da2808f157c0238afc8abf129c3ac896f082f187c30a830395b20a560e98aca811b2b341818ad9082e129c0468759100a43f2046c4a715b2187c6d186eb07ea184c2ba8a8d011a1c8c3908a4315720a546ec44178606368c38d80068607184c63b83f5159a157c54681d3159617bc30a86eb0c26129c2bb8ab90a7633dc2be87591c0e105c39683028afb429420c4303909e0c0a2bbc84f0e421cdc181c4e3060515d60028da28abf184c24fc88110fa0fb43d5849e83330ab438f81990dc10b6e2af89d105b6310a2b9caaf06022a022a6c7350a9a1302081c0bd020641d22b8c32f11ce0bb223cc4790a8e12fa10dc21904aa086a210c7350841041e08383e48adf20640c882b505ee0b1c4d7893f0ec207aa2abc71b0f261f9207fc32d18820f4c07f8d6685970c3c3fe869b0595154e3c48b4c8a5b412c69d411f903a047a288c1511a55141e1f48c231e1204fc09d900889c720f463b84e2882f1c5420b8d6489db21fc590874a882f105c7a944e3a01a21f425b888089c300ec01b80808377239448e81ba89bf056c82c80bc829b1384745814c898f2f7c6ca44bb9a8e00f225bd189096d12e64698f86896f408c1fc44ab80761e8469e44a78a222b8a24fc081007a4544440414982a2316433684df0a0e16745bb8148893732345db903f007911a6516859915c111966758a0a87972bfc5728b1f0c2a074c57942f99b6229347098a8281f3167417c82b5141e28345098d1317fa26ec76e86b110aa03e41e58e4f0372119222dc43f117e242220fc7bb083d0dfe1bf8b1a889b38ec56842fb91520d0c0b290b305f5108e17a8c0b1a26178a165c191184e2ff449f8e890596236402a88bc88372924523810114950fd6554889315490ede48689cb00b10eb65cc8e65148d0dd62b78e4486d30da4588409585da0254174436995362ac45268e5715050d7e8cc8a9a86b7463c58a40e58e4a0392159ca75151a076c5d8425b84b616bc159807f101a41fc4e98b588463226471a823083533ecc0d4434580be3bac05f433984ee306212dc25b05660bfe4128e5284b70acc03f825b11560c7a12dc2b300fe0c7c19b833910160d142a582ff04b6366427985010b6a05946ee8693005e0d6c21184b70f263114006909686b70cdc40583450a9636640b285b50d2613cc280874b217a1f4c0a0843285ff0cdc17f880b068a152c0b285b50d2636642798501071a10bc1eb8f2700790d162da891306720594159807f066e0c7c2a88f6d04b6183c406806306b50ce61a2921f06710d6e16a80bf0ada41f41b44345866e18dc31d803d05fe0ce6159807f063f3914520870d15a50bfe2da81650aa222347b642b3a3f20aca17dc43504b234ca12dc5b502ca22ac7b68fa3111a10bc12d86452292050432d42b380fe290212dc5511f462234760425182ca32aa118c885007908761948be0842f2404105cbb721a105ae23d8c2f0e2e1ebc373816b08290806392847b0b5e08420fac89b1ba6238a0d6c87f10fa444c6c0410b86560f7c72640f18df2166a070c63d1c9502ae197895e813729745304099846a08b463580d509a200c2035c2f105d60cbc77b40678e6a3e2a016c073105e1c8c402880320a6201c42f8067015603c432c809b035a0384419810b0f021b843718475038a082c016806b01320834017820103f607d2106d09113d50266002918520ea02646e385e509a61842016c06701e203844198073100a200c829880710be02ac0d6810b0f0200b4015877f0401082e0ac905901bd042e32c8dbb039a2b6410580050216113480e902116c5082e32c8dbb039a083456c40e19006019c078865900e6217c0558dbb039a201c8298ad90e46252407086e10f020054085ca8d0216283c5068d1303da08c2070c72300ce0d0442080f11292200c32c8073035a217c0558dbb039a414c4028ad9094e082c3c08217000a2a3456b810b01c2283210bcdbb041b368c56984ab10d5082e0338803035a1c8c1a08807100a1b8c0e28339043a0a9c100877f09ea07d60fa875484031c8c371806703ea1d320d6c0f100ce0d0439187931d72) (ReplayFast.packedGroup 6 0x8b404c803d099a135c00744bb89f632ba024c8a317be301c216816300910b263af8b7684df325c62a42658e1631320f1cec11c9506f61568de282df1914459412782de06f208dc36f056e25b44b58de512b60b241aa912f04de049c02080f3182d03de1b782b7061a283c5068a151bca256c4658cdd059239141aa912f0816090420481e301ee099408d8041183902ee19f805d017512de56a90d31545128638b87a501ca144c37083ed038a2f2a167cbb7210106760ce8719208507a63c987e6832721244ee8c47070227f40f482cf0ffe1fd415c85d10b9e1044079850f03250d6653f880d08c9092e42189b71402283c6d9866b10a221541ac84e7049510c63fd8bfd134e1a94218449f88da1d9c3ca84ed10f90eee7de86ca85bf06e41dd82de88d715242a788ab0fb2244c4d8813302c630cc25043e18b4e0f82225c0f50f261aea1f2c31718b50f8e0b28325071a0f4c21788ab1b3d0f8623d871d19e614fc469858687870c041df83b718e6197c41543b7942a232c415866708150e0e5168987157d0b1e0388dd084e718542c8422187c20f8c01e88970f4224da0ecc33f113906ce190854f0a9223446294189855a42ca0a4c42b0fba10ba067c843044223bc4828ecb140a26ec4fd89731402379443783c304ea0e040c980010572033c16482c70ba6016c0c4814883273b2c4fd8973108621bc1e182750702088447289051cde174420c84250576033a0c5c1dd10860e046ab822f159a2b445118101058a076c40c815106163b2c2088ddb1a5627ec5028a070f1e1e341e1859d17b226ec465803518b2103c49d88df004e0a620bacbcf1abd01c6402807082cf29d48ad814b877e047a038c14b073a2b645688819000e2b2c55183811086213c5678d9d0d2e059c4868a2300e229d44b083bf0b8e3f42038c90d144607744528697073a2b6440c82d71eae16342d985a9156e2b2427b84b50de201c4235846711ae3564682827302ea06ea0b3c84f073a367456780071596052c2f985f515b22b4440c8aa30702210c1608a4123e6016465e830903660e0c55b88c111aa23cc0b38a0f1bca1f1c7ec416790322e4c3158d8e82970e7456c8ad11032001c5658aa30702210c160884f1d9628044fd8bfd1af231bc6878bd9172618ac0a587571aae1a8c6ce88a502ce2adc378818b03263d5c52091f3061227f479e887283270e7456c8ecb140e232c5008d131032210c53a8ecd1aea14bc1df82f5121a31445114167914a2a8c1ce8ad90b660edc0b383e503ae29d20c5c39d03162b620a5c39d15b23b2c0a58d56831716342d48f651591052e5008d131af22ff41ce8ad915a2001c421884f0d46040447f8d9d1482229448687331446052c55b85b310820cc453a85e303ae13da0a5c38114023794856830b1af223fc34b8a0711961bc435487c7031a112c0c9818b116e24d40a588d480d316dc00380210686258c31081650186127c09f81d900d23afa254c22510c1129e3c9871b065a249c023874d0032058c3b580051f260e3c41d863521050b8601f82e0893f0314862869310ea044c8d8448582b6021406141d9914a16dc31081650686030c0ec8485095204fc21987e11f4512161a18165114a12ec64541d98b6e05941a180c312c6229401c854919163e8c34a85210a4a37fc08984471f7e239a088c03d0a9218f46e4406982ca02241528de30866325408881d90502060c0348eea84cf18f4133438f8f26249c741864f1d5a40cc5da40b38e6215441db86591f060e3c00e863d0c8202cc74b43cd8cb222a42d98b2b0e4204da1c7c7310aa20e3c7c183cd0a4a2f4a059c0b3007a13fc5d043e58b661cc4452884112fe0cb402c41d7856a0efc17a8bf2826f0cb41e980ff05d60ba41c8813723ae0f940eb446d9b36364a21bc89117fd107e440904b1b7d0f3e19985b10112398c72682ed0ca21dca0e6c8910a0e20f2092cbd912e621bc43582750b9e1744092850f079d03364b99053056e201c0e68ad90f7238844c88699159618642e785d11ff609d421f80cd1f9e1a7c5a84419808203cc06743f59bce2254196883d217e3104294900e871f19640d1422f805a001a110cb9304ea2d320f6ce63168e184c230862310d5041629282ed028230ca04dc0410ba1011e13f86488023184c0088a991b462b641178005151a011c45388070e361e4c74189270136193c75680f5176a43f426284db09b228042428de5139600b43e64047900a00443098a9915b2368c0028807045e213c0824011900a011c6d183f5011a0884008889103da2b2c4228e07049e201c04d41ed894e2bf2046c047011a2014703408d811a0e3c0ee8047159621140088da311220fd434b880715a6026c3ac86ed16ba0e045008a0313f61f3c6bc8d0f1a9e25646bd8c150a16062c20c8add0c3623945a689811cde107c0f68821215d07b601a8933071e184c32a81bb0daa1b5c3c087f500f207b220fc845086e22e423682bb0e4e1b3c4c844199a1e156c314881f0aba264c0dd82bb128e1b5a0f6cf15110e2a341d88354811b011c0398da2808f00441fa884f03a622c456c8005151a011c32a8dbb011a1ccc0038807013607b44a58fcb043f06bc493408d800a2a3402381d31b76417a023c3f503a62b640028a8d0772004442788b10c26011c110808d0e36201c32687930136))) (q (ReplayFast.packedGroup 6 0x2a8c1b68b4b1d0d011e0268005000200a4568805b100601bc11a822d0466011c07f86e3041a12ec038874b222a20dc82b8695026a0e82038c4cd09a200f40929063075101be0008dd1159e2904026800500522b4402d8ad30e061d641ce8ad914ea207405b88030e9a1d5425884f503f642445c1877f0e421ba411c8259156e06bc82982f7049e0644551853705f60e245118013014207bc79e86ab0596249202dc793114a1c6c65686e100b61b8a014c0011ba21b0c014803f80e2414a014c0011ba2200c1ce8ad9242e2294567810114821bcc026915b0d8629d440e8005016e0ffc40380b314b601a48f98ab7056a0bdc2b78a2307120e1c00980a116de3094491806f178e13ac7d44001800a2b2c0268a75069e200c56b81f7108a2b3400083ff002a290401f882122b6201456788070d2e296c8f982b505ee04a45698fbb15b2076c2b78389070e07ac6138bfd127e1ab44d489070bee158c46a8029125a22dc4be817b01fa113c11180f904e900fe402803e80b7011c8488754807f00144018ad700022b4436e8ad903b6013453a881d159a2b2c4228acf00b600fc7e38f8d0eae01ee8718a0c807f013453a80051596200c56b8acd15a2000436e8ad9159e016c0fb8845100e296c15a801514820bdc8f989fd06da00fc1b18233008e1b8c41888390e3632ea02dc7810f26409414d404184663b3c0fd84ce807f000400a8005159601341d883d507b22d2c1eb826315b21e9c413857f0dd22b2471f810c8003201c4018ad7026e01046da8ad30ace2a8c5668005159621140fb804d14ea0d3c4128a5b056a27741c082f50a5e280450189fb140a281c4fe8d131a1e353c4b989bb119605d4568882105be047402183b100b6184c30b888711ca2d343c089151302241420c8001007e1fec2b08e6f16a638f436d86f7087900fe4c985d502e610fc45e40019042344c17a82b5108a00042b1803f13260b8c34b86c7036a1d740cb405b80b6158c04d405b85ea03cc02d8c5902a214e4299828e80b701ec02d40f39042053c079866f081e174429987bf0f821fec2b08b530da501ee47688ef1b1e268c24384cb0a66169433784030819010e5518a5b05ea109c1bf804305b2016c47b807a823b04741de8dda82eb01cc8f98d568083200c56b8aa3000a2b2c42281f7009a29d41a784f700222b24411880714b60ad44ee838105ea14bc50089fb13fa344c4c989731dde05cc2e885cf0082116c20c413790062b5c5518005159621140fb804d14ea2b640ed8c73141a2ff44a74125985a122a086c461021903fe76f86e0819f14a428e868c809b0014565804d1006201c8298a411aae47cc067813715460cb41e983f5217e31048e78ad9035e07440368175159204941e688a900422adc07f8709072219f44b18a2322a60c3c0098f3918ea07ba092c00510062b5c09b8aa307ea2b64829804d1482355c40391f3019e0cb462083d3239e42fc0d781d102ea12d470184f71596211416b834f03ee2b3409289fb15de2154569836d114e03fa0bacad7159616043f8809111a6288c55b803d061e004c384826703de2b344928bfd1c92303c26b8fa0826f033c403804d10062b5c6ab91f314820014565884520a6093c56981750e36062c51181371bd6126c55b80910e121f1c1d48a0103ee277209bcad715b2001456588451482093c569830907020ffc36184f71c0612d409b88a500b22adc38487c70a6e302c3ab83b11d9e377c2ab418b95b22b5c569871b0d86160419984f71c0612d409b85b7160504de565884503ee27744fd8bd917263fea067c807009a200c56b8d5723e629040028acb108a414c56886f3026e2a8c0388381049e07dc56989dd0cc228044fd875f0ec237944b980cf061227f40e684e519fa195c3ff82bb0572368c21c40cf90062b5c09b8aa3000a2b2c422905300e207dc4ee89fb12e62f640268a411aae093c569880723e6288c18780cf1b6a2b640ed8192826f200c402804d000a0fd46ce88a7026d033e4018ad71aae0134520800515962114829834f049e2b4c06781cd15b1033e56b8ad107fe12d4565807103ee2b3487d80ce82eb0fa421b81cc821b05d4799404d90060cc41be89110099033e40c8845070227742088d2b13f61e340a78bd9019e1004437404d800a2b5c00a837d080a073456c81db15a2206456681f715462b2c4228331100e414c1c089dd0316104450089fb0cae1e046378bd912e613dc84c824310de26b42dc83b1075e04340268a08880b201c52d885f058d0df6402837d073a10121becad7100a2b3c5698759000a2b2c42281f710a228046bc8c6f1a1e0df4202c85f1b390df656b800503ee2014567875907d2415456886970dda35ec2248bbf06620fa4175806d20aa2b447eb81af159a43a40028acb0da61b5c3c084611e2a184c6c081a117162b2428d87371a363cba147c7c505ea103c147837d16f10ede5ce878500790b860328bb3076e37e2021c04305c10afe1dc8f71080a24145bb823b057d143e6048fed011219442c4449f9116127a285c3d91c8d141e0e5857f11a22dca118c899046236043d18f74846322647bd8230891f123c78a82331b0113fe3f286770fcd13ee18c8e44823f0e0408f82b51e15139e19583c08173488405c44e3a34220aa0b8c2ad02e113162a887290fc502663a5800f8466) (q (ReplayFast.packedGroup 6 0x2b6452d80030e3600fc45380551082016411785b1000e2b2202cc80315ae000c01f88a714b62b6402a8805159e1c6c4208001151a0ddc15b8011091a016400f8a23008a16f42bd91f314820c3c4fe4055807e0004546832d00a9001e000805b151900168c087590679000e00380050cba296c034803f100a200c59c8001151a296c56b8033141a001432e806915a20044246803f15b2367440c80030566011432b801e80d3000454682b715a20044246805909ee2b2471f8de1131a207c4cc8671135100160388acd15a2374442785a9007e22a4008848d011a2b4c4028f5500d21bf4002408d9ba2213c1ce87b51d4100165118001151a374452d8033124a0ddc15b839d15b2206401f8acb00220ffc02c8ad3100a3d542268acf14821f348f98013061e24f40f789af132206c43508e6f000901c6566880320a62b44565839d15b22b24313855b00022a346e88033133236dc008848d007e119c7b2858d0af201b48a981650686030c4028021175e485a008cab7007e01c41ce8895002229d4196807387be107c440808d05d20a1c6c0401180e2201400887310e6e201c401905300860bdc5204043800210ec56b4011807e22540008807008600442d6884111860bcc6e882310875010e01f83431c5d00464338541100e0e746e890fb00022a340088ac91446296c021899680e3201401f8001151a01c4039809f000e36dc27b809b0cb2200c0fb905315ae367401983770f6a283456691c7019a27ea04dc80700e2027c6db8001151a028404d87b88143027c39889e2813f201c01f880315ae1c8404d8acd00e2380c5648ad900b200045468a5b0f7200cc0e58a0d18c2333a04dc03f0b662caa039c071007e000453a8dbb00e6200c56b809b0cb2068c403914481372b2456c8001151a2b344a68a0d0066414a039ca7513c601c400384f715b200fc0008a8d0166368c22688cc80e32b6401f8001151a16b403887f1222201cc7aa880701661ee2039c7f113c501c62d6803f065a200c3f88eb91b39015653a8341103a000a026c03f00022a3445488950f71010e0198998807f2a8c01f8ac9008601540268ad903a62b2c2ad807114ea208c40380011fd60164402844d1325010e0268ad900e6010a02ac05500022a340268ad903a62b2c829836f14022f546e8404d807e2b240388a7520a600045468055129a0134506405980022a34426884b0605011e34d83b48087010c4278dd0808701640e9809b159500fe402880300022a3404f86c3000e2b2c426807114ea20842b38047100e015401f8ad703ee46f442d919514b62a8c5008a0705ea14bc68988cb1d26010a04fcad1013e028402cc07114ea201c01f800100b22a32050c09f03a62b2c61c888901372b5c04d8aa2813f01cc6e8807114ea2b6440e8001151a212c25e8567100e3fac02a91bd14b62a8c17a80330246252c4b58a0d0256010a04dc07114ea000454683b3109a011c40380550bde2b4c52d82c31481023643e92151b0101c6046807115a102360238ad3100e296c5518055011a026c246809f079e288c0a88f450a76074c4028acf1006015401f8ad703ee1d645e2409f811a201c361804700aa00045468ad9109620645698a5b1546001c3c18acb07e2288c40285b103da2b3a04dc6c3011a011c0008803100a2adc56b8d9d1ece3c04198897f10f640646c0408d808e00045469053056e01c40038acb09ee21345698aa315922b4440f8805089a2b3c4c98a0110062d7456b4071808e000442f88031ece2b5a023c0710e360b340008a8d100e00fc02387b9007e2b64038880315ae201c0008a8d103a29d452d8aa31c0600cc1dc858112d6175a023cad900e2023440e8046811b00fc56c880315ae00045468847100e015452d8aa300660ee44b58a0d0bae39741b98c3b0c2602342b285b103ad01c64018ad7100e015401f8001151a296c00381f715a22a8c60682b7159628046f2809b15b2224404f807114460c2c05088051eae2dc2050c80315ae2a8c02a803f100e296c00381f700022a346068a011bca2b44565809b15b2027c511815100e222448de88470b1a34ac3098416813f0004546880315ae00cc4cc8007013e16c42dc84f71bc2426204fc89100022a3440281e5248a2b3a04dc619103240e2038cf1b007e0004546919508a901be61c8b6480b7481456c4059980a2b6202ac03f159901360198dd0807f414c01f802d058d011e42f8a74807f0004546839d15b2374455183b91482201c52d82c7056e0454184896b1cfa2b4c452871b008e288c2db88411aae0ccc8f9803f14e9011e6e88001151a2a8c520880714b60e7456c811512d639f45698059156e0ee41b8830908120a342058a0d13320adc1638847013a051c0238e031592306c39c81230b2e23940c38055013e118c45e40478e3622942d48841068e37a424d403f903a1ce2014c61921c6389a002c93903e5000640280011ba2001400a803f026200160008dd1159e0e7400280b7009a29040148ad100b62b4c02388a913ca2a8a023cacf00522b4402387a70f5201bc403803d00023744520804d000a016c56987030eb20e7456c80b714ea296c8f982f7049e14dc551836d01d501be0008dd100522b4402387a90f4e00f45678a41009a001402d8ad30e061d641ce8ad9016e29d419c880714b647cc17b824f0a6e) (ReplayFast.packedGroup 6 0x3c5424781071b01001e000800500ea00fc001879503a62b2c0058ab1163a2c247868231000e2b94588855b0d2e01dc3ab8fbb000243cc6c6835f13bd01de03b800100ea002c7dd8ab080ef0004002807500162c24558800716221a5c0e98acb04622b942ad87951e1a43cc01f800306be26544d58dcd014101d63b3888b00061e545d281ad09d9002e5518fbb000a000c55182311646001c5838aa3000e000c1188b23000a002c4ea8a968017001c0018231164600140e98acb0016156c0e0400b800e000c1188b23000a074c565800f0016381c30a8d22801f2c4c6758b0a8017001c001823116461e5444c8005007e01940e98acb0bde002c6be89b50dd60e2c33582ad00f9002e4d385d117fa10c45ea83511351001e118889900061e545968c7121b60202001c795112e001c001887e800f23c444b823d1025000e11e800311e2225c04687950bfe001c556800100061e5444b8e5b11e202342ff800714fe2c440058645007a04cc6a08001162211a440a91da80171e5444b8fa50002000c3ca889711e202342ff8007162229fc18080010502074c56580030f2a225c72d8ae10ab62c44589803f22261d543ab84c31056347c23491db0bda01d2003c1d31aca05043228c3305023e9c267844519fd000e00083b111e21e5444b8e5b011a43cc00281d315961b0c0058ba9102600fc0018551000e2a0c1af8ae515622a6c584855b0d2e26a41b4894b0bb601ac51840078f2a0014046889711e20ec40058ba91026000c2a880070dd61bbc3f187eb16162a5453e8aab0eae0a2c18086e4800f0234478800b1752001c5378c851511001e3ca808d112e23c472d8007001e29da003c795000a023444b88f10762002c5d488130006396c0e98acb0ab6001a03ac551112e16d434a868b02c2191400c8810800f00042a8803f0d8643cc03a82bd190a2aac34b89a91296001c2da807723de1eec51e40778e6a413203ac55114e239141ba8f1b00d71cd400d85b511d1000e72d8002801f321455240038002074c565800f013a00fc879865d00d6026c04f835f15ca2b0c5588a9b163a2c242ad86f106e21a5c6008003135226444c981b9036e01dc03a896b138a25740c6835506ae032403c890b11aa055411d840680f324b445b80791e79027e754800121e620a204dc00115062cbc754882c80d700040358a8314e629dc7548c4c80d7000401f90f303a62b2c04c8ea906022a245558aa1154a0af434b84670ab616544d482da801f3c6c04d803f14ea0004007806b1cbe2c2204dc0010126156c5728ea90fe501ae0008093001e20b4584400f8002024c34b88c906be2b944bb8a3080171e547764005800a225c3ca800b014e0e12005c005112e2e1a002c7950eca1d2c04d81d301320014591800b093e3f1c0078fbb013e203405b888706ca14840d0820321221e7c0358d36816f2c8c1f48d36813f1e543b2800b093e001404c809f0e9502ce08b80b8813f00fc59184c303a62b2c433854103ee027c3098521010239442e7836d1356281442a8ad6813f3c5462e400b8002002c04c800516461e54406887d14b6226425b400b800a02643ca87650e96026c0e9852109c2110c0bf925d0d81001604c87950eca1d2c04d81ad000a02cc5cf800b04fa493c3f3400b8f2a1d9404d874b001602cc0e98d8102fe221c04f8443007a1b0409e871317b5027e3ca88870eca026c3a5800b0462147c2ff80890b15002e5ce8fc7046600f46c0809e800b1d943ca81ad111608c43a5809b03a6002c44380a7000a0fa41f6836106ba00f40b684d70a3e13342c5860b0172427c08b40058f2a002c44383b10eca06b4445823103a6000440682d30009002e3b28795035a222c11880990e96026c0e986531b0219440b6823304fa089c05b87290fce182c277880d09ba00c41d3800b01da045a05bc00113e62e7c79687e681671ca40e982310b5e02cc27785172122110c35e86c1101a069a059c5af0fce09dc12682af003612fc26084770885028600081d315962b942ad83cb007e2c746c685ce813f135c28f8eeb0b15026e3b289688133000456a408d912e0812038c645041d01a66108ddf0fcd016e00082d3105501660008b2480ab02643a6404d80ba41d201fc03f0e890116000887f02de221a021c0011ea605bc723403f83a62b5c4218ad8805b0c6451a4013964635f2008c01b0e6a074c2a885b50c8a1a4c34584c1021e13f4307400780022ac450f90d50b322f42002ca8d15960014415800701ce295a003c30d1806287a002c00115fe2ac45188a69163a0c2c8134003857a20046774001900e00140008013073a001c001802d2289001600380131ba22b4c52d839d15b2000c0088001151a20746ab8a750e02001442f8a408027001c0018011007e00045468803100a414c56b8ad31aae1d643808fcd140235e40168a4100860e6417982f7228a01340398a74800f000c01f8001151a1ed440188a70e362b5c52d803306ee28340038acb00262b34162829715b201645ea82b3193227ec27b8e030199004e402880315ae00fc001871b0c42288c00880451482004c52d830f00022a340198925159e47cc384821f03dd0116008848d007e000c38d8621003e20140224007845e00fc001871b0002229c008848d071e001c001871b007e229c008848d0b52129c420400783a6))))) (q (q (q (ReplayFast.packedGroup 6 0x180a0f5c32510d90796192842083b71cd46864075872a01d20b4c1a302d1075e45183a2812f1c9404b41d59f5a02020e9c3db208d073646884e6838f1c7423c41c18e4a0fba0dfc72516bd06e640e8fdc836f0c8490741b59ab62bc20d8c717095d06b645189f0834722646e941a18e5e40d20cbc3350d6902b638b80ac8327169c83c40a18ae602820c8c46900e9029e4c280a6831b000c56c418b98520262069d0f701a5061e4a980da8303484404c417fa3b601d20bdcb33013105d659d80da82e7114c35e4155803616d4242815482df2edc7a541558396006c0aa414780361c940a3416d964e296a0aac725028e0a8c2f841518bd62b2a0a7c3e705d5051e0e589f904363c746e241379c963b040e38136827703c452c40118e6a418444b8010826f022419782ec826b212c4374133a3ea0982026ceeb009904c6232882b06b20c1c516400180020be2095c001037d04a60008c8e824b000424a40938002024a047c001011d04760008208822b0004169410f80022fea086c0011c65041e00090668203000411440ff8002179a07ec001119d03e600091a281e7000471440ed800216ea075c0010699039e0008a4c81a7000457f40cd80022ac205cc0010b7d02de0008348816700041a540a780022a0a050c001162d026e00088ac811b0004459408180022b9203ec0010b8101e60008a3080eb0004588406980021d02007c0010e75001e0008b28800b0bbc1ed89cc800700040028003001e001c56a8001164a1a0a005c001164a32c2003c0050006001c007800b013201a404d406f97ae29ca034cacf07fe01046be882b19d61c1418c838280830004169898723e9002e3ca80410016405400581d3000a000c03a8007001e01a403c807d181201bc04c407d80020ffc03e905114d101f600083ff00fa20fc5008de520a22c244f38a9a80fb000458e8d2f161501e6001807503a607da034c00107fe38ac03480771b1901a61ff806900ef47bc83f406980022a6c52691cb1a01002e020800b22250106000800f000a1e546c08887008201a401e813d00ee129439f40778f2a0104005800707fe074c03b9091005e13bc69e40778f2a002c3a540698002003c005800707fe00143ca84770a3e146439f87510fce093425540418f2a3604443804100d22ea4005800707fe1e543a5824300f101a63ca8d81110e001c1ff80690f2a221c00780750006001c00281d3159601dc2c540798a2e12aa03bc3b1011201dc0f88cb080df3ef483f404180021e546c08887076221f4007800b00ea000c00383ff000a074c56586eb0fbe1cfc0208fc700de129404482d31afa01de0008a4d14620c5403c406f9b02221c034ccd507e50106000873f0dd6360444383b107fe074c252858319aa16342d7816d007a07dc305852b09ae234c8d9804b07e635f400082fd09ae133401f8aff163a28c40a88ddb06da02ca007c00b0f2a074c0078fc71d9e01a45ce8d811d3e010478a8c371f4d01a6000800b0f2a003c7e380551d9e034c2618075000600fc0e9806900da3b0c38f8fa703aa30f41b6806f163a36340508be910a901be3ca800b01a601a403686eb0006004a034c0010016003c76787951f8e034c00383ff00ea000c0e98c63194a1c7464383ab08ea2ea422190911c32221c659820309de01a4696813503fe07f42a685bf00be23f2036c4a90dc1003e000800b01a6130c3ca874d00ea000c00381d3001e3ab413f8181005e42447418c870dd61c7c0ea806d0b1e35f400081d3163a2a6c6c680a117d23032036cd811e3e221a007c0010006329449386eb1fce2b52005c00707fe000c0e9876b0016003c03787d703f6249c7568bb4801f000400580750006001c00281d3159601f403689ef010201dc0078001010201dc4f783ff0bde14246818ceb145901de00089ef007e2c7454d8d8d14620f2c1b8851080db074c5658005000601d40038757001601f400c80991646023403b8a01140a31bc4dd8d7d10560704000838b164644341ff80a705e62bec58292490bde2f5c797806304e62afc0368f34814f1bbc567408d9646003a03ec00100161dac3b480750006001c0028795011a2b540e9807d0b1a026c044858721221d5475691f508ee3fb4178409b87fe2e0203ec07d0136027e000880e813702246c581d318123f5443d8ead0eaa42442c5408d80020014001800701022b540008d03145a28ac1698cea8103000457f8af915f628a437784fa80f3000457f8b1d1536409c51840779f3e3924549400b8ed200640038003000a1e540e9809900ee2e74236800b0fae1f6c020807d00f22e74328858d23ea11dc1938b6a80f31e541db40778132000c5918007000a01dc03c807d9a8229f46758a7e80f301dc04c8003164601943ab8075000a1e540e98acb1e2a0fa469f876d0c261f5c03c808d00fa2804637882b05e60bac0368dbd0101023603a800301322c8c002800e81032b7c6758da680fb00fc0fb885080f30fa4696877480ef02640018b230ed21d5c03a800707fe1e540e98acb0cf201dc370846100f22ea401e88870276184c03e8c3d19360e5c60f407d964601940fb807d1aba44aa03ec03f13322ff4428885c80f31e54001867900ee1b8404c80070a4a3c5459188c480ef1e5438f87d71a7e21f4672887f028214845dd83a080833234020803c8017) (q (ReplayFast.packedGroup 6 0x126569880b00910d6646883c0848f335c0094049959e0d64123804900ca03bc1bf87b91a4201648fa830981120e0c18482ef20d90dfe024824706b21bfc1bf8a8c870716bc5a3437f81de3c645918c6486b32b3c0248349822a3482159ca230626296a123cad310160d241598a950092091c03281810f722d1458282ff040204ca159c80b06b20aca1b2c25b02650d6600a80ee86930d245a043579afa33344158cd1014d091e405804901ab04541b2404f842e0542024cad910120d641ab806501de202c024804f034a04740c980d522890126077858d03a60dfc0b281a5226e091c431804886ff163407c811d06fb37a4147404f86ae03bc451806501f20cac405804f22890dd63598a40809303bc19488a30d1e1a542a5851b11a201221acc3590256202c0c08c5686b30d5c405818101be0d6462b40d581de228c5a58bc31db2182406a40df81de163489b80f90036091c19f80de86e3349c59e882b157e04bc0ba404b867e012a1abc80906ad035606a923086b30d64092436b830220b21abc10d06d6202c41582f315a634845318e6b06ae09821b5c80b06cb060441540d581de0e4c1eb886506ca03545b3427589e209d216fc6430c8a3fb479b42b984c209ee13d8d7c81df0264405836b057203bc16f91f500b23a14404804120a10dae40482b901de202c1b5430194ea0c04551436b8132060441591f500b23a145c043698602340c5eb8c7f1056288c55b8a41040201621a9c2f306ad0b7e405835281df026415c82df01dd0d9e8ac8a9714ca1e445d9826b0fa10b7e404880b02da2b3c16f836399022b4216fc809159e202c52d8c9b0d0d081e08e882a81df026440481f10572202c40480ef030220ac722858d0dd62d64646811d075a33a410340ef90120ae440581810ece227c077882b20fe39142c680f9226e1bac2a8801b05be1f8a077c2b91016060444f882b1c8a44dc1b186eb01dd07560ea8ade86c71c742a8889f0b1a03e41b1801b131e2edc26084750fc61dec22e43638e3a15442c680f90036263c0ad84c108ea330434a430b860229cc3828a7c8573202415c40f3828e0c7a066c0cd061603cc03c813701cd0d8651d813714390d7e114858286bb08a42c243598b4e1bac003847b09650d5e392863885730ae404c4355841e140a15ccad310160ae4567435382da20aa1a8c16d1c890d3e89b8260869b08d401e434b947e04dc53943499016060217ccaf90e0a2aea0a3c32f028d09ee09581c1000d08f630a861915d1086611e82f883372c346758b14827b066c09e42138432084c39a83f6812b070c04a413d83863f041768213027a09ec1fc40719ae601c21a3c7ff06a617421a1c26515150d061078752867b00cc1e28a0d02690cd65d3874a8667085c3a543319d0632cc71181e8865b00cc82d430982b20c22123c8a3048e181c6cc854b17bd08ee1169167169608ec1b343278b56081a17dc21f04fe0bea18acecf1f8e1d2c10f8217041e2d2c01e90c31c310c363c5855285fb2edc37040af8f4e02ba025c1650b6a012a123c8a321662194153860884871d2c121820f0061081e760839a80ab038c85e8054812f025c033419d90d633ec33541958d521abc34d8247032905ce156877d11420bf206fc16511462d9c7c481d910c623841508ec1040d012e00d8a0901be0674025847502e5084604182108613021c2d780de8607006c39785450b6a28246b58d7085fb0e940ec42fb85c2087c17cc22f0cf5033e34685550a2e033c3a842f78b5614fa17ac20f0cf5081e06182070d1d0a1e5918b3c815f087c3a54097842a1cd41568287015e1e7404b42f181ba09ca0bacd7d02ea300c1788a2c810302041898a2485e30c4c59e8a2e85d7473c66382ea84b3096413342af910226843d08fec84ab00ec01c879d0e2643043cf8a910fce11fc157825519921b02015c02f005609da174c481088d0b8e389849a85c3088c113803085bf12fc29388e885b705745db4171915605c216cc0e3046a099a169c549045e1a42126c24d053e0fea167cb5500790b362a88d4885971cac45582ad02ba312c65042c78b1a406c08e42c59226153c6e442838dbe105404881b681d300f4244828301d108261048cc50472126a05dc15f017503a612c836a801303a4004805e858716347318058843708e410d803c81fb036c07e80f31e96039a15dc7b114961c3c56040438a62010a15cc16d16810ace0958e66849316ac12442b18c7228da151c313151a00cc519429d98660b3a14dc71d17d50a5e0e88bea851f064c01e42859faa0a14604428d82c2089c34640d193f63f32065c0d10539011e065804684f30c8413c41ff8e2607fa140cd6d0e7901567e3805484ff00ac61842778b8a183a004c5c5001103a62e280e884eb171426e42738bd22b2a133c5e51595098e8c28aca84b3492c565424fa3362b2a11ec4d5159508ee2ee8aca81af035c56540dd81ba2b2a071c0e3159508e63258aca846b18ec565422f8c6e2b2a114c6351595089e3008aca844717f4565421f89b22b2a10dc6471595085e26d8aca841f134c565420d909e00fc4ee4209801a120436f417989f205e2102c84305c1080e1df842283ff1d9422541fd806e0ac20fdc81917f107de4228d1e8053211401441f38e3a085a0f8cb81013107be40e89608083010402c41ed9036) (ReplayFast.packedGroup 6 0x19ea0b1c5510b6a06c4074cd3501d104160b183d70209058e4558713176e05c40b1818882e322ac3898bb702e206263bb87e30fca153c61a41719156089c1c882d3059d05be45581712186062209bc713191a04dc10480e905b2089c3c98765048503a6389829d01d104de3898c8d045205bc674803d01c60b640a8822705c211643bb8d1c80ab04dc04b802300aa027c27186850e2615442da8765015e0ca40f48ce9055200f417082350a8504de04b8023013e1c4c09b816f040d04de2d5821080ab027c455871317c603d2011c09915a2025c04f8023026e015417d8aa3159220ac1f280f9226a2904035c55100d501563b282fb00aa08a41338151044e0b8410b8243045a42f486481ce826f027c04b80230eca0bec5a58233217a0b64111823b05c1040618a8ab680472b64011809880e722ac39582ad070a0812011c0230d0a008c04b809f0aa21ca4039839314b646f404f8a8d006625ac506882b0b1a03e455183b906e6352c20486130f020a2c1468e7280e7027c45587290aa21d9410282cd02ba08d415582e10d21008e52d87b5012e09d40118073237a0fe42b3865d151a00cc5068e451056047409b84bd07e20b0c1ad4023872e008c0ee810080e701cc52d42c3806628344a582b7097a0fc453f83ab07ea0fcc319407384ea46f43da8e4500e6100c019896b141a101455682c3068d101637d8a4088072a2454b83e5147501ce13a8e45013e46f404b85670cba1ed45468033129625ac5068073097a0fc453f8aad07e60d1a1f8c033141a25ac0dc83c714e20b0c1f840738aa21ca43b290e100e50c5637c8c5684eb027c04b876504ea08a418a86eb18ad0c5610282c7858e20aa13ac8ab0452487416682ab05c109ae37d86f9147d08163b2826a812f081404c40599056025c02c42258e261e4c07a8765062a1d2c0d382250d822d2413a4205840a100604f882b00b247d431f8114840b081404c43fb95460f945204205840a0fe6568823198b62902102c09915b22b34118882b1546010452d839315a20e0453a83bf029608143648e4487ef0e4c1f5c033151908c600a8230846701548eb874d0e96090c1998233043e0e444e7423194b62a341c98ad11c8a20ac0dc91f5046229d21b3c1b914e50cb63168134821f402c1f58ba91c2e043a0dcc03312960cb436481b8807f32fc0e98cc6804b00fc0124347807e0d9a0cec03f068d012601f819c80570124015401180920042021c049008509de0248276854701241514045809201121e1c03f078507b601f81ec819700fc06543f5807e2e6a1f9c03f17cd0fc601f8ee687df01243d943ed809239021edc0490f310f560248bc0879f01244bc425f8092097a087c049021d0f3601f8424879701246ce43c58092317a080c04902010f060248604877b00fc4ef43b7807e3f92090c03f02410ed601f88f4876700fc23743af807e2d6a1d5c03f18350ea601f8990874f00fc5d943a5807e31ca1d1c03f10d50e8601f85d0873b00fc2e7439b807e21ba04dc04901350e660248a84872f0124535408d809202321cac04914650e4e0248ad6871f012458c436f80922c4a1aec04915890bc60248ae685d3012430842c9807e214a15fc049149d048e3b082c8814b048c0528fb085330fa47c88b8483f700fc5fe83790dde1a5c0fd84e900ca27b470f8f4284d722ac85e87e30fca1524174424180921c9407283ed00850846108835c823701b417840f7a3d62a82011c049007e2acc0328a9d22d60adc1b780f71a960dcc60d811b0fa20b0c205826b0a2a24d414c8023004e09042fd82be823f0efc08f4389824a39121c3c3ad1c890df638f853f0f263a0c2988d551d3e3b04831858486631d5c198436b8e3e1d5c3c9891886531e4c2a8871d08810ba6152803c858700fc2ec41998f3622640cc4231822a076c02c41e3915605946a381e281bb022417781e280ab037400c805483af0cbc0df8154835b1c1455b409f8092027a0b9c21705d105be1148df082a722ac1568329070a05ba082c0e305b20f44170403f809200fa077c065013101264048049148239e40778acf1cf21c1c7228e7881df01247358e3881bf045412d91f4812f3a148fa40678b1a04541618b4701120cac0828e5880932024033804902a62b42033c06701de0124405818102a639e40b98097035a037c0eb40978092019c077880b1cf205cc591818102a61d9c4508231012e1192118cb2303af39b44164067809203bc19482ad1142019c85e83dd227e10ca033c3870ece03bc15688a10fd2019c5cf8cd882e7202c404804904622b64024837d02e6075c73c8e6d23ea319219fce6d1fcd075e07782ad0e6a22846278bdf0ece019c7b990bd196e3a4465c417380920dac077816502e60cfc2d581d7092e131a118c23101dd0dae02480ef035a0df41b5838781de1d9c15688a10652074c1c290bd007a1524894438582ba0f74219436b9cf239b408e836a87070ca466b801f19a50df6024815381de22843c987670d4d01ce2d3837c80930264405880914b60124735812b07050126077804902a62e34077888f065201ca1c1c04901de223c59a83850a19054e0a98382870b1ae40774383800e0dfe0c08e4482a701240778a871efe060417f404995b2202402440259d3619ac33688df004a054a13fc8d105d508ee11d821f04fd))) (q (ReplayFast.packedGroup 6 0xd7c012811c80eb0dc40bf812f032101ce63d8b451491012631883c90269008e0028ad280030004002802314ca061c6944023800a00040118313145e28b408a8b3c8047008c0008b4500e9008e000800515fa14d451740018092008c000807300f231ec5244079800200143b84073800200143b88b0e804701240118a5b1cd6042c17f40238092019400287b9004639ac5328a6714aa3c641434023804600140248ad3168a0a02024c049030201ae002825d15a501260028049164612b2024c309000a3cac7f340239e320bfa002c005004601240b6879301f901260248023000a06046a88a4101b60c3c03c809f000a1c4c01181811aa21e4c07a8225124e1d940d38ead0d82270c0f984588093001401181811aa2373a002c0030132296c00280231cd605b40c082f300d5001604c8a5b000a0acc0114005813e1d940028023030205b4735872b055a170c64e400580460604002816d013e2b641c98d6d1cd600543b28e6b042a070c39582ad1a9a006c0d08b231d5a2a3401989b5141a01cc566823d0bde0122039c3410e9200c410b88e7017500160118181000a01cc06d80cd01b6008c0c082f303c601e4187806b01cd01ce002802303020bcc0b681e306ea01ae039809e80bb0dec2fa91c6800b0264011800505650096239847711a224ba002c02302da06046b68f19000a2984532904f03b604ea002c0231ada06040b68f190112001404e809f05e639ac0ed91f500ba00940698d7c804b47d4012836f19260d72012d1f5004605b41ff8d6d0f6a2b442f7806b006628340788ac7078e02d40198a0d136a1b14090802480d703c4545405d81560ab439580890436162c72688d10a4e11f428c87e70eee093c026400582da060417780051cd62952029c5ef1599008e0018022806f08845c4402381de2b6404c806b00ba00dc029802307261b0c04f86a300db387452d8ac9154629d403682b50c4e052c0f783bf1bca0e940bb8e3103bd01ae01b806b015a014c04b809f02de0892056c05d006e008c56c8393015a189c56440ad94ea296c19e8a8c80bb00dc035803700ba1a1404c405d80ba014c04b809f0aa2075c0ff40a5941a0fdc52d405d812e027c029805d006e01ae271809880bb054c45581650656351c02e8039039901763898bb7007a1b8c3cf854903a211fc3f188e70eee017411f40559722036445a8a8e806f027c04b805300aa01ac01b86411be20474415809880d7027c3898c8d176e00f41718415091230bc6748413004202dc0358a5b023a3f8404c406b8e2639842d580830182161402e877709fd015604c809700a6027c02a80930c820b1a01bc0370e263234193405591561c4c6468bb7007a0b8c20a8dab091230bc73086e308520a946748def0a9e00843bb825f1eba02cc2d580830205014e04c80530d0a014c02a8023012e027c52d8ad907262b4455183fb1c3a080c53a84e30e5215442da806b131e006c197852708ae389401881610605014e56c8ad102022b441c98a5b012e027c056805500a6008c55180bd01c603ac05280f78122053a071c64101c502f62d387290aa202f46f48c570702288c53a814b077e1b244638674817b169c320815b010e006c346802b0179038e0438c2a817b115c91e80bc815b2b64568811b020102960b38aa280db2a8c1348a7480ab0154342805500a6008c04b806d07ae081c320815d115616ac0438dc90d1e050c2a7810904ed01b602a8053012e027c10388ab02ca0444152874f13a6312a02ac097013e014c09b8ad1012e027c165823080a7026456c839314b62a34029806d0232008c04b809f0d4620ac019858d141a315c02a80a51bd205fc07b86f907723ccc55c40a5806625ac25e80a5155a29fc6058de5023d02960b18c5680ab00cc506882b0cba1ed42468055015a02943138f16815b00cc506896b068e2ab2052c033141a20ac1e3862b11b626942d1405395b2014c52d409382ba22ac2a8809280a701b404b8a8d072620ac029811d014a44da029c58d06ee0adc0ae88ab0aa245e404986930bda03e4309813f079a0cf40298a75065602fa049c6410b4e1a4a036c09900da038c036809315b201b4342806d0159058e37c836680db0e4c52d8ad9012e027c394855100da04de39482048237025c08d809e80ab027402a411b8e5215443b290bd098a1f9c0c9827d0079041654b8a8f137a2a2a071c36f19460d72056c097151a20ac08e80a595a2315c37c86fb03720d2a049ca6519462962036c09f07d62a34551896b07723bc43b290bd1e7d0156019896b056e2a8c51183b90149008e04c809f0046025c02a813701c601b40568093105502b604f81050aa20b6411382e10eee0ca438982a903d101b60718713176e02b4036822705c21ddc0c481b1007901b60568bb700da046a074c1c9222d01b609b8713045e01b2056cbb7020a1c4c2a880ad05c2127414f82a91bbe34d414e40ad8aa2058c00e80ad01d1058e6b090b5045e08640e2825881c7041409b871302c608d4071817102a23b0c741417182b6038c11a87130aa216d4146868d0eee0b841e883e702e207a20b1c713176e058c0c4803d0236089c170877703630a7c3f286810fcd046e5db8713007a04dc036811b0e261ddc20984fe8313041409b87130a9208bc036822705c21ddc24e825502e3095c126406d80da) (q (ReplayFast.packedGroup 6 0x4406802500ce096c878402580020094033880d196100960008067007e2034878800103a6033c40682ad05e61cd4184802500a6032c58380cd0eae01ec04840cf8002331c0db40cd8a8e1e5c3f3409180021d5c00c8e49073e28144dd80cf17ea18641d8866d028a0522012c02503a6086c2c58091007a151c06640cf962a3ed458640cd8f2e1072065ca2d19d628aa033c06701be0002054ccdb01510326000832303962f7466b8d77003e04f4469403f807e0e4a040c11d010244da054c001113602a201fc001101a00fa060ca87033102a619083df1fbe07f405440bd80020c841768bf10b160f7463340af95421c1455540599b063c8201fc059007e0e2202dc929159d00fe02c868500b20e1c01f805b04da0df202dc05900b502ae05780bd04520c9c2d5816504ce0bd43d480ab019d02f60008295013615641aa8913017607640af80630542045c06b803c817700044898031032e0a9c0cf805e81570ccc0558031230e08ac131803c81570ccc06b9175049d02963c98334809f0004190804f015e0d6202cc001101a0164045c18b1c8902160d58000809f000419080af11a206dc91591cf05d63d340e8803d011604fc0274059800600fc05280010156021405d803f00b21adc3ab880d00ca20ac5518a75151a02f47cf8a011a2633bc2b581d4817b01945518a8d20762b6202cc03f00b202ac19480bb800202ec02c803f003248d405240bb80b200fc05280b78002154438e85b50676006c4c78817038e11d405b805f09bd02de5db90df0079021601f80a5000200fc02c871d0b6a0c94105829702b6021405f805f016b11d474140b38002072c191829a8157000401f80ab04b60292058c8ab02ba08d409440ad8002250416d8e948157016401f81f307c2138a02cc059007d0296047882a813f000438e8321052e3a0c69a820b08ea022c0db409780021c74190829708f62f340008c8d050502060b2824880f300040b2833711360f7c13c8c1280eb143c000407385be225c157403f8002203401f406d8002059419b85ab018501ae1358abf0e1e2922021c80d000100fe1b18ace8067001c1c58e6d03a6024c14740238002169c6f4892106bd005e5568aab15523ed450f40058582000604c8a5b072600040b6809f007e001403a801700661bac56c882b063e44dc2508042802f01cc035800102da008c019801712d6283453a83bf0cea1ef47784017806601d4011807300d600040b6809f0d4600fc3618bfd041a0ebc1da875b0f6e01b41c08a75077e0f0c07d801680eb008c03a803f000205b404f871708f620ac2c687d480eb0b74019407380e600040b6803f000a20ac27180f3226d01ce000816d013e00fc002802300f23914386807300ea0aec0b58a5080e7008c000816d1c8a1c2c01f88f900e501e6011809f007e219c019870d0e1601cc520807595222d0c6d4868880e7019401f8005228a2f3455b406b80022a8a01fc099000205b4035403386a2000604c8001007e2a1c019403f807e296a023c0470bea03241d04027804e063a023cb770be60ecc0ce83bd008e0e7201fc03f0302000473580b1013d012e1e4832c807f00fc002831e807f012c01f84e2809700fc000809f0066012c342403f800a00cc0008073030201d4735837514da3c6401f83ef14a901d6000821d013d01ce0118001013e00cc03982dd1c8901ce6f8847b0c82094a01fc21d052100ce01f803301a901c67248acc807f00cc0c0803f00b747d4415403f800200cc0c0809f0c7e0bfa019c03314b600140008cdb1cd60c7a019c00500b6299c01f818105e600cc59180011afa1bac38682b080b700fc0c080011cd600cc5918d7d0dd62d7a01fc2ff0067019401987b9007e0604735922506e900fe02d8001013e00cc0028e450c7e0aea019c0010066141c0c04033880200060028033071e0dbc1cb8001072a0c4c5a24001800a00cc1c78397000239ac0394001800a00cc1c7836f0dea0dfc019803f05e2027c002838f000204bc132835c807f00040028033071e0dbc06e8181168900ce000806b030200cc01f8747162900fe019800100d606045328e6b062628b406e8023000a01d404f403394b601ac0c080331cd6008c37a8001007e027c038812f009101c607c8b3c809344dc6be403f80d606041e98001007e24bc31e847d19f100ce03583131cd6008c37a8181000200cc03c8049171a28d4574812f189a2b1a024c001004601ac0c0803300f201247358065000a01c42ad8b8d153e382c58686970eb20ea406840719cd60f3c040889b02ca01c203cce6b01ba0c4c6538a34806701240358313062239ac01186f503020b5c000806507fe1e0c04f8079006627444f08a0d1afa0edc457862b0c5a0204547812f078e2ae46c78935012e12440554097848a032c3e440339cd600cc151812f020901e63c186f505ae01941b0803313a228346be83b7078e18ac2c686130c5a160c23080aa809301ac02480151cd5012614a8ad9052a01ac18880230dea060416b800100ca00143c1807900922b2405286310c5e35f42b480ad13a2283436c86d10cea09c404b40ad9cd6060401982a3025e0d0a052c78300ca02941d140498f061bd40328499079e00cc4e88a0d1afa0edc1e3804903da15a4055c6d90da2025e0bb81ba80f339ac0c08001000a08a472581750b1a) (ReplayFast.packedGroup 6 0xa60068039006200a4047804306ad00a6000800d00fe010c1a783930002203456c8001001a01fc0928d7d0002003403f8125005200e40ee83ff151a2b4c01a8a0f141a28446bc8bfd1a9e00bc002890f156e2b3c3ac8d7f05920dec2f9819509261f0c3e5878b16e900be114802e806b000401c80290b5601940068ad300622a3475d807f024a1b0c0ee8d0b14ea2b3c09a83a707560af43ac8613005e012c1868035123e01345008d791a26049c48d82e4809b0de46bf805d0be62dda017c00100fe00bc11182f48063000401c800d101a00c404781bf04c100c6000880d00520034018403980022034019c00d079500c603f81a5069d00a6000880d001a00a4099402f8002244c22f805102e602ac05d81130212497c0264029800200a4006825b01be0d5a014c0010052003440681bf024a00bc35f8d7c805f00040068029101a06fc0928246805300044068029001a001c1e283ed0b3e35f2014c001101a0004006807f1e562b641e2859b07a9003601f800d005e0c0200fc30b015d00660009235003202da006c001101a0004014802f007e003468c825b00b100360008029005e003401f82f30e3e0ab401888ab00aa338c0198039003e11ac3f587ed176e0254280815d00fa125a01cc00106d602b46d7894106da244c2808781176e0b2401c80b080ab000445582ad0e3e01fc5c481bd1226153c4dc89c1176e050407f4031807e00bc029802f00520034018803f05e603b400082ad0e3e029400c806302be1dbc05f853110f100e663c8054806300040068029005e00fc179825b01721e4c38f8031016a0004156871f1966244c01c8c87124e128c0fc87e705aa018400c403180020ab438f8cb31226010c67080e91dc2071c756803d0062055c4d8805f08ea1d3422e87db0981017e25f87db157900a6000802f007e0bcc03280291a32148c12d802100be019c45581650b5601ea033c001101a000401f802f0052346412d83ad01be35f202fc2bf060a0e62014c02f0052014c01f403387320c1c1ca402980020034017803f05e600cc06f818d0e3e00a4043808305f900a601f82f3007200a41c940398002071467640298002010c156807f0e3e0cc401c8d6100ca017c2408e610b161e0411c80291599017e000807f00be41d4063813904c62e8c038836d13f625645468d7d1b820be40378a7c80731c7c646402f807e00bc179800d1222005a017c001101a00346a8802f011e027c033402f801a00fc179802f007235440f98059875a012201cc00104fe1e74241863d19ea02f402c88d30992314a017c001101a00340178d510072027c1d68cc2807300340178d51164607cc033402f801a00fc179827f00720b8c006802f0126023c03380970019024e01781f300d747d4033c3ad1af900be38f8bcd055a0e0a012c2bf06360e52006c025001a0c0401f400d804a00fc0068017a3822a8a006c001004a00fc035800d002e028c377880d005d0036000806b001a0794021806680d70004012800d13ee00fc02bc057154500be5158319155500b60168ab4802f28b418c8aac801b00fc0128017001a004c52083170df62ab2006c001007e0eec0f582851812003465a8da51e8d005e0008017164600ba00bc001004a2034020803f1afa39b44c3801700af0c64511402f9afa203417340258726000401f802f0126033c04980cd012600bc0358057005e00940498ad904a217b4021816511562054309803f05e6387403280d11afe07dc4fd84c317b20e6c1d8842f036a034a068c5ed11560bcc0b2875701a213cc069842f07ba40b2069c36d1aa61042068c0011226314c13b88d100c6341c2b682d480af0004049802f007e015c067cd1904b601ae035804880af00fc04982f3004a015c066c02f008603e465840cb948e0c6c5154057800206cc45581651a8e030c348822305c2244c1558056818708bc1a640a381f235f204ac00112261f6474a914905120a4a049c02f0126000440680f90d05024e000880d005e01fc033ce6d009100be0008025115600fc1798065005e019c68c852304b616ac0b2802100f7030c0438111054a10d4219836d12260ec40bc849680cf00bc012803f05e6069403d804300ce00ae00081a5003a169c04989211106025401584fd122609dc0d49238812b00042d380931242069400e8883115648744758ec111a2370c629845109710246528831b146901ee02181a50046019e08e8cb0805f009401f82f3005e00cc029ca75060e288a019c0010b5605945c481bd006605041fe89130a9e223424b403380020b140de402f800200940d2803f05e60ab4455838503a60a3c08e880d006635f2012c001005e0094591880d00f6096c7368c82805f00940178043001500be0008025164620340cd8001000a0094017880d00a62c8c1ff803f00ca024411e85ef0496032c70e8a2300ce31bc687814d1e72028c2c889b513662b3c5688bd903f502465918b06805f0004406802f004a002a017c001004a2034029803f05e60244107802f0ed2025484b40cb95c22b7c7da8a2481230004012880d00a600fc1798091042e087c00081d3012a04b40db40918002025404882730cf63d3464481b68123074c1e082e9021208dc0a8852d0ea9019e54b8a951f6a2872029c001164601fc878402580020094033880d00a601ee098800080a7)))) (q (q (ReplayFast.packedGroup 5 0x486a003c00d001600841d680071af9002e0008005001a096c78c81f307c6002a006c0150009001e0008005071a47d489b8165115601b45aa80870221001601f800d00ae0004406803f001a005c002803f001a0c02002c001001e27dc003913704c2000400780730009001e1c98001000a003c00881c1000e35f40008005001e00440e08007001a2a8c5698a8d00b628046bc8d0f159e0004006800503822b440088ad3007e0bcc03287590d2e30546bd81850892000400d85b5090a27dc16f8c6d007a1514083846108e21b5c0d785710426060a007c00f0266003c0068005008205f4878400f8002001403a8b2304f6000c002400d80022034002800d007e004c68c800f075a009c0d1802c801f0004002800d007e004c68c83df003a0bcc013889b034602a40fe82790256003c21689131afa152c2c680f9124212fa013c03f001a004c065800500060d240134013800220340068005007e004c0fa80288027003401f802900020014624808916460ae40008005189202247648b231962003601f800d00a60004406800100fe004c0928005026600b60408d7c8027000403f8005018200dc406833e801b00044068001001a00b407c800519b6004a016c001000a3d04624803f05e60f7c7e08df30b1a336c006801382d20432006c001000a312466d807f0112262403c8f2b0025001601f8005002e00044068001007e00140198f1b001a00b40f38bdd196a267c01c80c9006100e601f800500663c6c0068353005b00b41ed831907d900d605080a70dfe2cda019c03f000a0c040008005001a00e466b880d028e0d3a018c001001a20341a74005800220340024029a3f22902002c029001a00fc095800501220094017c08f1af9009e517831b14950016000800d000a096c1a78001001a00a4002825b00d2008401f82f3006600bc0b285ab05ee01b40628345010e009c000803d1b56104c2d082d10855009e0348483181e1b82002cad907260034014812b1afa0014019803f05e60d64282802f034a0b5c0148165013a003409583ff00ca44dc5698a8d091a00c450089fb1af22f644b98ebb006a012c6c78b4d12aa25d418e8e1d1d762b3c5648759004e189c0238f32806b44dc2a2858d0076030c34682e10f4e087c4e14031806600fc1798359005e069489b8545091a2a340068ad30b1a141401d81650cba00a40958065121e00c402e8035141e28446bc8d4f14822b3c3ac8d7f0be6236429e8ded0f9607846e5403580ba3aec0258b4d159e048c026403181861a342f68d7f0eae013a017c00d005204ac5b0800d005204ac009800d02660004137825a804b00945b6831b0835) (q (ReplayFast.packedGroup 4 0xcc0018b23025635f2019c0031d460aec7f34031805a001c0018043028e04ca016c043005a2c8c001810c805b010c0038003011a0014087802980060f2a000c9db0001009e7ea800080430c84000401f871a000200cc32300010056192800080130cec00040038006010c0048007002a0eb400c91ef1c89006600a801900120eb4010801d1afa0004192858d226e12147ea8089050a319c63e40158012005400dc00723de006c72240158012001400a801d800e005c83f401b94821c1c5674015802a000200cc00900d6001c004801923de006c41586b71645006e0038076803300040028019002b1c7400a4019871635f40008325000a275c591401584160f9c4ed40098012005456c8019003600044fb8048802b002400a8ad90002079400dc0070602315a009c013001d00660d68ace802b0064173401180220122004c007001200548fa8d7d003e20aa00ac00923ea35f4008c00106761bac31c8e6c801300240088013800e2a8c5678acd05ce0da453a40118012003e003800b9546321453a4009800e01040598682800f00044068005000e00340058001066e0e3414a8bf707b23b5c2b6833905aa10ac03181590011002e0008007001a001400583e315a62b3c0148b4080170004003800d000a026c1b28001066e0e341e9842d0672) (ReplayFast.packedGroup 3 0x408a80f90012002a008c0031afa000408a811d01f241fc1dd80231a31003e1dd907e8017000c00083bb1c890026000907f19620bcc68c802b0239001e00086b916c1000e00080a3001a000487f8d7d000a006476d80f700020454147811c800300040038003002e0c7a000c0070006010c000802d001e000600080090086004c00a800702aa0042000c043003a006c003800b002a000c0038005004e0fa414c800116fa0112013c0430051006e001817a802b010c00a801b004e00540038003040204940054027802a001c0f840158026001400a80271c9a03dc0708c32805b00d404540138086004c021802d0062))) (q (ReplayFast.packedGroup 2 0x36021800b000604940048001010a023c1ab400b808600240018001011e003400780b3015e2d5c005400f800200240478c5c8017000c0008a2b0e0a2882004c04305ce000e0218002800f001400f8001004230fa001c001005e00240018001000e003a004c003001239140008025012100266be80110006) (q (ReplayFast.packedGroup 1 0x140048001011e000c1dd882a8007001400180010012023c09583ad1d0a001c68c882a800b010c006800b0006049400480050482039400f8e510a15) (ReplayFast.packedGroup 0 0x990086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  intro h42 h53 h58 h64 h106 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u117 := (R (R (R Z4118 u42 42) u53 53) u106 106)
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R u57 Z2929 57) u58 58),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z984,Z3876,Z984,Z984⟩,Z1593,Z2359⟩,⟨⟨Z503,(R (R Z3260 u123 123) u125 125),Z503,Z503⟩,⟨(R u71 Z1150 71),Z4073,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1786,Z2475⟩,⟨⟨(R u6 Z653 6),Z3437,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1382,Z4145,Z1382,Z1382⟩,(R u70 Z1951 70),Z2659⟩,⟨⟨(R u65 Z830 65),Z3645,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1494,Z2214,Z2806⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u57 Z3014 57),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4020,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1627,Z2390⟩,⟨⟨Z529,Z3305,Z529,Z529⟩,⟨Z1194,Z4090,Z1194,Z1194⟩,Z1831,(R Z2511 u53 53)⟩,⟨⟨(R u7 Z695 7),Z3506,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1402,Z4167,Z1402,Z1402⟩,(R u71 Z1999 71),Z2681⟩,⟨⟨Z882,Z3724,Z882,Z882⟩,Z1520,Z2243,Z2840⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z3103 u123 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),(R (R Z4037 u42 42) u106 106),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),Z2415⟩,⟨⟨Z577,Z3327,Z577,Z577⟩,⟨Z1269,Z4109,Z1269,Z1269⟩,Z1851,(R Z2590 u113 113)⟩,⟨⟨(R u71 Z732 71),Z3566,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1419,Z2038,Z2699⟩,⟨⟨Z925,Z3773,Z925,Z925⟩,Z1543,(R Z2273 u106 106),Z2878⟩⟩,⟨⟨⟨Z453,Z3198,Z453,Z453⟩,⟨Z1105,Z4055,Z1105,Z1105⟩,Z1746,Z2437⟩,⟨⟨Z619,Z3382,Z619,Z619⟩,⟨Z1345,Z4126,Z1345,Z1345⟩,(R u6 Z1914 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z778,Z3596,Z778,Z778⟩,Z1468,(R u57 Z2081 57),Z2771⟩,⟨⟨Z962,Z3827,Z962,Z962⟩,Z1569,(R (R Z2323 u105 105) u125 125),Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 (R u121 Z2977 121) 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z3880,Z989,Z989⟩,(R Z1609 u64 64),Z2371⟩,⟨⟨Z510,Z3291,Z510,Z510⟩,⟨(R u71 Z1156 71),Z4077,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1797 u67 67),Z2481⟩,⟨⟨(R u70 Z668 70),Z3446,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1386,Z4150,Z1386,Z1386⟩,(R u7 Z1965 7),Z2663⟩,⟨⟨Z850,Z3689,Z850,Z850⟩,Z1500,(R Z2221 u123 123),Z2814⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R Z3074 u58 58) u64 64) u188 188),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1035,Z4024,Z1035,Z1035⟩,Z1633,Z2395⟩,⟨⟨Z552,Z3309,Z552,Z552⟩,⟨Z1202,Z4094,Z1202,Z1202⟩,Z1835,(R Z2562 u58 58)⟩,⟨⟨(R u7 Z703 7),Z3512,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1406,(R u71 Z2004 71),Z2685⟩,⟨⟨(R Z894 u66 66),Z3735,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1530,Z2255,(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u57 Z3117 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1076 6),Z4042,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1693,Z2420⟩,⟨⟨Z590,Z3335,Z590,Z590⟩,⟨(R Z1292 u58 58),(R (R Z4113 u42 42) u106 106),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1879,Z2601⟩,⟨⟨Z749,Z3572,Z749,Z749⟩,Z1423,Z2045,(R u117 Z2742 117)⟩,⟨⟨Z931,Z3778,Z931,Z931⟩,Z1550,Z2280,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3231,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,⟨(R u7 Z1118 7),Z4060,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1760,Z2450⟩,⟨⟨(R Z628 u69 69),Z3388,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4131,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1923 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z787 u72 72),Z3614,(R Z787 u72 72),(R Z787 u72 72)⟩,(R (R Z1479 u89 89) u125 125),Z2175,(R u117 Z2782 117)⟩,⟨⟨Z972,Z3833,Z972,Z972⟩,Z1573,(R (R Z2327 u105 105) u125 125),Z2909⟩⟩⟩,⟨⟨⟨⟨Z141,(R u57 Z3000 57),Z141,Z141⟩,⟨Z996,Z3884,Z996,Z996⟩,Z1615,(R Z2381 u106 106)⟩,⟨⟨Z519,Z3295,Z519,Z519⟩,⟨Z1176,Z4081,Z1176,Z1176⟩,Z1804,Z2485⟩,⟨⟨(R u70 Z676 70),Z3479,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1390,Z4155,Z1390,Z1390⟩,(R u7 Z1976 7),Z2671⟩,⟨⟨Z860,Z3701,Z860,Z860⟩,Z1510,Z2229,(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u122 Z3089 122),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u117 Z1043 117),Z4029,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1637,Z2401⟩,⟨⟨Z560,Z3314,Z560,Z560⟩,⟨(R Z1212 u72 72),Z4099,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1841,(R u122 Z2578 122)⟩,⟨⟨(R u71 Z717 71),Z3521,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1410,Z2016,Z2690⟩,⟨⟨Z902,Z3757,Z902,Z902⟩,Z1534,Z2259,Z2850⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z3179 u58 58) u64 64),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1091 70),Z4047,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1720,Z2425⟩,⟨⟨(R Z602 u5 5),Z3353,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1312,(R (R Z4117 u42 42) u106 106),Z1312,Z1312⟩,(R u117 Z1884 117),Z2615⟩,⟨⟨Z758,Z3578,Z758,Z758⟩,Z1434,Z2054,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z939,Z3786,Z939,Z939⟩,Z1558,Z2299,Z2891⟩⟩,⟨⟨⟨Z481,(R Z3235 u64 64),Z481,Z481⟩,⟨(R u7 Z1127 7),Z4064,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1773,(R Z2460 u64 64)⟩,⟨⟨(R u6 Z635 6),Z3415,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4136,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1938 70),Z2650⟩,⟨⟨(R u1 Z798 1),Z3619,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1485,Z2191,(R u117 Z2786 117)⟩,⟨⟨Z976,Z3841,Z976,Z976⟩,Z1579,Z2333,(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u57 Z3010 57),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1001,Z4016,Z1001,Z1001⟩,Z1621,Z2385⟩,⟨⟨(R Z525 u67 67),Z3299,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R Z1186 u8 8),Z4086,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1824,(R u57 Z2496 57)⟩,⟨⟨Z686,Z3498,Z686,Z686⟩,⟨Z1394,Z4163,Z1394,Z1394⟩,(R u71 Z1991 71),Z2677⟩,⟨⟨Z872,Z3718,Z872,Z872⟩,Z1514,Z2233,(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u122 Z3093 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z4033,Z1057,Z1057⟩,(R u1 Z1647 1),Z2411⟩,⟨⟨Z570,Z3319,Z570,Z570⟩,⟨(R u57 Z1225 57),Z4103,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1847,(R u122 Z2582 122)⟩,⟨⟨(R u71 Z726 71),Z3547,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1414,Z2025,Z2694⟩,⟨⟨Z916,Z3761,Z916,Z916⟩,Z1538,Z2269,Z2862⟩⟩,⟨⟨⟨Z433,(R Z3183 u58 58),Z433,Z433⟩,⟨(R u70 Z1099 70),Z4051,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1741 u66 66) u106 106),Z2433⟩,⟨⟨Z612,Z3375,Z612,Z612⟩,⟨Z1327,(R (R Z4122 u42 42) u106 106),Z1327,Z1327⟩,(R u117 Z1892 117),Z2619⟩,⟨⟨Z771,Z3589,Z771,Z771⟩,Z1452,(R Z2062 u72 72),Z2764⟩,⟨⟨(R Z949 u67 67),Z3816,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1564,Z2304,Z2897⟩⟩,⟨⟨⟨(R Z495 u3 3),Z3246,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u71 Z1142 71),Z4068,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1778,Z2470⟩,⟨⟨(R u6 Z647 6),Z3425,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1378,Z4140,Z1378,Z1378⟩,(R u70 Z1946 70),Z2655⟩,⟨⟨(R u1 Z811 1),Z3635,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,Z2196,Z2792⟩,⟨⟨Z980,Z3868,Z980,Z980⟩,Z1584,Z2345,(R u57 Z2925 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u122 (R u121 Z2973 121) 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z985,Z3877,Z985,Z985⟩,Z1595,Z2363⟩,⟨⟨Z504,(R Z3261 u125 125),Z504,Z504⟩,⟨(R u71 Z1152 71),Z4074,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1789,Z2477⟩,⟨⟨(R u70 Z661 70),Z3441,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1383,Z4146,Z1383,Z1383⟩,Z1952,Z2660⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3651,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1496,(R (R Z2217 u105 105) u123 123),Z2811⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3015 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z1028 u5 5) u53 53),(R (R Z4021 u42 42) u106 106),(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1628,Z2392⟩,⟨⟨Z533,Z3306,Z533,Z533⟩,⟨Z1196,(R (R Z4091 u42 42) u106 106),Z1196,Z1196⟩,Z1832,Z2541⟩,⟨⟨(R u7 Z697 7),Z3508,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1403,(R u71 Z2000 71),Z2682⟩,⟨⟨Z884,Z3726,Z884,Z884⟩,Z1522,(R Z2245 u42 42),Z2841⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u57 Z3106 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z4038,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),Z2416⟩,⟨⟨Z578,Z3328,Z578,Z578⟩,⟨Z1280,Z4110,Z1280,Z1280⟩,Z1852,Z2594⟩,⟨⟨Z735,Z3568,Z735,Z735⟩,Z1420,Z2039,(R u117 Z2729 117)⟩,⟨⟨Z926,Z3774,Z926,Z926⟩,Z1544,(R Z2275 u106 106),(R Z2880 u64 64)⟩⟩,⟨⟨⟨Z459,(R u122 Z3201 122),Z459,Z459⟩,⟨Z1110,Z4056,Z1110,Z1110⟩,Z1748,Z2439⟩,⟨⟨Z622,Z3384,Z622,Z622⟩,⟨Z1346,Z4128,Z1346,Z1346⟩,(R u6 Z1918 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z781,Z3602,Z781,Z781⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2083 57),(R Z2776 u53 53)⟩,⟨⟨Z964,Z3828,Z964,Z964⟩,Z1570,(R Z2324 u105 105),Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 (R u121 Z2979 121) 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,Z3881,Z990,Z990⟩,(R Z1610 u64 64),(R Z2376 u106 106)⟩,⟨⟨Z512,Z3292,Z512,Z512⟩,⟨Z1163,Z4078,Z1163,Z1163⟩,(R Z1798 u67 67),Z2482⟩,⟨⟨(R u70 Z670 70),Z3469,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1387,Z4151,Z1387,Z1387⟩,(R u7 Z1967 7),Z2664⟩,⟨⟨Z854,Z3690,Z854,Z854⟩,Z1502,(R (R Z2222 u105 105) u123 123),Z2815⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3075 u58 58) u64 64) u188 188),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u117 Z1037 117),Z4025,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1634,Z2396⟩,⟨⟨Z553,Z3310,Z553,Z553⟩,⟨Z1204,Z4095,Z1204,Z1204⟩,Z1836,(R Z2563 u58 58)⟩,⟨⟨(R u7 Z704 7),Z3515,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1407,Z2005,Z2686⟩,⟨⟨(R Z896 u66 66),Z3739,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1531,Z2256,(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u57 Z3118 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z4044,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1696,Z2421⟩,⟨⟨Z596,Z3339,Z596,Z596⟩,⟨(R Z1293 u58 58),(R (R Z4114 u42 42) u106 106),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1880,Z2606⟩,⟨⟨Z751,Z3574,Z751,Z751⟩,Z1425,Z2048,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z933,Z3780,Z933,Z933⟩,Z1552,Z2283,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),(R Z3232 u64 64),(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,⟨(R u7 Z1120 7),Z4061,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1763,(R Z2456 u64 64)⟩,⟨⟨(R Z630 u69 69),Z3390,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4132,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u6 Z1924 6),Z2647⟩,⟨⟨(R Z789 u72 72),Z3615,(R Z789 u72 72),(R Z789 u72 72)⟩,(R (R Z1480 u89 89) u125 125),Z2177,(R u117 Z2783 117)⟩,⟨⟨Z973,Z3835,Z973,Z973⟩,Z1575,(R (R Z2328 u105 105) u125 125),Z2910⟩⟩⟩,⟨⟨⟨⟨Z161,(R u57 Z3001 57),Z161,Z161⟩,⟨Z998,Z3885,Z998,Z998⟩,Z1618,Z2382⟩,⟨⟨(R Z521 u67 67),Z3296,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1178,Z4082,Z1178,Z1178⟩,Z1810,Z2486⟩,⟨⟨(R u70 Z677 70),Z3488,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1391,Z4156,Z1391,Z1391⟩,(R u7 Z1977 7),Z2674⟩,⟨⟨Z863,Z3703,Z863,Z863⟩,Z1511,Z2230,(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u122 Z3090 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u117 Z1045 117),Z4030,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1638,Z2404⟩,⟨⟨Z561,Z3316,Z561,Z561⟩,⟨(R Z1213 u72 72),Z4100,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1842,Z2579⟩,⟨⟨(R u71 Z720 71),Z3524,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1411,Z2019,Z2691⟩,⟨⟨Z905,Z3758,Z905,Z905⟩,Z1535,Z2266,Z2857⟩⟩,⟨⟨⟨Z421,(R (R Z3180 u58 58) u64 64),Z421,Z421⟩,⟨(R u70 Z1093 70),Z4048,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1722,Z2427⟩,⟨⟨Z607,Z3357,Z607,Z607⟩,⟨(R u122 Z1315 122),(R (R Z4119 u42 42) u106 106),(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u117 Z1886 117),Z2616⟩,⟨⟨(R Z760 u8 8),Z3579,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1440,(R Z2059 u72 72),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z942,Z3787,Z942,Z942⟩,Z1561,Z2300,Z2892⟩⟩,⟨⟨⟨Z484,(R Z3236 u64 64),Z484,Z484⟩,⟨(R u7 Z1129 7),Z4065,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1774,(R Z2461 u64 64)⟩,⟨⟨(R u6 Z638 6),Z3417,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1375,Z4137,Z1375,Z1375⟩,(R u70 Z1940 70),Z2651⟩,⟨⟨(R u1 Z802 1),Z3620,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1486,Z2193,(R u117 Z2787 117)⟩,⟨⟨Z977,Z3854,Z977,Z977⟩,Z1581,Z2337,(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨⟨Z187,(R u57 Z3011 57),Z187,Z187⟩,⟨Z1002,Z4017,Z1002,Z1002⟩,Z1622,Z2386⟩,⟨⟨(R Z526 u67 67),Z3300,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R Z1187 u8 8),Z4087,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1827,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z688 7),Z3500,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1395,Z4164,Z1395,Z1395⟩,(R u71 Z1993 71),Z2678⟩,⟨⟨Z873,Z3719,Z873,Z873⟩,Z1516,Z2240,Z2837⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u122 Z3094 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1060 6),Z4034,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1649 1),Z2412⟩,⟨⟨Z574,Z3320,Z574,Z574⟩,⟨(R u57 Z1226 57),Z4105,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1848,Z2583⟩,⟨⟨(R u71 Z727 71),Z3550,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1415,Z2028,Z2695⟩,⟨⟨(R Z919 u3 3),Z3762,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1539,(R Z2270 u106 106),Z2865⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),(R (R Z3184 u58 58) u64 64),(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,⟨(R u70 Z1100 70),(R (R Z4052 u42 42) u106 106),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1742 u66 66),Z2434⟩,⟨⟨Z613,Z3376,Z613,Z613⟩,⟨Z1330,Z4123,Z1330,Z1330⟩,(R u117 Z1895 117),Z2620⟩,⟨⟨Z772,Z3591,Z772,Z772⟩,Z1453,(R u57 Z2076 57),Z2767⟩,⟨⟨(R Z950 u67 67),Z3823,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1565,Z2306,Z2899⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3247,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1144 71),Z4069,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1780,Z2471⟩,⟨⟨(R u6 Z648 6),Z3427,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1379,Z4141,Z1379,Z1379⟩,(R u70 Z1947 70),Z2656⟩,⟨⟨Z814,Z3639,Z814,Z814⟩,Z1491,Z2201,Z2793⟩,⟨⟨Z981,Z3873,Z981,Z981⟩,Z1585,(R Z2351 u42 42),(R u57 Z2926 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u122 (R u121 Z2974 121) 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z986,Z3878,Z986,Z986⟩,Z1601,Z2365⟩,⟨⟨Z506,(R Z3262 u123 123),Z506,Z506⟩,⟨(R u71 Z1153 71),Z4075,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1794 u67 67),Z2479⟩,⟨⟨(R u70 Z664 70),Z3443,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1384,Z4147,Z1384,Z1384⟩,Z1958,Z2661⟩,⟨⟨Z845,Z3654,Z845,Z845⟩,Z1497,(R (R Z2219 u105 105) u123 123),Z2812⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3052,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1032,Z4022,Z1032,Z1032⟩,Z1629,Z2393⟩,⟨⟨Z540,Z3307,Z540,Z540⟩,⟨Z1198,Z4092,Z1198,Z1198⟩,Z1833,Z2542⟩,⟨⟨(R u7 Z700 7),Z3509,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1404,(R u71 Z2002 71),Z2683⟩,⟨⟨Z886,Z3729,Z886,Z886⟩,Z1523,(R Z2247 u42 42),(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u57 Z3111 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1073 6),Z4040,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),Z2418⟩,⟨⟨Z579,Z3331,Z579,Z579⟩,⟨Z1286,Z4111,Z1286,Z1286⟩,Z1854,Z2595⟩,⟨⟨Z739,Z3569,Z739,Z739⟩,Z1421,Z2042,(R u117 Z2730 117)⟩,⟨⟨Z928,Z3775,Z928,Z928⟩,Z1547,Z2276,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),(R Z3208 u125 125),(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,⟨(R u7 Z1113 7),Z4057,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1752,Z2440⟩,⟨⟨Z625,Z3385,Z625,Z625⟩,⟨Z1348,Z4129,Z1348,Z1348⟩,(R u6 Z1920 6),(R Z2643 u113 113)⟩,⟨⟨Z784,Z3610,Z784,Z784⟩,(R (R Z1477 u89 89) u125 125),(R Z2086 u42 42),(R u117 Z2780 117)⟩,⟨⟨Z969,Z3829,Z969,Z969⟩,Z1571,(R (R Z2325 u105 105) u125 125),Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u122 (R u121 Z2981 121) 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z994,Z3882,Z994,Z994⟩,(R Z1612 u64 64),(R Z2378 u106 106)⟩,⟨⟨Z513,Z3293,Z513,Z513⟩,⟨Z1168,(R (R Z4079 u42 42) u106 106),Z1168,Z1168⟩,Z1799,Z2483⟩,⟨⟨(R u70 Z673 70),Z3470,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1388,Z4152,Z1388,Z1388⟩,(R u7 Z1968 7),Z2665⟩,⟨⟨Z856,Z3691,Z856,Z856⟩,Z1508,Z2223,Z2823⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3076 u58 58) u188 188),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u117 Z1039 117),Z4026,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1635,Z2398⟩,⟨⟨Z554,Z3311,Z554,Z554⟩,⟨Z1207,Z4096,Z1207,Z1207⟩,Z1837,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z706 7),Z3517,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1408,Z2011,Z2688⟩,⟨⟨(R Z897 u66 66),Z3746,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1532,Z2257,(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u57 Z3124 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z4045,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1705,Z2422⟩,⟨⟨Z599,Z3341,Z599,Z599⟩,⟨(R Z1294 u58 58),(R (R Z4115 u42 42) u106 106),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u117 Z1881 117),Z2607⟩,⟨⟨Z752,Z3575,Z752,Z752⟩,Z1427,Z2049,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z935,Z3783,Z935,Z935⟩,Z1553,Z2289,Z2887⟩⟩,⟨⟨⟨Z474,(R Z3233 u64 64),Z474,Z474⟩,⟨(R u7 Z1124 7),Z4062,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1768 u3 3),(R Z2458 u64 64)⟩,⟨⟨(R Z632 u69 69),Z3412,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4133,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u6 Z1925 6),Z2648⟩,⟨⟨(R Z790 u72 72),Z3616,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1481,Z2181,(R u117 Z2784 117)⟩,⟨⟨Z974,Z3837,Z974,Z974⟩,Z1576,Z2329,Z2911⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u57 Z3002 57),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z999,Z3886,Z999,Z999⟩,Z1619,Z2383⟩,⟨⟨(R Z522 u67 67),Z3297,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1181,Z4083,Z1181,Z1181⟩,Z1812,Z2487⟩,⟨⟨(R u70 Z679 70),Z3491,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1392,Z4157,Z1392,Z1392⟩,(R u7 Z1978 7),Z2675⟩,⟨⟨(R Z866 u2 2),Z3706,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1512,Z2231,(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u122 Z3091 122),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u117 Z1048 117),Z4031,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1639,Z2409⟩,⟨⟨Z564,Z3317,Z564,Z564⟩,⟨(R u57 Z1220 57),Z4101,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1844,Z2580⟩,⟨⟨(R u71 Z721 71),Z3545,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1412,Z2022,Z2692⟩,⟨⟨Z907,Z3759,Z907,Z907⟩,Z1536,Z2267,Z2859⟩⟩,⟨⟨⟨Z424,(R (R Z3181 u58 58) u64 64),Z424,Z424⟩,⟨(R u70 Z1095 70),Z4049,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,Z2430⟩,⟨⟨Z609,Z3372,Z609,Z609⟩,⟨(R Z1316 u89 89),(R (R Z4120 u42 42) u106 106),(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1889,Z2617⟩,⟨⟨(R Z761 u8 8),Z3581,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1450,(R Z2060 u72 72),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R Z945 u67 67),Z3789,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1562,Z2301,Z2893⟩⟩,⟨⟨⟨Z490,Z3237,Z490,Z490⟩,⟨(R u7 Z1130 7),(R (R Z4066 u42 42) u106 106),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1775,Z2467⟩,⟨⟨(R u6 Z642 6),Z3422,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1376,Z4138,Z1376,Z1376⟩,(R u70 Z1941 70),Z2652⟩,⟨⟨(R u1 Z806 1),Z3632,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1487,Z2194,(R u117 Z2788 117)⟩,⟨⟨Z978,Z3861,Z978,Z978⟩,Z1582,Z2339,(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u57 Z3012 57),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1003,Z4018,Z1003,Z1003⟩,Z1624,Z2387⟩,⟨⟨Z527,Z3303,Z527,Z527⟩,⟨(R Z1189 u8 8),Z4088,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1828,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z691 7),Z3501,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1396,Z4165,Z1396,Z1396⟩,(R u71 Z1994 71),Z2679⟩,⟨⟨Z875,Z3721,Z875,Z875⟩,Z1518,Z2241,Z2838⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3095,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1063 6),Z4035,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1655 1),Z2413⟩,⟨⟨Z575,Z3321,Z575,Z575⟩,⟨(R u57 Z1229 57),Z4106,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1849,(R u122 Z2584 122)⟩,⟨⟨(R u71 Z729 71),Z3563,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1417,(R Z2033 u8 8),Z2696⟩,⟨⟨(R Z921 u3 3),Z3763,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1540,(R Z2271 u106 106),Z2866⟩⟩,⟨⟨⟨Z448,(R u122 Z3195 122),Z448,Z448⟩,⟨(R u70 Z1102 70),Z4053,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1744 u66 66) u106 106),Z2435⟩,⟨⟨Z616,Z3378,Z616,Z616⟩,⟨Z1339,Z4124,Z1339,Z1339⟩,(R Z1900 u69 69),Z2626⟩,⟨⟨Z775,Z3593,Z775,Z775⟩,Z1456,(R u57 Z2078 57),Z2768⟩,⟨⟨Z951,Z3824,Z951,Z951⟩,Z1566,Z2311,Z2900⟩⟩,⟨⟨⟨(R Z500 u3 3),(R (R Z3258 u123 123) u125 125),(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u71 Z1146 71),Z4070,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1783,Z2473⟩,⟨⟨(R u6 Z650 6),Z3432,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1380,Z4143,Z1380,Z1380⟩,(R u70 Z1949 70),Z2657⟩,⟨⟨(R u65 Z821 65),Z3641,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1492,Z2203,Z2794⟩,⟨⟨Z982,Z3874,Z982,Z982⟩,Z1586,Z2357,(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u122 (R u121 Z2976 121) 122),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z987,Z3879,Z987,Z987⟩,Z1608,Z2369⟩,⟨⟨Z507,(R (R Z3263 u123 123) u125 125),Z507,Z507⟩,⟨(R u71 Z1155 71),Z4076,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1795 u67 67),Z2480⟩,⟨⟨(R u70 Z667 70),Z3445,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1385,Z4149,Z1385,Z1385⟩,(R u7 Z1962 7),Z2662⟩,⟨⟨Z847,Z3663,Z847,Z847⟩,Z1499,(R (R Z2220 u105 105) u123 123),Z2813⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3073 u58 58) u64 64) u188 188),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u117 Z1034 117),Z4023,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1632,Z2394⟩,⟨⟨Z550,Z3308,Z550,Z550⟩,⟨Z1200,Z4093,Z1200,Z1200⟩,Z1834,Z2548⟩,⟨⟨(R u7 Z701 7),Z3510,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1405,(R u71 Z2003 71),Z2684⟩,⟨⟨(R Z892 u66 66),Z3733,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1529,Z2254,(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u57 Z3112 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z4041,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1687 u105 105) u113 113),Z2419⟩,⟨⟨Z580,Z3333,Z580,Z580⟩,⟨(R Z1291 u58 58),Z4112,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R (R Z1875 u5 5) u53 53),Z2598⟩,⟨⟨Z745,Z3570,Z745,Z745⟩,Z1422,Z2043,(R u117 Z2736 117)⟩,⟨⟨Z929,Z3776,Z929,Z929⟩,Z1549,Z2277,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),Z3211,(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,⟨(R u7 Z1116 7),Z4059,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1754,Z2448⟩,⟨⟨(R Z627 u69 69),Z3386,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1365,Z4130,Z1365,Z1365⟩,(R u6 Z1921 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z786 u72 72),Z3613,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1478 u125 125),Z2170,(R u117 Z2781 117)⟩,⟨⟨Z970,Z3830,Z970,Z970⟩,Z1572,(R Z2326 u125 125),Z2908⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u122 (R Z2998 u106 106) 122),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z995,Z3883,Z995,Z995⟩,(R Z1613 u64 64),(R Z2380 u106 106)⟩,⟨⟨Z516,Z3294,Z516,Z516⟩,⟨Z1172,Z4080,Z1172,Z1172⟩,Z1800,Z2484⟩,⟨⟨(R u70 Z674 70),Z3472,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1389,Z4154,Z1389,Z1389⟩,(R u7 Z1974 7),Z2667⟩,⟨⟨Z858,Z3696,Z858,Z858⟩,Z1509,Z2228,Z2824⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3078 u58 58) u64 64) u188 188),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4028,Z1041,Z1041⟩,Z1636,Z2399⟩,⟨⟨Z557,Z3312,Z557,Z557⟩,⟨(R Z1210 u72 72),Z4098,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1839,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z714 71),Z3519,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1409,Z2013,Z2689⟩,⟨⟨Z898,Z3756,Z898,Z898⟩,Z1533,Z2258,Z2849⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3158,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4046,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1715 u2 2) u42 42),Z2424⟩,⟨⟨(R Z601 u5 5),Z3351,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1295 u58 58),(R (R Z4116 u42 42) u106 106),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1883,Z2611⟩,⟨⟨Z755,Z3577,Z755,Z755⟩,Z1428,Z2051,(R u117 (R Z2749 u113 113) 117)⟩,⟨⟨Z937,Z3784,Z937,Z937⟩,Z1555,Z2297,Z2890⟩⟩,⟨⟨⟨Z480,(R Z3234 u64 64),Z480,Z480⟩,⟨(R u7 Z1126 7),Z4063,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1769 u3 3),(R Z2459 u64 64)⟩,⟨⟨Z633,Z3413,Z633,Z633⟩,⟨(R Z1373 u123 123),Z4134,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1935 70),Z2649⟩,⟨⟨(R u1 Z795 1),Z3617,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1482,Z2183,(R u117 Z2785 117)⟩,⟨⟨Z975,Z3840,Z975,Z975⟩,Z1578,Z2332,(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u57 Z3003 57),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1000,Z4015,Z1000,Z1000⟩,Z1620,Z2384⟩,⟨⟨(R Z524 u67 67),Z3298,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R Z1184 u8 8),Z4084,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1819,(R u57 Z2490 57)⟩,⟨⟨Z682,Z3495,Z682,Z682⟩,⟨Z1393,Z4162,Z1393,Z1393⟩,(R u71 Z1988 71),Z2676⟩,⟨⟨(R Z868 u2 2),Z3716,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1513,Z2232,(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u122 Z3092 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z4032,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),Z2410⟩,⟨⟨Z567,Z3318,Z567,Z567⟩,⟨(R u57 Z1223 57),(R (R Z4102 u42 42) u106 106),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1846,(R u122 Z2581 122)⟩,⟨⟨(R u71 Z723 71),Z3546,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1413,Z2023,Z2693⟩,⟨⟨Z913,Z3760,Z913,Z913⟩,Z1537,Z2268,Z2860⟩⟩,⟨⟨⟨Z427,(R Z3182 u64 64),Z427,Z427⟩,⟨(R u70 Z1097 70),Z4050,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1731,Z2432⟩,⟨⟨Z610,Z3373,Z610,Z610⟩,⟨Z1322,(R (R Z4121 u42 42) u106 106),Z1322,Z1322⟩,(R u117 Z1890 117),Z2618⟩,⟨⟨Z768,Z3585,Z768,Z768⟩,Z1451,(R Z2061 u72 72),Z2753⟩,⟨⟨(R Z947 u67 67),Z3793,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1563,Z2302,Z2896⟩⟩,⟨⟨⟨Z493,Z3245,Z493,Z493⟩,⟨(R u71 Z1139 71),Z4067,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1777,Z2469⟩,⟨⟨(R u6 Z644 6),Z3424,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1377,Z4139,Z1377,Z1377⟩,(R u70 Z1944 70),Z2653⟩,⟨⟨(R u1 Z808 1),Z3633,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1488,Z2195,Z2791⟩,⟨⟨Z979,Z3866,Z979,Z979⟩,Z1583,Z2343,(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u57 Z3013 57),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1004,Z4019,Z1004,Z1004⟩,Z1626,Z2388⟩,⟨⟨Z528,Z3304,Z528,Z528⟩,⟨Z1193,Z4089,Z1193,Z1193⟩,Z1830,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z694 7),Z3505,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1400,Z4166,Z1400,Z1400⟩,(R u71 Z1997 71),Z2680⟩,⟨⟨Z876,Z3722,Z876,Z876⟩,Z1519,Z2242,Z2839⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3096,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z4036,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1659 1),Z2414⟩,⟨⟨Z576,Z3323,Z576,Z576⟩,⟨(R u57 Z1235 57),Z4107,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1850,(R u122 Z2585 122)⟩,⟨⟨(R u71 Z730 71),Z3564,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1418,(R Z2034 u8 8),Z2697⟩,⟨⟨(R Z924 u3 3),Z3767,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1541,(R Z2272 u106 106),Z2869⟩⟩,⟨⟨⟨Z450,(R u122 Z3196 122),Z450,Z450⟩,⟨(R u70 Z1103 70),Z4054,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1745 u66 66) u106 106),Z2436⟩,⟨⟨Z618,Z3380,Z618,Z618⟩,⟨Z1344,Z4125,Z1344,Z1344⟩,(R u6 Z1909 6),Z2639⟩,⟨⟨Z777,Z3595,Z777,Z777⟩,Z1462,(R u57 Z2080 57),Z2770⟩,⟨⟨Z952,Z3826,Z952,Z952⟩,Z1567,Z2317,Z2902⟩⟩,⟨⟨⟨Z501,(R (R Z3259 u123 123) u125 125),Z501,Z501⟩,⟨(R u71 Z1148 71),Z4071,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1784,Z2474⟩,⟨⟨(R u6 Z651 6),Z3434,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1381,Z4144,Z1381,Z1381⟩,(R u70 Z1950 70),Z2658⟩,⟨⟨(R u65 Z824 65),Z3642,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1493,Z2205,Z2805⟩,⟨⟨Z983,Z3875,Z983,Z983⟩,Z1587,Z2358,(R u57 Z2928 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
