import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2175963 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507057873125) (lf 155653) (lf 155653)) (node (lf 88255274414894044026257412) (lf 3408225) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 136353669906516) (lf 1564735) (lf 1564735)) (lf 66526426882073)) (node (node (lf 1433759) (lf 13577312605488242360368) (lf 1433759) (lf 1433759)) (node (lf 32438747504683) (lf 12885426181) (lf 32438747504683) (lf 32438747504683)) (lf 1613893) (lf 121510733455565)) (node (node (lf 18143619768341) (lf 3227907) (lf 18143619768341) (lf 18143619768341)) (node (lf 1450033) (lf 426001) (lf 1450033) (lf 1450033)) (lf 128106595131529) (lf 15101305049)) (node (node (lf 12684861589) (lf 3211569) (lf 12684861589) (lf 12684861589)) (node (lf 35737953542169) (lf 13422362676) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 66527500738601))) (node (node (node (lf 303109) (lf 8855504637150434525356) (lf 303109) (lf 303109)) (node (lf 56628540137507) (lf 3539307) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115691405495) (lf 139652607492186) (lf 106115691405495) (lf 106115691405495)) (lf 123709622509721)) (node (node (lf 10134659219) (lf 2039929) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 15704342533) (lf 129205167022243) (lf 129205167022243)) (lf 8412634141899923931268) (lf 53332690001999)) (node (node (lf 101715094446217) (lf 3260685) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751766697) (lf 15033171985) (lf 106114751766697) (lf 106114751766697)) (lf 129206509478091) (lf 13134568226422339960868)) (node (node (lf 12819112095) (lf 3506491) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184553) (lf 119858981978166) (lf 136902151184553) (lf 136902151184553)) (lf 62128917192777) (lf 136905372803301))) (node (node (node (lf 79790579942186610048679940) (lf 69826438291535) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 3424633) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9371810785588751483038) (lf 131957099724906) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 9150593986187708924056)) (node (node (lf 117108525703317) (lf 210015244632158) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686315) (lf 12214255623) (lf 11879686315) (lf 11879686315)) (lf 113812943986883) (lf 123710025195679)) (node (node (lf 50031738740763) (lf 3408153) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638441930775) (lf 100065759117336) (lf 34638441930775) (lf 34638441930775)) (lf 7315497035) (lf 1612349146718330950)) (node (node (lf 53330676293661) (lf 3342663) (lf 53330676293661) (lf 53330676293661)) (node (lf 105016045559987) (lf 128655343566906) (lf 105016045559987) (lf 105016045559987)) (lf 120960776315076) (lf 1925227))) (node (node (node (lf 1679493) (lf 140203773452463) (lf 1679493) (lf 1679493)) (node (lf 101716168335497) (lf 1105925) (lf 101716168335497) (lf 101716168335497)) (lf 12953575609) (lf 999920078253801626)) (node (node (lf 84023517546408279781031942) (lf 17114800321) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3154468903) (lf 15301640199) (lf 3154468903) (lf 3154468903)) (lf 57729796874311) (lf 1843297)) (node (node (lf 981886983818403986) (lf 3309861) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855785096552530070) (lf 102265856147496) (lf 855785096552530070) (lf 855785096552530070)) (lf 15906611405) (lf 1071983720075411622)) (node (node (lf 11476967587) (lf 3408215) (lf 11476967587) (lf 11476967587)) (node (lf 35738222026805) (lf 117661166649416) (lf 35738222026805) (lf 35738222026805)) (lf 122609976533143) (lf 131407411962027)))) (node (node (node (node (lf 1335429) (lf 15906726117) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 3514795) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823350956091) (lf 125358687682646) (lf 69823350956091) (lf 69823350956091)) (lf 66526426865737)) (node (node (lf 1187857) (lf 16175177905) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 14227767301) (lf 58827831861283) (lf 58827831861283)) (lf 55531042054213) (lf 14832853149)) (node (node (lf 48932092846103) (lf 3416479) (lf 48932092846103) (lf 48932092846103)) (node (lf 62126769446959) (lf 12482723857) (lf 62126769446959) (lf 62126769446959)) (lf 8560226109437932765320) (lf 15504023779)) (node (node (lf 1302559) (lf 3424565) (lf 1302559) (lf 1302559)) (node (lf 66524279119897) (lf 15033172020) (lf 66524279119897) (lf 66524279119897)) (lf 16040714443) (lf 62129453998121))) (node (node (node (lf 1351813) (lf 62129856929871) (lf 1351813) (lf 1351813)) (node (lf 88859811120685952352403462) (lf 3309935) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691372719) (lf 131956428636256) (lf 106115691372719) (lf 106115691372719)) (lf 123709622493385)) (node (node (lf 12013723795) (lf 1693419987324829752) (lf 12013723795) (lf 12013723795)) (node (lf 1053944579064422562) (lf 16643981317) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1630279) (lf 69825498701855)) (node (node (lf 6789122479188201341064) (lf 3211535) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827363070096) (lf 15435874321) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 120410416439491) (lf 125909316706469)) (node (node (lf 14966579355) (lf 3350935) (lf 14966579355) (lf 14966579355)) (node (lf 1116998273120780456) (lf 128655075131446) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 132505178579145) (lf 136904835899561))) (node (node (node (lf 6198790635083801870468) (lf 132507192090855) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663433) (lf 3539321) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356260913) (lf 139654083887216) (lf 35738356260913) (lf 35738356260913)) (lf 51133398212635)) (node (node (lf 954848893111279748) (lf 1720444884026638398) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11879686309) (lf 12885426183) (lf 11879686309) (lf 11879686309)) (lf 127007486189767) (lf 140202699612375)) (node (node (lf 87421711769747) (lf 3522841) (lf 87421711769747) (lf 87421711769747)) (node (lf 1396146674501730326) (lf 116558433779736) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 7315497029) (lf 1612349146650951718)) (node (node (lf 123705863954585) (lf 3457353) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399648923) (lf 109964048269376) (lf 103916399648923) (lf 103916399648923)) (lf 120960574849172) (lf 61030076604459))) (node (node (node (lf 918828892453732484) (lf 9372026984762365821102) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160357) (lf 1089553) (lf 128105521160357) (lf 128105521160357)) (lf 7121298999747529801888) (lf 122060489179290)) (node (node (lf 100615985504407) (lf 2040001) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449600047) (lf 15704342535) (lf 7449600047) (lf 7449600047)) (lf 99135754527523827993837576) (lf 53332555800657)) (node (node (lf 6241361947) (lf 3309863) (lf 6241361947) (lf 6241361947)) (node (lf 1515577) (lf 117659019165736) (lf 1515577) (lf 1515577)) (lf 5436465223) (lf 57731273498697)) (node (node (lf 12013854883) (lf 3539287) (lf 12013854883) (lf 12013854883)) (node (lf 33539064504349) (lf 126457259802696) (lf 33539064504349) (lf 33539064504349)) (lf 118761685827734) (lf 1071986469458690218)))) (node (node (node (node (lf 1597575) (lf 15906726061) (lf 1597575) (lf 1597575)) (node (lf 1026915284316102788) (lf 3408231) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 69823350956079) (lf 136353804124246) (lf 69823350956079) (lf 69823350956079)) (lf 66526963769369)) (node (node (lf 663569) (lf 1859763) (lf 663569) (lf 663569)) (node (lf 102816082665643) (lf 14630469637) (lf 102816082665643) (lf 102816082665643)) (lf 117111747289283) (lf 14832804045)) (node (node (lf 84628054252200188107194376) (lf 3547567) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 62126769446953) (lf 13422362641) (lf 62126769446953) (lf 62126769446953)) (lf 1663051) (lf 15772475619)) (node (node (lf 6375612447) (lf 3424567) (lf 6375612447) (lf 6375612447)) (node (lf 66524279021593) (lf 16107044916) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 128108608659657))) (node (node (node (lf 319495) (lf 62129856897071) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 3441009) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551866551) (lf 128658162139236) (lf 140200551866551) (lf 140200551866551)) (lf 119311307448473)) (node (node (lf 29138736029715) (lf 136904835801273) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234859) (lf 1187847) (lf 7315234859) (lf 7315234859)) (lf 56630151028807) (lf 69825364451407)) (node (node (lf 7969822190145161576584) (lf 3326223) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550824099) (lf 16107044881) (lf 12550824099) (lf 12550824099)) (lf 981897982156300482) (lf 130307497435301)) (node (node (lf 8191210140627843104918) (lf 3473729) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1531963) (lf 105565599039546) (lf 1531963) (lf 1531963)) (lf 8855446076609906933904) (lf 132506789159081))) (node (node (node (lf 368657) (lf 132507192058063) (lf 368657) (lf 368657)) (node (lf 89464347826474012186542088) (lf 3359103) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35737953509409) (lf 12765570287955624935450)) (node (node (lf 47830433718291) (lf 17114587327) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906218149) (lf 14227767303) (lf 15906218149) (lf 15906218149)) (lf 127008023044291) (lf 140202699579599)) (node (node (lf 120407060603027) (lf 3522845) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107957911) (lf 125354526933016) (lf 101717107957911) (lf 101717107957911)) (lf 13758980293) (lf 131407277777095)) (node (node (lf 8265006124671624773776) (lf 3195211) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 105015911211163) (lf 123158187999296) (lf 105015911211163) (lf 105015911211163)) (lf 12617996333166656798742) (lf 13355938164705535279146))) (node (node (node (lf 385055) (lf 62129856946225) (lf 385055) (lf 385055)) (node (lf 128104984289417) (lf 11274616837) (lf 128104984289417) (lf 128104984289417)) (lf 1450199766641705027) (lf 53332555816989)) (node (node (lf 118208171532435) (lf 16712081633) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040468655) (lf 16643981319) (lf 16040468655) (lf 16040468655)) (lf 119310502125765) (lf 12986944728738600517712)) (node (node (lf 85837127663781805736280084) (lf 3457321) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524279136309) (lf 126455112319016) (lf 66524279136309) (lf 66524279136309)) (lf 6375989323) (lf 62129454243881)) (node (node (lf 8338730055520019054755) (lf 3473755) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115557187757) (lf 139651399532616) (lf 106115557187757) (lf 106115557187757)) (lf 48934106603593) (lf 1941613)))) (node (node (node (node (lf 873787397950718084) (lf 16175177933) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724216359) (lf 3539303) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705567) (lf 126458467762266) (lf 69823216705567) (lf 69823216705567)) (lf 136903762043093)) (node (node (lf 1712273) (lf 991285) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 15301640197) (lf 129205167038635) (lf 129205167038635)) (lf 125907840344261) (lf 53332690034775)) (node (node (lf 101715094462601) (lf 3227913) (lf 101715094462601) (lf 101715094462601)) (node (lf 97318524526761) (lf 14362001425) (lf 97318524526761) (lf 97318524526761)) (lf 12175256455500821782594) (lf 15772442787)) (node (node (lf 6375596055) (lf 3359035) (lf 6375596055) (lf 6375596055)) (node (lf 101717107875993) (lf 105565330604086) (lf 101717107875993) (lf 101717107875993)) (lf 62128917192783) (lf 132506789404841))) (node (node (node (lf 1368199) (lf 61030076833871) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 3539313) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200551833759) (lf 128658296356966) (lf 140200551833759) (lf 140200551833759)) (lf 136904298930329)) (node (node (lf 83418980732527781374738436) (lf 1810621) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094009381) (lf 11274616839) (lf 4094009381) (lf 4094009381)) (lf 56630687883331) (lf 105784551419033653416149022)) (node (node (lf 32437673631771) (lf 3211543) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661720085) (lf 17046683665) (lf 33538661720085) (lf 33538661720085)) (lf 1053962173398212802) (lf 1062975421309026468)) (node (node (lf 53328528793625) (lf 3424579) (lf 53328528793625) (lf 53328528793625)) (node (lf 1414164371881812010) (lf 119859250413626) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 121510599237829) (lf 8855486620552901755048))) (node (node (node (lf 1286289) (lf 131407411994799) (lf 1286289) (lf 1286289)) (node (lf 101716168335525) (lf 3473791) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238511067168) (lf 122610379350171)) (node (node (lf 47830836371475) (lf 2089185) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288719403) (lf 14630469639) (lf 3288719403) (lf 3288719403)) (lf 8486466154191170060422) (lf 9371954918371161194654)) (node (node (lf 120409073901723) (lf 3277089) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841239) (lf 136349643374616) (lf 105015642841239) (lf 105015642841239)) (lf 14832771277) (lf 1071984270166999238)) (node (node (lf 2617548835) (lf 3539279) (lf 2617548835) (lf 2617548835)) (node (lf 855787295844155546) (lf 131954281152576) (lf 855787295844155546) (lf 855787295844155546)) (lf 1540282755446259734) (lf 130307900334283))) (node (node (node (lf 1695889) (lf 62129454063665) (lf 1695889) (lf 1695889)) (node (lf 8560118005452542083208) (lf 12214255621) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624729795) (lf 123709890978005)) (node (node (lf 7895918115861830975622) (lf 3162371) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226791) (lf 10200743953) (lf 12819226791) (lf 12819226791)) (lf 119310502125705) (lf 12986944727638820388896)) (node (node (lf 14832345243) (lf 3326251) (lf 14832345243) (lf 14832345243)) (node (lf 31339772715033) (lf 139649252048936) (lf 31339772715033) (lf 31339772715033)) (lf 7449862223) (lf 66528037642341)) (node (node (lf 29140078370853) (lf 3342685) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685107357) (lf 125358553464916) (lf 12685107357) (lf 12685107357)) (lf 66526963769431) (lf 62129722662989))))) (node (node (node (node (node (lf 286725) (lf 16175177963) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 3440993) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738356244535) (lf 139652204838996) (lf 35738356244535) (lf 35738356244535)) (lf 53332287332425)) (node (node (lf 1695903) (lf 13577312604388730732592) (lf 1695903) (lf 1695903)) (node (lf 32438613270563) (lf 12885991488) (lf 32438613270563) (lf 32438613270563)) (lf 42336097181763) (lf 14832853205)) (node (node (lf 13745439023113) (lf 3252619) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695688749) (lf 1187892) (lf 62125695688749) (lf 62125695688749)) (lf 128107668971721) (lf 15101272273)) (node (node (lf 14832345237) (lf 3309873) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023605) (lf 14227767348) (lf 66524816023605) (lf 66524816023605)) (lf 16040730831) (lf 57731139051561))) (node (node (node (lf 565253) (lf 1957999) (lf 565253) (lf 565253)) (node (lf 56628540203047) (lf 3309933) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691405487) (lf 125359358771296) (lf 106115691405487) (lf 106115691405487)) (lf 136903762043081)) (node (node (lf 10403094675) (lf 8121032793) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 15704563818) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670170696942895236) (lf 69825498701911)) (node (node (lf 119307280490633) (lf 3293453) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030833321) (lf 15033573472) (lf 132503030833321) (lf 132503030833321)) (lf 120410282221763) (lf 128108474425541)) (node (node (lf 14966595743) (lf 3522875) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184537) (lf 123157516910646) (lf 136902151184537) (lf 136902151184537)) (lf 101553901283135817486237712) (lf 132506789388489))) (node (node (node (lf 79791760533807327459983364) (lf 69826438291503) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322021408760414342) (lf 3449251) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9371810785588483047582) (lf 136355146301546) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1794139)) (node (node (lf 702645114753925252) (lf 210015244632126) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11611234469) (lf 12214919222) (lf 11611234469) (lf 11611234469)) (lf 118210990497987) (lf 123710025162959)) (node (node (lf 50031738707987) (lf 3424537) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307581975) (lf 102264782405656) (lf 34638307581975) (lf 34638307581975)) (lf 5436448837) (lf 1612349146718330918)) (node (node (lf 53330676293657) (lf 3375433) (lf 53330676293657) (lf 53330676293657)) (node (lf 105016045559979) (lf 131953878499386) (lf 105016045559979) (lf 105016045559979)) (lf 990910679573102740) (lf 61030211084363))) (node (node (node (lf 1417373) (lf 9372026984762366017742) (lf 1417373) (lf 1417373)) (node (lf 128104447402121) (lf 1089543) (lf 128104447402121) (lf 128104447402121)) (lf 12953575585) (lf 122060556427418)) (node (node (lf 87421443301523) (lf 17114734785) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243499) (lf 15301927012) (lf 4228243499) (lf 4228243499)) (lf 99135754527527676485877828) (lf 53332690051161)) (node (node (lf 1286173) (lf 3162407) (lf 1286173) (lf 1286173)) (node (lf 828762948696850582) (lf 105564391079976) (lf 828762948696850582) (lf 828762948696850582)) (lf 8707854109071898132676) (lf 1908841)) (node (node (lf 12013838499) (lf 3424599) (lf 12013838499) (lf 12013838499)) (node (lf 35738222026797) (lf 119860189937736) (lf 35738222026797) (lf 35738222026797)) (lf 122060287959238) (lf 131407411765419)))) (node (node (node (node (lf 1597573) (lf 130307900350669) (lf 1597573) (lf 1597573)) (node (lf 774711505958748292) (lf 3539297) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356211759) (lf 126458199326806) (lf 35738356211759) (lf 35738356211759)) (lf 66526426865689)) (node (node (lf 139273) (lf 16175145169) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 14228168788) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926681115943859833552900) (lf 123709890928845)) (node (node (lf 84628054252200188107210772) (lf 3449251) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35737416605737) (lf 12483436602) (lf 35737416605737) (lf 35737416605737)) (lf 8560262138234951729288) (lf 15772459235)) (node (node (lf 2214846491) (lf 3506485) (lf 2214846491) (lf 2214846491)) (node (lf 35737953443865) (lf 15301640244) (lf 35737953443865) (lf 35737953443865)) (lf 14966972615) (lf 66527500509225))) (node (node (node (lf 1613957) (lf 62129856929839) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 3342703) (lf 96218610196643) (lf 96218610196643)) (node (lf 106115691372703) (lf 136354475212896) (lf 106115691372703) (lf 106115691372703)) (lf 136904298930389)) (node (node (lf 12013756563) (lf 16712016089) (lf 12013756563) (lf 12013756563)) (node (lf 1417261) (lf 16644087928) (lf 1417261) (lf 1417261)) (lf 47833655337027) (lf 52232909938767)) (node (node (lf 7969714099905612644488) (lf 3244303) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550856883) (lf 15436226662) (lf 12550856883) (lf 12550856883)) (lf 129206509461699) (lf 130307766132933)) (node (node (lf 12819095703) (lf 3375425) (lf 12819095703) (lf 12819095703)) (node (lf 1116998273120780440) (lf 131953610063926) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 8265082710607389065360) (lf 128108474212521))) (node (node (node (lf 7379382255801213173892) (lf 132507192090831) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112241161) (lf 3187075) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356228129) (lf 139654620758136) (lf 35738356228129) (lf 35738356228129)) (lf 52232909840411)) (node (node (lf 1237015) (lf 1720444884026638398) (lf 1237015) (lf 1237015)) (node (lf 12685025453) (lf 12886007872) (lf 12685025453) (lf 12685025453)) (lf 127008023060679) (lf 122610245099679)) (node (node (lf 102815008792731) (lf 3162395) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579666835849238) (lf 117657945423896) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315628109) (lf 131407277777123)) (node (node (lf 106113677893785) (lf 3490121) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399583387) (lf 116561118134336) (lf 103916399583387) (lf 103916399583387)) (lf 990910679573102740) (lf 1630363545496281162))) (node (node (node (lf 253969) (lf 9372026984762097385646) (lf 253969) (lf 253969)) (node (lf 128104447385737) (lf 1187973) (lf 128104447385737) (lf 128104447385737)) (lf 1597507) (lf 1810525)) (node (node (lf 118208171548823) (lf 1974497) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702699) (lf 15704580202) (lf 11879702699) (lf 11879702699)) (lf 99135754527527676485877768) (lf 53332555800609)) (node (node (lf 4093911069) (lf 3375401) (lf 4093911069) (lf 4093911069)) (node (lf 35737953558581) (lf 119858042454056) (lf 35737953558581) (lf 35737953558581)) (lf 6376005711) (lf 57731273498665)) (node (node (lf 15235080355) (lf 3359067) (lf 15235080355) (lf 15235080355)) (node (lf 35738221977645) (lf 128656283091016) (lf 35738221977645) (lf 35738221977645)) (lf 122060220711062) (lf 1071986469458493610)))) (node (node (node (node (lf 1335443) (lf 16175177957) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 3424615) (lf 1368103) (lf 1368103)) (node (lf 69823350956063) (lf 139652339056726) (lf 69823350956063) (lf 69823350956063)) (lf 66526426767385)) (node (node (lf 1187977) (lf 1851570) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 14630821978) (lf 129204361732267) (lf 129204361732267)) (lf 125907840311491) (lf 14832803997)) (node (node (lf 88520954929301) (lf 3383707) (lf 88520954929301) (lf 88520954929301)) (node (lf 91880723694654925561987088) (lf 13422960712) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 58829979623499) (lf 15504007363)) (node (node (lf 2080595991) (lf 3473719) (lf 2080595991) (lf 2080595991)) (node (lf 106115288719529) (lf 16643981364) (lf 106115288719529) (lf 106115288719529)) (lf 1712209) (lf 128108608659625))) (node (node (node (lf 581639) (lf 69826572574799) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 3457393) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200551866543) (lf 131956697071716) (lf 140200551866543) (lf 140200551866543)) (lf 136903762026649)) (node (node (lf 29139004465171) (lf 136904768684216) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288703013) (lf 1187975) (lf 3288703013) (lf 3288703013)) (lf 56630687899719) (lf 69825364451359)) (node (node (lf 7969822190145161560200) (lf 3424531) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824083) (lf 16107315312) (lf 12550824083) (lf 12550824083)) (lf 1053955576194228418) (lf 1062977070778040516)) (node (node (lf 1318945) (lf 3506497) (lf 1318945) (lf 1318945)) (node (lf 34638710399019) (lf 109963645616186) (lf 34638710399019) (lf 34638710399019)) (lf 8855446076609772716176) (lf 136904835670185))) (node (node (node (lf 630801) (lf 132507192058031) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582280) (lf 3383707) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208975238779568176) (lf 1558296054712582170)) (node (node (lf 30238650343447) (lf 140203706269886) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906349229) (lf 14228185172) (lf 15906349229) (lf 15906349229)) (lf 127008023109831) (lf 140202699579551)) (node (node (lf 120409073885339) (lf 3408159) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091751) (lf 126454038577176) (lf 105015777091751) (lf 105015777091751)) (lf 14832738507) (lf 131407277777063)) (node (node (lf 8265006124671624741008) (lf 3342667) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 102816351084699) (lf 125357211287616) (lf 102816351084699) (lf 102816351084699)) (lf 1540282755513507862) (lf 1630363545428901930))) (node (node (node (lf 9961593105864873607174) (lf 62129856913457) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 11275378728) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 53332555767885)) (node (node (lf 118209782145171) (lf 16712081601) (lf 118209782145171) (lf 118209782145171)) (node (lf 11745452199) (lf 16644104312) (lf 11745452199) (lf 11745452199)) (lf 128106595147973) (lf 12986944728738600517664)) (node (node (lf 10805813403) (lf 3506473) (lf 10805813403) (lf 10805813403)) (node (lf 35737953558569) (lf 128654135607336) (lf 35737953558569) (lf 35737953558569)) (lf 7449731147) (lf 66527500755017)) (node (node (lf 1351717) (lf 3490139) (lf 1351717) (lf 1351717)) (node (lf 106115557187741) (lf 117661971955796) (lf 106115557187741) (lf 106115557187741)) (lf 66526426882133) (lf 62129722712165)))) (node (node (node (node (lf 1089541) (lf 16175177901) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 3359083) (lf 56628003282983) (lf 56628003282983)) (node (lf 69823216672799) (lf 128657491050586) (lf 69823216672799) (lf 69823216672799)) (lf 119311441764505)) (node (node (lf 1204243) (lf 827477) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 15301910628) (lf 102816082649251) (lf 102816082649251)) (lf 125908377215173) (lf 53332690034767)) (node (node (lf 119307280507017) (lf 3178765) (lf 119307280507017) (lf 119307280507017)) (node (lf 106114751783085) (lf 14362484822) (lf 106114751783085) (lf 106114751783085)) (lf 12175328513094859710530) (lf 8634112179769926238370)) (node (node (lf 86441664369572614550798358) (lf 3391803) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136901614297257) (lf 109963377180726) (lf 136901614297257) (lf 136901614297257)) (lf 53331750395977) (lf 136904835915977))) (node (node (node (lf 1630343) (lf 61030076833839) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 3252619) (lf 127005875298467) (lf 127005875298467)) (node (lf 7084410014100092207262) (lf 131956831289446) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 136903761928345)) (node (node (lf 86321931657363) (lf 15839494332) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234853) (lf 11275395112) (lf 7315234853) (lf 7315234853)) (lf 56630687948871) (lf 123710025195735)) (node (node (lf 50029859676187) (lf 3227927) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074917) (lf 17046839422) (lf 4094074917) (lf 4094074917)) (lf 1679437) (lf 1062977070777794724)) (node (node (lf 53330676293663) (lf 3178821) (lf 53330676293663) (lf 53330676293663)) (node (lf 1414164371881811994) (lf 123157785346106) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 121510599237781) (lf 9150634525732254580904))) (node (node (node (lf 1417361) (lf 140203773485263) (lf 1417361) (lf 1417361)) (node (lf 92919941079177) (lf 3506559) (lf 92919941079177) (lf 92919941079177)) (lf 11806208974138999439392) (lf 121510733373595)) (node (node (lf 47832446984211) (lf 2089153) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288719399) (lf 14630838362) (lf 3288719399) (lf 3288719399)) (lf 8486466157489772093574) (lf 9371954918371161129118)) (node (node (lf 120409073868947) (lf 3457315) (lf 120409073868947) (lf 120409073868947)) (node (lf 100617327796375) (lf 139648178307096) (lf 100617327796375) (lf 100617327796375)) (lf 15906513101) (lf 1071984270166999206)) (node (node (lf 2886000675) (lf 3178833) (lf 2886000675) (lf 2886000675)) (node (lf 846779546229620890) (lf 136352327729216) (lf 846779546229620890) (lf 846779546229620890)) (lf 122610110881991) (lf 130307900334251))) (node (node (node (lf 1302663) (lf 13577312605488510992464) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123400) (lf 12214902838) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235342531) (lf 123709890977997)) (node (node (lf 7896026202252887867526) (lf 3187075) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040452263) (lf 10201735192) (lf 16040452263) (lf 16040452263)) (lf 128106595147913) (lf 15101321437)) (node (node (lf 10805813397) (lf 3375405) (lf 10805813397) (lf 10805813397)) (node (lf 66524279136297) (lf 12214255668) (lf 66524279136297) (lf 66524279136297)) (lf 100949364644900102929465414) (lf 62129454227529)) (node (node (lf 55528357437477) (lf 3318163) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953559213) (lf 126458065109076) (lf 12953559213) (lf 12953559213)) (lf 53332287348761) (lf 62129722662957))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 132507057873101) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 3473761) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738356244527) (lf 119861129461846) (lf 35738356244527) (lf 35738356244527)) (lf 66526963769429)) (node (node (lf 1695919) (lf 16175194345) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 13422362629) (lf 58827831877675) (lf 58827831877675)) (lf 55530236715075) (lf 121510733455517)) (node (node (lf 31338296188951) (lf 3326211) (lf 31338296188951) (lf 31338296188951)) (node (lf 35737416622121) (lf 12214255633) (lf 35737416622121) (lf 35737416622121)) (lf 8560262142083443769540) (lf 15101272225)) (node (node (lf 14832607389) (lf 3375413) (lf 14832607389) (lf 14832607389)) (node (lf 31339638497305) (lf 14362001460) (lf 31339638497305) (lf 31339638497305)) (lf 13893198023) (lf 66528037642313))) (node (node (node (lf 1122437) (lf 62129856929895) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 3342701) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691405471) (lf 126458870415456) (lf 106115691405471) (lf 106115691405471)) (lf 119311441666201)) (node (node (lf 12013707411) (lf 8121032761) (lf 12013707411) (lf 12013707411)) (node (lf 1053937981860438178) (lf 16107044869) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670172895966150788) (lf 53332690001951)) (node (node (lf 119309428007061) (lf 3326221) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855301943827497320592) (lf 15301640209) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129206375243971) (lf 128108474425509)) (node (node (lf 10671579287) (lf 3277117) (lf 10671579287) (lf 10671579287)) (node (lf 136901614182553) (lf 125356540198966) (lf 136901614182553) (lf 136901614182553)) (lf 114912858317001) (lf 132506789388457))) (node (node (node (lf 79791760605864921497911300) (lf 110620845065368920025317422) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 3473785) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371806279240076607646) (lf 139653681234026) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 52233044189259)) (node (node (lf 954846693886673028) (lf 210015244501054) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12684992683) (lf 12482723847) (lf 12684992683) (lf 12684992683)) (lf 127007083520195) (lf 123710025162911)) (node (node (lf 10404224882845128286226) (lf 3473689) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1396149973103861798) (lf 105563317338136) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 6241787981) (lf 1612345848116068390)) (node (node (lf 87045020344130017658339344) (lf 3408201) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105016045559963) (lf 136351925076026) (lf 105016045559963) (lf 105016045559963)) (lf 120960776315028) (lf 61030211084331))) (node (node (node (lf 1679517) (lf 9372026984762366017710) (lf 1679517) (lf 1679517)) (node (lf 101716705222821) (lf 139269) (lf 101716705222821) (lf 101716705222821)) (lf 12953559225) (lf 999920078253801626)) (node (node (lf 100615582834835) (lf 2040049) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243495) (lf 15435874311) (lf 4228243495) (lf 4228243495)) (lf 99135164195684672269221896) (lf 53332690051105)) (node (node (lf 2214830107) (lf 3211559) (lf 2214830107) (lf 2214830107)) (node (lf 855785096552431766) (lf 109962437656616) (lf 855785096552431766) (lf 855785096552431766)) (lf 1695823) (lf 62129454243941)) (node (node (lf 15235063971) (lf 3473751) (lf 15235063971) (lf 15235063971)) (node (lf 35738222026781) (lf 123158724870216) (lf 35738222026781) (lf 35738222026781)) (lf 999917878962077846) (lf 129207851638955)))) (node (node (node (node (lf 1204359) (lf 130307900350637) (lf 1204359) (lf 1204359)) (node (lf 1026913085091496068) (lf 3424613) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356211743) (lf 128657222615126) (lf 35738356211743) (lf 35738356211743)) (lf 66526963769417)) (node (node (lf 270353) (lf 16175145137) (lf 270353) (lf 270353)) (node (lf 10994736874783114616866) (lf 14362001413) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111478853827) (lf 15101305045)) (node (node (lf 84628054252196339615170568) (lf 3482023) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 62125695672361) (lf 12885426193) (lf 62125695672361) (lf 62125695672361)) (lf 8560262142083443769480) (lf 15369789635)) (node (node (lf 2214846487) (lf 3359031) (lf 2214846487) (lf 2214846487)) (node (lf 66524816023593) (lf 15435874356) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 132506789404901))) (node (node (node (lf 73735) (lf 69826572574823) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 3375473) (lf 100616656707747) (lf 100616656707747)) (node (lf 105015911309487) (lf 139653010145376) (lf 105015911309487) (lf 105015911309487)) (lf 123709622493337)) (node (node (lf 801725406134829203) (lf 16712016057) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3288703019) (lf 17046683653) (lf 3288703019) (lf 3288703019)) (lf 56629748359235) (lf 69825364451415)) (node (node (lf 7969822190145161576596) (lf 3260687) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12282388643) (lf 15704342545) (lf 12282388643) (lf 12282388643)) (lf 129207314800843) (lf 130307766132901)) (node (node (lf 14966579351) (lf 3408193) (lf 14966579351) (lf 14966579351)) (node (lf 1116994424628641944) (lf 136351656640566) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 8855378520966094717072) (lf 136905372803273))) (node (node (node (lf 7379454313395251101828) (lf 132507192090799) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89462576903014139050622984) (lf 3219847) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356162593) (lf 1558297154291458122)) (node (node (lf 17044108140563) (lf 17114718431) (lf 17044108140563) (lf 17044108140563)) (node (lf 15906250925) (lf 13422362631) (lf 15906250925) (lf 15906250925)) (lf 118211393151171) (lf 140202699612367)) (node (node (lf 120407194837147) (lf 3195163) (lf 120407194837147) (lf 120407194837147)) (node (lf 1396149973036613654) (lf 119856968712216) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 100344827939109294114947140) (lf 128108608643271)) (node (node (lf 7084274890716363292816) (lf 3539273) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105015911276715) (lf 117660629778496) (lf 105015911276715) (lf 105015911276715)) (lf 1761367) (lf 1630363545496281130))) (node (node (node (lf 385041) (lf 9372022478413690945710) (lf 385041) (lf 385041)) (node (lf 101716705222793) (lf 10200743941) (lf 101716705222793) (lf 101716705222793)) (lf 4765294659) (lf 53332555817045)) (node (node (lf 118209782161559) (lf 1974465) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702695) (lf 16107044871) (lf 11879702695) (lf 11879702695)) (lf 99135754527527676485861384) (lf 53332555735073)) (node (node (lf 6241394717) (lf 3408169) (lf 6241394717) (lf 6241394717)) (node (lf 31339772813353) (lf 123156577386536) (lf 31339772813353) (lf 31339772813353)) (lf 7449747535) (lf 66528037642343)) (node (node (lf 12013887651) (lf 3391835) (lf 12013887651) (lf 12013887651)) (node (lf 35738221977629) (lf 131954818023496) (lf 35738221977629) (lf 35738221977629)) (lf 1777753) (lf 1062978719843958954)))) (node (node (node (node (lf 1597587) (lf 132507057823949) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 3457383) (lf 30239321546787) (lf 30239321546787)) (node (lf 69823216705591) (lf 123159932829786) (lf 69823216705591) (lf 69823216705591)) (lf 123709622509781)) (node (node (lf 1319057) (lf 991333) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 15033171973) (lf 102815948431523) (lf 102815948431523)) (lf 125908377182403) (lf 8265136760400524181660)) (node (node (lf 84122774184073) (lf 3178761) (lf 84122774184073) (lf 84122774184073)) (node (lf 91882494582086001678942224) (lf 14227767313) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 58829979639883) (lf 15504007331)) (node (node (lf 4228112411) (lf 3506487) (lf 4228112411) (lf 4228112411)) (node (lf 106115288719513) (lf 17046683700) (lf 106115288719513) (lf 106115288719513)) (lf 53331750412361) (lf 136905372803303))) (node (node (node (lf 1122439) (lf 69826572574767) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 3482023) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551866527) (lf 136354743648356) (lf 140200551866527) (lf 140200551866527)) (lf 136904298930377)) (node (node (lf 29139004497941) (lf 1941725) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094042157) (lf 10200743943) (lf 4094042157) (lf 4094042157)) (lf 47834057990211) (lf 69825364418639)) (node (node (lf 1269787) (lf 3227925) (lf 1269787) (lf 1269787)) (node (lf 837769598262853778) (lf 16643981329) (lf 837769598262853778) (lf 837769598262853778)) (lf 1053962173398221003) (lf 1062977070778040484)) (node (node (lf 53328528793629) (lf 3522881) (lf 53328528793629) (lf 53328528793629)) (node (lf 34638710399003) (lf 116560715481146) (lf 34638710399003) (lf 34638710399003)) (lf 1744981) (lf 9150666052579048063176))) (node (node (node (lf 237573) (lf 140203773485287) (lf 237573) (lf 237573)) (node (lf 89464347826477860678565896) (lf 3408255) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208975238779568160) (lf 1558297154224209946)) (node (node (lf 47830836387863) (lf 2089209) (lf 47830836387863) (lf 47830836387863)) (node (lf 8707709976289488486564) (lf 14362001415) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7896134315035445444742) (lf 9371954918371161194702)) (node (node (lf 102815008776339) (lf 3522847) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091735) (lf 128653061865496) (lf 105015777091735) (lf 105015777091735)) (lf 15906480331) (lf 127008828350631)) (node (node (lf 8265006124671490523280) (lf 3490125) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 855787295844221098) (lf 126456722931776) (lf 855787295844221098) (lf 855787295844221098)) (lf 1540279456911376406) (lf 131407546245323))) (node (node (node (lf 1302673) (lf 62129722695729) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123428) (lf 425989) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 53332555767837)) (node (node (lf 118209782210711) (lf 16711950529) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226795) (lf 17046683655) (lf 12819226795) (lf 12819226795)) (lf 110514274869385) (lf 12986944728738600452128)) (node (node (lf 10537361557) (lf 3522857) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558553) (lf 131952670539816) (lf 35737953558553) (lf 35737953558553)) (lf 6375989319) (lf 66527500754985)) (node (node (lf 29139809902627) (lf 3539291) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953559227) (lf 119860995244116) (lf 12953559227) (lf 12953559227)) (lf 48934106603545) (lf 62129722712141)))) (node (node (node (node (lf 73733) (lf 15906676941) (lf 73733) (lf 73733)) (node (lf 56628540153895) (lf 3391851) (lf 56628540153895) (lf 56628540153895)) (node (lf 96114251527134608588390430) (lf 131956025983066) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 123709622509769)) (node (node (lf 1812127763) (lf 827445) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 15435874309) (lf 129204361715875) (lf 129204361715875)) (lf 125908377247941) (lf 69825498701915)) (node (node (lf 119309428007063) (lf 3195149) (lf 119309428007063) (lf 119309428007063)) (node (lf 106114751783081) (lf 14630469649) (lf 106114751783081) (lf 106114751783081)) (lf 113813212455107) (lf 1876069)) (node (node (lf 10805829787) (lf 3440955) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297241) (lf 116560447045686) (lf 136901614297241) (lf 136901614297241)) (lf 62127843418185) (lf 136904835915945))) (node (node (node (lf 1122313) (lf 69826438324303) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 3375481) (lf 127005875364007) (lf 127005875364007)) (node (lf 9371810785588751548590) (lf 136354877866086) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 9150593986187843240088)) (node (node (lf 117108257235091) (lf 2089087) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315365933) (lf 425991) (lf 7315365933) (lf 7315365933)) (lf 98531217785703672605851654) (lf 123710025195727)) (node (node (lf 50031738724379) (lf 3277079) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608667668) (lf 92369177608216) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448843) (lf 1892455)) (node (node (lf 35736342732825) (lf 3342661) (lf 35736342732825) (lf 35736342732825)) (node (lf 1414163272302936090) (lf 125356808634426) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 119311307415701) (lf 9150666052579047833768))) (node (node (node (lf 1679505) (lf 140203773485231) (lf 1679505) (lf 1679505)) (node (lf 128104447402149) (lf 3539327) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421881) (lf 122610245001371)) (node (node (lf 47832447049751) (lf 17114800369) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228259887) (lf 15033171975) (lf 4228259887) (lf 4228259887)) (lf 8486466157489704943750) (lf 9371954918370892693662)) (node (node (lf 837756402579759250) (lf 3178789) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015642742935) (lf 11274715176) (lf 105015642742935) (lf 105015642742935)) (lf 14832738501) (lf 1044962122311188646)) (node (node (lf 1306066984232058915) (lf 3424597) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 855786745484361882) (lf 139650862661696) (lf 855786745484361882) (lf 855786745484361882)) (lf 122610110881943) (lf 130307900137643))) (node (node (node (lf 1433735) (lf 13577312605488510992432) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034107016) (lf 12482723845) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235375299) (lf 15101305051)) (node (node (lf 7896026205551422750854) (lf 3195139) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040583343) (lf 11274616849) (lf 16040583343) (lf 16040583343)) (lf 128107132035269) (lf 15101321433)) (node (node (lf 12684894365) (lf 3522861) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136281) (lf 12482723892) (lf 66524279136281) (lf 66524279136281)) (lf 14027448523) (lf 62129454227497)) (node (node (lf 55528894308389) (lf 3342687) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953559197) (lf 128657088397396) (lf 12953559197) (lf 12953559197)) (lf 66526426882121) (lf 13429720636300764741676))))) (node (node (node (node (node (lf 1204357) (lf 132507057873069) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 3490145) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356244511) (lf 123159664394326) (lf 35738356244511) (lf 35738356244511)) (lf 53332287332377)) (node (node (lf 927837191354318982) (lf 16175177961) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 13422862408) (lf 58827831894059) (lf 58827831894059)) (lf 55530505183301) (lf 14832853197)) (node (node (lf 48930482233367) (lf 3350935) (lf 48930482233367) (lf 48930482233367)) (node (lf 62125695688745) (lf 12215001142) (lf 62125695688745) (lf 62125695688745)) (lf 7969930299079227113608) (lf 8302034753247350751392)) (node (node (lf 8117414157133615939732) (lf 3391797) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279119913) (lf 14630469684) (lf 66524279119913) (lf 66524279119913)) (lf 14966972619) (lf 66528037642281))) (node (node (node (lf 1220741) (lf 69826572574827) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 3285391) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200686117051) (lf 128657893703776) (lf 140200686117051) (lf 140200686117051)) (lf 136903762043033)) (node (node (lf 10403111059) (lf 8120901689) (lf 10403111059) (lf 10403111059)) (node (lf 1053944578930204834) (lf 16107217008) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8412670172896167501956) (lf 69825498701903)) (node (node (lf 119309428007049) (lf 3162383) (lf 119309428007049) (lf 119309428007049)) (node (lf 8855301943827497287824) (lf 15302008932) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129207314784459) (lf 130307497681093)) (node (node (lf 12819095707) (lf 3309887) (lf 12819095707) (lf 12819095707)) (node (lf 864792845495894168) (lf 126456051843126) (lf 864792845495894168) (lf 864792845495894168)) (lf 123709085556937) (lf 136904835899593))) (node (node (node (lf 110512261243017) (lf 110621361574202983892762670) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 3506553) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 136355548954736) (lf 1581121) (lf 1581121)) (lf 52233044189211)) (node (node (lf 954848892909928580) (lf 1720444884026638398) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15906218155) (lf 12483354682) (lf 15906218155) (lf 15906218155)) (lf 118211393167559) (lf 122610245099727)) (node (node (lf 10404368998033204142098) (lf 3490073) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1396149973103861782) (lf 109961363914776) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 7315529805) (lf 13208364209916567142438)) (node (node (lf 106113677910169) (lf 3424585) (lf 106113677910169) (lf 106113677910169)) (node (lf 103916399648939) (lf 139650460008506) (lf 103916399648939) (lf 103916399648939)) (lf 118761551593620) (lf 59930564976683))) (node (node (node (lf 1679533) (lf 8855513644349823500462) (lf 1679533) (lf 1679533)) (node (lf 101716168319113) (lf 1187845) (lf 101716168319113) (lf 101716168319113)) (lf 12953559217) (lf 120960977551514)) (node (node (lf 118207768879251) (lf 2040033) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468967) (lf 15436144742) (lf 7449468967) (lf 7449468967)) (lf 99135754491495030974873608) (lf 53332690018385)) (node (node (lf 4093878299) (lf 3227943) (lf 4093878299) (lf 4093878299)) (node (lf 855784546461073558) (lf 116559507521576) (lf 855784546461073558) (lf 855784546461073558)) (lf 5436465227) (lf 66527500755045)) (node (node (lf 11476983971) (lf 3490135) (lf 11476983971) (lf 11476983971)) (node (lf 33539064504365) (lf 125357748158536) (lf 33539064504365) (lf 33539064504365)) (lf 122060287959190) (lf 1071986469458690250)))) (node (node (node (node (lf 1335431) (lf 15906726093) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 3359079) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 69823350956087) (lf 131955757547606) (lf 69823350956087) (lf 69823350956087)) (lf 53332287234073)) (node (node (lf 401425) (lf 8892402629997261095088) (lf 401425) (lf 401425)) (node (lf 96218878664867) (lf 14362386518) (lf 96218878664867) (lf 96218878664867)) (lf 125907571876035) (lf 123709890928797)) (node (node (lf 84628054252200188107210760) (lf 3514795) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 62126769446957) (lf 12886089792) (lf 62126769446957) (lf 62126769446957)) (lf 8560262142083443753096) (lf 15369789603)) (node (node (lf 4228128799) (lf 3408183) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023577) (lf 15704342580) (lf 66524816023577) (lf 66524816023577)) (lf 16040845519) (lf 136904835916005))) (node (node (node (lf 188423) (lf 62129856897103) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 3408241) (lf 127004935774371) (lf 127004935774371)) (node (lf 105015911309471) (lf 126459138850916) (lf 105015911309471) (lf 105015911309471)) (lf 136903762026697)) (node (node (lf 1220629) (lf 16711884985) (lf 1220629) (lf 1220629)) (node (lf 3020251173) (lf 17046741118) (lf 3020251173) (lf 3020251173)) (lf 47834058006599) (lf 52232909938719)) (node (node (lf 7969822186296669536392) (lf 3293455) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12282388627) (lf 15704662122) (lf 12282388627) (lf 12282388627)) (lf 129207314768067) (lf 128108474179749)) (node (node (lf 14966841503) (lf 3440961) (lf 14966841503) (lf 14966841503)) (node (lf 1116998273120665752) (lf 139650191573046) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 8855446076609906966672) (lf 136905372803241))) (node (node (node (lf 237585) (lf 140203907735783) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582308) (lf 3416479) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738222010417) (lf 1558297154291458074)) (node (node (lf 30238247673875) (lf 17114718399) (lf 30238247673875) (lf 30238247673875)) (node (lf 12684992677) (lf 13422878792) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 140202699612319)) (node (node (lf 102814874558611) (lf 3391773) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107957927) (lf 123155503644696) (lf 101717107957927) (lf 101717107957927)) (lf 14027432139) (lf 128108608643239)) (node (node (lf 8264866511433774596240) (lf 3162443) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 105015911276699) (lf 119859653066816) (lf 105015911276699) (lf 105015911276699)) (lf 1540282755513507910) (lf 13355938164705535279146))) (node (node (node (lf 647185) (lf 1974385) (lf 647185) (lf 647185)) (node (lf 128105521225897) (lf 10201636888) (lf 128105521225897) (lf 128105521225897)) (lf 5033746499) (lf 53332555817037)) (node (node (lf 100615985488019) (lf 1843393) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819243183) (lf 16107233392) (lf 12819243183) (lf 12819243183)) (lf 114912455614661) (lf 53332287299617)) (node (node (lf 4093878293) (lf 3424553) (lf 4093878293) (lf 4093878293)) (node (lf 31339772813337) (lf 125355600674856) (lf 31339772813337) (lf 31339772813337)) (lf 5302214727) (lf 62129454243913)) (node (node (lf 15235113123) (lf 3440987) (lf 15235113123) (lf 15235113123)) (node (lf 11658617006051033448476) (lf 136352864600136) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 53332287348821) (lf 1071985919098699946)))) (node (node (node (node (lf 1597603) (lf 132507057823917) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 3506535) (lf 56627600613411) (lf 56627600613411)) (node (lf 69823216705583) (lf 125358956118106) (lf 69823216705583) (lf 69823216705583)) (lf 119311441764553)) (node (node (lf 1450129) (lf 991317) (lf 1450129) (lf 1450129)) (node (lf 129204227498147) (lf 15033475168) (lf 129204227498147) (lf 129204227498147)) (lf 117111747322053) (lf 1826911)) (node (node (lf 101715094462613) (lf 3211529) (lf 101715094462613) (lf 101715094462613)) (node (lf 91882494649641645356941328) (lf 14228267092) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 58829979607107) (lf 15772442819)) (node (node (lf 4228112407) (lf 3522871) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184567) (lf 102266795671606) (lf 136902151184567) (lf 136902151184567)) (lf 62127843434569) (lf 132506789404873))) (node (node (node (lf 1237127) (lf 69826438324327) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 3506545) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200551833775) (lf 139653278580836) (lf 140200551833775) (lf 140200551833775)) (lf 123709622395033)) (node (node (lf 46732801155093) (lf 1941693) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315267629) (lf 10201653272) (lf 7315267629) (lf 7315267629)) (lf 56630151012419) (lf 69825364418591)) (node (node (lf 17044376608787) (lf 3162391) (lf 17044376608787) (lf 17044376608787)) (node (lf 33538930286613) (lf 16644186232) (lf 33538930286613) (lf 33538930286613)) (lf 1053962173263995074) (lf 1044961022799544484)) (node (node (lf 35736342749209) (lf 3547567) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638576050203) (lf 117660227125306) (lf 34638576050203) (lf 34638576050203)) (lf 12544200349672429617172) (lf 9150666052579048063144))) (node (node (node (lf 9887797121271134814212) (lf 131407411994831) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824421) (lf 3441023) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238779502624) (lf 122610379350219)) (node (node (lf 47832447000599) (lf 2089201) (lf 47832447000599) (lf 47832447000599)) (node (lf 1433647) (lf 14362402902) (lf 1433647) (lf 1433647)) (lf 8486430125394151096454) (lf 8265145767599913156766)) (node (node (lf 120407194820755) (lf 3211553) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107859607) (lf 131951596797976) (lf 101717107859607) (lf 101717107859607)) (lf 14027432133) (lf 131407143297191)) (node (node (lf 1335331) (lf 3490127) (lf 1335331) (lf 1335331)) (node (lf 855787295844221082) (lf 128655746220096) (lf 855787295844221082) (lf 855787295844221082)) (lf 12617996333166656798742) (lf 131407546245291))) (node (node (node (lf 1433745) (lf 62129722499121) (lf 1433745) (lf 1433745)) (node (lf 8560081976655523119240) (lf 1089588) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235326147) (lf 12839352759550854397980)) (node (node (lf 6715326495144419672198) (lf 1144050660901912768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040452267) (lf 17046757502) (lf 16040452267) (lf 16040452267)) (lf 128107668906183) (lf 12986944728738332016672)) (node (node (lf 12684861595) (lf 3195179) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023607) (lf 136350717116456) (lf 66524816023607) (lf 66524816023607)) (lf 7449731143) (lf 57731273269289)) (node (node (lf 55528088969251) (lf 3178845) (lf 55528088969251) (lf 55528088969251)) (node (lf 12685107373) (lf 123159530176596) (lf 12685107373) (lf 12685107373)) (lf 53332287348809) (lf 62129722712109)))) (node (node (node (node (lf 172037) (lf 15906676909) (lf 172037) (lf 172037)) (node (lf 56628003266595) (lf 3457387) (lf 56628003266595) (lf 56628003266595)) (node (lf 96114251522628260181950494) (lf 136354072559706) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 136904298930391)) (node (node (lf 1234000593027235859) (lf 696373) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 129205167055019) (lf 15436128358) (lf 129205167055019) (lf 129205167055019)) (lf 7822338331541218279556) (lf 53332690034719)) (node (node (lf 88520954912905) (lf 3244301) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030849705) (lf 14630920282) (lf 132503030849705) (lf 132503030849705)) (lf 120410416455883) (lf 59930162274341)) (node (node (lf 10805829783) (lf 3473723) (lf 10805829783) (lf 10805829783)) (node (lf 106115288604825) (lf 117659958689846) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192781) (lf 128108608430249))) (node (node (node (lf 40134926082057) (lf 69826438324271) (lf 40134926082057) (lf 40134926082057)) (node (lf 6715398561535624495238) (lf 3408249) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9371810785588751548574) (lf 139653412798566) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 9150593986187843141784)) (node (node (lf 117108525670547) (lf 69826438225983) (lf 117108525670547) (lf 117108525670547)) (node (lf 90673421238059478307651620) (lf 1105972) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 98531217821735768159698950) (lf 140202833862875)) (node (node (lf 32437673615379) (lf 3375385) (lf 32437673615379) (lf 32437673615379)) (node (lf 1499191) (lf 10200973336) (lf 1499191) (lf 1499191)) (lf 6241755211) (lf 61029808136231)) (node (node (lf 53328528777241) (lf 3227975) (lf 53328528777241) (lf 53328528777241)) (node (lf 1414164371814563866) (lf 126456320278586) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 121510330671253) (lf 9150666052578913616040))) (node (node (node (lf 1417349) (lf 140203773452495) (lf 1417349) (lf 1417349)) (node (lf 128104984289447) (lf 57349) (lf 128104984289447) (lf 128104984289447)) (lf 12953575613) (lf 122060556427466)) (node (node (lf 84022336846697872777953286) (lf 17114800353) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449485359) (lf 15033491552) (lf 7449485359) (lf 7449485359)) (lf 1646665) (lf 9371950412022486253726)) (node (node (lf 981871590655615122) (lf 3227941) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855785096552530086) (lf 100066832859176) (lf 855785096552530086) (lf 855785096552530086)) (lf 15906480325) (lf 1071984270166769830)) (node (node (lf 11208532131) (lf 3359063) (lf 11208532131) (lf 11208532131)) (node (lf 1548349) (lf 116561655005256) (lf 1548349) (lf 1548349)) (lf 119311441649815) (lf 131407411962059))) (node (node (node (lf 1695879) (lf 13577312605488510795824) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 12483338298) (lf 1400875) (lf 1400875)) (lf 1017924579749298371) (lf 123709890977949)) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651750) (lf 11275477032) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668906181) (lf 15101321425)) (node (node (lf 14832378013) (lf 3178801) (lf 14832378013) (lf 14832378013)) (node (lf 35737953542185) (lf 12885426228) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 66527500738633)) (node (node (lf 88255274378863047984037892) (lf 3375457) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 864795044787617948) (lf 131955623329876) (lf 864795044787617948) (lf 864795044787617948)) (lf 48934106505241) (lf 13429734148748914294828))))))
set_option maxRecDepth 524288 in
private def p2175963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34fe416874080ab33b469f80549aeb20b43b287429ae712cc2e74055803e0074088893f1286244c4858a51135e0152677c4211a69334611a875a930f0cac21883d680ab015454088f511c22a54556894d8d46231202ac45900aa24a646a8aac80ab0154532800114be231446186b50d5a0b7c49449398c0217ec6878aa8868733441a148ff89961d621a1c0550326000452f8343067e038449c88ff129a05146988aa9130e0ed453a8cef19f20e046764d719182349668189fe99f3008400f801d02220cf46b3894099df000402a819314be0d0c19f80e1127223fc4a6898701962aa40a38643151a33e46928a80930f2aa402a81930002297c1a1833f01c224e447f894d028a34c44c38cee9adf0be40434d6d8df235ae4858a0299df33bc6a5c8e9150234fe1c08a7499df007c00e811119de25024c3caa900aa064c0008a5f06860cfc070893911fe25340a38643028a24ec481892b151a34c40658109130e33e61cb88f511c2350c69d8a851512333c2618cc70b1633e436d842b06c1261e5548d4b130e2ab267acd671359261e5408cf514ca297c4c289871226242452889ad1186231422c86b105be01ca1a1c3431a7d35a62b688c084a3008400e87630f6609426b3ca4f130d359635d85e69ab7206c0344d4f999e132c54e821d14e2353c1d088b2928f28244a34d3b8c16181c69d4d438c1e184c69dcd3b15290d0e0658d430686356c692cd251ac7352c5564d61999227fa6adca791ab62a326afc49b0e6d33ae307860719d5357641b87489ab70dd467d8aa91a96239c5568a950c0e2a246638697118a356652b890b13220d126abc4970b81354e4c68d4d94a626aa1a1ca8d1a8629e469880cb0686354c6a64d4f9996353a6aac90b1481354e54681351aa5252e525894a9aa729e41ba844714c2006c6a58aad19f62aa44738a950c1e181c5428a89199e331c2618697035e231421f844314a2323c17a891307b626ac1ef84549aa3290452189ae9a9f2a743d9821d14e1353609a8cfb1552352c556837514c2006c4738a950c1e181c5428a89199e331c2618697118a294448989ab14ea11541f083df14fa323c1eb4cfb8bda182c308861315122a54542868d0b82126c67d4d4b91b2235454a86111551350e53c83751a62007c00e8d430221352646285791185350e4a3890f148e250c48589af127e244c52881931a85351620783449a873514556840f1186116416f8d42925301cc0a389291a8f29344a64d4591aa34526a1c05514ca000452f88c5118615e4039892911fe25340a3869d152a239c4758aa9154a21cc4544d319a6234fa6a0c32b07ea0f5a69fca8119a223a45544d3d8a5e199a69dc8f5155134e641988c09a6f0e6c1268a709a6b0cac1b0425184a229c2699ca45142a1d0a698c1c3152a33444738aa89a5f12740344d2d921a25c2695c6bb0cc534a640f80689a4f23cc4608833154934960c980550002297c204840f028a03844a68a4d127133be53a8909130e33ba691cd03130934863d48cd29a3f18644594caf995e294268ec8f1118620b45524d1b8d3a231268cc6970bcd345e411875a9a2b33445544d138cf2198a688c3fb00d1343e4738a949a1b12542e04d0b89361a342e04d09895217aa683c82d1152230c682ca3d1a07294c5284d019482290c5184cff8d9217aa67ec4b10e8133ee44a8a9899f3298400d8cf7865e0cb400c400394ca000c52f8073045224ac4b3ca3b12cd33d66778a749333244c4cc4cf1865633c41b34cf394ce29841cb8365085610a40434cf194ce2984217842d010d33be010801f067a0f84676c8e9150133ae5448ce9950a339e2658cce99cb12a46674ce38936143a670c9731397243c4e54cdf93c6290c52b4cdd91e22a5266dc4cb0eb926fe51d89be99b320dc4614cd78d5612ec2e74cd58b9e12a43ae870919a7227454c4cd1913229d2667c6170bd133363c8875c9997132c31185e89993294c5074cc78c32179a662c7370e6a157c40b806899871cdc39a855f093d32e62c68cb8998321842c68086997f0a843f74cbd8fe61f3265dc22f0f3a1d7250dca53143532e617e8086996f15541638068996b20946124cb3849e32c65078caf94a625aa656c3c90cc532ae14883d899531c3c4494ca781ba036c6364ca59326285651a8a14994707cc39c4ca1886a1b4c4694c9f87ae06bc3314c9d82b6198a64dc0d7068d326610e8344992f1c444494c958e721ccc3d4820a99271a1c0344c9187f231ea647c33106660062646c7e90fde0b4c2aa8068991724a4644c057123b23fc48e4c87904a1d0a47cc8f90009321638b852f0fd9320e002805711f2292c48d4c81947a31fe529898c98fb283c3a04c7b9022203c0344c798a5a31de366865e98eb22446314c73882a230a638c4cb0bc513062608c6f8a5211fa636c221044631ae002807311fa29344944c69925201ca633c47708ea1f9a632c0ed0bd1318e11a875c98c31ce445a85c898bf22d43994c5d971a1db45c84c5b87062e6262cc38d16bd313e2f68c4f0b82126c62bcc57180e18345f04c578bf217f45f24c5598a62e641c18b7a98a70dc41bb8b7e98a3314461a8c3d0eca311a628cc51185e1db46194c518ece1de461d4c4f989e31445f985f917ed314630285f3180d313e6008c110bde30aa626c027014605d40ae807500d1) (q (ReplayFast.packedGroup 6 0x37e64748b0e9bef02640498df589961e6c311850c9be7188c4594df1913e2c0a6f7c6071bdb070c3794deb843a1d0a6f4c6031bcf16843784de5881e35646794de394ae264652189909bc3295c6efca4314253776416882716562cbc6edc7110fcd376607681309baf236c587490f9b4e243c51b4dd593ce28244ca4dd38026005438d4d6b9ad629026e8c1fd0679373e18882529b9b299451e4dcb81ae174a6e4c31110f9371e1cd8d7a9b8b209c4604dc38d06197a6e0c3c902b936fe1cd83629b7b0f7c45d4dbb91aa2cda6dcc23b0ec136d602e80591b6936de0e180549b6b16ec34a4db38a6619a26d8c4091a3526d652e8455122324444da4daf896636b641b87409b571a8c4604da98b4221ea6d3c5a11105369641b87429b47225459b4485890a12ac2744da18d2e197a6cfc0d71b3b100c1a34d9b8cd612042e44d99843a1d12640cc81068d365e44d8b16931b2634529893e9b2b06f405a810a91fb293447e4d938382322e64580729b23000c2714d8f896616846c6c87b145a31f65298c7c94e320dc5384d8b8376103422c4d8983861bda6c3c3e108a9361610987429453235c599491b9236015a47dc6970d3a197c58f48f991f623e2422c073108a24bc4fd8a289b070a14144864f0c9a04f40a185170a26320a6c0c409118d273e52589ce9aff11d42a884a49afb02a407b4d7b846a09ea688c3fd1a2135e62ad85570e6535a611c875a9a1f134c6874d638aba127a6adc55d094934d669a8d4f16ca1df45f34d4f8f121dec5b74d4b97e21e0c61b4d359a6a30ca6a1c7090e6d34ee1c2803f022134de6098619180534d65f6878316e9324e3448c929a4f13243ac4d218c3617a268ec5bf0a1d34561168362939328d44e44d0f90a21d62684c7f10e6533ee24a8c5f98be172266ac213068929e620a894c94e3103c46149138e221d62377c21306c5093648989df0b9d006e00d8aa9049a29d444e8a990f5223a4538837f150109361b4800114da22cc3198a89113e29d200dcaa914ea0004536889f113a2a2454c863311ca235447388e9154a2ab454a8a8100362a34351824d0dde22ca530c733116a1702377c7a70f521e3c5428a71153a17dc2598a5f0b9e29944b5424d8d46008400e839d074a22b453c8a7119f2103c1888a5114ae244c485896b135628b44f1825514be093422c8789153a084c542870919aa1d6c24d86ef10461ccc483c7f110fd006e540800114da18cc0658a6714c2006c663890711661e9c3d4804d026204bc0bd81a303a1241e0658cc70d2e00045368021003a0e741d28a7914e233cc1888a51122625ac12a8a5f0f12241a67cc6a319e7103c4624cf1896633b6351894d19d3337c2e74cdd9486278a532ca5313bd297e010801d0ee227f6188825492e306cc098493b8eda24c6259874092531c2c449400180023452486c56b1ad1241e6748a9c8047008c00e878519b9240e4fe844980e6241c49840019a96000202ac5a10ded000e5078a531385000600080d701aa01540658d0f14f2000c457844919da007400f8111127e244c528890306c229d41958cf907c229f2481c401129a24a2001c0030893070c676425191221fa2001c01d003e04444a2890d12e2250c4858a03127e244c5288a7908922a0447088f3072e2ab455288b319de1a8c53e88c50dee230469384170b4220b400182511509112600e801f0222251448689711286242c501893f1226294453c802114ea33e41f08a7d11ca23541958aa5155a1a8c46286f71182100420884490b3220b41b080031a6d13960ad86688003352c00040e188e6135a000c0cb09ca00044578ced080223545568409081e29f469a8a78800333b449484e5032e100454680cb14ca000452f8409081e104453e8a7901c20cac1b0893b06ce29d41cd8903042629c44958d1d00e6244c68c8a5119d62a742f487558eaa224a675c841118113962728cec95231a5c2f544e5951a01540658023003e0074548861f0c462a5454281c30222250c4a2890b121a280c4e488e5154a168437b84e50d2e3422548ca91125133762d084ec95232a3402a80cb1a1e007c00e81c30222356c49f4939922629444624055927201524bac15b07b9042640a806880ab0154084496f922225d2084ccfb1551015654681090196015454085ed11ea23844798d431a762a545568aa5150a2a246758ccf098e331c54e84a90d2e20b44608a5114ae244c485896b142625bc53c8d4f0e8e09443b888b3074229c24b7c39719e622cc10982509213290c4b74055952229e45468109020e0154065800114be24240cb80e11276240c4958d63080229d42f68a6514be1044204807314fa15941958cf106c2084c1cd8a711a3a244c5288d19118221044198a9d154a33ac66e4d1d8042007c00e896b130a0934224833c9213358c53a8d2114e2242454e8ceb1a1d242653a8d1d12122a52690c5ed073634844594d5b9226294468c88c495232a3402a80cb1522103c6b14a919ac629d468789098bda183c3038a851512331c34b88c514aa24244f6889d1532126c2e0866b0d06193c5484d1d9a3a23c45288aa512260c444d584589a631a9c464405580aa34521dac49b0e650d0e40c8d5a80ab34c41a1893901ae29e402a8a7519da100409a838119f20f7c1da8a7d1aef0cac1eb4055832634c41a1893900a9) (ReplayFast.packedGroup 6 0x1e8439d4e73913e22745fc4e718c321712737caf3010d39b60d585ea9cd70054734c01714a1249e52589269ccf11d42994e65983e18bc5f14e63804e00ac2e44e6188620d9a72fc3111105338e3178ce293bb290c4ee4e5d8656224a506ca431419396e581844b0d06396644f8b169287290c4a14e1d9c3a29624e3ca43138d392e30b8c70932f26dc4cb4e1d942a1d02705c015014e36ca6fbc7e507b9368e055815c9b2f20247174cf794d62acc67b4d77873e11a2647c0a707ad112e6478b271b2e323c593844b1b4534762e78741161728544f24a51866a224a4f1ce451361112e3468b23191e2c9c2258b1f1c320164535805d117222d446a88e511d22cec5998b0f0d3a278c58d8cc71c9639642f184a9140e2cac6fb84d10942171c05081170185281e3b28d3f1bc223124f1ce5b0d1a2c8c58f88d516761a744748b0f11ca2ccc45c844b01320254049866b140e2c2c52b8a5514a2290c5278a5313c627b44d5864f026a35dc6f38b131c1612a42ec85cf019617ec57d8131025622b468e4e0b8132025404985070a1a16fc3d98aff0622116445681331c15379e2fb8de69bbb208c6ee4b0b963e1a744a68cf9118210245838b0b06563872503c69d140d396e3468b23163e235459d869d11d22c3c4728b33116a22e46478b270896386433583691cb22c6c72d8e5d162617dc2d086f1140f28045038a4f141227b452d864f129a04d46bb4e5d86d2026404a80930a0e14342df87b302662bfc1c58afa9cb72c9c2548e5b16561d94416890b1a7d396e1b488b30f3a2bfc1bf8b029cb3392c2f188b30ec612a458f869d00f201744628a5714b2290c51a8a13146634fc5958df709a21d443a6879d162614c43f38aff165e0c443f98da69caf35544544e55845e1d6a729c8230fcd39463c7875a9c9f184c4544ce38f4e338a726c725112535de200840f081235da6e6cdcd1151323e6478e309c97100403a8059081e10245838b0b06560f5c0af80a70bcd38de4138e251b89338e04c809319c537e625485ce991f323c58f88e5166638dc5978df90ec61e9c3c787a916262cac57f882511ce2c8c2d088d511d22cec587869d11820c44724ca591c8f2204722ca35146537e66478e37165e2394599844b163e386402d805914d6017433588b311aa22d44738b3b16461a5434e8df91c8a1c243ad8735112609640f4820a9c8b126c5598079165603842f18dc51c8a2c6a6fcc8e7164623544728099012629ac55980790e66143c384870d0e1e2c4c2e384d70032178c05e8b1b15f617dc6fc4e4594ae120424d8a431626271c721c76f1c8317dc71fc4b31c7316842714e3780b629ac03c805d10121c2c3f38531002e11d464a4c8f80ee016c02c8a6b156601e402e87011c72384459b88b51c7e2354435878f0e661cd471b88e70d2a125429888930fda323c1514e3f80ee01e471ec8d510d138e603b80790e161c244334e3780f2017400b81e10a621fb2702c7a307691c064728e3088971c042254dff8812230a6fec82d096636d667488c09483035c1ba8dcb081e37541a34a298f261cca49ec347194e0d12495c92b00e524363c68732889717b458f80950126016402e866b16461a546da890d1bfa04a430d86310c660da458d8b13166e1a642258b3b145222a45208a43140638da225c633166e186c58d86990c622c4c07f85ed0cd6112c49e8b330f0a35ac70a493d8cd617b434c8dff129a065c46082e910462ac40448e050ec622a451f8a3d149e294c4f689df0c9a193c2e7856f013a01cc4968a2711da24f45878cf301bd37fe52b8a511486294c4f18a4113fe173c45484e10de137f659185ed0cd62bec7088b370c5e18645898b1b11aa23946fccb3b0d3201dc02d8a6b15662ccc2d086f1140628045038a43149e28244f189ed14b6372c2e7864d1182371458384b30a22208c5978b2b0e2237fc44987ef191e37f26b6c78b115124360658d6d167637e4225c69d0bda2ac4044866b01fe186c318863316362c4c59b85d313c2277c4f38a4f14a628244f689ff147a296c3278e150de61bc44a688c1166605940c5890d10460ba470280730ec624b44548a27089625640e24df99ada2cec34e80cb0bda19ac57d8e391636174c4ef8a5313fe384459b86f3038637e271cc6191c61375e69286f29adb17b43358e390c2e186c30c8b1315f62cdc6eb8a2911ae236c4548b33161e29042d081c31ad938ee50186f89c1f070c3798d6b9ad622a26ebce0f1bad28a63c28a289c732c6c34c88db161e2c6c06585ed0ba6277c52989ff0bda235c37886f31666070c2d08afb0c622c4a71bce15145138d65048a069c6700540ad8db29c63384459b4e2f8a5e32141e986689c5b1ccc3a8847e9c57070c6e586f31c5329944ff4e2780ea2acc08b80a101ed389643d8e2394a238865298a2c9c3f21ac3f34e199b76386270ecdc5105a2cbc64b8b2a9c370e740984e199bf601e403a86830d1a1b6a70bc8250e8138562d0860d0de1384e09a864e9b7738446dd490f921e281a708c8991605383e04a809306d20ddc1c78b0715f603b430d81309c1b03b46904e0b83862bea704cdd31125381e3f083dc9aef2c2c6bb8b069c0b026404b88b5111d380e41188c09217284c4858e0194ae23026ffc07700b6005c38b87ef11260cac1514dfd865a0a8a6fdcdf1162d))) (q (q (ReplayFast.packedGroup 6 0x2d7c1ba8b3c9dd70e2c1b98b409d7b03042e24c4d8e16125429785c90fce29fc333880b189935065a680d717412bbe5778c070c022d3a69fc01703da14c43f74d078e2e1c6400c4af78b8e060c2e04acb9c321a045654af381e60d82577c5f90c222d2a575cc2b182217ec5ac4ae797122e142fc8b9295c70cd401b803906c92b7e032815c95b700ec01c876094d707845354ad7967e0e745bd4ad38eca2dc2567cba5073a2d42565c6570d0a29fc0344ac78a5e149c32b84a10b812b0e3178abf8f3622ca55dc40306e6114a55bcb9b065a0cbc4ec4ab38a5e11fa54fc62f15271e9c4594a7f8fce0b1c3f74a7383860e2c22d4a6b8586082a529c40306e608741a28a4f9aa6114a526c76d1a0d292e3b28d3e80332a9c00c4a35951e28d2513ca8b144d28265418a0893f729ec4fd49f3952e27ca4f6caab13d927ae55789ea93cf2a8c4f349d9950e27624ebca7713ad275653789d493a32a7c4e849b9953626e24dbca73136d26a653f89a893472a4c4d14a43884235024cdca6b133500d60128034947700a475e408785d63baa026c0250099012601280488097009402540438116010a020c08b008101160458044808700b40214041805a0102022c02d008900460088086801f003c043400d801a021a00ccaef003128d656b8018944f2b4c00c4a09959600624fdcac3003127ce56f801893db2bcc00c49eb95ee00624f3caeb00312766567801893af2afc00c49d5956e00624e8cae7003126e65718018936f2aec00c49a9958e00624d1cadb0031266e559801880fb01f400c407b80f6006201dc03b003100e601c8018806b00d400c407f80fe006201bc0370031015e4d48056800b26a40024979935225e2039c9fb00e524865138920920b289c4824901947624024afca3b12bd24d651d8934923328ec48c497d949a27424bbca4d12ed258e5258962926f292c49b4471948611c204fca43013d05c6527817092f7293c4f6495b949e266a4aaca5313d50afe4db82be833726dc0cd4925936e24924a9c9b7134525264db894892672824499454d941215324a8ca0913e5253e50489e683bb28d40ee457b93b215ea499c9d70af515364ea854c88e326e423842bf92fa0afa497c97b057d07764ad81dc833725540cd492d92a6066a0b8c94f02e124964a88170813f24cc04f4073925e01ca490c92d00e5015e4928056923f247c02b49059242015a002c905000924064808004997f1c6465f4e2d8e2638b2653c02f194d31b60188c6c9de302ac7044c4f9142313a769c70b1da536561c08d949277209449d4e8d865a3a32758c3a51d61008e3068022998300ec6604315811e0c5218bc08f062d071604681c48173007c05c4313811e0c4a100c021040107fe01081fe81bf00bc06f42278062089a112c031044908a60188228897f00cc25f44bd806612f265dc7151975010e00e80428083007402045a38122168a022c01d00893bbe3d38df29d7b0b0c75e4eeb812e3baa070c03b01c1358e0158d629ab700ac6ad4d7d806e35f22d8c0990b61137601d84dc89ab00ec26a44d98076136226dc03b09b5135e01d84d6894700ac251404d806a01322d9c0990b6516ae04c85aa8b5f02642d745ad813216b2061c0270185031601380c4818f009c0634327812e0c9a194c0970651073604a81cc83a702540e94049806a01220eac09503a9012e01a804a997300ec65c40f7806e03da07cc03701f103ee01b80fa847f00e411f40fd806e03f224fc02b093d032601380c8864b025c1924211805208420e8c09503a1090e01c8242848b00e4122424180720902252c02b0949128601584a0894f00ac253420f8052083a106c0290419082e014820a839f02540e74ebf804e3afa733c5511ccd35fe0158d7e9ddb1ea44594eeb85820c92774c32b1d2d3b9e0e1838108a93b96296865e9dc7134c3b04ee19c46230a76fc52d0fcd3b76296871110ae1f9a76dc4730eb93b6669286f6943f28d450f4ed7808e04ca76ac21309521d724c4ca43131128765278a1c9da7202c3f385510e65201e0d483d6900b201440380689da31fc443e4ecf85320f52493c92700e53b362c986f6891713ac276846d09153b2e17482e706893b2635488c49247015c4fd89229d8f1ab42e74a33946628d45024ec581ae0dbc1a48dd50bad23f647e8004923b0c4c02b891d1301094612883d49d870b7416d83449d831fcc5fe4ebf814605d40634ebd83c2083a75dc4a90a193ae60f481e707a93ade15283d49d6b12a43ac4eb39c4621f2758c0470c7604c2757c66b0de53ab666f8dca9d5708843a14ea9906e2302753c3011d4b084c13d4c8f8666323a751c6c911a5073e0ce8173039d388643d8a0f9c42283a750c7b31be53a7e3d988b29d3b14ac23f4e9b89321cca646c3dd07aa05dc6464e9980e6249c48a4109902e042274bc23506bd3a563be8dc89d2710541dd4e9198e6230c747c40917313a3611d83669a9b01940318820887f06ac0d78cc6887b10fc040843c93bf0dd40e18dcb08aa35344ef4e259c4a31ca745c0d70bfe1752744ce1d1185284e5098a4314ae230a743c10d0216070c5b6803f17c93a16349869100d1099e13482670a1d3a0e032806707fd3a060d784409987330c73fc02b0e6d39f61b98e7b88060d1273cc2050e6935be01c8d6e9cef009c01585c69ceb) (ReplayFast.packedGroup 6 0x4082854c409214a3d9446250a7870e0dfc5ed50a587c23e02851c61d1a15428631486791ff1427e3ca88b29f2f183c7cb5029865a40a284ec66b1b79426e1c581c308b1426620a8a4ca12f085c3a150478e2220243c890470fd1425623a90938aa21282848d0270b9140562049014a0271e44809508f8c5e41ca846c4b309c5422e48c891ea113116c843c911141541be83784e2a10b167c2a4887a9fa307cc7e844ab8956173a841c49b2103185c2e0507f8e121ef283ec61b0b8941ee34185c4a0f31a0c7fc50778c762a4a83ac5510ccd387639a87390f4e127a675c8410962387467550738936171a793c0911e4d41c62eb906f94ca270a836c78f116541ae097813102f6074255fc63b157d386e07686271c3541a6197832d141131c63118c70a0cf032c4b8506592aa27fa831c4091ebf0f847af50619046209c3ad871117ad417e6fc875ca0bb1024462505b8afe16ba82cc5a11f75415e7848666a0ab18bc7fc50539ce241468138662a09f1614299495992b2197a826c8010e65412e39c904994d61fb2823ca6b0e6941161978892883310641dd50438f1a1c244098734a06319c48185041881240fe1f08ee6a07b162c36d503b8bee40e62d08de702da1bda81bc809188516762ce87f510f540d619690338e32224a818c13d0c9d40be01f84e8a05b409c33349598352199a490c1c5124225622a2c6f70a8a1bca815c23d0ec140a611b835ea04f05d405180c2a04b05d42e4502392b626b27cbc03f09d63e5c2764f4b806600b47a58acca0431e4447f501f901222ea7d1cfa318d140764048738a03701042754f4f906a3d3a80cc6311ff11e063b187810eea1e2c5c58b8d20262e0280bc54f0b5540560e1845496072c0c0068011001e275a809c709076940464e484e2a01f003c4f65003975a400c5ac500d92b60eea802c61b2009402e41b8c3ca013255c63481c5200f165437b500581da0d846908365065a0cbc2e084730071400e34b86a31f1e3042800c6190c662d2a7ffc01f003a00040864ffd973a2d247fa8bf29ff7126c39d4ff9893617027fbc09d0ba53fd63138f8c9fe71ad46748cea9fe32e444168b8c9fdf2e3c4138b909fdb1c2439a4feb83862cfa7f4c4a909c53f9e10e8b7a8f2f1e5c47f4fe58d46174a7f1cc29104e309a7f0c70b0e693f7e3848f5509a2330a6accd5911853f760f382a29fb7263c52a8347118a032c68c4fd997ba100c5d74fd78c4a132c2f44fd58476134c7e04fd38116023c12a4fd189021ce27e7c82d17a93f3654d880910262a8c4138aa69f9730cc4138c309f932f5c4138bd89f8f188c2874fc58e320a5c3f44fc387c206ec22a4fc18022003401c4fbf8f9a15043e94fbd8e16203439c4fbb807e13b27dcc7090f1a1cd27dbc4d10c7d3ed63fc859f10f53ece02b89f90ced3ec62c38e669f5f3e9c1dd4fad859e082a7d5c8490eb13ea64138c729f4f254c52e4fa5984a20b46144fa38cea19cc6444fa1905a31ca7cfc78f1a853e163398f849f3b2f4c3c78bd49f37168430786f09f331a5c0658cc69f2f11b425f4e378fe6168471b4f958b42209c43d4f9396522b946454f918386043a7c7c61b1f1b03b42f34f8b8436085c6354f898c3617027c3c66f1f0b166c3784f838e6e1ccc168820a9af335e42d54f818622114a7bfc1a30db53df607683609ef7095412981d904513de61888a729eef08746d24f579eee16847ab8baa9eef2f241cb8b9a9eeb31042d08bea9ee738d43784f71933a27bc6c183b89edf12040f98d429edb173c7148de69ed73dac5fb85f117c93dae2f785f717bd3da666f88c09ecf25347738f65922229727b1c4b31a393d863d087349ebf0c441bf84529ebb10541a34f5b94aa23027acc58d09a93d5e1cb8bd89eab1c243c787589ea7125423f4f518e121cca7a7c3071101105e20c841719153d3644883609907050c6414f4b8b4213aa7a4c091011a1bda7a3cc2318121a6460b4b1f963e0044006800f1345294e1888a529e8b255450d8d830f993d0e6a381449e83063404e816502893cfe0e2890512b112f6019856f097a3cf600289c09e772e1c34c8b849a8f351c6344f3998d225f428d4f379e6e0e341c18b5c9e6f2d8c1c38b7e86f73cdc1bd838716f53cde5ae837116bd3cce7998f35182a1ab46034f358d3a1a8c6024f33985a304c34c8c209e630a4c3f54f2f8da21b4c0084f2d8b02162c2864f2b9e2e11ec2f44f2996c61df45ec4c8d85423232793c59f0b32322a792cf2516be0e445a04f2586fa0dec59e4f238352057a084c10900d2127439c4f2185ee0bec0f84f1f84721d82402c2a1100a1fa278ec0850b0e3c6e3f78a7f05453c6603d807f0dad3c5e01d80370bd13c562c085b09e27070c37a4f118b161372783ce8f1e0d3c3e204841517313a3e4628f031d1d3c367818bab1b8a2ea2785c8250f953c260d4815c9e0f2ec46798b969e0b020436d4e7f805239fa626c00b0e162b2c6264f03882a2312780c5a1007e13aa6cccb79187e36645d74eff8daa163c36d8081035a21ac3a885e89dfb163c43586d981021b7236ac6d901061b5277dc07f00f61b7277cc885110e1f9a77bc71711253bd60d680f895df2bbc77a860d0c262d3a77acbe50c222d1a577cc2b16b2183c5f74aeb95de2baa779c7130eb132d665a8c26809b024c0264eeb9dd6)) (q (ReplayFast.packedGroup 6 0x1a8c37845d58baa15d42e94e75872610847744cef87260d92085c0d702152abe38888591e712aae0d280f895371ab46e240258f323342005c4d70bd5002606a86af0ba5001e003800b001200948898a9a954f03d41b34aa385ae0902377c0cb0ddd2a5e35685d2950f070c0854a838d5a23124d4c6990ba512163ce90d680c3197c2c787e680571d5c2f5402985de0c92013c39501da33ba012c02b005240745558025154e204c73a40258016001c004901d155612144e890af154600ac014886f104a26a439d87f1004e23a4541802500c226da013c029005626a439d87f1215e2a8c005800700124074555848513a22094013839b072e26dc54180618ee20c44030887c9353002480e8aab090a1ea43d38a870016001c4db8763215e2a8c4e8882511ce2a5c2d088e915060c4444080618012001c005901d1556275c1bf848500c210048578aa313a220940138a2d1472340c48890a5135210c44618aae95170be41204485805600a47cf4061a2462a0c43790af1546407455580270056002c004800700522744412914f0e761fc4030848507360092242c2130016001c00489d1104a26dc188877110fa28c46ef8da5221101864378009000e002c4eb8027090a0d7c1b38369073a0e6c06589d5136e0c443b8887d1462250c8568e7711ce2a2c54b80610c0e02dc74350ad8016002400385ed215a00fc4ec86350c5e2a5c54581c3016e042a856c10d021e02dc0e190ad152d453e8578aa30016001c00489d12246407455587a90f4e26dc5418a870ec6009c242914f0622084c41288e711aa2a5c55785a11b4a283c44051519a76251c4b9514f915a0d7a80ec00b0012001c63042e585ca0b6c2294a778e164072013c02714ed453663f8c988697032c109834aa29721dc22d51498bea372a731c31114df168444042b38566114a013c02714de002c0048007113e289c8a486331cc54526003800b0012227c73b8a26a28f186c2e35145853e0f72845d08b0081257e4af81fea2870bf42215141853e10cc1ee513f854a0f6a89ec36b081a03741a3513b9aa2115289cc6b5095e173a6c3c36b0806361a89bc827118544d63ce88b2804f002c0048007004e398a547c6a1200d29ee4a389b2804f001c0058009004e2a3c51a4027a2462a0c4738a9714f6002c00480070bf6227c513802713461a645209108a26704344c68348a2630874897c4b31d8944b611f8760a25720f4493512985e60a92893c41b01a60d1a013c02b004e449634185c8934b1a74462864f080204d41eb4905920a2692891c8e900160024003912198c227b2856c00b0012001c513862b2159447e06e85d2a23b31fc1a4511b912a27b27e1c4071f8534c64198d30a23311640b58452a2231fc46de510f90661a9c460510d878e0a8a6dac6b51b69442e34c8de698c322644eb448580160024003848513da224401580270052225c44a8a2718c22a6a880c89713d93f364fd8409065626a279cc29f0fd139fe0d781a907b1398e44c89ec890b121453b405f939626ca012c05f004a00a413c827d05da0c92242c485151f440444f8a8a94d30c4455d448591ce1212531c4b31c2d1216448802b004e00a473184850b8e4442243c133025e067c0e84485951e23545578485152e2a2c2f6910b1122443c7e6910c890b17b446a8aaf151e2a5c00380090016442c731866b0d0618bc31989a3150e275473f848513a235cc4f08cdd12f6280c52b864d0a2222440058009000e379c4608aa7104620dc4f388030fcd12168858a6914c6002c004800722321d8c3c787950f3a2a6c00c89b70b42379c6da803f140628044ff89c719ba25ec6818fbb090a174c326894d1182371424380d505d23ce288cd10b1122002c00480070eb2239441180191182445e6928de69cff001c0058009112213644eb91191cfe445a88cc78f222f227454d511591d22822889c89d13ad444654588b50e724432030c02b004a018482dc50b20b6143a887c8911cfe443644d8a9a9f9b002c03080290e3a38743d38fcd150d442e351910991aa2aba883c1d1033a43f43314e639cc62a2c0058009000e441644f89d69f9b1d8c0058009000e2a6c7e6878f1ec62742881c5870ccd440630c8e76a1ff421c22a50fd8346074287dc6150b892036406880b00d143e62ea90f796161d12001c00309d543d610e80d709661ddc01f8e8b13ca27a46968949132e094c087844d069543ce25c84bb18d543c644e889f186e126c60150ef82a6199a876c47309b943ae1eb82c507b943a617081db0515439e1888787110143961a390d9081a249a871cb23001e00344f94fab8e223eaa870c6190bc5437e368885f11a543760d280f6a1b71c4c38a89e6a1b30d1c1728348a1af08d41cd82789a5f17142e381851a5d43563d590d3808e142a868c72d0e5e158a78dc8911e35433e24b9080a19b003c0088036a19717a42c580e0a193184c2ff8c10a18f163407050c5893a2432861c091011613b458850c18d62230285fc0a1018536d641984af1b6942f64a489e8a17713cc85cc4730941240e33c85c48d73240c35c50b788f2161426a50a986fe42a285acddf126142ce4608dc5105a30e2858c091011e22027e9c835118534a640e8d2883fb3f4c0fe8b24a15f1c2c404802900561ce2856c02700562a2c34685caa1571a342e250218e12) (ReplayFast.packedGroup 6 0xe2c0e183110b421bdc5018a051212271c72282551f761c7c6d3422992ca08a28eec2b7057a116a8edc54b0a8e1be2803c6a7200d476634e88c09fcb17bc7f251d78ff6246a8eac3730ed608743a191d39432265c6a24ee1904e3b8474a51d184fa09ec0ef820ea39f1a7467951cd88f2135a8e5c9ff0ded472685a8a56a38f1ab46b951c590d61fa27eac3091fa90936259824d13851ade06a86b70ba527f63c4803f071627f2684c4811a1115e6198899a8ad715ac2bc887aa387209c6ff51c191ce38c28dfc52f0cbd46f615187ee98c71e4c63151bb8622116a8dcc40f193546de00a80c288a311446d3514ba2961bda8dac47b09ad46ce0538662a36311ec26e51af856e114a438c7f110e222ec1ef8452812b0254718444b8d06112a8d6d0e706221bb422d51ab82b60f6a8d4c5c90146198a47dc89107260d82436c0bd0c7d02662fe8f62812b46a48b88b270e122cac3858b2f11f62c4c3d3809901261c3403c80950c461374284872710da2ccc41287291cb618d4591863b15f6025c46a88bb167622bc47483df118209f45878a5d15fe24447bc51a9812a23ec58986351646188c58d805d00f245c4593870b0e1a14cc72d807700ea1a5c34c918891f723ec8ccc8d5167523ee4728b3323322c8c2d09171164e1c24595870b165e20943b7805d00f21c3429980950bda396c558808914ce23ec4608ceb14ae296452d8ddf1c8a38d45318da50b3a21ec44086f10dee2c6c3fb82db02da189c4748c8915f62c3c0db8c68a33345c4593870916561c2c59788e5166620943b7805d00f21c3429980950bda396c03b80750c3e2c6c2598d1d0dfa237c32f9199167521b604c809700ee01e444788dd10d946361ef833c812b0254593917180ee01d403c8df1913a2c0a04ac8e51666396c6f88b170b8211dc2e28099012a01dc03a807900ba1c24385870f20aa2cac26b8b2f0a66266c589876f104a028c05e80a10cce2bec2f48b1f163645c434b86992319469e0e18dd6a34b11dc25251a38ede36a28d0c15b0ccd467e23b84a0a33b1dbc8b8519b88ee231a8ccc6ad163d465e75c823ea32b02a4449519391322c0a8c8ca652271463e0998131014203f28c6c7071645462e5328d72a313197c58f51878a1a43b4287518580e625a411251839016124c3f3858d08fd46063f987caa127319c849517f972e2f1c7bb8bc0a2fb24442294a8b86c62a2c1b0517b88062aec8bcd023077145de15087ec945711245154fd386620ccc4fd42dd85ba3f4a8bac153030d45ce4a88a5aa2e317fc7b1516f8c3217028b6c561030a01a27a1c6550c9a06540b48f42a2d71fd428987ca8f331e648b4c2330eb5459e583800f001a00444fd51658e1a1c3c4fd51639c96339c0d680f6a2c3254c510515f8a4a1fb2881d1030cc545761b58344a2b7167c3398e76a2b3070433a86f2a2af0604061514f97022e445c2876f09663474889c825171d43365ae8b8d16f62e445bf8a5316f9401627f8d62916309dc45882729fab0c3c6454007800e4332694c0071a512036003880c9a5f001c6974fc1800e401279cc0071fa93cae0038fc08213001c0844805800e2012646c007191901f6003807c9df7001c77d4acb800e2b2a03dc00700f500de003803695c7001c571407f800e01fa01cc00700713c5e0038f168077001c01d4adb800e2b6a78cc0071e553a160038e848687001c1a14d11800e3442649c007192532de0038cb6998b001c6624c95800e3252034c00700d131ee0038c7a9923001c6484e198cce38643344ccd830a05e41ec49a391223332463c55f09411b7e88980071e72231c4488039007601fc4cd8813101234a440e801913ce14cc63089ed195a415451a89d90b5a3c642e285c10dbe03040bd872b0cbe1c1c4ea875d134627cc2fd89d10d321dbc891c8251ec53c660038f3918c227b482a89d9195a28d4463880913ce204c00c881f112200e401d807d006a17b431589f30b423c642e484810e561d744e8876f096644566c88e169e3322442de88e9115e22ac192827b1f051b7e003807f118e202440e8533133634a479c807b1e2e17140ba86671e32236436f51098d5a2302857c5550a653f3631880c29e7322d4463d121195a231c51a4cad800e448a463c007118e1a4c03d868d0d2223a40e88a0913e601fc85785af0d06268c3358019006e00ec01a8699195a2764856862f0a1a1ecc4db8311025627540e185fb0de6282c488909b1f9a23544f54cad800e231c34189a30d1a27cc34c866b215e00644488039007617dc2d08de71406281466e8e451ae627443ae87610ec61e744118881136e0c4488a48c7800e42bc00c8891006e00ec45d9109141232b44d1912111aa239c4f5914f13e63ce47e685eb0d3a231c51a8a5714b6337471a915913b217dc8ab85cea2b34154889d1131371455e0038891007200dc01d8035096616844e886f70eba06cc0e188ab115a04c44ea51558aa214c2886c2c52219454e1658324995b32b44739120995b001c03d88bb195a4424857914f11aa44828a7c00700f601fc47b86dd2247186478b5109800e117c23283f515c532b63318cad21af05dc0ae4fcd881e3f32857c8e5224142b60c186950b7e16ec28350a585860a8a79cc0071e71407644b8a269f3f1c443b04f39904620b456d89d09d0f1a8c2f78a409cef)))) (q (q (ReplayFast.packedGroup 6 0x3df2916c70d0e1e27b2807c0590022403a737c0590d9a1b3c737522b80b248ac36986d1001948ae02c86d30da2003c79789ec9d0b016474252299892103c5ec5227974608746125225881e0d1a744c82d0ede3a22911c89119521c344db522180b21e6c28485050c76012290fc05918f61fa290ec05900d2324c291865e9c1f01641b1875d1c1e1d6a90dc589243319a467f865f242f05e47c55215814203da403c1af100d484e448875d1de61a3e17d823e8d170164345868f00d148464648d759bc21d0a3c1c82d0f0635d2907c40f119148363518a4085471fb43f382f70545482e3f3920b0fd524f620183771279482e38c920985ea0a8a903c05909363fe4399873715ee15841688068a40b285c4a785f70d4635ca901c6a31bf94806399873b0a1e1c3c023820aa3ff161423c8530a3f3016429380690cfe05343314cdb8f3e336a8f8c0f306cd3c861028f20a3df0ccc19889d6a39b21844694f8b834a3e2a0e6c17b039947060d79198a3731e343ad519b8f221d6a8ccc1a70cc5462626385e2a30720dc5c7517786fa2dea8b8cd251299459e3368b82a227235c5c8495d92c62572886c439086e2c0a87acb810bfa2e12879c0f100f509b602c826d0091405e2be9016a1bb10541a640e381c601ea86dc40916fd43160dd8f26a14b09fc3e650398c462c5a804c5530a653f7e2f786990de136761b58d9c9fbb22745de4f9386d60dfc5af4f8b814e057271cc77b0912180c71c4f858ed21d945f64f5380b200340034f2b85ea1fba78fcbfb1e3b227c5c64ebb9722444c5c64e5b8e821dac3b28b749cb315f42a785ae9c7b06cc7584e3184620d7a543c0b707022a1a713c1d103a605ec023812e9c433ac402381d102f604ba70cc50b0a1a155c2524e1185de09ea707c1ab197137ee17d80929bbb03d42f3409380b2024a6e0c0590da63cbc007800d22ce00e401b83669adf17fc6b7451d8e2e14726ddc375237134063c78d009677184459d4d9386de326a579c32f15e5219602c817500d1218e431808510c9277e2fd89de9adf0dcc87a4d3f806643ca69dc0311f15025e2fe809681331dcc04c4d27904a467228ec51d2305248604689209a0340847ef4cf7912234fa671ca9d1f252cee1c78e0e951f17dc5474815902a431259bc6031f0912f623784bc9667163c78e4a638ede298a3ccc8530f312cbe38a8f1e96571c648bb4b2790aa3e7a591c61521552c7e3868f5296370bcc7ee4b178b0a4732589c72723352c3e0f6910c960f07848524aff814e437257dc71121b52aae02c800f001a00444e8499b9a4e15e2380c0a7155515e602c800d0022003c56d444b96ee08d461e409580b235ba049c00f1e5501e6105873880ef3aec2e74075873a41da02cc07900ee01d45819171164e01645898e11166e338c72c40898936172202ec4150689016e0578d3a80b31c048b88b270112017424a8dbb012634048e0809500b6016422588bb11ee15e43c787351126078c1ff8333133515e65998dbb16762cac416876f00f2137c04480e1238234048b88b270126017422588f71176125459185a109022bec57f8b1b0c3215e47384aff8966138c63e89c28af3025402d80590bd2224c050857907fd2bee8b88b270112125468091c11646025402d80590bda183c2e28afb017a266c1ff8ab18662224a02ec08900ba137c24f8475002a47045918b170c0636ec59d80931666168404a807700ea01e46ee8ab1163e2bfc449807500b2370470c4aff9cb622ea558c69d0cda35c4378493b8376364a04bc785012d024e0498e30812f24ec2598d90812747e4597805d0fe247045918b330b42022426f9171164e01dc03c8e5b11aa21a455888d516762ccc8b88b27011212548fc8b2f0e561cc43f891c1164634045878095012e024c03b807500f2224c67b8b03160e389c1b58cf31bca29641098e4504ee3e5457f4ab1893e11cc5584d0191d238c2558cf5516561dbc5584cbb9a0222a2044c0891c612ac6599882523822c8c03b807500f22cec43d8a2f145a287468187cb1b8a144434b869d231102260448b1b1cb637ea2a4c03f07160952044c4df011217342a48b2b012a45c459387371c622ac439991f123f201dc03a807916063e0c71084d5002a32ec72c4e21a2e22c9c03b80791c7a3d52558c09500f2005c0ef84d50eb9299e0ef875c8a9302248b88b2723822c8c04a87330fe247c48fc8b33165e0c1e2d0876f104a388453140899c222cdc3b191ef163645c459387a116661ea457f878f1656466425991c1164616842fb8ab10112299c351882d18fa27fc51689c320721bdc440887b09d6138c1838311061a152401f824919121d1c8048a15031e296446451fd94d61fa28fdc6a31b8947e68b88809164d47de195843106bd47d62fb8d72a3e7004c06151f1a2e2204c59351ef9cb6384459b8dfba2de37ea8f6c89f16053e563c48f94a3d7130c28351e9892a172265dd171164e01e472d91e90b9212544cd84d5197547a602c91e90c66030a8f4d171164e016483683a50185479e73880a1198d389e72d91c116461a5c3518b1b1ce218644598e27198d4796207915c856b0ae415a824ea3c707a411f4d178426345a482c4951f050fbe48283ee9d333a6402051e185421fa2515c22d06bd211e5158846a3bf20cc44047839bc2232238fc783007e) (q (ReplayFast.packedGroup 6 0x5c00984a100ca4dca9bac5c526aa4b5a9b9c15d25ad4db638c935ea0af4bfc00b905726da1c3c397936f26e6003c0ac81af0cc2399c29382a1093e1fa43c887a310d54dce19882f926e30a6c0f8536f886610d4007536da60e415a975ce7325d54dae5b78c2f18622e9466c8de11eed4d765fe8b9d17962fe45ff8bfb16ce209c8ea5057802e004c9ae8723094a35fc03290570cbd4d7697f935d1cce4d7c00781af26be4664007536986f622a29b3c8c511864c7c4169320a6cb433444c9363913e30029b0c89f17694d7e17e82f50fd14d769ab93370ccd4d6e4688660a6af4d5c9acc1af034e19829abc01302ba199a9aac17502b94d4e5c68b8517122e545c88b81240a4d3262bcc5717de30442fb8c2aa6a31c3c1968892a5ff4bfc04180132672440a9a7c4ff0b89025e2d08096a69b2e345c28b8f14c62e029a5c1e911254d265b88bbf17aa3d7c5c65347825e04c40bd80c6a68b227c5c95343984a2efc5ea8b8d207e2d4a9a0c89917094cfe44f8b90a44f489c5b6533d97fa49545fd533b9a2222ea99cc15d266f05dc45d533589fe13cc2f1533388be22ea998cc31181230bc6d78be6a017402c621532f9e6e22a2996c89718054a8e9518c4aa657225c5fd532998964c9e44c8b94a64b087492a5323981230bc5318be6a5f74bec6045321984a1a8c605531f9892303c3518c28a63b1c54449531b8966303298ccc3f17aa30946058b7118722d4c8fd93179eca493a98ad20514c54c4e6078c491876310498788371a394c466248c3b24aa3102987cc3b09662fb2983cd7f260d4c366189255185d4c2e61b9309913a2e52983d2f30ccd4c1660886a318554c0e623930191322e4297fd2f322054bf645d83f511ed4bee3518c22a5f330cc44a8c46a5ef304444a8c08a5eb4bd497b8b490bf62fda97bc5ef0bea2d3a97acc0717e6181c5a552f3878a22ea978c89717054bbe3878ab0a5db364c60852eba2da2e4a974c89922d94b9e1fc8068a5cb31b41a252e3913e289a970c1ab034a0f7296fc1a5014e03f296ec1331dda013296dc7090bd2179c2c591b4a5b3086c41d8742a537003c94d52d7a206399c33352d58d3217e42e752d38c5249c2968c85511a54a9e384822f254d4b3e38487590ec21e4c11f52cd943624fa965c7090f260814661438d8f0a0e341888cba9a1339144e4887b1a12138a845c5e30bce134c0758f52934f07040e1908a883b01cc4d3841c883f269c20f50c5a18a116265dc60d1976369a964c7090f261d6a641c13d19054b1e1c68f80a4ef132c93b52c585f208fa925c70924954aae07283aea51f22dc0c35273865e0cb436f52718e121e449034dc183520cac1ee8807058a0a92003c0070da61b4446888cd0eae370444885788eaf1b4c3688757047a49c4448832d255a1d82938c23d06ce4aac2f08b2e8eaf0cbc006823d23e1001e003801325321d5c21b843925211d5e94c832f11a61d5c8f84007800e234c9398e8d255a17aa003c4370872233c9479291000e01fc389927106ba1d82003c00725154b0e196807aa5831e2c72752bf88ee17028c4c61723114af61188366a577171c57b80c2a57303b47c78399256f3cbc95ac23106c94abe37e92aea5671e7c2628c74a5630e6407452af8df61702938c011099a49c2074c43901d20d92956c4d1007549ce07a9272a5572a9c1b391f124e649ec94f8036954f10e455352a9875e0d8a631c70918c54a9e3c9875ca54b1c543b0885110a6003a951c895186d4a8671a86f6a53f13443b0529d88420f5a94dc00d002227aa159c2b30616095294cc0f30bd54a5e42c88571ea54a5629782a2a52742941ea529189a2134c006803aa51f08ec38a800f10be3b8a946c011001a003c51a528ba47a15e43a685eaa51308f479c85eaa50f0f947935285922a0112937c6110f0e49bc927528384f609e41648324a50301a493fc49d0b8149f6032817b0b5a1c1a93dc7150e2600da93cc6fd0b8949de3cf875ea4eb18b434585c4a4e7217c4308f52a4e33cbc2f5526f9aa222a2936c6d10bd549ae21888d2a3f31b048fc42af909a0c7c44741ff83b20b8415781fea4d335c437a526783d2078c13b512b907e44aa932c8370131498e11a8362a4c3223444382d4a4bf39c48b781810abe01a24aec6630cbe054c293806883ff089c4ae81fea4bb0e741cd80489d9f0fdc767525b8f6618bc1cd88b2a4b310dc8e65257840a1cda92ac83712163692929c3b924a309fc3f4524f8622426a7acc75b1eb21d72926c29d001d0fce11d822d0f790fc61f983f100d1492e3c8899aa49322ec923c3f9248b0fdc03451af8a26322a422c8c31a92211215cc2bd235d0ace15c82b2a4870dcc10a8d44a483057c03481a7247f0fdc14a83d4a2db22545c5405980b245b2003c059000d34a602c8d28901b01644064d2f80b234ba79cc0591e71042602c8108900b01644024c8d80b23232007c059001d003602c800c802301640084f2f80b23cba1a1c0590685344602c8d10992701646494cc180b2330265bc059196d331602c8cc480930164024404b80b2012a65cc059197101a602c806898f7016463d4c9180b2324291ec05901260034008800f00761d7a6ecc3991bb148ee02c86850d0201a291cc6991ae548de0bf85c4a46b0e3c30088a8a467247c09c892aa4630b3c107522f8732) (ReplayFast.packedGroup 6 0x4fd62f480a11e2d4fce38c924d0fd14fc638c82970fd94f9e0a6815727ce01a29f7c1a502ae0d9c0f3807aa5570d9c1af92ab006d4fb62f4889301e61c6401b53eb8cbe4f7c33353e98cc64ccc43280a327cf3f1403d53e5981a309c6ad894ca7c710545ce53e1a5ae41ec9efc1a926a94f265a585fd168d40a636386cb0bd22bcc7a990291e2d4ebe6158b590c0e3002629cc5318b62dea983c415175941d65de840917a5415e84a84a10aba197a6adcbc108122f5a4fdc00d02b91d3e32f93330106399a2f9c74f1125109e2f98d5b20ae109c23a8477260e41d49d7872f1cba27ec64993c911d2110a9ebd3d7105a209c61c53dd98762fb44988c0ea7af30ec41b8c40a7930fdc17753af8be61a0c6ad8427260e41d423b847520ae17cc2ae84a70f6627ec6498e5d11d20fdc22182ef2792224a4fdd3d7275d109e82b8d5b0be615749ec89fb27ba1c8c397878f0f52387491d8427277527ee2f9855d20ae4f646ad93dd0e461cbc3d48e1d2476109c3b184010f1e1ea472e889306660cc44fd44278866109c19393b911254f762f993db8aba1a0c25253d98f421eb425042ef85ea0bbc16a513f885a0cac89f530788ee11d43f6935f18ce0f4433481af260d4f5e21986cd00214ebe9d78668a7ab2e941b88b8aa7a70a643f653d18b2200429e7cc0d0d46309a83ac1af20e94f36449833306623c5a9e5c07d0885446e88d89b8a7930cc410652ff91221c6497f53bf8d92178a9ddd35f05321fa43f6852d10d54eb66258c4316ee30f462393ad17594ee61e683c105a94ec65ca8b91171a2e049ca8b84a25f2eec5cb8b61178e2df45d98bbf176e2d0c10e86a30bee44ba82cc6570fce163c43550058b72401282bc5f3203b1a0c9a74ee5801e40748074d51802a14bc6a84d5b9ab61c8c2f9848127724ec4239848f092a4eec9df8ee50df606bc82b4ee58f521e8434b866b08021aec77285ed0c4e1d8c9e288c514ae296c4e38e3520b22f7c5fb8bff278f3e6c5a45059a67e227c5ae8b811712416459f53c598064f0e44f8b94a78330046258bef188e30ac4628d251bd14efe6ad93b1092a4d3a33fc67f00d14ef60d786c7012a004417e8760a77723449dc510180fa44029dcc5f32762005423a8d50a76b2ff49da8c02a76f02543b053b599b22fea9d8c5f30d064ec2222c08308894d369a68b90a763356c39787230be6157470e934fa6724d169a28c00a6732264978526f871e49ba983c58f00214bfe056807aa34b005400b83349ab717cc3418d5a888b02142225199865a0cbc03f4d519aa219a283ac083034e399c3344d5b8be615746bf92ff1ab64694253801509fe354433e8669035e23449758ee520af1b7404288e908813b962f4889306b223a421e4d5182f2069c0ae45f3a0ea17ca56fc7ad0f3621aa2f9d30715be1c8c9af85f3238212748cc935f0cc63b9499c45f3a60e2b7c391935f20ae17cc0d78b330022424c3d38d50a3334cec9a74d51835e44022f9d30715be1c8c9af905708021d8c8df909309fe13cc3d584990f4e1e8c8cc8ee5144e00dc4db89ed0032179451a85f3203e4cec1ef8a09265e35449634ee59dca0032849d39d2762127a56fd30720ae2b7c8e0909311764ccc22f934f91a21102999c65f0cc642549aa934ea127415c9838adf2382021417e933318ce424c03e84ff09e617149aa80a10cc6333c46886dd11ce4ece9749359986a482e44e8b9295bf35fc9ac933315be197c599858f234a019c9054adf9afe2b7c33353b180ce0a8a999c2fd1e62482a83ac8bb078a0fdc1fc907500d14c1e98393330e464b5c9d7c3cf112527ee4fd89eb13ce00644db89d1275b4d5c9d5cde119b14406008800d22014ea6006858723414e9e4f58a3513ce276493289d0a66f32749c2865ea6674ccc99b53a58bd6178c3138afea2ff2efc8bf8b60a74716cc2c853a190d215e29cfd105144d4e5e9cb8c029fdf3fbc5ca539d8aa211d424f537f8bce4dfc2f1539b977e20b45e1538d985230946138ba326ae2db299bd38d260e1c8c99b843d0882021473388bb0cce05dc822815ca7330eec5e2539797e217c4609539589663a22891cc4517e231246099123187d4e4e733865ea723312c6218bef182230f466c84b31bc236b2536cfff14d94cde4689336a71f2f345e48bd514c62f62880d101144d4e360418e6726b14e2e1f083baa713021421d5337a60e1c8c82b88930cc6197c0559384a60f4cdc98353859cce11d403f5307a60e470445d92d726aa05dc22f907b02ba13fc00a8e8309414e0630a93808cc34e143305183a3062e329c3cbaf06e22e529c2d3550b894e0e3638011001a3c5a9c0c5e70bc63d4c9bfc0f3099a00ea9bec4f326f711cc26a5379977a22545e2512d8f3a44b29bbc603180d4d5e10e8c86a60f4c1c9ab4c5b98b62eb41b58bda98b7314c62d535b97960ddc5ce53579afe4d649ab935b088223a4975535b9afe4d6463b935b15bf00440068adf09494d5e6bf866701024d5c975879b1de24ce29b6c1771f154d560519354a6af128c253801515bd4bfe27984730945415e97f91c1001e4db482b9337a5e64b5a82bd2ff2382003c17a82fd20ae1c3c3f48e6725ae4cdc9ab513198762dd45f68bab16ae44c460753758bb6135282bd36d20ad4dce1888bd2a0af415c040937309fe004c9ba53738102))) (q (q (ReplayFast.packedGroup 6 0x4f6c45d88ab115a239447388e907be3a0c85d84a5094241ec3a787b30f364fac0c093e90b0e01a434b902928ce43347ee8f0f27ee227452e8c3316de39f45e95029a0523bf436e8fc5258606b45455469986e226c60146d9810a1b629eed41f151540769ca81090e3a1c8c3d0878f0f521e9c026901d0d0622ec24e889311d222ac45688e707be1714a168181014a018403491070dbe030c9ee8131065a3f1433180cb219a519c4118697211a2d845df8bb1172e0874907840f21bb378c8ae508d9e1e3a4452b8a5d1322244484690dd1b3a51a47ce508da11a2eaaa34c21d1b3a2d8a846cb5f1ebe2e6280ec1090f4e1cbc3918e1d1ac64e74032901d112537364e38ddf271a37346d68da5211a4c3c607508d9bbe271c846935b043a12cc5b45467978e30fc6248b7917ba294c5d7513197da303c5c88b570bfe44c2a32cb5d1bd62deaa2dc5f71bf950b69f592d71cce50760419354a8032d745bf866516f5387ea0c80611c3d4e5646a8108a7273f745be5377985e4db644e8b8ca6cb2fb46148c0f172217dc898535b97d64d5c5b2524d97aa100c5d351719ed62f849bb8bf2a03b199c4ac8da28213407408450938d064ce273ec9111ebd27166158c57182245c473b4665843a39f2084d3b3138a424c3c6810911ee4cec24e934e82134ecc84987930f1a271408488bb28b60f7c391876311de199496b941d24e604d432f93291cce020c9aa907b0bda49345e28c43188e2eb478783bb104e4e4a926d36911323fbc926532d9eca37fa849c9c502124ecc45d945b07be4cb45e28c43187a312c41b935b093a4b5c688813521262f6a9adc723273a199c4ac9364a65b271408493b311760f7c99c849d25ae344409a932711322df45bf9183212710247d78dfe8ccb3a0c24f4109a7662714a2d8723084e04243c6879321262ddc6238665267612749a2466598962f1445d83df17b60c443329273265a2eb2332cbc5273a19943f68bad04fe45ea849c10927661e4c3c689c528b61c8c2138763212623dc99d849d2671424e45d83df11de424c994927311322e445be8b7f16ba2dec188932d94d245ec4d5827f1a061fa44118e90a4e749cc44950939dba4e7424f90930cca50b43f380650aae004c3608823280217b4996924d112e4d6c454524d947a292468189111d222d845e18bb1172e103c9634109a766271445d945b0e4604243d2924d093a018468884d711ee4db4a328bc517de30f46258c4717b630442049394a8cb22ec68888f700c2135c9b6932728c622645bf84092761518e44c8b7ca7ef41747e788c0821322eca2d83df0e5e1c8c3b187bd11da221477c87e9273a09fc162810902ee0604331907b0d2e518c5e28c4b17b610249fb905ca8c717b434b932f28c328f4681889928bf2e54a2ecb7d20ba2dfaa2dc49b269d51666ff8b7ea7930d7c08b8366a1934f24864860117c1515e5d98409179151564628d5b106e512aa29c5e72813162c26b4f0d9e1a50245e054519cae295a983cbc5260e4eb2a27c0a7006d3f667ec8bc6a89b2f149c8840917b5512e5df840917a951262078bb0a88f4c146255445834a17aaa04cdc517850186296806086370c6c16a53ef806e00e467746659dba4e74849942d0fda0cb474693ef035a1992a01cbbb0d462eda9f3cb9507062f727e7cfcf17b14f769f39354a7273e9c639536d8d7618549b6524da73a127c84987e70fda50640328013249a020c435537d82ee368a9b6c66326da17924e2d3b30e4622ec4e2939319fe4d960bb8da311254d065228a15263722649a64dcd98722fac7ba931b09c533fe33186670d9a399a4e2d3b311760f7c46c88d711b61c8c21384810ec631e44e286970d9e1b24466937d11264fcc3f49403161e01f4197936518ae33fc61d8bed188e303c6b98c531b9933fe62b8cff17de30ac61e8c110b4212cc837d06f23e933fe62b8c532681271663c93b311760f7c46c88d711b61c8c21384810ec6198c968865f026a05dc2a88f8b00d2502416289fb243e208c44992c326ca135c67f93dd18ae2f145f78c2b187a30446238bdb175a1684259840309c627144ad9398a7bb315c62988a9148a28549ee934191524d0452289c9113238faa21cc2512622f9271fcb81171238fc5c6544180960eac139536589361eac9b2543f9816372c5a9543d91322e22a1dcbed16ae2eac9878e8a856f220415b887aa8732d245b38f79179550de5ea91bb16e14e4e3678083272542365cd8ba3173e16848465435865e0e4c5715433875204a2a18cb9b1ae62e9a846cb9b211a2e9aa17cbfb17e62fdc8fa8bde9e933d24590542da73a424ca0c800ea2031b34880542b82560eb2a14d36116f9509e5ec8403175550967398b82a6e74dcc5b754238af22cbc56d54218446036c69f541f814200daa0ec6fd27c1506e5d28895175949360ae924d0b1e1992a0cc7e705ee1fb2a0bc37107122d02a0acbbd18e62e92a09d411105a2eac7818bc2a8232efc7818ba6a81f2174798540d845607c29f3c08110d64f9a9f4c65f0a5a171499993e928170204435540990ba0a4c3f4540782ae01ea961c32f2585500ea0192d0a80b3f1403454038e223b7436788cd164e1fa41798578a8031994383819d02b94ffe43082330ec14ff635d85e28e9f4f843a753fb8b12399a9fccbb1081e2e5a9fbcfa70771) (ReplayFast.packedGroup 6 0x5e65f88c2d14de3122084d49d294e527c46a84a30cfa52740bc901d091e0424239949f0d1211d43348f8b0bd615743d688e9002a057404187230cd612042529353278a4f5c71f889f17ee1a8c5f94d6f9e1e3f62538cbc1178e2efc5d88a71172d13f6026943289e72da46058deb173d05e60bc88d5293d0c6e5fb85a117bd05e6930872f0e46527408484a30aba19ac240876306361ea43d38e1d009a4e742398e5d0cd205e40ac806927a619f447481d1115622b49d2918f22e24d4c98c842709e635bc27e889f17ed13f66e686a314ae51d2279d3191826301c5f08bcd169637342d081c31c75109e98f9364863749843978723293a0424251855d084e324c344867d11ee0c6ca5284f309fa123c890886327a2123c7198ee4a94b4e7424f85b327a611cc43186690b22056400853d18b22196ca524ee59dca0564a4d807aa4c31cbca4e8109094615743d1939d093e11cc334817902b201a41fb888b110a4f44930416f82de246aa57cb67043a2e72a56d46f160544869e982990cb614b4a4d90eb22420f629e8c29127a152ae01d80370bc95296334949b21d60ccc9c244a78f1e1e6c253533d913e2e223d6c7a10f5a129a084d49f293a04243d394a68213527408486cb0d8e1b2435d949f294a128c32c86570d2e157433584270ec6129c24f87230f1e1ea400884a5009a324c34488e9195643f499e8e1b278a524c52d8e3522024f1c44f8b8917023e6c59f53c797ee4f1c5ef533da9524cf4a51cc3f16f231145ee8baf178e4d5c6528664a67b52a4a3a8a5714b626446ef8e3529464e346f48b6717f62e7410e933ca9532dd461d8bab043a4c42723c3f107b10426a4f88d5021138fe3b187a90f4e45c47238e3f285e227c8a7d14f171938fe8b894a913ca33744e48a15140638fca21889f1bce2f7a723cc0f17e6301c5f08b69179a37a42d083111c8e2812a54cc3b261e3472084c4a30d060424a53ce7317063bee44d8b8a8213128c33e8c93021211dc36c8683294a527c34b87630f1e1e9c82c87b127ae230452b8cdd26a6227ca174109894619642138109293643ac1998efaa94b128ca4f87a10aba1eb434184a6a9472ecc5b28be9173619945e454a185ee0bcc3b0549fa93a4d3a655c3f71955527634184a2a9370cc414a83dc8947128c00a847508ee526645d866712b2224c1e490d6a92f1b1c3658010a92b163c434538fa71e2f5a18dc3f1063601a2a48cbdf0c1a2fdaa2ad4551181523e6008c11291b12cc2f88d1ca48b22ec2489244a9132e3c5fe8bd7184e2a1c5aa53ffa7fe1efaa3ac8c523923714a35431b85220c6aa38cbad081e2f6a304c60917c94e5e148947105a947265eb8cf31751448e8e48c1080c325640309419002144065c8889f17fd1ec69cb91228947042445d84a307ee5222251c8bb07be44043d88109084e1d8c34b8fb12342199c4ac815307920f2c47483f711aa22ac45688e511ce224c9f490fd230a4c740f5886306be128c363800f05fe0c0419487b328ea4c2aa45c89d186d51d6a3a93d71182296452e8e451222522c75988810fe62f9c2d08c22a9172e445d5946b17b20dac2295475988a309c7ba8c4127ae392672488c089470fdc03487632916128c3d99474a917120483d849722ae4d4c8c7803d291622746048be7186e4cc49028c22a91730ec61f8c2518162fa4a3385a10bee24e44e184eca903481449853e98e46224a91fcb95171a49545c751c583de224a880d48111761ec4084842722020fe41fb806911aa22ac47385512342461678b8efa95bf21ac56f878f21292abe1e987ec8f6b270c66487448f6322ec21381090f621ed45579101965619743dd4aaf955e44046fbc8910cba37da890c333078e01f48e24aaf911a1544923488d8cce0f2c3f647bb86624fa23dad4810f631ed455794912242075ca458109084e1d8c91f86971f62199c4ac87bb048e1ec445d88ed07962214446822b001e159436392a325d22bc459a8c4317b630f49c884110826103c8c29254845708ac17f47bb821248fc7d8866702a62abca4587bb291e22ea91fc10922420cc4213923e8f6b22ec0848427155e522c890948d1f62199c0a9948f0f69524e9eb88c0a923235c0848cff02a60564890833129162abc21387b5291a1b34007829b07aa523e1fb8069092e4baaa46c331247f48fca44548b82121c8c5589120a913197c331855102a601a2a42cba9081e2f5a890c109266e3ec4880d1a122412abe084842722023b74557948506620a84007948782b20f72a42d1010e22042489094838666224aa40c10928f6257288dc899171d4406880810925ae056ca3e911a9d6737144138eb2a8ff162c2c78760a8fb1c54558537186621c549b88239001d4406084910125ae12740a9806928f70fdc45d51018f220424391878d273a46844ac865f2202224ca3cc33128d944064498331220151d6a3a930aa8ef22745c75475a6ba226c9b55319a63230faa39c89f17954c6661d9467263135be61f8b7917e2304c5d78bdd1ade2d6a901cbeb1882480c613547184ba0bfaa37c89d137151b603e807f00f64e82a35d2291755519e5ea840f174d46ee6208bd723762dca9f4c2a107b94dae5d28bd3081e4daa9b8d371001d4e9e9d389eca72b2eb45ed840f272140a6595807f094b1f9ca0c886a8213109c0849395203a)) (q (ReplayFast.packedGroup 6 0x4e5412e83f30e724fbc8d988faa72b33bc7c58662a7231a1c64988b904120c8439c82d50e1e23ec44582a9010a382a983c3e90f561394084939114ae4c1a9c8cddf26722264341934d0b82185447b531b9bbe4c6a983c4e527ae090c44c91a9a8b22df21f4c4e527ae090c08487630f7a0fa43f88d290d1246a452a8a1d267217249f5851111321f2c5c751a9a9261a5c526d3390b9205d433143e987d2295c6aa933920f217b431888a9072322641c88b5c87d34e44a498697212622ec1fe83fb267246a4a52413f89ca4f5c1218763149a30f46238bc5260e310c5d68415048e1eac6398bef14ae295452c89911bbe256c7228dcd0e863aac2ce84ad0962088c5e28b3515e22aa45c992c717b623bc61585a111020adc189897f1302249c47c8c89027e0fa49cc52c7a71636740c9809d18d934ae18d887a94e32eac5af92c71731293627282431a561eac9eb81090ec6424c53888ef267222642e08b7d17222e345bd93530bda105430d8a4d214b0df459f4a7198a629c452b8d5511524ce484cc5ed0b8129c67488a709a571ef41bd9339113241e45be8b91171a2dec2f690988487090c69483f90d12054c2728809103e1fc43b190a50f5634ac19583db07ae0bd4217913f2206003a695d3d7273e311c5f78c431a5623bc61585a110f628bc5168a1d1a061f34461827f293d34ae47b8d2b27294e7e9eb8899273e2e3c52a90d10ccd4e7e9cf9492a14b090c69483f902a6139440493d7103e20743f887630f7a4f0461e8c43214a0cac1ed83d704fe10043e68cd9275b287c52c50a5987a310c5bb8c47175a4eb49ab8401201e28447238a1d21494f069e08a430c13182447b53c1a67222647728b8d16ba2dec34b821d247d4e7e34b866289cb23ac409824311da1e8c3d281090ec613949c88c3d178a2f6c5c98c4318565134204889f106e230c6008a5d0d06170430d891120822d629c8cf372672226434185c116fa2dfc8c185ed28a237fa272c8130e16139439c53218ba634fe0688d3e81cb039401b45758ad615d45188ddf1b594c662f584f70bcd4a76196943520d1406e48c901aa5333b9491d9090a4472e041b88b9aa3a72e0c1b88b9c833317b42f89433180106460cc8190a2cb02c469d4391870e0e4459f41918322043a894c1bd19150426395810887e30fc480e5123918a2304a35882d28cd44869eb88c2a1a3144450e87caa03b0cac94e500fa8e2312a772d23b0cc531de98c8c768e4b0f3c29486688487128c121870b0e721394a59867d1926407c1fc80690a4e4684814467d8e160b3c9dd9121203d139638587a5110a47f2121d32909ca1d8c9eb824311221c343878725187a311c621922d02b63b943d58bef0cfa4bf43358c930d060fdc87591ab080209fc46193c114aa1a5c50e86690a221f4a33ec67d193a1a5c35d91231b893b960ad8c43187a3b9497e8c9321d6403c47b4ee597262ddc33e8c9d11de1a5c35e86c117b6429c92a800d1eee084c5d6842d25551c9627287250486128c33e8ee511171c3c3868c608e4b424c97e424389ca4f5c25187630e721c9461e82430f5608141048bef19264bf445d83f900d2222c4f68c9d255e1a5c35d948e84871c946218c3d09461ce427288630ec61ef4535901d25fa324c1678207235623dc12189eca03b2ddc5358b930cfa22ec47783f907ee0ca45ed90a700d2082c7bb85a703be2eb42b1851f29723f9e217842d001d1c96251873909ca1c94102820919264bf445d83f900d2222c6308ee5993a4abc99c488ba962148c37f90d08e4b128c39c84e50f7a52d41038c9325fa18268509338848729ac10582cf23561304121842508460042272d32923a61c3c386889111da1e8c3d287630c1248b46218bdb16ee30f45c990a71eee2eb4272869724aa084c9558401085e10b49c886c7001913960ad8c9d09ca324c9c8840121d518268e987250e1e1c3444888eb11da1e8c3d284a30ec6182434b8ee5203a22ec44583f907ee01a42b1865d18c23f9c894842f27a144a61ee912925553f9e44c8b8d16ba3f9c91f501d99261a0c32c83f721d6201c177800d273d3b96041808500fe1b1c9d4815b18ae324c875932f08024c82304cf370e1e1c3444886091dca327445d86631c76488c4f389d1007228241e28f7706ce4592772d1b50d0e38cc772901c8c13020c042807f02b632743348c930d062c5c87586090802110c99792992641474e99488ed0f4a1d8c9e78c3d18862ddc5ed8b93214e3ddc72e8bac9eef08748e98f76a79f4bbca5b5321947a24e66818939264233649e754b986620f7417f8159001d52de3d284a3296b1ce410582cf212622ea8d5c3332355090e10582cf059229ac1ea8e3f0656056412154b38a5e11fc3f3858d094952c6331865f02a6148c03454a5a4763f362e48fcd0b81090e12182ff00211306260807ea01f100421093ac9c7f29ac71f820a9fa70034807467f86563f4a33dc67b0cfd527e20083d8a93b2c5c2f5400b80223d4c005549194b22302a19c6790b814f46216800c89cb3974386870f09ca4e9e94c8ee4a6cb43ac91d53198a5201fa930c52900211826a4886050c114076386870f274e28d435189f29dcb38ec2f544e5962e139401d4e3f859e0f6271dc70d0e1e00da6e6cc3d1b5a310a251c109293e128c2ae8683094d1eb600881590cd1) (ReplayFast.packedGroup 6 0x2f146218109188e1d8c76f9503055253749a24edf987a2eb4a6c8ca526ad294ea75810907d22f14a728c47187a04fc385880911b63b7c39c8bdb17260f84a888b7714d6294c64287e9175a21747e992c31125544638588090e723ef41028c930546149ca7e550fa37e501c331550d933a4e2aa85ccc91355540620088d2a9d70fa49ac54d190fa527650d8a2ca77f207c1038738a1272f2c396c89f16fd10ee3d5813f0cbe2c5c331949d277e3e2c320811d023605dc139872d11750fa6a7294eb25d204241f494f10875314e2c4853287d35394974909318a60fa43de537f98722f5c5d4866516e50fa6331810907d24ce29a0cd2911761ce498cc2cf07fd368e6d191991c1701942994c53827e424ca7294eb11b24ba412f8c4f11b604243b187ab1c16314a90ccc0d19362d52734cc2703862d52629cc531c9b4d044544e0baa0610eea8493388553324c40f86890d0e236ca81950513f60c9c45c950105524664726425f827e236c75194d104be198c32f949d08763e2c0538e0b00ca38ec6d9ce690a65097e09f94d11d46236c343868904be1ef498c8f8b0cd210ec7058db288773a8ca8280f306b24984654803684bf22e445a868719263a8c46d81090f56082439c843b05de22443879219274e0aa49bf826f04be177c1b155098d065372a83cc0b104a303a21dcc931d46534445a843aa713353445d4e0b81064e226d9d3191b66189470580f6aa0b10dc46954d1a9a23a8aa81c43911a5540604180150a52057433454ff871e2cfaa75d4e529d61edc404870b02121ce453587ed0a4e424ca7ed01f0cc60b3c0bb8068a9d74ba408494eb26710fa61f485c0a9f72e74a7cc89f16f553de29387e688770bbc21d54f597b20f845c854f38b1a162423f807ea9e3020c04088669dbf216c76f521b8b1a486aa77c0a71c1619a42a98662a4331c348da8533243153b61618c84a9d73ef491d8ee50b92197c29388649f7b08247de42a99f7a1ce415482d4a9d306840d581309b674c649df8f8b098636caa73c32108d14cce99994dc8e8b1d1450b894f1ae55366a6c8c3ca9cb235c09f54e38aa619a2a70d4af068a2e72a6fc6630b92069c9aa54dd8cc64d542e442a98e1e0aa2a6dc70b26be1fa45838738a8e314b4a3854d98cca2eb2983cb29260e2c42a6bd0950cbd5356007801113714d9632c9364a9a7005429949fb93f600446d954d18d9206ac0d3949d0cd1533e0e1810aa93b4c64a4e54cd8866323403e40618e2e14bc03054cb81ce00da905c895241553269f585c8a98f295c4c88dba936b26d466c54c58b8a170481392d6a98718443058bf6a98339642d785830fcd52fe5c48611167d0e265be8389168552f617981e7048952ee6f08a4aa96f056c03f54b58c621702a59c4111e4d5296351920ea93f149c923548f97aa0e0c5c6547194fe2572a2cc593110151361b88346a86b0a840f8543386620f6a9f7c2f507ad4f4614883d4a79f09fc3e953c181da12a42f450e38022438a6e9cdd329054e7e64986570cb24c861fb829927a622441ed4a2b865a28aa983c09101162c6425984eaa60b07249aa52e780fe14ca94ac0170e2e4a52101c203052e0b5294ec04109d918262938b2a89cb230469184e4827f182409f9358991b1c641988c8ca47f210425d8740a467108c2128fd292bb48ec4ae522d811a023c22c521d8b52158a8d9d0d11d9e4b9a868c3d707aa054c8684ab38e2e2aca8c6c21b10861d0a868c29900d139f601980310e8937362938562939f070437c4609827e4ba2272c6830b9222ec057918c87d3172431890268487032c087419981e6130c01d413fa65204242728243027e1c2c404873907d230f46238bc5105a18243d5820504122fbc1518c930a4e407c99d806911ee2f6c0bb8dff0cc6295c34b86bb19ba30440cc8d728c1320243858b770c122e4c535889f0fda30042938683267518265e28c4717b637fc2048a5d1cfa2e4a1f4c109027e2024385873904860fa410282090546324c80f852700d2060464985c926710fa6084813f10121c2c39c84e50f7a1824404870b14d61fb42939093267504fe12184e502121d8c32193d7027e0cfc1f48c3d188e2f1462191b3088e23bc6159233048e1eac5f785a121a2295c52a8a591bbe28747228dcd1b4a167444082b7095a12c416d831312fe258c4e782250a320a243e950d1872623bc2238c43188e4f5ca4988c30d2e511c2008af3245a224c94e921d0fe222d443d865f21a228ba90ec7390412324c90e8065267548ce1f491b3172623bc6218c3d166a2aa427293d702121d8c3de8b77113e30043419079210217242f68631260a30448138b592926495468e86632206295c10b821b0dba33740c49320a3670fa46218243178a13946238c3d027e0cfc9eb876317b610246ff8a5714aa296452e8ddf12b639144888dcd1b4a2e4c59a8af115521d8c9c583e11ebe0ee45bb82e103b60a143d5822517de259c2ce84b12465293664988ba87d304fc27293d7048604241f49307149a295450e93390d0617249f5851111322e3c3e587f107d21eac272930711de090c09f876326721a0c08485c111324d4c45d845f23661a5c91f82130bba33ba526c1092242524c2008697236634a445a8a4ca72b287472287cb272331046138f7510f546ce3d58109272222ec1fe83fb243a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c7e38588090e66551439a4a5391362e921acd56111aa05e447488e504be529c38588090e6a294c1ac910114d61fa441180752691294e474942914a6550444f8ff094a720243858733091e23a4aa08a53208a224c196910494a755047488a572abe54aa1acc3a50c7622ca0bcc25f06b205e431385e70bc6294c26184c72a96529a0ccc89b17f505e647288d511d2239c1ac80ff03320e7412f88b30bda18ec0bc93531e3e2efca008c3a9e3f0d640cc839d04be22cc31d88e711ca235447480ff0bda05e4880952917762edc5e0931517651ec62048dff1f4e4e2a0bccc13187e2bd459c8c4517ba30b46248bf1104a1dbc2598a630b421ec40018ddf0d421a94518817906220c2474c472d987e528c3b88b78833350a447288d511d2239c9e293d706b235bc7488a5714ba26444888f1f220206646d191711f162f345cf8b850cca36746c3872d16d13e2e2f7933c8333239446a88e9278a4f5c7488a5d1222295c6b783592202368c0cc889f1709066647488e706b2235447293c51ade4404a53819927ae3a4452a8a1d12b6295c4c886630cbe04d496f851107760f7c45d87f11a523c2c0b9937f1d62480a6d1c99117962e0c5ce8f9329ca36746c38bdf0e5b032c71e43598332239c47488d511ca218c12f94a70e5a1734331865f2a72144419f903901963e2c05380f500c605dc71d88bb11261fc41a8832d06b20d6c6d188b31dde0a9c93085ed05fe0c0488893d71ffa44049eb8f1d29a2230c52b8a55128628747859488a9a3356ca2b8f0b0ede5342888cc03187e2d6c6228bdd185a31245ca8f0b259a2a1a81cc5e7207217aa396d42911ca23a4473956122022354aa081990e5a4d9c52a8a5d122244449a1472d88121cb2ab2d24f16b9444650e895b113e2e3c331865f026a14441dd91111e15558e44f8b3eaac323549e2555f99ba227caaecb89167e2dec06b8fe4aaa711f438d5539aa725442a1fd43f174d208641088bb02ee0ffa410c555104154b644d8bd2a9c3226c611520d91362d420ccc8b519261a1c47388e911ca235412f920d294e06647fa80752aba4d4c9e2910128022efcaa7952ca80354a48a8c89f17f50666a53920d067e22d4649866b11ce23a447288d504be50042e6955303e6081c10493c527ae53845df8bb517762ec45be8bc316862d8430381c3016e0c443b88199176645442a441998c46179c0cc85e2a9c344047fe889f17122cfc5bf91a916ba102498b5401a5ea4f149eb940126c24bd49e29401113e5502a00cb8517122cfc5bf91a90d46469a906cc93116a1a1c47488e511aa097c90694a72aba4f1488093d7269350a46b78e9114ae29744c8891126923e4c44f94009f272f2c5c18f9329c155761d282090e6a1cec3869077093d556e31388b2a41b235445a8c9311ce23a4472825f294e4834aa98209074e4f14777955b177e2ec45cb8b611782553c7758f76aab74f149eb91011ade3a4452b8a5d1322377c488937f2686553c6439465113e52baaa9c7350e761c346b186230bce178c263954aa41b4bd4aa995412a564f1444f8b89167e2dfc9068b7aaab310244da5557913630daaaad35d1805554e5da8bbb176e2ec45e38b431d0e2e5a0a3c94b028d55466f18f5caa970aa4a778e670a6638ecaa5554faa9e1ddc3b78b74aa9f2fb43b88b64aa9b2e8c3328b6caa97155439954e5905a1dbca725549a73a4122aa3d53b06ea2cfaaa2d39d2a87506458387ecaa832fdc5f98bcb18062e0c5a484092a7f41047b2894caa7b0e9483b4d9f86ea367a282c4a90b261412a9dc36b06de2d12a9cc62315fe179aa6ac3a51165097e12f94d50d0622ac2e286630b8205d42518c7b2859535612f88d529a954de619889d172154d6604889d170954ce5c587f3171d54be5c58b5d1d2a2dfaa6ac25f11ce097ca5387a729aa54baa98c0f3151554be47487a10f521e9c3b191011e3e54b69e2882d2a522edc5b08bb317762ec425985a1062231f663e8a2d110154a68b895272a5254ae5c2889f17e554a66fe84b30d463a242048bd0aa4f2f7ca92c89f17013ff65da8b8317ee2f2c7fe8dff2a473d9482055219ce62e2aa8fcbfb113630baa8ec3110fe63aca770c7f31dc1546e44d8bcaaa33239c614551786e63792a8ac89b1865544e1b683851681293e527915ca58f100c96355118cc6197c58b93a4aa0730cc4168c36a817020ca0554f1a7ae209462254eb8cf218ac2e0400380061d02a72cddf12622fcaa6ac8ab14a54f8e00694d4a437077c01c4a5394a6179a90bc1c302213e8e00a80f69dbf4f8c5da4a538bc62c5c1544867a3062e5221dcbfd106e300a1f4c36d17250aa632f92170cd1097e1f48a53188653ac08494e5188e04fc3b188d911b630ac5ed82a9048e1eac5f7825f29e254246008edf2436219c6fd82f705e210ec64988b9116a082416a4edf8c06168461e8825166a2bc45548c11126212cc50b8ddf1a3a272c71a8a310d4a1a8427588810b3a0adc4d383091f461be212fc3e9027e539452988d91856311ca7582a90f562fbc2d0824711b62f6c61e8c43104a2cd455487632a02097c6088c57126212cc5088a171bbe256c4e58e35146213ac43d859d056e269c3f886f90cd6198c45d813507be4e62154c3e929d653945298109055253c4a84934485530fa45bb94e529d604fc46d8bdb14a6) (q (ReplayFast.packedGroup 6 0x114c22c83df0dda241c45d49d7a94e22843c1867d13ad406e84386f8949b272480d892a8cfb208c47288d5149a31249eb870b101219f2526c8d511ca208c38e8825105a497ca51870b0cfb19f43f387e9273a0a641508c948cfb202438588d50f4e3e2c399848f093219f49238a4c93af34fc4eb933ca9cb43ac1525201a4021ccc39d850f059e0b0c8aa870d235600d24ebc8d513ad36ae205830908b1275ea7289d714ae36ac5ca4d858b42361286ac32b06bd36167ea888093af337469f94a711421e0caa3886f11aa53945c48b950bde1a8c7f291f50b9e032c5c084a90f4e36143b88b5d21aa5574195839b1b7e39741b08231045a1c34217957913ad361666e8b890d4647d45c08a75160221bc6ef8d8516ba55ec59f807528c955ee6ef85ef19ba1a8c2e784b909763f9406886b71a761d0a6c2ccdd17121a8c8fa8b810f4e17bc2e784a91fca032c6ef90d51b0a557286ac3a5008e18ec75890d50a1a389c24c80830b5d55e698a815b0d120324056557789721d02780c4b31e014a16942810eaaeb1e845205547a9ca23945c854e5913e34fe5fd956b1a7e295ca728bf71b563fca69fcbfb2ad634fca72c82d1fe723546014d3f932222843c194a717f655ac4378b8317962fdc46a8c0329ca2f7c3d38d3f0ee22d9caa38a5b14ba38d44888ff30bda4bd41d28075008e2e741b58d45244a084c06592831d6255ce0408e269fe71a8c66e899115a22c5454495690b9e3fcc5a484b900ea552c5ce55698702070c37b887908b611641f583ed2967104ca5955478d4647ecaa38bfc9a7f529c5fd956b11aa300ca728bdf17ee1a8c6ef8cdd13222f2c5c18b15151255a45b390972ae201d45a492f50e861d0435b85d3043634faab8cb6706fe2e74a578d44aad3529c450878317f655ac46a8c0329ca2f7c5fb86a31bbe33745e5957116924bd43a185d31b96084c06595689b0b36146df55719806377c4c88bfb17062c545448075173a48fc3a084b92a9555be43e89e308b555b60e18242aad723945ff55699b7e2e7233ac675037f06fc379555f94ae28c4501955f0ded559e0dd86f6aabf232422688809b7f0cac6df554b881e0dac9725547a41e23245ce840106560e6c76791b31dee0d845158c930a4e468401b554596e60dfc8dd537d861221f287cc033005e00c487c5141a6fa0ccc0ad9140aa8318eca6ac7b329a954e629787aca6fb217414f937d0e2e14bc3f7553186c20d9c1cd8240a8430dac4c88cdd227a45741a394210b9d54a646288c10802208c6464da386e635123c1c7831b462e4aa68c27d04f20bb4122504d83860dd46cf898d02152906385904c8f0723a46d18b8d1b462df46d194d114822e140bc88d511ca1a5c5c88783172a2e245bf8b5d08125174a9494a714ba01d4a66c91115c7493c59f478391ca23540bc8b910db23a041cd8a2b0d2e2e545c48b7f0812517467885ef14ae296c5c08cdd1c6a53343d98fe50b9e2cfc06584a903860d941b086f70426224419785930f062b8ca90848f0a12096c39b4a419b4629045c254f196c64dd45cc4a419b4605e4a6888e511aa35bc34b8b9517122dfc7f88b9116f633c42f78a4117022cfca6693489bab372c6ea8d9ea9a3368c5c153638eca3a545078deaa023279424090109b47368c9b152b587324ad2a51cc37101231126d1c8e71b4550b63b78930a2a337546c94da3a2a223a46d15361801a0044a514da3a6c250b4472889f1b45533631d80470f663cb436e81ad03463ac2a55c00d0022003c4ec4da38d2e2f2c5ff88d5180610249fb954114ae2974a72891117be368c7af863b073a3a7c5b354a3801e289a6c6c7f31b1952264128bfc8ab7156c2d754799e4e1bda928c82324a151d6203938aa85b05e49b15367917a4d9a0b0c01302c11c7e307871ea803004ca0053e186664f829dfc683277d4e0e3659382934f02344d34757886e1d5a6e0c1af1b814c8640893208ed31da449853a989a24ea29bac77126ad4bfe38b92fea4bf21bc9ba405980b2497a8f8c32f23e14b961a380dd01b64b923a7c74f0b8150a69238a50a48322f4a3a4a4f86d6293a678c5f719e1058692081609fe712ec7f95401865e54c27bbc37f1eed4f86448947895bf162456f53bfa7c244424d3c01d134d1d5e430875699771e1465d528b9ea64a2a6e0c0811b8149f60c1927ca5bb41dc96e515b8bde456a8c6c76b23194ef62df942ca7531c4c9de52cb802e4b2a543c607150d484e00b92129fbf19b47ef45f18be235ca9bec85d29994dd639e94f0a62b4ea464e4d519aa246fa92fc2d324bd36e638a8db8a3371c248cd4f218e1e3c8291cc5f724713ce611e8f38900b1c644024d6f876235ba901c4472a8d455638793bea2231a0c2e050c991424322882c58b26e92056384881487930f249be503988ea455202cc2d300b10d66644891b18d20d6447c4ffd91b6312a7f0c08d011e116a7c5c8091fc138763528d7f83761bca1acc831043f087c3a1435190620b943a142a9907609b6111874284071a8c754417991ca05e412f88e706b2080c7c5426797ca2f245c09041168d080e47388e90c46179c2f188b30552130c72c852706a235fc7e3925d02320e9c57f826d04ce198c64988b9116a080c16a94ab0fca46521a8c70b1012387444980a906a2078c19a435982f20d6412f8f8ba94e) (ReplayFast.packedGroup 6 0x10b47184cb5a7ae178c254847b1e2e28ac200889b087529be9d58dac887730bc6188a131b590316005851d120e03145fd8bcb17f22ffc6018bfd08761fcc3b28a6f173a4d7420783a5276a556c52c87b31c8a34aa537d57d1fea03b4537839d0d963882062c51d0016241c062957d2775282661d8b710fe63a524eacc3923aa2dca138c36b06e62d72063c89d16f5031628e800b120e0e94aad87b32aae54b45378863018a031c00b847b1e32178c06586970cfe295c4c88a53081e2752115cc930cb222e414883da819322ec2b19246818f2244aab952d0ec6218c38d81e503de031c34b86c70d9619fc00791b514ae17a44c880cb019208ac6498659117222d417790ea845754b43338ebf02a6074409982710456100452989d58cfa3bea064c6970cfe295c4c885110cba03241ee826b1016100433e480baa662e4233ec36b068d09ae5d28ba90fe62eaa063c5e30bce560426b80eb1172021422183d4818b4f5c48383a52ab61ecc537876311260cc478b80c50d2e1b2ca4b867f14aa296450e8e4504d61fc46a688b501924e4406391070a221f34099866704fe09c413183cf05fd09ae1d294990d12324c32c80c703a232ac18c93b904d604ca064d3d70cfe29549ca8a58818b0cc478b85e30bce560423c84cd01d63d4c3438c93285222d43348319079e4e5a005c51d120e0314448870d0e1e002c78b8fc71016056c5fd8bf717962e0c601843b0cfa1a5c36386cb11824d8452b8a5d1322244406490592ae103260ad867d0d8e1b2c9b08b83169227545ce8cb5081e4684773853307be207445d400b818a1c3c38688910a3a241c2f686270c46002c06486870d12324c6b192471a5246ac45582c30e7503260ad8c9d23421b1c2ee8533015a019406449eb84121cea4eac15b073603cc57980ad085a10bc06486892629002e4f389f3003227ac50489d100fe01f403d89d513b2002c0e185a10d2e349637b8d251d51202e062870f0e1a224428e89071e2e056c33e86970d8e1b2c006880b20b23f1c1d38a9311664b6c3b180cb1dd62e5461f8bdd185a2ebc5bc8bf116b60dac10e8603007e02dc8994eeb8cfe295c4a18991136e4c942078eeb068d3f1e386870f1e2e056c33e86c70d96003444880e725b602b477787a7024232d48d08e671cb23f1a82cc15b2afa03cc21680ad07ae0604064480b920e1474062870d0e1e3c5c0ad867d0d8e1b2c006869711223bb41b4839b074a32d48d090af101532d664988b9052246aa405c15b11760fe406480ad01964f0c33f880b14ad26de5bd8b9917462a1c5a0480b901653e233fd0590cfe519a405c991244a424a33fd0591d52521233ec5e30bce53bc2c28668818b147448388931cba0cc419980c517f62a245688bf717962e0c5ff8c03144e10ec5ce840f06d6230c6ac8a5914b62974a578e451c6a24443d495892b1e56442f686270c4654443f88b4906361a5cab4887a818b241c44983330662397428e91750cfa189c31180c510161b2c0e9867f292e561c34b94990cd6324c32c8cab08024f0c82c8cb514b6553c71a8c25187637a45f4467f86660cc44f391ef0cfe00644db89eb141227443b88f769017188ca88868711563e0c9c2849f0cd211cc9d2467da2ea241c72e889306660cc428e8f172b161a5c36394970cfa19ac64986591956202c20083a7152622cc3b193c3196b416452b8a5b1bbe38d49c694f9264a56546f4935b17d1202e483851d22ea397444983310666562c34b86c70cfa1a2469486870b5e3c5c65a87a7091e480233ec89306660cc478b8e5d0e3a52643f88d2902a6199c73384791f0617a43b180cb244e30fc5ee8c49175e2de4a51867d1015489e9eb9227264a4b74acacc3b17222dd47bb8c40a64b2f545b1932517ad4b76907840f14ae29644c88e45068e37241b58b5ca44f2ea45cc8bab20522d7a65ad175009a241c449833306623c5c72e958b292e1a5c28e866b0d0e1a2464994290cb2031c87e829107b24b74095840106d2032caca8c29185a32d45d192271ab15656aca9059187e2f746248baf16f22fc433e954f068e398c7228992ab2b295c52d89911c6a0d1c5d58de917355266a4c88bb2b27148c923558b9e2e178c2f3958508e611e40758f830cbe19a43448ebf03a222b496e5175920e224c1998e5d0f5256243138623018a562cac795110d96074cac88d2907f245d2ac8c7331176124c923558f8d12324c694958d84121cd2ac5c04b0f520ccc198803900fa22bc94155898f52224c19983311cba3bb478b83a5018a561436581d301ee17a423987332b0f34a445b88b522e956162f185e708f22bfc3345583859e0842ac0c5e3162e197aabfc2f104f534560768d148a3b1474a53557d86563fd4076839d1efa1b1c7f38a8aaaf722ac9415579812a0d8a9cfc33106663c5c297939f18f622d4877539f80c24e7c7174a6f8c4e3fd40768e5d0d8e46d42f4451d8a3a1c2c404924714de22eaaaec65b27a555562498732920f23a448351bb97ae39a48dd55538796199caa98892aa8f55549ddc89b210f30bc6198c3716de1dc49b55059a7ae2322814c3111d65202e9ba8a0f1b911476385880b0a4e50642528e1f20b21474334815b205134fe39c84a30e69241e483952a94df324c14c93d32776196e32d83d893af1dbc53749079a7e275c78e46ed8cd6))) (q (q (ReplayFast.packedGroup 6 0x23a40054e2181da0e74abc8f7c9c332eecaa68bd09c2322441b34dd3a7de0f6a4dbc0f51ea50d569d2866883df0cc481940b7816e04420bcc17917be181c5a341798c06183c5a4400b91ca4f141aa81ef001605e434b8a3b14ae26444db4cb58a1a142c2ab85ae936f44044db8f1d105a4d224dbcbfb1dbe3e4a1aac1ef001605e434b890706aa188c3d9867522024f1451d8a5714ba250c4c88ddf1222358465a9521136e0da44594cb5801607bc48383550cea4f140bc86cb0d8e1a5c7778369196926de6e98f1d149612a42f480cb136e38261a38f5d289132d66b08a3b14ba244452d8e3514ae440465a8dd39dbe2f2c5a48b83207e2ed265accb50c0e558a65ac991128629b444f8abd16fa2dfc59f8b0316f632d48ac81c305ae449c1f194789477504c51d4cb596fa405459f4a3b9d1e4fe446446758f6617761d2955a86ab07bc00581790d2e28ec1aa85ed0cea177400581790d2e07bc51d83550bda19d4a348cb511362fec76f8bcb17fe2d2418d882d1192070c76c4cb5985e540c6198dd316a119d63d48cb51ac2091c33a8e112786091c33a8e111e1a382452d8e35087538465e58b4906ea2e72704cf0d14b239149eb804b048e440433a8f1d2a4a0da43b789d71d4e49521aaca3b03de241c00581790d961a5c7088e1906aa12a42f480f71afa382270cc2471dda0da46b08675a2024f147868a5d122219d45e58b49173a2e0c5da81c31b0d19d67868a5b1c6a29647228a5712864f5c78e95630c0e3ffc33a8f49087654943b785a10b3a275c92a8d25056e0b6c0e1891c887710ec5eb4e11801632d42ee800b196a28ec0bc81ef0d2e51a47088bcb17fe2d245ce831b17be2ed40e18f030c1e3b62708ce1117aa504461d8be916a6070c52d86030b424a82708d515105a4834303889b1ba72f4c5f394150386168476c4cb58f523c7a51dc9070c4e177e1d285de8bbb53845fb41ef801605e434b890703de177465a86231c420b5c51d93c51ac2374c1b48a93294d374e84991011ba62fec5fe8b4917062ed40e183e12ab1374e9eb8f1d2926296452d8a5d1c8a38d44888dd30812227cab28b3e9ba729f45628b6116861dc41888dc9249e070c3038675110247742098f269477188c076839d2ab628ec27d85e8996b17740f78907001605e434b8dd30c4e32d26e9c5dd009a07bc00581790d2e241c51d8cb5818a32d461f8c0317ba30b46248b7916b62fc45ca925f007e070c30380b71cc628e44a4837f022132d68498cb51ac34cf45fb4cb5a20232d45fd8bfd16920c6c5ef81c30c1e349265ad3d7018a524c52c8a5d1c8a24445298267113e398c5ae4a539766398c5b04a3b81da0e74458d401268d177648385dd0c4614722eec39b120e002c0bc86cb0d8e22c431385dd009628ec3d494a6947728241188e1106c92826049928291630e6c2efceed294d07be48381ef0c46002c0bc86c7294e1c2c4048893208a1294196852f1e2d14761cd8e9e84870e74aad41ef920e002ca5381790d8e1c2c4048f1f11261294084832d0cae1ce464a82cf203d0316aa78c3b16e21e245f440878cd24024331400b8a3a002c6e980c528d207bcaa389070c46547c31385ed010e1a5c33f8a5b1c6a177a0f7c51d0016241c6e980c50c4651a4a8f86270bda218c1958e5d03de34d4a1282432a5a1a5c36385dd03323afc92a821306ce3f9c21694970e35090e48393d72a3e226c69a8bd3184630cc5b78b5117ce00fc0e1838b0b42398c0018a310952250c12185ea8bbf0664a8d843b11362fdc5ff8b490636070c692443b984e39a47ba86f683332f4c6118c3318622d445f381c30b423492043c9070c46189c2f68dd32a2219ac3438c930332491c25480868333177c9eb822b2a3606647c287411ac210ec2078a6e8bbf294c5ce443b984e39a47ba86f884574f5c6178bd318662e945f3840f0ede10ea043c6270c46012c9d285eb01ee02040d583d9293628ec0438245116107be72e839b1a5608ac0f786c70d9617740498dbe8457188c2ef91b508f636fc116807e83df0e6c6958e5d0c4e188c02585eb01ea3d4c0f7847d00fe08b4abd41ef8cbe164434385b2818b14740058907018a07bc11586970d9603dc2f484a906a90d5e9eb867f14ae29646ef8e451cb62f545048c3886ab51a433f8a5714b629746ef8e3512220d545fd8bf914962ffa1aad3d7113630bc54c8ae117a6308c6198b8b16a21d0430395688457179cac28aff01ee19a43318083201107be062800b0a3a218c483832b1cba32d41aa8e21085a0d5c2f09469284a241c7108697009239740f7822b115a0ca21abcf1903d60d9a194c50b08ee3862115c42d065622cc86a876304260bcc1ea83df261a08ac5ea925517ad08ae115925526d908ae9eb8c39171e39a43a1950b2a8907be9eb89071c4210b436386971cba0cac3dc952d236a22cc2f4822b06ae38c475f88c114aa287477588bb07ee0ca417f81ef2aa53bae3f888b725253afe6138c4117d62d5438f8b729c6334d46118c3318622f9c5b78dc51c46398a1aace5d0656178c23d8f1703d607bc1aa84c71fce52e41ea82cb06510d562f3832b0f72560445988b906aa0f5265ac9071cba002c28e839b11661d8c6958e210bc612a423d8f171456100465a8bfb180629bc5fe4cb5996a555a710c6c70d96003c9c14d2b8656) (ReplayFast.packedGroup 6 0xe66f886cd0d9e3ec48d58038a8ff197c64e9538a08b1c4c8224df1a8fe37c4a58c70925de3bac4498e852962551619993249be351fc8e686830cc6197c64e81591be254e68ac871518ed35de0e38d76a8ff1b3436791ab2a5a235ca3f552d8d9e1b343848eeb0e6e3a5c24c820b29323304a92c233259151fe46d911111aa1afc31f86830d9a1b3c8d586bf11aa172405e8f15119a48f403e871327761d6c06482330fe24c0ca3f8bdb112a2f4aa3fd20b186a2f9c611838d16dd2b6e64b88550e2207bc8a0833328fe2b6ca4c95389d2f1b343678e96aa43029419a47ad8e2641143d64039a6f61a0c8d08499119a1c4c01c875eaa3f070422a551b86664d92a8acbd117a62f24a88c77b1b51542e46981a7010e19a4a7cc4791de553be26a8758a9cb48dc8c754e3865a4c72a70cd35297321f4a9794b7913a4dca92cc235250527ee92c885f0ea603a44fd50eda1da32d2a52c32b26c952861bf8b3ca9331b343678010a92f18cc76c4a0f941e40caa43ca2f206551fe366885b0a5a51c43348717296d48de0e8817b246d51de5c0889d17cd51b659f889d16a151a638592069bf7005400b83351ded28265048dfb2afd0c66149831905fd512605e85c6a8534fac2e254259c521bdaa0ac4b30b4231f2a09d0950fd6425458987eea823283c7314e0b8b924fac061847d1c15500658984a2a7df455c1ec4cff99fe1722780c5fb0ee23c028b4c85922d13a5e26a84989987330c7c1820b00ce127a707c2350736383c74b53e397662f0c3c48b60a777456423c8498a77321643f753a9868a2eaa9b7cebf17ad2cbe00b800f09aa218459751ab8e2a0cc4007936f10c246aa9d2c2331f054e86466923ca39b10cc8e6535d91aa0be2896c5590b5d411642f84cf0eb10ca638484cb0c460ca42f488b302320122717c9910cf934f622193ac85f3002c9ae82f89927020403d833327590be647488e505f1129e2c5858f0eb10be6005947d0016520c9d282f90d2e397425380810d821b2c0ac81af00f634f44348e2f225a1e3c3cd84a908f2256434392471cfe09fc64994689a7b411469e4e2f9cba0be49d284a70d961b04005948300f6020434b8869241a1d6c25484c508f208fc8b889592b1e19ac34392471cfe09fc6498c13185a31247b68bf0992745c4920952114ae29544e38cdd143a324c7178827197938be7178bfc9927173c60744a78016224ca4182f92772129c47386dd11564e7a253c00b05f2520c9dc946d2742239c36e92ad275252842538cab07b2324c9dd9246894f002ca4186590cba526423f855f094d4eee2918666a773239c9dac6dd255a12629d6d4e507b94eae17882ed0eb50bde17982f70eb54e9617c800b010a51fc2c5858f0eb21e744498e5d23c54e5e6098b95175e364c5ad5395913a30ca8f6d1ed17fd4e0e5f6882717d54d867e58c369c67056c7198c9c85f3239417c800b26bb1c24a534ab18fe62dd2392c3a3157d0d56413865a85f32ac417c4295852a0f6a17cc35505f2520c449872500fd38cea718e32a6932f747c08b789373126404a8cb90eb50be600582f90e1226e217cc355001651f417c533d85fa21a28f7c8270fe6196e3e593ad11850be6a41933d112639741e786630cd21a2432d946d08f247bc17e82f90ec1196e1e688e90cb6487c03d9142a67b4c9444992dd079e1a24334865b08f248321aac8e506a94c9601c803b0eb94b7632f866302b2126423c803a9c5f309c6208e2f18614886264922098df133c637529397c22f945f691fb17d5489e38987151c61486e90191d4a41b1d743ac82fb10d148063ce82330eb926e638892010d0e38cc4dc5201801632744dc51ef90d244b28f6c82717f93f8e7f18c2ca3ab103c6ac51ab8eb608e40f39487247945d65c49107913a308a822c687248e324c3448c7b0532557271cc6a31c71289e1cd8ee893731c543898a27113626e21aac355294d38e667494a49c5f38e45f5465b98f638ba24cc75d1bf61d621aac00b0e121e3c24c8e5d25de224c1998e31255a1d743ac8355242608cc2c4852f10d1130600b91bf266d1266005878f0e12196c0418085215e456482284c92496160c8ba91072442327424c84c1248e3ae28bac7092b1e197a822c0850e124114883865ea2b316242c28758a20f1a1c9238e5d232d42be3ad858d0eb9411638492cb2b1e3274331865f02a614b49c28f1c8cb7002c3c78709208a441c32d878f0e1242bc6498eeb2267123c849d3e11125196e4048f8b212622e4535865b0fd9441e384958f215f424c33181531a521ccc9779336a127202480f87330932491a822c00b0f1e4114849800b0f1e1c243438c931cba224c775849f26f6484a849c709193a198c0a98d290e6a1cccac8937b24361d7282cc8091f165524399504580161e3c38492cb2b1e327482294b1103e5642822c4d500721d72695c39b1a5540ce3b88dc8a02b044c383400b91ce002a804c70d0e1e01f2260c4c1091e01fa4bac33312e93ffe207821d105a35627fad477186137c66f893e29fcf0b441074fc781ae2d127c9c0171f053e163858299101a1fb278eceeb0e6615540344efb8ede29ba775c73705a21cca76fc081010654e276cc3a51dd9002e46a800a9d4f0dbc6ac4e8fa3da4d82550caa115d22cb46454e5b95322b845928c8a9c6300ec01b85ea8017)) (q (ReplayFast.packedGroup 6 0xcac085eb0c362bfc0d280a70072542484a9351270900e6341865f0cc649ac9fd90272249000e5f78c3d188e1dbc62188251856168459a8af118ae304401c84b314c61fdc3fa8003142e377c4e58e351462138c4eb8e6309020c244d391250dee2a3c81386a501fe3a6204bc683012d170e6068beb0ed230c2074c70f040e1cd204bc8d70e96008c092865f162e198c04b95810bd6186c05381a51ea62bfc63b92610b1246649358ca9212a542204bc8d5024a008c436825f01d2170c2408899287a2e045c28b8f1722025c5c648e39c9a222e44c8c5c910f34a403488bb059e1cd2436c1250e96198c32f8c9d02a605649309553104221b41e288bb1a524ba2436c3d5248e147c8c94821879632dc45d474b91ae02142d881250cbe399c04086630046235489294dd02ea028c97495471a52402403e87390e6608143de465d83763f522e1c5c90b824fac31f80c1017a222c78e412591ae0492141c6cd02a606043338dd3293214ca092c683024905ce21b92b4824b05cc09288d50d921afc62b8023277e236c31f82830902170c5f78c11188630ac6238c3d09661dbc2d08d9114c5170e46a86c90d7e315c34b80231132453a141c5c927d6030405e93411a521c3438788bb1d064b9a0b9c1250d7e3c54364802311aa2344977817309023ec424a91a113ce00644f98a3513da276404b89d082e717242e0863f018202f469495470192554c03e865d275904a677890d727123c22092c02311aa1afc36480e9a5d2310c6238c350fe600e65f78c11188630ac62383071879008e011803901d21b24092868325a21c4463c866329be069c3a789b8824b00e401186c925a204a4074c8550e221b248e6947119424a2a01cc0e900461b2409280390d061c24449865f0cc64fec43680ab29ba4ab4a2240398e12224c36492ef066638c424a8039296104960748023024a1a0c751870911261b2432f86630b86537c0d380ab25161d3ca9c412582e600e6341803881d31a0c01186c90cc60a0c32f909529ba06942f385ed01d20492141c02301d21b240b9885f1c66489c341866325ba05648d541738d924734650923d0d0651fa074c68300461b2432f8663212a00e40748751288a4cca074c6c902e500e636486630cbe4734aab4023804600e433c86bf1a2631e48df92d1034e135404a8b26807303a4341802300720a0c9688d5110aa1c4463c94df09aa1d3c3ac42838046325c42a871100721b343678acb0506313426a94230e9e02942e440e9804600e407492d10253354482b92d10d06537a074c02310aa1c4401c88d50d9a1b3c9798acb01d2238c3cc874b02523a5a3a5c8550e221d2c29784d5164e0bcc44387e88e971c4477c40e98d9a1b3c011871110aa2b2c979803911aa03a49ff849881d313542398adb2221008e410870901d2008c01c868311b6197c3a591591ccd208646c8683104127e63c28be6904300e401180e911aa315c09247538ef630d20aec7130e2a01ea092c65f212a198c46a88d711b64494a8488210146020ca8580670a66208c00b871308f2224c19a8c75024a202c44c8c43188e1fcc61a41259a6a4c0c092932f26b104965228e4529c103a6341815d0e9e1c2444980230072235432f86630156537ca6e85c90b82234c0a6875310da01ec074862d018503a631f951b024a03a2436c01703c6314c2aa87388e9f1cac251474b8cc653740a693408b87197c04280811cce53720aec8d70d0623640ae4173a9be234a0aec8d50046197c84a86630072444489288db2666537c31f80a3024a05d4410808311a6019c3a589fb1b65008e46b80228253013400a871327763bcc3ad93eb0cce11cc11e85c302ba4b7c1d4863f02e604a2011c74f05061a0c01142838d9a1b3c59787092a5a125474b40238e9e008c36786cd2741008e46a86bf00724efc31f86cd10da1c4c26a874f0d9e2cbc34b85b50c86218403e88db0ebe026c05e8213046608f48928cff009a34d496f84810942231c0a8853b117643f41ef812906d24de40118bef188630ac6238c3516ee2eb45ed85a10fe6397c0eec9e314d1008e9bc8d3518ae22a45228a3d148e292463f8a651c6a244497b95490046509c9d440239392430c7228f4b2ab238542d08023095640ec33b89f713f2557447c805705060aec0ee555d910622549b9555997922e6c5348b64aa932e8c73d8bd090db1d3c36786cd00723a5c24c93bb08e653223a7c68311aa1b343678b2f0e9e39bca4c800d18c11d3e36686cf165e1afc01c88d52a921c4c38494010e9e01f443685c8aa93218436686cf165e00e49df889315b640aca8d86df014a02ac67f551b802a0cd256dd10508e611e4a64403995b600e2979c6cd0d9e15e2637c4332a3601f201cc8d700725524637870925de1a0c4498333239a197c3318c7702b200449794c6faa9231bc84a8dc2aaaf32740ac926125e531be63786832a9200e432f8663193a4bceaa988930e2a1d2c97388d30aaa4bcaaa9c3310dbd31beaa491cd0e2631bc00881592a9b1a0c33155498d9a1b3c5978df10e12224c199954929321b7aaa4cdf10e12224c19988d50d7e1b3c3668b2f1e2a01f434184950b92170431f80c12a8f34a445d9593019137c646a93b28f5b2e245c88da7170100e66f8954500721eb2aa2c709092a4bbcaa288928f5b473482b90950f59) (ReplayFast.packedGroup 6 0x2cbe5d583711721175648f891b1202175406d90d895b744648624acb85860a92559c30f0fee21f2547c1531a5129461f08405050e45e47af4a359e4e22024fccc63046a27b49588cc093db08d4964430d8fee0c3443e45d5924e23e406d85d493471e143c38b6489db269c276477f8e2a08bc85747798ea6311c619877f17d91d4e3bc875317dd25d638491b892832eec5d1840317a11de63bc89f8919b331410480688d4b1a9488f488b86ee3162436c59d1b091f7e1f18c888fb31e3c38484988007235400147cf8e221e748b447b7984a1dcc5f246cf9e522f4a366c89d17a51b261f08a4e818f031c5d246bf8b4212bc6d3865d0ded1a0646682fe8007000c9a280032671195e18d8bfe814f029c5f48785187509be31890d283fb2c040fe8afc8007235c46c8002804730cc6118b5116de4dcc5398bd280072354001802309364eca011c683004609bc00145c398b631545c944f78f56495a18cc43725790496a0b9177167d008e36786cd0d92008c00188d50d06444489285ed0c6204949f5852f09ee236c18c870b2682060480f4319946a396405788db0f6e0c649748c2b178a2f6c5d68c11209a2d6218cc8db206a15e444987df0fb222ec0c0915707fe23440068231063115e605286de89ef325c3888855014a1b7c2bc942309ee2942011c8d90045136e0e784688047000c46a802309364d64001802309364ba2011c02300061a0c13742eb841209d2141c7910e123baa137d4b513cd099621993d0804723540118283185637c4341800309361b342e493eb04ca0054137853284cb000c24d85c927d6144446a8ff90c622d6405785ed18862f143648c11188e39bc36684db1c16455c29988db1176005c23c8bdb11a223343f886bf209a224c61e8bad04ca20947858231143a521c5bb410b83860dd4085428391aa008c7378433000637c424d828324761a0432c85c326ca0a441998e470cae0bac95d428391aa008c5c98e6f086630ac6238c43000637c424d8ff90b9225d42f68631015e409c13f82f316b2199c2888283066602840ab8dd3187a0f7c41288d50d92304434b88db17b60e040e18367175a042c4a08943143a26bc501914b0fa10a0e0018ff90c62126c2e490270cce144446a8b591cde10cc4ba82f3053609fc05785ed17261b246088c2b188e310c7e684db13da455c1418479130e268c5d68c3d06de209446d88bb17b61fc40e187cf259a042a011c6830045195e32b923b0006126c219900915663bac27b8b1e8b8710c4a5242eb8006126c31885c7017a195c36786c911aa10cc8048ab3240e2c7c3d584fb075253920abc7091125008e6f88003093617247fc8631204e199c3648c4f0d9e1b3446a88db11a22334011815704de14cc00a80170e1a224c19a85c32602446ca4c826504621db441282131e6e34cc454426f903a21b2132c49b0b923fe431890270cce2244052934109b63bd40318533002e0cd4153836505fe0ebc13782650e6d055e3c88d432336077c56540239be22344001849b0b923fe431890270d9e1b34977802329320034aa993ac80474c0488d80031be2234424d897505d60bcc13f86c90b923fe431890270cce1b3c46692ef159628d446d8e590a2202bc62788d5287a2b6c19980a106ce31541d5888b147e29145238157143a28544a380490a121d8c54780230fa5222e62a888b1151055e24d85c9015e3fe43188c4f02ad2b6e6f886c9189e000c7fc86310936172481386670a221b3c46692ef159623444ba827f287a0bac17988db015e23548ab88bb130e1fc41d5888b18aa22a451f8a45148e287450a894702ae2a3c3e88023aa0e20940114a8f96a62d049ab8b3c82af291c4a38c550f5609ec01e815711322e1459f80d7021925d64ba8a8e95971e44384919b274a492a563c1b91e4d2ace32c923b293631ba547c5c10b9218c481393ee94a3097c6b44a3588f23c424fdc4c508fd21b646d880d9d0622ea3dbc7b70092142235fd02b14a1136e03284971f99097e389871500f9055e5d18b41242e2e62011cba7299e2f52001c8d510da27ec01184db04be000c35f8a350d0646fc32f86630a4e05340ab8069101a03a44f64a3591aa21b49ac46bf8046136c4fd825f0d7e000a436c8d710da27ee26d800313e71d2c4ae49e7a122198a3b4cc070ed2308a436c02309b6097c00186830cc6236c32f86bf0a4e0534a87815700d231ec38c88bb01d20f7c16582cf212a224c81a85c90b8207a40618123113209dc866474b8d062044a3d46bf8d0654248df9057093a53f47c544db91b6235c46a86c90d7e315c01186cd09b61a5c001874b17de39bc6158c3d1822311c8a0885d09661dbc2d0824d09c61204341912522222acc9f5863f0a4e02f4060807d18f650123a5c003119a1a0c35f86c911aa1d2c293886d0c7e444483d8ac70e16407c3a789d98302221a436c00311aa008c34b86c90d9a1b3c35f88cd0e96149c2978c570b8621b484a870b1012224c9f986df065e31544e887731152226451e918b1709274644c8b8090db449405e80c118f601a47e28c608e974ba438588090fcd170e44c8b8c824b233446886830d9e450498a81ef29321b7c44991b31bee203c3f58667079622ea053c76d0ee62fb204bc5c3187100e63b989308007236404b81250046235434188d70cc6236c32f8bdb162e)))) (q (q (q (ReplayFast.packedGroup 6 0x3c8e25191109b1b018c63d8f230db6161c990904c8457019c46a876311ce23a430c84a9162e42ec749916f222219ac45a8f2920ae08ac6248c2d186e2fc461f8c450b42497c6c65057a7e24f4c23d8f1684574f5c1159057089b2304461844d17a21a745e7505794ae29646ef8e450e8230ec6128be9187216843f9887a889b103ca35948517422e6c1358ba30d3a1684759844d24d10a5619882949e53019c85d916f116a186458b84a911aa1d8c474930b209a4f5c82b801709ae162c66380cb214a2ec45eb8f2917a942968528a571322377c3a09467171a19f45d350a5918237fc18150579e2e0cd423d8892a09b37ec9f88f1681eb1e743d9861901ea3a6a7e2cb5b16a62d445ab8b431ade281a794cd6f14dd03d63d9879d1df21ea477a80f301ea438485d80650d22030c73840f58c321ea43d990951e121e7477c8ef501ea22b447388e911aa239434b8eff0db6021479485c50cd61a4445a84a1233e319c72e930b20123f14a36500997a63f3644e8b7e9f8b515452d8a5d1c6a24447a982671f662e447cd8b889f6741048834f5397762ecc7cd8bc29e5303cc02580c300ca018c250919f064a005c107827306b6224a788cf65207d3c2683d868320593be630c90cb198d3bd630c8ea31de3020c0d68ed781c24382751d21501ee171400a869109413a6e2e392bb0142005466394090bd13a6606b85fb13513a5e8b18ce71c960284078907b0db63cb42c7826124ed3a4e31994489cdf1fe48eb4e4d9386299491c4e47846a336a719c8131c0938c65ee83e1207e4d24aa08b5a9c330cccaa94e0b83e60cf26f8c3eb0702116c18788e5189136ce25684b118d506fe33881be9b23234495b4d6989f601324c6cd930bf626340854cf78e221e747074cb3a26a08d4931879d02364a0a4bccdc91c463a4226ac4f1093e13542de90fa92cb11e44abd1590a650c162298455060a44a2483c70919a2318c2158cb892071314247850891fb01a46948e9a9147224423f46d78dae000c36e47d183963b5a360cc47187a321c621413f800604fa18ec233063a09ea35ecc1d185226a460746a18e121e44399463789362bda2b2c373043a32cc6f545198dc223dc37085cd120e1a0c82a930a896b300c6098d3722de22cc836810886fb2ebc5e38b950b9a0f84201837c8837089c4b2896911fa01cc35084b50b9d0df65ca939716b626444d78ee686ab000c5dc434d8bc617a436886d3015200dc7a9885d19ed0c0e341868d17721a745dd42d1a9da4a520e2c1150bc905b616893b306fa2eb49a280031896311c34b8c431b8a295c66e88ef1856111c2da86830d7a17b431b83550ec617b40018c4b188e1a5c6218dc514b638d452c8e4514aa287452b89911856209c59a8aa90c862fbc3b785a1187a1bc437b870902da146443f86c10db2304431f949501fe0d342b281c506060b644ab8c890a7e1f421a6c1890836037436e834d0b16084c3af46c180061b1c2ed920c8acb2fbc57886970006304431f80ff1242159425786dd126614444ac46378bda16d40018c4b1b8a296c71a8a591c8a295c66e8827166a2aa432186370b422fbc1aac6170c620d5460846bd8d06000c888907b277e4b5c97e81751a5118de35e86f086fb4c0416888ef06fa4ce20c7c18f031a0d1a1bed3b30d2e18dc44c8b8f16f60df46e287851146317452b8b8119ba49c430b8631170a372c59f437d96f616d434b864306fa4f5ca498a5714b2296c6aa8e451c6a1b045c090790bda18c485288a88d8342c45c78a750d822e221bec5b50d2e000c3218b8f14ea2c045bd8b891fde371452b8a5914b635547228e350d820df45c088a90bda49c2360c60d0b42385435ec87b0dee05b428c437d86e20df49118b3f0c6249c233cd271170118de00193268a331fd43fb8fb286ab372c5ac42d18d2e000c168813f06aa14646218c4b175a311c61e867f14ae33746ef937516ee19e43b78bef1ad21aec35e90a1182230048a48b590c6e011c37f91868cf3000c34b8c4b0cfe295c6ef8991188630f45ed900f175a2cd45548a6f1ad21aec608923f0972552c5c9451986aa0b4434b80030a32312433f8a571bbe000c44b889917fe19e447b451986aa0b4428c876d0f0a2fa46b490a12655146634b8d690d76225c44c851927ae19fc52b8a591322377c72290b10cf22a245e58b9d17f62fcc20783772aee48fc97246798d7642849a64519800630fc6098c0324be02648508bf086ab0b4434b80030c8631449748aa915e22cd46218c4b175a311c8078bdb186a30f441287f30cfe29bc9088eb306aa295452c8223061e15bc237895b143a391465e887b0a7a14644e989790892015c874813907ca3a4a168c2d10e124d3c001868311ee1bf495793bf093a4b5c3a78153110d0b4697582d100064efc37e88f685a34be46b486c10d7a1aec33c869700064abc37e8fb125ae240c8d092a328360b443a9924114ae355497b920b186a2f4c5f383770bfa22a2168c48d092e4f84923886511760b1c16883d526e24f2a6b4c00311ed354623c84d49a67256c9c54d13a82237aa043c159010d205e40b888e99ff1c243c68758996f2f545f48e6316e131e6a618b490c0a2d3a63bd24d268531be70c8c2498c303843994007867e001a136c83104d931660f3823e989f2fdc5e58b83207e2d22626c21d04a5) (ReplayFast.packedGroup 6 0x3ade41290329d1f2024385904a9a671e4c384875c96070b341924aab9a52207c40483f91d6d24b640794f68fb30b0413b46af98f622ea01dcfd3001b00348524035843a356200cc141036e101c35780d51a6624b2008ca970d5a3da2007c6ad1bf9003600c94ab001e00340088b0328de2c0c37088e5001e0044006803b006a1e9c65a862f25c50066747928d001e003400888e500321f64555876f11aa4a6c41694808fb3003c008800d00761f64a564e8f801e00440068cad1d1d431634c8e2a9f571e547d550a591ce438a82bc6ad1bc94136356901b905a3922685c6291a153fa668282029fb3018c14c921e9fa7464c7e94a4b896648145254fc58b8e15747384fb38d2e098a7b9c8f3074d3d4e30e84cb0bc93cf63168d0c9e6317840d684989e531c247aa868f8d1e1d72790c0490a1d26de63184d1046a1e4c38490af13da47c4992832d1d1a3c844db4f1787363bb277ac51510721f2a76dcb1d00062ce2751c6a30d322ebc0018ba09d2f3dcc52d4e91974e2ebc41691d89c5f39347804dd7905a1dbca4042599eaa134481087090f1e34040ef825919851f7e74c8b5087cb0f943ef4d9da3fe1f9a12fcbd117462d3c6cf8bba82bb53e40ae915929dd057638a815d04be01fc91e4d8d976e35bea638cf89aa725240874661a70a461403d93370cc111b601f81c3128626444e3810f248613ac7dd8f97019e11b479e4d418cda375a667cfd91ade4fe251dcd41180926ee5d0840f179d201e6b783448aef26ec4de892700ae15dc15b426399e6103c7178a5681e32e8c34e8ba08143186447288d511d2239c07a88b30bba0da41cd80a11d2e03c4131866b0d221a0c45c8d5311221c443898715233e171ca0f93f5198e134c34b86db100e28ec667924114b638d4a368f5304ce54dc7cd8b891f662f426a9c6191126354c25386db035a17a426884a10b8e029495d4d538c32438466384d10152128495d4ccf936638d46478ba117362d045d58ba30d3a3e6a647c9ab1a0626bc4c88f071f32382251dcc4917ba30b45f88b5b172a2ebc5e387558386183c2d0901b1b0d098e07880f50bba235430c88b30736239c0508e97009623a4472916f1ce242547848263132611cc26984a100ca019c06191e7014a1b6c04083250eaa09da503d24114ae29744c88911089a35141a284151761264e2f485e3035a3a8a131c25904c612848cf8eda84c7019403380c30026083a078c0f50bba235430c88b30736239c0508e97009623a447282630e12127424a89931ce203c466385e90b16281c104820500d202fc78b4a07892a1c247c587351f6234a440f8f09017e055c36d8f1724ce020419249939d0a22d4ac640f1a83e4854102877f045e02047c588692591028630c80f511660e6c1b485dd11ce23a446a88e50142098c24d84951df203c473884f59de24852078caff01963a1445c88b5041203a439a8f8b1e2e224407884f51ba634f227ac99317ba30b45ad8b95175e2f1c0e183039b0e354c6ce426381ea45bc74288b513d5028630c80f511660e6c2ee88e711d22354472826322de171c88892bb0d223a148138013002a028405293f5198e224c25491ff0d2e1c6c9908a072615098e07a85dd0c3222cc1cd826311aa239c47488e5091a125c1818ccf198e12a4263869709ea1b6c21f81a9147631de9238e1907ad13d634b8263092e239c47488d50c3241ec78486cb204e3ec427a8a3b940e43c45ca4a079476295c52e8ddf122236346b78c77191e2e2c5038b909b1b2f0c5de8a4b177d323e7e28a3b14ba24446b78c771f662f4c5038bd8889b11345d144f5a73e491c8688dd308850c0e30c80f511660e6c2ee830320f61a0c82981ad24290c0e07a85dd0c3222cc1cd8263091a0da447488e5191e438427a830300c61a4c73891e722ae507c90a8081064a499c6c64993a7ae264c718ce9127f2230a6c6c6931176224c38c8d4c8607098c24b8c8f21c247fc254918915fe123447488d500d20c0c8f380f10152003471888b91ba610f2181caff0196098c46a88e711d2186478b80c30b8a22e445a93f1052a09ac9eb8d8d1322295c181867e9c63438425491890196235447388e90026479c07880a9001a22d4875889304d61c6c79888231b1a264452b912306073a441814d8da0ae38245d38ba517321d948524c8f8196235447388e90c321a5c0d6921501ee1b6c2e280851172110c647826b1476264e52b8a5d13222444371d0bb1c1211365bd8b41173241045cb426b98922f746168b95175e2f1c7ec8d9d1aa638c2131c6191d363bd477c40f591ce23a446a88e50c321ea43d988ad0f3a03d411580ed1f1e383477c858b15ee444487e86db1c3610fc131836484571d8c47388e911aa18641158e8522de39c42408ef9018202f406580690abe12442518f17089a09ac985444d83de2032135c44d04d6415a226d3d71326264450a8a570cfe1a5c87084a90e82519c461426ba7ae413485d826b0b4228c451689c71a0619fc22686970dc63fa4870422b91aa1d8c47388e90c3208ac2f485e30196039c07586971b1a4c2c9eb867f14ae29644c88e45209a415c85d826b84d62f4c5c58f29174942ee5c48bd11e522e8a82bd46b17b22e4433e8baa84d709ac6d4504d97022f245cd8f29881e19f2135c80b0fe609aca42867d17ad36360318c7b1b1a)) (q (ReplayFast.packedGroup 6 0x20b43b78def203623046758b6714b2296c7228e3513ae19742f685df02f1197632b8bdf17ee2ffc5448b1515a237a437b8f870ce2197247ec8fd1656002c5fa8bfb294e489c5b388d51806406e5ef877711ca23a44738def17fe195c5e583112035489e385880f0f521ccc39a8f1f0926081491350ffa1fe484247ec8fd0e16529a47ec06700ca529c3d388fca4af193491ed173118137864988de122112cae388806700ca203ca53878f0e6623f42a884931e3e2cac913d48300f526861dd865512a226828fcc33300f5451600b87151eb1276638e87c1294645143858733093a445c341907b13b2407a8a2c70b228a461e3998735093a1254104820500d201ec05f91798d2617128a2c71d0f82528a896c62f28d1445e38587330e6a550c53590eda07216243f450d9986e1c2c3e081ef12520ccc03d849529461cca7c9d5451f052136857875d1eb24dec7c9484b9096213401d50cba3f2256282bc08321953c4e3f485890fd93b8e42b8ee29dd31fa43f785550a6138ae21691449c3f134c25390e09be3398c5ee454986221e2472f87f10a9126363368c208a33387c2a88887212909ae3d988e72786300c050925b0c5e2394474826b1586146402394e5010644b487685c08a334f0c601826b15862e544748bdd11ca312492d8baf0142304c4738c2d16b614646f8426b972a4f0c601925b175e18bc4748bdd06d6239462480a11826239c61683a516b6035c1358df1222241ec24b848d015e409c4c68e27880231da6f8cc2d0386304c06b85fb06d62bd45568c211e663a6471589e919ba19c44cb89111406436489e8df128f1137631d80470f664d1c75880151c4e020c26e8cb498eb31d49314def91ce23545fb869d180537a68bc8bf6934b2694659c8d517292696474935d16fe269434e8b86934b2e4465989ff1a0633cc5bd88c1118a3fc42008a268b3f4d7433588e911ca235445c859f17062e445c48b8716fe2e5434e8cb3140227fc4bd8d0319e626945bd4cb39bd22e04aa08def167d167e44f8cb326ba235447288e90cd62b4458a8a8917962fdc5fa8bff18061a742cf83a50cea189caad8bdf0cae3bb489a876317f22fec4168ceb24d223040dd81c114b239147da8d848b3f2fdc9ae8bf511aa300c4728bff11d22f2c65988b90cd63ba45a4838117ee070c34e8a89162a2b449e38f130c46167c2cc851d173a103c8e7826314ba034c4888ee7244e1162774d35d17ea2f2c50089ff12f6340c8e78b9d134b0cac4d24cb3a6ba22e446a88e90cd63ccc65992f5278a3f4444f8bcb17ee2fd45f98b491c56070c7748b9c9fa34bd45c18b3f17122e1c5bf8b851d0e070c5bd8ee98de60cac7e84cb3a6ba235479988e511d219ac1d28cb317062e445c48b8716fe2e145ca85ef1c7a473c8848a8316f63fc42008ee89c7b295c52d8cdd1c6a174c6f386f3019638f45c04cb3874a4d7446a8f3311ca19ac92b8cb3157e227c5fb8bff17e6300c5ef911723f532ce659935d11aa2394474866b113e415a221c3db07aa069c221512da25a461a82bc3a51e662f2c5fa8bff173a2fcc6018bfb06d648f482b82630f66011c31d8213019604c4ab9928299674d7446a8f3311ca23a4335832b1a565504659889f17fe48f45fd5257a6ba235479988e50cd6495c1959541113e4982659c3a5196549de4169108a4c32ffc5fe923d19ee2fea92bd35d11aa3ccc47288e90cd6227c5e58bf717ea2ffc5ce8bf31806473c52d8e351bce55045ef524d929e26a2925c435086600ea369c6d3007548f65ef8bf517ee2fcc8b8910b1c5235ca913c3ed1fa9485e5c88b3f17122dfc5c092118b423f4a2f8cb810be22e12905c5c51a1a47c605f807aa3cf0fd41ea51d7a37e327403d51cd987e2f745d78b790cca2f1a8dec4950e6d0a861509432a3734a0c0408a08a367126c27b4979988e30d46258bdb178a310c5bb87f312f146ae38984d10bc61b0c798c5e91e62178a864d0c918222d642ff8beea3431a2c940519b8d8a179c0cfc19f0e0d46665ad882716a931e663c93aea3271c243c88499894e12628c5cb5b169a00445a551858e22021442b91bca2f3195c378517790b200ea212c4250075458e95680958eb253cc906407fa55a1d8403f80949e33312c6088011183d39b63ad90af10d101fe0d78e6c80fb209c623407b80f601fc03e803a9d5b312c5ac8c1f175a2f1460886ad1d5a3c0a429c14d0ccd21464298851007538ee3878e3b1e31453e8b78e71212a40b2314c6291ff1452e26b80e12293005495d423f83be08fa8a0c62d215544a65418cdf152d447e3568ce91505446e5ee8003179d37660238f8d01da37640d18e26a1e327b44db823518c632e40d5836309a24b0a834cf170bda22f43d4823518c627b43848e0f215e12a4411832f065a41a487892ad08f22f3488d8bcf22121ab4674511b916a197c4ac86fd2769441e91d94c8a1e322445bf90690f521ccc24a9472a1d3230417488c4a1c717e437950d78f560ed2869c6ad29193b563c48d2d1392373c76a84e8887310e401d50d1913a305a866d48917fd1cb63968c48a1970214221455f8abe1702852cb53187630946db8be8a09717042e2855f10c93f4650089ff12f6340c4d24f2d8c32132c3cd8e4b1e5a32d22a4c5491fa23eea7e9c1c30c1e1be27b4cbe70fe62faa760cec117f1) (ReplayFast.packedGroup 6 0x2444392924f14e62e1c20483df0cda3f445be4cb394162974379945d0cda4d745c34725972a0be44748b7d16fe0c44204909a8c732e1479d86a300062e5226eca93113e2e1411d8b3f0bea2fcc43788e911ce23545bf8b89172a070c74386a316f618e40058ff1170e3504460423b9526227c11d8b5d11ce2e2446a8b950e4a2a4c44f8b8500162e1c3568bf310de3fc45c683a50dc217bc0088dfd0196549c47484dc8e4b2a4c44f8b9504762d741d287a9170a2fcc4378709157e44d447488e70bda2dfc5c486a30c722dec67c8a571c7a3374335866d0b9e2e1c25482f91eaa480478f8869292a456432f46398e121ea47078c63065612a4674945c84772a4c44f8b8517e6091c31c8b7b11ce01d45c491712a4e16843c488d5172a1a8c6fe8b8d0e121e3c42688e904762dfc6618f83062211cc77988231c9118e6549889f19662fcc549889f170a1c94a93878910de18e45c6800b1fe2434c5c346399526227c5c28725048e1c243c7884d042632d431c8b890d46545c4748b7e996b2a4c44f906d11ce0da41d18b8916fe242e3518de48e4b2a4c44f87a711aa2e5448587090e4a2afc4738b7f06d22e242f78cf90d46295c6f28cdd0426417a485c24717e62a4c44f8b8d0ee22a4c44f800b170e2e3419f8bf310de3fc4356890b28c92ff62548bfc8b07188c3d38df5099640842c18cb49bdf45cc3274ca58f124122637cc6f194a4e326d1c741196d313e8b9864c98031d0c65b4bfd90463d525f9ca9317e64cfa5fbc8e917b2469c82e4bf39526225c44f88e517252e76387820a921b1c244864a93a672034a544c7f7050a1f3231ac6971675159618885648c3f1a746e240d39802034cab5448f895234ca069c0d318062354600424384262132069c6351796034c600848f17fa209c30f8a591c8a090c3c7879d17f23b0474a8b668487090ca53431b8ef621ea121cc0101a60c6c4738bf70c3e296c71a86351796123c5fe88270e12090c32e8b4915122f7c66d8e470426486c5ce4a8983861c2445e886f09be183c2d0921125961bdc33586970d3a2fd444986630cbe02ac9ce916284873004069831b11ce2fdc30f8a5d122229647228a57132218d45e5848f17fa209c5b38243173a0dcc91280cb19962f7c51ac7891cc5090e1218b670e12239c5fb8bcb1692493c2048e5d17690c6e60088e701a6529c38486351802123c5fe8827117a21bc18d8c4f176a28d42629092946b18d45e5861f14ae264466e94a7063628d4600848f17fa209c0698c4f176a1c2445e886f1eaa48342c19133244128d65f98bf70d463004069954116924bd46dd85cf173a12a4631431b97e62fdc35180d3294e1c245c1861f14b638d452c8e4514ae33744c88635179630042478bfd104e2a2458a8ad117be45c418d8db52076173c37b84a903761d7443682130f122d9c63191e51739187e31a8bcb1802123c5fe88271bfe37145da935d0c3e2fd235bd1fb1c463e5231ac8e91801034e60088e901a514361c2810f021a06e48b240d3980223945ff80d316ce2fec2478bfd179614345ce93751432265c31a8ff28a1b300446a850c8ceb163c36b450d91ca2ffc247800b17ea2ff4601850d14ae371430fc69d11ce2fda286c0d316ce23945ff8bcb0622300c5fd8771091e2ff46ef8e170952187c47294a717f6034c5b38bff0ee2123c866800b17ea2ff480d8def15261e9c6e2925d14b2143472294588c3f2fec0698b6711ca2ffc3b8848f17fa377c96c8cdd1796300c18890cd00162fd45448ad10bda187c5fb869d20363714759863b0c46296452d87f716922fcc7228e35037e1adc51a463596ce2e74a578da281a7034ca53459fa422070c32286f681a7002c5fa8bfb01a63c5c4728bff0c3e23a42cf461f8bda18d446f861f17be300c0078bf28b3f2f2c2478bfb11ca43345ff80d31e2e17b41cd800b17ea2ff45fb88d51bde300c6e28a5714b6297466e8e351222167c92a82130cea2fcca178011189e032c6df8bb48ceb2fdc3d4800b17ea2fec77785dd0cae2d240e18d248b3f2e0c5448ad10ede55a4a9380751691034e4728f6117062e740058bf511d22f2c473867517063d845ff88e91796239c5fb8b9d06d6123c5fd90cd00162fd45fe8a89162a2b445a481c311aa37bc9e28c4f241e098c2078bb514aa297406989b50b3e287448883df07da45ac22c88bb1faa1fc477a4675874a19d426e88d51bde032c1318c029ec3123c5fe8bdf1ec223944738bf702f223a45e58bfb1692002c5fa8bf70cae070c7f98d258d3a34927b0cb9d0f522fec1d2955b17e612cc3d483a52ab62fcc2478eed11d223942f6863911aa2f2c8668bf71c72300a47ed4c71185177e38588011ec1123e47e88d511ca239c6018bff0bbe123c411882d17f61c443cd875b0eb21314a5390471f162024104928116361fa2247c48f1012529a247c8e711ca2ffc2ef88e911aa300c47e94a70e161e9c7c58733091e4a046278bb4a5034984385935d248e14c480f85890b3e47f2627cb83179610246ff8a5d1222418c627953d16cd498638587ed2a8629ac923859f203d489e923901e8bbf239c47e85df1bd2529a824ce631c4637fa6f4c7110f1e3c7c7c58809248e1ccc45d939d0b3e4122595d059294d19763ce85dc8bbf23944738bdf17ee23a45e58bff11aa300c0058bfb17ea))) (q (q (ReplayFast.packedGroup 6 0x3f647280fd17224e5434181990c66170483d80c1193906664728b9111ce000c5ab84c10c320ccc0cc44c18d0653120cccc490c32303c98f92ef00f61c3472e8bab01ae098a07ec8e70d06239400180fd0c3218cc0cc912513ce409c36c91030dba470419980c322ae08ac03183d925de0a92199c68300260cca115c0c322ae4e220ccc0fd0c5e22ac31986190bda1304473868311d2239400192d702a6056c0ac8c9d212a197c34b86d90dae52542c5822b2926296c71a8198845751f4779807a83334d4c852889d033103f626088e70d0623a41d888e50006170483d92d702a6056c0ac902703a2327433080fd045614043d980a11d62425432f86972926295c6ef889d26451ece44e90868a030e7472e88b302621404a00422b80060ec447384c10d06170496b815b02b241ec81388e902a6074464e866101fa239408b81150456091c188889d185e421c3b88e1b11664bec25187f11d6508ae83d86830b824b5c8138115022e032c00183b111ce13040ad815911d2054c0e88c9d0cc203f41158e5d116650043d9889d16dd08ae472918f0142556c1158b5f1f664cd207ec82711ca2e2c0fb8b5d014203f49a946618d06170496b8153193a056447488e703a241ec813815b0982209c1d8800328fa4cdc33086970e26123492284731cba1fc424c8763115a1e74026813101963c445ae81f717153c46814826316bd13063418003172a13042e092d702a63274a4544c18006239c61686830b6a23942f686190c6622ac3178d3716b62fc40e18f11187e51f42604f118006239c61685a10d060c1c53187f10fe6285c45d8c371c6a491c1fb86f7093a1a5c94c4eff988231146068c3917d63dd49eb86a30ede3bbe85a955e81fb3ac428e80fc993b1274694924889830ccc03d8713193a11cc9c284c112b2126264ec07b0e26000c892809508f240b2199c00302b60ccc64e91030db21b748e093ac9dc31bdc7148dca9d830f6c6e982a49d2f2394a8c4e95905a4752743c73d16fe2d745ca8ff11d03103c01a4e63971e2dfc5c88ee1171539267248b4529422cfa724ce49070a0e045b14e4996fe0e2c5ae4e47a07e3d7c59e4e3d90b6217401d498d931a300a70ccc1d0d3a52a207bcd4111ca1c2c40485790f1e03dc00588d51156239c6f4cadf195b20243858b171d1e431c3f34adf8bc617a40d68eff0db6161c3f340f78af21e3c40488e50c3224a446a8e9b0f1e1c2c24a8ef9015232b419681ed01ee1fb43f4808115bd15e64048d4111ce3e2c6f48e3d0c3224a40f185791c3241ec88b4e3d8e1641626f4c70b10121ccc7c58495092611d49304dafa40654ec5bf4da18d3a3aa26a0c0a10475299e5ea87090e3a3e744728bd916c600fc3c48fbb09d61204254873714ce3e0a680c515235d32f65a1860f177531c644e8b5c8e8b12cc3a249938bc617a44c981ad242a171a5facccf176e301c5a58b85179a2e7c7888cf295af227c5fa4a0d882a326a226cb7316ca36bc5b440ad815a01ea077c44d175d00de07780368f5b2ea45eb8c27239e306a390c89d1749188e5ca8b3f16fe2e1c5be8b8516f61ab46ea42f98c461e6c2658c710b1e3cc2145c31110de2e043c487ac83f7239c5dd41f78efa1fcc6e48a2f143a32f413f91810a22225451c8911145a340c44e871d17262df47708401081e2dec0fb8b8705f2397423b8dc527b636820fbc89d1dc210442098abd16021df43f98dc9146222545c98a2f143a32f48c08a0d0e3a1454634897703ee5474390869d047612048ba868d0d5a45bc5c241f783f607dc14542f996f60cac18888bd05f253ac1ea917507be47ec5398b85167e2b5c7be4ce98826396a66dcc491786307460786ad20b9330e74084410e0e020c2d64a93880a101c1f1928687670c440e188251d6e55bc5178a39143a24443e683b3249d08ee549889f112e08ec5c94cb5904e3892347c68f0eb132ce2048db11eca426a487c90f24212fce0e1837521fd2cae8858ac7946628d24d2cf9b17dd1c963e18da68b071bcc56386f089bb4f4c7ec8589207108ee11d94a684c33a5c82e423b91aa2a4c44f88e916fe17d45f98a93113e2e5426e8a591c8a1c9411d858304c22cfc3138ed916ba265c51a952700ea41dc5bd8369081e489464c80cb19962e3226ec72504762a4c44f858304c22cfc3138b9511ce2e2426e88c320da0e8c56b840f16fd1c9611d8a93113e160c1308b3f0c4e3b645ca8bf310de208c7f78ff120421c2c3c78b2a8b072a4c44f8b9504762fcc4378a5d11ce2e2426e878f0b06208c7f790211da637a22c1ca93113e2e544738b8914ba230434e8b8705f223a48d444dd97e621bc549889f00163fc48ec8b8684c3244426e8a93113e2e5411d8bf310de098434b88e717121a745c382f900161c94384878f02ae31c45ae8f1f2596563c32f866322b2399c055916289bb2a4c44f86070be909864888a93113e2e5411d8bf310de13745c382f9001623a43848b7f28ba239c52d8b891c6a1c940e18b5d0dee1684a938eef0b06098466d44dd9526227c26e866d0beb239c5c444dd91d2239c549889f16fe2e5411d8bf310de2e240e186f3140227fc4bd8d030c9e2304462945d026a208c7f78ff108022694a948e3f1a0108ee5f98a93113e2e1411d8b3f0bea13745ae88e7171218e447488d516fe2e5418881c31966) (ReplayFast.packedGroup 6 0x1ea0afc32f00f5026e04d807a802b00540af40138026057a07cc01301f1411e46c8c2aa05b2d5c5a28b3d1ebe2d0a814c20504e609d43d5804a9aff19b46bf501b9c4636a27f9cc21183a306460a8be3105a468a4ecd0d913b13f462ff800e9f671ea48964f7d91824fdc9cd4f7581ea2d5a260c4c116f53d86605877116d13cee79785e29e5336a46e48bc89e231e9c89640fba32a03ea77fc5fb21893bce060863302553ac6a1f94310ba635cc06b8b469bab2eec5d18bd1169e37546034ea38c5e08ea750c6ad173e103c5e64e9796da1a745b54e93905a37aa734c52d2309215e8b48856997b42bc8dc4af3997a2eca515caf3145601ea6ebcbc717662eec6eb8bb68cf719ec865415182a201ea710c20528190a7614e93b89c1724a4683c33123f1266e45d873b07be382a42bc03b10ae266a66dc5cd0dc21a6466d931e92174a9c96748ff91220d8c0f58a8a916303d498145dd903a1274348856281eb03d411d451981da0e7402688b081eb23fc5c88e2101ea307428c81092729146631980f5183a1a140018e21121623fc83d80950d0631ec05e8d070a3109e62a8888681eb546413c8b9101ea2eac4748bd906d6242c5f688ff18763a4c91c8c0f0bba39a45ba4e9399ba295c8e78d6884f309e46b4c8d5189109e64748e2101ea242c47f8bd9175622f45c8836b04f2303c3568d6916ea1ea49ca4279917a3be406582790d3a5462342c0c10d0a1712710c8e90c66444460e8b9101ea2eac7108b7506da23fc734c8e711aa30a4624869d1ad138865c894972729336e0018c1c81eb336c3198e69181e2bdc7108f8d073a22cc48588e921fa386c07a804c9cd323a446a890b11fe336c7498633073a22cc3b188e717b2312461d85cd17da30a498f85f719e24c4c2048d071cba2f0a66dc8ff0c660e744599537021230743918c3b121638ec6078bed11d23a5c46a8bd92472337452b8e5d19b538ee0768ef89c434abc7c6490b91d218ee5c8890b181e18ec880889d18661e9c24d8a611d2638ea6b4cc4918762eaca3591231bc6326257dc0ed073a0cac6328afb1ad2556a485cb910b9a4e545ec863b11fe30ec76c807511aa239c5ba8bab28d6312498f821d21ba231247fc8ff181e242c2f688e7185217dc2f78bed17fe2e4444e8c331b5f404c24d8cb9916a34a464ec0c10b95242e5c888e9113a30cc11d8bd911aa312447f863320da0e745d5951920da0da46078c9d0426242a64ec7090f1e39443ae8823095238e257dc361026204bca7480c103a1299e31980950d0626e683d80c10d5d23fe07388d511fd039e3cd8fd705f2039c93d48ff91d22e4431388ff20da4e5247fcb9111fe1c249ca48ff80fe189c5c888ad11fe307444e8c3312cb15e404a48ff97222f649ca8c490c862eac5c8836b2202387c473857918521a748e7827914ae032c4c885e71a8a1b6c10980811cd91cb600b84d11e5101fe1ce86271f1a3194269872d035e01fc4488e208e5b2bcc396407f8c4e31942698f8d035e388465c832d065e01fa3d9c9b9215e129c1ae92888e5b4ab42f08e8c8dbf06bc4dc46dd86520be2330c1c10ded083e3ce839b041d14066d78b4116f60e045cc44c196fe103c5ca433597463a8c5cf43338c660e9489a42f985f223fa18dc79d07363a84a71804b041f12146bd82c9041d09e66248bab04c62e42115c5e721fa04aa0cccbc117762f0c5d88b611766209c89b8e231469057689b93e482530e6c89a40c386fa2f7204ac095047502fe2688ef2812b239400185b50d06025447488e7018644448b791250bda18cc455862f27d614440cc88bb0fe204a4694881f017e4a6434b86d9292a05741158c45189230b469b8bf1060e30fa115d3d72926295452d8a1d1c6a1f2c21d41298d060254061912527d6066445d8555222218cc4729027025208aa0ccc0c3222218cc04a9125115623a447288b701fa1cec34193eb204e08ac7418129a206534a07ec1812631030e061809511ce23a434188e500064ef496b907b1ce204d431988ab115e18bc380804b0252127407e8279116e05dc9a983ff110e0b3c16580e9112209f4545819884f3000c34192d701fa1254025813511762c4c69487311126054436f935326a207a413c81998e5a44bc9eb87b0825302549de907b0c5e1a0c96b88e5212a256432f81290d0602549de907b0c5e425432f88e71ce2256436b88e91156129c589880d233d030e04a88e711d21a0c472800317b22f5c5ee8bd11f92030c9de92d720f639c4455862f179a2f248fd85a114ae29646ef8e45271e03f45e987f3063503f63418495093a1c247ac8887112607a40a886de8187025447488e500062f747e488e717a22f5c5ec8683222245bc89285ed0c6622ac3178bcd27d62d145e491fb0a22168452b8a55138e377c50e938f14c646045e98d430e12224c53380a503c641a419a40958d06239400188e911ce03f45ec8bd717ba2f442608333179a47ec52b8ddf033244448928633115618bc81380c304564e3c333806525de1c244b2809483331a0c47480fd16fe4b5c0a9819889831a0c47480fd16fe18648b78e71098203040cccc9d0d9903f634180fd171e066431985c120f6030464e889d1861066647380fd184e000c62288e911ca130473485ed0c3218bc1998c0d1eea1a8c37b8eff13fe2bec6818e5d2391)) (q (ReplayFast.packedGroup 6 0x28486948dd8cd60c1c0b18671177223a404a87110d5e31ec5be83ff059e34fc7ee45778f12397a2b5c8dd177625e45da8577176615ac5a186e516c2496c0508d8d172d1b965dd8b43038621bc183879b14fa2b14123831100923cb45db85fb0d462df44dc8a530b261bdc3728a031046209c66e8bc10e223ad42e74a53860e2df4317879b0a1e126c7ee49b98622070c51b8a391c6a244437b8a73249e0faca59456b860e25e45da8ac306d2111c45e8333073a2d845be8b97199e0c444dc856b0b3220cc6988a591c8a1b96440887f0efa1fc48098bbc8ad70c1c4bc8bb506662d841888a7d16122b142b5845908a61b941f58c8918d208646f2456b935e26ac4c88d031a8a473c10c856a9373111c1838d8b135e2644704913d0196332c5db4577888e2eec4bc8bb5060e168479090070aee0ccc4dc8a531daa17dc7b78bb700fe2e5c1388c8e94a70c1c26f886f27c6294c4138bc10e2216845b08e5f0fe220d44118a7d16122b147528c69177a32243c78e510e6a0aac880c1df041526e626f8bbb10de0c1c4bc8bb50aee0ccc9f190070b422d8472f87f1062218cc790866b14fa2c2456289ff1416340c48889b9073a41b45de8ea51176104c0dd83df08ad15de8038979176a3c845dd85a109be111c43783071686012c57981c30aee1e740508bb70d4635bc37b8b9713fe0e6c681925923f61f3c5e045778b42137c4378a7d16122b145b093e314a6397c01f883520a6282c4e68ed509d63a942bb848aa0a70e2c01f8311038625244b78911022227f453991dd06720fba803c979176a3c845dd85a110de19ac53e8b09158a28b451b8a391a0638d44888f6f1daa3f548038b4303861bdc34b869d0d462ee48298bb6a00f137c4bc8bb5060e18cc4dc839d20da4e4a4dcc30712f22ed41998b610c66111c45e8bbb0cd62e5c6678373239e06642298bb907be26e27b7c4df088e2eec45e8979176a0c1c57986eb0bee0ccc5db8b6100fe0c445cb8ccf04e21162790c4df10de2eec18386a710663c847b793e314a62ef45168a371a0638d49078b97200e17b4579839d20d9401e41986a71a06483c5cb83072322401c5db81c300fe2d0a7b7cb6110661a9c26f83070ef6294c38f8a2d1686340c9078b9700fe2edc2fb91909e432eec35385a109be0c1c19980a116862bcc5db81c32322472a76ac6a92acd3a963bd85a11faa36144418835124e39ba740c79b05f133de0af8cf69a730e2c01f87091a5a3b547b789fc8d6b1ad469c4dd789964ff228cc6270a310c1e11d88e9060d2efe3d383b4860f23541834b9d9d36125447e48f18366386a183cbb1060e239447893931e422f1a47ec0f31df116be24d855b0b5e0ed439d8067173923c65df830716c22e5c4728bc316fa23545e386ef11bb23a45d846ef905a3a02183c30701422eda183c3070dde0e945a183a117622efc5cb88e5178623745dd88df178e333c41688fc91bb35bc444c8d5178d1bbe18393930f522efc54f8bb31a3e2edc37788dd11e623c45e38ccf19e22eea377d3930f52347c5db81fb27262a7c46a85cd1786375c5df4307a7261ea45df8f170736496ca4b862b0c322ecc0258bbb176e12cc46a8bc70d461bbc448814f092a1ccc3f8880917823aa41838a571786377c4448ea51ab91bbe3158bbb0c322edc5e386a3177e2ecc25985ed27261bbc4948bc08ddf3aa452b8cdd1bbe175c3778d5ca1ff38a491c50dd89023a6a86cc6971d51434e6c68b429baf1b846eb50cd8c6622ca865d49704753f9e3b78de0894718cc34283a5012a299c341911120f650a463d80fd07fe128c1658f8b04fa011c84a4f21a18e07ec5dc8bbf17862d843b88311105a111c7f38a591c8a220452985930f4e01d4317849b1e41431e04a88090d060184828c14f12513a061bf8e809fcf1a747be4dd98dfa42aa538c683224a4444957862d20a1264e341933b11ed15ae49389f70ced0d561aa8bc685bf16846d488830ad60b7c49349798b6a08ea24cc8350822230a14ec3990c4a3762139c77d0622362c88c8adb124e39bc72f42339646431c44982330152078c0f48615279a22f4065868d0b821a5c35d86c30d8a178424c803b207235f43b092a50ec60a7408b80c1022a208c1788273132623bc9748978932722f43468d2911de22ec66783df118a295c52e899112220b3444c837b14e248945bf42cd97262eb41318bda84672c8c86388930d1a18542e08017234a34342468473092246ac47585e31326491c47386c30d8a045c060811511761efc01d80691fce08cc1668272a18f1c4c38a941ea18b185c90350b5a1561a340608d0d1a52468407480bca13706b494b4149806e052405650938b5a15fc36185e2a0ef1a5c2f146218c423e3282fc6190dad0d6673e8358860b0e2c182424d8bee0932503c501140d323e19f8c8e8a3301fc28c4bf5917a2fd21a6c00306991b8e28086e2a0b322f48914eb1829e4aaa676c5cd1d6117be2f78cec9dc317ec7704d8f8ede363a824c14f27d9201e19f88069c57183402a410b8bf6042a68ac32d1a29324e0aa8c929b2f365c683426d8eca09b26edc32b1c550cbe42a8dda82bf4acc0a7c32d02bd01ee0a7807a8293052403d415582aa01ea079c0f300f502ee05d807a817b02f403d415b82b601ea055c0ab00f50296052807a815302a403d40a38146) (ReplayFast.packedGroup 6 0x56c6ed8667220600ec8e08df68d931e3c39646b9974630b47f18c728d631e3c7a8431b83f60c6a33cc6791ba6198c3338587007519e60ac8c9e8ca70d54493912b2181187668086530c9a05143588d468c2322645bf460b8d321a8c88d460189361e9c317850f0a1615fc2d7459b917a2a0c3568ccf2a5249022b6c36921f6343462a8d150179150e2fe8dfc88db341c0ab43e5892a1ce21a5cb5f173628d45cc42b391322ddc5d68bdb188e2f1418884030d9101e6033881d00f10a2e7eb862501d6464c2f142018426201a0c8cb5d08da2e4c0b78b8d0eea2dec11d92e903222e541008deb142a291446c94bf265d0806411820111ae3aea100c8090e16235c3f48a6b14ee3e2c24d87bc832306445c3816f08da2e4c59f8b7b16fe09c45ae8abf0a86166c7f8419182de11b45c98b7b16fe09c45ae8003027e2e5455f8ff12306208c40192e91f161c2c8fe416f82de11b45c98b3f16f608045c2860101ae06445ca84c1225106460c8823391b22e220c8cb8501ae18045ae89a9129e291c0c8420182de11b45c98b3f16f62dfc5ae8b0114ea2af43088b9106221e1c10088d9171252fc0e1926f265e10342058403148a291c5248e451c6a2444539823305160acc0df86971c964bc2159c3ef1e4e476c72f428b8f0e0af46e48823204245b2119cb3f16fe2e240e18b91160229d45c0828b242e476c338905284032dfc2368b930c222e445ae878707ca05bc59f8b7b04e22c0455e8b9509822afc921854310463fbc41a883317121c44119856d148a28f45248d2d1a06244446283550d2e01cc4b0834b170200fc4fe82b31b9e0804109871d0f7e1d6a1a5c4cb1ea60d2c3b042339726184c3058b811706392c1198ce68c2305bc2368b93167e2dec46b8b950a86166e4758b888adb35b4640454396fe2d743088897239e2e0c52b8d55265e22541828b8a87cb2dec59f846d1726265c5248b7f04e22d7444a889717162e0c182932f1c9e17b433c43058f0e1e044098b908323235c5c88787265d05be2368b93167e2dec5bf827116ba2e1c0018b9502de18046b78b890322265c5248895112e35b45c58b8321422e020c8cb7b167e000c5ca8dbb16fd05be5c2846d17262d745bd8b7f04e22e1c0018b95157e208c2608b3f108a17b40b78711112606445c087970c3a2e449378b888323208c5808a75157a00fc3c58e4f148a28f45248d2d139231fc4888d451d96449c15982130ec212a426884eb09d2341c2b6854316fa31a41f2830482df17b45c2882317262e1c0018b950e7a2dec1388b5d160229d455e8b8f107e20f44b58b81007e1e2c7278a45147a291c5248d2d1392340c4a38911118a0acc0c8912b08921ae44e081c31f2e044422a859b02dd25ae4b58b92908b2e1c5c2846d17262d745bd8b7f04e2000c5ca8abf1046130459f884519032e044b5d02125d121165bf8b87170a25ac4378003172a2c0455e803f0f16393c3098a3d148e340c4a38845171e20fc41e88c50d2e06442f3956d0d71211663f8d0300062e5439e8b01157a1f047659127108925ae5c8926f0f0e2e246eb8d651702032c6408e4e88db23542368b948beb373c88e896a88db11b447286aa88db08ec1d38b3f16f62dfc13888bd09822d7453a8abd0e7a2b0c5c088e7171235bc3078b850bea1864836909f1a6a2e44419924f0b4211b255fcb3f117a13045bf8b7b006a2e344618a571322355444b8b83244a326c0658b8519ce4b045c045f5967e22f42608b7f16ba363455f8b9111862974488924f0be936365bd8b7f04e222f42608b5d171a00d45bd46ab917a1aaa55fc3a7157e427a698d2151f4612842e34ce583020f62355cb7f171a2dec1388e868b2f2dfc5c68b5d16f609c47ff457b8b2e20a425785150d5615ea5e0d43b181d2ef6a898b3f06f22dea5dcc4731f052ed61098e5097671e746684bb18e2239725cbcdc91303388c884497792ee26025b0c0cb19c92d0ea65822a95e7104c7644ac58d8a377255fc61904751b4e36886d286bb36e4079835d0e261d8253ec23d1c2240aa4dccde314f110a6214842b007524ee49d81a5002524eea2781a50029210630a84d30bc51ace37886f30a8e24ea2b5c84119f90d56359841311890c1e1ce8abe83f70e6c8784199847623940fd8bc303320d540248b61060e4e4c3c788e917622d0c2b586e109922ecc5799211111334e45024355860e4e4c384878f11d22ec40cc8b430ad623946a088e7176e2eec1aa8b9724b608d44f6839b009632f2264c78f0c5e126c285850f099216ba0cccb7d060e18cc0cc839d20da3f720ccc30703324e4c13cc6331b5d0666474888911ca239c5d88b970c660c1c199840f03321c449c9878f1f16202488b95430e661a0c342827886ab35bc77f835488db11b44d740f9835603e246ecf3906cd15ae473856b11ca2f0a372c633236d15ae5dd8979176a19ac18388d5178e23742b5866f177202543888a7d10221b945cb903524e639a48df852f2852256482f46e5977623545e388dd0ad619bc5dc8979176a29f445b8a671686025440488e9176219ac4dc8d6f16c22edc372914e94fb25e45da8307177623545e388dd0ad619bc5dc80950e22224c4748bb10cd6018445d814f07be2df45cb8ccf13722d84188889d149e2ef4109878f20aa294e2bc884c93732f1c5dd83070666)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xde45f8803f11ce2a94086869122dd04362548619185a2fc45ad860f090215742748e71139a27240578949140a043408880cb0386179c5ee869711e63e6c6244aa5895230b45f88b5b0c1e19ac8b78e71090202bc27489cd129204440e18a7d91d22f724e1ca27138619ac85c916e944f186487085e9035a34c24e1cb791a962d6c5d783790c322fc401f88e7185a183c25488e51892168427589c3139a27246648949140a366426884a10b8e02bc08680cb0bce1a5c7cd49d9986e1e3c4ec49db817a1712009c1a7002526363f487ed0b1214c202dc82300b636743ac498193022202444cf6109e507e647381f8908b012430041f992f230b46018c490f2e02540fc8c3f108a22245bc826b01422fc46098f3311bb1dbc4c64889987e02546168c490f2e1dc44448c131e6623745f8898d896617dc68e48dd91ba4c2461b8a9f0242423a444cc4911d2222446e930b12d31e9c24d8d1f0242451a46ec24711b922265ee8c3f0ee2091c3198c2d17e201346898baf1c763e3c70d8af721f921160fc8c3f012a30b46018c490f2e2d6c4448b7912d22fc4474884492d3300c0fc8c3f0f2e312404a8b5b1112012446ecb950c02522a444c26b01422fc46098f33233907e60fc8c0285e303540688c6a83f307e43c7930a83f302543cb88e917ba30b462481f904d602841998bf10096304c7998b5b0b42070c7708baf073600a60148d7b05e249620fccc2d18922de40fc842d16b621145f8862f24e24c2a422cbdd0f1237c42eac607146d07e662481f91a3e18645ca83a7113a039c61b804d0e121b245308e1f0baa532c08b85c5116a03a474245d5893a186466386db034604ac77985bf110d07e65d78c21185a3ccc5ca889d186e07e45618279074d07e63848b9518262f745bc837306222ce45568af517e221343c48df10bee2cac1098a310ce219bc484899119ba093c89e84ab03ea07e42ea480789021ac23cbc8e704b113260a7889284b3235412c805b100d096612c84c900b6558435ec62f24e1096646a82588ca717b47328b4d1b6e2f3a303c38b007e1e240e1860f0b42251c4e58e3502223eec90880af1b3510b61ce90cc84b310b402d8bf10c0e2de43c48fe304b2304c2fb85a1099221144118fef113a025461b8f330e123d5442684a90b4640442e746078c0e016c5f88fe304b210b42d088e917ba132442288230666012c5ad81c300522ebc04a848598263ccc7704029890a2ecc11a839b1af622441af82c90051181e02d8bf11fc6096460985f7085a13244118c03012a3084799898d2216226c5018c3719ba37e47aa45a38e6e077c7c144e18746433212cc8e9108a1eb446a8823108a016c264825911ce0da42168b9517ba2d6c7f18c551a821c248108f5516f21d6c5f884a90426183c3c4803f0b4213ac6708dce84b313244228823017e016c03f83a5012a239c46a8b95113a30dc3848f550eb6134c12c84e10102478c44944e18db600ec663823929951326216805b11aa1e5a216c05b1ad1040e06581350159016e45e84c91eea016c5d58103181e239c7f18d6f1835040e45e84c9108a4f5c4738fe3012a2afc21691ed0cda1a7441180bf020613845e18d071fde055c9ca44e197ee3dd2216c4c9108a016c07a83539a3e0284185c8e9074d040e2648f7501ea4f5c45e88e71fc6181c30785fb23da2fb460780a100923cb202dc4c9012a2afc45e8f7527ae211441188e91f92239c7f181c30d3a3fbc5da8bc300b6040c200842d085e231401d8a5b193e38d445986f306a617ec3af84d3181d040e02d84c91eea22f404a8abf108a4f5c4748fc91112239c7f18fef176a2f0c34e81c310460c2c60785fb0de6280c5008cdd12f6040a185c32b017e186498e80f3192623742f441038656303c35e8ec70196193c2548e8d026a29f49d6405b89923dd445e8095157e4f5c4748fc91112239c7f18fef176a2f0c1c0869d03860cfc620883d107e2cc45528aed0e7a19ac338866f00b6194c1aa88c513b6246c039840107d625a45138b75061607e453989af136624244c48cdd1c6a0cf40578e71181e17ec7638a970dee040c2d184e11ef5016e45e93d7099222244738fe31eea03d464f81290092016c30785fb17da3cb4607405b89924f5c64f812916ea03d40248a5719ba250c45e888911ce3f8c3358fef1eea23a47e481c31902303c7968e7100b64e0a640c095157e4f5c45e88231901327e52b8cdd117a3fbc2648095157e4f5c44488230bda18646078c819d8e12a47aa8c54976b548c6d84889917a3fbc44f91ec8f5b347c11d44c9904e4f5c45e8823012a23a47e4823b11ce3f8c5da91990f5a132492d8bb313da012c38a820e8993211404a88e904764f5c47388bd1fc62ed455f869d009222247f784c918ab22749b04889904e2dcc45e91991fc63f249eb93831d7e183c7e5888908751eb63d68ba9290a29746b78911181a493c0508b72976b025455f88bd27ae211411d88e71fc61a744748fc9104e208c8668369073a2ea47f7889d1f9637943848bb4908b21149eb88bd0f1e4d8444e8fee983723a47e44abf983a209c60d496b9eea3074614896b181d27067ba8c1d1852303c5c8896b9756454474c49618c6648dc05e812a908b235462487970f1e201e98493608f7f305c44e8b868f2f497c61f472d86563bdc72e903523ae) (q (ReplayFast.packedGroup 6 0x12d477c89cd0196354a529caa111ce2c84035806d00a201bc027805306fa338c4728b310ee220b48588a2d1a0607f4592823b0c5e41e47888b1d10b31a74a4941fd80d601b4028806f009e014c1be8ce311ca2cc44168771216228c448482470e3a2c0455681fc896b430c86e9306870f01ac036805100de013c029837d19c6023c045836d18990df62428b3511ca12d42428b3516022ecc4488247011a02443cb889d06fa2c940f1878f0416019c0318095110e235458e88e70cd62ce4590869d24d10df62428b35096a2cc442c8b0d16020e1c5d98891048e22745298b2514721e3c4888fe107c22c24a3e8e5d06fa341a610c1e304192fc624685c0870f2c041c38aad16690e1e1c38b009773239c5904bb3960222740ab8b249543235459c4a5380a201bc029806d009e01ac550886f0f2e023c048887f21621fc43f987631fda2c92526c37f08b52766400888d8e222eca42cc8e9111912d612389d9149a2c94446823f90123e2c38884e914d608fc64284b5047508fe4048f8b0e2213a453587e9190a21645299051047d294e38888090e661d742788a52955b0dfc4748b0c93b30144029806b00da01bc02789d91cb6293644e8b0093e71c4426887610bc6426c2f449d98f1e22362428b348e97226459a448591322c021becbb9242509ae16e831283f330747638c0e821b1c2c404888d07690156473810d185a0df44728c4903f208ec02a8333025244d44ec8b5b01422ebc1d0871d17ba070c1358bf10b42121488890951e11015611d88e503f20df40868055186e1ea4404870b230d01563a58c3f047623940fc8c4906fa0434123871d0eca09ac4748bf100aa338488890950cbe199ca148efd02a632fc556815a80ab304c2598c49185a16842fb8bdd15ea2ce46108f3300aa48e468e81bb03862794418882f14991d2e11d80a102190df647288af13e604340fc87cf047618bc5f88c2d189216843198b5b11d22f745ca838103861e7402585b51a6e18642f6925925062ebc10980d7090a0d241be89950e96257471a8d6893e723a411d863316b62e544f988e50bda18642da8d370c5e2fc461f8c2d17ba070c02a90c72915279e34b94d713cd01566168c211e6648e471480549ad31a5c02a49f3987e2d6c5d785ed185a16d430c862f1a6e2fc46b489ff135623a45ee81c31b0e2f1c47281f900aa1a5c4f98f329af714bc6834d69896629947454c6b95e22aa46354d65a3e2172236fc4a70dbd352e24a84c89a8f0e847764bbd977a2d7c1b78b3c9a630dbcaa88f029a2712348db85c699cf341c1ed4ce18d0608ea664d3371f62199a64fc78d027d32060df80d106b131f64ac86d70cbd22363c8813e90a71a7c6bf480f8a4e203c343888c830b06140c088530a5e02b262ac8c1221231cc34b8b850c422dea60dc0bd0b8d300e00b871913192efe34188ba96f30b3c0c0806881871c2c69f80c30d0641ec36cc0fd117512d644981e3014a41ea061c61901850b46102820900d2054477240c38e162efc319804b1a7e550c293852d05a216d400188af11561a0ca7e8893110e22ec34b86d9029e078c58780630fd2082c41191b904262de425a80c318592de62808ccf119229746ac891101dd2d5e0a891f125ae4492509c15b0cce527c33c48079182201c4614843a31a210c2088a1294fb2d5c5ec8bab1b3e303a403cea1137500d65b18b9917aa3f3c01a45df8ee2295c52c8ddf1c8a4b641868c8a89d31c2c7c5880914d61ccc87687ec821b043498588e503f23c4411d43799d0a0fdc19582991dee39741ed87190146171a19ccd07112504365ca810d11ca07e2121c709048504365bc837916b60e145f8803f11ce30b40868c130bee522c47288e9101231245ee84e9038627344a4896f122204444fe83391ef113a61bc8b5b11ce30b45f8810d182617dc5bc84e918921e242d08f01100e3eea274c70b16f22fc41bc8b5b007e239c616810d182617dc53e85df2aea29ac24084e90eee30fc5d9c8490fd1201e4038c3e94fb12a42598fab187d0de647288e714fa2ebc5ca8b7906da04346168bf1182617dc62481f90f1216844748379187e0874259889d186e1c2c4048bb30e7234fc2408f3320dd2fde24a8e0a97672de45ee83110f1207cc535824f0fd224244118a311be10de60fc837904752afe2e285c101822ab663d9244954b1c4431986830d0a299c449911118f6223423a8d0694fb08ec47288e711d22f742168763185a2fc40868c130bee2de462481f90b420c4453e8c3f0f72202425990c70e16308491c8c7d13ca208c4e487e909c629ac2408a7694fb07e41bcc63314fa2e52086c10d12f2300c5ca862711ce23940fc87c1113a30dca5185791e460de253ec89d13b10de62bc878f0e1620244728de8821b08ec5bc8bf116b600fc4738c2d0c1e186408685e921c2032c34b88e917ba070c4e189431406239402acc2d00aa3122086cb7917e22d6c01f88e7185a183c25483790902043461f8ef90eee032c27489cd129229f44e1c1c30716043a086c10d06f211cc4e14379821a0de426889c3829e239464b81f886f3186474d410d8c3204341bc8e9a821b043438e8619138627640fc49c39ee641b21bcc10d093a125430c837901ee07e21bcd3d91ee622ca086c6191386043487085e9035a48547e2410d93862de46a58b5b175e) (ReplayFast.packedGroup 6 0x2b7447a862b159204a41c08ab90f12373a194c03303f62b5417c8af5005e175c66e8a5713ca27241c384df011a2b947a5877b0f122b8455c8e0313d90be61c3823b09be07ec56a802d005e00cc00188df15b22b740fe85f70ba227944f489c912923d2c3bd878915c22ae4a4b88e1157a2ad456483811f2107ee0fd8ae1011a2b94018802d005e23944748aed15920be456c80950e223a04566877b065201fc32e8ac115720dcc2fa432991ca2bb40fd8ae1011a2b9417c8ad9012a1c447408acd0ef623a456488e715ba00b40178ab50c1e070c7a589cd1292270c0878ab906ea0c6c56042f991d22b2446a8af511ca239c56e808d15ca00bc34e86210e962b343cd8df3157a098c560812905f2497479683288e9723a456488d515ea239457688e715ba07ec570808d15ca00c4016877b0e962ad403f865d15822ae41b991cf195e373a3a5c8d515ea239c56e869d11d22b244728aed03f62b8438f889b15720284568462183f62b8430c889b15a107ee0fd839791ce2b720fdc6210e960e5c564808d15ca01fc55a81fb15721e3c38482f9159a00b4017860f1386251469c83868e97239c56e874b15b22b0401788d511d22bd4564869d04c62af23a5c08d15ca1e3c3848e8112c918860468ae50c131e3c3d644cb8d861882242c3991a29023655e808d11322bc2086c58b1b22135a046c08d11aa2bd2046cabd011a2ae4018802d006623944748aed159220b43b8837f0e8e32c46e7408d811a350456a408d811a2bd446a8af1021a1db4576808d11ae2bd21d0cffb06fb0824742408d821a023456c8031005e00cc35685d913ca28546ae8ae906fa2bc43b687730ece2bb45668ae10e162004702823a86fb023456c802f00661ab42ec89e5142a0df41c3c8e515d904360468ad9006200bc019810d15e207f487b85d883fb1ab434c805511be2b72086c08d15b200bc01990f90bf22b7473e8a17129e176435688d915e9024624d808b240d02360488af1011a2b742fc90f901222bc40468add0bf2000c57a8033005e1a8c2eb889515c200c44f28a151aba2ba43b98acd021a08ea046c09115e207f40468acd0bfa43e2046c09115e2225c56890a1011907f63b688eb15d90246473873d0016000c57a8091006200cc56e86a303fa279466e8a151406295c6ae8ae906fa2bb41c38ab50bf60e8456088f3159241740e181990de619ac39643a1806200cc7628abc870f10b456088f319f22b221bec031006620b43a441fd80062bd456e80b78d4600bc01985d8812302dc0488abc816f023c5788763006200cc3d087a715da07f456e87b5016d07f604788e715e102de56685f71e95024644e8ae0811f226455e408d912a2b82045c70f0e1a306a037c639171101b63b1873318a101ae60e88e5183d014e4e9851a80a30ccc11d404f8da6422a00ec029003a00b46454029890a2cd40fe8afd0476022c58e88e9012a1a0c0148af914ce18cc2519247116e41ec55f8609017900a605b8b19090a2cd4045823b11ce2c841c388e9161a3b6c4728b3100d601b4028806f009e014c0148ce303fa2bf42fd8d6f1e922c14502837d24b61dbc588408b890a2cd4550808d15f208ec2428b3511ca2cc405b8b1900d601b4028806f009e014c0148ce303fa2bf47e886ad01162c443b2862f24b62c945828d4701ae2c341318b00811b08ec2428b3511ca2cc40fe8afd074a18cc0468b3901161d8c459408d890a235459a408b816e2c64035806d00a201bc02780530052338c0478091209900a65808485166a239404581fd15fa239c4748029162a44d42f68b0d16422cc4265808d01220e841c0836b15f22c14aa08627046a2c4458c83870dee280c5028cdd06fa173c3bd874b164900a65868b21099607f457e8485166a1e7419980a115862be458c804b1ade00a458243a183fa2bf42428b35011644d42f6879d11d22c344738b210996023404880b716320e1c37b8a03141633744888fe50b9e48b406584a9081e31d458240b783fa2bf42428d411669022e26581fd15fa121459a808f011602341b483a507420e6c5808af9161a2c142078459135e250c4c88dbb068e2c6406588e70142332c5908b1502f202da265c48515422cd2145c4cb051518de30b86368e9707f457e84a9096634cc59444b58c5a42d2214c58b08510e1e34c86a31db50e167c7823a86fb39144e490b1104607f457e808b0122209c4168b2d165208d4388876119a212a43cf84eb162107f6580874b15422394598837d03fa002c58e806b00da0144037804f00a6338c3b8882d216228b468188c10d3a2ee20fecbb914a62c444728b3100d601b4028806f009e014c1be8ce3070a2c7476d88e9012a1a0c41681fd161a32945928b09203e1c2c4079246870b2c041c38af9070a12d21c3c6e1048e294c0268b1100d601b4028806f009e014c1be8ce311ca2cc41c385f7163223a45868bb3034718cc7c78e1b034648da1c3ca53162201ac036805100de013c029837d19c623945988771070e2c647269306870f294c588806b00da0144037804f00a60df467188e516621dc4045809111d22c341c384eb095238345d9cb050dde2a821c3c08d012227344e4896f140a0e1c37b8b05155b1a5c7c744b594a62c44035806d00a201bc027805306fa338c4728b310ee2022c0468af90c1e38bc58c86191d36))) (q (q (ReplayFast.packedGroup 6 0x14fc3358a030d324ba444c823b203e22ec3f88d29102629d45c78b910a2a113c5c08b1d01822cfc0e180450ded113e5188a030f0a38ac5868da6808b407c52b89af133a1a6444c823b1a52204c53a8b8f1722168454d8b81172a2c740ba80c1167e0e3c0228b7b130e2df45888879128a253c22c8a47089d2c76044823a85a7280c2c0869925d2226428886f30de2070c29e856705a62cfa418c49d103a158a169ca030d321bc42c986f3038227bc32781351c3a226441882d3116e08ec742844714ae280c58e8b9528ba491c24e80c8963b08ec742844711ae2e446f38b81093618c406485cb03020ffa169c3df14ea0aac16983f7058a19745be8767080a1ed45c7870b0fd920c644c8a030de606cc53a86f10b26070470e8a5704762c74155881f0cba1d9c8748b9511ae2e446f38b810936404c3189155171a31744188c1b1a3a12a458f4b1d9d0a2c646948069093a158a58cc0c1030d160e51e8a471a0638d487481bf0b050dde70a860d1ad5092e52c8e45005d01160e1837701ae3a6477089e9129e16844a48997148e043c44d8349246a24541258044962b22f4a818fcb176230ba588c9ef135e070c818845508b6101c48d487980120e3c0e1891b08b2251422d444f90f2246c45484070282113c1dd4b0d8376246a584c621082e0efc14382890d8a03643cf4b05877219242fa4afd83860e3c89d8e4e8b0322642888afd160a4ba411d86830cce04d432f869712b22c2424e8563224a44449578581204e186c36b4b0980062e5411d8683177e0f7c99d924716fe51745be84091f5d2c1644c8b8695fb226457e8b8696031cc42e44afd9142144411d86830cbe199c9748d291012204c0ba816d15f317243938d4a8aeb20b42ba88c114ae29546ef8a1d0e8215bc7854af58e1234fa03ec79700f9206e41189ed27ad1eee3d583a1011106b619581ad0075021e3dd8087002e0564341809512b2198c2918dc102da2bd4923881b11751eee0438edf0a5e1c5c4ac923b05324f4c1698e7e835b10bc9d6418598862e3c1b88ba8823b047408b85c6810f0564aa680871a0e06bc0d69365030a2562043cd070106021c0d7815907ba4714649407d80fa310a0c2c15907ae43ac29387bb030a01a257ac017010248ec15289592b2639fa0b9c0ed02e648aa578c83126f92bb66258b93175a2d649eb84151d4d079657688b7172608ec0f28ae8901f22dc45c9247101e1ccc664849302b513960ad866683cb327c1fa8bdb116e22e492381f30006312c24e8815224a1ccc5208c3d0e1a0794621883702b602f43318b590d2e0e042724aed917222dc69f870b0e121c34387813f02b6332439d4ae9800608ec572868325fa0fe492383f72342127437e862d25312b965df823a95c330ac60894470d32000c60f416b877a0efc0b5841687d330445548b5915d60bc478c437b86f62ddc1f48bac95bb311c6218b93226e2b6e691833c828f07040dd81470c412b665e98d6f18452b564168d711f35014e237856f00ae014a568cc191ae62f8a194c32917c12b368fa8b8095930fb4a8f4a93848e0314898882d15252b063cf8620957b23946194ab98d8a188255ac99119312a866178bd316de1bbc5c545ff97d2302c60c8b5301ae17fc0084a93843a35d44604029805231aa543c0291901177e0148f3e805b00b401485de8c3b00a4016861c85e300b401482f08d6700b401486b285bf00b401482de94a700a40168d00939b00b40148ea484e700a40168272928b00b4549450d8052143249fc0291cdd160e0168582927b00b40148db2908f00a40168846883700b4014841a925700b456d46bf805200b435f486d805a00a4436492780525082491c02d005236121acc02906b12476014891c924300a4aa5491f805a55a248dc02d00523f52480c029005a24f247cc029258d1076014802d083923d60168029190523ce016802922550fbe01483ee91c300b40148f4291bf00b40148f44913700a401690e4882f00a4016841690af00b44904801805a3c9a002c02d00091ed6014802d1ee11eb601689008f3f00b447c4767805a00a4634474b805a00a449546c5805200b44934449805a00a42244073805a00a4039468b8052248a02bc02900ad19d6014891e8cbb00a464446218052246a305c0291a7517d601680291b05175e0148ca68ba300a463643979ade2cfa1c3cbd10c162f321a0d39118721dbc5f54329979235bc5a342f98eee24c207cc36301f20d7a0fec68b21f507ee0d48674838f340c63f8f07239902de3cf871110ad023e0e380eb0259023649d85e880671b0c362803a80632a5c1a08a82805f1e146d4402d805a023c578402d805a29940fd8ad5005e00cc0188af500062b640fe85d88063239c56e802d14ca07ec05b8ad4805b00b44748ac8805b07ec56a8031005e00b456088e715ba2af41b583491322295c46a8cf915e900b64738add157a00b4568893f05f22b340468ae5005e2a1c1838ab4805b24fc0468ae505f22b343cd81fb15aa00b4017925b085a2ae455a88e715ba17ec4e142f983f62b5417c85f7072d0be60fd8ad505f22bd41c3823b09be0234572802f00660ca455a833315721e244738add0d4641c47a5432985f22bd40fd8ad506521a8c1cb4329957a00cc0fd8ad5005e175c4f28d2d070e08ec0468ae5006200b47628ac10652) (ReplayFast.packedGroup 6 0x15b43c988eb269906361ef8d1121b60eea0b5c5ed11322e042fe8613167e2e14453816b113208ec0228b8925d21a3446c8b950b8212d4395849d1a1a1604683814f117623bca318b7b07be17d4260864b201a3f6a0b5d2e9047617b444c8b81008a2e2434685c10c262cfc9f484b4808b4ba444c85110dc201142fc860d1702043611d85ed1132126c7fc85c71d0a4554a5f8b8502d602f2022d2e90b0222644508511047601145c2810d0936185c84192710b8e3a1445a8b8d22aa2c945c7816b017a0294a0f818d172223b43d183a103220ebc545418d913208ec05e8b3f283e029474282ab0cd629d43b6818d0c22236c5ca869d0b064954454821306d20d8c092416b89862c7a086c899008a14442c092e9170a29d411d8b81060a05ac2b886450d3a1a7c5ca88db11ae2dfc5c887850b4203845c78513021a291c2b98e350f861be40e082d2821b22a4086932e8ae716845228a471c8a38d44e7886c81c308ec38594190fce1fb4197892910b62c3c0f6901f1d0a0b0c53b849501c216e405485e882d72264288858125d201145c08305170a05ac5c7870b28321f9c3f688230ae62e4446b88ed0b7621245ca8b8d11821dcca28457391322e3c3858b8114ea225411d8785049623045ca88db11262c3c80f866b0b520dda125c5a10f0a296452d8e451c6a21ec15b8e151f0e1ff43388057144905ae44c8581008a2e041828b8514ea1b8445087c10a2a144c2b98b950bae23b45c8824b1b8a1fdc3e38a5514b6256c71a8e151c5619ac32492fd02d62df22ebc899172a2e0497488a1047623dc2dd85d7171a1c2431a878d0e662d746b68a3d1a065514a2e4635a5d208ec40a8fb90e121e943998209092a3a142fa88ba8baf1dcca288ea88b7722645bf88a104760da41c785c31e6e43c459f80ed1c1a1e9430d8f8f25b6162c630457391321604974804517020c145c2823b11b6235c5bf8b910ae616a60868f368ae71e14289851511520ddc6aa8671164104365bf88a106d20e3c2e190f1167e03b4706810d1f1d0c1644c80450b024ba45c28a75114208ec3f88d291012204c45a8163171e2e4428a85130f0a0b4c12588db16fe113c6aa88a906d20e3c2e18b3f1c1a3f04886858b1f1d0b4e3c28a7511421a5c322869d0d3e2e5446d8b7f1236243c65d8b3f1f1e170a125cb91171e2e547f7824b1b8909be5ca8fef0f1a460a0c6c66b0b76507c05e85e70c6a2cfa082c0fd0e710116288823b25d2160434c804519ba173c2548b1f08de15bc2e98d551bbe226453a82d3165a2e541828b9104de111c2b98709202616a45c0853f0ce21e14454810510461f9c7f741058b421e144608a5914b6391471a82b71c56063408285de8ae7226453a80cb171a31747f888a90e860da410985d70ae62dea2d4c69904761c248098b81221627fc6818dc51182394c5c7430591da226497485810d32011466e8d5505a62cb4288823b0b9e12a458f85a911763a143c08b8d23ea2e043d183a116ba0c149974781913208ec7dc890104121e045ae45a99132160434c92e90a2208ec45c85f5093a158c40a85a9159a2e322fac3df11322dfc5ca8a7525d21604321924716fa517c2048a5512b625ec1dd83b90c9209fc2fa8b8f0e162632598c95b12f617d41dc4b2d9132236c137911296531e8c7fd426f8b9e12a444c823b04de404c48088798f0a2e02137c89916fe21bc2e784a904762e3462e91f5265e48d41378b8085a7144411d92e90b021a640228cdd0b9e12a458f85d3019611bc2b78d551bbe264444c8d29103a20244098b91165a34441fc8b7f16fa0b4c5948878965b22649748813172220245c7823b1a521a4c0b1881f103a1fc453a85110b021a640228cdd0b9e12a458f846f0ade174c6aa8ddf0dc222845968b951fde2a6c52a8a5912b625ec50e8e450f9a00bc13f8b8109362c245be8d0707aa23dc1ed842110ca2dec2e580d70c622cfa584c513151217d43248b08965b22645c8823b0b9a236c5bf8b2918ba4d34997923504df126c3d5826f167d2ca6349870912021d8c18287850eba2d745c0822f23e20222480c8a1265e22a463185c290f329d45c68c5d12021d0c4548b7b04260da42b9c14f06c50b4e4118ebb0e121d643b18793265d01162c0869925d2226452b80450c220b4c4048813171e2e446e2857285a7144497485810d32295c11d80450c22280c4ce889905a60f7c1fa8d1116fa1274348856311b6164c5ca8e771182192441183bd04fe1f243f58b8e85a74ba42c08a57047601143088a03113223b45c882d31702404c5c692770ae7236c5ca42d38d3222645c8910b0cd6236c80f8b951fde2302022c0450b020b4c338853f0cd6111c52b869925d22264288823b10f215cc46b945f172a491c460881510462c44433457385a619ac29f85810ce2011443c869925d22264288823b172215cc5c0901318ba2c9475d88990476404c5c6849b07be19ac2238a031a3a12a459480890f563fec13780fd167e03240e18ecc9653111c51889af16ba3cdc8d64b2589361c2c86b8e8e8ae7295c2c0869925d222642888b210ae6443c28a8099172a2e3c1978b8c9643280c71581bb0f0a29d45188511089e248c41187c3171e2c4638587e690f3226453a85810d324ba43f88d291012204c0c08b8f1722145458e844f170101162c082d30ce2)) (q (ReplayFast.packedGroup 6 0x28404a8f3300961b8c1be839b214a1f663848dc727564962376c22d033208ec47384bd069e23a446a80550872525c05088e50a220f24799905d14ae295452d8a5d132233744ad8e351222099c3768bf510b617dc37146ed8476525c78b85ed06fa42943848d4b0d610df63b78d73181d08b611d876311ce12f41a788e911aa015421c949700960284472851107923ccc480879706fa2304695839b06563c5c52b8a5b24b24a0c2f6898919ba377c71a934d045a4294449870d08861f0c45d9247093a1724057899b07022d3c5a3900124722d32221c32b1a52207c45b8aab00f644fa1bec5110ec612f446a823b069e0f24474949700961bb411d92ef06fa34a445a920a86fb4bbc11d88a7088617041be873a88871c24448849d0e52491c45d8e8505de09143ec844285df0bbc9e848a7914e08ea480c23b0e162024453c733092a0ce21e4c23b0d0602544ac866712520f2480f46ed84761d8c47384bd069e23a446a8055292e028479988a714ae1bb44c8885a8ddb1d8c25e834f11aa015411d88e711d2028479988a714ba244452d8e3514ae525c28084390dda0e5a453c8e90476239482c92410e12202444dd5450e651bb611d84bd292e17b44a18a6d19ba23943b188e7014223a440c8f3300aa1bb448f870b10124004399954519d90e5e5bd839717091bb611d88e701423ccc474805511ca1bb440c485b969e301c5d180d721752066a35896a8ddb12f447488e524822964722823b11ce17b4a4b843b0f2e250c5368cdd008a194c48f85150a262d1c8008b412076379c352840f12361bb2371cf3300aa06646678bf50c463754371878104ce4e2c51d864922151f0e74285b913d51e065c8942712d510e6474823b292e02843b188e711ca2d145e88bd9179a0e1c5e4860f0ede2f5421c861d91aa015221ccbd90476525c5a290690a022e6406b8dcb13d233744cb8a57069223041099060869f23a411d876311ce239425e861d00921804062857108721c2411f8797012a15cc1a78d1f11aa213402a8f330b46230452e89112a8a1db60cc8409208240b21a7c8e50e1208ec47380490c020e9c3b68619109a0d3c449476d8e1208ec6a58a608ae715cc5b1461d84761d8c47388e5097a10b407a90cd11aa0da402a861d0b9a1dac06285710e1208fc351884d0f2e49041098a591c8a0d2c6f2878116c51dae11d863311ca126c30081210b8d187625e876d0476239c472876b0f8618742b88613180d1f0e07a8bcd16c6184c3c0c78917911db63b1823b11aa015447280f5085a10e413c85968ed703d43b1842d16be2e7c3c486131735187611d876311ce235402a90cd06d2239407a84bd081e187426f8789018a2da4384823f12ca387c3cb8e971ab2098c10980cb0d9f39b47828cc68c3b08ec47388e5097a1b3c309861d16c91b3e47280f51ec209e45f0461d91ca03d418887630476235402a840f219a0da447384bd0c2615e44b28a850f2e2fac5f188c31ab2297410c89111592362c22983eb14a5184e4b48600897b1d8c022851104764d6447288e70c262af46118b8b0c6a34d45b78d4f0c5e1dc446a88b3185e015447483690d9e4dcc3b580ff159e12f40738c08897b103c55e8a990a2208ec3518cf904c6379452b8a5514ba036c06e8215043233744bd8911097a418c564845908a6173c0cc81b307be0fac3758a67182e18743278c31026a4c847428b190d5d1dae47286350ec608ec69a862f11d21b3c46a80550c262af45b78771185e22cc5c588e718462a640248b511e120e9c7968c171e8e54d45da85fb03322c548848a5b14ba38d4488891e8c6b08ec3b188e70c26308c55e80a12a6a18d45f3876f0b4230bc199843716a2012c1078ba511d2308c5e98ad90386015477080031e8d18d611d88e70c5e1474aa088d5174a2d444748ad900a9184e11d88e711ca22745c88b890ef61df45c08b5d0c5e1474aa080a111aa23a45bd8b3f2a6a01546b78b7e8acf01146088b5901ae2f6c1ba8c2b15c22bac0e18e991dc227a42b38949132e226c94245f98d22206424b921c8beb30ac34b869d1b86307a2ebc5d70efa2b4a2ebcb750ed630ea2e9c97d0ecd16ee2688b1e8207280c5008cdd12f6174c081864e8b530d141a382150432036c06e80288b07179c93e90be8b031c2472e457397921e245ec457197ca2db43c48c288adb519c1a38ba68933473c6f18d4488732d745c08789172110de1179144860b018c40b82c9198909be21b8438831b1ce483f873a82d7127424a80690136058c5604045913208ec974804502d6342c5c4416b808a226411d8b890d1a063445d889925d208ec0228b890d1a063480f8b8f11b22e541378b3f170229d40b58d291026058c5c88fef0f0a0c14477861086ab256c4bd8a1d16121f32182c581071e22a45228a3d1c8a340c559849906aa294a0c6c89904de2e040b588b7113208ec0228b8911b22e5459f868d25d2160428888ef11d62dfc5c8838f0f0a22a451f8a3d12b6340c169924716fa0634a2e42d3847612742b187030476019c03291a0831b192c0c6426f913201145c4823b0c5a1a3497484b50b821cac45d823b113201145c4868d25d218b42e084b50e5612748a080c100d21c8c0b585810a22491c16287ed28c6226411d84b511b209bc5ca868d0c5a1d8c62a8a571bbe355445488ef265e) (ReplayFast.packedGroup 6 0x404c46d8bef189616841a7c41513890c964778ae118222d64575836f1b9627a44cb8a0d1ff908b66158c471822312c5ac8aeb01ae372c6988cdd178a295c97e91fb206d040e0228bad189614445ed900f1b76264452b8cf315061a5c32f8c1e819b011411d8763097a08b40818d29103e20244098693188e06e4066834f187a0df424d873117de1e245bb8127845e005c11d8693086e1dfc3ad927302ae0c9443493ab24ce09d402581271d790c9646d8861064a5104371c61b009d0df625e81031a5208ec34981b9019a22dc3b1873703c607841be902507b50df602284bd02062024409822d1a5208ec34981b90ec61cdc1be8c4b00fa311c066820516ee1e245f790831822075c621881f0fe22e4c2888bc5220e307c28b85150a2644241668a5511de28743e6828707d218c475e437d808a08b406684bd040a2ddc0f081df03c607cc0818813188e34a411d869303720d3c61e88b71012310c0b187f117262aa43b1800311b6307c5ed875b0eba0c4441188cf19820f540c48bc507c229445298a89050a286c497434f84761dbc3b88bef23662dda066c103116e12f4694823b0d2606e4022822d1026311c404881f0ec614441a7800311b2236c60f80cd178a0df476089871a0e2eb458f84951a1a3e0c2e48247018210e461e876f17de420c2b3443993f63eda066c045045a0d3c46d8bdb020612f4694823b0d2606e44098c471012310c5c9876307c203344118873104a30f43ad8213057e2eb42018a4e857f08ec4f6890524e50336022822d17260d3c46d8bdb07c212f408188091886000c60f85130a2a08ec69486930372204c62381630fe22aa43b180cd0806101c2028bad1236294c54482851126288415f814f03e646f2066c045045a2e4c1a788db17b60f8425e81031012310c3f880cd0f9a45841dc40cd808a08b425e81031012310c1a78003183e144c46d8bdb047634a41698b9315520a1414480cd11ea54321a7c23b008a08b425e81031a5220241698813188e310c3498b9315521444625807d069e2f6c21c8bc507c210243d88dff026a2954333895b143a307c1dc8a890a260a2447a4439808a08b425e81031026311c11d88f71a162fbc3c48b770ede30f45c98bdb0ec612d45ac838100962024625807d1a521a4c0dc8e5d175a403c1d58d59042632f4964434f808a12f40818809102601f411d88b7045a311c6218d290d261fc45c9851111de30ac2fa8dc514ae295452d8991143a38d43e6827f069e2f141be901d07b20f6c5d6840108c648cc6838b19163e2d6426692ec86fb08ec0ba91e900f50d3e022822d097a040c4048c430fe21f3411d8d2905a6204c62386930a220ec454480cd0a7e144c29e8c1f0de217b4a1442d398861a4c235851716ae307a066c4bd020634a40b18045045a2aa433a880918860a2414383b104761a4c40f851102d61eb488385c9183e02bc0608a5311ea027c0668b58859b2f6c6238c431552312c03e8dff0f62295447a8a1d151106e611d870d0e1e1c9c6b24103845a12f43b18045047606e41698709187a040c623876f0ee22fbc1d08b768207011411684bd05a61c2c6218103178a08ec0dc868d18561a0c60f82cd17250b4e022822d02062f1411d81b90d1a30ac3418c1f1d0a2e4c25e87630a220ed439a8bef2a8608246218b770f12311c166c8ed11ae2f6c62583e1069d040e11d8763097a06e47428045045a22e434985111f0a310c453823b0d1a30ac3b18e8501d21a0c60f866b0e1a1c2461e81031ff61cec5f785b90ede311c47688d718961a746d08a5719ba47d460892db019603cc16641038e1230f43868891047630ac394820905862ddc1ed87770ee2028c5f78c470b8e185c31888ed0bda30445708b5917b6040c6f641b9808a08b45c984bd0ec6144411d81b911760f7c92383f503ca12744188bdb183e1ccc39d85930e1a1c3c0f985c90b8202bc05e85ed0e062d64615838103860cf44c58e350dee191437c41b9897a1d8c28881b90e16550c7c541b9808a08b45e28b93097a144411d8c4311760df43848c3d0372307c001866727d6312c09a85c9106e12743d88d1117b506e6022822d097a0df43848c3d0e1a1c3c04d823b188622ec5e28aa90ec6144428b85150872172439d85c1017a507c5bc80fd059e17b45ac883105a6236c476845f0416164c6158c4b11f634945d68aed0372174221cc045045a12f41be8709187a08ec62188bb07be126c24e8bef1a221dbc5ed8c4711ae23ac625834f18550df611d8045045a310c45d83df178a2e4c55484bd0ec60ed439a873317de12744438d1116f20b3c0b1817717b64b5c60f837d1856236459188eb18963044623807d08121ab454d87b114aa1924598437d8a26145428b8045045a2f6c25e823b092a2f145c98aa9069e312c46b8c470f122ddc1029273175a316c201816b0772256c4d684531f86246a0b5c285051205aa1a7c045045a2f1455484091b621a7452a895b12f62c149cc422d897a1d8c11d834f045a18bc7fc8267916a0e82116c4bd069e23a411d94970142239c472843911aa015411681990dda20243cb80951bfe3ccc52b8a5d13222444133837d0bda3c5c5fa85f710b50df611d876311ce235402a822d033212f41a788e9292e10e447286ed10121e5c6ff8a5d1222099c52d8e3514aa256c52b8cdd1322)))) (q (q (q (ReplayFast.packedGroup 6 0x2b645a840e38476017c473810122ea061c47285110c66138486688d506d2015408180e7041e045c34886831d0a1efc34e80e31126387c79884d10942306c08e81e927e21b3a08bc0e7047618cc8b785c51176045c2f484d1017a128498e83311d05083e073823b0c6622d48b785c5118e045c26885e8820708ec02f88e709c218cc46a8055219a0da4199810122ea061c06695350d46038c449822b0206083c169c8b51d7a31ea107c0cd00be04040c3823b09c22354866836911ce239402a91752a6a1a8c0718893066608ac288820f02061f043df86d501ea01143f394190fda208c8f1803b161e201c3ae88bb14ae295452c8a5d095219ac7428cdd12f63914488864f05564f4c2ec94b9026a0664667843d0196006c2a0903103621a2c0d98a2324d21ff443b889d08b22dfa081c23b0666308446a805511ce45d4a9a86a311ca1384866836901ea031c3cb920d248212a452b8a5914ba264466e8e451222173c2fb9477098a341c0cc810327560bdca5c87f110160afc44e83df17a629a45b742bf91760b5474240e380aa08ec1998633018e239444887150e261c4405e820d012a49042e28a5714aa19ac74288b9116a26444bd82bf03320bbc3df864f026a34f407180ac857f3d7406580ad026a193c3df42a399b6303a115c0851126478c857420f8d0631f2100cb4b179a36dc5f0418780be538c474823b085a040447388e50a2245d40e58049030e3cb430c88d51e1201540fc889d157a2f4c5a88b6f26e62f9c60b8607196628dc0cc8b15146907e65c58b9116fe2cfc5ae8b81170e1a7438f41878476017c080842d29c6072c473917511d2239406685112a6a061c5c58b9116fe18e459f8b5d0e3e0c445c0862f11aa3c2402a8b871966066472e87110f2e54cc5cb41cb841e496c02541878476239c8ba889d157a23a45e9842d16a223945b780770c5e2f9c3038973136627f419d802280ef23a455e937316de08ec21680492a6a239c8ba8b510bf62f4c47280cd0a22235478480551e66305c6598199162a260446085930b42295c5f38cdd00ed05ae60b87df1749049e1cb8b7e8207031c1008e6c820308ec3848101092a49cc24e805f1126040c31981271d7a221a093c23b0936525c026863309c2125438488e70d263a142df88b501d202a434789610456020c9bd410384761c24080849524e6017c08186931d0a16e469488b30e6a23a410483a68207017c474823b0e12040424a927300be040c05083a71a3d040e288823b0e12040424d849524e6017caa288930792239c7ac821303d2049c40488e50205049e11d849d110e018c1e488e50546040e46a80551e66281a080c51100be0f24384823b11ce239406687331dd61fc469488091d0a1e5c8b7810120aa224c2e48af7039603042f68b1f095223a446a80551e66230452b8a5913223374722885b0b9e07e46d48be0820323a411d842d0e123bac74288e520aa49cc9a8804b163e3e0c15f84cf073608d48dc405f808a144411d935917261c240c38bdb00be1ccc77587371a5220244098e8503e6040493985c915ee39744fd85bb015e03045e28b590c7e0f841c088d91896102456e4101847601149ac870900be3bac74287331a52061c28888930b922bdc0e580c113f616ec5ac863f18222364081405f808a061c5ed93590e122e4c066823b0936127424a9273175a017c2df888711265514031818123e22f1480f88bb03d2078c1f087f11026049c3ad8c4716ee208c1888abb13c6372202fc045175a017c9ac823b09362fbc24a849d030e2f6c3848b93019a224caa285c5178a100c08081e903c61d6c857875d1eb2410c39a882309aa186c62387f118562d646d489e3207d04060228bad030e2f6c9ac823b2a8a2f142018b9307c21c244498c5b093a221c0318495155214440558667183e04047c5873518860b4c3f8851302d60ee44ce899f1322287c73d8d170f9904060228bad030e2f6c5e2840317260f8462d935904761274384888700c6125424d8aa90a2207cc39882a318860b4c289816b077226744ad8989132226b419e867d1cf61154080821316b2186c7ac405f808a4d6411d849b17de1254240818717b61c245c980cd0d263a1434685b91a5230ac449954524e61cd40748bc5175a0824054840316ee0ea4347804d025e12a45ac8aef207e017c8174187808a4d643848511047623b44778c471856061c862815717de16842dd92731a0e2eb45e281cb093a344411686830d263a142df85b91a521cd407488db04120b24054804d0bce1b7c19284a71efd0c96a158468845b01144768c47019a407c45d8c430fe2236c65a8c4a839708ec3998eeb0e6e34a474281e31ac9061e02293590e1208ec0c38d4b039601149ac823b0e12317a0e5c045030e4d644778ae1182208ec4768c470e122aa428881cb0e663bac3f88d29103a202443281630182310c1f88aeb178a441c46d8c1f1896145c28a807d15363c641aa8a5483971c246a54187a6b21c245c9823b175a061c0e5849b093a12542df8f59110e4d2c8f841cb91de2b8411d88ed0e663bac6948e850182236c1164187975a4d643848b930476224c0e5818703d2078c6af8f58839733ec11d41878e12224c11d8d0701562f141be85c9093a34441be8325117634a40e5818686fb23bc615823b11da311c33586931a52) (ReplayFast.packedGroup 6 0x48c0254277904620dc5888c428233011408e8c1f0d3a2fbc5c9935900be30f40668511047637844608c1114ae296c6ef8e350e821d0c2548213023209dc24e88310b82164c2f6861b0dee070c5ac42778476491c0348bc503022ed4697861b16b1046611d82cf05960bac13b804b023234820f3c04518964d6408e8c1f00be30f4066823b055a2fbc0f3866b0d263a143468d29041230ac34e818b0f4a0c8c66287c31f16310c41b92551bc2084c608827504ee4b6c08c804a831703340228c4b18561a746758c4711ee20b42d08ad5088e23049348a5714aa29646ef897b1c8a1d0c32789d70316059416d885683cf01141568bef18962e4c9ac811d183e017c61e80cd047622ec80f87f11a52204c62193d70372311c28b85131bc230441a78c2b11de2c8c30a80c1204e343457b804b23e21cac0eb82cd178a341c72e83db05360eac0f39282869f406c6d042ad848e01146259359023a307c02f8c3d15520334288823b1a1617d413388bb203e1fc4694881318864f5ca4988f702c6311c28992551d66295422382db143a247415687cc84cf1eac13342b38f56420c31b8d29074109662d0859e845b20b45cb42158da246220c7c21d093105b638680e511fd047602293590a2208ec341865f0d2e199c02280031896017c09f8c3d019a05b42e285c90dfa126c24e8c2b17de04745e2818f0fe22024409949300fa406c623418f84762e4c09a86830006312c572933b02ee2f6c44387b10e1620dc621411d8d0643bc08e416d8d06199c9f58175023b07946948bbe80bf0114288823b00be04749ac87090f261e340c78c1f0d061d3c4ac86670cbe3a3c2e493551cba05b20c7c045023a017c9ac878d188e1e4c5bb879117de1c245c980cd0a2208ec32182591886063c10a822d11262364615834f1176236c1ef8bdb214e0c441598a31146e28e44c4860712222d6422d81b3082e172424a9273015213f220bc23b015e029419e849519450d3e11d87091a521cac2e085c923e2030421c8b1e845b08ec10a818f0c860964022811d00be4d643c68c470f262ddc5c980cd0a22312c03e822d11de2f6c188834f182226045cb85930fe220c425e88ba869f08ec59181570b760292116c04500be04749ac878d0c860964625807d0476063c62185130a2a311c3c98b770f222fbc55480cd0a2230ac2fa85a11b8a295452c895b1c8a3e5415b87f1069e22ec97e86710c920f7c5e2841727310856022811d00be4d643c68c470f222fbc10a8c2b0f26005c384823b24e60dec5d6864304b2310c5bb8b93019a4bbc5e2822d11b62f6c18882b307c2100c8be8a38845b011408e935925de2f140ab81e300be1e34623879117de085461585a1002e1c2411d9273175a075c0c7864304b2310c28985170f262ddc5c980cd18960b3403e8e25045a12f43f8849d0319085600b8045023a4d64384823b24e6075c32182591886144c28b805f0f1a2e4c47782150c2a4f3446c82cd17890856022811d17b630440eb864304b2310c28a851700be4d643c68c470f262ddc3c88bef1726033410a8a3114ae166c159904718950ace1888725146908565d690a717b630444c88cdd227a16a4205900f0052236406d8c2b18ae26a20c7c11d008a4d6402f87910f1a311c335823b0d1a1e4c2d18bef1856168474282ab0c86096462185130a2a145c5bb870917262aa40c79155069e312c46d8bdb24e6026c2368bad178a0acc1f08a51042a29a401488f5135a1a7c4bd864e8b4701146158bef0a2208ec58f85bb0952304462b8ae11ed90d3e0228c2b1886311c55480cd0a2208ec03e85f524d2230452a8a5912f639143278f4f0316168a0c7c045023a017c9ac87910f261e346238bef04761a3461585a11d0a0aac349866b0c860964621804d16ee1c2455480cd0a2212542dc85bf24e62eb41bd834f11b6312c03e85f524d2230452b8a5514b226444bd8e45031e193c7a785a382ca294a1a7cbad1856311c5c98bdb075211b42438bc50eaa2d6212cc045023a017c9ac878d188e1e4c5bb879117de1c245c985110476202474787ed065e1f9ca0c849d092a312c411875104b212f480f866b0d263a143468f85185649cc56f8bc50b420d3c5d644bd9a22491c5ed8bc508124cb47af4259a00a22ec0c3cb0f1125047602f88ab00be1e3c3cd94770f2a0df43ce83250e7a23a42508311019a144411d811d11ce45d446a8055030e12f403f95350b42168c3df89811046096438882d30fcd168e11d8683012a2ec4a1444d5913a0c440668981162a066483a8f5f1eca36c225ec32506fa08ec78481f90f7e227434e8be716a216843078bb50386066437b8b15158d129e7228a34830f235402a88e722ea0df41928311009a08ec0638271030e129c0c88f09113a1efc5f38b51239e181c52d44a791aa015420788e722ea08ec25391cf11861efc5528258894f103c52b8a5d13222444912906708b1061e46a8055081e0c440cc81870f7e473c6598a5714ba26444888e0920c611640658971167d12867e68f9c87e3467c34885c4872f47cc052418784761a0ca14411d915a017a080c4c9109a12542d140e38e1208ec35e884c80bf017c11d88e70202061c071811c86fb2e4444e8abc86ab1efc063816b1d32227459f432598e22dba08ec353020754d48ba80c711aa23a402a8127113a)) (q (ReplayFast.packedGroup 6 0x316c06583ed02e20d2405985d0823307040dd886c81c3011406a935904761a4c694868d185619ac04f8a171c6a047460f8511164a235c5f78c4722160384608409f81aa01149ac811d183e017c61e8aa9019a144411d8119178a027c0dc86931d0a34a41558123031506e60228119178a047460f809f02860504324864b01aa22f45c9805f187a2aa406681e71886145c28a8123050a0f9c46b8c470d8220943fb8a890ba2237c5108a2d12a62acc43e83b905b6107208cc04526b208ec08c8c4300be30f406a88d7188e14440668e1709522c7c68381b9112508b69e485ca837308b4288823b008a4d6402f8c3d01aa235c62380cd0232310c70b84a9163e341c3608213104a236c46c811d183e1c3c13d8247037222ec923849d10621724a0f80bd04ca420426f85671cc22eb2132cc4717de298c6088f150bd506e60dc8d28845b144411d804526b2017c61e80d511ae311c06681191886385c2548b1f1a0e1b04109882511b604743498e8511720994116870f04f6099c1048bef14c6304491585eb04ee24ec16083da84f72ddc6f58bad08623ac2116c23b008a4d64288805f187a035446b8c47019a04646218e1709522c7c19c4119808a4d64288823b0e1620249e98e8503cd027e06a804517264d6408e8c1f00be30f4066851104762f1446c88db11ae2f6c62381190cd622d404f818b98861c2c59287e717de208c07089311821027e0228c2b019a08ec04f8e170c9e12a434b8ae103162fbc30b85e28233011406a88d7188e236c5ed88d918562f145c99359023a307c02f8c3d019a08ec08c81e71886027c70b864f09522b840c5908317dd079e0229359101208b480f418b808a2aa4066823b0a2a144c04f882514c6193c60886970d3e178c2f585ed0c36032c5ac9211140628144a18e451b2a248a08cc04517262f1406a88db17b60f8446b8c4711b230ac9ac811d183e017c61e8aa9019a144411d8671031622ec80f87f11a52310c0dc88251c2e12a458f8119008a2f6c9ac80cd0476126c58e91f1018213dc5ac8e4907662dda0c5c045023a307c06a88d9185619c429f88d7188e236c5e28b9326b2017c61e8aa9019a144411d88b7045a310c28b88251c2e079c25483ff163e0aac16782c5059618840c58bef09363fec8aa87ab01362ddc84b879e8317144411d804526b2017c61e80d511ae311c06688b7045a310c70b84a9163e1b04109882511b6137c5318c11031609dc4688681245509de11d85e30bd6186ca20935101e508b602293590a22087e3859419030f061c3f641e7830201145ed80cd047614544128e1703ce2c745f741e78302018c338853f155212cc6088d2f0bda186c5ac8259070228145058e4512223f0c491411997de36a4517895b02320a241de409f93ea254c4f785150a2e011455480cd0a2208ec1f0938b077a10042038403080a0a2414287c9175a294c01487410e8602cc04f84a90426032c58f813b829e0d9a091c5130a2e03340a088f5027a294c41d821e82332094289851712b6287454487cd11ea0a1c1dd840714a503560228c4b17264d6408e8c1f00be30f40668511047603545bb811917de048c13b8de1182204ec0c58a1514b223042fa868d11d6185462385c1093a12f20c5c23b008a2ddc9ac805f187a03342888deb0e821d0c5d684a904262c7c7069351029e03cc545836708ba0eba09dc23b008a017c61e811917de312c066811d183e14449ac80d516ee048c13b8de118222e4c45d866b0d1a30ac0c5869d11da23045ed90a714ae063c6ef8bad0e821d0c254821326a22c7c70680f3029e4aa2091c04517264d6408e8c1f00be30f4066823b0fe234a440488130d26310c62393d7069e37846158c1111de185487d8bdb1a1a47c47bb93511759046602280d516ee312c9ac811d183e017c61e8aa9019a144411d849b1d1e310c28b85150a2620dc08c81231176420c3f88d29102630440b18c470d5a49dc116802d24aa2f6c038821711de0fa43188c9c824720dc28985150a2e011455480cd0a2208ec3358e850d1a0aac8aa8c2b0d3a368492a8a5714aa085c6ef897b0e82193c2548b1f0136182c3cf813b0c41046606a804518962e4c9ac811d183e017c066823b0246046471987a30e1e3eb47fd4119808a017c9ac8b93189630f428880d50476126c7478c43106e2ddc62384bd0d2220c42d285a70b5e140c7fc40d5808a312c5c99359023a307c02f8c3d15520334288823b03ce048c13b811909361eac15982670f762c942e08d0b0bea3fec6088c430bda18c461588c116f2145c28a85131e322d6452b8a5914b620c42fc80d51bbe391471a8593188e0adc543412395521fc469488091026058c1fc83fd18864f5c6238bc517b6145428987b10282246c3258eb2823301145f781e718962e4c9ac811d183e017c61e8aa9019a144411d82771bc2304408c88ef11d62c8c30a8bdb188e06048d082ab07ee2f142048dff0f6205040a1813d1d12295c52c856f08de377c72283590a8214f443d411983ce22e4288804500be30f49ac8c4b04ee033408e8c1f18561a744608a571bbe1d0c52c8e4517de079c1238aa902321e9462388f7031616844eb84470a7e19c415b82db12390466066804500be30f408e8c1f0d3a230452b8ddf0e86084c11d935902322f6c688846508ce127413d85c10b92) (ReplayFast.packedGroup 6 0x2543df8ff511ca0df43cb805f019a08ec1aa925b064a52e4186880b0fe62a646178bd3261a2d44011821b249e0fb42098a52812f010c04a8f3300aa2394022805f019a524c52b8ddf266222749a640718fe6025a022c04311ca017c066851104760f2404f80550316239c79981b911d2087c3cb80452926295c52c89911bbe391403887f1116a41549a9938f038e3fcc9c8822d0a2e14546d48f2917c22a145f48b6512423c5c5cd40718086027c02a81b911ca062c02f8511079208ec4738f33043e524c52e891114b2391452b8ddf121223a402288bb0cd61a4474282ab00e222cc074812304ce18043b580488247010c02a805f1e66524c52d8e3514b2391452a897b14ae377c4c888630f2e1b54066851104764d4c9c781c70b6608b413b8be117c62a145f48beb247e385cabb864f124212a409a812317362c7c2c88199029e09ee6e981ac84ef16846f3926918163034546856b023108b67ba8bed0c1e4c4a038c0430f2e015402f80cd0f4e1ea44569353038e01c45ba8c0f17da0be461d407180be4e3c0218797019a144411d8cb70e821d0c22684a9042608741bf8311146a297c10d8b1f00e2220455b835f080224aa10fc8e9079208ec4738f3300aa23943858809164a407c25287e70fda079c3498e850106208c2c682990f5222ac45681d111822c7c0cc804d14ae29742648f0f132224443558819231e2ef442d8e47006906e60c5809f0a22010c1e488e711ca06e445588e9008a20240f340458476010c31786330bda3ccc02a805f019a01143cb93132926295c52c8a5b19ba377c7228e35271e071c32990a5040210ec28b85150a262a5c8e38ab300362d1c0048a868373144445b821f008606e40c5809f0a220f244738f3300be033445c88e50f4e239c9a987970f520f7c02a88e9115a524c52b8a5914ba377c7228911271e071c11680f5196e1d0c2268213043a0dfc831831100e20664229826588024352116c8e5045a08ea0dcc043116e0f7c0c5809f0a220f2411d88e71e660154472805f019a23a445c81e70f2e4154a4993530372295c52e8f17085a377c488938f038e08b63b6927f248d071ea218c068373010c474809f00aa23940c585110792239c799805f20b229647228a571bbe26444598369019a06e40e3885a83cf1c2ca0c87ed1f16240458341c780be295c66e8bc11bbe010c3cb938f038e17fc5d341c7838e2e7c5cd8ba11fa22d020e3c0cd14ae377c3a0856f14b239144c88045081e489490c8329136a006c08c41b991d2239c4728ed901ea13a43cb938d09e60d2c65b893126b5062e02188e70086239411d805f0a2203540c380f511d2047430c80a1013e01541e480cd03163a3c8b785c715ee1e5c7428d2922aa02f43868b1f099a224c39c84a9234a29ac1678195198e032c075893b007632ac200912114ae29644c88ddf1c8a368c85d41959cfe1b6a0c5c09f008608ec02f851101aa061c47280f511d2047430c80a100aa0f2406684951df2032c07594cb0e1e32a419881ed0332333c0c581950bc61a5c2c78f7d038e1fbc52b8a2d0f2e31bc4c88ddf196e01c49bf94f104e248920cac8e50d561c742548cad0f2e44848468a57116626446ef836926fe36b42b6418b8db63b5a0c3c11d0c323a6c1a993e91df23bc46be411d8142239447386010c26012206ac23b0142239406a8a9f11ce497430040d584764d4430c88e90142013447381a31739027e46a804280e30d2c5d54043808a14449ac804300e2310c38588092832061c80f4071808a0354823804500be30f49ac80d50086235c6238825019a027c6ef8a3111b62f6c559811d183e145450c8997142e38d44a78a1112b62e4c554823b00e22fbc2d08da90232062c3f887c70c92191445d86f707be17b41de85c1178a038624e924680e3011411d804326b2420c608805f187a035446b8c47104a047460f85130a2a027c6ef8a31142e253c55480cd00e21fc4694887d02c6246c0448ff9018217b40048b5880e31b84022823b00864d648418ae11822126c04f8a19132e285c71a8a1112b603545c9811d183e144445d83df00e2192433880e1031244f40dd8bad032a2f142039398832b08ec45d86e1248e0324218832b0b26169437b803b0dae17b4575950505f608b2070c04311760f7c022805f187a035446b8c47104a033404f8ddf14622acc08e8c1f0a261454508895b15521444529891b15e222043e38593077a03245e240718476010c45d83df008a017c61e935901aa235c6238825019a027c6ef8a3115661b848418ae10936285c71a8a1112f6047460f8aa90a22193c0388bc50192164c44086f5061207040dd8a5280e3050409e81b90f69010e04f8ddf14622864488899712de285c71a894f142225ec06a804517264d6408e8c1f00be30f455480cd047619ac742868d055630ac46d8bdb01c2310c0f38c47104a062c5f7826716ee429c188888104ca010c038869f12560654327418b808a48e40c58c1084cb1a3461581c107da275c22d8bef06fe099c5bb4043904a144c28a804517b608ec3468c2b1d0a0aac55480cd0cea21b448d8a5312322fbc1338b77214e086c129824f00860cec7bc41e791ae03520dcc40514a5062e11d85150a2e01145ed8aa9019a20942d0921113ae2d64184861b02321bd434b864b0d3e3e3c2f38a53175a))) (q (q (ReplayFast.packedGroup 6 0xb463c7870911ca383c6688c63046a0cac2c683651e3e4cf2166c78f0e12239c60a88e5088e2d346b78ba11c1e3344631839b046a057c2c6804b237109e61568c19117a239c7998c1511ca22840358b6b118229647228a3517c608ec300827900910ab64738c05170e305447288a100d620b41568b6b06221bbc3b8941517422f8c11d807510890ab6450806b105a301445e88e71e660ab45d08f171c020b047328ad68583377ca1642ad914201ac416873d117a239c7998c05182a35bc9078b4d14ae3b64a9e8cdd0bda2b4214dc375249e45344d54277899a1292132c5a1284a47d2112c8a31a0d079e04280810dad06363a589670449041e08388ef0319041e0f3818d11d2041c44c82c1172a2e1c5c4869d04ed041e6258c2b183e1a7408341e79012404c3418edd031a23b499d85b1093a37320c6c80920261c240c682650f1e1ac447281e722b208fc2bc9039086e2efc40780c2831b2024384868d203e0634033806307ee0b3c162934115ea12544c6418d8d1a407c47588e710121c240c68793059a3e2c3998899093a12541568b791bb20b420c6c68d203e23ac473880920261c2416d876305f2063457a849d0536491c15688990c222e545c08b87170a2df435685fd05d6417217cc7630d1a407c47588e710121cbc5358a710fd20a6c41182f911320ab660f8c47055a312a17ccb93172a2e1c5c2909922120bae682932e85b720243848f8b09d229ac3f48edd0cf645da166c68d203e202438487931f161ccc24e8495248e2de493984b5215607f42f686fd05a2188a132c80920261c2447b878d208621244ec87e714d60b0c80b8e85055e099458342c1913220248098b8116f61c2447688ef17222e243c2860d0582295c6aa93690f263e2c3998209093a3a14165cd11203d0b0644c88a111de2e245ca880905822df497e8ae91d0a2e1c7ec869d1c050b064778b89082a31cc68d8823170e1a0c496933a855b407c321880904760a6c60886ad020e30f4156862917dd0ab64168fe685371c2c11d90fb0c2a06042e08d0d23421274162898c84cb1c2411d88bb248e0fdc1fc849d102a170439987390b924bf43c9820b0c5a47ca083c7090c86001411d8107178a202413b8bad082a3c0c52b8a551312256c4bd864d0cd6407c1ef83b904fe1fa43f6858920721ccc39c85c917261e4c0f980af06f60cf2083c10716b21c2445e8005047609943358e850c9a3f644bd88231eb5099611d901f05360fdc1fc862d23410806057833c820f22f432188090e12001411d810704ca30ac14d866b0d263a143268f8509ba25ec78e8a0104010a6e404823b25fa407c40a924684cb2024384868d203e055c1e3924722be341a083c80901fe09dc5d68b930476404c5e282651a623c0c577810714ba23bc4888d8717b509de4048709000a08ec9a89273092a1ccc39c8793041629ac03182cf0fd21abc411866b24ad09965e288bd0c8603fc5c988090e12001411d8bad1d5a0dbc20a8f0302ae295c52a8dfb1322256c4bd805d0c9a084c3358ee3203e0f7c1dc827f0fda263481c8065072e1722100c78d0f22269462341b5850e0a14529419b91ce2e8a09bce45142a300207cc4f51df103667818f991eb90336192917528ee4024652837c812f43fc8854077865a03e202fc4952291014e30c8b9c808b053c0798a8a8087126c285850f0afe46c490340058086239c022804322ea235402188e500a603d4022809711d2017c8048201064a0c443e080cd00aa01dc10f800515322e2c617950306fe230c52b8a5914ba377c72289110e8622046e4821b057224aa002c0cd0476227453a8b8d1fe2210c4618a5714b229746ef8e450e82425c7da8dc9095215bc237851b0ff638344e995350c72001402b844901b206d409b819a843f031c355889d1541080602f8043008a014c47280f5047618cc05094d52a6a51dc46a88e700aa45d403b93b119e206e644e8c2e80a7010c02288e506fa010c473804500a645d430e8077808a010c11d809711d2402420087c111ca017c06688bd0316104c208840f018e0cac77b8ecf1d0a1cb43df869d037230bca8188c114ae377c3a18741042612a41af88ad115e0e6c82480768373033444e8b8d1fe2230452b8a591bbe39143a08fb50ade11bc2e9851a8317066483a84091f99048e307820080a7010c473804500be4ddc0229175008608ec46a805500a60284a9a810319e2496ca3b40538086235402a882d118629744888a591c8a23a402280cd064a52e4091889d00a5048e5718b7e80a71504021809711d21f0402288e5019a2a645c58bd316a20e0446a88e700aa540c8ba88c314ae29746ef89110e822b2415c8052813f1a2c51187fc812f010c46a80430476011447380970142015404a88e50f2e017c066837d1fea1efc8ba85150a261a74a498a5714b2377c722809f11d245d47fa832529262964722830d14ba2444a5c880b0fe630bc5e9930d16a2008c10d924f07da33a204fcff511ca0df411d861901421e5c47494b90fe630bc9b593c10e81025e0218055012a3ccc04b804311ca017ca498a5d122229647228a5719ba0114474823b0c5e02543cb80cd06fa3fd43df953522ea027c07f94d5064a52e4186880b0fe62a645508c2f17a64dac9869373159e086c83184d506fe084c0cc82651255027e02291750086) (ReplayFast.packedGroup 6 0x2ebca7d811f174e03c407c8b9f066a37f2078c8e7174623945d58baf023e53ec5d38109168219ac34180f115a9066e1858ac2823f23a447380c711ca08ec3c780ef047e1e5c5d586bd173204245a08ba301de2d7c5cd85d5069503be13280ef173608ec0cd8b7b0c5e49c439040efa9f6239c202833502122d045d18b9f0bf616840cd88e91732070c37b8a0b122227fc681879d09be10dc063870911aa2ebc07783c923f6016c5d4880f023d0186341811f116e0182132c8e51755066e0cd88e9074653ec1328b7b0cd64154390426582122d042028b9f0bf61b8419a8b9903862e9c5cd88e504ca2eaa202c0a129f50e8e4748b7b02122d04a7d80a1173e17ec370833511ca2e640e186f3140627fc66e8d0319da23545d7867f1f661c82084cb7b021223a45cc4109874622b411d863302121ea43d78405226a2e945d58b9b174e239c5d188d501422ebc5258b9e8213111c1d188ad047618cc3908a9f0f4241b45d58ba711ce2e8c46a8baf105a0d2c5168d031d22016c0849110874708ec31988b311ce13a41d180c689d31a0c27a43a38c6623545d788e517562e8c1d28b5f07461fc4404881f1a523a1465c8ba90182126c7388b9b0d6e2e7a1d1c63309e623545d780f111ca2eac1d18ba3074a2284274807d069628b4681924089ef34342e285c1017a030424e870f110d13d631985c50746239404a82d300c202f40f780c3018d13ce11d83b50936022a19dc63106751376002864c8447088c205834483b319d40ec895e89ab217436944cf800a1f2a25ec69921c51296039898288df1724057899a88c708247fd446186d20db47768b6288bb39c47c790bf198d11268ac8d508027004c1ed416b82d6302221cc7570da50d76269835d0bd510ae03a8bc8863701fc18d441d9046244c3cb4219906a08646ac44179e5a392c37f8df4880f26e47ae44058c5e3a7a1f8cf8d18ca1a5c25494bb11810fa642b86f68793280c4ff8cdd1a063b1c5fe9108877b3424a4843b38a621faa120c2f318b1077e0ef8240872f3adc1baca2f143a00147854359807e270a1aac017099e4b3a190c70d08ea1cca17dd47d0e121e3c7c942a3854630a2164cc25038a302a13bcb6d038a2da2125c0050cb5030e40480c2838b1a8c34c80550006016a0cacc2518522db4507938c827f3ca46d48b6482432f943b48c24823f1a0c357815321de35ec33c4113832a0484474811311de23b43e0813f038a092c5c88895023d092e3e088ed11d223bc0898121032a04fc44c81c5955230ac6238bef172630f45ac8c1f0d3a16844168ad5118219c43378a591c8a36a415b868b144622743fe413f91d223b409f82c32765065646d88e92651048646d88e911da4c0c99488ed011e23bc474812117262e245c08b8d170a18e42a1412191da023c09088e9113a06540e2889917dd071647488ed1132304461a800f058604fc60f419591d2226461e412191de23a44768aef011e315a08fc89914ea2e245c08b871fe2183434e824b1181044e47488ed0ec60b0c3bc408f91b623bc30d82d3023e04840898e850d221a0c45c8195011e09da0cac29927a626348ff852b032a178a08fc61b05a6236c47788e9023e4bf41fa8e850d221a0c1968299038a341c05e94cb07aa118c230812c838b186c24684c30e2e04bc8a394c1032a0714283411f8c36047a13bc8db11d24ecc08387bd0585044e16988e911761704688849d2765023e090808f117617042e28d110922154405e87ed03da224a047c39f02420d5446d88ef1d0a1a4419688b90642023c2df80bd025e09dc01d86db26be5064a7391ff0226179213bcd77085637ea097c4cd1d39023e1cf9147011e04bc2398c651bf504bea65898d052600ec59985e682431c2c38b8719017a0fc460d411f86aa23bc08f839f008e0bec63d8277065a048438b80bd299604ba13bc6af219e3442090c691065a53040909147025e1234a654121817a130c856411f91d2236c47793b321061c2c4048b25093649c43498e85065a22e439c8e590b8e306c13b82c914d614ac283921f0242047c435935f08d10bee06082fa86ab1a0c34294290d5e149c68842c391b623bc474870b10123e2c399849d092a34444c9898d203e0b0c74242959fe244220b0c6911d0a1a0c923816105290cee24d808b1c090cb63488e850d060a5c60142f991420be217dc39f0fa106769238986826306740d2813085f3226457342eb95e63d946c5424d8b4217dc25986f7049a13ac0dd804112321d2a02dc05b170d03e68b780f91ce1072ea7181ca80b7016c86842db874a433213bc47904ed016e02d88e9179d0b4684486f8855b01d43138f17009a068c28c4279a4ba010a02dc05b0c3905b6387870902d901ae3858e5c80b7239c60a88a100d62e1c02d8d4116d609e41668be3146a28e4488906303324bbc1568c190dde2e8472e870d008a03cc45792da859b047411d42ad8e12016c6a0827916d62e1c4738c15114201ac5f18a35112628e44889063033239743648d0684f32394450806b0f2e20b460c878f09d1016e47282ad18321c243c7827910461e5c769880900b509e61568c190f1e1c2445e88e71e6630145c38c1511ca111c13c82cd074a3b64a9e83330bda0b6c6688c63046a0b442c6811b23710b6e2238ba113760dac9078e3914ae12a44c88cd51a65)) (q (ReplayFast.packedGroup 6 0x7ac2e280bd02c107ae348919f06f1058611d832b1dee0e6c45987631a56028403b88e911ca17142e091f1283e1abca988dbf07be10041e1821326ce504c52b8a5b1046377c71a81210e86485c5ea8c0b1ece2d4a038c8e70026014c03b823b11d2239402d8055065608343dc842d1c92058477b80710b363a142e285c1037202bc81391f1283e376c357953107be10041e193672826295c52d8a5d104626246ef8e351222048490b80231ba22d8c5b48f671679058611d832b11261c6c23b8e9b08f6170203bc23b0656224c47488e524b618bc106853f00c601c438d851d1a262bec23d407187ee204414c82d505de0c9a029c23b0656224c3848053023a2a7c31787a704f1014e472832b0476004c494879711261c3438488e911ce01540298f330daa4d4c0389493073634aca4b8eed0f52295c52d8443009617b43e189891bbe38d445d928308764e3c9238213214a12746d2874908de16241c0876f168d014e156805280e308ec195801311261c2447280c51252218c3cb870d11d2239c02d80551e661b5426c949314ae295452c8ddf12f639140e385a3042601c433588b90d22193c29b85b3026a164413d4013865632a4009407191ca239c3cb935311ca0154a498a571bbe4e3c52e891114b239140628071038e168c65b8077089a0e7451a837f0622086c1af8beb150a2204200830d125501de65b813f089a1fc451a831111762d1c1ef8a7280e308b46144013a8fa07ac11d832b02c22394473805b00aa004c050925b07363ccc36a80770b4e10b407a8a570ec6377c81a88e500aa08ec3cb845d00e24cc2009c8e700aa016c8ba869d11d240240f5805511ca169c00985a905420c92009ca591c8a295450e823b0656058445d801310221c64108825a8b530cac1fc83c512760d9a2d3d52929250a860f585a70e320a84ac1825a8b4f23a447288e700aa0caca49917514aa296452e8a1d1c8a244400983df0b4e0f742008e631dce0dfc7c08f748b4f0cac8e2401384760cac0b088e911ca22ec6a6801283d70cac0f588928b4b23942eb8abd185e1dc45b745a3818a300498843598c1e0d62041c05b231600446038bcd18122da45f0871f181d020604180810359167e1fb915323a1166e72e81ef0e2e03cca299048828b1e6c18d86dc8043025402d85cd143a25ec22388e50f2e239c002889d22ea3fd43e58f470fea1f4c3fb86550c9a05a4310894b11ba51dc0a280210bf61bac5a8954126e629345b741458ee218d419240219a3a12ec72d828705c205146438b0b1fed007e00f80210679004e4728797012a0cac47388bb0fe2004c13f87cd17ae310461c90330682496c5b9401380260f5228ec89308ee11f62e086e50b9111ee04a88e711aa3ccc47288a10ab6524c52c8e4514aa25ec47486d510c61e5c195866b11721a4c348816111261c6c23d847d0b36374c0d685910b2616cc317851d1a2610b431d876310f62204a5b880a8b37384c02d41b98cd6228446a855b11ca239c3218bb10b363ccc2cf81b928ee4ddc4608a57058254d20dcc82d03723fc22cfc8e52a6d166e1958ef722de07bc47e458989524c3c8708c0e88bb23941be88e50b1222ec1fc859f08ba166a2cfc8e50f2e22842ad88e711d2295c2bc8ddf0142168c450859f0ab5162647287971142156c47388e90b12166c52b85791bbe16942cfc1cb0b3d1696473858911ca22842ad85a38666167e998889d26a5166e3cb88a10ab64424a9a4589a2de39748cf8491118d15e652c8e45027e45d22b6c40f2a2a48a20f2c6970ada156c34e805b03ca02546cb892883cb1a5c0f288bb151e198a2b6c8db11aa2f6a033c91b0ade26c47228899210615a446a8bef00ce15b22b7c91b06d6116c6d583eb1571019e46a80030ec61dbc3c48c3d16ee1c24aa2846d0b76170439990450aaa019c29a456d910622043f888231176234c1e08157125230f44128c428ad306645e245678806361c811938a8ab7015462545438a2e144c560453f9d0a04221d1c3a30b89146e19182d48a3320ac9be45158de2173c2b486b28a171c648f045038656397464b87150e26324c079928906cd13d630b907289e7532c69042558f0e0952274c7f10cd622ea0a3c7f90ff607040a3893f077e076c3cf43e58e1a0f92212c8b50849118e45d842584a2107e14c8e84880b18c408441618d260582084cbf102110f263d58462876b02f41d743a3957e02f202dc05b170d0cc617e81af0b1e00ea185c4230849016e02d8899183d0a0e440887d0576151c32e425b866250d20c3c23b02bf057c2368791093609940c38d43098a0c2c12d8d3282bf099424d811f05063a14044815702be54820c3c791030d0d2e0be81b085ef409c5bc83da854b0bdc152430ba5a6126c3c88709076a240c4fd857d0ab509963c887090936350c7c181e302ad061e38488130769047e38791b2821317042e2849723e201a2030c68300c2341c509407380e6107a078c82b0ecd03be44988d30fd20f343f487e729b607b458b8495015217aa05fc0c7175a22645bd40678e22215400180bf0eb21d6c8b485db09a608bc968803b1dd23284904806723fe29fa063c0c729f6047c5d3810901de01245af8b4111ca239c5d58ba304ca2e6c0788003174238bc0c38b9e84cb239c472860081e3239c5d1810916822e6c30788e51756) (ReplayFast.packedGroup 6 0x14c411866b11aa0154799923d0ca101ee0068ef707a6008c03d8ccd18f501ee006807b0b9217040ba86e480f73bdc246849518f6014c3ea87f1001a0f4c02c88230046004c06390ef0106052c31586331c7a212c02a8f3311d2230452b8a5913223374722885b0ada05ac1949511138100360298023001a1f5c64883d8801b008c029817b1dee0034043808d00f61722046c491011a01a2043c02300a605ec00691b70c66021a03bc0771909021e55f807b91723a1414c83d8801b00340c08183117501966a283491f8e2f32006c02300a605ec00684750fc633342e4400d91aa0164009802300a605ec38b91790c6603ec31581ef0fda01dc77b83c728321b5445d85b902fe08940d8858d001901660298023002607bc02c808700ca01ec0bd40658c322bdc03180650e2e123424a847508e6289ca0c85e90bc61a1406092751e7603ac2c786da810f01640f780530046021c034806101f204240bdcd071c0e0ce2084c08700d21244742916e81f3028c77b87170a4a2aba046c8911a0e11d49e940878046186402c83f705320f541ec88911a0e4f4c64284790119016630c805300461f5c02c83d918f6020e0318ccd2095014e00980530532020c4488d07010e186405680f900d22bdc246849508e6289c0608e8520f903e62b0855e815b1f9c633852515ee01a2043c0530106341c4488023191a0a640438c67192a03e2043c05301060f4c1e38d071122008c6468077053e004c043800d021211cc47388d5084a31ec36a85c9015a05ec07d81b08213014c3ee80831a0e2c7c07cc05301060f1c68380230026239c2128103015b18cc55f408780a61f740418d070046323403b8299010e03e4451848d092202b207cc4731d0a1722056c8e711ca235436a93a2810f004c473880918f6030408140838046323444987110026021c77b812d00a60a64056810901f213642e2941f23e224a42e0919f0aae020c3f28077053e239c46a88e90daa07542c881b1001902b60118c8d1dee021c0968013125218643158102810f107c029408380a60a64742889300a60f2c3ed88ba80ef0a7c14c808712ba48ec01d8587220613941e98ef680a7008c646805300ee3bdc05183dc80ef01dc02980231122341c3f784750b8218cc8db902719c901de0118ccd010631ec923825080a701dc02980838ac2154c3f54053804601dc666805280ef17142e4862f17ee504a029d21f004601a44488ece8047004c01183cf07a2069c77b81ef02b6028c03d892911d2014c03b88d518f61a4482b83b280ef17142e4862f2825008e0f7802280e32dfc5c08a3516b9008e011801311d201c477b8717079a020c21f80530fde11d423c852b22de438403b86fb0db5020e0388ef7079a0f0438b88e90046016c20088e711aa3ccc02a88c514aa25ec04180ad0cd622d43f681618a221932056c8e700261abc80f8b190205020e0d092370c66074a03bc43508660032038cd07067201c43f283db00ee382c00988e7117204b408140779a0e0ce403887e507b6491c45c855122dd01c646a80710672341c474801320ae4c847428077007606ac97f91f118f61abc1e187ea80ef0bd46e98c910fd501c619c871111d2004c029843511ca502a030c6191f89014e71e9142804707bc03040138476004c01186830e59008e04a801391aa016c11d832b00aa2394009889300a601c45d887130f2e0584040953500ee04b40dc8011019602b4813802311760f6c1eb82c7227d008e029823b00e2020403b801301060cac449871300b623945d8879700aa23a40b09535025a06e400880cb015a02bc724910914ba244452b898911ce45d436a83df07ee46ec011853f1a6a07e422e8dd11561020e009823b0656224c038871300a6020403b805b11ca2ec43cb805511d20584a9a812d0372004406580ad015e0ec4041910914ba244452b898911ce45d436a862f03f222bc11d808111ca34d44748e49176201541958361080211743f888bb07be008c7b38dd116c502b611d832b112617142e480ad0c5e2c4c45788bb078a0d82096c63313b5020619981ca80ef08ec349866b11ce058479988e500a601c45d887970656004c449871311d2016c02a9535221229544bd864f026a02040e88077073a039405e8633025901de47288e900a608ec0388bb10f2e0584a9a88e722ea3a14155866b00aa016c1d881b91c9201da0b0c23b0656004c44980710e262ec4473861902c106e61d8805511ca23a4029823b00e22ec43cb81cb0106239c8ba832b0026224c38985ed0bf654d40b0c0f3198e17a46e0903c81072d1459e8f7516aa07dc5a840778d3a442452d89510c9a193c71a8a571286004453686f30de205947a0853d12961882038c05300262394473805b00aa08ec19580710c323ccc0b080770cd622e474282991d9e0f6c20081351bde4d9a03bc23b0656004c02980710c32058477b88e700ee224c04186af117647c458985c8810708ec038861911ce004c02980770656058477b84d9115622bc319804b0daa3ccc2f688e911ca015492381b91516032c3808037283e020c6ed803b0b92208c29085570b2106e647488e51a56167a0b0c23b0656224c472871b08f614741fc938880e3014c11d832b0026224c03880a102c21c6c23d92be82c308ec03888e70026014c03b832b1126016c02a8ef70372))))) (q (q (q (ReplayFast.packedGroup 6 0x1de47288e7180e0154006819917a210243ce805101fe1c4403b8cf7016e10f412f80fb1322295c5418dff20ba016c411841d0d2e1d6c262822f280e06c4331817f03a901de3e7871111ca239c60380550f3a014407f8bd1001a06640258437011a097c4c88a571bfe01dc449408d8f3a0e6c92c40778e2223940068823083a112478d405191ce2d3c03b805111ce02346038b4f00ee55045f288e51eea2f440068199184a23543b784b300aa10247d2936714de295c6138ddf02421ea4a4b8f1e811b350403bc23b11ce2db44728f7517a200340cc88a1171201dc612808780a6004e009906280ef00340cc88e717a22e241f08b4f16da23947ba8077018e45d43c7823f11aa1ae47b28a6880ef18cc1ce906d22e901860e185fb0d320f847bc8019135e26c44d98cdd1bbe391471a9577156626a42a28a8680bf23940268c3b00be01845c688e716e230945ea800d03320f841bf8f79286e23c45a9406180be239c4728c3b184a03144d88e45196e1e5c9bb82ad01ed017e450805316e22f540638373001a06644728c3b11ce309401090631719008600689ab191e340c00591cf00b5004e416932c801b23a403b88e70026008402f8061001a2f345eb8bd517a223945ec94f1142a296446a91fb00a901de11d80770c5e18cc473802100be018400688e511d22f341c38bd717aa2f645a28d27179101de473802100c2017c00688e511d22f341c38bd717aa2f6404383a5168a349c5e480772011021e01088e91dda402202cc1e11595008611d88e511ce028c010871d001a02343cb808700be033c3b280e1180e01645f08da901d628b202cc05f0c5e535402c40eb8026017c00680950f2e111c4508d03100e014a070c0210e3a45d4010871d001a023406780a30f2e021c6c780e12a8251da070c05f00b1033e02f8013018e22846078c291eea35bc02940a380421c7400680a2811b0034010871d11ce0234051c89d1015023603080210bae00343cb80870026017c0638195011a303c1518b751eea52a46f585fb01ae000c02d924d142d023601080870026031c9b18c70810f0084030936c80432284010805280f718bc3d38042804308ec02f8061001a239c00980c7081e23949b38a5d1222295c6ef8991012a270445e8f3300b61e5c22388a100f6457433e801b06d600846058c09181a301c444822304422b24a4b8b4b1dce449c0e180cf07be0fac2a188010cb613a493440218026031c22388e700f60dac02f8061001a103c472936714b2391452a897b14ae264404a89c1117a3ccc02d8d9309ba19ac010800d0f2e01846178b53184a4154a4b80c5196d008600980c7001a025402d806100be239c20788e526ce29544bd88bd1e66270426e866b14b239143cb8021049630c482a834080f7003447288bd00be018400993530d562e2c03bc26720a9008600688e5117a111c02f806100261fc4010880b26a61aac82a87a7074100863f8800d012a016c02f80610026031c20788e526ce29744888a5512f6295c6ef8991138222f479987971142457433e913d09ba088400d866b124e22ec1ef845308aa008443a86eb20aa071a02fc8e511d201dc7e6807711ce017c00687971a8223a48ba809500b601842d2823b0026031c46a80550d3a386435589d5239e0d5c13187f316c215e203bc05f001a3504474806100262354843405f8476003430c8077002e1c3424a8af700be525c7c187a70f42013447380951a5223a446a88ad0e72015403d8131087e38fa03dc0610026003407a8597002e031c00a906b1c7e032c200912114ae26441a3867d08c1017e30c805f00ef4bbc03b941f0c32171ca658d0700264fa41a940778c32018466385e90b16047426b406180f6018403b87f1001a239c472809511761e5c02d866b11aa45d402a869d1182020e52a897b09b90196026848680c308ec9238691010e22ac032916f00c251f424893f50e9a4f32032c065010e1e6c006807701061d8c46a805511ca1e5c04a805b11ce23a48ba869d11822964722880b00b251dc07a85a1296e2202043c00d00ee020c3f8823b248e1a4400980c711aa01544728797012a016c473806511d245d434e88c114ba244440583df010e016407a90cd0d9a0da4207845326e60c443f98b72810f347c08b8352810701dc3f8823b01c21ac203bc07700f7019417d823a80ef239446a800d012a01dc3cb88e700ca08ec00980c700aa3ccc4608a591c8a01ec0cd879b09c203d4a9786cd081e092c7fa407b9a6a51dca9b8da922e901de0068077012a016a03bc8d504760194009807701ce066a03bc055001a1e5c47380651a6a23a48ba869d118215e41be406591d208ec19980130a021e7400680c711ca025447380a10f2e235402a880714ae2644032821300b21c240af92c91a6642bc025937b237222bc53040598026040a006c00d0475014e46a855a8047090496283d8801b014c01180771a0e0ce43f083d5001a1a44923400d83de01dc096800d01460ce42e2862f009601640ad805302aa38f43158f330b92120402a80231a0e1f841ea80130e22212c7058823018e48c447488af1156201c2ff94d114ae2a4caa78427138e2db45b48e4116c901de00680231dee1c5c1e9807b0fda11d403b8ccd204901de0068ef707a61c5c03d87ed08ea14440f78077026a239c23e805b00b2) (q (ReplayFast.packedGroup 6 0x224c6fd8087026604ac2e294cb041e0cb2043c0c118f61abc19680a480ff00340cc88e5172229d40168797171e202c05b8a3480a3002c063800d03322284028407580ea0284192407591ca4e5400580c706d600340cc840311423d7c028c9af1356264468180d900a5004e46a800b11ca01546a080130f361e9c10f837c8027002c02a8d410476239468f83a7059a03d4073821e801725e403a88e5005a239c00681990016004c0288b8317962fec1f0807f063605145a4817928722d9c5ef8657135e26c448489c71c8a39cc384854880a32354009800b00ea23944738051010210b4156808701421ee2040c8e511ce0284024805f0c024dda028c07511ca01fc0408049082e239c02a8619067e00b40068199011a03543cb80510f1e1c248368e1f241a12a407b80cf16fd03de016805500b61a7447280f7168a2f242b98f570c1e0ef207bc05511ca00b400681990eda3d946c0405180b61a740fc8051145a340c6c086cc81ab18643888c97099213444f9835b0bd1023647288e7001a0254784911101864252009c00b00ea2394016800d033203d45ec8c3b1eea2e445ff80810c32012420b88d500aa2ed444e805b186625943a791108017235400980750e7a239401688e7001a066402a80a117fe2e0c5e5800b105a016c5da8b49055a189c1f88bf8802701d400984df0e7a239401688e7001a066402688d500aa08ec30c81a31d363be4065808d105a03dc06a900881ef10240678dff1eca391a046c8e5005a00340cc8bd91eea2e445ba904114f60d62009c0130475021e03a88e7085a068c27d8e0c802701d4472800d03320284043811d11aa2e045e48bed16ca004c02a408780ea028430c88d500ea2394016800d033201541be9009064a062c416801311862e2c52e83f1299901d611d88e5005a239c03a925b0102021c0468b7f170a2e440378b810bee1dbc2d088d500aa3fc4777408d91ca00b40068199114202345ec8f7529ea303c02980cd88123d9a046c00d0332021c03a808124b62394016808d05b6525c3b188d500aa128c02d8f3527ee295c52c8cdd1bbe391466980cd247251da066c82d179a2f8460487b10ad63ed40a0813d1399023646a808700ea020492d88e5005a239c0068055019a016c04a8683018603dc4f3808c81ef00340cc802d168e2f245f094572a7d0336006819900aa2394016869d011a2d1c5da8bc8810f01d404088e51876021c5c64081a4b60ccc0258080810f01d492d88a100f6012c040808700a502061cd88e50f3a1f640404087801a06640168bd518162d4ca25953e80f7239401688e7001a0664199949717aa2a741648c0b17d230bc2d085f711aa015420493f704c2128c52c8a5b00b6391471a911f0cde19c476a84af139901d646a80cd00f6021c47280f5085a18cc01688e7001a066402a840926ce297448880f700ea4ec47af8b7116ca2da413b945a81ef00340cc88e511ce10249b38a591c8a29544bd8a571bbe00143b1802d2a6a0c949bb81c5062242a4416887d14ea2e2c7da9577212e1fc43fd80eb1e46016a075c8f50ca9021e47280f5005a239c5ea8bcd070e235402a882d11ba10ac804407b819a021c07588d511ca2f645ea802d038a012402a80e1105a01ec46e8bc881d7012406688e5001a066407588d500aa0384204807b276103ae0168087038a033446a88e5005a00340cc805527ee3d943b64087819a239400681991142302c5c28bcd16d2021c60740cd81d603343c7870902010336075800d0332235402a88e70e7a23940168d3501c210b407a9535038a0c940c580cd094251dc8548311118a20cc2d085f714ea2e2c52c8a5b1c8a38d4441903b1daa1fe44e640eb91aa0c1c13280e1aa6a00340cc805511ca00b40e2832503160df480490a9118a4c5c59f40a38bee028a067cb5d17022cfc5c885d500e10316335869d0c9902dea4e803e8007000c02d40a38bf62d1a046c82d1efa295c52d82c11c6a048c5a5407783822c32028cd35027e3da42d0888126e61fcc9b7403f8f9a06d43e5402d91ce00b44728c2900ee2db45e8800d03322e2446a8055002642a4612823b22ea041c04a8f32805b028c016807700a203fc1d3833f11ce2e245b68bd111ca30a4188838b152a00340cc873d011a01542049063135e26b44d8890912b6391444e8d612716308c08e878f12ca2f942b880f700b600fc4fe8c270f2e04f46e781f505062944114408d805a01dc02880ff000e0e9a016c08d11aa015447380b7180e00340cc8bd10812014403b8b6d07162a5438e80c5184a23946148fa526ce0c443b88a5714b229746ef8e45122240cc440845922320ae42a381b7013e48fc01640c591ce03144728c28818b41b42f6878f11aa015447380b7001a06645e8840900ee2db40288ea3047e2f940ae8d3914b102de04686090147239c03b8b6d11aa01545e8800d033230944728c2900262e22046c8e722e901de6a088e511aa01dc006819900aa239c5e8840926ce295c6ef8fa5011a2284051805b0f060254061925b0241028e03b805511ce02346148c25180e01447e88be524b63582046c07711ce301c02880ff001a250412f899114ae23549b3805480ef23544738c0700aa00340cc8bd108121e7402880ff11ca30a403b809502ba016c52b899104be0e6c09485ed2252447c06584a918e9) (ReplayFast.packedGroup 6 0xa745c08199291e1dcc0c182130126208c0cd81ab142a1d1c25481a281273cdc0b5818304622dfc1c78b3f012648bc0a781af172a3cbc46941af82d63cdc5bf838f167e2e041b480ed090a0664a478183012606ac50a922f065608c410987731b4a068c5c78b171e3506ae917814f0656296411d92b91f1e1a5ca2f40939e6e05ac1188b7f071e2cfc0d18385035e162c04941a3835605aa0c1c36902d63cdc5bf838f167e03b40c183650336068c0d5ce0d0475068e200816b029e0cac4488b8106d23cdc5bf838f167e03b42428199291e1dcc25484cd162e09bc9f38a6f171e3cac78d419b82d62dfc1c78b3f06620e120ccc23524c60d94448814f09a24a7c19885ea832b173403782f91e6e05ac1098235291e06545c087730e89065679b8b7f071e2cfc02fc23b25d218c402f418b8cd2016a0c2cb8306762e020c1c0ed07320d8a0bfc0c701ee02344eb80c482f3224438a823d0e2605e20bdc70d0e1e03ca0bcc0f306cd002e005900a82e7002c1da416f801606120b5c00b0b850576005837a82ab002c9d9414b80162b820a3c00b0be9051600581728053002c014406d801601b209fc00b219104ee0058c78826f002c3a9413380165362098c00b09f904b6005900e8257002c9cc412980165102093c00b1d61048e0058c568243002c97e411d80160fca08bc00b0895042600590a68207002c801410180162bba07dc00b15d503e60058b7681ef002c61540f580162aa2074c00b17b5039e00588f681cb002c31e40e38016310a070c00b0755036600583a881ab002c1d640cf80162eb2063c00b188d03160058bee8187002c31f40bb8016304205bc00b0c81028e0058b928143002c5ac409580161ef2046c00b1879021e0058c34810311243ac407f898e130c137813a80f717142e48617118d01d600591f10176190202acca10a160a7c01d86d30a561614a6585ea80a7002c1d7405184ba09a48fb4043a5224b3a01ac00b0c222f6a016c20501c90086318804280372264a7f8b7e80274c9c2ad400da93a1f2a005c8e9001a066445088e70016031c009801b16fe2f341c38021168a035c69880528043004c00d8bcd11ca2f64010802d001a235402a9541179217dc01a8bcb094601ec007805a806b002c063802d0026006c5e6800d0332239c46a805514f2296c71a88e517b200845bf8a552a822f242d083870bee1bdc81d895b14ae337466780ff1502456c3528db50bbe215c1f382810771006e4508053006a227400d800b018e00b4472803506d600340cc83e108060084123801311ce302461992fb15322b6453c84071bca2d4452b8a5514ba037406d8cdd12b624441dc82e503b655045f385f70836013641682c08037006c0288013117a239c799804d2a550146005800d0036008400988e721962fd200dc00b018e00b401a836b001a06641f084030042091c00988e71142071453c840714ae295452e801b01ba036c6f2895b12220b941dc81db2196014400f85ed0146017e1338ff8803f337400f405194f22974488836b07c20b9452b8cdd080e036c06e840325ea007a01ac0210026002c06388e5005a239c0068199170a2e44037803524060144aa08b8b17021ea4a4b85a10bee2e0c46a8f1f00aa0254130866d00b500d600580c700262e14473806f001a008401680351716235402a945f024e379452b94972a82084c66e8b831ed617c42e7848f1719014600580c700262e14473806f11ca2e440108247005a00349019541170216843bd85f711aa0154a2f8a4b14ae296452d8b8d138e391471a83330dee2e0c2288489166e1fec27640359142014c00580c700262e14473806f11ca2e4453a800d0332100c010802d024e51746f284072a82295c52a8a5914b6036c5c08cdd12b6391471a85a11496379c3bd85f7095640ec37b8b8d06662e0c33685ef166e051c35f40218026003400580c711ca00b40cc88d500aa333c01080e12a6a0c9480480f5038a29e41b98311043242a452c8a5d05d629d45c58e4512221df4534911907c620048ef8272804300340cc88d500aa002c0098ccf018e2394016802116fe2f345b18a7906da295c01a89910f1e017410980e28043235402a823b0026002c06388e511ce09c4010806f0d5637940af878f0485008611d801300162394473800d0332013402d80210f01013647288e7001a030c04a4021801a06641f0800b018e09c446a800500aa004c667802d11421a746d8849904c642a44d08a5714aa297400d809d16d2050466e895b12f624441dc864d1b0e0b940ed86eb003f249c20d40138476028446a800b018e007c5bf8b6306da004c0068619005a01546678fdb000a4024250897b00ea0d4c27b80c500b5004e009801f179223945ec800b018e00b400681990e7a1dbc46a80551f9e3e840508a5916c6087409b401f814200340cc800b018e0134009873d11aa0154201861911ca00b413886ab00423f6c1f0876d1ace256c07a801f1f423a54aac8a571d12264425884ad11f1013630c801300a2013402f8ed90101013602886190026002c473878f0e12387c79884d101420d4c53084f7009a16fc7428693116a03a45a1407580262592028c075171a02840098b8111ca2e4400580c7001a06642018619005a0134138816f16ba0c440288a691b16116488c83df0366299c02d807f0e22))) (q (q (ReplayFast.packedGroup 6 0x2e0c59f80a9170a41f4449861b05a617043f48c6703da02f2054c60d0f0a22a45238e351c5606ec0e9866b0b4219840018f871492244451e8a65148a391445e92d5095e1afc491884705d221c2039c60d0b4201cc65d4077800608540d7861704de14fc46988110da6503c149825b0e2e1fa2004c00902a9015641c8cfc807b082428d400991ae002200ec7330e721eac53540098466028c46d8b7f1722024c5c68a7500061b840168009170218342d088a9148a28f45238e451392299471a9239170a00f400e88231d76202402a86971c2a1bdc33681c31706186c59f40558e161fa43f380ef11a602dc9ce805529b500762d0860d21ce21ec4408309003a12c4038869f0e96246403f80770386421494e407f8df2476c024c671123500762d0888106120adc873860d09d6138c84289a7003900f604980a311b62dfc5c886e1005a00245c0860d1152291c71a8a45139239142d080030092091c03f84eb09c600f415b8881210a269c184801d9c561be434f869b0ce2007201ec8db01462e443708093005a00245c0860d1152291450a8b8d00fe385c5c788090e16208c01e8b170fcd01fe001800917022e3404980a311b62dfc5c886e1005a18344548a3d14ca48e45c28a471c6a291472284a9096201fc75d8809007901fe2d080a30c1a29d4440907700e101ce03b86f880e3168437b8f8700ed00f6024800300122e045c680930146236c5c886e1005a18344548a3d14ca48e45c28a471c6a208c75d870b0bd200f439c8fbd040a178c44986970152385405691668093000c0048b81171a024c05188db16fe2e44370802d0c1a22a451e8a6524722e1452289c91c8a16845ae828300e20e3424088231d761fc4271870b095200f663387e70aa20d34449400991b6028c370802d16fe2e440498b8d14ea000c039803d001203445ae831100922e1417c806f1152291451e8a47149239146968a651c6a2444129825525aa26a410d873f21ce372415d8515125619c40cb8800809301cc04980a311b62dfc5c8800901a201245ae803d000609dc370802d171a01fc6e7896d1a5a24244bd8a45146222a414180050dd21b9c326407f842608745bd80ed00fe17a2068c03d000609dc46d80a30dc200b45bf80470f562cfc0cd81c3115228f45238a65128e38d40878111019602bc06884f5170619b468c8b3a81a31b840518b8500de4b5428286f6801301cc01e80030126028c46d8b7f0dc200b42f684f9001222a40238a47167e251c71a81c3021e044406580af01a22e1407284bd0cd60222068c8db16fe028c0018617170619b45488b3a80e7000c04980a311b62dfc13b86e1005a04342f688a900121eac039861725e101ce5238e35147a29942f686e101462e1403792d5112e12a45c185090c62164c6c48b3e8013024c05188db16fe2e44370802d0bda22a45248911148e38d451e8a65148a34b45c68a7500062d741888073170a01bc96a89a919ae12e41278631167e070c9378a73001206fc06886f70a8a251430582b507dd093e97880a280e7236c5bf8b9116ba0c4404980a30dc200b42f688a9149224445238e35148a3914001827714ea22f431286170506064459f80531706166419f926f14e6214c200894507be2df403991f71d722a8a086c0030126028c46d82770dc200b413c827b0b9a093c454823b021a08540d78e5923d6096a127cb9101262e345228e451a5a285414185930a0e12a426384c31c2e2e3c40488db16fe2e445ae8311014600b43858b5d000629dc74781f314d6096c12787e900f2084c10e8e3d03c62a9c5bd428396ba028c46d8b7f1722024c72f90e70fe2208c75d870b0fd229ac53b427b8006024c05188db16fe2e4413b827916ba1b845c282f9265e291451e8a471c8a299471a92d50952141c2c98e591cbe439c7ef87f11d762c945c142798dc21eac82d850f0ab23fe411d42778146126c97841859712028c0cd86050c1a0612139c88b019e0dcc07c427190fa151c440426b84d60c5a056c7170159075642f81d483a354940e842698d862102132c0631f09097e3218694802b190c00a425d8c8614d212dc6430a610966321853880b7199c02d42518cbe016a126c66300b5056e0ad805a82a3054402d42438a52016a11fc68900b505360a6805a8463196402d415382a6016a0acc15900b508be341805a845b148c02d42298d0e016a112c6cb00b5087e35d805a843314b402d42118d8e016a107c51f00b50836297805a83f3149c02d41f7904a16841ba887a838f20941a741ab8356071a0fac60f04b1063e1b9818e83d7424c2d941e18f4a23320eac08506a9074e3c283768293053c0a4400180020bc20e8c9ed1215072e0199380825f1c5c0974107820e08ea0e2c713253d06e63878e20836b1e4c48341b3909e25d20d7c691219d06ae3db80f683470e242b4419ba97e028a0ccd223018906569ea80868307474c0694099a70e156a049cc5d014500b644c8f3716fe0e3c59f802d00be2e02016c093170a065403782f916fe0e3c59f8b891e6e091c0b5823b25d222940168b9513f2523c3a28f6323ea0b9c66e8a0311ae2e44417824c805b2dfc1c78b3f1e6e05ac1b48099104627b4a478ff1230633c43d2840114823e2c1b284950059026604c88c1171a295c6318cdd1bf1024e5bf838f167e3cdc0b5836901da) (ReplayFast.packedGroup 6 0x27600f80e3016e021c3f8809d015a0234476807d01b6037607b869d010e1c2445d83df07f63444051849d0e661ce43c981f30416005c2e49273015e23040ae8ada81b723b406387090ad222ec1ef8d11014612742e487330e7202bc088879303e608b493980cf02ba2b6c7d440ad81c6027400f80b7010e1fc405680f71176344424e80ef1f120314058c0bb02960842056c0e3106e1cf404e8569003e02dc04388bd01ee03d43f880a100ae23b445d886307f634441fe845f08ca119c051849d0b92409c8db90bf23e6029412682a70d2e3aa452b8991015a033c7a68892815b10541b78d591936084c05d82ff032d015e02b8a551b41015e34e8005106e25ec50e84dd0caa40c43e9854b02820a1c1588289076e015c32e880101d6232c3b38a5b096e24ca04ec01f007b00f407140838e121e4cac6403d81ee08bc34e866b11da031c0418dc4803f02dc07180b1003e023400580f701d209dc52e891114b638d452a8a1d12f6256c52b8cdd1322028404388bd0fe200f419f8103013a15a4073833b018a02b445d9247093a3e2410880ba815b031411792390176186c72e80ed25b5027604e866b09ba08ba04ec0e90812021c45e80f701ea1fc445d83df01ce0eec1dc886f06760a1c15880c5013a17b40918d0d20fa053c65480bc813b02742a3859500ae05a4359409d8cc209842a58056807b03a404388bd01ee03d43f880cf025a00f42b48665014605ac3d8915d0cfa2b241f0822305723f0c04e822108a60ee43e380e710de0cec02b8315018a151c4bf893d0d8a1a9c499403d917a04b406780e9010e03dc07a87f1014605ac0738ac905723264437805701f214ec7df924704fe22ec01e8e84803f02c405080b7010e22f407187f10e12007c073878d1135007e05180e901ee03d42b483e1003e19ac117869d0159007e074856901460f84204815f0e1222f407b80f50fe222ec0738e8320861e345bc8733110e41f424a817d0176052c0919273129a033c0b58a5714aa297413180dd01b626444ad8911019645741dc813105ca0a24123801e816b031407b80f50176048c2558f8711e902c605180b101d203dc0e180ff01c622f405b808701ea1fc41c0810d024e15a40a391dd03a63b9c200812d01ca0cac2c08a5514ba002c50e81e700ae02d44928135000a4f3c1ee41e78a76079c7df41d3824e15a405b810d01d203dc0e180f5049e094a0a3c1270ad2038c05b8087021a031c07480f7038603fc07a87f1135626cc6818e3501ca33640a3808d04a6057c08091da81cb22f407b80e3080204b42c0808d1b4208bc0729248828f0e040e189b5011a1c243c688a6824f038c05b8087021a031c074838101ee070c3f8904108120f8406689ad135626d405d895b1a0602341dc8709102a1e343e287331a1e232424a8533028d043645e81d2816322f407380e9016e038c05183810a9603dc0e185b5010e03d43f8886f04a6043402b82b123ba08cc4d689ab016225ec50e8d03000a2bcc3e9883f107a23cc4fb86770d3a36c447088c4821b03a405183810cd603dc0e180ff01c622f40b1816911760434923849d102a17240469027236e42fc8f980a5136a100409683dd275a0bcc95e8126821b028c2b49041081204344d6427799b23aa4207810284ab03140af808c84a70fac1f68056849f1fc429d85470a96150492388bb045e1a7437a90650c9908ce15d82bd23ba33d419e4225a3ba015a10ace5d02ae49ac15993a70b1a46d2108c20319be47d20f3c27f248e0f520e9c86f01cd06ee3fb87f50c41015e02b8a250ffd04ee2f6813b1ff204020d6d0270b9212540ad870f1cb9065e1128211007505e630d9026822309449ef805a821f3ec4733941d049904364ad812a81df18c46ab40e5845e038c08680ef011a0394754410d865603dc07180bb0406023472e87150e26056c078d3ad03ce0932077ce5d0a061c540bc87130422056c0d640e58d2e051c1268551212103460e081bb157102de38e8154815b10245988a551b6102a64d18b750f162fb2039c26f10be10e41ae402f81c6031c3f98086801308cc004802f170201c611d815f02a900be46d80a30dc200b45bf800914ea000c30680a9171e00bc3f8800502aa204c5c8878519760e344548b5d147e28f45238a1d18fe38d43e58823105227b4964807116f6084c34b9501068900be88980a9171e028c30688db0dc200b45bf80090e7a29d400187850b4222a45228a471aaa39144e48e3500e63e1c0e98e2b0cc219b40dd81c3005e1fcc3fb80ad0cba015c4148917137a28d4020848a805f113c414802e80e7028c30687851152291c71a8a45139239142d08a750d3e1a6c34c80b719760e3416f8519122a1d2c4df8049242201cc02085130a9a13ac24184be809319bc02440b78d361a7c051860d0f0a22a45248911148e38d45228e450b4229d405686f900fe427422d40ad8fee1fd40e081190cba03c2054c0a30c1a137c46d86e1005a2dfc004873d000622f43e088d717221e144548a471c6a02a434b869f0d3618e496880b70fe24bc4004871126be215446b88db112602b433586e3242d02de3068785115229147228cbb005e0c2442340ad8fd222ec9af8b0e8153236c37088d7014618345bf802d17221e144548a471c6a002442a87110f821cf453a800303a638ac335866d0386)) (q (ReplayFast.packedGroup 6 0x18b405d80a11b26028a022c8ef003d010600f88eb005d007e07187f1016e021c00f855b000601c4046810d018e1fdc412823b11b603a402080c50936005c06780590e1a0114318808a80b3126c063808d21ae1ce403680f903e61592022c0f701420114335869104ce3bfc07c80bb053613d420084030ad2409c63b404581ee070c07a88bb21060f7c05d814b1dfe3b844ef8671081a102c40040178936236c07180170f560f2408f82670f76435c01e873b117610148138891283e03f418c843100b20f7200bc49b11b603e4022814b002e18c404585c701461ce4057810903e6132446d80e9000634343358893065615a41f0833d09ba25544c24017800602ec0a5808d01f21dc446d80e9104a03dc05080fb0386347425484bb00c2005c1f28b1f04160b3c28888bb0cd602e2030c14f014202ec04680f90ee2236c0748825000603d49a880490b92028c029869100c22a2c2b48701033901260a7817327b9011624d861726a22bdc02480531a260112024c6171c1a130c60d4041821a02dc043801f0ab608ec46d80e901c601c404680c7104a1fd43fb800301ee1fc426f8041146228bc51b8a3919ba287471a8911247202ec02480670136051404a803c80cf03dc2d084df0fea1fdc07a87f1014204040e18fd303ea1bdc33586710fa61a7c34d88bb0c4201fc1ef86c505c6115a024c23b00e2023400f855b01ee1fc405b8087021a038c06387f70fea01045188a391222377c3b788db01d203d406782a900aa034402480a302d6116c6c583ed0add0126038808d021a031c3b787f1016e021c00f855b01c61fdc3fa823b008228c46ef8e17095203d407b88db01d2033c154805501a220946f580f90006337491c80bb146e38d42d084df009212540c586f70d3e01fa020c4df11b603a4071808d018e209407b8a3502fe03e40bd80e500820126024861b1f12022c74282090e71012605180cf018e03dc2d0808d0ede137c46d80e90006038c07a80a10202070c0248e17142e286471a89110df21bdc6c3866b0ce21a5c34f869b00cd012618088db01c206a407480f70142070c05180cf09be031c046800301ea12a425880490ad203cc1048e851176172492383f9236e42fc936813081e70f9409494bd048a0afc0428131248d010606788db01d20c2407b8825146a03e43b7800301ea120424a8041095212c408c80f30146137c02580a1092a033c18088db01d2000c07a80e1009215a4683889327d21ca413e404987c2100c181856717e6064c02441a9995207a481440f389e603cc690418b8bda04042f484f301e7032c05192ef060615a2020c0cf01ee16843b780e901ea385c50b8a19139638d448884e309ce183c4d38041122e2464051816b0cba19c456486f5081a1a6c3a540e581c60234063882502f6236c07480f7146a03e42d0876f09be051407293510202120424a80f3095244520bdc0f70176052c46e40e591b603a407b80e3011a031c4128a3501f216843b784df000605140be935101420404448870d02f64b6c0e180f3095244148da8e17042a16345088a170ad2234c4ad8e3501ca10047e986f70c8e0eea079c14f01e60c6436985ea82fb1ce472e82091d0a05a645d814781fa17220a2c1451f1d049e44f80a2821b007c46b855a8173193483286f281373834a048f8e80e302dc0438709003e156c3f880710f1a3ee40d9884f0e6633fc039857f021901ce182888f04ae4402038c0a3016e021c384801f0ab6000c07187f1018e1fdc3fa8071006e03e404d87390d42055c195814f03c615a403c820b00c60b3c46d88bb01d20424335825f14a20f8405c85bb00e6437c12e40b9862203dc06285a101ea02ec0918b2b05a220a4068409b8e12026c39784c907ca08ea04dc0370e12000c39a8157029e078c24a84930416018c12f8886806f1c243c9809d13da08d4631873310be11cc660826f029e00dc1b34071803e156c06380b7010e1c2407b80e30fe2033c0938793013a020c15288db02d6051c73580710fe21e4c04e809b01461c2439988db01d215a41f084030e6a07cc04182470fea1fdc39e800301ea03142d081690b6a3a1424e88931176221c05281631a5e188433a85ed12c624d40be833d0172061e0e1903f17e6159c4d98647254105f61f08403130a359c63f8999135a45741dc82e50512089a0b4c49f1ac620320a3c7930e121ccc0418187028e22ec7428d630aba0754034924b1999051e923849d0475049e03880f9019e007c2ad80c7014602dc043870901c6000c07b87f1018a08ec46d80e9024e15a400a88bb248e0fdc24e873900f2440400b813110be1d842c2857f0ac504c62d882590bb9005600186930d2222e423681d507ca1254925825d14d60f6471680150352234a093c31108060f847af917b13621f14253410d89de35e2081c2351cd9007e00f823a81d722f407387a5013a03ac34b81971d520c7c52a8a1d0206043411f8229117201a410482910a35043645d805b248e1444190854f0fa6341c447827f05fa0f72081c23102b622ec3869555248d03ae3d2809d01d6054c0ad870d06421ccc0f0855d04a103ae3d2824d031608fc11483210a66314c034857d0646205a072c3e1014502b607c88bd019e04b410e80cf01d209cc6ac409d8e1e39e201ec70d092a1cca00fc01f0fe202741fa803d1175) (ReplayFast.packedGroup 6 0x407c0ba809ba12a172203dc22f11760934128809b0d5e407c4088219041a1f540a6817502a2412c01d85c900f613c427f936704721d7a04dc5112242057c72592fb054647bc6064099917a039a045c22f080222f404588c50d2e094412681a726aa17242e28551212a030c688901f117644847338b130e561ecc222408b845e048418584230116030c2e29027049a161c02d408b845e065c128824d0486054c0458d2923e601ea038c21904a1017e0fc87ec8093054c024880502b5012610687170fcd00c638a8e54801b05ac476815502ba01c4024805f02d6047c04f809b0132017c06280c7001a01c405f816b0dc2168409380d30062048406e88bb1a22036c071808f0e2207e43f3805b03f6094206dc5690f82209c06d801f026e389206ec09b0132017c370800d024e034c01881210ad2031c06285a1013e02fc038816b028a05bc00f807d196a1dec06e4145818e1a747818a5b1c6a29544ad8a5719ba105406285a10dc203d407f8447011e22ec05d812307be40ec35291390dee3e1c1dc810b0502177a018c05f024e034c06380c50b42026c04c86e1013e003403880bf02ba05ac3358e85045e020c34e8195026e38dc071808f0176048c73b8a0313fe33746818030824f017c093409f8136026402f80c702d623bc07b809f0ad20fd411d805f018a02343b7800d02d6044c45d816f003e071c117409f80be03142d0808d105a1dbc05f80a301ea0574123816b088e10547d08e2514ae295452c801f13ba377c4ad8e450f82044c75589d7056e05140c183bf0772180c0b38337013e19cc84285b6813f2474136809e828b389444082b7003e0b6418987c112ee0a32098c709145104a614f885d0fd1017e0aa805f02ba02fc1b88009172a04a43d287931fe104a611d805f017e0dc4004816b02520b0c7f7412991da05aa02fc8a5047605ac47680bf06e20034038815d02d6017c047816f00122e54002815511de2e240928b8d025219ac117869d189e3682094c1551f12127499d41258c36020c3c98e8509ed017e02f8199017e0dc40048b95165e29d403880ff02d6111c5c285fd02aa23bc5c4806f0b4223744608b8d14ae296452d810719ba391471a816f0d4a0adc37b903b0b3a177a038c0bf024a01c4051400d801a055208fc8ef01ed02ce07a86c5005202cc31041199f5223040f28568821b2184a92400d801a026e46d816a80931eac024823a801b202404d8813001a031c05f809902d6111c0b7807d01f9042e37080bb02461a941f440fd8fe208ec002824b0f96207c20a8a1f1d0a15a452c81e51b890036409809b0fe202fc1b88b2f00be06643c285a1101205bc7f7887b000a003202fc12500be057204dc0bf02d6026c1b888ef1711026e07b88ef02d5024e80f825103f23442048d1a1018207f2044c6a90d4e22fc44082b705ba129413540498c62024200cc15300b5000644c815f002e03d4071801f011a031c05080bb01f2156c412877111de03ec07b814b0aea080c92a8eb314ae085c10d82491286377cabb80010a19005e0af849b0f560acc0108d0b04ce03ec04480af002e435c39b87f11a52207481381f316f2058c049804901c6023406380a3014202ec0a588250032236c2ad80612925006607b80f501d2039c00180190ad2261c05f8dcb217a042a00cc3e100320cf401f8a1b13090126049815f0566008468580fb0091024e0af82b3002e435c3f88d0b013600b446d889910ce2e345c78b95170a024c5c4409b82be0acc010801721ae1fc468580e3011a031c05180a1017603dc412838101d2236c2ad80938406018652a8a1d099d005e13380891a160acc010811f11221c348f8941f1a5222ec00b8061014602841c0836f01d2033c22f88fa80c30da4092802d08be0d8200bc15f0566008468580fb002e012644c8009008f024c5c68b8f172a2e145c48fe91151005e133811f01121c348f88d2902be0acc0108d0b0f56126c07180c70146028405d80f7029611bc4c28d0314ca37142ad8003002e3a6405f40218f56057c02380208083226426e869d171100be01984d70b5a00ec0cf85e4803f1fc400f804100c200bc4bc80d30d1a23642ad88bb01fa012404d90a30c2a2c8c56293511a1a072c9fa808509ad026e04688ef01d201f4071868d018e02ec68580c50ede24c42598a151df629642049493221215a434b832b248e0fe4128824d041e08b40ac882102b606e401d40498fe2007c0208061005e25e406980e301fa1a3445d83df11b223bc074855b00fa012405d80c701f20c44046877111b2156c07a8d0b018a025449884b3096a286450a8efb0142244452c84110826026c22d86b50d8a06f40dd404991de1a3430a8b2326a2343402440fd91b21a3445d80fd04d2039407940fd82be1c2439e80fd01f2045c3c990af016d03f645d824701e71c2493993511f5a0f92072c9ed267a26da05cc70900f102de3848c630f264dec399409b871623bc074408b82b60932043c71309a211fa03fc23519dd01c61b780a080cf11e48274041808208ea030c8eb003d011610f81350499010600f88eb00821fc4022801f0d1a038c46c855b018e04b489b8a571312033c074899100c2170424e8a5d122229544ad87f50fee1c74051816b23ca42ac05788bb014603d41ef924708aa114c095833d062205940ec40618c2a)))) (q (q (q (ReplayFast.packedGroup 6 0x4fc007815a80370554009868d0042006c3168f3d228213dc2e0814f017a03043978723093a04748d081f1051e4f2422081c91985006e01080af264e04fc00d8a3d1a060554346817f0222202480f870b10461f9c3f490b7058a2c6c7cf88990089006e00d819c815f004c0aa81750e161a3401080af041a49ca0bac13f004205540098175264e060452b8ddf1aaa4e3c9a683830339060609f93d711c600d46ff81a282eb1a343849273092a172481381a880430554346802100f718b404f4021802605542c0868d02b60084404901f07ee491c1fc849d234201ec2e4402180424c6c52b4021913200820adc68d034e407c45d81a9025b054c6944111a212230c5e68409176d02be088927904a101ee34687050e061bf445d83f9248e409c2de90bf1bb60324290803b085e06c2022cb95052a2e12010cb85172a2e3c54d8b908027236447580450d1a01ec0228013015e03a4067855b018e028c0aa815f0042023437780f8815f4c9c022801302aa057c01088990d55011647580130d1a056c074812d0ab6028c0b581750ad202bc05d907d1f1203043578c7b07fe3a0c16281951e7a1c2c3f48f130fda208c12d80450f6102be0ad80a301d2004c096855b019e05ac0ba8569018e03140aa868d203e3a0c404870b1e7a1c741f0862d001a450427b811f015e02f43b182970fd2208c7188d5914ae295452e89891bbe256c488833d0772418c49881fe82eb18b4346818082b7004c316868d02b641f47c480c103261abc63d81751d060ffc16281951e7a1c2c3f68f1304b616b410f8707260a09320cad095233e1fb20c9d327002618b43468193021e333c0ad8f89090241f4060800d02aa3cf4048849d1a5202f415581d7032a295c52a899112b628740028899013629d45c78b9116f62df43fa8e09019622ec1ef8d21077612a423888f4832b18b478391210d2e09a42d690150bcd064e34680130c5a060604f815482b74c9c34680130c5a056c0aa809f0d1a407c74188090e163cf4316800d2282047c05e829711321fa45c08b85104617f4718817b9a0a06720bac68d0c5a07bc1d1415b802618b43468155264e003404f810f02ea295c6aa819d113243d204fc5c109ee12743959248802701a4009407ba1060552034cd0b02a900be8138178802723ac3468013025a156c0178615033e17040aa8d0d093a05ac80f870b1012027c08f402f8146033c06380a101d21a3409f80bb1b26035c4c789912252256c52b913701c6055480f870b10120f7c0d38569077249446ff40138d1a01ec009802f164618542e08155203e1c2c4048d0d093a0604034809f858a1fb4042cf1304b500be009807b0d1a055480f932707be2024385800d027e067451e8d03147e256c0178ccf1c622a0c4119253176d00be1ef800d027e0674523894714da29244888a3d1a06491c29d88990982066454181951a92056c5e6401380f61a340aa8013164618542e0849d005e060492390bf199e4b6c4438763013e226451e8b951a060212017c68d00f6055400986150b822c8c813804b01c200bc0c1919b039a485438385e90d2e00cc361914b02f6518404f417b8ec602a45049524813f003444c8b811c9e2cfa04dc00511322e3c7f787ca810b1854890924104d21a5c2c1402f8d1a18542e0849d1a1a31dc683905702ae374c0174013801a04fc0ce8a3d1a0605d4009407b801a1a340cf813f033a28f46818c7f00f6021480f870b1012069c0c98f071c621a5c411824d0fd205dc16283fe810b00340cf813f033a28f463f8d030d1a02140d381931e0e1a5c1268251204e026a042c07b001a067c09f819d147a31fc681868d0d5e02140c98f070d2e093404f8250810b00640a99095255e093203dc00d033e04fc0ce8a3f12b628f4346808507be069c66781a9026a05ec03d419d913222a443c8b9082f7333c6818c7f032605ec89b819c829b06040bb81790b9102160aa804b01c21a3445d814d103e06a4813904b0b921bf424a872b0e6209442998085160609f444c8190835309340bc92ae834f1a340a69246833f1a34591821f204e09320cecb8f16aa2ea462280d7290a51320adc45302b611520cccb4b15062d6a0adc1b702b506566248a83181d064e5ee8b5b03262eba087c10f0b89064e5e38d9f1825062e88488c10d3a301a0bcc05b1f6209320b2c165117505d60bc81751799043e088810f0b8105864bd81608307155c0f5417f82fe2f5c5e68a9b17b105fe0bf8c0d181e470c5db417f8d5a2a0c82e8d5b15362f0a0bdca7d178505e6356924082eb30345cf8c0f081e44da0b9cd1b1506301a082c1050b91058e0b1856882df1bdc5198e5e81030cbc42a808082d7038c00f816780fa092a0b2c34301cd058e204824a82bb002c125415b837a246a0a6c14d204e016c1268551255d05362e285c90dfa154412841459132007a09bc13101061274742933a824f1a7c3b3411f80d23a142e281811175037699e93b681b71dbc0e340bf91b6156a04ccf8f1f8210a4706407b87762eda033cd1b045e02640338d11118a253434b8251049a15440fc85c10b9205e405f4067918a346c11788bb0d2e1a8c128824d00f6155404f8067017e036c69481750b92448423a8b131cce4fec39581d124e608aa06dc22f049a094484a85c102f2172205fc2a3226e303204fc22f0d5e) (ReplayFast.packedGroup 6 0xc43698b030dc6217c02580e10076499c94190f3005500b6091814b103e3a146948709014615a41f080f7018a1684449802d01f21e242bb816f1472070c48880a114d2030457c80ce805b048c0a58709000603dc3c98025029e27e401c40258176028c2b483e1018a168407a800d019e46942018f59042639ec5278995132e0c3c1848e350af63e1c03d401580160024071801f018a003c46b80c701ee0054046876f03ed00560aa800b004a00b40178581002900be01687091176491c24e92ef00f100b63c99545026100960aa800b001e34a440e88b5005d002e0aa800f004a002c404870b1c0a039a005c00902aa00940af855b01d2007c071800b02c600240aa802502be023424d855b001e03dc05180e901ce204c71987a306762ca444880a1005a0e040e180bb029603ec1018a5714b6262471a8eaf08dd0096004855b001e03dc05180e902aa0094404870b01ce01242b483e10812014c6d88a5512b60ee413f87ed0fd23c4c442803d0e66127412d40538012028c07480490ad20f840078155004a039c38588090ab608bc041901f011a3a0c082849500a6019426480f9011a03a42048133015a263c411895b24a5019638588090f4a07847c5809d02a2550c1269017055e065a029c55b0ad2102406280f719e202ea024c00f02aa0094073870b101200242ad80f701d2019404680491cba033c0c780f90f4a3e2c3998209093a3a1491340258012156c074801f01c600942b4840902ba002401285690ab603a40aa800f0e12014c384840901c6007c035816b102a410c3c68d0f0b56092c411807312e901ae20480e3003e204c0b340538012156c07480250ad2102405183e101c6003c07b81550176052c4a680cd14ae295452d80a119ba256c71a812b077204d41428289016a08bc0bc85c901824d02012c0090ab6003c0aa80e700ca002c00f80e3011a03dc0628813004a01846d04025801e0554004808d0016009407180a301d208bc07588bb01f2491c1fc8777093a3ddc2e48f89019e42fc02988ff1cb9009607180b101ed00260128899001101a60a78495007a05f404a405b8e1621543f4832f010242dc3c98b2714d609041f2814f0be500c640f8e851a5204343c981d10da600c494888d323e202ac0d0928e8073030c686403586564b841b340338e1620240018e850d220a641328fbd1e26125412d402f80061604236849503aa34342e4825d0182021c0614025806a2264012402d89ea06bc1598a6b05ed00960aa803310260094007802d172a2e245c68185005e2df401c8db114ae29546aa897b115201043b987750cd62e045ae8b290db21eea01cc02f001e05540198813030a009411788bb07be00e424d8147165100e65ca8b7d08122e345c4802d17021dcc4548afd147a2cfc681945f0d2e01bc12682510c3641f49aa81a5162e1792017c00f02aa00cc409818517122e5453a886f004a00b438e802f0d3a00e45c08e0506761c2c59f805b10ce2e3c4608a5514b6297450e8e35122206fc2a28005044a1f2a01ccb950d3a2e343b988a9147a340c8e788c116f601ac433402f801e05540198813030a00945c68b89172a00b411780491176219c5c783df00722e04702833b005e224402d8069080226d201ccb950ee622a45228a3d142a340c01c8741118623045c284a909821a5c9d38e5c804b2264012406582aa1e34409803d08d900960aa815f00661e34409803d121a2054384800f005a2e545c08b89030a01945be840901061a7468d8a5714aa26446aa897b1ada00140208b5d0caa19ac04e81e1026a47c4057802502922142057c78d02be204c04e803d0e1220540f091f10b8a2df45ca843d16f63d7402e80cb04263d6485787991a6622ec01d85db0695020e3c68813007a410c40a870902be08bc45d8887059e05340bb811f111a2124126910516361d7a032c15502be003c2c0924711763a1434985b90b7e020c0c880d900c900fe07a801f01c6209401f4077a06a185c03b84d51bba38f2048c14128e901ee06886f90dee19c432e8126805f01240174071918a2304200882308c500be30b822f00e2420401785c480e318c407785c5248e03040b24069809208bc034924707f2125c07785c9204e47cc0784069845e05940a983d6809308bc073880311760124923405b9fd62dfa024c1f900b601240ac884a809b030c81381790b8101160a981790b92170406080c28067003c0734021a04e46dc673400f91b2003a00dc7270991003e475800e80272e3c5c08b85171a1ab4932400f80261a340078b230c2a2b142e0801b18ca132c07684730076053c05e823727920bd40aa8d0b01224b6c10381f08037003c591868d0c2a17040098ac5039a05546858d0d0306053c383892900661b0c00d84d726a24fd200dc709047a0394029836306be178406e400f80d2006c051855b01d2004c346800f0ad20f842048155004218b479e914109ee17040a780bd01821c8c08e872f234207c413f82970772043c7d3817e804315a420480bb0146031c062813f014200843568fd1223e42a404684a918c603e2010c5690812028c1f080bb018e03140108a5714aa29744ad89110256418c09a80f900b642dc631804d0119008620480c71bfe231403e882d0d2e202480f808d00e202dc079400f8176031c2ad80c50d1a05542c0808d00f6)) (q (ReplayFast.packedGroup 6 0x8c117813b003a000c384815f24e64d440ce8495017228fc6888a1d11761fc404d4033801605540078023006a08bc00e833f0006111c12380171036012c01780a7287a00cc52b8a5514b2377c6aa895b143a391401281a3000a226404d8a75171e2e045c687f10fea1fdc3e9805513ae1d0c45d82e103b624741ef818d0272106201ac22f000606b452140338046002c001801d02aa005c045800f009600bc1c9822f021e42cc06186971456093424a9090804700740aa800b000600c401183910066057c24d8001210221643358a5512f60102019c023072200740058101033a28f46818038804700c434e801d001e055438e800b0006005c40d804b1182295c52a8a591aaa287472280250046068c0178899013629d45c78057171900be1c987090f260c740814023803a055400b800f0016000c5218581039e029c017401d801e055400188090e1600f400a8a6b003a017c11782ca803b0554404870b007a003c00a8a6b0fd2208c00182c30ec60e4400580310d3a230444c8a570336395a00ac809000629dc1f2849b029e325c089400fa60208ec00a8f2502aa002c001801d001e0be4000819d1a0a008a000c2f902be00040234023801e007400582f9002a3c940ce80c3147a2994011822f009a1712011c18b1fc6209c8cc8ba91d323032007c01d002a3c940aa800b00464f5c019822f0276420c054819d148a28f47228a151a0600dc6e28697006a45fc44c800e8067007400a8f2502aa002c01c8a5714aa35544bd8025210619ac020402582020672011c01d002a035479281550016000c0af8101015206745228a3d1c8a340c012822f0116008c7868697049a09448138aff0b9217ac2698e668047055c00183f525de00d4683812100461a5c3f881c51b8a208c9c8402580160054792815502be04040ce8a3d1a0600e400ec01502aa002c00188090e160b0c3b1803305f24da451e8d03004a044c24d801d0fd2208c77e818b045e024a019c1550e16202400180250226420c24d84f5035e2c941178693003a46dc0424025820e055200ac23b007e002c01982f9001a091c0aa8003088e005c061819d148a28f47228a151a060054949878500864f5c49c8037035600946e2404382aa005c0058003026e207c694881d1d0a412c0228d0d1c4e05ca01fc155047600f638588090006435c09b8112806700cc11d403b8006094445d85511a2100d600183f5049a04b445d4033806600d49eb8031001a091c0aa800b0006111c1598101014e06745228a3d1c8a340c03380371b8a02242d089d0806f2e3c0a29390806b08ec0aa87930e1200c4019800d00160acc080819d147a340c0338401006a081410482a5006d00e644c8008806f082474282050566000c0ab81371a521cc41fe85c10b92409c03a83d9234900d638487351a86207c40e8e85092a255caa28f0d0d2e1a74128403382aa041c11d80030566044a018c00b287900be001842107ea0e4c73a94e708d24f5c74283011da20482015c015045e186c08740258b420222011d19705da136c0114019845e000c1fa88bb0d5e006410682190fba341c18591e6802b002c7868015066a500c20a8066802b1ae45dd400f9f522dea005c8ef0007000c11d4009971e187c5c440078e121e4c4f689b705fa040a001c00b00060024007815501d2028c46b8007002a2024385849b003a1fa471e90d702be29dc42e81df119e07cc41180f90212062401280cf006a15a41f080770176052c0638311164a1444036808d12524d440b4814f041619ac23582ab0c9a27bc4f889f51312377c7228911067a1d0484b835104e212ec059402582be016200ac15f011a031c00f80e3002e0e5c07c40078012003c0aa800b11ae031c074801510121c2c0128007112601a40aa80150e16002c0158893001e002407488d7018e009400380030ad2202405180cf1bf600c430d802f0d220cb41a694cb28a500be015800f001203a4051800b0006055446b80c7002a00942b480cf0062186c6fd870b1126001c404901f20fa3a0c05e811f069a2c5c9f8402b8012003c0aa80e90016235c0638015004a001c046870b1012031400180f70176052c8fa809713ca19ac4e4901f1c8612040824007800615a438588090146215402d87e9000e055c0f680cf1bf600c4052861b20fa013c1498e84804b1c2c404802500560ce424a803d025e02542d880330192407c29292468057023406280c7000603dc05180bb029647d404b89e113ca19ac6b389c91b7a390c24087330e7202540f98051001a08042e440258e1604a442a805b1942142c0038042802b0024062800f0016235c063800301ee028c074801f01c600542b483e1004a02343b788251b5228bc4ad8a1d01223bd478587cd007e145c2898287050a0a240e08671027a02cc0b840258012028c07480150ad20f84005800301c6007c00780f702aa235c06380c50b4200ac0128007019e00c4092802e8063100c1f080f7018a16840508101030d009607b814b024602ec38480a30ad20f8406285a10006224c01280f90aee28dc51c8e351222442c534866b019e00b607988ba804b1c2400180370f260092015c009014603a400a856907c2038c00f800f01ee055400588d7018e03142d0802d000e055c06791a5005600be07c81dd0aed00ae005815502ae001c46b810d0f26) (ReplayFast.packedGroup 5 0x42a005c155117a001c00080bb007a038c00480c5003a0084046800d019e1e4c03e801f018e000c223800b045e04dc07b81191a52168452b8a59008a26447228569021e017443f80c304260c041cf80c1160209d2010c001011a1c24004803d048e000c1c98117005e06d4631836524e6012c08d8473022a171a00ec001018e298c902800b01ed001e00188ed000d006e4768002800f000c477800311b6007411d800102aa004c003808d00060e4c2ad807d01c6007c07b80c7001203143b780db1b5208bc51680991a06436400d401d8476000406781550ab6004c03e80e3003e03dc0638003088e0024062801d011a1dbc06d8da9045e28b46818118803b000406781550026156c07b8793000201f4071801f018e000c22380fd049604c420a95450ad1004e01f8155003a08ec001808f002a4d44494820b029e018c8db84f50025007611d8001019e00340aa803f01f2156c07b800f0d3a00742b484151e06041c52b8ab501190076000855b01ee0554007869d0006023c0508809018e0fd409080710cd63a143498a5b053238d40108f9b09ea031200bc89f01a5000600188db0001002601e801680034c9c11d80011162000c0008155001208bc80c8023072a0264005800f003a50f444c8b5d171e2e049a98b850d6e1fc4016401d82aa0024007822f0002002c0018017003a043c30d8023004a22649a94025836a00bc08d807e804700241178155001e002c000801d021e17b4006817b005500761178121013e34a430d8044801f08bc001803d203e344424e81f91d1d002611d9301000203fc005800300460cfc1ca800f287a1a74002889914ea2e3c7f7800914ae295466e897b143a010432a809b0cd619c409a81bb0132290c49b82f9170a2df40088ff70282037a007c155000600040118395001e05b40058809002a29ac3f48823003a29544bd8041020e19ac80c81128047003c00081550016008c018889916f62d747f780090f0e295c6ef8d551bd64da45c682f90c1a0a2c5c04023801e00040aa800b00062024385808f05860be43b19369147a340c0c588230fd229ac53b849b0027041c089400f800203fc0aa800b0006111c01e8017001e206c00e8a5514b625ec50e8e35287a1a7400980051132010404d865514ea2e3c5c08b7d0ce219bc3fb81410bbe38aa009c03d002e000c2c080271132004a00ec8c1155a062a007c00d02aa00f400b800b006222640048b8114ae18346aa819c80034c0411d801d001e05540058003004608bc0198391006a4f5c00d86971182295c6aa802509364204000401b845e093481385c9092a006c01d403580660e440058155001e))) (q (q (ReplayFast.packedGroup 3 0x7c03e800701f2031c11d84cf045e28748418a2f1f2a0312004c0010ab60014071801f00fa03dc063806123f50016000855b0146055400380f9018e000c404870b002602ec0a58009001615a411d8005020e0b0c00a808d0ec629ac41692770fd23c4c52b8a5510d6377c4bd82d7212e55dc91f865502860504014400b80020554404800307ea10841958ecf11763a1400b4009801e08ea003c00311da000c00080bf047622f40aa8007000202ec0018447007a002400f80e300fa031400e8021019e003400588ef01761ab406280c701ee048c8fd85a1002236d452b8a5914b6035c4c88cdd1c8a38d443f903b1d86) (ReplayFast.packedGroup 2 0x3dc00380f9000a033c0018447003e038c00d80c700fa002c6e281190d3a08ba005ca5714b2377c72293751f2a0952004c01900060fd445d80710cd63a1452a816127a5000600188ed0001001600188ed0006236c0aa800101ee031c2ad800500fa007c07180090176002c34e80611b89002e000855b01c6)) (q (ReplayFast.packedGroup 1 0x8ec00080f7000e03e400280cf0006156c0aa800b11da202438582c3001e031c3b1869d001215a4781810714ae02346ef8e9280170554000855b0476) (ReplayFast.packedGroup 0 0xc477800311b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2175963 : (runProg 6 (evenMask 217) (s2175963,get4 s2175963 0) p2175963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h58 h90 h105 h123 h125 h126 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2175963 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z870,Z3759,Z870,Z870⟩,⟨Z1534,Z4120,Z1534,Z1534⟩,Z2233⟩,⟨⟨(R u71 Z311 71),(R Z2884 u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1006,Z3913,Z1006,Z1006⟩,Z1693,Z2360⟩,⟨⟨Z528,Z3321,Z528,Z528⟩,⟨Z1163,(R Z3983 u90 90),Z1163,Z1163⟩,Z1841,(R u128 Z2473 128)⟩,⟨⟨(R u70 Z676 70),Z3546,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1387,(R Z4051 u90 90),Z1387,Z1387⟩,(R u71 Z1993 71),Z2662⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2802,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z913,Z3809,Z913,Z913⟩,⟨Z1561,Z4139,Z1561,Z1561⟩,Z2256⟩,⟨⟨(R u65 Z396 65),Z3052,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z3929,Z1048,Z1048⟩,Z1742,Z2387⟩,⟨⟨Z567,Z3376,Z567,Z567⟩,⟨Z1200,Z3999,Z1200,Z1200⟩,Z1881,(R Z2564 u49 49)⟩,⟨⟨(R u71 Z720 71),Z3595,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1419,Z4068,Z1419,Z1419⟩,Z2028,Z2684⟩⟩,⟨⟨⟨Z162,Z2823,Z162,Z162⟩,⟨Z947,Z3860,Z947,Z947⟩,⟨Z1584,Z4158,Z1584,Z1584⟩,Z2275⟩,⟨⟨Z460,(R (R (R Z3232 u59 59) u61 61) u64 64),Z460,Z460⟩,⟨(R u70 Z1086 70),Z3949,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1773,Z2412⟩,⟨⟨Z596,Z3433,Z596,Z596⟩,⟨Z1328,Z4017,Z1328,Z1328⟩,(R u6 Z1915 6),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z755,Z3651,Z755,Z755⟩,⟨Z1455,Z4085,Z1455,Z1455⟩,(R (R Z2164 u105 105) u122 122),Z2700⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2850,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z985,Z3896,Z985,Z985⟩,(R u128 Z1620 128),(R Z2324 u105 105)⟩,⟨⟨Z500,(R u128 Z3297 128),Z500,Z500⟩,⟨(R u7 Z1122 7),Z3965,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1805,Z2435⟩,⟨⟨(R Z631 u69 69),Z3495,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1371 u123 123),Z4034,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1951 70),(R Z2646 u123 123)⟩,⟨⟨(R u65 Z824 65),Z3718,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1482,Z4103,Z1482,Z1482⟩,Z2214,Z2739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z2784 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3763,Z884,Z884⟩,⟨Z1538,Z4125,Z1538,Z1538⟩,Z2237⟩,⟨⟨Z315,(R u128 Z2900 128),Z315,Z315⟩,⟨Z1022,Z3917,Z1022,Z1022⟩,Z1707,(R u126 Z2365 126)⟩,⟨⟨Z537,Z3331,Z537,Z537⟩,⟨Z1172,Z3987,Z1172,Z1172⟩,Z1848,(R u121 Z2516 121)⟩,⟨⟨Z686,Z3566,Z686,Z686⟩,⟨Z1391,(R Z4055 u90 90),Z1391,Z1391⟩,(R u71 Z2000 71),Z2666⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2809,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z924,Z3824,Z924,Z924⟩,⟨Z1565,Z4143,Z1565,Z1565⟩,Z2260⟩,⟨⟨(R u65 Z408 65),(R (R Z3077 u59 59) u64 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1056 u69 69),Z3933,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1746,Z2392⟩,⟨⟨Z574,Z3384,Z574,Z574⟩,⟨Z1215,Z4003,Z1215,Z1215⟩,Z1889,Z2577⟩,⟨⟨(R u71 Z727 71),Z3613,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1423 u90 90),Z4072,(R Z1423 u90 90),(R Z1423 u90 90)⟩,Z2049,Z2688⟩⟩,⟨⟨⟨Z188,Z2833,Z188,Z188⟩,⟨Z957,Z3864,Z957,Z957⟩,⟨Z1589,Z4164,Z1589,Z1589⟩,Z2285⟩,⟨⟨(R Z473 u90 90),(R (R Z3236 u59 59) u64 64),(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u70 Z1095 70),Z3953,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1778,Z2420⟩,⟨⟨Z607,Z3439,Z607,Z607⟩,⟨(R (R Z1346 u25 25) u59 59),Z4021,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u6 Z1924 6),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z772,Z3656,Z772,Z772⟩,⟨Z1460,Z4090,Z1460,Z1460⟩,(R (R Z2168 u105 105) u122 122),Z2716⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2856,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z992,Z3901,Z992,Z992⟩,Z1634,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z506,(R u128 (R u126 Z3303 126) 128),Z506,Z506⟩,⟨(R u7 Z1130 7),Z3969,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1823,Z2446⟩,⟨⟨(R u6 Z642 6),Z3505,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1375,Z4038,Z1375,Z1375⟩,(R u7 Z1965 7),Z2650⟩,⟨⟨(R u65 Z832 65),Z3724,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1487,Z4107,Z1487,Z1487⟩,(R (R Z2220 u105 105) u123 123),(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u126 Z2788 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z897 u90 90),Z3786,(R Z897 u90 90),(R Z897 u90 90)⟩,⟨Z1543,Z4129,Z1543,Z1543⟩,Z2242⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z2943 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1032,Z3921,Z1032,Z1032⟩,Z1724,(R u126 Z2372 126)⟩,⟨⟨Z553,Z3339,Z553,Z553⟩,⟨Z1181,Z3991,Z1181,Z1181⟩,Z1852,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z695 7),Z3575,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1395,(R Z4059 u90 90),Z1395,Z1395⟩,Z2005,Z2676⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2813,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z3828,Z929,Z929⟩,⟨Z1573,Z4148,Z1573,Z1573⟩,Z2264⟩,⟨⟨Z424,Z3098,Z424,Z424⟩,⟨(R u6 Z1067 6),Z3940,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1752,Z2396⟩,⟨⟨Z578,Z3390,Z578,Z578⟩,⟨(R u121 Z1260 121),Z4007,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1900 u69 69),Z2586⟩,⟨⟨Z735,Z3617,Z735,Z735⟩,⟨Z1428,Z4077,Z1428,Z1428⟩,Z2062,Z2692⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2838,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z975,Z3880,Z975,Z975⟩,Z1604,(R Z2300 u61 61)⟩,⟨⟨Z478,(R u128 Z3247 128),Z478,Z478⟩,⟨(R u70 Z1102 70),Z3957,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1786,Z2425⟩,⟨⟨Z613,Z3458,Z613,Z613⟩,⟨Z1351,Z4025,Z1351,Z1351⟩,(R u70 Z1938 70),Z2626⟩,⟨⟨Z789,Z3663,Z789,Z789⟩,⟨Z1468,Z4094,Z1468,Z1468⟩,(R Z2192 u41 41),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2863,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z996,Z3905,Z996,Z996⟩,(R (R Z1661 u41 41) u49 49),Z2333⟩,⟨⟨Z513,(R u128 Z3307 128),Z513,Z513⟩,⟨(R u71 Z1146 71),Z3973,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1827,(R Z2456 u64 64)⟩,⟨⟨Z656,Z3512,Z656,Z656⟩,⟨Z1379,Z4042,Z1379,Z1379⟩,(R u7 Z1973 7),Z2654⟩,⟨⟨Z840,Z3738,Z840,Z840⟩,⟨Z1509,Z4112,Z1509,Z1509⟩,Z2225,Z2753⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u126 Z2793 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z903,Z3792,Z903,Z903⟩,⟨Z1550,Z4134,Z1550,Z1550⟩,Z2252⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u58 (R u57 Z2950 57) 58),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,Z3925,Z1039,Z1039⟩,Z1731,Z2383⟩,⟨⟨Z561,Z3353,Z561,Z561⟩,⟨Z1190,Z3995,Z1190,Z1190⟩,(R Z1874 u5 5),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z704 7),Z3589,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1409,Z4064,Z1409,Z1409⟩,Z2019,Z2680⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2818,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3832,Z937,Z937⟩,⟨Z1579,Z4153,Z1579,Z1579⟩,Z2268⟩,⟨⟨Z443,(R u128 (R u126 Z3200 126) 128),Z443,Z443⟩,⟨(R u6 Z1074 6),Z3945,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1760,Z2404⟩,⟨⟨Z583,Z3424,Z583,Z583⟩,⟨Z1286,Z4013,Z1286,Z1286⟩,(R Z1904 u69 69),(R Z2592 u122 122)⟩,⟨⟨Z746,Z3625,Z746,Z746⟩,⟨(R (R Z1450 u25 25) u61 61),Z4081,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2154,Z2696⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2845,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z979,Z3884,Z979,Z979⟩,(R Z1612 u64 64),Z2306⟩,⟨⟨Z487,(R u128 (R u126 Z3293 126) 128),Z487,Z487⟩,⟨(R u7 Z1113 7),Z3961,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1796,Z2431⟩,⟨⟨Z622,Z3472,Z622,Z622⟩,⟨Z1360,Z4029,Z1360,Z1360⟩,(R u70 Z1946 70),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z795 1),Z3688,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1478 u125 125),Z4098,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2196 u41 41) u59 59),Z2732⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2878,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1001,Z3909,Z1001,Z1001⟩,(R u65 Z1679 65),Z2356⟩,⟨⟨Z522,Z3317,Z522,Z522⟩,⟨(R u71 Z1153 71),Z3979,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1834,(R Z2461 u64 64)⟩,⟨⟨(R u70 Z668 70),Z3525,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1383,Z4047,Z1383,Z1383⟩,(R u7 Z1978 7),Z2658⟩,⟨⟨Z856,Z3749,Z856,Z856⟩,⟨(R u126 Z1517 126),Z4116,(R u126 Z1517 126),(R u126 Z1517 126)⟩,Z2229,Z2765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u126 Z2781 126),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z872,Z3760,Z872,Z872⟩,⟨Z1535,Z4122,Z1535,Z1535⟩,Z2234⟩,⟨⟨(R u71 Z312 71),(R Z2885 u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1009,Z3914,Z1009,Z1009⟩,Z1694,(R u126 Z2361 126)⟩,⟨⟨Z529,Z3322,Z529,Z529⟩,⟨Z1167,(R Z3984 u90 90),Z1167,Z1167⟩,Z1842,(R u128 Z2478 128)⟩,⟨⟨(R u70 Z677 70),Z3550,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1388,(R Z4052 u90 90),Z1388,Z1388⟩,(R u71 Z1994 71),Z2663⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2806,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z916,Z3816,Z916,Z916⟩,⟨Z1562,Z4140,Z1562,Z1562⟩,Z2257⟩,⟨⟨(R u65 Z399 65),(R u58 Z3066 58),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z3930,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1743,Z2388⟩,⟨⟨Z568,Z3378,Z568,Z568⟩,⟨Z1202,Z4000,Z1202,Z1202⟩,Z1883,Z2570⟩,⟨⟨(R u71 Z721 71),Z3596,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1420,Z4069,Z1420,Z1420⟩,Z2034,Z2685⟩⟩,⟨⟨⟨Z163,Z2824,Z163,Z163⟩,⟨Z948,Z3861,Z948,Z948⟩,⟨Z1585,Z4159,Z1585,Z1585⟩,Z2276⟩,⟨⟨(R Z468 u90 90),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u70 Z1089 70),Z3950,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1774,Z2413⟩,⟨⟨Z599,Z3434,Z599,Z599⟩,⟨Z1339,Z4018,Z1339,Z1339⟩,(R u6 Z1918 6),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z758,Z3652,Z758,Z758⟩,⟨Z1456,Z4086,Z1456,Z1456⟩,(R Z2165 u105 105),Z2703⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2853,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z987,Z3897,Z987,Z987⟩,(R u128 Z1623 128),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z501,(R u128 Z3299 128),Z501,Z501⟩,⟨(R u7 Z1124 7),Z3966,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1820,Z2436⟩,⟨⟨Z633,Z3498,Z633,Z633⟩,⟨(R Z1372 u123 123),Z4035,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1952,Z2647⟩,⟨⟨(R u65 Z826 65),Z3719,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1483,Z4104,Z1483,Z1483⟩,(R (R Z2217 u105 105) u123 123),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2785,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z892 u90 90),Z3764,(R Z892 u90 90),(R Z892 u90 90)⟩,⟨Z1539,Z4126,Z1539,Z1539⟩,Z2239⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 Z2902 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),Z3918,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1718,Z2366⟩,⟨⟨Z550,Z3333,Z550,Z550⟩,⟨Z1174,Z3988,Z1174,Z1174⟩,Z1849,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z688 7),Z3569,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1392,(R Z4056 u90 90),Z1392,Z1392⟩,(R u71 Z2002 71),Z2667⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2810,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z3825,Z925,Z925⟩,⟨Z1566,Z4144,Z1566,Z1566⟩,Z2261⟩,⟨⟨(R u65 Z411 65),(R u128 Z3095 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1057,Z3934,Z1057,Z1057⟩,Z1748,Z2393⟩,⟨⟨Z575,Z3385,Z575,Z575⟩,⟨(R u121 Z1255 121),Z4004,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1890,Z2579⟩,⟨⟨(R u71 Z729 71),Z3614,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1424 u90 90),Z4073,(R Z1424 u90 90),(R Z1424 u90 90)⟩,Z2059,Z2689⟩⟩,⟨⟨⟨Z189,Z2835,Z189,Z189⟩,⟨Z961,Z3866,Z961,Z961⟩,⟨Z1593,Z4166,Z1593,Z1593⟩,Z2291⟩,⟨⟨Z474,(R (R Z3237 u59 59) u61 61),Z474,Z474⟩,⟨(R u70 Z1097 70),Z3954,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1780,Z2421⟩,⟨⟨Z609,Z3441,Z609,Z609⟩,⟨(R Z1347 u59 59),Z4022,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1925 6),Z2621⟩,⟨⟨Z777,Z3658,Z777,Z777⟩,⟨Z1462,Z4091,Z1462,Z1462⟩,(R Z2169 u122 122),(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2857,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z993,Z3902,Z993,Z993⟩,Z1640,Z2329⟩,⟨⟨Z507,(R u128 (R u126 Z3304 126) 128),Z507,Z507⟩,⟨(R u71 Z1139 71),Z3970,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1824,Z2448⟩,⟨⟨(R u6 Z647 6),Z3508,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1376,Z4039,Z1376,Z1376⟩,(R u7 Z1967 7),Z2651⟩,⟨⟨(R u65 Z834 65),Z3733,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1492,Z4108,Z1492,Z1492⟩,(R (R Z2222 u105 105) u123 123),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u126 Z2790 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z3787,Z898,Z898⟩,⟨Z1544,Z4131,Z1544,Z1544⟩,Z2243⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,Z3922,Z1034,Z1034⟩,Z1725,(R u126 Z2374 126)⟩,⟨⟨Z554,Z3341,Z554,Z554⟩,⟨Z1184,Z3992,Z1184,Z1184⟩,Z1860,(R u121 Z2528 121)⟩,⟨⟨(R u7 Z697 7),Z3577,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1406,(R Z4060 u90 90),Z1406,Z1406⟩,Z2011,Z2677⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2814,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3829,Z931,Z931⟩,⟨Z1575,Z4149,Z1575,Z1575⟩,Z2265⟩,⟨⟨Z427,(R (R Z3102 u122 122) u123 123),Z427,Z427⟩,⟨(R u6 Z1069 6),Z3942,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1754,Z2398⟩,⟨⟨Z579,Z3405,Z579,Z579⟩,⟨(R u121 Z1261 121),Z4008,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1901 u69 69),(R Z2588 u122 122)⟩,⟨⟨Z739,Z3618,Z739,Z739⟩,⟨Z1430,Z4078,Z1430,Z1430⟩,Z2063,Z2693⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2839,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z976,Z3881,Z976,Z976⟩,(R Z1609 u64 64),(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z480,(R (R Z3263 u123 123) u125 125),Z480,Z480⟩,⟨(R u70 Z1103 70),Z3958,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1789,Z2427⟩,⟨⟨Z616,Z3462,Z616,Z616⟩,⟨Z1353,Z4026,Z1353,Z1353⟩,(R u70 Z1940 70),Z2627⟩,⟨⟨Z790,Z3670,Z790,Z790⟩,⟨Z1471,Z4095,Z1471,Z1471⟩,(R (R Z2193 u41 41) u59 59),(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2866,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,Z3906,Z998,Z998⟩,(R u65 Z1670 65),Z2340⟩,⟨⟨Z516,(R u128 Z3308 128),Z516,Z516⟩,⟨(R u71 Z1148 71),Z3974,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1828,(R Z2458 u64 64)⟩,⟨⟨(R u70 Z661 70),Z3514,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1380,Z4043,Z1380,Z1380⟩,(R u7 Z1974 7),Z2655⟩,⟨⟨Z845,Z3739,Z845,Z845⟩,⟨Z1510,Z4113,Z1510,Z1510⟩,Z2226,Z2754⟩⟩⟩,⟨⟨⟨⟨Z35,(R u126 Z2794 126),Z35,Z35⟩,⟨Z905,Z3801,Z905,Z905⟩,⟨Z1553,Z4135,Z1553,Z1553⟩,Z2253⟩,⟨⟨Z368,(R u58 (R u57 Z2954 57) 58),Z368,Z368⟩,⟨Z1041,Z3926,Z1041,Z1041⟩,Z1733,Z2384⟩,⟨⟨Z562,Z3372,Z562,Z562⟩,⟨Z1191,Z3996,Z1191,Z1191⟩,(R Z1875 u5 5),Z2537⟩,⟨⟨Z709,Z3591,Z709,Z709⟩,⟨Z1410,Z4065,Z1410,Z1410⟩,Z2022,Z2681⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2819,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,Z3854,Z939,Z939⟩,⟨Z1581,Z4154,Z1581,Z1581⟩,Z2269⟩,⟨⟨Z448,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z448,Z448⟩,⟨(R u6 Z1076 6),Z3946,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1763,Z2409⟩,⟨⟨Z584,Z3425,Z584,Z584⟩,⟨(R u58 Z1287 58),Z4014,(R u58 Z1287 58),(R u58 Z1287 58)⟩,Z1905,(R Z2593 u122 122)⟩,⟨⟨Z749,Z3632,Z749,Z749⟩,⟨(R (R Z1451 u25 25) u61 61),Z4082,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2156,Z2697⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2846,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z980,Z3885,Z980,Z980⟩,(R Z1613 u64 64),Z2311⟩,⟨⟨Z490,(R u128 (R u126 Z3294 126) 128),Z490,Z490⟩,⟨(R u7 Z1116 7),Z3962,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1797,Z2432⟩,⟨⟨Z625,Z3483,Z625,Z625⟩,⟨Z1362,Z4031,Z1362,Z1362⟩,(R u70 Z1947 70),(R Z2642 u123 123)⟩,⟨⟨(R u1 Z804 1),Z3689,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1479 u125 125),Z4099,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2201,Z2733⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z2880 u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1002,Z3910,Z1002,Z1002⟩,(R u65 Z1682 65),Z2357⟩,⟨⟨Z524,Z3318,Z524,Z524⟩,⟨(R u71 Z1155 71),Z3980,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1835,(R u128 Z2464 128)⟩,⟨⟨(R u70 Z670 70),Z3527,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1384,(R Z4048 u90 90),Z1384,Z1384⟩,Z1979,Z2659⟩,⟨⟨Z858,Z3756,Z858,Z858⟩,⟨(R u126 Z1522 126),Z4117,(R u126 Z1522 126),(R u126 Z1522 126)⟩,Z2230,Z2766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2782,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3761,Z875,Z875⟩,⟨Z1536,Z4123,Z1536,Z1536⟩,Z2235⟩,⟨⟨(R u71 Z313 71),(R u128 Z2890 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1013,Z3915,Z1013,Z1013⟩,Z1696,Z2362⟩,⟨⟨Z533,Z3327,Z533,Z533⟩,⟨Z1168,Z3985,Z1168,Z1168⟩,Z1846,(R u128 Z2480 128)⟩,⟨⟨(R u70 Z679 70),Z3563,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1389,(R Z4053 u90 90),Z1389,Z1389⟩,(R u71 Z1997 71),Z2664⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2807,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,Z3817,Z919,Z919⟩,⟨Z1563,Z4141,Z1563,Z1563⟩,Z2258⟩,⟨⟨(R u65 Z402 65),(R u58 Z3067 58),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1053 u69 69),Z3931,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1744,Z2389⟩,⟨⟨Z569,Z3380,Z569,Z569⟩,⟨Z1213,Z4001,Z1213,Z1213⟩,Z1884,Z2571⟩,⟨⟨(R u71 Z723 71),Z3602,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1421,Z4070,Z1421,Z1421⟩,Z2038,Z2686⟩⟩,⟨⟨⟨Z164,Z2829,Z164,Z164⟩,⟨Z950,Z3862,Z950,Z950⟩,⟨Z1586,Z4161,Z1586,Z1586⟩,Z2278⟩,⟨⟨(R Z471 u90 90),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z471 u90 90),(R Z471 u90 90)⟩,⟨(R u70 Z1091 70),Z3951,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1775,Z2415⟩,⟨⟨(R Z601 u5 5),Z3436,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4019,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1920 6),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z760,Z3653,Z760,Z760⟩,⟨Z1457,Z4087,Z1457,Z1457⟩,(R (R Z2166 u105 105) u122 122),Z2704⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2854,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z988,Z3899,Z988,Z988⟩,(R u128 Z1626 128),(R Z2326 u125 125)⟩,⟨⟨Z503,(R u128 (R u126 Z3301 126) 128),Z503,Z503⟩,⟨(R u7 Z1127 7),Z3967,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1821,Z2439⟩,⟨⟨(R u6 Z635 6),Z3500,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1373 u123 123),Z4036,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1958,Z2648⟩,⟨⟨(R u65 Z828 65),Z3721,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1484,Z4105,Z1484,Z1484⟩,(R Z2218 u105 105),Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z895 u90 90),Z3778,(R Z895 u90 90),(R Z895 u90 90)⟩,⟨Z1540,Z4127,Z1540,Z1540⟩,Z2240⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u128 Z2903 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1027 u5 5),Z3919,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1721,(R u126 Z2367 126)⟩,⟨⟨Z551,Z3335,Z551,Z551⟩,⟨Z1176,Z3989,Z1176,Z1176⟩,Z1850,(R u121 Z2522 121)⟩,⟨⟨(R u7 Z691 7),Z3572,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1393,(R Z4057 u90 90),Z1393,Z1393⟩,(R u71 Z2003 71),Z2674⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2811,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z3826,Z926,Z926⟩,⟨Z1571,Z4146,Z1571,Z1571⟩,Z2262⟩,⟨⟨(R Z417 u105 105),(R u128 Z3096 128),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1060 6),Z3937,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1749,Z2394⟩,⟨⟨Z576,Z3386,Z576,Z576⟩,⟨(R u121 Z1257 121),Z4005,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1892,Z2580⟩,⟨⟨(R u71 Z730 71),Z3615,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1425 u90 90),Z4074,(R Z1425 u90 90),(R Z1425 u90 90)⟩,Z2060,Z2690⟩⟩,⟨⟨⟨Z190,Z2836,Z190,Z190⟩,⟨Z972,Z3868,Z972,Z972⟩,Z1595,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z475,(R u128 Z3245 128),Z475,Z475⟩,⟨(R u70 Z1099 70),Z3955,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1783,Z2422⟩,⟨⟨Z610,Z3443,Z610,Z610⟩,⟨(R (R Z1348 u25 25) u59 59),Z4023,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1926,Z2623⟩,⟨⟨Z786,Z3660,Z786,Z786⟩,⟨Z1465,Z4092,Z1465,Z1465⟩,Z2170,(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2858,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z994,Z3903,Z994,Z994⟩,(R u1 Z1644 1),Z2330⟩,⟨⟨Z510,(R u128 (R u126 Z3305 126) 128),Z510,Z510⟩,⟨(R u71 Z1142 71),Z3971,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1825,Z2450⟩,⟨⟨(R u6 Z648 6),Z3509,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1377,Z4040,Z1377,Z1377⟩,(R u7 Z1968 7),Z2652⟩,⟨⟨(R u65 Z835 65),Z3735,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1493,Z4109,Z1493,Z1493⟩,Z2223,(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2791,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z900,Z3789,Z900,Z900⟩,⟨Z1547,Z4132,Z1547,Z1547⟩,Z2250⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u58 (R u57 Z2948 57) 58),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,Z3923,Z1035,Z1035⟩,Z1727,Z2377⟩,⟨⟨Z555,Z3351,Z555,Z555⟩,⟨Z1186,Z3993,Z1186,Z1186⟩,Z1866,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z700 7),Z3578,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1407,(R Z4062 u90 90),Z1407,Z1407⟩,Z2016,Z2678⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2815,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z3830,Z933,Z933⟩,⟨Z1576,Z4150,Z1576,Z1576⟩,Z2266⟩,⟨⟨Z433,(R u128 (R u126 Z3198 126) 128),Z433,Z433⟩,⟨(R u6 Z1071 6),Z3943,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1757,Z2399⟩,⟨⟨Z580,Z3415,Z580,Z580⟩,⟨(R Z1263 u90 90),Z4009,(R Z1263 u90 90),(R Z1263 u90 90)⟩,(R Z1902 u69 69),(R Z2589 u122 122)⟩,⟨⟨Z743,Z3619,Z743,Z743⟩,⟨Z1431,Z4079,Z1431,Z1431⟩,Z2117,Z2694⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2843,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z977,Z3882,Z977,Z977⟩,(R Z1610 u64 64),(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z481,(R u128 (R u126 Z3291 126) 128),Z481,Z481⟩,⟨Z1105,Z3959,Z1105,Z1105⟩,Z1794,Z2429⟩,⟨⟨Z618,Z3467,Z618,Z618⟩,⟨Z1354,Z4027,Z1354,Z1354⟩,(R u70 Z1941 70),Z2636⟩,⟨⟨Z791,Z3677,Z791,Z791⟩,⟨(R Z1476 u125 125),Z4096,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R Z2194 u41 41) u59 59),Z2729⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2872,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z999,(R Z3907 u90 90),Z999,Z999⟩,(R u65 Z1673 65),Z2342⟩,⟨⟨Z519,(R u128 Z3309 128),Z519,Z519⟩,⟨(R u71 Z1150 71),Z3977,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1829,(R Z2459 u64 64)⟩,⟨⟨(R u70 Z664 70),Z3515,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1381,Z4044,Z1381,Z1381⟩,(R u7 Z1976 7),Z2656⟩,⟨⟨Z847,Z3741,Z847,Z847⟩,⟨(R u126 Z1511 126),Z4114,(R u126 Z1511 126),(R u126 Z1511 126)⟩,Z2227,Z2756⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u126 Z2796 126),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z907,Z3803,Z907,Z907⟩,⟨Z1559,Z4136,Z1559,Z1559⟩,Z2254⟩,⟨⟨(R u1 Z379 1),(R u58 (R u57 Z2955 57) 58),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z3927,Z1043,Z1043⟩,Z1736,Z2385⟩,⟨⟨Z563,Z3373,Z563,Z563⟩,⟨Z1194,Z3997,Z1194,Z1194⟩,Z1879,Z2541⟩,⟨⟨(R u71 Z714 71),Z3593,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1411,Z4066,Z1411,Z1411⟩,Z2023,Z2682⟩⟩,⟨⟨⟨Z141,Z2820,Z141,Z141⟩,⟨Z942,Z3858,Z942,Z942⟩,⟨Z1582,Z4155,Z1582,Z1582⟩,Z2272⟩,⟨⟨Z451,Z3211,Z451,Z451⟩,⟨(R u6 Z1077 6),(R Z3947 u90 90),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1769,Z2410⟩,⟨⟨Z590,Z3427,Z590,Z590⟩,⟨(R Z1290 u25 25),Z4015,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u6 Z1909 6),Z2594⟩,⟨⟨Z751,Z3641,Z751,Z751⟩,⟨(R (R Z1453 u25 25) u61 61),Z4083,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2158,Z2698⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2847,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z981,Z3886,Z981,Z981⟩,Z1614,Z2317⟩,⟨⟨Z493,(R u128 Z3295 128),Z493,Z493⟩,⟨(R u7 Z1118 7),Z3963,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1798,Z2433⟩,⟨⟨(R Z627 u69 69),Z3488,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1365,(R Z4032 u90 90),Z1365,Z1365⟩,(R u70 Z1949 70),(R Z2644 u123 123)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3710,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R Z1480 u125 125),Z4101,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2203,Z2736⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z2881 u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1003,Z3911,Z1003,Z1003⟩,(R u65 Z1685 65),(R u126 Z2358 126)⟩,⟨⟨Z526,Z3319,Z526,Z526⟩,⟨(R u71 Z1156 71),Z3981,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1837,(R u128 Z2467 128)⟩,⟨⟨(R u70 Z673 70),Z3534,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1385,(R Z4049 u90 90),Z1385,Z1385⟩,(R u71 Z1988 71),Z2660⟩,⟨⟨Z860,Z3757,Z860,Z860⟩,⟨(R u126 Z1523 126),Z4118,(R u126 Z1523 126),(R u126 Z1523 126)⟩,Z2231,(R Z2778 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3762,Z878,Z878⟩,⟨Z1537,Z4124,Z1537,Z1537⟩,Z2236⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 Z2896 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,Z3916,Z1019,Z1019⟩,Z1705,(R u126 Z2363 126)⟩,⟨⟨Z534,Z3328,Z534,Z534⟩,⟨Z1170,Z3986,Z1170,Z1170⟩,Z1847,Z2483⟩,⟨⟨Z682,Z3564,Z682,Z682⟩,⟨Z1390,(R Z4054 u90 90),Z1390,Z1390⟩,(R u71 Z1999 71),Z2665⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2808,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,Z3823,Z921,Z921⟩,⟨Z1564,Z4142,Z1564,Z1564⟩,Z2259⟩,⟨⟨(R u65 Z405 65),(R u58 Z3068 58),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1055 u69 69),Z3932,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1745,Z2390⟩,⟨⟨Z573,Z3382,Z573,Z573⟩,⟨Z1214,Z4002,Z1214,Z1214⟩,Z1886,Z2573⟩,⟨⟨(R u71 Z726 71),Z3611,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1422 u90 90),Z4071,(R Z1422 u90 90),(R Z1422 u90 90)⟩,Z2048,Z2687⟩⟩,⟨⟨⟨Z187,Z2832,Z187,Z187⟩,⟨Z951,Z3863,Z951,Z951⟩,⟨Z1587,Z4162,Z1587,Z1587⟩,Z2280⟩,⟨⟨(R Z472 u90 90),(R (R Z3235 u61 61) u64 64),(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u70 Z1093 70),Z3952,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1777,Z2419⟩,⟨⟨(R Z602 u5 5),Z3437,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4020,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1921 6),(R Z2619 u59 59)⟩,⟨⟨Z771,Z3654,Z771,Z771⟩,⟨Z1459,Z4089,Z1459,Z1459⟩,(R (R Z2167 u105 105) u122 122),Z2710⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2855,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z991,Z3900,Z991,Z991⟩,(R u128 Z1628 128),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z504,(R u128 (R u126 Z3302 126) 128),Z504,Z504⟩,⟨(R u7 Z1129 7),Z3968,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1822,Z2440⟩,⟨⟨(R u6 Z641 6),Z3501,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1374 u123 123),Z4037,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1962 7),Z2649⟩,⟨⟨(R u65 Z830 65),Z3722,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1486,Z4106,Z1486,Z1486⟩,(R (R Z2219 u105 105) u123 123),(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 Z2787 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z896 u90 90),Z3784,(R Z896 u90 90),(R Z896 u90 90)⟩,⟨Z1541,Z4128,Z1541,Z1541⟩,Z2241⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2908,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1031,Z3920,Z1031,Z1031⟩,Z1722,Z2368⟩,⟨⟨Z552,Z3337,Z552,Z552⟩,⟨Z1178,Z3990,Z1178,Z1178⟩,Z1851,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z694 7),Z3574,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1394,(R Z4058 u90 90),Z1394,Z1394⟩,(R u71 Z2004 71),Z2675⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2812,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3827,Z928,Z928⟩,⟨Z1572,Z4147,Z1572,Z1572⟩,Z2263⟩,⟨⟨Z421,(R u128 Z3097 128),Z421,Z421⟩,⟨(R u6 Z1063 6),Z3938,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1751,Z2395⟩,⟨⟨Z577,Z3388,Z577,Z577⟩,⟨(R u121 Z1258 121),Z4006,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1895,Z2583⟩,⟨⟨(R u71 Z732 71),Z3616,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1427 u90 90),Z4076,(R Z1427 u90 90),(R Z1427 u90 90)⟩,Z2061,Z2691⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2837,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z973,Z3875,Z973,Z973⟩,Z1598,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z477,(R u128 Z3246 128),Z477,Z477⟩,⟨(R u70 Z1100 70),Z3956,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,Z2424⟩,⟨⟨Z612,Z3452,Z612,Z612⟩,⟨Z1350,Z4024,Z1350,Z1350⟩,(R u70 Z1935 70),Z2624⟩,⟨⟨Z787,Z3661,Z787,Z787⟩,⟨Z1466,Z4093,Z1466,Z1466⟩,(R (R Z2191 u41 41) u59 59),(R Z2723 u49 49)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2859,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z995,Z3904,Z995,Z995⟩,(R u1 Z1653 1),Z2331⟩,⟨⟨Z512,(R u128 (R u126 Z3306 126) 128),Z512,Z512⟩,⟨(R u71 Z1144 71),Z3972,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1826,Z2453⟩,⟨⟨(R u6 Z650 6),Z3510,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1378,Z4041,Z1378,Z1378⟩,(R u7 Z1971 7),Z2653⟩,⟨⟨(R u65 Z837 65),Z3737,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1506 u62 62),Z4110,(R Z1506 u62 62),(R Z1506 u62 62)⟩,Z2224,(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2792,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,Z3791,Z902,Z902⟩,⟨Z1549,Z4133,Z1549,Z1549⟩,Z2251⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u58 (R u57 Z2949 57) 58),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1037,Z3924,Z1037,Z1037⟩,Z1730,Z2382⟩,⟨⟨Z556,Z3352,Z556,Z556⟩,⟨Z1189,Z3994,Z1189,Z1189⟩,Z1869,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z703 7),Z3579,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1408,Z4063,Z1408,Z1408⟩,Z2017,Z2679⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2817,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z3831,Z935,Z935⟩,⟨Z1578,Z4152,Z1578,Z1578⟩,Z2267⟩,⟨⟨Z437,(R u128 (R u126 Z3199 126) 128),Z437,Z437⟩,⟨(R u6 Z1073 6),Z3944,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1758,Z2401⟩,⟨⟨Z581,Z3422,Z581,Z581⟩,⟨Z1281,Z4010,Z1281,Z1281⟩,(R Z1903 u69 69),(R Z2591 u122 122)⟩,⟨⟨Z745,Z3620,Z745,Z745⟩,⟨Z1442,Z4080,Z1442,Z1442⟩,(R Z2139 u41 41),Z2695⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2844,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z978,Z3883,Z978,Z978⟩,(R Z1611 u64 64),Z2304⟩,⟨⟨Z484,(R u128 (R u126 Z3292 126) 128),Z484,Z484⟩,⟨Z1110,Z3960,Z1110,Z1110⟩,Z1795,Z2430⟩,⟨⟨Z619,Z3470,Z619,Z619⟩,⟨Z1356,Z4028,Z1356,Z1356⟩,(R u70 Z1944 70),Z2639⟩,⟨⟨Z792,Z3686,Z792,Z792⟩,⟨(R Z1477 u125 125),Z4097,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2195 u59 59),Z2730⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2875,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1000,(R Z3908 u90 90),Z1000,Z1000⟩,(R u65 Z1676 65),(R Z2354 u62 62)⟩,⟨⟨Z521,(R u128 Z3315 128),Z521,Z521⟩,⟨(R u71 Z1152 71),Z3978,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1833,(R Z2460 u64 64)⟩,⟨⟨(R u70 Z667 70),Z3519,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1382,Z4045,Z1382,Z1382⟩,(R u7 Z1977 7),Z2657⟩,⟨⟨Z849,Z3742,Z849,Z849⟩,⟨(R u126 Z1516 126),Z4115,(R u126 Z1516 126),(R u126 Z1516 126)⟩,Z2228,Z2757⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u126 Z2797 126),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z911,Z3806,Z911,Z911⟩,⟨Z1560,Z4137,Z1560,Z1560⟩,Z2255⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u58 (R u57 Z2956 57) 58),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1045,Z3928,Z1045,Z1045⟩,Z1741,Z2386⟩,⟨⟨Z564,Z3375,Z564,Z564⟩,⟨Z1196,Z3998,Z1196,Z1196⟩,Z1880,Z2560⟩,⟨⟨(R u71 Z717 71),Z3594,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1418,Z4067,Z1418,Z1418⟩,Z2025,Z2683⟩⟩,⟨⟨⟨Z161,Z2821,Z161,Z161⟩,⟨Z945,Z3859,Z945,Z945⟩,⟨Z1583,Z4157,Z1583,Z1583⟩,Z2274⟩,⟨⟨Z454,Z3231,Z454,Z454⟩,⟨Z1079,(R Z3948 u90 90),Z1079,Z1079⟩,Z1772,Z2411⟩,⟨⟨Z592,Z3432,Z592,Z592⟩,⟨Z1322,(R Z4016 u90 90),Z1322,Z1322⟩,(R u6 Z1914 6),Z2613⟩,⟨⟨Z752,Z3645,Z752,Z752⟩,⟨(R (R Z1454 u25 25) u61 61),Z4084,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2161,Z2699⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2849,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z984,Z3895,Z984,Z984⟩,(R u128 Z1617 128),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z495,(R u128 Z3296 128),Z495,Z495⟩,⟨(R u7 Z1120 7),Z3964,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1799,Z2434⟩,⟨⟨(R Z628 u69 69),Z3491,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1370 u123 123),Z4033,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1950 70),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z821 65),Z3716,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1481,Z4102,Z1481,Z1481⟩,Z2205,Z2738⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z2883 u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z3912,Z1004,Z1004⟩,(R Z1687 u105 105),Z2359⟩,⟨⟨Z527,Z3320,Z527,Z527⟩,⟨Z1158,Z3982,Z1158,Z1158⟩,Z1839,(R u128 Z2469 128)⟩,⟨⟨(R u70 Z674 70),Z3545,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1386,(R Z4050 u90 90),Z1386,Z1386⟩,(R u71 Z1991 71),Z2661⟩,⟨⟨Z868,Z3758,Z868,Z868⟩,⟨(R Z1528 u90 90),Z4119,(R Z1528 u90 90),(R Z1528 u90 90)⟩,Z2232,(R Z2779 u62 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2175963 ok2175963)
