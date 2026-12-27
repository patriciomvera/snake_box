import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2436731 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 7315742797) (lf 548869) (lf 548869)) (node (lf 810742502000967812) (lf 3457353) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115557138589) (lf 116561655005256) (lf 106115557138589) (lf 106115557138589)) (lf 51133264076821)) (node (node (lf 1433759) (lf 13577312604388730732592) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 3375485) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744825) (lf 119311307448473)) (node (node (lf 48929945346069) (lf 69826438225983) (lf 48929945346069) (lf 48929945346069)) (node (lf 132503030849709) (lf 12886007872) (lf 132503030849709) (lf 132503030849709)) (lf 127008023044291) (lf 140202699612367)) (node (node (lf 2080595991) (lf 3227927) (lf 2080595991) (lf 2080595991)) (node (lf 3825655833) (lf 128653061865496) (lf 3825655833) (lf 3825655833)) (lf 13758980293) (lf 13208364209916567371814))) (node (node (node (lf 172037) (lf 1135039063399415980) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 3359063) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823350956087) (lf 139652204838996) (lf 69823350956087) (lf 69823350956087)) (lf 52232775721043)) (node (node (lf 5570224147) (lf 132507057660081) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 1106053) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595480224) (lf 122060489179290)) (node (node (lf 119307280490633) (lf 141304359002353) (lf 119307280490633) (lf 119307280490633)) (node (lf 3691405347) (lf 16107233392) (lf 3691405347) (lf 3691405347)) (lf 119310502125765) (lf 53332555800609)) (node (node (lf 8191210140627843104918) (lf 3227943) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288703129) (lf 138549740404776) (lf 106115288703129) (lf 106115288703129)) (lf 6375989323) (lf 860263))) (node (node (node (lf 110512261243017) (lf 69826438291535) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824421) (lf 3391845) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200686117023) (lf 131956428636256) (lf 140200686117023) (lf 140200686117023)) (lf 122060287959190)) (node (node (lf 99516339626131) (lf 1666398938913718322) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 13422862408) (lf 15906349229) (lf 15906349229)) (lf 5167947843) (lf 139103053766861)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685090997) (lf 12886089792) (lf 12685090997) (lf 12685090997)) (lf 8560262142083443769540) (lf 123709890896033)) (node (node (lf 123708011454617) (lf 3522869) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399583387) (lf 105565330604086) (lf 103916399583387) (lf 103916399583387)) (lf 62128917192783) (lf 7584161833))) (node (node (node (lf 1417373) (lf 140203773485231) (lf 1417373) (lf 1417373)) (node (lf 128105521225897) (lf 3342703) (lf 128105521225897) (lf 128105521225897)) (lf 35738356260913) (lf 53332287332377)) (node (node (lf 87421443301523) (lf 8255266875) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040468655) (lf 16912523388) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 69825498701855)) (node (node (lf 10805813403) (lf 3195149) (lf 10805813403) (lf 10805813403)) (node (lf 105015777091735) (lf 16107315312) (lf 105015777091735) (lf 105015777091735)) (lf 129207314800843) (lf 7315726435)) (node (node (lf 11476983971) (lf 3375425) (lf 11476983971) (lf 11476983971)) (node (lf 68723839311917) (lf 123157785346106) (lf 68723839311917) (lf 68723839311917)) (lf 8855378520966094717072) (lf 109412288176133265261412394)))) (node (node (node (node (lf 9518817198302440767492) (lf 68727060930637) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540153895) (lf 3244363) (lf 56628540153895) (lf 56628540153895)) (node (lf 7084401006900703232156) (lf 126457259802696) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 12544200349672429617172)) (node (node (lf 139273) (lf 132507192107185) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 3473789) (lf 129204361715875) (lf 129204361715875)) (lf 106115557171377) (lf 977398781112287384)) (node (node (lf 88520954929301) (lf 1720444884026638398) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751766697) (lf 14228185172) (lf 106114751766697) (lf 106114751766697)) (lf 8486466157489704943750) (lf 9371954918371161194702)) (node (node (lf 6375596055) (lf 3195163) (lf 6375596055) (lf 6375596055)) (node (lf 3825639465) (lf 98967321215016) (lf 3825639465) (lf 3825639465)) (lf 14832771277) (lf 131407277777095))) (node (node (node (lf 1220741) (lf 1957999) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 3490135) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216705567) (lf 128657222615126) (lf 69823216705567) (lf 69823216705567)) (lf 48934106488855)) (node (node (lf 10403111059) (lf 9445818464107210014928) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 10200743941) (lf 4094009381) (lf 4094009381)) (lf 4765294659) (lf 68725987057741)) (node (node (lf 7969822186296669536392) (lf 141304358904001) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 92484965266054652776169490) (lf 17046757502) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 128107132035271) (lf 12986944727638820388896)) (node (node (lf 53330676293657) (lf 3195179) (lf 53330676293657) (lf 53330676293657)) (node (lf 864792845495992472) (lf 105565196386356) (lf 864792845495992472) (lf 864792845495992472)) (lf 14027448523) (lf 62129454243913))) (node (node (node (lf 237585) (lf 140203907735787) (lf 237585) (lf 237585)) (node (lf 101716705222823) (lf 3539301) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200551866543) (lf 131956831289446) (lf 140200551866543) (lf 140200551866543)) (lf 1777753)) (node (node (lf 117110136316053) (lf 16913170612) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 14362386518) (lf 3288719399) (lf 3288719399)) (lf 5704851525) (lf 123709890928797)) (node (node (lf 981871590655615122) (lf 3260675) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 14228267092) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262142083443769480) (lf 9445746397716005191888)) (node (node (lf 8265006124671624741008) (lf 3473719) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 855787295844155546) (lf 14631223350) (lf 855787295844155546) (lf 855787295844155546)) (lf 101553901350691461298487312) (lf 132506789404841))) (node (node (node (lf 253969) (lf 9372026984762366017710) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 3457393) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 96716463925156082222497824) (lf 6510288969)) (node (node (lf 118208171548823) (lf 1711436586065559612) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 1187975) (lf 12819226791) (lf 12819226791)) (lf 56630687883331) (lf 123710025195735)) (node (node (lf 10805813397) (lf 3326221) (lf 10805813397) (lf 10805813397)) (node (lf 101167352037526) (lf 17046839422) (lf 101167352037526) (lf 101167352037526)) (lf 1053962173398221003) (lf 7315726405)) (node (node (lf 3557072931) (lf 3547567) (lf 3557072931) (lf 3557072931)) (node (lf 95507501207548606221221916) (lf 138550948364346) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 5704933443) (lf 130307900137643)))) (node (node (node (node (lf 1204359) (lf 139104396091627) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 3244369) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9298010295745849426076) (lf 139651399532616) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 14564368581)) (node (node (lf 1187977) (lf 141303419363537) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 3383707) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728433) (lf 122610379350171)) (node (node (lf 88520954929289) (lf 141304358756543) (lf 88520954929289) (lf 88520954929289)) (node (lf 7084346957107568115856) (lf 1785991) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 48933703852103) (lf 9371954918370892693662)) (node (node (lf 12819112095) (lf 3211553) (lf 12819112095) (lf 12819112095)) (node (lf 3825541145) (lf 109962437656616) (lf 3825541145) (lf 3825541145)) (lf 15906611405) (lf 130857454854342))) (node (node (node (lf 319495) (lf 62129856897103) (lf 319495) (lf 319495)) (node (lf 31338833174565) (lf 3318163) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691405495) (lf 15034171488) (lf 106115691405495) (lf 106115691405495)) (lf 12617996333166656897046)) (node (node (lf 29139004497941) (lf 9445818464106941382832) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 12080021509) (lf 11611234469) (lf 11611234469)) (lf 5570617411) (lf 12839366271999003951132)) (node (node (lf 1270031589472165906) (lf 141304224555201) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 33538661834789) (lf 11275477032) (lf 33538661834789) (lf 33538661834789)) (lf 119311039013061) (lf 123710025212065)) (node (node (lf 106113677910173) (lf 3211569) (lf 106113677910173) (lf 106113677910173)) (node (lf 33539064487979) (lf 14631206964) (lf 33539064487979) (lf 33539064487979)) (lf 13893198023) (lf 57731273269289))) (node (node (node (lf 630813) (lf 132507192058063) (lf 630813) (lf 630813)) (node (lf 128105521160359) (lf 3457383) (lf 128105521160359) (lf 128105521160359)) (node (lf 7084410014100092207262) (lf 138554169589866) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 48934106603545)) (node (node (lf 7822230220957683957892) (lf 720952) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243499) (lf 15033475168) (lf 4228243499) (lf 4228243499)) (lf 117111478853827) (lf 9298167940976811278492)) (node (node (lf 1946378261) (lf 3350935) (lf 1946378261) (lf 1946378261)) (node (lf 34638441930791) (lf 1786001) (lf 34638441930791) (lf 34638441930791)) (lf 113813212455107) (lf 9445746397715736690848)) (node (node (lf 3422855203) (lf 3391803) (lf 3422855203) (lf 3422855203)) (node (lf 35738222026805) (lf 131953610063926) (lf 35738222026805) (lf 35738222026805)) (lf 123709085573321) (lf 131957033582760))) (node (node (node (lf 385055) (lf 9372022478413690945710) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 3424627) (lf 1400875) (lf 1400875)) (lf 11806208975238511067168) (lf 123709622509781)) (node (node (lf 118209782145171) (lf 17249050845) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450033) (lf 11275395112) (lf 1450033) (lf 1450033)) (lf 113812943986883) (lf 123710025162959)) (node (node (lf 14832345237) (lf 3260687) (lf 14832345237) (lf 14832345237)) (node (lf 35737953558581) (lf 102264782405656) (lf 35737953558581) (lf 35737953558581)) (lf 7315497035) (lf 1603340847951921188)) (node (node (lf 88253503491431971867082756) (lf 3293509) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557187741) (lf 117660629778496) (lf 106115557187741) (lf 106115557187741)) (lf 12470386349580669698066) (lf 1071986469458493610)))) (node (node (node (node (lf 1597587) (lf 139104127639725) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 3391829) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356244527) (lf 126458065109076) (lf 35738356244527) (lf 35738356244527)) (lf 14832803989)) (node (node (lf 1204243) (lf 132507057856721) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 3506559) (lf 1417261) (lf 1417261)) (lf 141300197630113) (lf 999920078253801626)) (node (node (lf 119309428007063) (lf 140754602934462) (lf 119309428007063) (lf 119309428007063)) (node (lf 3691421747) (lf 15436144742) (lf 3691421747) (lf 3691421747)) (lf 99135754527523827993837576) (lf 53332690051153)) (node (node (lf 14966579355) (lf 3227941) (lf 14966579355) (lf 14966579355)) (node (lf 106115288719529) (lf 123156577386536) (lf 106115288719529) (lf 106115288719529)) (lf 5436465223) (lf 1071984270166769830))) (node (node (node (lf 1368199) (lf 69826438324327) (lf 1368199) (lf 1368199)) (node (lf 31339370061861) (lf 3473761) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691372719) (lf 16913219708) (lf 106115691372719) (lf 106115691372719)) (lf 122610110881991)) (node (node (lf 83418980732527781374738436) (lf 1007667) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685025453) (lf 12482723845) (lf 12685025453) (lf 12685025453)) (lf 111063963566275) (lf 123709890977949)) (node (node (lf 102814874558611) (lf 1157564759124213952) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782356) (lf 12215001142) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 128106595131529) (lf 141302345490593)) (node (node (lf 123708011454623) (lf 3375413) (lf 123708011454623) (lf 123708011454623)) (node (lf 94905178115550791936065562) (lf 131953475846196) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16040714439) (lf 860233))) (node (node (node (lf 1679505) (lf 140203773485287) (lf 1679505) (lf 1679505)) (node (lf 101716168319113) (lf 3391851) (lf 101716168319113) (lf 101716168319113)) (node (lf 9371810785588483047582) (lf 139654889193596) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 5973401673)) (node (node (lf 47832446984211) (lf 8389615723) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449600047) (lf 15704563818) (lf 7449600047) (lf 7449600047)) (lf 918844288368394372) (lf 53332690001999)) (node (node (lf 6241394717) (lf 3514795) (lf 6241394717) (lf 6241394717)) (node (lf 11437233557518980268054) (lf 15436226662) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 129206375243971) (lf 811075)) (node (node (lf 3422904355) (lf 3277117) (lf 3422904355) (lf 3422904355)) (node (lf 68723570860077) (lf 109963645616186) (lf 68723570860077) (lf 68723570860077)) (lf 132505178579145) (lf 59930565173291))) (node (node (node (lf 1695889) (lf 13577312605488510992464) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 3252619) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421857) (lf 123709622509721)) (node (node (lf 7896026205551489900678) (lf 16980484285) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 91882494582086001678942224) (lf 12214919222) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127007486189767) (lf 140202833862815)) (node (node (lf 2214846491) (lf 3227925) (lf 2214846491) (lf 2214846491)) (node (lf 35737953558569) (lf 117657945423896) (lf 35737953558569) (lf 35737953558569)) (lf 6241755205) (lf 61029942616163)) (node (node (lf 99517413531813) (lf 3227975) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021045) (lf 128655746220096) (lf 139100906021045) (lf 139100906021045)) (lf 51132995625029) (lf 1941613))))) (node (node (node (node (node (lf 286739) (lf 7315742765) (lf 286739) (lf 286739)) (node (lf 810742502202318980) (lf 3490121) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 139101174472885) (lf 117661166649416) (lf 139101174472885) (lf 139101174472885)) (lf 12544200349672429731908)) (node (node (lf 1695903) (lf 132507192107241) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 3391869) (lf 129204227498147) (lf 129204227498147)) (lf 106115691323553) (lf 123709622395033)) (node (node (lf 48930482233367) (lf 1720444884832075870) (lf 48930482233367) (lf 48930482233367)) (node (lf 106114751783081) (lf 13422362631) (lf 106114751783081) (lf 106114751783081)) (lf 127008023109831) (lf 140202699612319)) (node (node (lf 4228112411) (lf 3277079) (lf 4228112411) (lf 4228112411)) (node (lf 35737953542185) (lf 131951596797976) (lf 35737953542185) (lf 35737953542185)) (lf 14832738507) (lf 13208337187768711561254))) (node (node (node (lf 303109) (lf 1080994218401956012) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 3408215) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823350956063) (lf 14631485526) (lf 69823350956063) (lf 69823350956063)) (lf 48934106587207)) (node (node (lf 5570256915) (lf 141303419314385) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 139269) (lf 3288703013) (lf 3288703013)) (lf 9445602264933327044768) (lf 1810525)) (node (node (lf 6789122479188201341064) (lf 141304359002337) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691405331) (lf 16912449543) (lf 3691405331) (lf 3691405331)) (lf 128106595147973) (lf 12986944728738600517712)) (node (node (lf 1318945) (lf 3309863) (lf 1318945) (lf 1318945)) (node (lf 101716973658265) (lf 139649252048936) (lf 101716973658265) (lf 101716973658265)) (lf 6375989319) (lf 7047274569))) (node (node (node (lf 6198790635083801870468) (lf 69826438291503) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 3424613) (lf 101716168335525) (lf 101716168335525)) (node (lf 105015911309487) (lf 138553498501216) (lf 105015911309487) (lf 105015911309487)) (lf 118761685827734)) (node (node (lf 117108525670547) (lf 2072789) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 14227767301) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5704818755) (lf 139103053766813)) (node (node (lf 120409073901723) (lf 3195139) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996881045) (lf 13422362641) (lf 103915996881045) (lf 103915996881045)) (lf 7969930299079227113608) (lf 141302345474209)) (node (node (lf 7084274890716363292816) (lf 3359031) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105015911211163) (lf 109963377180726) (lf 105015911211163) (lf 105015911211163)) (lf 62128917192777) (lf 62129453998121))) (node (node (node (lf 1679517) (lf 140203773452495) (lf 1679517) (lf 1679517)) (node (lf 128104984289417) (lf 3375473) (lf 128104984289417) (lf 128104984289417)) (lf 35738356228129) (lf 5973385289)) (node (node (lf 100615582834835) (lf 2072701) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 17046683653) (lf 11745452199) (lf 11745452199)) (lf 47833655337027) (lf 69825364418639)) (node (node (lf 10537361557) (lf 3244301) (lf 10537361557) (lf 10537361557)) (node (lf 105015642742935) (lf 16912449553) (lf 105015642742935) (lf 105015642742935)) (lf 129207314768067) (lf 7047241765)) (node (node (lf 93469629776035) (lf 3408193) (lf 93469629776035) (lf 93469629776035)) (node (lf 68723839311901) (lf 126456320278586) (lf 68723839311901) (lf 68723839311901)) (lf 8855446076609906966672) (lf 109412288176132714901618730)))) (node (node (node (node (lf 1204357) (lf 68727060930605) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 3293515) (lf 56628540137507) (lf 56628540137507)) (node (lf 9298023808194401697964) (lf 128656283091016) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 121510599237829)) (node (node (lf 270353) (lf 141303419363561) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 3506557) (lf 129205167055019) (lf 129205167055019)) (lf 106115557171361) (lf 1008925627905540248)) (node (node (lf 84122774184073) (lf 14093884496544365527102) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030833321) (lf 14362001415) (lf 132503030833321) (lf 132503030833321)) (lf 1646665) (lf 8265145767599913156766)) (node (node (lf 6375858207) (lf 3244315) (lf 6375858207) (lf 6375858207)) (node (lf 3825639449) (lf 100066832859176) (lf 3825639449) (lf 3825639449)) (lf 15906513101) (lf 131407277777063))) (node (node (node (lf 1351813) (lf 62129856929895) (lf 1351813) (lf 1351813)) (node (lf 8486322024707295297670) (lf 3178845) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216672815) (lf 131955757547606) (lf 69823216672815) (lf 69823216672815)) (lf 52232641470535)) (node (node (lf 84672462880915) (lf 9445818464107210014896) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315234853) (lf 10201636888) (lf 7315234853) (lf 7315234853)) (lf 5033730115) (lf 68725987057693)) (node (node (lf 7969822190145161576584) (lf 141304358772929) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1482805) (lf 10200743953) (lf 1482805) (lf 1482805)) (lf 114912455614601) (lf 123710025212121)) (node (node (lf 87045020344130017658339344) (lf 3244331) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 864792845495894168) (lf 109963242962996) (lf 864792845495894168) (lf 864792845495894168)) (lf 14027448519) (lf 62129454243881))) (node (node (node (lf 368657) (lf 132507192090831) (lf 368657) (lf 368657)) (node (lf 97318121824393) (lf 3359079) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200551866527) (lf 138553901154406) (lf 140200551866527) (lf 140200551866527)) (lf 53332287348821)) (node (node (lf 117110136348821) (lf 7047159865) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 1785861) (lf 4228259887) (lf 4228259887)) (lf 5704884293) (lf 139103322218701)) (node (node (lf 981886983952629915) (lf 3285391) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1499191) (lf 14362001425) (lf 1499191) (lf 1499191)) (lf 8560262142083443753096) (lf 8302034753247350751392)) (node (node (lf 1335331) (lf 3506487) (lf 1335331) (lf 1335331)) (node (lf 103366643761306) (lf 123157516910646) (lf 103366643761306) (lf 103366643761306)) (lf 114912858317001) (lf 128108608430249))) (node (node (node (lf 385041) (lf 8855513644349823500462) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 3482023) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208975238779568176) (lf 53332287234073)) (node (node (lf 118209782161559) (lf 14020088513050138345532) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452263) (lf 10200743943) (lf 16040452263) (lf 16040452263)) (lf 56630687948871) (lf 123710025195727)) (node (node (lf 12684894365) (lf 3162383) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552431766) (lf 92369177608216) (lf 855785096552431766) (lf 855785096552431766)) (lf 1679437) (lf 7315726373)) (node (node (lf 3020234789) (lf 3178821) (lf 3020234789) (lf 3020234789)) (node (lf 95509714830349899919622172) (lf 139650460008506) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 5704933395) (lf 131407411765419)))) (node (node (node (node (lf 1335431) (lf 132507057873101) (lf 1335431) (lf 1335431)) (node (lf 96218610196643) (lf 3342673) (lf 96218610196643) (lf 96218610196643)) (node (lf 9298023808193998979228) (lf 117661971955796) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 14564368533)) (node (node (lf 1319057) (lf 141303419363505) (lf 1319057) (lf 1319057)) (node (lf 1053944579064430763) (lf 3408255) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197728417) (lf 121510733373595)) (node (node (lf 101715631349911) (lf 140203773386943) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855234388183685070992) (lf 15033171975) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 57729796874311) (lf 9371950412022486253726)) (node (node (lf 14966595743) (lf 3277089) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719541) (lf 116559507521576) (lf 106115288719541) (lf 106115288719541)) (lf 8707854109071898132676) (lf 130857454854310))) (node (node (node (lf 581639) (lf 62129856897071) (lf 581639) (lf 581639)) (node (lf 31339370061863) (lf 3375457) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691405487) (lf 15436824678) (lf 106115691405487) (lf 106115691405487)) (lf 12617969311018801217558)) (node (node (lf 46731190542357) (lf 9445818463007429755056) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 12080685108) (lf 12684992683) (lf 12684992683)) (lf 13356277955) (lf 123709890978005)) (node (node (lf 87421711769747) (lf 141303419248833) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538930286629) (lf 12080021521) (lf 33538930286629) (lf 33538930286629)) (lf 128107132035269) (lf 123710025179345)) (node (node (lf 123705863954589) (lf 3309873) (lf 123705863954589) (lf 123705863954589)) (node (lf 34638576115755) (lf 123157382692916) (lf 34638576115755) (lf 34638576115755)) (lf 14966972619) (lf 925801))) (node (node (node (lf 9887797121271134814212) (lf 132507192058031) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402121) (lf 3506535) (lf 128104447402121) (lf 128104447402121)) (node (lf 9371810785588751548590) (lf 139653681234026) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 53332287348809)) (node (node (lf 1237015) (lf 6980042808) (lf 1237015) (lf 1237015)) (node (lf 7449468971) (lf 15435874309) (lf 7449468971) (lf 7449468971)) (lf 117111747289283) (lf 9298154428528259072156)) (node (node (lf 6241361947) (lf 3416479) (lf 6241361947) (lf 6241361947)) (node (lf 34638307680279) (lf 15033171985) (lf 34638307680279) (lf 34638307680279)) (lf 120410416455883) (lf 9445746396616225063072)) (node (node (lf 2886000675) (lf 3440955) (lf 2886000675) (lf 2886000675)) (node (lf 68723839311931) (lf 138550679928886) (lf 68723839311931) (lf 68723839311931)) (lf 132505178595529) (lf 128108541313192))) (node (node (node (lf 9961593105864873607174) (lf 1974385) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 3473779) (lf 58827831894059) (lf 58827831894059)) (lf 11806208974138999439392) (lf 119311441764553)) (node (node (lf 118209782210711) (lf 17249050813) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737416622121) (lf 12080021511) (lf 35737416622121) (lf 35737416622121)) (lf 118210990497987) (lf 140202833862871)) (node (node (lf 14832607389) (lf 3293455) (lf 14832607389) (lf 14832607389)) (node (lf 31339772813353) (lf 105563317338136) (lf 31339772813353) (lf 31339772813353)) (lf 5436448837) (lf 1603338648525766692)) (node (node (lf 95119098552483) (lf 3342661) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472891) (lf 14631305280) (lf 139101174472891) (lf 139101174472891)) (lf 1744981) (lf 1071986469458493610)))) (node (node (node (node (lf 1597603) (lf 139104396091597) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 3424597) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738356244511) (lf 128657088397396) (lf 35738356244511) (lf 35738356244511)) (lf 14295802005)) (node (node (lf 1543675923) (lf 132507057856689) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 3539327) (lf 3288703019) (lf 3288703019)) (lf 7121298999747529801888) (lf 122060556427418)) (node (node (lf 88520954912905) (lf 1153061708313116862) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959857203) (lf 15704342535) (lf 3959857203) (lf 3959857203)) (lf 99135754527527676485877768) (lf 53332690018385)) (node (node (lf 12819095703) (lf 3309861) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719513) (lf 126455112319016) (lf 106115288719513) (lf 106115288719513)) (lf 6376005711) (lf 130857387475110))) (node (node (node (lf 1630343) (lf 61030076833839) (lf 1630343) (lf 1630343)) (node (lf 57727649128485) (lf 3490145) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691372703) (lf 17047437438) (lf 106115691372703) (lf 106115691372703)) (lf 122610110881943)) (node (node (lf 86321931657363) (lf 811091) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 12483338298) (lf 15906250925) (lf 15906250925)) (lf 1613893) (lf 121510733455565)) (node (node (lf 120407060603027) (lf 1157564758318907584) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363446580124630417428) (lf 12482723857) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 128107668971721) (lf 141302345474265)) (node (node (lf 106113677893785) (lf 3391797) (lf 106113677893785) (lf 106113677893785)) (node (lf 94905178124557991190806554) (lf 138550545711156) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16040845519) (lf 860201))) (node (node (node (lf 1286277) (lf 131407411994831) (lf 1286277) (lf 1286277)) (node (lf 128105521160357) (lf 3441003) (lf 128105521160357) (lf 128105521160357)) (lf 9371806279240076607646) (lf 5973401625)) (node (node (lf 47832447049751) (lf 8389615675) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702699) (lf 16107044869) (lf 11879702699) (lf 11879702699)) (lf 954873085387358340) (lf 69825498701911)) (node (node (lf 4093878293) (lf 3547567) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835849238) (lf 15704342545) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129207314784459) (lf 811043)) (node (node (lf 6644129827) (lf 3277119) (lf 6644129827) (lf 6644129827)) (node (lf 68723570860061) (lf 116560715481146) (lf 68723570860061) (lf 68723570860061)) (lf 132506252353741) (lf 109412288176133265261609034))) (node (node (node (lf 1302663) (lf 13577312605488510992432) (lf 1302663) (lf 1302663)) (node (lf 96218878664867) (lf 3449251) (lf 96218878664867) (lf 96218878664867)) (lf 141300197744829) (lf 119311441666201)) (node (node (lf 7896026205551422750854) (lf 16980353213) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 91882494649641645356941328) (lf 12482723847) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 127008023060679) (lf 122610245099727)) (node (node (lf 2214846487) (lf 3277077) (lf 2214846487) (lf 2214846487)) (node (lf 35737953558553) (lf 14630977560) (lf 35737953558553) (lf 35737953558553)) (lf 7315497029) (lf 61029942616103)) (node (node (lf 6641602578041397330052) (lf 3342663) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100906021037) (lf 131954281152576) (lf 139100906021037) (lf 139100906021037)) (lf 51132995624981) (lf 7584194667))))) (node (node (node (node (node (lf 548883) (lf 68726792478765) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 3162443) (lf 1368103) (lf 1368103)) (node (lf 139101174472877) (lf 14631370824) (lf 139101174472877) (lf 139101174472877)) (lf 12544200349672429731860)) (node (node (lf 1695919) (lf 141303419363565) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 3416479) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744817) (lf 1008925627905638600)) (node (node (lf 31338296188949) (lf 1720444884832075838) (lf 31338296188949) (lf 31338296188949)) (node (lf 132503030849705) (lf 13422878792) (lf 132503030849705) (lf 132503030849705)) (lf 7896134315035445444742) (lf 140202699579599)) (node (node (lf 6375596059) (lf 3293463) (lf 6375596059) (lf 6375596059)) (node (lf 35737953542169) (lf 138548666662936) (lf 35737953542169) (lf 35737953542169)) (lf 15906480331) (lf 13208364209916567142438))) (node (node (node (lf 565253) (lf 1135037413930401964) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 3424599) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216705591) (lf 123159664394326) (lf 69823216705591) (lf 69823216705591)) (lf 52232775721031)) (node (node (lf 10134659219) (lf 141303419314353) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 1089553) (lf 4094042157) (lf 4094042157)) (lf 9445602263833815416992) (lf 53332555767885)) (node (node (lf 7969714099905612644488) (lf 141304359002305) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840803) (lf 16912539772) (lf 3959840803) (lf 3959840803)) (lf 110514274869385) (lf 12986944728738600517664)) (node (node (lf 35736342749209) (lf 3522857) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288604825) (lf 100067638165556) (lf 106115288604825) (lf 106115288604825)) (lf 7449731143) (lf 7047274537))) (node (node (node (lf 7379382255801213173892) (lf 110620845065368920025317422) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 3457381) (lf 92919941079177) (lf 92919941079177)) (node (lf 105015911309471) (lf 139653010145376) (lf 105015911309471) (lf 105015911309471)) (lf 999917878962077846)) (node (node (lf 99516339658901) (lf 2072757) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 14228168788) (lf 1433647) (lf 1433647)) (lf 46734412161093) (lf 123709890928845)) (node (node (lf 120409073868947) (lf 3219847) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685058213) (lf 13422960712) (lf 12685058213) (lf 12685058213)) (lf 8560226109437932765320) (lf 141302345441441)) (node (node (lf 8264866511433774596240) (lf 3408183) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 104466222637226) (lf 116560447045686) (lf 104466222637226) (lf 104466222637226)) (lf 101553310987325458780586000) (lf 7047028777))) (node (node (node (lf 1679533) (lf 140203773452463) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 3408241) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738222010417) (lf 48933972287513)) (node (node (lf 118207768879251) (lf 1711436586065690716) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 17046741118) (lf 12819226795) (lf 12819226795)) (lf 56629748359235) (lf 69825364418591)) (node (node (lf 12684861595) (lf 3260685) (lf 12684861595) (lf 12684861595)) (node (lf 104465954168998) (lf 16912621692) (lf 104465954168998) (lf 104465954168998)) (lf 981897982156300482) (lf 7315677253)) (node (node (lf 1351717) (lf 3440961) (lf 1351717) (lf 1351717)) (node (lf 68723570810925) (lf 128655343566906) (lf 68723570810925) (lf 68723570810925)) (lf 8855446076609906933904) (lf 131407546245323)))) (node (node (node (node (lf 1335429) (lf 8389501005) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 3342667) (lf 56628540203047) (lf 56628540203047)) (node (lf 9298023808194401697948) (lf 131954818023496) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 14832836821)) (node (node (lf 401425) (lf 132507192074449) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 3539325) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728441) (lf 1008925627771322520)) (node (node (lf 101715094462613) (lf 141304358887647) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607917) (lf 14362402902) (lf 132504104607917) (lf 132504104607917)) (lf 44535120453701) (lf 9371954918371161194654)) (node (node (lf 10805829787) (lf 3277083) (lf 10805829787) (lf 10805829787)) (node (lf 4362543145) (lf 102265856147496) (lf 4362543145) (lf 4362543145)) (lf 14832738501) (lf 128108608413863))) (node (node (node (lf 1613957) (lf 69826572574827) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 3277149) (lf 1384489) (lf 1384489)) (node (lf 69823216672799) (lf 138552827412566) (lf 69823216672799) (lf 69823216672799)) (lf 47834326425623)) (node (node (lf 1220629) (lf 8892402629997261095088) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 11274616837) (lf 7315365933) (lf 7315365933)) (lf 6644342851) (lf 68725718556749)) (node (node (lf 7969822190145161560200) (lf 141304224686305) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538930286643) (lf 10201735192) (lf 33538930286643) (lf 33538930286643)) (lf 128107668906183) (lf 123710025212113)) (node (node (lf 87046200935750735069642768) (lf 3309867) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 864792845361676440) (lf 116560312827956) (lf 864792845361676440) (lf 864792845361676440)) (lf 14966989007) (lf 7047274569))) (node (node (node (lf 630801) (lf 132507192090799) (lf 630801) (lf 630801)) (node (lf 128104984289447) (lf 3408231) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200551833775) (lf 139653412798566) (lf 140200551833775) (lf 140200551833775)) (lf 48934106603593)) (node (node (lf 6641530511650192507012) (lf 852056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 1785989) (lf 7449485359) (lf 7449485359)) (lf 97926090784102505085681668) (lf 139103322218653)) (node (node (lf 1286173) (lf 3293443) (lf 1286173) (lf 1286173)) (node (lf 31339772796967) (lf 14362484822) (lf 31339772796967) (lf 31339772796967)) (lf 1663051) (lf 9445746397716005191840)) (node (node (lf 2617548835) (lf 3522871) (lf 2617548835) (lf 2617548835)) (node (lf 104466155389082) (lf 126456051843126) (lf 104466155389082) (lf 104466155389082)) (lf 123709085573325) (lf 132506789159081))) (node (node (node (lf 647185) (lf 9372026984762365821102) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 3359091) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238779568160) (lf 6510288921)) (node (node (lf 100615985488019) (lf 1711436585126035516) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 10201653272) (lf 16040583343) (lf 16040583343)) (lf 98530627489893313900199942) (lf 140202833862875)) (node (node (lf 14832378013) (lf 3211535) (lf 14832378013) (lf 14832378013)) (node (lf 104465886920854) (lf 98966247473176) (lf 104465886920854) (lf 104465886920854)) (lf 5167996997) (lf 7046996005)) (node (node (lf 3557105701) (lf 3195205) (lf 3557105701) (lf 3557105701)) (node (lf 106115557187765) (lf 109964048269376) (lf 106115557187765) (lf 106115557187765)) (lf 5839151171) (lf 130857723322570)))) (node (node (node (node (lf 1597575) (lf 132507057873069) (lf 1597575) (lf 1597575)) (node (lf 100616656707747) (lf 3277139) (lf 100616656707747) (lf 100616656707747)) (node (lf 1564735) (lf 14631469140) (lf 1564735) (lf 1564735)) (lf 14832804037)) (node (node (lf 1450129) (lf 132507191877809) (lf 1450129) (lf 1450129)) (node (lf 1053944578930204834) (lf 3441023) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115288670369) (lf 122610245001371)) (node (node (lf 119307817394327) (lf 140754603065566) (lf 119307817394327) (lf 119307817394327)) (node (lf 8855301943827497320592) (lf 15033491552) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 48933703852101) (lf 1843297)) (node (node (lf 10671579287) (lf 3293473) (lf 10671579287) (lf 10671579287)) (node (lf 101717107974313) (lf 117659019165736) (lf 101717107974313) (lf 101717107974313)) (lf 1695823) (lf 1071984270166769830))) (node (node (node (lf 1122439) (lf 69826572574799) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 3408225) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691405471) (lf 15705260138) (lf 106115691405471) (lf 106115691405471)) (lf 12617996333166656798742)) (node (node (lf 46732801155093) (lf 1007715) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 12214255621) (lf 15906218155) (lf 15906218155)) (lf 13624713411) (lf 123709890977997)) (node (node (lf 102815008792731) (lf 1157564759124345056) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339638464533) (lf 12080783412) (lf 31339638464533) (lf 31339638464533)) (lf 114912455598217) (lf 141302345490641)) (node (node (lf 106113677910169) (lf 3326257) (lf 106113677910169) (lf 106113677910169)) (node (lf 94905178124558541550665770) (lf 126455917625396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16040714443) (lf 7584161865))) (node (node (node (lf 1286289) (lf 140203907735759) (lf 1286289) (lf 1286289)) (node (lf 97318121808009) (lf 3539303) (lf 97318121808009) (lf 97318121808009)) (node (lf 9371810785588751548574) (lf 138554572243056) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 6510288983)) (node (node (lf 30238247673875) (lf 6980042808) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228243495) (lf 15436128358) (lf 4228243495) (lf 4228243495)) (lf 117111747322053) (lf 9298167940976408625308)) (node (node (lf 2214830101) (lf 3449251) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835947558) (lf 15033573472) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 129206509478091) (lf 843875)) (node (node (lf 3422871587) (lf 3522875) (lf 3422871587) (lf 3422871587)) (node (lf 33539064504349) (lf 139650191573046) (lf 33539064504349) (lf 33539064504349)) (lf 132506252353743) (lf 131957033337000))) (node (node (node (lf 1302673) (lf 62129856913489) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 3506547) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421881) (lf 119311441764505)) (node (node (lf 6715326495144419672198) (lf 141304224653533) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446953) (lf 12080701492) (lf 62126769446953) (lf 62126769446953)) (lf 127007083520195) (lf 123710025162911)) (node (node (lf 8117414157133615939732) (lf 3326223) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772813337) (lf 109961363914776) (lf 31339772813337) (lf 31339772813337)) (lf 6241787981) (lf 1603340847951675428)) (node (node (lf 99517145063587) (lf 3162439) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399665325) (lf 123158187999296) (lf 103916399665325) (lf 103916399665325)) (lf 48933972369477) (lf 129758144315562)))) (node (node (node (node (lf 873787397950718084) (lf 139104396091565) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875314855) (lf 3473749) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823350956091) (lf 131955623329876) (lf 69823350956091) (lf 69823350956091)) (lf 990910679573102740)) (node (node (lf 1812111379) (lf 141303419347153) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 57349) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595545776) (lf 999920078253801626)) (node (node (lf 119307817394325) (lf 1153061708313116862) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187619) (lf 15704580202) (lf 3557187619) (lf 3557187619)) (lf 99135754527527676485861384) (lf 53332690018337)) (node (node (lf 14966579351) (lf 3162407) (lf 14966579351) (lf 14966579351)) (node (lf 101717107875993) (lf 128654135607336) (lf 101717107875993) (lf 101717107875993)) (lf 7449747535) (lf 1908841))) (node (node (node (lf 1122313) (lf 69826438324303) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 3514795) (lf 31338833158153) (lf 31338833158153)) (node (lf 140200686117047) (lf 126458870415456) (lf 140200686117047) (lf 140200686117047)) (lf 122609976533143)) (node (node (lf 99516071190675) (lf 811059) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 12885991488) (lf 12684992677) (lf 12684992677)) (lf 46734143692867) (lf 139103053766869)) (node (node (lf 120409073885339) (lf 1157563658807279808) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464594523139899412) (lf 12483436602) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 119311039013001) (lf 123709890961569)) (node (node (lf 123705863938201) (lf 3424565) (lf 123705863938201) (lf 123705863938201)) (node (lf 105016045559979) (lf 139650057355316) (lf 105016045559979) (lf 105016045559979)) (lf 8781650092566125297862) (lf 7047028777))) (node (node (node (lf 1417349) (lf 131407411994799) (lf 1417349) (lf 1417349)) (node (lf 128104447385737) (lf 3457387) (lf 128104447385737) (lf 128104447385737)) (lf 1581121) (lf 53332287332425)) (node (node (lf 84022336846697872777953286) (lf 8523833451) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702695) (lf 16107217008) (lf 11879702695) (lf 11879702695)) (lf 954875284410613892) (lf 53332690001951)) (node (node (lf 6241361941) (lf 3383707) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579116744491030) (lf 15704662122) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 120410416439491) (lf 7181492323)) (node (node (lf 11208532131) (lf 3309887) (lf 11208532131) (lf 11208532131)) (node (lf 35738221977645) (lf 117660227125306) (lf 35738221977645) (lf 35738221977645)) (lf 132506252353737) (lf 109412288176133265261609002))) (node (node (node (lf 1433735) (lf 13577312605488510795824) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 3187075) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389105) (lf 123709622493385)) (node (node (lf 1253401) (lf 1153060608667254972) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 12483354682) (lf 97318524526761) (lf 97318524526761)) (lf 118211393151171) (lf 140202699612375)) (node (node (lf 4228128799) (lf 3162391) (lf 4228128799) (lf 4228128799)) (node (lf 4362543159) (lf 123155503644696) (lf 4362543159) (lf 4362543159)) (lf 7315628109) (lf 61029808365607)) (node (node (lf 774711505958748292) (lf 3375433) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 139100906021021) (lf 138551351017536) (lf 139100906021021) (lf 139100906021021)) (lf 46734814781461) (lf 68727060930667))))) (node (node (node (node (node (lf 548899) (lf 8389533805) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 3195211) (lf 56628003282983) (lf 56628003282983)) (node (lf 139101174472861) (lf 123158724870216) (lf 139101174472861) (lf 139101174472861)) (lf 12544182333624451366932)) (node (node (lf 927837191354318982) (lf 132507192107217) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 3441021) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744801) (lf 1008925627905638552)) (node (node (lf 48930482233365) (lf 1720444884831944766) (lf 48930482233365) (lf 48930482233365)) (node (lf 132504104607919) (lf 14227767303) (lf 132504104607919) (lf 132504104607919)) (lf 8486430125394151096454) (lf 140202699579551)) (node (node (lf 4228112407) (lf 3162395) (lf 4228112407) (lf 4228112407)) (node (lf 4362543157) (lf 139648178307096) (lf 4362543157) (lf 4362543157)) (lf 14027432133) (lf 13208364209366475784230))) (node (node (node (lf 1122437) (lf 1135039063399170220) (lf 1122437) (lf 1122437)) (node (lf 6715398561535624495238) (lf 3473751) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823216705583) (lf 126458199326806) (lf 69823216705583) (lf 69823216705583)) (lf 52232775720983)) (node (node (lf 10403094675) (lf 132506789224625) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 1187973) (lf 7315267629) (lf 7315267629)) (lf 1597507) (lf 68725987057749)) (node (node (lf 7969822190145161576596) (lf 141304358904033) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959840787) (lf 17046683655) (lf 3959840787) (lf 3959840787)) (lf 119311039013063) (lf 12986944728738332016672)) (node (node (lf 53330676293663) (lf 3162411) (lf 53330676293663) (lf 53330676293663)) (node (lf 864792845495992488) (lf 102266661453876) (lf 864792845495992488) (lf 864792845495992488)) (lf 7449862223) (lf 7584161895))) (node (node (node (lf 7379454313395251101828) (lf 132507192090855) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 3506533) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551866551) (lf 128658296356966) (lf 140200551866551) (lf 140200551866551)) (lf 122060220711062)) (node (node (lf 117108525703317) (lf 1745077) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 14362001413) (lf 3288719403) (lf 3288719403)) (lf 5167980613) (lf 139103322218709)) (node (node (lf 837756402579759250) (lf 3227907) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12148056213) (lf 14227767313) (lf 12148056213) (lf 12148056213)) (lf 8560262138234951729288) (lf 141302345375905)) (node (node (lf 8265006124671624773776) (lf 3424567) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 104466222637210) (lf 117659958689846) (lf 104466222637210) (lf 104466222637210)) (lf 101553901283135817486237712) (lf 132506789404873))) (node (node (node (lf 918828892453732484) (lf 9372026984762366017742) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 3441009) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738222010401) (lf 5973385241)) (node (node (lf 100615985504407) (lf 1711436586065690684) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 139271) (lf 16040452267) (lf 16040452267)) (lf 56630687899719) (lf 12913153249393488019486)) (node (node (lf 14832345243) (lf 3293453) (lf 14832345243) (lf 14832345243)) (node (lf 104465954168982) (lf 17046683665) (lf 104465954168982) (lf 104465954168982)) (lf 1053955576194228418) (lf 7315677221)) (node (node (lf 2751766563) (lf 3522881) (lf 2751766563) (lf 2751766563)) (node (lf 68723570810909) (lf 131953878499386) (lf 68723570810909) (lf 68723570810909)) (lf 5839167571) (lf 131407546245291)))) (node (node (node (node (lf 1597573) (lf 8389500973) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 3178833) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9298023808194401632412) (lf 138551887888456) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 121510599237781)) (node (node (lf 663569) (lf 132507192074417) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 3359103) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557105825) (lf 122610379350219)) (node (node (lf 119307280507029) (lf 141304358887615) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607913) (lf 1785863) (lf 132504104607913) (lf 132504104607913)) (lf 48933166964805) (lf 9371954918371161129118)) (node (node (lf 10805829783) (lf 3178785) (lf 10805829783) (lf 10805829783)) (node (lf 4362543129) (lf 105564391079976) (lf 4362543129) (lf 4362543129)) (lf 15906480325) (lf 131407143297191))) (node (node (node (lf 188423) (lf 69826572574823) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 3277151) (lf 26940786663461) (lf 26940786663461)) (node (lf 96111964126363120197550110) (lf 139652339056726) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 12617996333166656897094)) (node (node (lf 46732801122323) (lf 9445818464107209818288) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 11275378728) (lf 11879686315) (lf 11879686315)) (lf 5033746499) (lf 68725718556701)) (node (node (lf 1269787) (lf 141304224686273) (lf 1269787) (lf 1269787)) (node (lf 31339638579237) (lf 11274616849) (lf 31339638579237) (lf 31339638579237)) (lf 128106595147913) (lf 141302345490653)) (node (node (lf 88521357631641) (lf 3178801) (lf 88521357631641) (lf 88521357631641)) (node (lf 1531963) (lf 117659824472116) (lf 1531963) (lf 1531963)) (lf 16040730831) (lf 7047274537))) (node (node (node (lf 368669) (lf 140203907735783) (lf 368669) (lf 368669)) (node (lf 101716168335497) (lf 3424615) (lf 101716168335497) (lf 101716168335497)) (node (lf 140200551833759) (lf 131957099724906) (lf 140200551833759) (lf 140200551833759)) (lf 5973401685)) (node (node (lf 7822122132367603810436) (lf 852024) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3154468903) (lf 15033171973) (lf 3154468903) (lf 3154468903)) (lf 112713432342723) (lf 8265136760400524181660)) (node (node (lf 2214830107) (lf 3326211) (lf 2214830107) (lf 2214830107)) (node (lf 31339772796951) (lf 1785873) (lf 31339772796951) (lf 31339772796951)) (lf 1486230763086635074) (lf 9445746397716005126304)) (node (node (lf 2885984291) (lf 3359035) (lf 2885984291) (lf 2885984291)) (node (lf 1548349) (lf 128655075131446) (lf 1548349) (lf 1548349)) (lf 132505178595533) (lf 131957033582792))) (node (node (node (lf 385031) (lf 9372026984762097385646) (lf 385031) (lf 385031)) (node (lf 8560118009301034107016) (lf 3391859) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779502624) (lf 5973286937)) (node (node (lf 118208171532435) (lf 17249050861) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959783715651750) (lf 11274616839) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 98531217785703672605851654) (lf 123710025195679)) (node (node (lf 12684861589) (lf 3244303) (lf 12684861589) (lf 12684861589)) (node (lf 1515577) (lf 100065759117336) (lf 1515577) (lf 1515577)) (lf 6241755211) (lf 1603340847951921220)) (node (node (lf 3557138469) (lf 3227973) (lf 3557138469) (lf 3557138469)) (node (lf 106115557187757) (lf 116561118134336) (lf 106115557187757) (lf 106115557187757)) (lf 5839151123) (lf 130857723322538)))) (node (node (node (node (lf 1335443) (lf 139104127639757) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 3375445) (lf 127004935774371) (lf 127004935774371)) (node (lf 35738356244535) (lf 123159530176596) (lf 35738356244535) (lf 35738356244535)) (lf 121510330671253)) (node (node (lf 1712273) (lf 141303419347177) (lf 1712273) (lf 1712273)) (node (lf 1053944579064422562) (lf 3473791) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197695649) (lf 122060556427466)) (node (node (lf 119307280507017) (lf 140754603065534) (lf 119307280507017) (lf 119307280507017)) (node (lf 8855301943827497287824) (lf 15435874311) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 99135754527527676485877828) (lf 53332690051161)) (node (node (lf 12819095707) (lf 3178789) (lf 12819095707) (lf 12819095707)) (node (lf 101717107974297) (lf 14631108648) (lf 101717107974297) (lf 101717107974297)) (lf 5436465227) (lf 127558852591782))) (node (node (node (lf 1237127) (lf 69826572574767) (lf 1237127) (lf 1237127)) (node (lf 31338833174537) (lf 3440993) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200686117051) (lf 16107913328) (lf 140200686117051) (lf 140200686117051)) (lf 12617996332616565440534)) (node (node (lf 46732801187861) (lf 1007699) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 12214902838) (lf 11879686309) (lf 11879686309)) (lf 13624729795) (lf 139103322218715)) (node (node (lf 120407194837147) (lf 1157564759124345024) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608782372) (lf 12214255633) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 128107668906181) (lf 123710025113761)) (node (node (lf 123705863954585) (lf 3309875) (lf 123705863954585) (lf 123705863954585)) (node (lf 94905178124558541550665754) (lf 128654940913716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14966972615) (lf 7584161833))) (node (node (node (lf 1417361) (lf 140203907735727) (lf 1417361) (lf 1417361)) (node (lf 128104984289445) (lf 3359083) (lf 128104984289445) (lf 128104984289445)) (node (lf 9371810785588751483038) (lf 139654083887216) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 53332287348761)) (node (node (lf 47832447000599) (lf 8523849851) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468967) (lf 15704342533) (lf 7449468967) (lf 7449468967)) (lf 7822338331541218279556) (lf 1826911)) (node (node (lf 4093911069) (lf 3482023) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579666835947542) (lf 15435874321) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 120410282221763) (lf 876643)) (node (node (lf 6644097059) (lf 3178813) (lf 6644097059) (lf 6644097059)) (node (lf 68723570860085) (lf 105565599039546) (lf 68723570860085) (lf 68723570860085)) (lf 123709085556937) (lf 1925227))) (node (node (node (lf 1433745) (lf 62129722695729) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 3539315) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421873) (lf 123709622509769)) (node (node (lf 7895918115861830975622) (lf 16980484317) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91880723694654925561987088) (lf 12214255623) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 118211393167559) (lf 140202833862863)) (node (node (lf 1302559) (lf 3195157) (lf 1302559) (lf 1302559)) (node (lf 3825655861) (lf 116558433779736) (lf 3825655861) (lf 3825655861)) (lf 7315529805) (lf 1892455)) (node (node (lf 99517413499043) (lf 3211591) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399665309) (lf 126456722931776) (lf 103916399665309) (lf 103916399665309)) (lf 48933972369429) (lf 130857655943338)))) (node (node (node (node (lf 1089541) (lf 1135039063399416012) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 3490133) (lf 100617059360931) (lf 100617059360931)) (node (lf 35738356211743) (lf 138552693194836) (lf 35738356211743) (lf 35738356211743)) (lf 1761367)) (node (node (lf 5570207763) (lf 141303419347121) (lf 5570207763) (lf 5570207763)) (node (lf 4094009387) (lf 1089543) (lf 4094009387) (lf 4094009387)) (lf 9445602264933595545760) (lf 120960977551514)) (node (node (lf 101715094446217) (lf 140203706269886) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959873587) (lf 16107044871) (lf 3959873587) (lf 3959873587)) (lf 114912455614661) (lf 53332555800657)) (node (node (lf 14966841503) (lf 3211559) (lf 14966841503) (lf 14966841503)) (node (lf 106115288703145) (lf 131952670539816) (lf 106115288703145) (lf 106115288703145)) (lf 5302214727) (lf 7584161895))) (node (node (node (lf 40134926082057) (lf 69826438324271) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678582308) (lf 3375461) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 140200686117039) (lf 128657893703776) (lf 140200686117039) (lf 140200686117039)) (lf 122060287959238)) (node (node (lf 117108257235091) (lf 679987) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 13422362629) (lf 15906218149) (lf 15906218149)) (lf 4899512387) (lf 121510733455517)) (node (node (lf 102815008776339) (lf 3162371) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608667668) (lf 12885426193) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 128107132035209) (lf 141302345474257)) (node (node (lf 123708011454621) (lf 3473717) (lf 123708011454621) (lf 123708011454621)) (node (lf 105016045559963) (lf 102266795671606) (lf 105016045559963) (lf 105016045559963)) (lf 1712209) (lf 7584161865))) (node (node (node (lf 1679493) (lf 140203773485263) (lf 1679493) (lf 1679493)) (node (lf 101716705222793) (lf 3285391) (lf 101716705222793) (lf 101716705222793)) (lf 35738356260921) (lf 6510288981)) (node (node (lf 84023517438318590189256710) (lf 8523833403) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819243183) (lf 16912449541) (lf 12819243183) (lf 12819243183)) (lf 954875284611965060) (lf 69825498701903)) (node (node (lf 6241624093) (lf 3178765) (lf 6241624093) (lf 6241624093)) (node (lf 105015777091751) (lf 16107044881) (lf 105015777091751) (lf 105015777091751)) (lf 129206509461699) (lf 6913024067)) (node (node (lf 11476967587) (lf 3350935) (lf 11476967587) (lf 11476967587)) (node (lf 68723839311925) (lf 14631256122) (lf 68723839311925) (lf 68723839311925)) (lf 8265082710607389065360) (lf 109411845445267746617638954))) (node (node (node (lf 1695879) (lf 13577312605488242360368) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 3219847) (lf 129204361732267) (lf 129204361732267)) (lf 106115691389089) (lf 123709622493337)) (node (node (lf 31337759301653) (lf 2089087) (lf 31337759301653) (lf 31337759301653)) (node (lf 106114751783085) (lf 12885426183) (lf 106114751783085) (lf 106114751783085)) (lf 127007486173379) (lf 122610245099679)) (node (node (lf 6375612447) (lf 3211543) (lf 6375612447) (lf 6375612447)) (node (lf 3825655849) (lf 126454038577176) (lf 3825655849) (lf 3825655849)) (lf 14027432139) (lf 13208364209916567371846)) (node (node (lf 810740302977712260) (lf 3408201) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 106115557138605) (lf 139650862661696) (lf 106115557138605) (lf 106115557138605)) (lf 51133264076869) (lf 8389501035))))))
set_option maxRecDepth 524288 in
private def p2436731 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x3606126849c9aff0ba40434d7d89c21dfa6bdc9bb13c535e636f872713af167448143eb93ae0faa4ddca85137535de33b86409aeb1eb44694d738dd219026b8c7a1119d35be4ff8d6d950a29026b5c81d00cd35a61c088d09acf20bc4824d658de624626b1c4fb0c8935864e18a9113c1261e4d78a7d130d355e36b8d569abf067c22c4d5d920e169c482498994fe26226adc8070f3e34126acc62f0b4a240a41ac8351205355e4ae8a8f120d355618784a29aa7009401085e70c0d35461e988e89a9f23044dc8a9114d9353637d85610d41352e1f983c69a931a9c3044d478dae240a6a2c84f122d350e28086469a832a145414d3f843a0da269ec6d7120d34ee21b8ca292a7254c5264d398dae190269bc39306cd34d633886f30c8134ce37f86469a630c3c2524d2f90521e4a696c5630d4134ae359869a9383256c4e04d29861e09b2693c40500cd34961ca8368943f181c4acc959143d348e3038d21948a29ac50e4a19950a286268fcce5137d34765488a8e9a371bf43234d198eaa1dca4d0ca791341273e4ae89ce92db13ec689494580e625144b64a0392b2280a4a2c945131204c268bca2514f62a5268ac4fb0f2d27e653c89f89a1b0e4c6864d138ce6190a688c84f1161343e49586770de61d42686c4030949342e18d83d7066d34265488a4a9a0f13243b94d058eaa1dc2681ca0514fa27aa662c5b91989340643285b9010d33fe14687f699fb1d5c3fd87dc99f721440434cf98eae1ffc3ed4cdb9502295e5488a56998b0bb40434c7b8eae1f8a105ccc5187e236446e8c43188a082c66d8c7b1229336e6628c3f186223746228b1516aa336c224820b11b2310c63d891699eb20ac61e43f98b0a1a7a105ccc5187e236462188dd188a082c4898b1516aa30c466d82e7078a0fcc5fa8857188221941fc8c3c8417082c6628c3f11ba31146188b55162a33d467b8c9499eb082c6188cf519ef16d434b43f9998a30fc46c8c4307f2332c5d94cf5998a30fc46e8c4511b2310c48c88f318622d5458a83c5078e0b9c0a18086992b112c22480868417331461f88d9188630c43608b5515a21b0c03383fb162a082c1e283c704fa050c64a420b998a30fc6188b5511ba311458a84370896111c2248bf5010e2f2c66d820a99e72154676c9211229082e46c8c4311e22374622891510aa32b462040db81b603641054cd586aa1e044e48a5194d62942105c20b041a324e6498008992b32540434cc788961c1c48f4cc5998e331466a8ced19e6310a676ccd5198a0a2c146828516aa2c5456888d7188a30c42b185610ab60074043806719da05142258173078d33ce1428b5515a2160c03386c31861331e6628cd505160a345aa8b1515a2331c61885630ac20074043814519e30f1c677c19f0d3533b666a8cc505160a345aa8b1515a2235c6228c310ac6336c00e8ceb828a1a6a674c435078d331e6628cd50fd60a2c5aa8b15077a331c622891f19b630c2673c4c30edd33964ab8a4499c7035c1ab4ce184120d5266fc6310c0a336666c8a2099ab3314145828516aa2c545688cd519be311446b8c431862050c09e80871952019c3f686c10b761a5a66fccd5198a0a2c1428b55162a2b446188143027a336c66180670d2e33762c887ec99ab33543508c3099ab3314145828518622d5458a8ad10d3e336c62288d718863354361806699b71c0c380808699b3257450b4cb5801207bc65a4cd58d821a7a669c6c100cd331658a8b5519a6311466a8cc30fee33146188561010e335e22483cc99ab334c6228cc508960f32669ccc516aa2b4446b8c4319a60f2c663c8d718860ff46634cd38fea32a41fe83ca998b2d5458a8ad1198a05946188143199a330c62288d7198e310c65487f4999b1fbc3fb82c10b0a019a662ccc51999333e33d8642999b2b4458a8b55078a065c66687ef0fee1614667801d186204f42b08067010e0afc668c2e903c5333e2b18c30999b065c5aa8b1515a20bb4043885f0b6a31143fa88d7188630c409e8ca899970e1c6424cc983ca078a663cb5515a2235c6218c3107f6156c0334cc5828a30c2661c86110be021a660c96d197f014c4a28960997b0e1c63e4cbb90561e0249fc93f001132e62b187f4996f002465ac053127e29f44af4cb38012283c53e893e99632a444e14caf8f661dc2656c37d18f932ae15a83c49953206440b8066994f1584652c7010d2d328e1f683c6994310944824c9f900e32761ef88e6993713ec31f4c7b918a2ecc4928c7b070e2fd264cc4f1192f157425c4c9591ba31146188701192a16d43508697078623c448c4c95922a247c47883c30d35324e039894314fe25b2648c96d00e5323e472895592aa2a1a646c4b50fd9322e46688d10f4e0df45fd4c89873a04aa641c2170f2d31ee49189211882321461e892517ea31ec6418c24990f03ac3214c858f4e233a641c8cf11a21e743df8649180e13ec31f890d0f21320627d8c7f843a1e5a63ec7b3119d31ee63d8387118a2eca63dc61f118631e662f88d098ef0df44684c758f4e2332639cbb50f4e2ee2638c387178131be5e08c6d871a2e2a635cc190f4e3072634cc69184a19a46014c698caa19646034c67978619645e34c6598c62f041c38ba498c70ddc1be8ba898c31e843d98c4898bf31746098655182d317632f864f1849316e0a3800b00cd) (ReplayFast.packedGroup 6 0x1e044a98a6e9dbf29ec4e34edd952a3b6e53d8a4e9db303ac1cd812a9daf024c048836f07162cb476ac0eb025534363338da499bf02540498d0c92bb2d2403c8075169a337c4ae871099bf016402a8cdf0daa1bb43694cdf99be2d245a68b550c9623c447b8e5d9cba2332769ca29147a272a766ca23150a29ba66fcb49169a25763958cdf12ba3b345a04ed1812602441b7838f02562cb2767c8b1109e1e845ac495d96922d3466f86d70d4625745968b4d0c9e23344688ebf8f3a0e445988e771cc336ac5ac4a21812a024c1b783811cc1257632785e7012e024c048812b024a0e941b780ad16623acc50b895d144218bc46984e10f3a1f1475f4ecd8c9e024c0488da5165a38340954ecb879e23a26e3cdc71d653b16270854299bf034c5a48b4d0dae1a8c04980911d8a2cd43278cdf015a02d45968e0d02593b1676280d3169a179c04b8093012201d4574864f0c6228844ae8a170c0612ec76680f9025a0dbc1d18eca9d9b12ec5a6864f1d8e00640718b2d1d9a13245a24ecd812e024403c8ae90a96150c3ce85091ce6234a765c8d316621e743e28ec98a962d12763c093012201d457480f701f60e5c0964ec581a62d34056864f19bf179c66f4ec38f8a234a760c0d70c613afe2a48b449d7b0bd443d4ebb905222b275cc5e70c053ade414877e9d6b20b44814e6b9cd618ba759c5e70c0939de04a809106de0e0473b4eb184461e6a757c2230f2d3ab62b386a09d570254048879d0f7609bc59849e788da256e4ad89e69d5320e43bf4ea78db6240a752c31f06ad08be117887a92ab25545214ea3812a024410e82649d431e744664e9f90721e0274ec39309493a6e3dd88cc89c7131c3b744bf897e138c28c4e998bda24fa74bc41706ad3a562f485eb196d3a4e46c87ff11cd3a463ab87fb0f661dba4a1ca7f12853a3e27d8544998333040394d11812e025402c8057109e344441288ac9d1b0c641ab4e8b8fc61f742b8854e9d0b0254049838706ee39845a04e6d87a211b272dc6491cb639b47428b409d131e844694e87870e0c6c1e883369d0b23147048b349a23025c04a89211a213a0e37e8b509d031f2c3c84e7f843a0db24afc95f00a539f61b788d29cbb025c04a879d0f663972736ce5b0c92231459a8095012223343ce87bb0f422cc45ac8e4b1cf9396e72d8b49118e2cd432488cd0f722d143408e6c9cfb2ce473dc37711a139e6706849a9cef09b473ac21d167139be05a86049cb72d945ae87ff00b2015c4128e6f16aa1a9c2f988d9012e0254049809111922394540895d151e399c3ce8e5b0f761e843d98b3116b22d844568829109e2da449c8905073e1054137834512a139ce3e58391166139c63dc84c90edd39be7338e6f0c921ee43d98b4516c21a0c4998b2d1b4a2d02691cd230edd39be72d8e669cdb36fc5964e6b89c239a625d854492831bb45a8493f928224fa733c649119939963748b509cc7139c3174e619cae2ce272fc36f079e12945a04e5d91662d8272dc79d012a38cc72cc7b316c1395e21e84a29cab0f7c4744e538712234a728c76f191f323c5214e4f89921dbc6908602940b29f4502440d896a160426e440b881a01842054e4d91ae23a4540895d151e3282725c3991c9308741364d27880e349a723c8531c8b08843c94e4387320d92720c1bf0d9a1d3271fc5031bc938f62c880670d9a209226bc58d09ad38ee2808e390f22191c429885101e6021a71cc01b0a021e443cb8853044d38de2c684dc8f7b1ef43da87b7172138d642988b09c67015c02c8097104a22ca3decc0d0f7a2e7a718c6410a4e191a717c18f03361282669c6c319a538b62da85a9116138ae21f891d90ae2472714c8550ba622c2713c43d123138961d28e23838204aa710c6830ea1387e27c87909c3b19d43214e1b871a234270cc38d1bc533ee4298cfa9c2f1f1c3c94d31838234c270ac7b91c2719644664e118cb22342707c7b9119938361b788d09c170c3c24e4e09870e2342703c6551199381610d826d05c21e4a6a9c64f1aa5380e32a88d09c030ddc4694dff86ee35c26fec65f11a137ee3278c769bf3197c4664df783ea37d6109826a9be71f144664df189ee190a6f7c21506d137b63ce8796940329ac5004deb8f5a23326f4c6f11bcf13dc3224de590a21e426f1c7bb119d37863ce88ce9bbf1eb44674ddd8c9223426edc7b911a937662128d8e9baf1ffc56b4dd5840a1e4a6e9c8e51ba334745404dcf952228fa6e6c421120d372e6c78d179a2e18ba6e4ca7b1449371e66c862e9b8b2a445104a459a1228fa4abca45120a255c54b49db80e610bc4b88a5f13b5370e273877e9b831adc47e4dbf871623424ebc59b13ad36f61cf8d549a930e7c6984a2f8606126a4bac025004235224a8c39f061e126a4a5c07312a225d2373c971129628bc3734dbb87ae0eda6dcc4b30a0d36de0a283cc9b6b0b9c1e249a592b626926d9c841120536c668e8a3e9b5f2a3c4ae8a3f0ee536b627d86429a3300940118d189b571e844664da9903622ca6b5c81b1ad5369e21e8d369b4b0e3c4684da392aa26f26d0c9551435367e4178d9d8eaa1dfa6cdc4e71b331d543c14d978eaa20bc3cf87809b2b10c41b34d93843a1e4a6c8c447078d363e36d89069b1b278c2394d8b8e0a362643189149b0f13ec3c84d85843a34926c1cd1d1465)) (q (ReplayFast.packedGroup 6 0x3dcc466879d1d461b5477687a116822d647258b310f8a2d147bbc67319353a8e3ce8b510e56025c04a809301221acc5a48ea30ea219dc33c8b45165a1eb43e28d0d16b22cc47258b409d472d443598b491d462d84395873b126619045a080eb1a1a2cb27b9cf5b11a23dc65a8872b0c9219040758b2d0cda199c7b5cb550d662d227adcf6b1eb63dba7b5cf6b16721cac04b809300aa016478383810daa2cb433c87509eb72d443958f5b1ed61cac04b809300aa016436a8ddd0ea13dae59c872b00aa01647b58f711ee62d2436a873b0c7e13ec5a28f758cc623427b9cb510e563d6e3598b551eb623427b8cb391ed63dbe6b88b589edb1d7441c8ee09ed73a8c5b0805500b23c1c1be86d512662d027b2ca871dbe0d5a730cb4d1d462d843958f650c7e2d4435b8b550d7a2d2432f88f11ed639824e6c9e913993d965a886b716aa1af45a4865f1d462d847b28e609ed7025c04a88f71cb6211c4574f698f3a37e27b3ca510efd3d9604b809511e223dc457878911653d8e4238e5a9ec32d4435e8b490d6e37e45aa4f5f8c1a18fa7aec01901523ab27adc6490cd2326c5a24f37965a03ac59c4ea39e6e18347514f5991ba241279bcea30c923d6433d8f369eb33d644788ea31eb22cb43248cdf11a13d66751864900aa016436a86771e6f3bc45a24ee78032140407a86469daf216448a4ea38e563b9c79b864101d62cb47518b591dae2cd44638b491eab199c4664ed79dae3212751cf370e5619040758b2d01e218fc7738aa715d213ec2808b45003a19bc46a836f1dae0e4459a8b3103ea3a8a79bcee70e562ce479b8b590c7e13ec5a288cd119e198c7838b489e9b13243044f3796723d547a68b651dce1cac351863f1e6e2da4467872b012e024c02a80591e0e0df436a8b4112561d4279bcf3716713d5e1d2849a9e6f20bc46b84e1012a02445538ae9119a233c1b78f0706fe0e041bb8b4916622cb459a866301ca2d14279801d03ea09941028785149a201c5428f369eab1cac3204f53917224127a8c0f51e9f02a41e34f4d96a21adc5aa86bd169237e4773c7bf1dce2d127a5c921109e24527a4c62f0efe29445134f479dba240a763c93316820e1c7768ec69e8b025c04a87f90ffe22b44238b5c9e87085c3c94f4190521fb279fcf071dae2ce279ec82912093cee20a83649e7319bc46a4f3795062392773c09701221e743d38ee70a913cd65358a689e671efc798c66311993b1e7638b349e5f24b43a84f2d883a2412769c0d706f63b042108ed306ad3cae3ab877081b70d5c06d835492df25bc0394cdf871e0e041c58b411672337c59a4a2194422d02767c097012a1e747674f29905222ba793cd830e493c7e1c88e7716613c6e4928e26947728f451d4efd91b21ff44724ef9803205147564e8399b61f724aec8070edd1cae77e8b611d062d344ae8f1b16823be4793872b165a02540488c7d119a0e041c8879d0f4e2ce478bcf1f16611cae77c8f1b16823bf45b0895d0126024406483a1025a1cac3408f169e4f024c04886490cb62cb406483a102593be677c8b349e43236c1eb88e89df33c6c5a08e83169a3bf45b08ef9012a024463e836f06ee0e247428b3916621cbc5aa8655119a1e743d38f1f9c962d6278dcefd16c23c6c65e8b349e373a0c5a68efd16c23be44ae8b510dda2d5432a8ef31cca23445a28b2d0d023b1e1be838f1da22ce459680e301923b1a6a8c8db1aa13bf677c8efd12522d043978b551d062d347328b2d12ba195404980911c1a183430c812c9dfb3bf477c8e83169a3c6c5a080951e42212478f8e329e4b19646f54f2391a20e3c5964f21812e02544588f1f8f3a23344678659071a3c8278ec8c716693c6e04b809501263c7459c8f1f1e36128c48988b10f3a2334467865906fe3c865a287cd16613c6e1b783a11e353c7e04a809300ae0154790843708223c7c2524f21812a024c2518f1f86de2d4446886ed0caa2d5278ec095012610f4251836f07363c6e5968f198cb62342789c84f10922d643ae8b5c9dfb3a0c4ae807900ea1af4363870a9df71acc5a84ef99d06257403c80750e221acc3894e839df23bf459c8e831df62d945b4895d0dae1a8c7838f129e2f2d547798b449e273c4c78acc7d16c13c4e6f08f0391ae025c04a8f029e2334245404f0f90f23c365478f0b9522298a784c86f0fd93be6741872f16aa3bf459c8efb12ba24e47838ef911a2233c3368b2d074a1eec5984ef992ba3bf459c8f0711a219b43348b2d1df22d12783c09301220dbc1bb8381166a2cb433a80c902593c166e888e89e0722cc45887f910523c064728eff9ba2240a77ec95d0c1a18544638b351dae233c764c09701221e743dc8ec89df7257403c80750d7a1b1c3874ef992ba19cc04b8093012204ac096863d0c2e150a77bc82b1deb1d743bf4ef38cd23bc63df88cc9ddf0c6419b4eb789c23ada776c09301220dbc1be838f16722cb40758675025539d60758e1c9ccb19b46d24dcf83da34124e1cdcf138525764ae8b491cca39d45aa4ee5812e025445888f5115939d604a80910cbe2334468879d06de1ee43d087bb168a2d6459884fb04da3b9473a4eeb8f66233275ac8dd1d693ba63fc876e9dcf13ec5ac4ee5812e024446688d10f3a0e042a4867b16593b8e32f8c749dc308243c04e659cca25724a9c2091182) (ReplayFast.packedGroup 6 0x233a7e8c61f19853f2e4958cc398be23323f8cc130fe2306427d8b491fa2330c32186470cf619dc7f483031f953fa624e84a307e2064c0e24cc398263f445a48b090fe230643e58fc1178a13ec5628fe906063fe46614fef90521e427f4c4fb0f9612742518ff707da0fc41f7818f01ea071400b8677040218fc13386f10436021a7e8cc130fe2306427d8fef06063f447f784910606304c3f88c190f9613ec7e08b091fd23fe65848b490cf601040748549010e16b431f4fef96922c2460987f118323fbc7fbc7cb09f619ec020826d0a92086c321863f01d216b40434ff58bae1d2a7f9c3cf07e60fc41f78c1f00ce235c2ec88e70ff222ca7f8cfdd078d1fc63f88fef9f82330c5e24fed9072240a7e8c6471f972c245a48fcb010e1bfc60a4f51851a0f1264ac3ed119127d61e38fdd09351fc63f88c130a162b1433d8041025606d464a8f51183e3f447e08bc518262c245a489f5184224643828c7d1dca0ddc1818bad07da127264ac67b008204ac7e08777161212642498c950f9a09b413781dd04560b8c1e24c958cf63f6c7e08bc5183a325449a8c7d06ee3fae4628bac992b32543204fe99e9e03d4410c195078d1fc67e08bc519861fc44108c211826142c56280e900823d4460f89f51fa3307418787cd093a09bc13683ed07de07741004f51808219ec5848b49158a0fcc24e849f06060c240dd808700ce13dc2e58543099e38dc2c788fc93eb3f045e28ac3160e235c40389f518fa305c1bb81c1175a0fb424f47f19f822f143f88cc29497063c2498f5094831b5c31f47f1904230847e087550eee304c5848ac50cf601040728a41183a0c3c3e6826f04da079410281dd003a08ac27982e305d6151c2a484bb081a22743b987f1147e306c548883914961e024fac82f13ea24144818c7d119a0d4438d8fd0948320847e08bc51482307c7f3c8c51fcb2eb47f1c377119d3f861bb8c7c94833084609867b16122d2456288d7100e2902410cc131042325448c48219f822f14609882119872ddc1c088ce904324a460e8fc1178a1ddc5848b4901d219ec63e8377175a0fb464a863f123e13dc66188209fab1bf448f49f5905e1d5454a8a971fbe29ec53589eb1486293c5348a7d0ede367c43c89f5095216642764a41905e1d54074804101ca3f5448186d70c7e138427b84f31b3e021c00e821314813f564178755152a2a5c53d8a6b1486293c534876f1b3e21e425d84e11fa93f7e4178755152a2a5c53d8a6b1486293c534876f1b3e21e42b984a909993f760c6816103893f6e02081c10d0604aa7eccc130c92317c32d8b77008238927ebc161078d3f562df8542948329345258a8515222904531877110f6079417882649fa7201c4734fd19f5e3f3e43c8f0b9e16292a7e5c6fb18293f061cc8365042a08646ca8b0916922b147e086491f96304c62f86590cb630045bb80e300823e5c0e0801d025a021c27885d10a92093424d8fcd87da0fc40684fcb8c922c245a48ac501d603cc0788b77010e007433684fd182e1bc431f4fc98abe12e27e3c917123216ec0ce80869f8b36fc5bb4fc3926617744584fc187320d9410e8fbf9b5630627dec87b1f77239c6a08a649f730814069836a9f6f0f341e28165199936d61b78377175a0fb424d4c958dfa3052410c86b192a36d240fc81f00ca20827dac38706ee2fbc2188bc49f6729f44fa4fb18ee21dd43ac84cc9f5f1d5441787809f5b08741b24fab843a390a7d4c31f084a0eda7d3c41d17813e96111836c88ab13e43cb445388aa02042294fa3950e28dc35588e902ae1c927d0c6e5120d3d9e7878ca0917b22e445e8f6712093e7e36586cd00cd1b6636c87270b3218ba7cec48d08f60d92204c06300ca10227cdc19f08ad3e663258eb89f2f10ec07383669f2b2f941e98bf89f27162c2ef4e4f8eaa393a7c8c31f082e0d52537ca6f118133561048cd49f1f35bc28c4d7f807235fa7c6c8571f17112448b4f87860a215c4584f819622021a7b0c44f12313c0e18d8319177d3b960438c950e0e2462766c7550eae311a4b5ca7d12d53b2625a8566948b1dfc522876e94372304766862e80ab01545a88e6114361acc5a48e778c9e2332735c91f122a10dc49e4a1b9c0e2d5202acb5914362da45128097012a015402c879d0f662d8442788b1124e1b5430a860d1d91286e5ac8a2516ca39845a886a311ae39ac5aa86b31692179c32788cd0f3a1ecc3dc87bb16c22d145988f4511ca2a1c53d8a1b0c06234425d8e771d921a0c5964e6b944a2d64730861f00aa016435187150caa1b6c36a88cd16ca23fc04a8093012201d4574879d0f661ee43dd8b61168a2cc478189391c962ce4468836f07022cb43408f80944b398430f8b510e56025c04886a30d6e1af45aa8c5f1692179c7c38b591ec21e743d987b916c22d147a58ee516d220a442386db16ba23744818a9514f6286c5128e6b0c053e2603980dd12e2297c4c14f8796a21af4730861f0d6e317c6d54f8586360cda690c6031a421dca7c1c44706d93e06095812d014a03ea7bfc8d90ffe2392753c8d71d4d3df646b88e49ef71e7c3b74da1900e13244728da10c053de653d8a1a9ee70bd43db887a9ee329ec5214f679ece2a5a7adc4211e230c6472a83711ec93a8e46b88071b3e3c444724e61969a1cac04a809100aa01647308f5b1ee2))) (q (q (ReplayFast.packedGroup 6 0x239c15485c313e11fc64108c010f721fc252ecea71b061c9a410cdb5104127d65358a5c904341641f68bad07e6307c1f78b49158a0fc403389f51fe21fc43ce8fc1178a0ddc7728c2111ae1ecc60e8ff30bb22a044598a910b1e1644547882111a2240c24586490dae1d3482d8c16904327d42518fc720b20fb45d68fc1178a0ddc1f78b49158a0fc403389f520ce1fc43ce88210372175c8308fd989f619dc2a04fc793ea128c833905907da2eb47e08bc506ee0fc45848b4918f213ec7fb81c51fd2063c3234ee5a0b20fb45d68fc1178a0ddc4fa9067205e2c245a4886310ca3f1c7728fd8a0b31fc4832902f20ce27d4250905906de41b45848b4919f638bc0c98fd920e313ec323505993ea12746dad0650fe127d683387f11f822f144fa848d092612446da8b0916921ecc60e8933182e31e47fb905893eb41b44998c1720b62d245849067205e33ec187849b036a27d2837c6770c7d41865849060a0db417c3f8506181f23f667ec88d0a0ab0104096504d8b7616e4323502f8fe2417482687f10f3a3f045e28ac5205e0fb45d69055061e122483683771b0e304c63c88211e322dda82ad02f07de2d2456283f100ce41343f8879d20c141363f89055061e0c0c2488c1d209a4154187906d983a1fc43cf8c18a0ab1fc482a905ca0d7050c1e350559f822f143f8879d16922b1481783f109260fbc6da806720a2415482f5069866e26f653d89bca0ab24cc2ec88ad0b1e2344324905518bd40be83387f1158a2c243ce8b490f26086c8175067a0a21fc252cca8514b13fc63f88ff120cb0c3c82f506384821e4a827c161093d3fc63f8904f10521e747f883f116922b141f7806720c3409c82fc7b318393fc63f88ff120bb1ee460050398b561e427f8c7f10f3a20a4827849d074a2d2481c8ff11f86307281cc7f1209e127441483a5122e30845bb836f0f3a2d247f890391e32304a828c7a11831413e3f8879d1f822f145a48ac5209e307418789291266308460b905107e2124c1f78db500ce4174600866911a141764148b49158a176445690470b1e306c46888390c92317c60c905589f61502828c7f10f7230048278c1d1266305c4948c21061e20a43f8879d16122d245629051183620e460c905b20aa22b482e90050436410c1e2505d84da01044fa5055861e415282dc36f074a41665bb90578cda234282ad02f04361e54295826ca0a709f4177505190521fc43ce8b0916922b148288c19078a0a2c81750518f421fc2817c7930f224014817504d8f3a2c245a48ac50f261e44802904d205f13e427a902ea09f1ecc3f8504d8f6a300281ac18d078d292e0cc83c68fe31fc460090351495412e2ed874ea08f204c40a80669fcb0a141e24a4b9f822f147f29047182e292c3f88c0107da127c0e08b77209319bc46650478fe241168158c0092d725ac0395043856a0a42816c6f912313bd62738ef49497292c60e87f1180224cc81650418d560f9c474503f85b20b5c1aa503d885a40de370890694971fc46008a4b206b0e941cf8b77175a19bc6df40b181620f9c19c4a4b8fe230045259034a063057419c4a4b8fe230045259036a05f40c40434ff994ce298c53d8a91149e2a3c467890506a23eba525c80714951b9e373807294973fe48178c2110e6238c49a903911ae3f045e28b091692292c178830310f6299c5318a7b1522293c54788cf119a2414481838106a2192436b8b771f5e306481dc63f0c82140c0748086a0732c245a48ac5105220bc60c87910f26140c280821b042e021c00e86f5037204fc07781a09ff31fc46008ff9206f307c498902ca06340c41e3496780a628c44b34ff98fe230047fc90359c26304a819c8e710f60a9417b4ff9a05e30844718873126a40cc46b8fc1178a2c245a48ac51ff20bc418183090932098c403887b14ca298c5428a9115062a3c63e88cd11ca240c1bb83810c921a8c36b8bad16ee3894096874b018a03a403385cd010d3fe681788e310e624d47e08a4b978a2c2452584931ff140ce7e08b0916922b14414882f105a306460d8c9514960c0c126879b0a0614040438fb7078e0a34818c13f0039292e24d87390e8a07045258640a05f1fc4600892b205b305c815c669119940a646c87fd11cd409e455858b11613c3e2e18f0f1d4d40964038878a0473504511502194f6290c527876f0a1a367a7ddcfbb10f1407e75a8dd11df93fce5a48ac51fe540760df84a0a037235c47350198dd218fa4f8c4a913e1405e33688cc9287250c0044ff19fe212824f8c87b10f20bdc2b989b3099a28c44f847f18fe240561b788cea0271a8c34b501194f227ba807c2cb05920d52806c28b07893f6e1e783c49f9b22fc76049ed94fe27b2410c0411f9a3f6a3f8cfc1178a1fc44108b770cb63f461c088d29f97196c46948218fe2187c7e5882100821fc45628fd11f9b1a0c0e0812d1f9a127a805c0a702c60342804c1df0401401e0208122a00b07841e250039d4e4006786887a9fff07947fdc20504cd208641087f10c3e3f2e7ec88cc9e9f01042a548219f96124458487f10c3e3f047a7882101f53f2e7e587f11ff630744998fd09ff72c247e087f10c3e3ffc5628873126a3fec0208683038204b424d8fcd814a3f327ffc3f309363d3c0c780fa9f971fc430f8fca9ffb216448f4ffb96ee196c4664ff99b6a) (ReplayFast.packedGroup 6 0x2a840434015802a021a009c013010d00460088086803b2c8400e4a85961a007253fcb09003929f6580801c94f72be400e4a79964a007253bcb15003929d6594801c94e72c7400e4a71960a0072537caf5003929b6576801c94bf2c6400e4a3d95e20072518cafd003928a6588801c93bf2ba400e407d80fa007203dc07b003900ee01d801c807300e400e4035806a007203fc07f003900de01b801c80a7277c029400993be00224dac9df136901ce5188072929b28c44a64a0b9462282a4caca3113292616518898492cb297c4b2494f94be253a4a4ca5f1291251e53c8946933329e44cc498194f226024bcca7912f1281e53f8a06935329fc4d4497794fe25da4d3ca7d134d267653e899c92fb29f44be497394f625ca4f4ca8514dd274654289d092e32a444b849d593d2275250aca3d1451230653b88c0936f29d4460497394e223024b8ca6d118125a653988c08be328542f84329936e0ca2039c97300e525964b8807280a725a4029496392c6014a4a7c96500a500264a78008929b25340044949929200224a3c94700113fbe1c08f189d471e7c7514a458eaa2912727c7a31c9d38ee00a8e3a9c73005471c4ee7802a3b9a719c0951c65376646f8dd89f2f0e6c7cb4dcf8f4a373a767c9211d9d38ae4948e2a9c8324c47204e8586de3a127f5c6551c11340601d8d0081bf00bc06f42f9811a0be217dc08d05f506ae04581aa835b022c0d640b9804202e2650c8df19410bde04682f683e3008c0f840dd805e0372108c0310421083e018820e89db00cc27644ef806613ba266c0250999171604785c48b93023c2e445c7811e171a7f4c8d719393f9e46b890499f3236467c4fdf856240227c9c0971f2536e601d8db889af00b426b4e37805a38da2f2c0970bc9142601d85088a0b00ec28245078076141a26dc02d09b5011e01a80468bbf025c2ef45e3812e178a2f0c0970bc1033601480cc819f00a406740d180520342189c09506250c4604a8310862f025418b41c38126070a0e4c0930391010e01a8042808b00d402241c581260712662c03b198903d601b80f481ef00dc07b40f9806e03e2113c039044d03ee01b80fa862b025418a42038056080a0e3c093038d08ae01c822a845300e411444dd805a137226cc02d09b1137e01684de840300ac10041fd805607f20ffc02b03fd07ee01581fa9fbb024c7ee4fb58052402a764c5811d911036016840c99f707d40fc829094d706a41c2846c948705cc36a896180ca104a410c04102551fc62b087f488ab172c2a1420d8fe22c245a48433086a021c410820d08aa0c3c67d87c9207222c222acc1d041a1fc42188bc5086e30845848b49086610d4043841512c2305c53588c5175a0c641bb8fb508aa290a786c5030f3529ae10687f1086e308460f8431178a2c245a48433086a021c20a845d075e29aa4e3c74f0e9207043444961983a08343f88431178a10dc6108b09169210cc21a8087082a258460f8fb5118a2eb418c83771e1a115654a8a7b138e0d5446782050f3a1efc22a8c009e1b10545a48ac51eb2306c60a885b1e193ed65a48ac5105220b460d8c151e1b15843f687f719520f0c361869e92c31fc421b8c21041a10c45e28b09169210cc21a8087082a11741d787b312c24112541cf0d120908361068c1910422a0c7da8c169f8f41444674fb59ae21fc42188bc51f6a0e045d68b7707da07046a44fc1837e12927d8c5610fd92a0e1068c190fe22c245a48433086a2a0c0434ee583761292541c7151dca36ac3348c00949f16ec2d688b093e322ac2d788b2841b306460e8821041a305c4f8836f190927c66358c190fe230744f88c1f190a3ed47f54a4392123d6436b8c1b182a158435b869693e31fc421b8c21105e10c45e288d71ff232147da8381175a2ddc1f681c1100e12944f7c2f110f5083660c8c1d18d61fc42188bc513e21fc421b8c21105e10c45e2841508ba08b45a38ac311ae24147fc8a95152629ec5428a43149e2a0c106450d8a1a21e2410c7f113de24cc41087c916922c2421a8cfb0866021c71f879118be13e47078c0093df30744f78c17075e11743f8841508622f145848b49086610d40438437184220844988c1f14d7258460087b316122d2463e88cd0702192432c8b7718261bc481d4a698ac21a5a4b0c80711ae1ecc1168b471586142c27c87cb1fde241454a8a93152e29ec5428a6b1486271c5418a6911ca25842ba887893df30743d987f1090220842428431178a27bc8224faf8ac2216c3f649ef8e2a1ecc5848b4918fa23341c08c5f1fee2dda4b0c80711ca239c0af887b054a014c4b2896112c6297c53f8a7913b226c44f783e920663ec418c8333201d20863f88c1916122d242198435010e1e844108933182e4114772cc170f9a174c6d5864918be19b427b8b771b6b01042a44d838ac216f2410cc190eaa1e843f88431178a10dc6108415183a20bc4108c01151e305c4988c1f11ae201c4828ff9152a408443c4a8f8f4240aa410cc190fe210c45e2850b104227c660f87a11fcd20863f884371842307441787550f4210c45e28b09169210cc21a80870b2a10545a38ac311c6235c4038935120a3fe443c8fdf0e2a2a5454989ef14f62a1453c8a43150628443b788e50af217121bac37519c5083646b882f0f3e3ebc3aa88071a0a367c10688790ede)) (q (ReplayFast.packedGroup 6 0xaac8a446d992fe264464881ab0db1447e8208b8b16d6453c5778aad165e434c5ca913f12fe447c6488dc90b4a454631a862f014203728a7c6d70db6438c5ca514d884a2e2c20e841520ae2e3c5b5839b11a2450632a9140a2930cf48a480b8a29725544735149813617bc31849d7997e275c64846d98e4e1b642cc85ef01ba18d285ac30d1165275e36f911113ae1aa485a87268fb31f6413c514381d604a289fc80f197d17c600180070be1447e54a8a37132232444eb81ab0e4d38e689b8e39188a2e8c1c491429c7344dc1d7900f227e447c5cc838917322d5456885f3119e234463c879d0f5e1f143e08667187a301c6208b7d1b5a38fc8908d8701d2039471c8853002600da88fc6a71e422a0468e90ed120d02de05b833ca1db43b46fe911f2161451e05781308bd717ac0578604a27f0ebc89b900f227d451652889689ab31b8c6ac51438d4e3c8454389bd15f944fe20e8427084a10a420a88e3075e44fc5cc8b2f15de2e2c5c786a70cbe3c845408a8b1a3a28ec4688dbf06de2dac2ce86db2283434c5ca513f884a17cc8768bcb071223444678c790cce198c3d78b7d180e448461e459d8e4a240c39181a30b3a127c251896b0572263c208814d0355444636f9110a26f43f45dd913711862eb289ec757176d44ee5dc882f176944e65db882d177144de5d99133171144d63e38d86a2671eec6fc51318eb61d644a1512f87360d9c06980eb175e44b636d910ca1fb43f4895d0f91731449e620882d187d17a62f485eb128544760f0828ea17710a485d4d39938a2a4c1ab890701a634e287ed0fd223a237c893511da23a449a6bdc3d11af544a62f38c2ea24f43b45d1512597fe105c5ea512399ca1dc288ec31b1bfa43b432f90b107162dac88e911f120e2a545498dc91bf236ac3ce87b90f662e6c5c88b9f22422e542f3862f13d213843ab8791108e2e72890c0eb1b59447e1c58b6b0cbe1b5c36d8b9501d6190433d8e0f172144761c58b6b0cbe0dbc18d841506ce0d9406980eb01c62e5436d85e70c62288c50a89e915321d546fc890317361e743dc882904461e445c884f51479446e88c82230c8e1bec8834dad8cf636b288cc2230a06441a88bc12f0d35445616682d7047d444e236871d11a142e61ab903f2172037a888c9d70e4535ee05a8a6b1af60ce2887c2830fdd44362f38630a1fb43f4885d0f9174144260c984a0a20f00540088038a20b0ce40a883b68ae31f742b887e2a2070bc44405101807e147287fc8c3184143f646190fb972643e61c48de2a1ef07b43ba494585a6251287ac5b31d9143ce4238790a1e320b465050ef987a20bc62050ed871237f22fec33b117617f43b950eb8bd217ac49f4e6f81d6049a330c6611cdd43a61c688cea1cf42c446750e596ae2c5c66050e38cea43860758640a1bf06ac39450dd9eee25b46c385bb033a1c3a86dc38911a1436617a846aa1af0e2446750d58736434e0758366a1a328144af464da1a2305c3268c06a1a3192c3298c00a19f256c54d50cd9dbe42aa865c4e71e9143262128356a18f27a4862ca931205430e4618c38a18310a42138cc09f032d447c050bf863627a285ec8df187542ee2138f88a17326044b750b793d22a4a85ac1ab129e264a352c6a50996180a859d0b3071a0e1c5c450b3971e0e245d450b1a1620dfc1c48ba4a1632e241bb8b8a95eb0f4457a50af91be2f7a856cc3b18621b6c61150ab863e0d52854c27f0fe5429e3828707002942962d685b70a91428e20b83d308d542861468fb6a13f2e6484ec655172914c629885371159426e53e8c7714f5426684c8b8b07222dba84cc38106fe2daa84bc7ff179d42565cc86691721424e3dd8ba2a123064c0e2508f85ce0bac0f1508d84421e6a845d0470fd9422604285b30fee2bb414750878f8e1e42842c8db11b22f92841c5b70b6612e2840c03b006e190a83fc19d01f141f65b8903b16dd41ee2d685e4a0f316dc284505b91b230d274fc75d1d3d3e9e7d3905aa0ef10742128bc09f4f241c81d8fa6a0cf419c83ac7ff18a541ce41587daa0db06640a35067a0b2314a832cecd20c31ffc3b7505b97ae37345df50598eae1dba822c8070ffe313a81dc425120d40ce2dd886f0e1b020438847098e1a020c384502f80fe01ec38850219116225c3f6500f91b6235c5f5500b833a03da804d0090cd219bc5be5009980e19b45ba4ff989aa150a7fbc4d10a853fce0ce80fa99eb33d461f40478122011a7f8cb25184a196c5be4af98e561aec57c4fdf81e20d9a6cfc8db17bd352e18982bb16530abc3f74b258caa19b45bc4b2194ee19545424b1d8f261e6c29687d4963300a4016861c962b2ecc32a8bae96231a7c5828b0d80c6051a584c03b00721e6a316c62d06b12c163f68aed104d07ee0ef81fa96031f044674afd83da342a57cc68f0d7e2bb40334af586360e0c0f6833695e3158c25c4aed8fda0ad43fb41fb856207ea574c1eb1a092b863cf8d9e803b2b7400e4a8595922a1253fcac514fd29f655e8a7c94f72adc53d4a7995c229e253bcad114ed29d65728a7494e72b645394a71958229c2537cab314dd29b65558a6c94bf2b5452f4a3d955e28f2518cabb146128a65668a28954310c46a54087954e021a4efcaa713bd00d60138034952300ac7ef4047804e011a021c027008501160138044810f) (q (ReplayFast.packedGroup 6 0x384c5ca51bfa2e22e7a8decb952377193c4684e6f838239ba2bbc8df1e4215dc8dcc6af0d5a43024eac9d5151939be1cd8e6ea36f25644db51b58eae25ca8d9c1c10e9946c62f38b92a35f148c25984d8a35b32448988970a35712dc2d88504a3531d343a985ad0bc1469e4818eb5105e311a8cfd0f9173e467c8598c7ca33f43e420d919f173e2e443df804721ce469c5ca918f20922daa8d3cb9f172246963df8e12a33f43e45d08b9f0836467c5ca8677126231f41c58b6b03820f545cb51a38dea1bc488351a19d2236c475a519f91862e4c8cec64f1dd5466e0568606a33333944b45197811e023443f51958126025c730874ea327237c213918d906e2412395d18d0126025c3958752a3230e248c1518f838219e476c518d8126025c3a8518b8eba27a21eac6b70dd21d3205bc31b07aa02da8c4c7fb0edd461e33388d0a30b19e487051838f8a233a8c0c7d50f2145fe178849aa2fb19dc64d517787122c0289bc6ab07b623a22bbc3d91016239a117cd97100e08bc682441ba26e238c8bb8577127245f45d98b89119e37e4466836f21620e4420d8baca2fb1eec5c4517b9c1a0d9a8bcca951db62b828a9c43b22a5455633d90e093af12d42c084d888372db458a89d721c603ac21d843922aa387220cc4190836324a8bbc51321f22e8a8bac755189945a68b481ac8fb30f5c5498d411fa5076e0ed87d8a2e726f419c4809952635044e88f2111ce44bc1db880902a625128b8c3d711be3f4a8b7c0b1128945b66d18f20a2d7368c19c514da1c62f426bdc80d09990e161c28d7aa283179c31750fd93ee13b2876c7ed11ea1a5a866c41d120d42562d585e29623438c5c249798b62159a4bbcb110db345ac34b4513a25615dc87e88e3126a21cc49c845d212a0e241c58b2f15de144c5c986a70cbe3c845408a8b1a3a28ec87690cc8a2742541c4857721fa238c49a893908ba2e5c2f98389155a2cbc1bb838b21620dbc1eb88df0636144c54a8a93137a35044e88f212082239c35486d9225e25e41db46d98be62dac46f84150852109c869909d0db1144e1c4897707162dac5778b2f06ee42c41b7887311be241c20a85131e422a2c51d9141219b237c48384270852444439188cd0e4a25ac4c78a0f035601443dc85c68a27237c48384270852105448185f316d62bbc59786a90d56434c5ca86550db22a1c5458dc91476144c4665095a1fa0f5c46f9095152a2a4c4de8d411a16233c3b588e6a12b43f46f18dfd1726237c8a68d8f120a241c5ca86d711a235e44678649212a1c5c5b590e11eee3c845c58b9b150e1dec8664a6b87a229aa31bc4ef0c6d45ae0cc869ea2d325944c95167844a1e6a8b2d0e116fd458e10f8364a2c3058c05380cca2bf19cc320515d978224bc5e8503186360f54818515b8afa32fa6bdc31b1af5456685988d0a2af2c0460e463584e21fba2bbc6350aee2ec28aac5b7166944be1ec88e705420ed286fc429084e3242574c80f15d1432618f90c88aef18d489b83af201e2ef42bb8bad17662e2489790df16d944be5c487bb21d223344678ba9162a0dbc89790b0a2a710e459a512f93ae438c21c843b0df62cd286fc39120ad2ac60618174946f42c446849d7a1a62c522bdc7af119d15de4eb836f17661a9c5998ab1171242cc858838d0cbe0e445b68577146e2a545498a991ef237246a08a3b119a23a447287af0f8a0f641ed8bb5175644845d786db0bce15ea51bcb6d1766363c4838baf0dae03ac320867b17561f146fc459d8afe177a2bbcb6d0cbe1a9c5998af311c60ebc20a8429084e15dc5408a8b1a3a28ec466859d0f5e1f1436d8bb5175644845d74577884e10a420a8b6d0cbe1a9c5998af3156223a447283d907b6437c51b8a950aed437e32f8dc9225d2cd659a8011002a004c537457b9f3218c4392857b129e264c0bd81aa93af37f45d94577a22225ac4eb898f0aee437a8a4c655185d18d631a8b97071245228a7c6a71829452631a913f9bc62e5a88fcdd1120d18d631a8ba3071218d471ccde3174525fe3aa87a50ee518d631a912a928b1ac44a78a2c8c6b38e418d913707ae0ebc807863521f22e4c5978aad128a25dc4838a95152626f46a089d11e42410447383b7076a1aa4150897992c625e41b78b93166242cc858838b16d625fc4668655172a438c86986ff0df610e400a8011220b004c51e497fa20a02e44bf5105813a25fe3b5833c92ef42c41c5914f16d525165568b2f06360f5c4bb8945120e2a5454989bd1a8227447c283391e420edc1da829d039e02743548967129e26b44c681311d2601c413c494592ee2bbc597831b07ae1b8436f897f150e2a044de89cf1a3a0ce41db83b5120a02744a2497786360f5c4bb4d798cda36fa4bfcf2112fb1c5c4684977a0822a1c54089bd139e441231ace39075e44dc80790f90c6921d65458a3b0e4918d62128b8b082a45341b7838b16d645045c9842517162dac8a7841d171e2bbc59784270852105447183af0db22a1c5408a8b1b92347451d88cd1206167435486ab21a62e54289c5131af216940d586350c5e263c2f7897d01b9144e20e8427084a10a44b2894b1326284c0d5872710ea171c28986350c5e028485d46d997262e2c5b5914f15de2ab4597831b07ae3c8482088e70d52447c4818a95153226f46e48a3b21a62e5436c8977197e) (ReplayFast.packedGroup 6 0x2c48b91c1887e11048ee808693b3254c4ec8ab6a05b11fc3a649d9801a002c00789d914de24544948fe100392766014802b123e245423d84810691254e4a98441238240b4007800d001611044ec8b2123be003c006800b12523a3e775801c93b32b4455984410106003c006805f00161c1c48c8929003a178c74788c71bf22b121f4c94f13b20fa28e0cab7001e003400589530882020c02f837723d22a148e08707123224a400e85e3119e3a3e0168027001e0034005879d0f4e1efc56a8e8f14e147a655b91e912a5488e3818696a05b24ac81651e98882488c8f48918a447187c1bb800f001a002c4958b2111a1486e1bb8c8492a72adc4a9885705c20bac007800d0016486c00e522186de31f290fc37f1601486e013802b18fa0dbc1bf921aa43b0fcc1e24c5b8c92234a56cc879119a14443bf49ef886e24624a9c08710be2b64007800d0016215400e87fb10c6297c3cf805d156e0a4411585b50b7620a462d89ef123220a4007800d0016249453c88d912a60c7c18c8a31156647ae1f683c493df009c007800d001600ac45b8919124a29e48f58c7d11ca0dbc1bf8a89155e3cd44f78264a3d7003c006800b0d461a5c5144c5b810e017c02e85b50b762a9c02d843718b6003c006800b23d5254e3fd879f0eba009c015897312a6299c557887b190a0bc41b78264a4370994557495390561d744a9521985c20c4a81bc8df085240da0abc47102ae11aa90bc9231229485633d8640a427086c908c30305dd483e10c843906d54836215903f1209482e14587eea413002c006800f1451481e6ae86e6a40b10841aa4f2d91be3cb28efd1df12311d966a0876511c9480e2fc89e8a3f31eec8fc52018c7a1d428ffc84722691d9650c89e90eca180a8fec6b3145147ee46b8e54a3f30e240f687570ee228fc524897113820cec2fb88d2a3ef070425151ed804e00ac8f651f58bba152a8f9c19f23e306641e451ef8dee33ca8f6c30f04dd47ae3508a28a3d3003c006800b23bd479e0148027228547962738ef6a3c704b4094818f038d478640887eca12b151c84a854aa3bf1c0c51451dd8e0228a28edc8070039476626584c3196d33664b88a808cc329b432585e71d82336433051d78b661a7a8eac6fd1451474e0c981c6a3a30e4446851cf901e0f844764f2b83de3caa8e6c06300c22092649c4e909d6324a8e5c13d0d3d47262598508a38f0f341598412a3330f1c15983cc9ecb06343a542cf859e074c13b4f0b88420c647b28fe88f6f1edc3ab882d0ede3dcc6b68a649d4715d44a24cb58326070a4f6c447078913362b684cc933746643b7475b91b61c661058be08ae72d54009801114ed143634d86a102e6160c03344c783d232d2254c3e5101e239a18ec75b063a27a2117c8d7100e1d543cf882f045e241478584a90efe29147518a4d1db600942bc8d6d1a82299c68288e7232e21ec0af82a912ce11844d982f7047235c2254c82f11ae08bc481879f0eaa201c26385a30a1a299c5328f711a821dbc47284a90ae627dc2768625119915ce2bc89ed099a17fc466450d91ae20bc11789030b46131c01989051e16062c3cf8755100e465c43c896b1296283c4fd850d0ede339454488e50aea1c642e2450d8b4612a42b984ed0db61712117c82f0f3e1d5446b8807152a2a4c54b8f711db6350479a8d050ede34646cb822f11ca239c8cb887b055207342bc82c902be32fc4b389b113360bdc7f481f0898f20bc3cf875511ae201c2638903152a2a5c7b88f350a1a1dba263c82f0f3e1d5440384c7232e299c7b8876f0a1e2332263c82f0f3e201c2638a6390f2144446644c7806620bc3cf875511ae201c5338a6514c63dc46a08d1d1a0a1dbc68c88e511ce241415484c702be3c2c65f91b89e1720bc3cf880705aa0b2c6cb8f0b10f547163828863123d47064958d64a37f065407a51b98b46062c64851718082151a65dc75d1975451e0098015006d42ee341867d16ed2b360e0812c92ef211c3c9487d9a3e25fa405c6b716a22b347cf48098bb61d4a3ecc0a501991ab618688ae895b230c583429b8d6e204447e40b78836467c87c8b9f05362bbc59783d711be0c6c25687d9120e464c4828d5d105a45c45438a81137a273c1da83b7030a32444c489a9053a0cf405b91468aef193c886429d839e0a7413c44ad97262ab459783d711be0c6c38a84ad120e1b5c8b88a81139e0edc0978d2b172d12b61eb831b10110a6e20e8b8f084a2e2c5cf8977237e240436b841d171e10945c5842708522e7c5778aad165e0f5c46f831b0e2a31f41c58b6b21c22e54371894b172e27ec8e28b930c9e179c2bb8a871ef237244b991c1119a142c3d3829b0bd63ae485d84ad09de18ca14dc5771502273c5448f35150e26f421384291296284c86f898907ae237c18d86ad0d5e46e42e2880b10fa0a8c14d833d228e0ee28e2c1c1173e1acc3a585bf238a239c5448f350f6621e28e2c807173d470e3338dbea37f1924468838b16d61a0c8e04977883a2e3c2128b8b173e237c63e838b16d625dc8b88a811a3a4704481882f17361ecc466864f22422e524bbcb9f18fa0e2c5b5836f083a2e3c2128b8b082a238c46f83af172646fc5408d1d172e1acc5cf8903105e2e6c75a8b9d10522abc5988f9706ce0d940718223044a25dc2b09106a383011c5c8918f0f7e))))) (q (q (q (ReplayFast.packedGroup 6 0x233a8f4c44723ab247c4458918a3170e6c8b5c0eb1b293c4607586791ae53b06223891e9bbb0ba41144ae59a82278a56ec8db11cd2b36114836c957b24a455e4ac98a8629c2560c1b90e952af621e891686831924007800d00162b24590865b06822aaa2e4c99f041d07560ea81cd066d16662cc85c88b8f1ca42cd85c6956f026c65b401f803e19248fa4aa7918e29fa02fc8d92315007e02f801e954b1944760405f80be2af41be8ab6803f007c559800f001a002c46388d1119e2b1432f86630f661eec5688a7115ba47b45574a9f88920f121eec3dd066e0a8c235479984361e62016c8c31279007e00f8ad1005a2b2402f8feb157901763538f20805b017c55e8ab706e23774016405b909224f2016c05f22d62aac00f802d01d2016c013802900b9276602d8029004e19d402ec12523a61902016c01f22d62aac02f8abd156e016c0168029004e003c006800b038e0174572842113b229fc33a88c30c3a049453c86a301a6235c78849d980be2af455b801f15a20dc46fe49538f921e4a02ec00f001a002c8ea805c83030a2c1e640878c7a150a02ec05d003e2adc02f8abd06e22b44007800d0016234432f818080bb017c00f805b038e2adc55e832b00ba003c006800b14f2104c04389530c9231da4a9c05f157a0f7c00f8ad122d62aac55b831906e200a4013812501a60d5c4e28edf1a8226ec4f2833708da31dc46787210ed623b200fc05d00b60cac02f89d90826007c572800b001e00348f48a850de645ac5558a9f12a6021e02f8abd156e0174007800d0016105420b8a31078a021c48f4a9f8cf200a401381b701d204924a9c00b001e00348f48a85003e2b94379805f157a276453c83df22d62aac33c8ab706320dc45538a291ae618fc06980e906ae271476f8d411376279419c846b12a623b454f8915198a359254fc00f001a002c493801d10ee233a4a9c05f157a2adc4a98c76803f017c55e800b001a003c4ec8a7907be45ac55591e9150a19e455b831906e22a9454f8029004e108446b801f06ae034c09281a308da27944f089bd1a3a0ce44828d5d085a026c85c401f91ae0f7c5528a9f003e271476f8d411376279454a8fe923f60cdc904846d120e24146ae82ab0afa0564166817f19812766005800f001a47a454289d90dd228a24ecc05f157a2adc8b58aab13b2002c007800d23d22a1433c83710c7e2b0452f88cf1eea32143ce8a71159a2b72560c4fb1eea2b02914c2e30fdd489e176845899af0a2c66b520987be11aa903c927122939b61b884171cd9021e173808710be0a42900c82d1eb147d655b805f18ee2af28f4d1e9158a193c55b805f157a0dc446851ed805a009c3e691f4a3d345ac555800f001a002c33f91fd163147769038906a2d7017c55e916b1a1a2b128b5cd7915a2003c006800b005a00a451486b30c3a19246df4f4d900e23b2332c6651e992aee8b588e680bf017c014800f001a002c0158abb15660fb41a4836f073e47066f18a3ca07f089c3cd4abb956e003c006800b157640fc51e519f907a25aa897c5b10f3540fe3dd8fe2885b10b41ab8189120d382e1e282e305210d061d28340959b00b401385dd0cee152a55dcab7005a009c007800d001600ac705830f159a2b4455d8a710f9a17741348fc30a8a0bac3c7822a959b382c007800d001639ec334866d14e22aac3e68acc9c170ddc007800d001634e663e801c95770ddc3b6c7b9119d19864db88c112b22704303833b0eda234a080c92f1c15017e55b8661001e00340058abb00be29e44628a6f02020ddc55589d91bfa2b4469c8aaf074a0d0432486831bb62b0269cc00b001a003c53c810115562314537837713b237f456881c1126208b43dd903f11a600b40148027001e003400586490c9e198c0928d39150940fe007800d0016467c5374d3994e217749008542959b0e948f649d98016003c0068181918629fa080c00f001a002c53c800d0016003c4628a6f1186470c562405f9576017c55b866102022acc0c0836f07022aac1a086830c92383c560418191a2233c3248029004e231c56286670f762aac55781c1074a04b2080cae511be109418f8aa5153e007c1eb837711a2040419c89b9137a347465889cf150e3f9c81d8d5d06ae40fc1db912f1e42239c0c4896b0afa054c4af410187ae237c212831f154a2a7c4a98f211c9a2a1c5408edf1a3a273c1ab903b1aba0edc04d81010302189c85c49538c9200b4014800f001a002c35186010c3a29fa1a0c029004e2b3202fc66115ca2aec55b800f001a002c568834114de002c007800d15a228a41eb88e300be3c8435186a714fe2c643248e7a80bf2b4446f8425063e016c007800d00be002c5408d411a3a273c6c7903b076e2a1436b812f0d361b5430683771a710d064718ab7005200ac4638ac50cbe47a456e834106920dbc6fe4341868223343ce87bb23da2aba330c00f001a002c4ec91c10016003400791dd14f2276436b8953156e245c495892915a2007490486fd15923fcc59091e9001e0034005866114fe231c7f08a6ea44b12ac2a746618052009c007800d00161a9c9128493091a0fb4091866114dd4896007800d0016489453783771bf947a68f4800f001a002c9128e7b14dd4896014802b24420d228f4c05d00b610444638ac523bf1ecc6fc51dd92a62764492800f001a) (ReplayFast.packedGroup 6 0x3afc5b08a2516ca235c5968651012a024c68688d1119a2d041b7879d09463f0c20a8f3c9d7f376c5968651119a1e7475f4f159bb62cb43289195071e0e045a08b3912662d8478a88cca32b376c596865111a13c5e41b842b1fcd3c5604a80910f3a1e9c3e08f169ab3371468e8d589d7f23444668f1f0f4e2d626edcb2d0cce376c75f88cc9cbb3cdc7c04ddb969a01dc03a8079232a199c7308b4d012e024c3a586771bb62d1266fc8db07a6239a2cdc59b0b4e21e2512ccdf124624b45124ce38842338a72dc5630d2d337e39586491cba3c5466f8b2d0d062d147788b611022396a78ace5d0e56396c4088f149cbb1cac3248e5ca54f1e6c3c882510fa94a962a68696944b28945b44f37812e024c79b874aa547364c5984f378dd201545a64a2596c21ecc7338a25012e024c03b807500f21d2c02a919516993b461be8ed1071e3cdc5a652a1854e11aa94fc36d04a20d9a94cc7fb14893dae0a283ca96a32d4473086550c9e3daa94ac7ff0ee146563748f80a197201c7284f1d8cb2432a763ca51152e3a9a727c1450d3d323e353865d0992393c3b788b7191d01665a686f3232901560498ec716b20164327865b0caa19645a48b2d16aa2d143958055252a1e743d988cb0f762d8459891fd125a2d045b288d71e8a4a64069929d16723c2c78e529d812a024410e839d04d94a66049809100ee01d403c812b024a0e8c1ce80ad166a2ce418c83df15754a5e45b890293bf231c5a4405980b22d147638b590c3e0254049809100ea4a644ef8b49119a46ec3e2836f1e3e2cc4596826d025a04ac10e9296a53704b40959297814a03ea4efd29900b22d147638b590c3e0254049809100ea4a5c46887c506de3c7c4ef8b3104da2cb400c821d01f604aa94cc79d252f3b1c94a8b5880b33b1c5ac80590f3a4a5202ccec716b2187c04b809100b215242a584b309ba23444efc0950126024403b807500f20dbc78f8b2d025604b405280fb0192277c1118b3504da0e245984ec7a52e193c7638b48a52f187c4668777012e024403c879d0f5a4a4c5a252958c3e0254049809100ee01d403c88cf119a0dbc327865b0cb22d245968b45025a04ac06480bf166a03ec1c3838916822cc43e58e4aa52715248e4854aa523142425b87eca51f24c44998b65045e2d824d1c9a3041d3b1e3d08093012201dc03a8079119e23341b7865516aa1cac7638b61045e196c5b28b2d126204b45a080c9070e2cd2946c431251a058c651528d80c210c41c9834906ca0f141e381e102c207f4120849aa5170f4c5df5289861e22aa943c40719514a163fd87da8c5b22fc3165283977e2fac7b68be4a5030da46ee8366a4ff0a343fa527d87ea0fdc0334cd18fca0afc6688fb6a31b1124430891e85970b2c8c6527b8dfe050434d527990ba21845e6822f17a949de2c8817300cd49d60b08148a4e7177433e8748a4e31f24937c21b0f25138e40684e2a4db13d43cb526b88822462934c92524cf2194932c43f122d498e59c80130022005453d5261925e497e18788b2a227444c4be88e8a2272a344ad9112a47f24146ae817f059a32428fec5dd12661d4a012c02500461dd28ebd1d70d35479e5968013002a004453651c186320dc41aa51a382de0332767c82b176d396648c900b06d9135e29b84d68a1b3b3c72c400b801614328b6c00b2345451e0059146a233002c88c51078016441a88dc00b2235428600590a080fb002c03e502f801640ba845c00b21152be60058af880f7002c03d4037801600da03fc00b00fd00e60058038a103002c840403b801600ea584c00b16113e7e0058f9e9f6f002c7db50478016411a71ec00b1c7935ae0058d6a9a4f002c6934cd38016334a033c00b00cd33360058ccc9953002c65451158b1e136265bc5850acd2c663e5879695a31a040924ac98b021592562c165028d2ace414879a955f0a5c1614aab85620a3a553c16d0389276600584bb0b7e00ec01a86490a2a2b22263c6db0e450d0626584c3098d081e2ee87c70a8907ae10391150f0100ae0f581e7196d00a61cc84311f59009e0058039006e0c6418d8a7b1f0628c200fc43d001f0e641b5400d81e60d9a005c01f001e0034005802b06822acc013839714da199c553402786822acc0158649003e00a4013800f001a002c4638ac50cce193c555914315090d0601589d906de192400f8029004e003c006800b070e0e241c58a7d155e2aac8a1834093b3003c006800b005627643338aab003e19243278a8523ce0e748e049d980561924007800d001629fc58c91fd003e003c006800b15a22c843368aab247e03ac1cd89d89a1745b4685520b90ba482a92ec859122d44064908916807f00fc88085990a31496e42387eca4b3065407b5257910e1d3a92ac7c91b25494e3dd88d4a4a31bfc927c5070c8d481e3769206a49b03ac87086470cf6141a925c0f306d94926117801ca45348a41145247828e1a6a914c2eb24514916306869aa487127c24d88a5126948fe91f801ea48320e47ac523f8cea479a91ec7b311a948ee2ea88a8a4731e7446a523792422462015c02b11a12b562b0884b0fd900ae1b7801f004e00ac6d58ad51d362abc10e8ea104d548d607586790c8548ce2f38632a46347d4132522f8d2e48b62dd87eca457217c380891e82ff05f40bf8906a3eb0b7c18a51ed870e)) (q (ReplayFast.packedGroup 6 0x58c033486790ce021443447b58f6a2d22015c02300550d060118340992700cc64940b7865602da289c8ff0a253c763d68f1c9edf198c7074f0b86e23c2a7b1cad321c93d4e3ab92849e8b237c8664f3f91b644da79ec65b23a13cde2dd90889d531d74754407991b601e2574c7a515d13c8e3d491e49e3f214c9384f15806646e2789c8df20753c1e46f8fa8899b21643cd44ab8732483a150c4ab0999076e15081da9df70b8c88e44bd8b6212f2555c1df15553bbe05491be9ddb151c2d5854a9da301540098011002a297a75fc0550026004400a8a7c9d57387c7424ea581524962742c055002200540098b089cf306741b64db3817e02aa6bfc0551afd35f600991069a232ddc4618b84991f197c46a4c838cbe3822418c83121f92da648384151a6d2d8621290aa96b31a9c7cc4b5586e23bba5a0cec90d2d2ce62e187a910563f3c8f24b31888e0d92596c0eb072e0da2541c0170199277e00c81468dbf236c1eb8aba8a1b1b7c6d940938a0a320a03cc3d711cd01de21091c080eb1d54647405983be07f202bcd7d0a85015603c807700ea143459a8055012601645aa88cd18fa37e402b450d8126277a07fc609015a0d2202ac05516c1025614687ee80ab01545b4809512522d045418093812a024c596805516d21e743d087b30f762d645b08b31253a34444948849167203fc5a0409580aa2da473c879d0f66143404a4e799cf2277e466805916aa197c4ef4e7980aa2da403c807700ea2cd474288ce9ce708541b24e33802e034270bc4171d492d161d186810192415204ac09516c119ae34a83c6812f21244948437122d025602a8b69012e025445888491c65024e02c8b5501262d6416ac66d1b55024e3358b4500aa2da402c8b550cda385c04982d5043a494c5984e1796720e0402c905716a92d9618c8358969b24942284b4989921a9c865466b8f722d342858b4916ca1f5402c8b550cd601545b48c811ad22ce2640c43d1f552d963dc8f1f1e712d263dc805516d22d244948b4d96820e3c79c4b4980aa2da442787b900b22d543358097012a22c43e48b31167b0e4446948eb887a390a16ac36f07220e3c5988b41087a3eb2049c8eb00aa2da40488b6100b22d54336923c8123213c70b405f90863f9c16a8b5c80ab01e403b807500be2cd402c8b551af22cb402a88cd1bf2233c02bc6490caa2d2479f8b4c80ab017c02a8b4100ae1e743dd8b31074a0244755405f93be23145b2805916aa197c3538eeb16c2017c5498d41119a36ac7be879d1e8a2d6202fc05916aa197c4628b6500aa2d0404a809300be0fb473c805916aa235c7758b61082a3f9c6c78e7280bf01644628b6516aa197c59e8b3900be20a47538b4d1902233202fc8cd1b56017c5ac4b3d80b22d5459e865f1dd62d846508dd91ce720a45a68e0f1b562d1489a8b5886eb0c641ba4e6980320332730cf051209397e3538f7c9cbb03dc9404ddb8db6179c353862f20463df202fc79d0f764a8a02ac05f15061e746408b4d0f761e843d9805516622d645b08f631b250246048820099031e743dd87a10f722cc45ac8c8116892d763aa878096a3088c10181e2950701645aa88cf119a192432a8ed094ab192c8964a2583ba07f21bcc37908421d543d282090f02295452889cd152e3d4c9024941905a2a0c7b9472b927222ba048c095012209bc0ee826c8ca309bc13681dd040103fe1be80fe897b12dc28340ff80b22d5446788d10f421ee432a8b59168a44d45a6405f967201645aa809701220df446788d10f3a1e843dc86490caa2d645a2854909f62d3202cc09301fe025c02c8b4900be2d1433e874b097a024403a80790ca22da479b87130e563bb47838b4116724a3c8c78b59165a23ae7398f1e8e5701645a4805f168a19f407f8093012e1d2c328807900ea2da479b87130e5613ec7b7472b80b22d2402f8b450cfa025c0488de10a91194604980ff012e01645a4805f168a19f44a0874a80bf19445b4805f0e5612f2328c65100b22d244758b4d1dda1db2510c3df06320ce2475c65100b22d2402a86590cfe3c8a395c927234a2d8202fc05916922d34338805e8ca312f407f807700ea01e45a0892b16d219443248e5c8ca312f45a089331de22d8225ec05916921cac324867d0ca103fe02c8efb1691016602c80ff097a1a0c328ce0f1689168648381870c61016602c8b6900ee01d403c864916a23972262c6af11d112f602c8b6900ee01d403c80551cc23972194c37d06b507663e088cc80b3076402c892b1682249c5b080ff119a1e743d387c116b22cc463b929d16710766324864f00bf025c0498b4d1cc21bcc3a5405981fe1cac3418b4500b23ccc5b040598e561924750805901fe1cac3418b450bce19245128b65012e025404988b311621fe4414884f10923c4c5ac8b5d09ce1eb446c8f490efe1b5c5268a530e9e28646a08a5900be285435186030fba1f6c31988d30c0a23ac26284bd03b20ec42d0854f01363a141a78a0b065103fe07f8b691e2a2cb46ed86511a1a288446840ff9d7e376c04b80931e2a397c3a786d70e56179c5968651152a3de46e486310c5e13842f38b2d0ca2187c2f9809701221a2446888cd01fe1e7473486069cbf28945b288d71bb63c545968651012a024c3518ebf1526350468688d11cbe23a275fc5f31e2a1cac6ed861f0d12) (ReplayFast.packedGroup 6 0x1d544038cdf150e3dc46ad876f03ca12ec2a184e10b7216c477b8783176e081457692309d9f350452c8ecf1aa14c269848ba49d9f2ed45dc86a317621a5c653854d176e3b3c46c87fd0eba1f6a984d319122a4be45dc931d176a4c2448a892b088210fc59a9313119a1e743df879109f22eaa98ec7a7190a2334631892b087e4c4a98cd2f917720bb4487931908822cd42d78863176a31cc4669313190a23341c0864916da4c6e0e08750a6334be498bcbb92613318c63e52f9a5f20bb44278855121e2ed459a84410322113c5d48ba518c64c245d98c77119e19243d687510bba2eaa984c7152626234297ccbbb122a249c49492f926264c242278ba5262b318c468530997762454493892925f24c2459a5313976619243368b150cd219045b6863f175603a427b8b34a5f32ea420a844d08922e945d38c63063e4be44e2835711a2034c324864116294be61e988db1a8227446a883b70d4604bc97c5309922a24a45d4892717664c249898ba5262a4c5c5d5866918ed4c5e27b8b1518ed4c563ce879126214c4e98793118f422ed2987c79d0f22364c27c8b890f8a2eaa984c91512522ea44939309174a4c2e46788cd071e192458a90e116d94c2648a892925a7318c467519b90aa24527cfc79d0f424b645da4dc18f9a22ca44ac0410a851226220843f166900ae244802b176a0a6c1b78dc100aa1e844618bad1ad623dc0df88d30c92198c8fe8baa85370154244829b00562ed43d088950dae3e7c47e87f9102235ac5db81bf1072129424f830f114210545c487531216192454a8f711db634145ae823111a53e7e02a8f9f0e6235be18684a4853723745db829b17612256244889500aa35ac47b81bf0e9e228425248959b82122602a802b176a1e844618bad11f623e469385db091207040dc8479091e122c5b688af0cce22546b78ba506ca3f3c2da92d29adf230c5d686670f423f4244ac5bb1f9e0d947e88ba48913015469385db11f223ec0158bb50f421d3c3a98649091222bc2dd8e7d0946466c1768b348913015469385db11f61d4c324874f11f22ed43d08307061e122498392ef166a16ec2d993050b2614dc3e9402b80aa00ac4298851166a06e46b7830d061e222444a8f9f171223f43a787530f7612249778649260f42c44694d6f8056214c4288b350372466c6b78bab0f8e177445988f911ee12840cf874ea33701540dc84a5094623ec693819f209535be3dc88c3175a198c73e402b80aa230c5d68d6f0f3a1f1c5d58663005623e46b5889b037e39f4252402b80aa230c5d68d6f0f8e2eac33184c9260e4c243e480470f3a22bc47e830707e611dc693848f09122e9c2b5874f0ea6237c0158959142a4c2c9868baf0d12179c8cd8122a61b1bc437a8b34a6171b5c069863b221a2eba015c6d7174e13243318b8916662bcc52388d321620e44977836706ca088c5b68b3501a618ec0718f37175e01fc5db85e70c62129c3ab8a23136e341c50c832700563ae40ae8606a613015447b86ad1f3d4c1e02a88990bb6349c6e0c8fd0d6e2ec26b7c05511862eb43c884e1260a1fe447c8d6b11ee06fc6e08811175e2edc3278757260e16fc2ee8bab09921ee46b78e70a60f22c43a7830f25b22e2424f87bb1cf9370602a93051ad606fc47b88f90ff21e4427088c3175a38fc89a85011756198c26487b91b822edc3ab876f148e280c28b88d30b7e0dbc3a792d9093d4c1602a88ab11520c342ed8f9f1a4e23f26e0c05510221fb4454857f0aca349c6e0530381de01ea980c19b01554bfe0db8750a5fb015412f8042a5f71a8c97cc69b176116762d4859ca5ef109418f835ca5eb038403d4f0191ae3c02979c85d10c221345da8bbd25e308bc5dc52ef833a067c1b352ed855e0c42975c2191c854ba61178bb4a5cf1c045d8487590ea3dfa6b7cd6f0a2d4b967968dd119bd4b8e10b826aa5c303bc0a080aaa5bf08943c952dd91b23bfc7bf52db8e921d342e881911669376e3258ddaa5b3067c3c9879125af16dc6bf52d59b262e92969c697176148460ee921104054b463c88bb4948b139c41c8a4499a301542b1855b027a05140338cd100f94b3e3758bb0a59b337c6e88f44a59720e41bc52c98442078a963cf7d1efe201c5db8847177141863ab9060a58b1a845d852c3974e0c7c5d252c18b06159a95fc5e719b2239295ec1ed17194aee0cd8450a5731a8434b8167028d4ade2a084b70a114ad603086d4a567201c5f352b18152051a957c0551232419448a52ad80aa00448a34f7b8eaa3dea767cbb91d9e2ed28a7d14f18614aae292852b0b254aa695186a10d2e059c2c486d4a54716a42bf85e2a53b1034350869702ce163436a528f81d21902942c21906c94a060e381c902d20104094527180aa0a2c7db5259850a48f60b7841281b7179c3258a1b118213ac27489cd01b5483e22691b8a3cb1c148dfc85f122946e64308916a32b0bb443551378e0a44b627b863ea23b1a8461c510780aa004c00a801114f143f628490e58a8e15242c384dca19b1fe43f69044a1130b7c13650658336331281dc04104dd408e020826c9f9f0bac6be4fa981e619026bec0551af93dce02a8707214e004c0089263007200dc1b64ce3a29e239203ac7a300e91ede3fd87b6816f23fc05b45138656144a1bdc37b19c53cae3eb90649693200c795486980aa))) (q (q (ReplayFast.packedGroup 6 0x15922afc01b0abe0a42958c0550ab6019c35c81370d3534563e58d14a2a703c41b64a2d803203da370c865123d18be0ca92b089c71ff45db44c78eae3a4c3ff8f7f107e1dc4271815f0552253c65f8a2d19221b843584489827a0f2a12ec2850fdd00ae015864904ba233c3ce848916da19b432d866f22a62ecc5d78bab25b60bb46c39310891300ac12e88cf0c9212242638bab0cd21efc3d687c50cb22ecc5dc8bb517122ebc78f92da898f1224015825d119e1e74324862f098e4c4296dcb35261a066c32044c780aa361c64d8dad05da067c263462f891200ac12e88cf0f3a19245d78b150c9e2eb463e8de30f422ee45c48bb50bba010478f854b166a186c0cd819102491226015825d119e1e743248489175618bc8968b150ba2378c3d08b89176a010427c85488c5f00ac12e88cf09122eac3ce86490b76429496c8041176a1ebc5c444898f3a1efc3d6865917722ed471f8bae84bb122412e8083010a454c5b6862f08b24ba402a825d01060214244862f08b242cc8a98b6d06de19245de8df100822ebc58a864f0ba22eb44618bbb25f24b6c27c8bb5045e2ee43e6854b0c3613540968129037a0d8c033830b04d94b6e46184890a92150c3e68615126e4b6a97cc8c30dae16ec2db85b3214a150c7fc87cd09762c145dc92cfa3422eda317c25d22a62db4042808306de19242448bbd259e42c496292f91756010427b863f261a42945d987cd0f96197c5dc862f17694be68a98b6d0c9219a43318bb3175a070437888c30c7e2eec28185ab176a1d44117893317714b3e12e915316da4b3c974cbab0cd2198c32c8bb3175a2ebc37890e2a59f09748a98b6d0c9237c45d78b150c9e07042e88bad259e1d2c3598bb09be303ac6f851538c9219b432d866f17662ebc5d58dcb8de244b212ecdcb06de192412e819f03360644320812b175e19645d5804121663e5c858425d86de12245de8b351afe0b7c12e843906d242cc0758baf0cb2193c5d58bad00824b54461826d17722eec3e592e884bb0b7c17282ed06de19242448bbd082a2e948588c6308662e9c46f91531e3e2ed496a8bab0cd2198c5d98bad1266070446184a517760f3c97c825d04ce4c3c3a687530dae226448387ef15262edc6a08e92a61f01541e786a30d92393466692fb90722eda12ec05504ba0af4944820124ee104400d80c7222a187297cc265025a0af40638410a5ab1f3481152c58c922ebc58a865903822eac918c0412535454e1b78bb922a64b545d592c524614b5618f88df11960dbc3e58041176a09944178755045e07946508bbb152a230c7b88973175a4b1e2fa8772a58b01545dc88df18c6232c1b78649175619a43318bb3175a070446187cf1776201c3cd8501258a42040f181f304ba04ac096863d018e1864033874b0afe16fc2c587ed1ece20b45db52c5817e039409351538f2609b45da80411756198c317cbad118608bc5dd402b919a00ac76744c781ca451a015c0550c5e0bb40158baf119a1e7446884c7198a2cd42dd8e3f0b6a191c31f8bb50f5a2eac33d8b6d071e0e045d48ba5086203c495c8bb0898f067c0cd864122a62db433d84c6a2a70e3c1c08ba908762e92317c62f25cd372e5b6838f07022ea48a98ba48c5f00ac5d788cd0f3a361c263c7b917550d3e1c08ba48057233446884c71b561ecc2448bbd082a20a45da834f176600ac5dd8fe7152635041768bb910a22cd40cf819117761ee496388c917561a8c33e85dd0e9500ae1768489177a1ecc3dc8bb91756214449685dd166a00ac0cf819117523cbc1c7868316d90d3e414879d09122ef420a86db12122a546e48dcb1776230c5d685e714aa1ecc3dd862f17722e2427088470f2e2edc10e88dd0eae2e941a789729b9712245de841510521b6c4848a931a820bb43d992c717721a8c4288bb1166a2a660cf81970d35131e46888cd1d9e131c5d992e70c3e1e7496c87930f222a644998dcb21620c3c4588fc30b5614146bf84b7032e4b126e5c79d0f2610ec9878d7e9533318c96a90b2898f131c3fc8489177a2334767879d082a1b6c6d58bb525b21e4c3c884e115322eec4618811175a2edc2f388dd1b952a662448bbd082a235c6c78a931a823df43dc86a317622eac34d84f9032e35fa263c8cd11a23b3c3ce92f9263a2ecc97385bf25b21e4c3c882e90b562cd4263843b1b2642ca263c19709122ef436d8ba518c610d45d38f13153228ec97d84c6a63b1e742ee8bab0f5a1f145da8b891b262e94631931992664a2297cc8d1119a1e7445488ad090a318c8598ba51b264b9e6d58bb49d9f1ecc5dc44899d9e4b9c2444f9f80820992244d309174a122463188cf1d9e244c7cf4ecfa5f22ed43d08ecf26122e9424492d29d9f4be45da8ecf19e62ee44618bad263224544918ee317654c6676792f9176a230c5d685b91b561924327863f175d4c4e1be8c84a5f33b3c97c8ba9124a110421f891510c62cd297ccecf1e962ee43d992f926122e94985c37d119d4c26227844d16694be67678f4b1772218c48a89231766230c8ef8bac9d9f4c24227843d089a2cd47678863261e2ea446688cf0c9242cc1c78d9316da1f2c8708bab246319645d74ecfa61210f45d4844d089e2cd42238ba725f22ee45dd8bb518e63b3c5268c85261623341b790b3071e19245b690e1175e19645d585d10082) (ReplayFast.packedGroup 6 0xffc2ed88090ea249dc37a86f1276e0c1c25193b9115d4ede00993b6901324cc404540d8b0e16343a9540b8606502621c84a2a80f0c3c3e4826ca80b334c20286c30d6e2a842188143093a12841cd81c4a807475c764869ea803212c42692aca7ff133c2a293fd8afe12e2971c1f525c538862ee8e20a7f70c9c4b853f983f20d229fbc63f0c82140c9f9c0e925594f464638bc4a1b30e3486c538789f64e1a9bac40d0a89429e07183ac9ee74dd438290a7122224347b9939d844a0db49e8863d21194ce6008822522a5429e9ba87050e0e429c0788011089a4ce2853d3750e0a1c1c8538917089a3a12853d3750dfa1c1c43290a7273a28a29bad3f726ea245442793f2a7ef005c9d993f7089a113c9cf53f7a766247c3c79152a6eb4dd448f93d51f4a4f5c3235375889a113c487939d273e3a1403f937527eb0d8c3cd53f39b16389c48c891527ca42cc226844f27aa33149ce80110c8a28f400e86490f8223529f8c3d700f227564ea83b6a7df03ac33c86451aca24542278cc4a2cb19243369164a7db03ac1cd836aa203215c88053eb8ce644b29f4c04504c94f9e10c836ca7cb11342278014a7c708641b553e1873a4f6a9efc7cb26914f761818264a7a74ecc38393d2a6eb005427e9374a693218c9a453db889e4f66073836a92a7213c4a953d78a0200ea9eac0f326fd4f4e9d9870500214f46925836d22a64dfc9e28036a79f199c3318b74a497113c92553cd87be11b29dcd3b527714f2e7e78796a7931e6c428885300254f1e079843b06d94eb6281843b08724eb29e2c5010f354f0e1cc8d3ea78310c41e353bf843a0e643e493bda0ca3eaa9ddc2df115d4ee60cf85bb05da4ede008801514e94ed62dd819f05da004a9d9c0f10c8d4ec621d8d7f072610e49568368a75f140c9d6c013273d4eae42e885b25594ea6428885325594e9e38380f30f1e191a9d2c84f1252246a9d1c56326194e861ca8fac85eb0bd47de539f8a02140c008803aa73b088c00988631e194e6e0b581c2a7330054008801315094e5e42a8fcea72b15442de858709714e4e49e8918a22f35441db86a3222d4e4642b8855228d166628c85990a390c56136826b056e0c529c7c39525094e366078e9318154e2e3c982251d554e2615b8312a70f1f2c3ca53858b5614129c1c225270311341b2537f90c62194956537d927a24529bdc0470d0a04a29bcc04702554dde2e885bd081a150a9bad0a70c8d1d16094812302c2071c3a28914a5631bbc9585373909a4dc618288aca6df0e940e081269c031e84700519f8bce286a793c2dd06253c7641f919e88cf0e6c6ca446390721d7478e445f8caa235c353846311d246ec36d845f08ce3c9c6c744638d4e235c36d8a811516347451d91bb1b1e118c392536d8d062cb407590d31f2e37a46bf523f810a020c03381490ac2482418b881f0585482645288970585456e20083ff00cd1df634d8697027a156c03341d591ae10843be875f03a90a9e1ef88d713ca2a1c54a920908da3fa472a82a7247e05648ad4fe587f63f929b5d36b16e60df45b7536b871e0e045e0536997020e3c5fc4cb58ea632d43a44ab791c22f7a0eac3df06e20c644828a9515262a6c4de8edf1a82256c1aa83571caa32741ee833903aa05742be8ab6a6cf0acc1494f4790723d1c74f4d4f95ea1d546a74e599cb20d929b2c28900254d8e4328916a6c3228c3a6535f87e20fbc033535d87fa0fec0334e838eae3a4c3ff8e82a6b71eec5ca4e5987363fc44958e58a6b310c41b252a1972a0e345f842ad855a4a829abc3c325d14d56425884d00214d4e3f687f505ce212c88253518f421eec5cd52878f762e8202ac055250d49de02a927680170154005516d80aa45b28a3c055228d446602a9118a237015488d50a180aa4282845c0552115004e02a801280230154008401580aa0052853c055214d3ede02a8fb6a08f01548234e3b80aa38ea71ec0551c7935ae02a8d6a9a4f01546934cd380aa334a680c0551a01010e02a8042808b01540224cc580aa3312033c05500cd333602a8ccc99530154654534f8c92198c62e866718062de402081c1074a4a6a9a6c055078a0f1c142813d00cd4d2e3e38851269313e43ca534780aa35f40088015002600ec3ca5345909e02443c884f91afd4d0e3aa87a10edd3b561ce8ed4a683015435f86bb00cd4cfe1b2811306d94a563ab9294a67b0af4100533b873a434a99cc9171f9e0db299bcc5708422fea99ac74d0ea216242f0527d80aa49f2999c173081d4cc616082bf06912b965728cdea65f1a9c7bf532d80aa32a43f7532b8c7e191c33d80f4a4af221492b510580aa0054882506580aa0da43cb90650f254ca63248a4b90e6269663088cc88c316d41f5c6a11a361a5c19dc1670c5d0a965e68bcb1dc62f4211fc0a501e907ae22483c505ce247a0c3c19f1495056e1b982090f4a1d540f68773147e29246848cb1134a27045ae878306aa0d640f5823f066e0cec2d28187054a11840ad896b07d54c9e1758226a64b006400b84dd00ca0802731c0550d8a1b2403346538ca6398a991c6bb0d3d4c8621089089da722e445b86db1da54c7e61d931d91ae30e2987cc5511ae315a986c7f50fda0b9c14752f980aa004c008801514614ba6172828ea52f294454b8a53142a20bc32986db252e398a96dc5b1096e)) (q (ReplayFast.packedGroup 6 0x3f845ea54df9d9a536462288cd0cda2e1aa6ec1bf00cd5356040801b002e136403194d4a9b73b34a6b94d99b5e241aa6bcc111c2630baa38c2ed28e2148c8465471a47e3b2400d947109b153560a39402a9a7241c54a8f71289a534662891a118a9533e3e488c704055336a58923f28fe020400d80170f3a3b24a018697028e526c0b086ed0dfa018c07d84d90a6e14e4092946aa9970ba4a64c28703c552be224844b00253326a57923f003612ec26e840d09b6018c03285370a72148c34b819f276a004c8468cc8a97752ac76694bb298f241ca49ca951ee2524aa60d04518a21fec62a4cc9833e004c22182df089210cc1438d7f002e1e7466488c501a2078c101825b0f9a530407d94c58252530e9b588cea9831ba434f893b077e23f2664d27f1d9a10543ce94ab1992233c1b7826503ca529aa5fcbff18ae32b45ea4cc9882a49fca558cc9294552f66298757294d52ee5d18c59189a314c62b8bd520ce082451f8d091975348e62c8c2120ea348aa55d42d295552e67668773119a28fc68e8d09292e241ca5b8e770c4a306c7548c18a96f2e5470c8bf0a96b403c46f8be8a967241c4829297105e5142a58c2ed05ca1fbaa57c01b09ba1034a38c06328e152b680794aba8ee3162a54c933115d529e36b8773119a28fc68e8907294b504c61054a39d9a1b5c3ce8773147e34744839497974638645ff5471a8e252460cf81970d3151c600b9470a8ff113c2268012a47f48fca3f9491292e14dc29185330106021422d8457002e1e748eb814729360584463802b294a1bec37594a2a94b005c31f874b294751d4a5082150732415407b8368a943144ca4fd0f917192d463e58b50a93b08bc5f3549b82c6051aa4bc083247e006c00b84d900c6051c8eb5491a8fe48fc0428083002e1e743808ca70d2e475c2a985b10b6a16a40a3806102c6058446194910a6e14e431f874b118e2454a4b949b127a1f44240905528d5524ea4e949318a95276822876ea9370a4c3ce87cd1252080c22881e306c651b2a4cc31b1b75525e00b879d1d62525607d946ca9273a44628549180361362a47c749090e1d2a0b4c129025605a4068548d987a2f8c5fb8bb514d62dfa1c2cbe717f62ee462083851705522e60e85e71855522660d875d1831521e21e937ca90b2f742f38bdaa90714dc291863ea90331646288f47189551fe91f8083081a005c00d84dd00c651c60a3869e8d3b1c0434e5445881a1a7aa14c7731e562edc0f68b9ca47f50a43ce923f0df61baca2294698f9a513aa22d44523ae48fc3ce942928e21bec37585ad0b7604f41e19469086251f646390e6a8f704a4a35547791ae2374628447d890211f445754699186021400d879d28ca019426c8539118e186ca34523fa85251148eb83bf118651c409e83c30036005c3ce86970aa616c42da85a909b2019c29b85390f9a51dc3a48933247e07dca3cd0b3119d51de033801b09b2230c31f88c70c3651a421890e6a8d3021404184591272071c45782b703c60d8c5688ff128d151d68a488cca8e3475c09e808300361e743808ca50aa616c42d484d90a6e14e431f947128e7249c3a45471802e111c07d801b09b210dc0e3946f8c3651b6568946b9fe22332a34d0b311a9519e7b88772a8cb0c4439554639bf23062a30cba321f22ef2791cc0f1e463152a2fcf710edd056e5918b6318962e845e98bbb0632056aa2ecc59185a1b6c6215451987a1b6c613529798ae30ac36d8c409e4731646168c511886312c94b8f22a87f23747a3542d91ae23646295429a85a006c8eb94510aa61a542d484d90a6e50fc3a4874b090e50a2a1fd1d707860efca2885b10d2a006c2a984d9027a019c29b863f0a7216d4a2e87cb287d442e8858bbaa87f3a847f8943f010a020c16181e3062e11f42418223253551665cf90f917715146a2291d7077e230c09e83c3285a021425d927f0d2e1b5c37d86eb28a214dc29c84d500ce50eca28945928bb1f440f982c3049a078aa2cd0450dae10543ce87cb119a3fc4a2c81e52292235c483945b952a3dc43ba5149a2923112a2cc01703c60b0c111831708fa120c7f9812aa8af315c627930f0eae515648394539b621dbaa28c79d289631a4775544f98d22332a26d0450ee9512e6158e07188151162069444a89308bc61e54479dd63152a22c79d28871a5ca20c6fb0dd6330aa1fc1dd0f3550f63ce8cc2a877315462c91a118a150e66108c1b23423072a1acc2b1d2230a2a16c01b0e0250d4a165437881a1a5aa1ac6970aa6509aa19cf25175550c61c3857aa85b50b41df91d6a85b50b438086970b6a2452a17c6a717e950b63808437088e020c00d8017127a1a5c2a985b10b52103426c91d70cfa18fc463861b0a720f0c09e874b01f6019c0e18129074e098412d82c2a857315465e8bfca62f4c5c5d254298aa6006c49b942791861372a12c36f06ee0da49314ea39efa3a8c43c542380ce156c84554218fde204c823941fa4fa1222a0ec2e908b1506e0ca80a901f5145e27385e70a2e280c4db541980c601942085417918e2ef2a0ac9332635504e32f864f188a1ba461754118ffa2364415875d0f4e1dfc3ee8a59149935d61c58d74a81f24cc0e086790742503c2528d49060e0c34a08874d0ea238842ed804700ce05c409654118dea1bc49db540f874219e40e0893322b6) (q (ReplayFast.packedGroup 6 0x2f945ee8be117ce1b6c8d0552f883653d2a95c43915321e747339516a5f74bec5da551d9532009ca95845b05da2d04a8e82df0e5624cc45785330b0e136400c87370f3a54ba522c7ff148954c65ea8377177954be54c845b05be500c0a381652a5b4054252552baa3a1cac01394ef1532332420a84bb0f3a10e4a9586d70dd64edc00a801128ab441c53987570ffe5152a95c0750e56547449992732a47275c34b551d80ea54743ce88cf29de1054463802b28063c0c1bb812f177e2f3c5e987ff27e15476395802700ea2a6466484392a3a1844a9155298c9210e437d86752762549e59a95259b7e479aa91d5210f3a51d44668c690f9a231ca508b14aa431bec00a80112101547e37d939f255a190aa8eca990f3a5474a3a88c700561a5ca5087cd13ad547621c86112a2f190431f92ad25a703c427e803a8e57009c03a8a991992105422b845305da0ba45a086d70e56545c37480852a3653bc25d879d28761e6c76688c725a5546e2919510aa2f021438895170f9e546629184d11a2603c403e55178f36148c31e8ea10faa0da41ce9008aa2740541b4472b80ea2a64013845705da0b7c5a080850e561ba417495130f3a233c463802b28f20e1c3e68bf117da54567928bf6aa271f1ca88879a8e571d143954b41810a2d02a88c4b30a09543e05480f6aa1b106c6ddcb8d21f22e9a1afcc511072312a013d4ef00ea332420a84bb0f3a500c097819706be1c0448989110dda1d14a86801500224be48838a730ffe1d5c3b78a3f139e231c01580271b75543620a82df089a10fc457950ca9cf41146278be717f6539c94a550d825e231ca7793171e0631c4a7a942b208a4fc2a7acc7d17cd1d1629985870bbd0d7e03a9403032e53dc664879d0d2e3b242c085b5096a16a404285b109b201fc14b85370a7202a409d863f00ce231c48a950b06be11444958481090e04b4a35435f832e53dc21e94870e96070c3a2835f29e9542e45287cd125207fc20582c2aa0f1bec661543783fe0b0a329cd1d1b8a241c45b820b11ba302c6238653185111f66178c4d1e4a304203ac07508fa3324a1b55058022007232ec65d184950dea82840d292212ec3ce95072a161e74a1b9441002a004493184db119e1f341bf9104aa0f5414206949109761e7421895072a171a5c36b94412a134edc00a801114e6468400e55078f3a50dca20801500223afc26d87cd119e0e348825505881a524491f879d194a005400892ad14fe346c73b939880eb11f42068cc9082a0bb4174843308920b9416f84430d3e1a5c0a283bf027a01f403a88c500563784638cc6318e1528e61094139bf2311203ad4cf247e12ec3ce8075099e019c16181e5294652ac36b9412a94752ac3e387cd294501d636b879d29f601d4a5594fd287101d6a5586d70dd21e6c03a54fb8f3a22bc49c86e9119e53e45f7837d178953e646694439cee198c601447d88fa510aa22c79d28721054a7f94fca8871034a48879d288a510c58654f18d3e2c3600a8011161a137223ed4cf247e1034664808501020bb417482df0d3e1a5ca6885370a7211f4a7c94fb08725404a8294f10e21541649888fd08f21d4aa78c79b0fa253c446288fd267a11d413254f18902121ca785501925e22baa7dc081081a332434f847d0d2e53e422994ff29a214dc36b82df05da0214a67923f082a12ec3ce94fb28725404a7ed503120e2a547b894fcaa0739dc61755018dd224ec32188fd02ca18baa7fd4ff11be23745f254ff97d6238462954fd9cee50d2a7dd4f7082a1e7445787c70f9a24b476687110c860d84317806102ca07f41a4802b08362fac5f292bd11ba529aa7cc081087e2444a79c8fd118a10240b289df09b911f6206869f0d2e11f4a7994ef0dae0ba4176923f082a12ec3ce9413a82650e2a70d4e11779531e24094c6a9ef029ca4d54138dae50ec822879b1d9a515462b94131dd553d61ce879b0fa153ce37686fd287953be8428be911c2314223ec08129a214e429b82df05d20bb404294cf247e22bc48894ef087252a423e84870e2253c632194eb815253ac77754ef8f3a244422989390dd21ce4467836f06d253b605480f729d7526c09654c788fe1d4a03acecd298e01d28c4cc5123123152a74d04511cd539e4aa8cde80eb30846088c59189a41d403a8c44a9cb307c6fc8c42a9c7307c73b8c2ca9bf302c3318c1aa9ab419c62c54d397d22eec5fe8af51741534626d84df00322c32a67c5330b0e137aa5dc587115d51c60318065081d48fe29184b309b5332691f8a99002652c466452d3a08a515464fcbbd18ae2ffc8338955193d43360fb82c2999351c46649403077e230c91f8ec90d2e1b5c09e8a990026110c224843305be0b94176801b082a12ec3ce90cd118e4b4ca5d87cf09aa019c0f982c2a5a71e7496994cd8f3a52b63e69478a5a713642c388af12721ba446692d318cd4336a38923f19922a6400984430f3a43343e5947ca19b51c491f8cc91532004ca65844911863b2434b86d7088610cc176801b082a12ec26c8065299e0794a55879d297e534448390cd28b551c691f8a9928e2004a31cc6390a0951c6a588cc901020ba417294d50a6e078c0f28017247e3b2495c9471299a105425d879d2806051ca4d816100c2230c463802b04061f3412d9055295a1b5ca6f86e901ee0da4a6994e198ae) (ReplayFast.packedGroup 6 0xf0c1df8067197252ac31f888f03ca52e4a0a8ecd28ce233454a95432abd223e90482c32776223cac0c5bd002955fe1c29569096a12cca67957d004e163426f85390a6e12ec0cf911f296232344258014a23f067c3ce94ab2882447c00a557d8892112c00a870110aa16f2ab4c0270c2a55a2abdcdb30069257662b895d18b155e63e684d8aaef30a436d8c3eaaeb3ddc4b686fb2559388e0cf8e22aae755c422c819b033e1912ab8c4450c7e1bec0099520aadf1bf4ab58cc5122955b66168bbb17a60dd45c24d838e02217c6c1556b8dfa18faab4ce37004d559e0cd92acaa2f556473b9517185d135e30584d68af70dfc2bd545f8032158ca2f55658d72019aab1c19f0df635fc00a82ed0f35558660f85e71859557e60d8c2124823062a6cc08329b15576176891488ff11fc2408750aab7078c03e555997b6308405b8bacaa87199c3278b78a63724ac98d54c78b7600521c2c385004e531c3479543033e185471b801b1e6e0052a63c0270c2a531aaabcc432aab381c61647f185061fc400955538336065c055807aaaa30f5c1e98ba8aa9f312c2bd8ba0870b009c30a8384aa9707e48ad8348a7770bb49dd5549962a2332aa2c21d0f355366042845aa97b0054a22c013002252ca8d3cc430caa30b2664d4c11991388e04181971d921a821c2c0270b1a12ec206923f299e38dc26f80190a6e14e45928e230d421e74aa2819f0dae334c1c2801508ae16ec37d94451b5f0c34a8043858d861adc669879d05da0ba416f879b2a921f4436b82ed05d21e6c76682df05ca53fc20a838508a6349c16181e529b252f21c2c6d728720bb4174819f010a1c443cd8ecd05be53fc20a8439038e190c76a836104ca23140f28385297a36bc8d3554991e222baaa2c6b7294f1bf46614e23804e163426f85390a6e38dca67923f081a12ec3ce8e232a8a067ca539547a8820052a53d4ef223f1b5c20a879d223e314462c943b0eae1f1c3e68c4b17423d1c4678231294d447e16f82ed010a067c36b86a3082a1e74aa387110e5e22bca60943911ca447ca81554785be0ba417686a30f3a1ba43cd86d502e205b472888cf208a0dbc3e688af025a24e421c9098aa8b009ca63c40d1c6e0064a2fcb250d4139467668e50a05f517c5434e2380322c943ce86a1033e1bf438086ed002a4f9436a843f01f605c40b68125298533266b68d4111ca4622592c167032e051a013d545298e2a647118b252a8e54fc0138cc90f3a40bc29b853909a201fcaa48a850e2229b601b807f119a233c32d836f14da231c0958b3503820e1c75f5549aa7e4202817c9d7205d551654c8b252a8e332437e87010dda5522592d4c71c46009c6648e5b19d61df434b828513ae230c29b8533164a1fbc01d80370c8a1e74a59874b0e92121c4458936964b33240138e2319d614dc299877d050a01843ce84371cb601f454c807f007600dc32280350fde243c3a48573038e186c5688b251199531e7118027081a40be3fa83c30d3d40b653480109c47551c66480272a8a2a64aa588c70c2200ac8168e231e6e0042816c45b08ae1a5c2b08d7f25f24ab49db8369073240b42894e23aa8e332401395451532552c22b879d2a9a14dc29c853309a2548403f8037205e4e64a6388cd0cb6388c536554d93ae1a7c0a380612619552eaa38cc9004e551454c879d194e35fc00a8011255a00ec68d88c70c2200aca12954b0dda52caaa5c79d25721a6c4eb81470a6605843a58b2111a5552600a80110f3a52caaa3d4b1004d551620694912a8653c479b8696a9e31034a78554385da1fb2aa0cedd24811cae675872b0d2d54fe00885b31c9d54f6a9888ceaa7731445e98c4b1eda2e829f8c31b27e14a0e5f19283171954e662f86eb002a00449cc95378c9e29faa95c86d1d09510ea218c010cb2304aa94c6590c9e300289cd139177940b6240902ca5a71904969863eaa3b46dc75c551797ba544e05b8baea9b73b74754548f86360f441db5455870e46eaa0ec12506c204b2967c41b17d52d065fc924117ed01d60428450804f332420a84bb0f3a01d454c802728060514461872b0d2e2d042198437283a52ac36b84bb291e4b3aa0ed4ab0dae1beca2a4b4180ea009c6649403028a1cac34b83bf118604f41e18a99082a12ec3ce8b412a261164913941d010a0b7c03e84b309a2134c03382c32a2e079436b879d29b654743ea81f92a474c5c63888ceaa3b1f24a8e54dba956536aa8ec8c703fd545e374879b0e8a24e445787ceaa271e742248ca5002a441c75f8a7311b21d5c3ff876f19ca2a2464e9509918e2cd2a59cb2111992d0636b84150976110c22394ab1682523e3759455a76e0054a2a4b4196824b3e466902f09a231a25a0c6fb1afe4ab4a89472b9d9212d403f402780ea230c03a8a9919921054013872b2a3a523c22d8b410dae530425d879d28ae231c96794e0a89b231c967d4ef2876241c5498d41152a3dc4467944d29d20ccc967548f953212ec21c948f0dae52cc3759508a967523c54c94b3082a12eca4952bda57a2e9aa49d4ef0f3a2334a49947518d254dca9954b3887254a4a90548fa966523c29b9522a91f1a5c76485a9291d52ce21c94ef1532105425d879d2a56545ca49cecd28ea524ca595517aa2e14dc3e7552baa5612ec3ce94752a661a5c4eb95378f9654d6463841aaa67)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f416d827f115e019c49c813b0d361ce40ba50a786da0d948538036a67f1a5cac3869ea4b7275c92d87d2a453223c91453078022441487c8b34a45348a424593070f9a21243ce87ed28fa1032962d10f00f548a6013848b258a4c1c29b85332ae21f346538849157a475448b870320421fbc2068695118e186c205933f2846443c13f92292a154cfe03081751df64cfc0e45307891621244eb87eca5873c0c96152c58f8e49744eb9020a5070d9c1b28037043e4ab2566c3a10255122ea2d802709761e74962947b28ca1b5caa785370a661f1c3e688c309ba1034031869f0c5e04bc0cc8acd125a1ba43a988fd29e6070424788c5079e122ca8083671052568414d94ff21624c1c5268a932506234c48595432b1f10945e253079ada26ec4e8958f1f0a3c1c0f68b8a959b4b14a3d94652a9e14dc46184dd081a1a7c03187c728b61f3429180270f3a2b34ad28c5f118a4c1aad2c62f0c8556865d18bd5294a5692566d47b1186103434f84dd00c641b400b81990c5e190c38880851599561e0cc94f6aa9f4b14a6ac8c309b5519634b88c308194b16a2d802709761e74ac386d728ca1bbc37492c50a6e14e429987c70f9a569ca6a94ff119e557c1b7929b03823e9caa78a951ee25682a6acecd29fe2fac6178c5929aa41d46268ba317aa0c7c51f820906fe266c316cd09196218b43c155a7aad21bbc37595a709aa56ac49991fd037e019c3568fcf119e0dbc1b5862f280556ae46788c72165569eab486ef0dd63b2426e869f00ca018c836862f29ee55cc00b81fd2b4e24cc18388af1f9e40541b555a7a8e25676467836f069242ca962d58728ca1ba43779569004e1e7426c84db00c65674ad388cf119a0dbc6338377070256a446392c518c556a65bc865916e9569e3ce947cab4b0dfc46a559d8dd63b24377959d0fa61a7c31793e72ae5567634f862f2ae65616112836ca8cb561ca2d80270f3a567429b85390a4614cc3e387cd28ca51f4aaf8e3709ba1034031869f20da18bc46780a706de04a2a32d465202a5524ac295a38df61bfc3218fdf255a458c8405549918e5182a32ce3709ba103434f806300ca41b43178199002e190c38880850b7608a4a32836b07265524a3a559d8f3a275c26c84db00c64c8c317959d0f92513c37d8507119a3874804559d8f3a231cace55a1ab223cac1bf8b9cab3f233446394a4ab3b233420d958997b219a45f05061ab2210948305587a8b65624a6387cd2b0e24ccab49598ab37314c62c94d512aa3dfaac3d4c7253a148c29b95869fa32f547e88b86ab3314dc2998748ab2f2fa46258c5117a620e465055959822564e8158c44a0c341845f25591979e425c82c5549a9425522ac4d5892ad21a5c34d94c71d9216042d4840d0a6e1f34041808524e61d2c46381610816019c0a3801703fe0a5c904558f97ca4af43ab8772ab1b19c46b9558b82820042ac4d4c7253a1f34291853728b6561e3ce863f28ea5616a5088c72a91531e4eb84d90b1a1a5aa3dc6bd1c6d516ea2d85370a6655c4a6385232ad61f3429c80270f3a51ec49491d52afa215cac1c307115d55f63808703297955ce0088146aae31bb449387492ad31acc71b547b8f3a47543818cc30c2a500ca7b941b118e0e9ca3d554f97422f4c1bf954ea98f009c8ea87030e02531c88095639afa542e956836ca98f009c8ea87010dda1c0ca2d85370a4655ac3ce94bd004e1e74a2d85370a4655aca6388c90c2a500c26a8857122e558c03e80a902760db403382e32a15558e80a9162a98f231c71b94bf881a1a5ca5cc6ed1985323e60d8c8f187d516e3ce89d709b2163434b86ed26ef1bf4a27502f9ae22f8a6b3c8e91efe3e52664ccc9105e20b46234cc9989220e46274c8d8dd616f2447c58d0c2a137223fcecd205d0e1617282df0585009e1c29569191a12cc013879d111e11fc359860b09a21f3c664944e991b12d43fa94b1191a0f0c350819f298d11fe013858d09be14dca67888f2ad212cc25a83850f3a388c23f86b71ace447c43393771986516c21980150df616f2a2dccd307f61164172863f0d220f2a9bbc4432ae2330a88fd56b1985359ea1e8cc9aac618fa23fc3852ad2388c013858d09be14e429b94cf111e12cc25a86a3082a12ec3ce94c1223e4a7435c8067297252ac23f8ecd1ca233246258c5518b22a4c6b3447f8f3a52e435083bf078600643e593770c7e03eca2d847f119252fc1a381292abf426446754bf86920b0c06784830255516ea5f845905be0b0c0f294c10eea33944668a89296e3df43278c1ea6ef530420a84430862005418b9377058620a40f294ab292e516c48254b98d420efc1e1879d089200542de882910c61f4476688c903f20b0c17894c10ede33946b68a8914ca21ec62a8f7f189d447e88f84490e020052447c88f0c2a009a447d569096a0e1401394b919a6223c72ec2850fe9223ea5c8385004e334c1fd86c30d6e163426f87cd0f8e14e429b94cf2ad212cc25a801b0976388c72e84331b5e005446285bb03fe1a841e1888e9cbb0fecabe879d2abe55cc22c801b003211140e388c501a250741d68e5caabf105417282df0586079476694a3119a1dcc51f8d1d2abe2d0470c865f173155fe6fc8c20a973009c2c684df0f8e0e14ab484b50966533cabe87cd0a6e105425d879d2afe4a7435086b90286) (ReplayFast.packedGroup 6 0x51be42e87ef20670b8c3cd449786f22d446c08db12ad2009c3ce94c72b321a5c34d85370a6624dc2b0855b081a1d2c0b081c1092e231c033862f2ae60d9c13f87ef119e4bcc7d8c37707162dba6d8d5690dda329ca6386970d3614dc299855b0e9606340b095731b0751b40334d8196a20de43ce8d8103321f3c29c8db129e6360c37f819d032651ba6c1c37916a236040cc8db11b0654648198fb10e2154661bc8b511b0206643e785370a4636c46c194f309aa24d4013879d0df645d4321959700ce09fc3f782eb2a1e233c03e951901ca5532acbc37916a236040cc87cf0a4614dc6d88d83126a190c37d9175004e1e74acb80f101ca233ca61836f060612740b584a2ab4356844178bd11e262f9aad0cbe31e262f32acbc37916a236040cc87cf0a4614dc6d88d830c8653cc463861b0df645d4013879d00fa542c847825b2b4603d482a81bb2aeb3194467524983e609928bac011249125768ba895ca493441c768801324924edaab1c27f2ac601f2979d2f3177553ce71b84dd081a018c03294f29b0736c41bc8b511b0206643e785330a4614e429b80270f3a360cab58703111e55d430d88c7288a51b438188612a161fb43f7891700fa080434a8efb05b624f405582651c860e9483f557589ba1034031869f0fda2184ab955638426078aa99cbd117720ddc19c5475802251d2a95d50b00f951d68838ed10026007440393429b630de45a88d8103321f3c29185390a6e009c3ce929d09aa36c4447861b0c7e1a5c34d8561292651d43178ea1292a3fc2a8fcbcb0caa2f1aa87c1f303c552e61b784a2a92b2b4409483a5038d524e040886f0e7151d609b813b02c24a9ca4a4db1a53a18546d852b391da23a446d92b2a8db2184a2bc27f0fdd4ce60a0807a9b632d446c0819906f21f3c29b85232ad614cc6c1929d0a72009c3ce869b0c36231c48f88611b6206340ca946ca647201c03c4db1a05a4a9c9318b3500262c8473d41998f963ebc65a89d709b2531c3f6932300c621740cc95729b032d441bc87d50fa2148c65a80271b624ce44638d80a6733ebc92e8703121a13343f782e31d0936c65a883790fa232d401388c71ffa360620d8b8d174e45dc5f34cb59f5e38dc26e840d00ca1fd436c936526192d461bc94c129de009c25d879d111e2d44a2b94b90dae360437786eb0dd23b2434f8db10c22231c65a87cb1d9a4a9ca708cc928a6240a953d44d2ac532d626c80630b0e32d26d8c4bb287653bc3ce84db119250e458687cb2a064e3c66494fd1b62240a6c0c4bb28ae52e436b943b111e53043ce950f0c22231ca018d810a72148c3e58ecd119a4a9ca3a9533162a1dbc4aa8078a54f0664689862f02c24a9c80a94eaa54f4054ad14d81833224d425d879d09b21f3caca806300ca5064317906d002e0a5499c94930e2231a4a9985b70b761074212879b254e56846c08bc0a673005c3ce86430df64ce4a8f878d0f120bbc4678303262d543e447879d09ba136c206923f00c614dca6bc69f0c5e190c66154b9a8ae223ca6094ef09761e74a6394830d2e1a6c29b85390a661f2c2a68ec9081a3b340418085118e52e4acc874b126e12640b084970c5e051c1b3801729c208ac664826503ca519c52d8a87152a1f6cacb8be500f22edaa5cc8cd1d9a5304a779475162a54cc664876f147e339452b8a890fb601e46285457911e1e74a5c90610c361844a0187030dda1c0437e957d2a3648a43e78539289a506c4668ff115a204a40b083a523a5513610c836506da0e74a87522990ca086c3cd4b5186f21f5429185390a6e1f4401384bb0f3a5134a2b88c72806535c0cc957524521baca3e952b044a56143cd862f01520b9c0308b51006d55d6463896d2aea18bc0548061006e080c847908ca9af1f5429985230a6e1f4425d879d0c7e1a5c9148ec929e256643a58083010a1e6c49b81bf092e18bc0a38367002e089aa2bc4dd081a018c34b869f267e1b64317864319861bacab99585119e0dbc0949098a89b55aca5f88c720c21bb4ab5957d10ca1e6c11290e6a0c3247ca788696996b1f3c4eb94c129de12ec3ce86970dae1bbc37586e9287654aca8d821b0f3620a465a94d712062a547b89061289a515a65acfab1f5a24dc1ce8cb4ab4f08bc5e855a5845e2fea6d8cdb120c156867068faca62f31c498b554d86de42449b583030945535603c8bb2a8931b5ca1c943b29aa37e4a248c40a9731e7471b84db081a48fc29b86972ad652e2a78c5b51d915356a5288cca45351d420d953289171f34a6a437986f251ec24588c309ba103403186970d3e1b643f6935520d929b65eb8421177d0de644783792452122c3ce8a6d0db2156c20689d72af214dca6e88c7280153760dc91fca803106cad04a6da452122c3ce94dd109a4d54425940100264be401d803529e2553430888c70f9a344c20d8a6d273153761bc922909161e743f6855b081a275cabc8611118e14ccad094dd083556865c690d7174d553e1eb83b8a9bb24cc8fe86ad29b9542e9b287ee86f3223c24583792af21f3403180650b02531ca79c69f20da005c9864379a452122c013925b0a661f1c1bc86d9081a516e46392c58f3a51e239cc13702824b1403343798e7220a4426935510963f3ca0093b7220a3b4475f836d06f2498a39cc7ed0fde15842ad840d26ca231c30d840b260e)) (q (ReplayFast.packedGroup 6 0x12ec26d940302860514b0a961f2c421f2ca6396251dfd400675a882d20013bfe36b82170f961e7446194ab2b2a50ecb1380132c460a1c12b83c505de0f3c4148efeac4f16dc2dd879aac4b1b5c10b86eb0026588c143825704b60f141778fad079e20a446194ab2876538477fceff29d15886a01813d0f3a1f5426a806705020f1415e961d0446439ab0fc4bb0e561b5cb105615a0c21bf4380951b2c2a004c4328378ac2b1c04b0a44db8332125425d879d09ba136c206923f00ca1f2c72786d90d2e080c36b961f2c425104b11d4c90442004ab10c01d14e6468453a561f8e025854a64878b06f158565378039006e01f4b0a561d8502078ab0dc24705dd585600e942518f94cde99b8bd0ac2324cc4e3560d97ee10845e655fbabf63072afbca590fb956ce14683cc892b231c24a4c8f8ffe2fe224ace37092a14dc26d47b78d4e306a24ad23f09b60664013840d1c9e12543e387b7191e56cc93f95f70f3a330c31f86fb2c2957de0418081028621b41e681e10f3556ce53f801d23be29da647c495004e1e74afb94be8f6f136c24a84dd00ca06644628027081a393c3ce9611191e58343db83ed078a56cc03e8290ab670fb41e29611200a077cad994c88f6f1f2c3e384bb126e525cacc86eb2c2a28f4539801d0f6e29f2b0ac01304420a1ca64834507895836af094be991f066420696112bc2393c3ce8faf24fe482c9cc8e7714fd12560cc88c509b6009c2068e4f09761e7424a960d0f9a585493f8cc30d2e1b6437d8013050e0f141e783ed191e586c4aacf2b12aa3a4ab0dcba121d22ff2647cbf9173a0e3464756198026532484782dd115d585e009821f2991585653f8df914ed583624a8199118a48fc2068e4f0f3a1f44a2281f52c1a330c34b86d90df6583ab06d56b297d511601b807d00fe01ecb008d1b2889125626e806503322314a6784db004e103472784bb0f3a5784b0687cd28e6585424a94ab1d9a07940fe81df078a0f3c1f694970ee628fc6728d1d15121a5c36b89032c2620e47498c4aac272fe470c8b9c892b1e740cc8027081a393c26e95e12c1a136c3e694cf28e65854031961323fa24cc1f681c12b320f1406786eb06921254a5482e710e1584ea3996112bc2393c3ce94970d2e1bacb0980132992087c965d6171cee309c5ca8bf118524b2c5e3561798322e4c5f78c1b25962f12b0ad27f2c2729fc73b8a84ac1b06642069611118a48fca678e4f0fa25834b00927f03ea219c646960eac23050c3778698ac1f53241099174ac1b1bb434b560b950e3b6c65d54c9a992004ab04cc090cb2309aa39c6ed28e5581e4249422ac0b1fb465a886eac07571407b470d810a1c32b00c07d00fe01ec8ba55ff844a0d92784d33f28063b2404194f690fb32d49178f088cbb07b443e8af48c9b1934601865d182557f624b8c18abf731543538c40892f125c62555f994323ae2afbd56b0f123f52afad00f11d157ce46688cf20120dbc63280eb21c2474c09355f1a01e23a4aa88beb174e47ec5eb55ef97b639dc5ee55ed919e0e34af1554daaa255345d355eb81ce4ab2af4c8e911ca3e543fe8be71aa22feaaf3c8cf2bc60dfc1c68bc0abcb0dbc09555e3972a39dc5c955e18dd21a5aaefc6d70e9957761b2810d06d956a6ad4866f0cb6300aaedcbd9083a2fb2aeccd7d255a0daaaebc079176957563fe887aaba70dbc1a455d18dd2520aae7cbf11cee2fbaae6cbe7016e2ee2ae5c0a9006d138e2718bb8a24b44945f555c997d22f843538bdaab8b0674ae255c7832a191aae2c1950d3144a68948c20ab871bbc34d8739031a222c446874e84c3490c13084a0a45f158491755c184fe56fe17f82c2ab7b4d940f155bb806e00e4007522d8ac248b2adccbe10db62f72adbcbbd070e2ffaa49c08329261bfc34d53e98732004410c84ab0606038c9f455b58ac256ce3758696aab71fbc7e7955b10dd56c634d869f0e023b22ad7c183026156b602283a904c9550eaa18c130cb62dda13cc3b9076e0b4413c55a3826e019aaa7c8db2a9d565e008813b1b0555361ef8bd6aa5f2f0c5e68f25178d5466424891aa09f059482754fd849a126aa79c21f06d9286e273875d063e286aa6bc061027601f4147547b83760492a32cc250d4e304aa13c49d09420e947ee4d8197f6105c5e843799d0a42345844199833251ec1bc80830db23b242ad942686f30de40cc88c31b014bce05280369b0351ec20694f30d2d0de60cc947b06f2009c25d879d28ca1b5c6c086ed0dd61ba4764869f118650e49798db18fa24a9ca7f950329fa36c42128be523422f9a979c79d09ba136c58680630f9618bc462958521cd36060cc947b06f21e746c087cf0a6e148c46184dd081a018ca6b4f659d2230fa6c0c199118636026d8cbcf23422f426c0cd81033251eca328379004e137426d840d247e018c29b87cb0d3e051c31780170c861c4404285bb0f362314113836706de54ba6c0c19928f6519437e8b51918650f224bc6a7187906666c0956903321bbca63869b0a6e14cc7b2419986f22d446c08db1004e1e7424b86eb03321f3c3e8853922ea32d420688c72a321fbc17588cf06de0d94979837717a649e45e8551985c60b6c548946fa02a099265ac7ed05ce1fd20cccb511b0236c424b86e90dd6546c1bc8cb5033251bc008801325f24edc05b88c714dd) (ReplayFast.packedGroup 6 0x49f41f684cf09a624e4b1086e9002a56c4177820512aa07eaa9cc79d114a222c013953929764d7aa9cc93928f255d4375801520c308641774a45804e1e74830959f078a12ec3ce9539099e134c3e9961912721ba4ad894f9183e304c6008a4518315866499820d2c0723346fc955b8cc6301aa9cc01b0f3a019c13e80150df6551c26895391199551e46384dea0c32294445802720c21f34aa380152afa556aad8cc1b1cee30a2ac1c6a71e0155f613e961b0585551e3ce9620a0c3006c3ce87d303fe133c268806724121cce13e9546822f056c25a866b0d3e04f436c84b3004e045c3e4873320c249f41fa83ed0b0e46344299579915e0b743cd5571919e532663794c586fa0dfc5c7538d8cb22fc28c6c01506224d4a830c3c5231a0b6c830518d803646341484733822e1f240ad84b50d3e1b6409e8027271a532400a88530e6601942c3958308251cce08b815b096a1b643ce869f027a1f1c3e48027271a532400a88530782011c03384df26be0ae445782ef0e8a1ccc11286e928360e9c30d94c4a9934d4c15c955aa71b006c0ff955b231a0c0483082c2a31b55c400a411782b612d434f86d90cd604f40138117231a133c033927d078a09f4157935300294636a5586d7004e12ec3ce87d32c4200541829061078a0f3c93e94c90b0e134c457882912062a4c6a088cd271a537c3318955183d045e0ad84b50d3e1b6409e80270f3a045c26787cd00ce463400d81ff2ae2005413e8301058555c69a99481855e0f1208bc11702b612d434f86d90cd6006c01384bb0f3a1f4ca4083cf267a588400a87450e220c144578fcf119e0dbc13288cd008a55c426994e512aa537aab8d35f21a655d2a40c7d3027a009ca40955b80ce52ee26988c8a9030c2c9a99467802a511613e83c4a6a716b42dd88ae822f056c25a869f0db204f400d879d0dd61ba400a8117099e1f3403381ff04fa0c04161918da6be51e208bc15b096a1a7c09e801b0032009c3ce87d3060a41841e2933d022e55c4aba4117860a1e7410c82ef111a233c1b7836b04ca580c08881170ea546265fc8dcd179d418613e82e72976019a335c6d9245e32d400a44db86061caa24ad4ab1d9a53246648903152a2a4c7b88d4129d246220fdd4ab2901056e0ad8199092a009c3ce81fb09b6419c2c0906089b7136c8c687cf0a46009c0cc815b03f6519c3ce922f0cd6393cb0287ed0dda243447e94448cd7009c0cc866b03f546360cc815b231a4d4cabc858120cd4d4e8c680270332056c0fd84950f3a4d4aa33d27f0d2a56ca9a9d0670b02419c34a83cd050a019c1f89478a31b056c0cc8495004e1e747a8918d2af21604b15518d82b6066424a80270f3a46342c0934ca0c3419c34a95b3079a0a14145806702de58a4830953ea31b393c36c935321ae29ba833c69f07821fd2830c19d0155122e381814519ae54fa0fdc15b09b6066424a80270d2e1a6c3be85810ac20a14a6391af0a6e07ecabc83c5050a050c67583ef057a556c0a1918d2ad6004c7688b35254e00746388c8483f712540ad81990efa0a14013879d20cd056e830815b091607ea395c21305dd07ee0ad819920c212543ce81fb11fa24bca3c41fb87e651e20adc1992afa43d436c90610e56009c3ce81fb0f9a056c1e282872c42004a0add06103f655e42c380650f9a056ca558495033255f487a869f027a1b6436b84db0e563b3401384bb0f3a0f3c1e08413061e5324ad886fb0026084c17788291116240c54a946703ca5862ad8d44f2ae324cc467836f094623340e095a8a993314c4aa8c5883f712540cc957d21ea1a7c09e86d909b61cac013879d0fa656c41e2900503f60a04a64957100cd56c6a3c90f50d3e04f41f7806709aa2322abed06103321cac24a80270f3a531cb1287cd0502419e1e283ef28f1418626d87cf02b606643958495004e1e7483090f50d3e1b6409e90672afa230c1e2900515225104a64557d8332009c24a84db0e56056c83090f50d3e04f43e7879d0db2419c1f983c10fa2548c10a836504b6078a833c6d7097652aca1d906729d20f3c1e28281050e019c009957189aa5102833ca8715023dc468e9067297f33244815061ac4a0a041e283ef0fa21e74a8782152a45056e3958199004e56c40a194bf02b61f344eb8ca50026215c1438213060a0bba0add4bf033256c40a1872b09b61254013879d0fa614dc29185332ad64184380815b2202004a0add5712b6204f41d784bb2afa215c14383c5079e58bc209830105de087c0ad89552c3d58c66588b64ac5f215c4949582a0c3009c83054bf83321cac26d80270f3a1f443e785370a4655aca5f562da54e548aa5fd5b1028641843808013042604f4a5f84d500ce07ccb0e472b83321254013879d0e5643d4b15ce4f2c5329bc8bb88ceac4b1a5c34d8581027a019a92dcbcf08422fe28bbc03700720dbc1bb836b14f5136e0cc802709b63ebc905925b22ee0a34009961582860f3292dc7c70f92496a8bbc4db0332482c7d784950f3a45dc3e589d71c9e1b645378039006e5094467517789b6066490584950f3a45dcb0a81451c9e54fc206819d0c3602aa8bbcceb14de00748bb8a3c89b7066426d87c7298e275c36c879d092a1f24727961509b2019410196232c431bac37d944eac3f2edc7f18bceac2b29bc77fd0d71479136e0cc8495004e))) (q (q (ReplayFast.packedGroup 6 0x5054aa3d54311994b2e6b88c26a0a751f40ad858d09be1f34aa2840d09ba1cb494e86b900ce39743508143003614dca6791af004e1e74a4b947924fa0f14158849520a6222c3a881c325960e5c1b2554582b61634a3e872d09be14dc8d7863e892b12541145077a0ee4492a9cd5ed2b9d548e6b2873b2ad5541e3a084a0a0a71a840a19507191a414c00a4c8d8baa3232a83c8a706025602a68c7551b85512642a891b114616f2a1dc01d1de229c2a1ccc0b0cd230faa00c03b006e1912921c30d26be0b0a8d0c2b30fe942462c684de8e634d7c1e4472da9a21cc437e815b0e5a424435b947d09761e7436b94390dae23346fc94a51882468461f449585c61252848c02702b61cb466994490e62490c18086b70d8651f4259858d0f3a137c29b87cd21222314a3c5091925e349c250849d2122044c321473182b61cb435b947d28791cb6a3e94d102b61b5c35184bb0f3a1cb43988cc30dfa52aca1c94c12876566c4728a811a3a37e489389028e63056c2c6947d0e5a1b540b9817100c2512400d8691004e1e7439886fd09be1f340fe83c7280253eeae988cea97730243318c188e6351f4a1e872da8fa534436b815b0d4612ec3ce86ed0dd21cb4a1c959b1cee30a48d08c2a8e5b056c2c686b900ce1cc4396872f28924864a3e94d10d46009c25d879d060222bc41494fb0dda52ac37486ef0dae538cacd8903152635046b395f5079e52eaa7dc15b0b1a1ae4a7d8066a9fb4b745db54fb8d22009c8cc54d1a892056c347879d196a48649218cc328fb18540ad544982b6009c0cc858d09ba4d8634891992681490e37d86ff0029486637586ef00291ede3db8c3ea1ef43dc82c8bb6a1ef416487b8b9ca31b0f1416d849c914b4d7c4528066a1d30c1c2504e0b80c641b434f4db188260f120adc15b096a045c34b4b0d873253f4721493b861e0e6424d4261a6c21d2a128c3ad06cd045e0ad84b3096a006c00c80270f3a045c130869f0db219ac8368ac500c2058447e88c3052a2314a6890e904a21c0437e8925121a2c34705879d2c5a1f42128c4bb0db21a7ca6890e90dae1e74a1c8db1127609443e5940084a31e7443387d104a2541c5864db18dae1e7449886eb0dd236c43e594789b631e746d850e98f3a24bca56503386fe2f123a2c8cd2c061cce6008669182d098613086ed02b61bf4819463b871a46ea299cc691d4109860ad84b50d3e045c00c906d02c2018c335933f0db21b5c01384bb0f3a1d1413089370c7614dc29984d10ea650e439987cb28911cce466865f173243a45fa463b926e12cc3ce84df0c76513c46688cf0c92402432188c701d64c5a31dc6eb0bc2399c3a94261803241b40b08061158a12cc00d879d04c21f443ea81fd0a6e14e4268863b2ba224d425092191e4e1e6a31dd5170c760e4c1a442618f3a1ccc49a82608e671bac00a83030e651d16013815b022e12d434f801920da058403086d9158a4cfc00d879d24861d143e681fd2b391d16013815b022e12d436c869f00322b1483681612486018403184b300361e7426f94fb0f9251f449c918d010a214c3a29578a8fb1bac00a885322ce51f2a7dc79d0fa6233c1b788cd0c92231c632836706ca094c10c952129d9490ea5d92430f3a4052a5dc9330dd6128418380148e67405424d463ba83651ecaaf42518606126c12882ee822f056c25a869f027a045c46286d90966009c3ce863b0e020054880873310ca49a4705c79b044a548a399d1010f9e1f44267806707f60bf447e890d2af918ee0ad84b5022e231433584b30036009c3998065099e18ec3e78e0b07e61f543e7879d2a4640547d64e0b878a0a4417182e70f3518ee0ad873300ca12d408b88c3299e19ac36c84b30036009c31d87c91c1652ec429879b05ba23cc45754bb87e623cc8c65441975a07b45c94e0b91fa222c705879a8e67056c25a869f027a045c46186d9004e1e7403383fb0e6518ee0ad84b50d3e04f408b88c50db20064013879d2882133c26987d301a252ec1f99621002a53ec38895750c764f9aa7dc6e9289a55d2a5dc15b2882134c2678065096a19ac34f813d022e231436c801b004e23f41e28291010a24b4388892f003203443e9879d29764a7c31dc63b2be552ee49794678f3a55d2a20c15b096a1a7c09e8117118a1e7403383fb11fa230c49794ad09bd462691487d4822f056c08b86fd0dda40ce3ce8cc30f3a327e268944e892b0b74161411782b612d4335869f027a1b6436b84bb0f3a045c24a8c9f287240cc26794f92bc2580a819c79d28820054013806704fa232493e83c4993f13443ea84d309761b5ca1d94c1295612cc3ce9033079e49f49af88e7193e2a0468e8903148a20a4aa25033827a134c03384d1004e1e74b109466948b241c8c48eb5266d255660e8e771855229613e95be892b045c0ad84b50cd61a7c09e86d90dae009c25d879d0f9e133c268849500ce0f3c399c7330789045e0ad84b50cd61b6434f8027022e228c44588a512aa1f1c52283c1206649f41f684d312721bac00a82ef044a53ea819c7c9114a222ca5d84b50d3e0f0436c879d26be24e4375801505de0894ab84a4592aa1f243e388a5111604f4259801b004e1e7452283c52a8e01948198290948b52ec00d81ff00ce0b0c13e962100292556452888b027a1b5c01384bb0f3a29141e783c12a72) (ReplayFast.packedGroup 6 0x18ae2d18033031601cc4b789dd13f210bc31584ed12d212bc1d987e296231b5c1c88e9f1d5208c43129295185a54ec58896a0ad6b1b5c41c8bfd17825aceb0d8f3a8c57168c31584b1896213b2b58c39306c95abe49995f583823882029c0532be951061f988fc80a7014ca2056ab8d0650a60c68161038529062ee86770e91014e46e80530f3a20e44618a4117122eb401596ab14a22a5c46690e7119e39dc48186492cba50a45d756ab97123a7c7b68205174a595e80a8364948320e446e90d7172629045288a97119a439caf191c3120619245b594298dae4382520ce9f040a233c1b790b107160da45b580eb2bc5014e3ce9657258a1f4c3ce8a4100a657d24f9c6b324e5014ea2085f329563b34285883900a6293454996ab1d5223344818625172a43e45d740539ada350452c9429252a34647bf8e9319f215e4154815f054227ac4f98a0500a601b491256ab907229345498ea91206138436b96aa94832904afacbb721f22e72520ca4128832e6c87c8bb49e7729345498e9f119e4904102836f1e75290641c90e729563b34520944115262334481864918be550c36b85dd282951063ff8d6d1a822964a1492951efe3a4ca2083cf0fba17e413889e906620ec45d392bd88620f12520c839257a29345498ea9119a240c270864914814af641c8d6d1a822964b56841b252a3a4c3ff92bd079e1f7421895f4ad5b20e4374961aad5719cc31f561b94b235047bf961b19f15aa669585dd0cfa1acc9398261112e06340b080270386150c08d861c94c720ac53156a789e600ea9e7d3cf16ee19bc60056a5ab62306c37496a39bf230fab50c39317425394a71839126da2e12b4fcc491d3e313ab4ed3b106cd5a6e49986492c6a1d343a481bf2d33176c033569797b2198c5ed5695871a0e3c5b5569397c620e45f2569197b63cb45f7568face231a2b43d6870d2d5a365e88b8b21b22f02b45cbe719422f42b44c6ef0d355a1e2a687daad0b27d454b56838cb231d2531ca8715123b6c79a8a631ded5a067ef928285eb0f4c17a567f81c600dab3ecb4b16161b9a3afc75f0efd59ee6fc864f0dcd166e2cd85a314ce3b6c75456798c8e14b432056778dd259c2b3ac1670d4159cea2188ccace3192431f90e10c8212f480486970d421ae4317566f97660ddc5e5566d97560ddc5e1566b975a0ddc5e25669a82a2e1ab33c66311a5599609d869aacc71ba4b30c6b320a5597e1eb831b076959761c4839116d9596e7098c2c9f7310547dc53d19786198c9e85659971a0dfc5df56579742435c5dd5655a6be4f02b29d35f0d3e1fa41e5565199922412655c3ef1955593e49a84a4ac9b4d0434d564b827a104ab24c4b900f9591e60086a7180d54fea9f8ceaac8b4c2c75f555baab63292b21d2631da215ec88256418e02466ab1fcc0f09ce30b2abbc855115d514622284430025194e68e865328a24904abb563d879a0bbc0a18012ac77158c25c87ed0b725812b1ccdd31209545e0a2951719d558de27984b8ac6b4d04ab28732ac6707043a5562d9e222dcab15c69b0d2e04f42ab8066ac533ccc6075621ac122332b0dc6a3254958660a28ceb23320f1c35093412aca05cc2c186d4abeb09c41e255d182863c568cc95d0935326a478a55f3aaca56faaf2c3ef200a5872ae9c74909261d2aae8c00b078d56fe3a7853b0e99326664c807e9dff004c0088eff1669567e009801500224e6432c8a70ab3b55943be559ba9624032ab2c6b52ac9560633c9414aaf352c4aaf5569897a191aaafc84d24e1493e00a92ad249d43a621990e8aab7157403f55398aba005295ac06525691cce399865f2ab5545e350858324fa50c61e383cb05ca0a42829c679167b07041304acd8d5a019a52fcb3d170d1cb66258ba117fa50c45dd44d794f6297c2bd8a3c833339dc610415b8d420514140827d007613f429b4027804e394439681991ffa247ca7888630f122464370815b0b1a135c1f586151599327e0fc915b05852b363ce84df19861f2c495953889af1e7429b84d72ad218fc3508143297914de00a81430d4106660ad81990d7a1adc396858d20a50666728872d02b6557c0cc858d235e12d435081670c5e00640a38d33031a1e7429b86b3193d14de3ce94cf09be4a7429b85390f8e1f2c3a888cd126e545c5669542aabf056c30a815b0b1a46bc728872d0d4612ec3ce840d09be14dc3e3863f253a538c35c80671cba56c4acd94c11efa55165438f7120b13b9e31f86791dcd51f660c8e77184d3946a3e815b0b1a1cb472886b720a7137c29b91af0f3a18fc6614e51a8fa056c2c684dd0032137c29c8537081a46bc39680270f3a4a7435086b91ca2548c829862f028e063446688cf2bca550a829c02702b61634a3e84dd0e5a4a748d78e512a461ae4033840d0d42137c29c86a309761e740a18e5d20a61f44a608ecd00ce538c4669543119249f40fc83a3078a0abc48f8265105208143b78a3f19ca34245448b5d28933dfc6235053a892249c48e80149ca3056c2c6947d09ba1cb494e86b9081a1a8400c84df0a7214dca6791af1ca218bc0a3863f031a1d443ce90530fa2233449b8e252a85414e3ce87cd126654e2728c15b0b1a51f4396929d0d72019c20686a309761e7472e94ab2a8a414ca608e5129c5414eaa2815b0b1a51f4396929d09be14dca67879d20a6)) (q (ReplayFast.packedGroup 6 0x5843a796deadd71b5c3a2956521a31d3c0b0869a946328c401386d70f3a43449a0964d0d2e156c43496e99cce1872868ca31004e1b5c02987cd0f3a23343248733279e58d413090d1037a019ab73cad52dcb5b9400953a380364e8ab72c84d2a155b8e4998d48adc3303c8158c42adb3158c25c8eb7211528c636b8a6f14625b6402987cd0f3a5b7e463966ead1f2f847908bb2acdf2334467968f2cda19a4b3756d980c201943598d2b1cb6570cb6c8146946328c43ce80532dbb1f343a256d9a6aa515c8164a319462014cb6c88c8adb707cc14182c2adb31b5c72d830b0f3a07e4b6d96d9119a443c324888b111a1d22b6dc69b2b6a0504008935528ad5b6601a803928dd28c63518a3111915b5e0dc874126aa52a2b6ac3a503821292518ca6f0dae014c3e6879d14622a0468e88cd2ce61924b4b93cf2cee4f446508829221e5b2cb69c56315d95b2ea0080e50c8128c63ce80530f9a29bca5a95ad03f20c2c03086d71d9628c4161856304fe2b5481086a121160054446818d1cce1d42ad6cc0f1ede307a518c1f906160184a5a86d71d960b0c141827f146256b43508561097a004446696730c9203bc32256c997c635445fb56c7926606e46a455ad82822b54ab94a31946201ec03f803500723544132839f1d7d29be36b80530f9a1e745378815217656743a255798ab649fa921c55b02e2019a537c0530f9a1e74b638a6f24864c06604902b1879490e36b90bb2d8a0a14032930103e6543c92196caa6031b5c85d96c506160a1403295792d920514b0c8f6b0d420fbc15e85611272177c45793bb26aa4c0422280bf045656b2b64ca77205629c2537c6d72af21e743598d2b2b6a33ac3be81432d8a5b24537825b23da29f212dc6b32b6a5b24b628a6f06160a1401390d10f3a24cc1f7924304b6129424e81c108623ec446756c78f3a014c3e696c70e894c06b0c9301002155e62b18ad52af214dab68c06724fa05c41a456cf827a1a82b66d41f0ab61fd2a0fd41f00cd5b1e36b80532d8e2322b65c21518ca35c2b64d57900255b1eb62959ca1a3176c86856c587ea0c2c14296c383f20b0ab60c13d0d355016669830d28095afe0a191992c995aee93f8f512ca7156c9af50cd908213ac3bf50bba6821df277fc283219936ee2b1963680a71f4c02990bb2d721e7477f8815112e226482393412d76231c20d93410f3a36ecad5813d2ca55aee33e8753037e56aa77fc79d0fa6014c85d96b91dfe56acb5d88c708362e349af90e708624d32b5dc79d00a642ec77f95ab118e106c46688cf21ce0e24b2e8b152d53462c5d3557ba6be4d32948c66d16553bfe01387d30f3a177433e86b32d5256d430e86e90dde231c948884d24323bfa948d2912a161fb42a185630d2a010c085957aad73204c2ad85d909aa1aec2c956b38116023423856a98cfa1acc695927304c256d472d8897111624cc0b0818d004e5aa40e1950b0c3a02fc01d51058022441294ac55b0bb2164a85dc0530fa61e7485d8b932d662e4c3ce85dd2d6a5ae45c788cd2bc6192433386e925295ae622e88cf298a0e3c5c58b6b1e2257b285dce1921761e74b5d8bef1bc20dbc1bf838907222f145d68b77119a192462f90d32d724382b5ecf3f21815aee70c90bb0fa61e746f0836f06fe0e241c888cd1bf2317c5fa8bb317962df4b5090d32d731bec9d8500da6be403285dc0530fa61e742ee96b51bc20dbc1c6837f07120e4485d96b90dd21bbc37596baa1772fbc5d68b77217624cc8ad81c123fa12941869564ad7758b449988cd1cee550c5e38baf2732070421c915b093d5ae62ee96b50f3a2334b16864925292b368238acc8e33237c38c56b79fca334ab5ac813004e4342b59cdf917310f8640783e120355a9636b8c17178a2ddc36d915518255a865e5915516f95a061c984f709e64ec4b40562d97de4b7473b94b6a52b17744999295282a1d44425884d0372479aaf9d27d269954ee2be876ea5bb58b45e052958bba24cc94a88150d594a5603381bf2be54346409855b0d6a164a7a3cd411ada20349a185791ef92c46669877c8ae3204435b892d0bba23f4adf874902d61a0c34d8697031a156c69381c2898b0f9c26240538f3a014c2b888c716213ba63ce84bb1dd23942588cb11173931ee15880589623306c46688cf2d4a56c4324866706fe2e048708bce95d30a04221963c8997132c406876e8ae32374029879d0ae22e6c5748f4718f62c427a3c79d1526233c483836f06fe0e4420a8bcd16fe434c3154c7b9ada35047958f7f119a17fc4638c1895d31e745744b11918a312a574c6d7119a233c324837f07222f345bf90e10c57231ca3e457191ba014c3e9879d107215c45568b2f0c56240c54a8edb1d521f8c4fbc8c517411f8e46e8903152629646a08a951ee24b7494a8f2b1d2633e42bc82a902be167c86892248c57231436b883917422334324961b149a3aa427086250c7e2e522b8c8cf118a0dfc41c862b0dae15c459b96b316c518ae1c6883911ba240c7a38a9504623dc476d92952a761f8c5fe457186fe0e3441c88dd1d9a142cb5a862b149a2a4c75488cd24822c4451f8ce514ae15c2315c38d06fe5ad46b68d411a3223343158bd30fc7231cb50462b9e562ba47bf8e930af21c5c2ff815f128915c62d186250c560b4463d8571095e13b42a78a0713ed) (q (ReplayFast.packedGroup 6 0x143e3ce80530f9a03fc12d8d190e2e143c6048c4717c61ffc9668bf7119a198c334866f183230f4b318b7e8a1f1e74466879d00a61f3407f825b29562afc68c87170cde3b2c54a8f711db6233c2d188c70c123cac2878ea88c1350e437486088b47168c68c4ecb9206241c41c9693084a50e45c08f11179d34667658d192c413b2eb2d8c0e9a3352ac55f8f2518522b1c5a58d18957f2afc5a18c0b1a3320e448187e329b51c5e12d80ff00a61f343ce85a30f3a29bc980879d295629bcb708717152a3dc476d88c71a3223349e894390cd220e47548b530fc51c5e4818839287223322d1d4ab2dbe1c5c2d18a93119a1cccb5694de8b47240c41c94df1199096e2d185f300a61f343ce924104b63b2c54a8a931ee23b6c6a088cd0c921964334907d2b1231a48048c43187a2b3c5a985ff1e8e1d5477488c72cde5a3c5d986ff0d46251403c861d029a1fe405f96d92dce420283ec79d119a19243598a6f2c1256a46168bdd0eaa231c7748baf059e187403c86ef267e02fc3fc96e70ac62a12765cecb04b652d407f8907082a490402987cd0f3a2334334958920123d147898bf517960e9492c4ecb84b652d407f92410b46014c3ce86b31d96233279dcba71e8a2ea2765c907082a240c41487cd0cb219bc79d8bdd1e8a3c4c5f88ecb18cd3ceeb3b86e920fa414c7d3425ba482014c3e6879d04b63cec46688cf0cd231a4804836f17660e1c1bb8bf522d62f2a79dc8c70b45096e92085a301fe014c3e6879d0d6628c4463962514de3cec54a8edb119a233c32486592c1256a430e8baf0eaa02fc0638387208e019cb6c8bf12b86096a79dc7cd0f3a3cecb1a88cc94df1acc374867114dd58d635986490cb230b4af084bd20313cee3e686b32c4a28c43ce88d71206241c41484151cce3ceab12ce5113ae472c82352418b4603fc02987cd0f3a303c9208bd9118e2eacb1296351526350446688cf2cde01e43248c6920120e1cb3686ff0ff203ac5f696e72a4312aca90563597b2235c4838f13082a576c5e188cd2cde0e6463490090df61bfcaec821927d958963e688c717562f6446b8c090eaa2d0c55f85f30f3a1c5435995b52c4a2a545498f711db635047a38ee9119a233c03c8f210bfe0b3c324838b0ff2251437486ef0c3a2dd40a6959f2dce02fcb6c807cac4b1f345ec8903120e3c4c41484152bb63b2c5e1524180a61f342d1879d118e49049e8cbab119a233c634900906de0e1cb3680eb1b2a2fb292ccc6921a64022920c7cd0f3a28c44678bab070e59b45f69013886255ea79dc61d269a3edc9af92589d970e6418787cd146224cc251849d037e06e40e08067159a011415e85d504ca08646be45a39192014c3e6879d0b461c5a4d4ca311681168e02987cd0f3a168c3a2489b8bfe5af22d1c89b0b4603fc02987cd0f3a28c426f8ecb0eaa018440a830b13522a5476d88cd2ce619249e786630dd259c4b6c8bc52d964c2cb6d83ff17dd26a6a5a8907082a20f44d48f451e622fba4d4d697119920f6185883c91371d542d194b501fe014c3e6879d1352226c765d6730dd258d25a0c30f073e24cc8ad849c9463176cb5a49a9ac06300244dc06509be0c2c40a806117b2226c54a8edb119a59cc9e796d90dd22334324967127a25b2c98596db07fe2fb244dc30b1e8a241c5f68415107b0e7c1ff893309391c5e6048f311831168e02987cd0f3a168c3a2879d0dd259ca2d1c05305323b2a263c6a9101a3df214cc8152d8903fe07f86d700a61f343ce8299181e233446786590cd219bc6168c43170a1acc82988c721c6319214cc0ff146252ac36b80530f9a1e7446688cf05324d0426382cf1ca2163c41244c7a682192436b879d2c4a33acb268697118e187409e84bd0c12033431f8869098e31a4b04857f282a3cec63242999d9a1b5c02987cd0532394477489d70ff2339454490131ef90a663ce88cf119a1b5c3e68299118e0b3c359966e859f1e7446688c70c921874b37869b04c245840db94f685330a6436b87cd0f3a0ebc4638609098e293454985a31efe2a1c5448f7113ea3cac1678c09176a5824334866f070e30f45bf966117ed0b3e3ff88391d3e3aa4920805f0fba143c1678b431351168e32486d70d461c5c34b84bd0c7e5824754924100be168c312818b2cf918266058bb72872196433783870d6630a45c0905317f117fe40783d92035131e6a08d6d0be61b5c3ff961b004a20e441e8b57162e131c60440ff94621b5c02987cd0f3a17fc44b889b11325b7c46686490e661d24ab282bf056a0b0407f86d7119a233cb3986490e664f3c3a496d51e221a8c63293d10c124c2c1e28a93082a2d022ffca310dae014c3e6879d0bfe58d646688cf2ce61ccc9e7969b1e2231949e8930b2b5b2fb43318bee9d971f343ce88cd2ce61924399963514df578425e863e8bff0c2c53795ad01ff1d14464830b00ca52ac36b81f9119a59cc3249697279e43849e8930b084a03fc5498b411266456cb6a40ffa9be35b407f961b0bfe20e460c45ffa9be17fc79540ff9a8228647bf8ecb1ace302c60d94df073e132407f56df981e3cc460f4a6f91921b5c1fa81f914de0b0aa7dc07f0acd29be46696730c9218fc25e815a8c1328646a08f7f1816306ca6f84c90c1202b4a7d4a319462411c40a8899112e29bc36b80530f9a1e74b7593412c9a) (ReplayFast.packedGroup 6 0x3c445e8837717721b5c71280e901a62c7c56d8b5f11ae1d544148cc91082210cb3d818527f64bcc96e81cb03ea27148a18d4113a23d1c5f385ff1e0e0c7c1ed8e9513d14feea418dbaa7d30ddc74652dd8cee0e7c0e0804126da38940968bd101ca4bcc0fa914317ce526c97b8d4d040a56f28a1ccff0ac2583a729c28d03c5318e02987cf0fa2318c9f4879d1ca631245fb8c3d119a233c994930b0cda19541b78387179a2dfc61391431769394e7298c5517fa231c96e4e538f3a08bc5fd88c71ca5450e064804122854fa60298c63248349049e8cc491832477c61e52418f3a1cf4a72822f1bf23102631c0532482318a96ecccb177549063ce88c722d649045fe8bbb070e35c2969c2bd2b354906117910997f6394e8f68bb898c7014c3ce8c630dd251f4884873c98c71e747298c6322d72ed48f68bf698c7394c029873d0f3a014c63191099cee15c2631c8cd119e199c6318c6525ba3c44875c38716d9394e0298e53189230645fb8c7d1dd60e3c1be864f16fe2f347888c269ca7394c02989370f9e1f443ce873d119a39dc3248571167a44b486896790c7e1ae4ab2862f0a5213cc0fc86a10ea2159c0c781c3255a0394ab150d18cee42a63a4907d8a5218fa729c053126e1f3c3e8879d1ca62332829ce5b2ac645d27e8c13d019d394e39e879d0c92193c2b888cf06de2cf493e8d23069218fc89696790a5213cc9798751031e583a691c1f903ea5594b158ceb2c012cf635a85d70e911cf660e822f183d15c6615822f1859145e1f98433284e0f1a19bc33511a5014e029879d0a2e1f3460895930a2e014c19b87cd18221ba461786591d41145e02983370fa62e8c2b88beb0a2e1cf420d8a5f918e26a69e88c448e7b1e7437486eb0dde24cc2ee8c2f276e0c1c4d48a5f0cfa1acc3a981c10e79297ea5288d293530e441bf8b8717aa070421c94b88ae3014c2b88c452a92014c9e845718a2e014c5d187d3066e1e7437486eb0dde24cc61793b7060e15c433e86b3118e47f45de81c107121cf67e58b868ae32e8c3ce94a50ae2394c5de4571a94a1bac37793b708660fb4854451780a6525a19bc0530f3a145c46194a300a6145c88488c5177a230c610892f189a1d543ce86b721a215c41e783f31a4e53fc5f585db06361d3ca1c833703822e8c5c387cd1aea304228bc0530f3a1cf4622957f00a61cf428b92412a6a2faa39ec51700a6442449986b313e630444638bbd0e7a2cf45c3473d8f3a0e2c79c451780a61e7461094130e7a014c610924117d631648079109189a1d543ce89a90f9a304433184c914be2ef418d8d2320a630bc28b96109a472ef461091c3170d297e0298c212212490439e89a90f9a304433189330f3a234c52f915b0bb61d3c0e081b908f23f4434b8e43271e154c6be4a5fa2120e7c18787cd1266014cb6396e32daa12740df8b8707022f5421c93b70baa5844ada907d22d6019a4d4c93318421e743e98ba32b7e17740e0943914bd1cf60298c2124822fac62c900f189a1d543ce86a30e7a2ef41eb831b066e2e8c3e68c110cc613246ba8b8713521d146268f111c022f524d4cc21185e44a4a8e473d80a630843ce873d282524fe87593fb127d1cf60298c212482442462687550f3a24cc35c86b52aca456c186940f0f9a5b1c1cf8d4903f25b54608873d069201149e784c9015a033c4d48fd11a46005c9f492d32251503e8849565061a1ad48ad893300a630843ce87d317461774a1c952d0382297a920c05322121e74a078bbd28c256ec3e68c21182256544998a6f2c4230bc920865911a207041c58b86ac43308418789332daa29bc5c395a91b7d570e4099578ab771e74a3087cd1e623042abfc7cd20563042a07c8c72212014c3ce8c21119a39dc3338c2f170e503ca0954db83fa077cb6654398c92199cb3445f9898617e44f48327064a24fa9e8c79d2afd482614081f724114c064638c20a213014c3ce9497119a233c3e695b71822231c3318c209edb231cadb4d1f850a0f2a518c5ad0b2515c62b88a308bfb1dcc68f8b5486e7067c88441ed863223743aa81ed06e63db42fe8a4ca1a31adc47e889921a235aa244c489027a4b1e17283c6a1a31adc8685259863625c2920c3ef26be5594825516b8d2e16d4a54933129ee1a6a4d4d565061e1ae482396db13525b8c07f945f2dae00e259ec67f16790cde0f68389066e26fc4dc8ce512e24b1c46950a98f3a39f424e5081903a101447e4a319462204403388fd02ca1a6a2b8c81d11fa0fec030869b0c5e0acc72d857115aa1fbc283888d109a191c3a787492ae606dc344507d861e0e7c24e907d0b0a578283ec5db004e164ca5493bb0aa621c228bc5bf0a2d3fb600a85729e57411c42690a88bfb35b44dd85fd13d13b2e1a4822b0e2f005c06740ff873e07e4132405381fe014c38b87cd0f3a230c46687330dd2510a38bc79d00a61f3407f87171186233446786490cc619649e78c13118a4384b3547178e2e1e7402987cd01fe3b2c46180fe9d97300446288cd119e53e4b38966c8e2f03fc3ce80530f9a1c5c46187cd0f3a1d143ce892d2d8235ac47e935d0bb6399c3a44d1991ba3fb255fd35d11f91c5e35b86bd0e8918261cc8e731fbe56ea2d1c3d1070e11aa287cbdd06362eba12dcc030db6301a07fc79d00a61f3407f825b1a32143cb6f8a6f2dc1))))) (q (q (q (ReplayFast.packedGroup 6 0x5294096812b0c9e02f461782a901d229340e8900f1a4618fc89684f32c1e00ea0e8c36f185e4db45ea8c5718b2201c6268755164e2b8c285879d09962a1c7b8895d1ab617d4261897303a20d3419187811b32250c41844cb8382318a215c79d119e2ffcadb930b071e231c5ea8b8718423c443278c2e87d352ac1d281c10d060104096812b014a0fa461086b32b6a10ac3778ff3276e10c4942442b8d3642ec0a1905287d317cc7da80d100c6233cb2a95308663350447388e507ce0cc42bc920312890aa602987cf0cee1ba41ed8c59189a315c6b68d5b03ca1d54774879d12ba35044038b2715c62d9c3e8832b133211744638c2109963d34154900f085610d4219912d276d0aa66a088e711ca0aa435783e90bf2257a7a6c39f0dd219dc0e08041025603a463194ab201e36ecb65912d2c1d318e33b88e50d4641f43a549998656014c3e786770dd20f6c62687551ada3ba462c8c571ab635044038ae316ce1f44116879d17fe24dc66f88c7167a2fac610927d21a2132c35195651e9a473c47283e32956258c6dd8285133218fc7b581f1039600ea1edc3db00a61e74631944b119a3d1c11785710caa310a7a3cc3d0caa309a751c8c718bd318e02983db18c61f3c3e8879d1d463d1c7e888cd228608bc8a3cc430cda2e128a1cc3d0cda2dfa7e8c0530fa21f3c63183db1d463d1c3ce867b1fa22eec467837717a6438407586fb0dfe12ac8834fd1845e30f45da88cd119e0ddc5e6916501d61bec37f84ab1da13d1e6208bb91e8e35e45c14f478f3a19ec02088cf06ee2f4487080eb1db2064c37d864309560044279801300753c5e61e901716fd3c064638c1e9d47231c92048bd845e31023f1d15b093518ae1c588ce88570e7c37483ed1a460f1cb0c8fd106910f6e38a8c6300a61f3c3e8879d07b62d5c5698c491896201c46b842b0fc6309c3158bb5119a233ca3e8e770c92196c1b783770d662dfc5e681c1008204ac07388bd12062a4c54b8d411e6a239480d84a902be3a8a45ec829199256d445e8ed08c570f6c02987d10f9e318c6258c49100e10ac3f1879d0c551f8e3ce87e3176a3d1c46747e38cee1ba462588d718921e741cf88c7183223343338b7f03821f8c78089030d462a5c3a58f350b7e21e2215c79d0dae3c5c61388cd119e51f4324865b0d662dfc1b788c7038201045da812b0e960ddc2e88bcd01ce34aca768ed1254e0efc2154f1798963124403879d119a233c1b78f17176a3d1e1c5837716fe3c445e64f178cee187c36b8c4b11ae31243ce88c71832199c5bf81c100823c440958bcd01d21f8c78b8a93152e350479a88e510f21a8c2df874a9e2f2c5c5ab87151e2e3f9c650841503162f8c37383ed0b2a328c2158ed08fc7010433b81c1025603a44148cc90cee0704020812d025602f406293fb25e607d48a1862f1a9a1a6c76895632ac910ae18181c1008204b424d843329ed0f6e63180530f9e1f443ce875507b6315441787e3119a233c324836f085615c4a71865b170a231c0e08041177604b4095837717a6039c7a38a951ee23b6c7748ae11b2e138410285431c86174421c92ac9e8f039c3598903121251dc20a95b5255a3a5610c95dc885719242158b850cce0e2c60f8ae9918e2eea215c6e906de315441787550f3a10aa43fc6e920dd1f8e02983db18c61f3c3e8879d0dae1f8c359867d119e0dbc4638bbb07160ddc5c28bd303820104788812b0e96039c2e892ad1a5610e4a2647e38dae014c1ed8c55105e1d5463187cf0fa21e7439e88cd119e538c324866706de2e14215c1c100823c44096812b17a60294074837717761f8c54a8a971ee23b6c79a8ee915c2365c270820508551f8e650906f17d213dc279803b1a464ab42ffc21327b910ae341839f038201040968543018a16fc2eb887f00ce0bc407f43db8eaa318c02987cf0fa21e7411788d716be2b6c1ed86b30cfa10ac46688cf06de17fc4818a951ee23b6c7748b5d0efe187410287e3118e313c5dc95b507160ddc5c18bd1017e3e5c1b48e430872451a2ffc36f0cfa1acc4148cc90bfe56d437486ef0ae2196c5c188c703820104095929b255a22f621c821906060bbc54882648857235c11787550f3a1b5c46688cf0bfe2ba421585710c4a18843bf8a4d118e35044f48bb906360cb445e8be729d21054abd4ae98cfa1acc26a85d70c3a1d2c4638d2b038245822ffc36f0cfa1acc4148cc92b6a396c69586970ab610ac2b8865b17060704020812d0256058c4348195255a4bcc317941b0612084c574442b918e2ee41c58377229a2e0a1edc8d7045e1d5463180530f9e1f443ce873d07b6233446789550c92199c1b786e9170607040208f11025a04ac5e880d301d20ddc5dc842b0bfe240c51f8a9515263ba474a442b8dd203a40698f11105233249fd92f325ba07d476f9143152a56821edc0530e7a235c117875518c61f3c3e8879d0dae23344678e7712aa1924333836f170607040208f111c4a04b45e880d301d20ddc5dc83db0bfe28fc774842b152a2a4c74acedf1db6586c5ae877f189e0d342708dbb12e6150c97992dd0bea17440fa908f28e910ae5e886d7163e2d7c38a8fe72d1610540c5842b07da126c373830906061654ab2962b22e917fe68e8d091fce0d445ae43db845e1cf43ce88cd0cce2e0c467836f0c9201040e0812d12aa) (ReplayFast.packedGroup 6 0x45940619606a2cb102c4248385122d458e4248af8a287014c854825d80a61e74493914326ee1e7412e914300b2014c493966e930f04c44c382f8818704ec061861d02ea1a040e4514da9ae051a8a1c05929990976029892714161e747e887cd26ee212412e90baa23f42a438085dea1ff018c0329606a1a31f34862c79d2ce542a642489148cd7158c3354a0ba1521f340298a0b12421e743a288490dda2452854c0530fa63f4404b8849125214ecb7390a927462af4b208917087e0f52854c849125214ecb7386ad0ba62af448b843f002a0f5204bc09700a53f4602c92c49417016446443d58022135a02cc8c700a621243ce83d500b2225c66188a38dfa245202cc3d500a621243ce8a0b125214ecb7396dd00b114ee22087031235016602983d51416009c02c87d3252a456c29d8fd10086025c03093a31092228c3f74fd180c20e8406281bb21a114ee505802700b21f4c94a805312520f54424879d159a14a429d911e91474ba44514a0b8f3a0f545058d23a18a2332451c05323aa245c7ea90791146348a505c3d50f3a5b747e88a0b17dd3f4602987d301fa0f543ce89a880b30f5402988c51092016495a89291fa21fbc3f6868f123642a497450d1925235241a4849f03fa42a622096e69fa310dc48d8691194501661ea879d0e8a01645f787cd141738645c9405987aa1e7402c96028757039401b405987aa4ad402988490f9a282c8548fd102e205cc56a87ef0fda0164347834907564754a3f92e8a1531f3495a805329b63f44031816702e65b446c883aa9fa34ad4b0380529a471a1c2a14a0b8f9a0f54029879d01fa26a646688cf1bf2317ca6286fd2d4120ce48893570d4118ae37e867b28020394b3c43d580a6212490341d19bf243fa02bca511e6a20cc5ae82c910f5014e0e888c300ae014c4d4434d850a348c65c8a7480a7015c02981d10f9e1f443ce834d07aa23145c3862b17790d3602b805303a2315c5ff8c4d118a0d324d9c17b0359132e50589b286831d5468283410edd015e02b84cb0f3a43443ce81d100ae458c3ce80530f9e074426580571fa245348a18dab119e332c324838b16e624c48b286e921514536461914ca2cb230caa14fd18d7a1adc7e85163918636ac862d1092189450e4619143183945365d68f5516d9450e8e18b82a21319b43338c16a1a32ed43158b7e9fa33f44467838b218b2ddc6fc8b7ca17f2ecc3368b6ca0fb2e9c1c58b709a470a147b54b519772297e5c18d79188121f617181e1045515ce46f90532189015e02987d10f9e074452f805707aa30f43ce88c328c5021e4618c5e80af014c3e887cf03a2132c52f8d23010e015c1ea8b50854b230c661405787aa010407e867b054a1e744618df9105e083460d8bdb0ff6015c68c8ca12d490a96417879d187e2ecc3fd8057119e34641bb86d72d41021e3ce8e6700a61f3c0e88a5f20fa014c3e887cf03a2297c1ea83a5008242fc1528817195206ec6d5812d0256031c0b18c5f1a9a178c34f869b081a021a152d0bf00a61f443e781d114be0f5402084cb0f3a009c46188fd2c7621f491792a30ab6150c28494931b56233c152966b1db203ac243929e854b0e9432f90d1176615cc1bb94b122c60a9285fc0530fa21f3c0e88a5f07aa1e7435e8cd310320c24b6d80271986014c3e887cf03a2297c1ea804109961e746dd8dab119e4344b358ed901d642fc87050d1874a010407e865f14ee2ecc072837702560a94b5090bf836a5482691c0530fa21f3c0e88d2314bd41f669380550d82156c01385930b965812829c8df217d348e1ea8c410f3a230c41843d5874a010435b893103821a0c71295bf07aa1bac377929b28164ab202bc79d00ad297e265879d22d6014c0e884cb14be1e7488490531186348a829c79d0d7a3f443ce8ccb17de37e45fa4fd1975a3ed66fc8bb280af2a5454b8f711db63cd402b4f4d857a0ae41324e958db64c82691ce6700a61f3c3e8804109961e744678c6306de319486980eb1daa2a649404a5f89960744029879d14be45ac46184cb0f3a233c6318f1118c9318e6318ccb2b9d318e5d68e77175d015e43c85bf0f3a1d544178ee900ad297e3ce910893332fdc1c38bb492bb3104418cdf918391abe9528f528bf3154c2ab85088b931a0c1d180c5037a4152265c8c503a10fa61c788ce87b7178c2a14323a1c22cb486986fb0dfe35fa0e8c79d07b6074462283e9177a0c8c6bc8b8686470f6c3ce805303a231143e887cf06460fa46fc8c210d022334a9e914921c203ac37d86ff09564eda215caed21750fa61548c4486470f6c0298c57189a2ffc191834d99962ef2198c2d5170d0c8e1ed81d114bd0aa66fc930083a30f6c62c805318ae31343e8822d0f9e1e7438a88cd119e19241b7842b03a22ef4a9e838b06ee2e1c0e080411e2204b40958c2f01ce39dc61086b30552293419194ab201e56d42188e95276d0c8e1b788070eaa2c9c5718323150e3dc46ad81e9065e25cc31185ef0bda36643bf894310661722191cae316ce01e425488e711ca2fac1e783e7128a10c49e0856b078a126c157886885532ef438a8c5718b2201c626875515c62d9c3ce8d6d1a8225746ad807903ca07bc5f583e9066107461ed879d119a07445c386672601074602987cf07b61e74466842b119e0dbc3248c590fa2231c0e080411842)) (q (ReplayFast.packedGroup 6 0x2f4266ec55b19b93ab649e87cf0fa2014c3ce891f087e110478b92ad2cf114e683780590f9e014c29c881f004e3ab469593010102065c762c86b123d3ab602c8539103e009c83787cf00a61e7449e8ec52446247c435808128c6310c3ce95550d761afc3398eac9d8b016429c881f004e41bc3e787d100a61e74a07882910d6020476294638d365186a7b96e89d8b207c01394c129de3b343ce86a30d7e1aec47285e3150e3b6c46686491d5a3d1c7f88ec50efd3ab6b3c956b0c5e13cc756540f80b224f4029940f0882247aa07c059127a14e440f802720de1f3c3e880530f3a503c34d94f70c3a247c3398f16a81f1afc35d917527f710fc48f4d1186ee547a29cd06f00b21f3c3e880531a2224ac35986970ab614e435986971cb634ac3f287eb004e4c049588141118e01ec20581f303c60934b6d45399a5614e4728c197123d14e63ce93011ca214e448f88271afe0aec15f946ea44710fc22091069a23014c02c87d10f9e41bc49e8d110f3a3c5c91153218612126a911cd110f3a247c43092952642396c34d92230a12050409b92a30ab61f943f5807b00ce009ca8782531cce150a990c91f10c24a549a086bb0612178c75086491fe20e9402081b5025a126c30b82c10566150c65c8508a567063c1b352958f3a52f278bc93d0882243ca438481090e4c82688c5f30f3a19ccb3c94832ad636ec270852f252a3f544148861255a03a407780f3032a500434d86a12c9a0a0c0f986a30fca0c2416183cf091a3d341028f17150e4acc6258d1117a64dde1c08d709e2f3b6c3c28f16a52b10fc29d92aca0df014c02c87cf27f641bc2e8892b26ee4a5440f80270fa21e74a71940f0d2e16c4a25c8cd2873192444a9542a827350452c88e71f2a1f6c4158be719be2feaa07d4ef0d461cec6b38a871db623344aa95b128fa550c77b8ec580823b12837c4f720dd4fee9bb879d198601643e7879d09ee4fc6733863ea6ef016494a881f004e020c3e787d100a61e74980937727d6247c2d785b90b6a1a5c9eec60d0a860104a35537781064c0449e890f290e120424393eb26432334918c64924623fc2980c6b31a5619f496ed4f70c394a5602c805310be158494a92a516094b1646d93f0a54b164434b52958ac2014c42f87eca4cb112cb0c807aa4b3306424b96c8a48306340b09572a41304ec008855300cd481e2c186a0a3d3236cb2f511f8ac2381cb3a8ca68857158421550ff87ea4822868c8112961431649090a89c0f411c56a42cf87a6236c6a089d119be0ed43fc8634812f238492c405980a6025c49482cf0dda016487f879d218a177446686492636550a445c31f13d10b3e02c879d00a6025c494916480b3016402980971252230c87f879d11161bb43598d2b13e61a5c4eb82cf086e050c48d885710aa480c8838a4d2c3620a448d488b9116014c04b892921fe1e74463892921ce389c55e96410e06215ca5e4afd90ae4992445c053012e24a487f879d28d101660298097125243fc02c879d1852222c37689f31c26302a446c38915f9222e0298097125201643ce90ff1852381c61f409780a6025c88f86ed23d2222c44690ff0f3a4344af35143983e193c61650d180a6222c44690ff21a1447e029888b240e2236463805311161e74446911f0dda459288fc0971116447c3e6805323aa1124223844b2c820044b21511f911a014c44590c521ff1bf492090fe911b1e74a568053012e447c35986ed0f3a2334467864918ca51cc4468ec0a23f014c44591430a65222e029888b0dfa249c3ce8cc300a6447c44549a98f6e3142445c0531352222c04b80531d82231ca335241914659e4b2091d510ae559a903c79d22c9480e41488571da2004c00880152732534453851cf8106021442a8451123545d6ab980151d5943fe37e88a32c82475442b853b249d025e04b80530f3a43fc8ba91cf24061f3446795ed2bc653145f88f3d2c59480e029809721fe473c8ba90c4a39f1bb46b288a30a7655bcb2088570cee493a8bac05321fe1bb404b86b313e61a5c4eb82cea1ff025c029879d21fe45968b288cca2d7113448b51658c92317cab586fd255e19028b1c44f220d43fe029809721fe450e37e88a32c82475442b853b2ade19cc927453b8dfa066c0cb853b0d41025e029879d124e025c37e8cc300a6025c88fc6fd124e43fe3ce88cd18d21f34ad5409780a6025c4d4c9270f3a23344678d230c9226a43994fd1a9de359cae487b70ffe337c5f7932f17e926a68848c5f0f9a26a487094c51789025e4638053124e025a29dd6792ad1025e3ce94790f9a59ba02cc0531092025c44b8899208e016429d8add8dda1ae4505c1bf0e9d14ee029853b11461e7448a870124ca52f21eac3a50945097622490a100f9016604b80531092225c45180590f3a245437694ad289d030eaa88adc812f030c04b80531092030c494853b1416016487f825d194e245437683d50f9a4c1c566c92924c90f56029892910921f4c88f830f115d0976029892921fe212429d96e70d661afc566911f0f9a174c57c853b1c4e246c21f945f07a9030e505805310921e7412e88a31186030c7e887cd228619ac48a87030dda122cb7394b2a287212435993410d76447c18588ae8187014c02c8a0b04ba450c8b187030dda1c0442488a3004e14cc3e693072dce07fc205866b00fa) (ReplayFast.packedGroup 6 0x4fba6f8c67b1be144661129118a0ef0ebc83b5081925e420290bc6ed242d31c61958c708c7316dc31c455f810a157a912c8c7005515b62b69224a77323fca5a527792264ee293ac18d24e92b2625a8ac8a0770b0493b46dd874a40ea0d3c6dd034e1c92b22cc751771590e36d8d18a61333cc9849236ac771e846fc56359b562fdab16c09d04f158968e18b7c9f8b3f145d656218b621522535c8b313e2177a1baca6b1ac20dd23d8d6210f621ea45cf5621981a1eac5c8560f8a0e346a74cc5ef1d31580665a8aab0fe957ee2a4854b239216e4af6c075123d1cf639e8c20abcf1384923c5bf0a8136862279398917b004400a92b92936018c2c192469177310c61e88bd18891ed63da88bb1b4157664b982a6a2e745cc15355bf90523a9a067c0a702c6033a66cc31f19b107b63d281ecab7716442c488b2ab430064a4d86a0ab37106c5f151b7a36e180aaccca55172905a6956801102d145168a28dc2ab2f573462b559585d208aaac9cc55105e3162ac7c591104d55fe03d807f00fa45d21edc03b00fe0f6aab4ccc91056314aaaac0132a0955462d4949d8afe17826d1d49d17d50cfe6d1833eaa8b077401c51b1a3622e52941d3b125055486a908640aa775514997552dab1e2f6aa90c63f097a0cea97dd2fb1779547e60d88391841547635a85530d2d539e5f18c4718962fdc3ff8cf919b6337aa6dc64f1839533648a94cd1231535e2278ebea9a3176c8ad54cd88c24652a5cc6b30d2d0cee34b833b0d414afe492891893ab3374582490f8d4e4afa29cc31f11b60f4c66f841713a90a9602c80530a72243c94f82a4a95b2edc7438bf8a93716d42b35475817a01ea94fd2170d6e248c34b85b520df465448c42a580b2243c94f93f30f9e14e43ce906f28ea1a6c34b85b529360a92837c059121e4a7c9f987d10f9e014ca3a869b0d2e16d48ca886b289a1a5c34d879d2cf218bc031906f0acd4a7e29c80530f3a231448a8925253e55d2a4dd6790c5e02a4031932b09e6159a94fc0530a72245447888c300b21f3c3ce914d19861e7494f8e67226d524e7758bfaa8fb3bac5f3546797f20df45e75463984e20ac6155165a3762fc203ac08300e94536226891e921f01643e8853900b2014c3e7890f12461adcadf921710be2184920869a921f14e4029879d121e24944619164921f014c8a6886110be14e446294750d361a5c3f2890f28cd4a7eb3c94632559243e94f8fcf00224ab4562836d121e23f294fca99032a4a7aa3ac5391186014c3ce88f122c90eee13883baa897249448a514d8a72014c48a891f11e223bc876869b1cb6329c54c87ef0ab6565ca85914c8af315e4a9d5439872e03da9f9c083010221aa9eec92b1c4d4e4e33c80f4a60324ac93552a9981e3ccc60f5295999600728b1d56525621a5a839c1bd0e9541be2798e672ad511862dc84609ebb02a47ae86a10b061a6a756c44f1f2e4e4a574c4f72ad50eee09783ba93b3542cacb807c8d5f1d74839453f8ac22bb229dd487123d14e602c80530f3a1f3c29c853f15d21abc48a853b29c51abe02980590f9e14e429f8ae90fa21e74357853b20de233446789550c92550c1b7804113b224641768f172552070422849d990523ab448c8a8715120bb49f2947f089e3dc479a801123b651d44ec88789d5b389c48c82ed27ca113c756506f95d21e7442f85af0b72207c013944a95d31acc69595992b7e0634980453b8a76246244ac8cf06ee2ba23a3c91905da458a357c539122a014a315c561160914fe29c80530f3a459402980590f9e14e448c89150a760bb43e8879d0a7e4a54220844f119e231c632453f8a761e7442f85af0b7216d440f8697004e4f7229dc2ed0a7659e46628461255914e6029879d0a721abc495853f183e2ff446694e31a1a4c2c3248b8521c22f4a29fc6af0a7241bc02c879d0c5653bc40f94c1004e23343ce805300b21f443e7892b119e0dbc3248ecd28fa225448f882910d60b8404082eb27e655aca1c895518c6550c29f8747271e4a6a9f9c79d09c214bc3bf8265149a07946b68d5b29cd22563ce88cf06de1924029892b00b222544aa95ef2b9e56c4aa1882b19be01049548a890e8627d4b4348958f3a233c1b780530a7655ac32093f31afe14bc29482df089a22541328c6503f25592a3ecc1917ee4c2c5e6947d1a1a3c445bf462b80a61abc495853920de01643e8879d0c56218448788cd119e19241b793f32a8651a4ae7930b29072f1473b8bc6a8df59149315469abb2039c94f53f38c824ab407993d181d2530a207cccd0566103a315c0530d5e24ac29c906f00b21f443e7879d123e18ac46688cf0c92550c1b7804125521d0c3a38e5b0d2e14242069438a5533c5c095929b089a4ab278bc191033604aa756d2f91d7e476c66f462b80b21f3c3e880530f3a520c33b8dbb0a7659e4ab58d7f255a14bc16f844d119e530c1b78c650c5607d413248958d361d2c31781bd1ddd1abe29c879d0d5e5392265c4cb05ed1abe02c8f17103e009c766853920de1f3c3e8879d1d5a4f4441494ef29824aa444a8a5b150e239435195fb0d5e26a244acedb0efe233469184e10c92225278bc0590a7241bc3e780531e2e21849f954638d360654b3c53f38f3a23346918c5f27e659e28edc0110026476aa07c39f03ea0d2278bc05920de3ab2445d48b1116))) (q (q (ReplayFast.packedGroup 6 0x5de4bbb834b2e915de64619779086e1bb483d8703103e5dccbb497532e4e164c9af83c4aef310dc9b0577791861bb463487010e065d14376893d1f162194bb48011213544ae8958bb2aeeb0cec2b392c100c618babb9c7010e065d5a7c5cf8b268d5dc648f819725821a8425b8790abdb218caf6576f889a5612a1bc297286d5db695c9539240e53eabb5d1c92d8d1f0e227844d0f855da6380870300295d9e380885f08555d96008801500695d8e008801500395ab646c882b1f75035e96180d683531f0c7e796ac81af2f745df8b71174e035c0d4975ea11301d42288d7f21110dd65f48bfd18862f4c5c28bbb06ea30b2bb0c9d70fed5d7e1ab8d6127995d763fc93baaeb71c046c4575990ba49bababc5052e155d568328facaea75c2425b970aa90b158c95c4aa597ba2f6ca428bbf154a2dc2ba8c85d0fed5d3e22595d0ae9b050c2259734ae97213c9a357499f06219496f57478036004c282886521195d1600994af10ca3a52ba1c86500fa13d43c8574188921b82b9fc5890bc55cf6431973b89fe1e42b9ccedf1d195cde6698a42ae6b0204aec57339c8e004a782c8d71e0a240ab98c2af05215cbe34a85570e615cb65fe842117a55cae2db85bb0f215766aec83ccae530b8416e8792ae4f0b8c1738792a83f07dca0f570dae1a3072b92c14325815c8e14288150fdd5c86584856316093be60a28ef919d525860318960ae3f158442d8cfea40f16d42d88eb09df3481c77c571dae1635fc6628792ae370bb4436568591ba5a12b8cc82d11ba1fec3ab96858fb65a147ac57178d2e1a6c0a1970b096e00eab8ac4ff192d5c4e00a80132dd55c46b848696ae1f021404195390d2d4f2e9e58378ae1b20b460d5127a24e311274ac79304420784b0a93469a2f1b6c68b8e94ae171e5c7e78790ae1316d42d88790ae0f1e4c2dc8796ae0b16ac3a857038286066c78a570190523982447c69b0d42223cb25c5b10a811df603286b50ef958f6b1e83c5079a0ae4b2556ffad262e12b7ec2b51ed53af63ae87dc8f571eac75e50b7863242dab7dc5d50dd622c418684832aca1d3ab7cc8d7120e374480d525b8ffe496a730c8d71cc15bde15f8200adeb511403356f3aaca58aab78c2b52d4a0f2ab77cceb050e09f4b15807cacc359845f156ed91ae58e22b8c571184d5a4e5bf822f17055696ad28bf6acf32f54ad38bccaa3f547c0a196192b6601eaa8fc081010659e2932c083198e112c93293f2a5e32ed45de92f11775330618384392d252d6ea8f8c1895af2b5c58d8b5b19815bae01d80370c8d5ba6101908eadc30c14b6fc21904d9496692c8c4a8f47312c3aa87a2a58f4b1c1e5555f8886557ab6ec8b311520b8418856d98ffe2edab6bc0f3255926a6474901b0ffe26a23d1c7a31a0d5b46182826cad8b0804a1755418c7e1904b6284f72a815b3e31f8641097a5b02b66c2e305d20f12b63c5490a8e161c2f147c39afa0c523d8c7b118922e6c3e18c08aa833bbc960c6a125821a6a942c44325093aa6aa08ea89d1b0dc474656c58c7e190425b96c19dde1a82b5ec2bd04055ad631f84bd0d2d5ab6170826cad4b0b042094def81d637bab50c58f09bd5a4e251849d02d6071267dccfb18f5570e2b0869ea8430a34b4994211096004c0a183cb2b8649f26e3c5e71b8d5a6e05e80e101555a4e426828b28415a3e12e8013295e499239ec73d18310fe6413958f07f15a2e7278a7499df33bc22c568784ba48ac9328ed09f0735f49568f8324c520ce41987f6abb34664148475f89d21d7a0eac31906e20754aec567d8e06112c48c4cd78896499212ec25d028a335a932c1432b660204381967924c959ee224844b1d7d59e62b1853684bb2184145825d0ac61fdab3bc7012456158442f8ca50d424ad4ac783c30fe559d695a958eace311244309270abb3235c18c842106e25762b37c5612d9e381aad3d5a717a559a646d88df18b150be137826b05ba08aa902c8db19be50bc47250d1a1a244020eac1d52409598e02192929f2722c47c988aaacc3368c5f451b9887e46e253fc011002a004c53f565f8d0606dc3a655e98d0617746da5569924e42a26d4c5d91b51396621e8e58a8d30104a3443838706378a4a0c7fb128135d63318d74a84b4e3ca125283a55a4a0a908d21104010a6e498829aa92b0e34580539d889a4e72946c8732ad1362e1fb928c94c72164451925d1b1624543838d7f0f363a1417287f72962161496d47a98f52298a522c8ff148911fe822847ea8d31a04a4a41d5806207524a0c8dd1281145e1818516a46348c463443db806a0f6aa12c3a328d10bd646d82f4a10b4214af44d67a10a359a941cd7d2849484654892108537231414d4f6791be3d9a3cfc3932505015e3cf80569dcf1404773518d88664632a75c19529d553b60ca94eca89b0204a26539d90ca4e72668c7e919a14d3e327934e80bf1e8402f51db802a476a88fc701223d3c2630b8f089d87198c7614e8391b23a0ab2dc66f1ae94db61cb936c87d71bf41f5530592664c129a2c7c726891b7e18d86de9da7195c769511b844a446a56ec92b15b90c8e1cb83229e570184795425d90c20972980c6f9260103fe18480feaad31ddcab4448b891633aa6d7c81d1b5d553e18d954ea96b19c480c545fa8be396aa4cc8db2931502e1cc940a9cdf19e473753ef8de6) (ReplayFast.packedGroup 6 0x331e73386409243447c7fe945f10b21a5c34d97730ab6065c44b89d91d091f7e016800f0dfa3ff4215945f298e14cc359958d1a5619c40cd92dc8857216437e97410856331c742402d801e1bf4016884f1faa1f7c04097830f9240fa3efc00f0fbe00b442789210d76228c4948e0b23131bf404285032bda4eccbb64e0b9faa35fc37e91890f35248601687df001e213c45189291faa1bf434b869b13ae065ca7b97730c3a1f24463864922b11f7e016800f109e1bf4ba096bf198e3a1428186470c7e19d4307ceef248900b600786fd1242382c4318865005a1afc35d91750fbe183a93dc14125811f7e0cb819b2b424b04699801b27ad183e490802d0d7a003c3ef8e0b0dfa218c35d9341123224f48c486470c7e4f54324860f119a5dec3de839f2a95462628097750c1a1902016ce0b10ca218c490800f0fbe00b437e869b2ee622f493d81951a661904280803b0c923e94bbe4e0b801e1f7c0168e0b225f140c3c84e0b8dfa5e0cb8e8fd49243003c3ef802d0dfa5d04a88892110c63be470593411ebe4086225814323313d7e43196fd1a024f2a705c69b2e2e050cba249218dfa5d046638e6b268e1af4b8847df8dfa563469594b50152065428185011a0200ecbba94af1fa900b63ce800f0dfa00b43ef86bd001e1bf4bab8fd5114624f42208e850a063d7a3efc78927e1024e45a87de805b1f5400786fd0d2e1a6c4eb8093005a248443187892b8e22f2490c6fd0d363f548978197087a53dc742861d0a0619d4777864681271bf434d86972e8233ac0a195392dd6230c00988631cd5003e00780930d661bb46958ca71cb63ff40cb85051afe1332049c00f10b224840498ffd122a517c299911f0a0a13343c88d7f05d21f2444b8197089e1fbcb268283044d14ce2998d6790b224547fe93410d7a14fcbab893d193f110474245339ffa2164653869b005a065c7424093801e216449087010e0641ec57c809324ce3c7cba988590a66158c28284cd1afe0b8c92e88970fdd14ceba8902105ca4972049c7010e065d1c007885915f241ec49080930a0a230c00c85631c165c82049d1892e15003e299951b1242003c3598d2b0d2e5dcc48c86e1123e249c4958863117a49040a080930c9252743a54093a9aa1acc04984b70aae1e5c2f0821d0e9619fc3f1d36b11a1003ead586152b561af449086bb26821afc3518c690a66546ca43882910c6219442791751ace1104a6a881f0612003ca4d801b096e0a5c3cb821d193e5dea007c33b0d4249040a0809309721e3c007977b073e1f8a6b3c93d1232065c22786a10a9a2334bbc8d6711a22a24a3389f519f1521ead586bd18d2546c48a948712525dfc4639158af03247caf6971caeff546c299978312425dfcbc0578381065dc2bbfc91f2efe113410e93470b621e52bc0d51b123e14cc49086a1032e364cbbfd71508a1521e48f94872efb231cbbdd77b119956ae63485332a365dcc48f884f119a56ac3de57738d2e5c24bb955ab9242546c2998c69118e230cbab95ab10c62334bb98919127a3eacbbdd77b11a1024e049807aaef71ee4b3657798f663152161c3090936090c16157738d36065cb8e55ab8d2e247c89784412e123a12299c79d2a3614cc42787c9122a24a4ad55437802e102ca1b503f8106065c22792c10d42006c25b903ea7c33a4c5f24533a7c21acc299575790ca1b84abec915087e24f29f0c7d50f3a546c49086970d36275c29997572afa24ac89788630f1622f446688cf2b52231c9f08c64a25f1a6c34b891f032e114410e912f1d095d5e34d879d01025182abec7d50f3a5d6c48c8197002229c2016c8650dc2245421f802caa3755f442786ed0e061c04a8d93472e2a5ddca275753aee6011c00c97530f221e4c99f869f0966089430e81472836231c1d3868b02c2048a933c92924cd534e4dd8d411ace534aba4c027280647340a3571590ca49baabed51b0dda31a438187012ee65c2cbb48d010f26086ca6ac7bd1199516ea6a8be0a3ab35044e891d5193a4b145eb51d597d2523c5fe49219242216412e907b08563ff42258e84a0f71c043818e84924341ecabe892123aa10dc3e4945aadfb5c5400a557d9242546e3ce86ed289d4d8e2249360a0f724843ea907b2e821e749b186b31a561a5c675814314e354e45389747042e218c8974a7194e2384c542536398d23a84490511587de0bfc24d43e787ce251283dc70112421f5483d951b004e44549149768a0f71bb463487030e025d1c83d976900223a3a83dc9210faa1c04432821b20f614143cd507b8dda11249b18f8b12421f54432907b245212dc34f813d1186207c49e859326be0c0cabe80669f174d0435d86bd0d2209f4398893c924324847c59511ae82531c4eb973d0a6d3e2e49087010e065444b85492192425afc7c5884f122a247c493892918d2231c0158c7111a150ee03f81450d4216a42d88795044e0c2c45682c12df93e2e49096bf28763e2ab5fd74106963b0422388632d7e3e0aa1dd7410d6634ac34b81432a725c24bab4f8b918624846348f8b086e248473588631df231a4ba095d128753d5e0da8f56a8775d1400a943a9f1739ac4319741127a59f49318c771d7d248638087030dda5d244278f8b268e24a44908911118e5c9cb9483cd078a04f4b5289610bbe22b2bbbc7b90f762e42ba4c7030e02)) (q (ReplayFast.packedGroup 6 0x366ebb4801114df004c00e8b211dd519d64638d9b089219d49af848989125bd233ac4490cea318437e800f09aa29bc34f8557079a0a1c03e946b242302fc340861c94df11246cd80652422003c26a89170cea31844618a6f0e061c0437e8695028a493c25c924500fa0f04b0b84db21cd493e26a85930b7e018c63094c109c214a495585270c3a03344d28b151e8e43e493283c5079e1234927928528b2442cb568b9ca4cb09c417182db04d2516488594111739493e24684932535366e4618449127a245a33ac8c308921c0c380800f122e24f49278d9b0ace4d7c33a4d9b927a0194908962300fa05146db92c705c60b6c2468f9d1b3642c46f09726a49f134427a879b09720b8cb974d9b8f96099a537c8c3103d19d67278e0b00f9170e21f88611235056e43093fb26f9003ea88815b0b8655a4007460f981e366c616400faa22170c0ad86b3194e1a5c2ad85e11a56003c0c6874b0c92571a007c00f18c254442e186b30d2e34ac30794f71cce4992307c00f0b8629bc0ad86b3194e0974768959f1b55170e2e19753001e01640ad88492a2253547ea945f0cea141c307819b1a3519d64248ca70ac21afc9a083eb208e16aca97460f82b654444248fd528be003ca9086750a0e493c68d844d0c1d1ce672d86970d36156c09b90470e715d4e0ad95112c1f2124a39d7232175170e46385c2a4a33f5448a84411279170eba9951102b6003cb0785c32a42494442f924f0c1a4a5672d869b0a0e065468d52518b86003cb0795112a424944ba9815b1faa1104927860d194d170e6349473001e583c46192951052302461e8c4917c6312c01687bf0b86236cbbdc8071f754a5663488c3001e544429d94732529513e74c89e8a52b2ed473d8bcca4a3583c461951102b6003c49e977b10be4a54a27891928be066c928544f801e5444ba988c3127a056cbbd885f2efa4fcca275295801e5444ba988c3127a056cbbd885f2efa00440098ebf002a4a5459a577d981230f476886691ec25dcabbdc8c3127a544448a577392422f32b07c15b11865d4c007977b27e65dcc42f8cd7255a0054b07944eaef7056c461800f2ee6217c66b8ed0aee754444618e6aaea754440ad886127f6056ca88886126fb230c9be55afab5e0ee2ba3c2db0fdd14e65fb8c4b17c614e45e6552f8fe60abc45651b39fda4e6475f8feb166924767688921241e2f32215c39706cd056ea88800f02b61acc34b84bd296a056c48e9511085638ac6f591b310aa22f4220951aa36724ac48a4e518cfe46ca215c15b2a2224749ee800f1bd6394432488c7085654bab90cc75189d10ae2159473919a4fce3d387ad181937ae49589ee923b231c48e4a7397ee36945bf491daa22056c35986971a56247449394730bb617542b3891510ae54e40cb8918923b056c48e800f1ca219245398bed1c122eaa539cdeb133229ca728d5110d661a5c695800f24ca53dc6efd3f31ca12476a88815b123a231c6ef491d9a56050c3598697124e51cc2ed85d50ace54e4224891ca8e7249c69586b328e61d3c33f9428a4cb1acc4eb861c9bbf54440ad86b31a561a5c0a1810d18ca003c5398ddf181a2fb46658baa9bbf54440ad86b31a561a5c0a1810d001e377a086cec1088e16d4a788fcf06ca4a9c1b683ad021a19fc30e4ddf98ca377c539d60911a1056e46394d52a22003c932815b2a4219244d28e2b12522464b208441249d056e9328a7329aa4d04a88800f086e0fbc90189a50c9218fc25e815b0789499653994d52a22003c932860d2a41499653986bd29aa4d04a88800f24ca41bc63287df119e1e846048669187941be223906ea4cb24f473592651232111c8ca8cc52ade16d432386752d815c5e18581f904dd59262df8ebaa9cf2fb41c38baaa723051477c95a10d4216a445682af05723daa837c34b1d82466442b885502863e0a539d511001e1a5c34d84bd2c92230c53996b50c8e19d432480a9032a3bbc9c88fd51d82105434d812f118e00acb8b93b294e759248378a7329ce24a4a88869b2a36065c48a88551179546e4948918a9cf230c5398c69001e544434d812f118e539c20a802b2a365c5e6d58c4717c61ffc962551b9886546c61654e7801e29cc63488c32a221a5c2a6891f105236aca734a73ac9254445399203925227ba539d6491186231ca88869720de1a6c0a1953919d631a40078a731d821f7a84dc013213529ce41488552406004c8838a4d2c3629cab24d06f001e544434b84bd0d365924b5a86470cea06549568eef0b6a230c29d5649801e31a44d2506f801e54448378e2b2c925ad4b88c64913495afe7ce89ecac9331a4a88906f1c56571e00789a4a0df003ca888697097a1a6c83788572b8e5ad432386751faa113477755c7a0de215ca888c69118e247c22687deab57215c224891ea0df0214a88800f118624f48378914aa97112448c551b9fd62ff2a88c6fd0dda5356007949ca98f36ac768549d98d2521e6d588cd27971ee460453b39b56312a922c7010e06382c22492c7028a4912901c85724064b763d08ed0a48b0f1c1e286952c920a4281fc30b04de0afc4564e0b80260a1ca5783c4924331dc5fb47df98ca2342215ce7b176900b65da83d71895003e007802d14c61f7c88f89270dfa3ff4215885912421afc9a086bb208e177c3f794b1055e3a14456819b0f3a) (q (ReplayFast.packedGroup 6 0x159c2e884f90e96046c2a142938dda5d042a985d714de3a120f5c8c7052618540f588c329de003c14994c109760bf434b94f11d9214ec9f588ed111e318423f88cd29d2516c58a865507ae2f72447c2fd0d2e0a4c76485b1118653c440f80270f210a4e14981eb05fa003c4478c61054a2c9495186931932399c2a04c998b6212dc9604b25911e0a4c35f81eb05fa003c350833b164a0504053860d0c8226947f88b1528d24272592c1eb05fa1a844478ddf2571223e14986bd0d760bf40078b250d424a8c3068c99003256842b3853b1a06223a64cc2930c1a0bf459286a12546003c35e975703d61aec64c801b0ace020c447976d1a053266149860d05fa2c9435092a3001e1af4bab81eb0d761afc64c94fb22ea13d47fb85410f965d4c7568042964b003c17e82930d7a5d5c59281410022218c29d8eab1a071f2cba94b25801e0a4c34994d50c1a1afc0f5862f05fa3ddc35e86bb25722c941ed818d12323e9449e97531a025cba149c2fd0d3607ac1498c611bbe5182149c00f05fa1a6c461869703d65d5c149806500c2340cb7e9573028e526c2d89709002e14ec3cd87cb044d340e17e869b03d60a4c030862f00ca003c46186972546020c0cb818d0ace246448f84f5127a340c7d5836d1f2e010c3c585449a071a6c030862f0d2e4a8c688861322c2150468095c685270bf434d88c32eae1a5c149814124110a4e00782fd0d36230cbab869703d6336c00d829310d2159c30e92071a150a4e00781eb05fa1a5c34d88c32eae336c14992a300c6154c0a3862f2482065c48c891f1f4a24f46818d118c3a342e32486812489340e30991611a02080c0f1878b0f1e1502680c3a51041336e64c8a9f00ce53ec09b8014953f018c2ab807b028d07ae46381ea91b31124a224489adde2a7a13ec01507b507ae17e800f03d64d0435d86bd0c1a1854735902119b609f42239619123224f49af848913da21ac1408c9884fb003c17e81eb0d76183430a86bd1cd64d048108cdb18c209f4aa0946a84fb003c17e81eb0d76183430a86bd1cd64d048108cdb11b209f44354cdb90c6178c53748ed98aa2eec7f08bd291b316e42d792aa8a6f1a4c0a1853700262c8213ec1eb0d461afc35d86bd18c24d0413e84491d9a530440f8cdb11b22a1c7ed88ec91b33dc44678c6511b21dc266dcc5517762f4c90d8c4a91b3079445241eb85fa1a5c34d8ceb0286230c73594f103d6458430e8649134a5d047508f5e83d70bf434d8143118639ac34b85b51f9e53c441494c12546153400786810c3a29bc7668c6110d646540f595dd079e3404b0f88d90fb6336ca744d0197763f8c5e94a6fae82340400997650a851f8662a8bb907ae2f9a016c02d17c5024e04987e085fb1c0c38086fd05fa366a33ac2a11a0615b217ec8c705fa21946308ecd001e230c40f87030e023f3c48986fd0cea1a8c35d85e314de12ec30580272ed64d8ca77909f134929be63089a50c923fc4b2b8d108ceb0bf4432800f0e061bf433a89a51fe202fc9089403027602a4a3496f48ceb0bf44328c61001e230c40f89130e061c0437e867509a21354a01802700fa29bc4d2906d0c923fc4030976b00825ba2537ce0b26be233ca3c92a718c919d617e8865001e1bf433a89a50c923fc430e933f25464994955467585fa219463082e105ce003c46187030e023f3c48986fd078a0f3c46686491fe22c547a3861d2bba19d499e88cf21ce0dbc7cf467598c2530400d93fb0b7e3f8c5e98bcf2d5a2f4217ec8c70cea1af440f87010d76178c34893410d461c0c37e800f14de00449b194ef1f1612ec784860b004e432c9378ff1162a0bf4895975285fb0bf410d804104da09a41b783a503ca53d4685942aa4df39649378a369f1751347c589a4a89b19247f880bf1a2244ae07180aa9f1744ac72cc44d044a38341b24a6f8e061c0437e8e592ed229ba72cc6750d7a207c38086bb0bc61a8c37e800f1f1653bc72c84bb09a2182c013807d1c8a432e7668c61134a4a4c84fcff100825164865910a9cb31834a26844d122e24f4ac289a5162a396487c8219213d5df632a8b98ab0b5614aff839b201551366888ff1134a44ae8958a369a23513458a97530082152c3ce8d11119d5d4e8588c7d28b1513651b80411d42152a7c5c4491f16245a33ac7030e021bf46cd88c70ce9499625b9078a2571f2c93746758cea1c0c37e800f225649947849403027602a4b7a94692e5e1134a26572f9fe24912b7ad45918fa50461b790b3216210fc1b35265a256006400b86fd001e48447f889a5248a1134ac2822522ce4bcc3c9852d0c39491692288cca4531d5c628512b918619d438187010dfa003c91484d10c225d2403e8e4518c25dac4668ff1162a010484ed0f9213a44aa914c6fd28223fc48059229089a56144d252298dfa50447f8867524ca26943818701001e567c2b384b70f2248a4ae3c79d21cd567e99f861d29aa55a603e8379044254462968792a9ab13d425c526580c641b434f855700fa49944d254118cea1c0437e800f0d02187499f92a328221134aee82250432087c01c87d1096e1502a08d2a30d0250442b384b70a82150c3ce804121cd504695186810aae01f49fd82210f261e743e590e6a7f741e4955c5410a8601043e852658442493e7508792a48b3b3c7d888d08ceb1c0c38086fd0cea) (ReplayFast.packedGroup 6 0x1f8c688c44d29e507fe0869403001e134403e80a510ae230c38186fd03fe3c24ba4906d1c8a058468587d1062d342e3408ff3092b049c5688041074d07fe0078681014a215c38187010dfa230c2248e0b027a0a1cb52841323a658f40138301043e084c45683a70a6a4a6a086c7030e021bf4052800f021a5da40098b2100265d9401d8b3521f228f43e685470d025492086c0a510ae2b3400780a503fe1a3c08680590dfa1afc381810d062e12543e8900b0525125624a8d028fa30e7402096e0892b1a048e98ff30c320bf6a3483a7024d07fe0528857159a0294007853300b20bf43e880a51186102c42b86fd001e113448b81ff20160946149825083ff1a0430e933f018e5774932821f007208642a081ff0aae227424a80668fa3029402c86fd001e1f44681cff10fc52c161338a9105dd23b61828061239a22b429e96c5042609b23e8c6810c3a4cfc932834e8a6702443e382212e850bf600782fd0c3a1bf4340900b0c92112429983cd05c60db43f145338dfa003c17e861d0d02402c22487030e0214cc95382508a67003c17e861d0d02122e32487e285fb0bf48b091a3258d0bf622488c3018e0bf48e392c685fb02940078695021a0bf21a7c54700820c5a17ec6fd08921c0c38082fd254e0c5e9a8947885fb319437e815b9ae23d1c468410da9aa0244110807c814f0c1483040a5821a029437686b30d2e156c0078d2b194e19f40ad813b0916029c0a0861d2ae6231c430891f087e00ac226834f18e207ae63088ce82b7231c08680a50dda34ac00788c30d66329c72d815b0cfa0bf40f5916300f62a640c6819505063ff43a5874d18c214d4495861b15a251e4a878215298507ae59a92ad1afa004c69a8035003a00ec54284cd1da2269432d90f923ce28f466581ea85fb043405286ed1a56003c46186b3194e396c0ad867d0c3a458417e8cd72602065c0ca8ffd1a6a318415285090a8e047c1b3957485fb2cd400992831a7107ae7128ebe82b7020443082fd0a65029646380a5021a07ac18b861502b6329cac5869a862f07ac00780a509aa043437e87010e06178c008825d10c2230c308861b160a1a5405588ed1a06038c18b87d12cc5340e461861109aa178c83f8c61119a2c547a387551a064a4c02097529a07009c77487f919ca2a24467837717a601e45df4b2580824a4a476c34f11da209c15d82b505de086c112975296131eec5cf48ed804e5c9c3f7434f9afe5c748d7879a83d7003c05284d1021a07ac1a78c6111da230c30a861102b61a6c5848a99031a065448c8641127a51ac7cb8d0121cd2c2695680130c822c844d248edaece29ba1bcd5a32c990d3e00784d509a204346b38ffd10b2329c54c971d235e0de20f5c00f014a134408686fd0e021c0c1ed88c30c2a18444768b091fe20d3c43082fd03d61f44021976a96130434052800f09a20f6c461861b0c22318438187010dfa1354584976b006a0104009936510c21fbc41382bf2b7a087c8734b0989aa134401387d1104e0afc0309563255a51a23c5c7030e021e2c00948ed98c21c0437e968f29650f6e381870110b20de483d8b090a463912052c8c7014909f66ce8c4a814b043405283db1ace1af435d9341001e23b4306861904fa006458e82a5164a217c2f180110a824b842844b25821a4df448f853f0882004213ec10d014a0f6c6b38c610c1a23b435e86bb001e09f45378b251b765004320801301e603a44d288cf1f6242fa592c3db0c1a04340528d670d761af4476827d054a003c53785e30a82152c630850928be521448c893d134a3fc40208f9721cd2c76bb38cd7002129be0418561257109f6086800f2ece5a3c66b827c91db056c08648ebaafa247a447c3a904cd0f6e46383da8a67020412e814687b7029434d83db22c21874324810d0a6626921edc00f0d36230c34b92a3021a156c72d8ca70d02484430e83db018e5a3c31785330c820a942848540814b231c38080a50d76178c37e810d001e223c3408af910b22184bb493fa911f029437e810d1fe20d3c3c5c86115f10d3e38187012a4d0c5e10c920f11d624f217ec06300c22c1441385632a5507ae836869f0ac6156c03e806703e6084cade40a5821a1bf400781eb014a0bf47f889a481af035c5eb42fd8d02187499f856325464fea149c44d27cd03367d8834f16d90296463800f021a216483d82fd03d6230c38187010dfa0a4c18b869508fe187406680a52ede5cba066c0cd161201841fc950a88ff184cab480ab20fe459c1129510862f4cfc3fb861d05c65c9c3e58b1c85fb158ca6a42938d02484430e959f018e158c2ad8b0900ce4d94a8582bf259107ae46187030e021bf4086825d2d1e5da46be8011164200ec00e84cd021a09740e1cc751da1058e4639160821b003c0f586b30dda19f469588c30d2e207c08684d529e23b240138083010a17442d887490e96152449581610386019c4638041062e058ca1b814682c75164760931718f904360f586ed0d661a5c0078d2b0cfa1874463816322c20434a7b862f010206dc9808ddf032e1d2c48f85d72936006c27a82932bba0d9c3c5811f0a8d0a4e63288cf0f3a1e5c2a38041044d043600781eb0d661bb433e86970c3a34ac463916102860a4c6f58c612aea438c08642938dda34ac0a1800f0cfa1acc30e88c722c21a5cba096fd0526))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c380884907b601f49b2872b043e359a299c7030e02003c052847f021a212417e85330d7e4d043c5868f208e3cac3f98d7d2eca2aac1578269260d14ce38187010dfa14cc8d9453d9fd63afa06bc0d717c114ce052800f021a5ae42998537a08e360a299c703021a122c0e480a5001e230c17e840b0dfa14d42998cb68a6b04ec558448b814a003c340861d018e411ca3696068753227cba342fd8e061c0437e810d11860974b478b1d2ed23e0c590931484f7266c3168a3e84872a9c250410d918e043400780a508fe230c12184d504f60bf430a869685fb24a4a788ec90ba638a4454830d104909ee007824309aa134408680a504f63c2417e884f29e2215c42a86970d420cec92086bf2ae60c5c1d48e232afe1494245821506d914960208ad085fb09ec007824309aa0294086847f0a6e1afc17e848b229a247c71188ec85fb090c29b860b0d7e09ec784800f09aa134408680a508fe247c71181c705fa1134a0e91750a4a14d402085bd062e1a4c9a4976d06c636ca17ec0752eea0bf229bc243014a003c086847f0d2e3b249f585371fe2387c64c4537801e043412186971d9202942e98085010616c423f86810a920104755831684f7003c12184d1021a029413d94f110ae215434b86a11df24d04305814320de14dc84d427b801e090c26a80a5021a11fc760827b0d7e4d0430b8d0b159a3b0405288c3001e14f422492ad27d6506c07d96f1272114f676096191faa03ea13dc10d1d82003c12180a508fe1a5c76485b12e12174c9f58d030d0215240208c650529090e08680a504f614f412189291b3621546dd86bf0d7649ac8ba4dbb814a215434d951b032e22f26cdc0a519b724a448a4aaf8ba622b21d4d27b22e9090e1d482430d761afc29e827b021a0294007848b155e247c427885522ea32dc3398fa8996f3fc464cc9ed11a12abe29e82430752122c35d86bf04f60294086800f08fe113c476d17527d63fc4468915911da27b66d5899891db08749a4448b821a23b21d4c00f0d02090c35d86bf0a7a09ec08680a508fe0ea4871848b22ea113c48f8919109e224459283168917174c2a58541008213e418b43a9801e1a0412186bb0d7e14f413d810d014a11fc1d4884f10aa0c5c8ba84db0082152c4488919255e064430c8ad08753003c29e827b021a029423f83a92f060c5c26d848b032e224e64c86a08917043448f43a988a2247a121c53d014a230c205827b021a003c23f86970d360ea48b0861d0ce63a9424589ed10aa22f40a0819712320db41b3888511260eb410a8243155e336a4f6c48b021a1a6c00780a508fe14f434b83a922c218743398ea50c9204bc46194ef04f6247c20a844f00564d14a9c89ed2ae6174c2a985b100ce1514021830b115a1fe48ea89e31b5652324f6c06300c247342b385d30b6222b42a292fd0622092c1b4448b801e043434d80a508fe14f434b83a922c2122c30e43a98d0218741d480c729ee18bc0cb86411232247c448884f256d14f608680a524060294086853d268241bc6cd88ec8a7b09ec086800f014a11fc46186970d3633ac29e81430c9254e46dd949b0b6a01944b08013196e0a444f64dbb801e029423f810d04f614f43248d9b1d821f8a6cdc10d001e029423f86811b76366c0a1844b1a161a8448c8c99112215026ddcef9028a0ea43504d9b821a0294007847f04f61a0429e934120de1f7c29b85d327d6152c2a08b15008213e463882948a6f005400992c1280214da685c44b123d32de00a909a8a7b1a5c34d8ceb028654e41d480130ace00ecbb285d91ff10ea62e9964a84f70294086800f010a020442b8e2b04f61afc1d4914d0a7a00647ae92c129ee2b3617e88ed9a06003c339954085fb071c34082fc8a7b003c052847f10ae09ec040810d07524ae435f814719321e448a68e2b062e136c07a8d1b1a05136e34091708753029408695aa84f704340528e2b10ae0204042800f08fe230c34b869b123e0b7c2268449268a53dc30e868107520c5c4769089028e14f400c8cb711590436463810d0c2a09ea1a7d77d296d094610d81ff808209a2086c0a50e021c0c086801110ae2b3405287010e060434008800f04f6500c09d81ff015243d499f88570dfa474c308834f1fe209443f1447f8f8e01621a7cad1024e51a4292836f074e459c14ad351119d09ee46380a50e021c0c086801110ae2b3405287010e060434008827b26820c0400c869110ae1bf4007860d0c3202ac14a8ff120fe11341a7805920f2151c02182191c1a2c121a7c22501210a56086827b0d22186405580d30c1a1c04381801100324d8c05288c30d461bf400780e3069e024478f8295040a534c58a89c518e22d9487c8b8a869f016483c834e852b3c7c51b427b814a1c04381810d0022215c5668701021a1c0c00881ff001e484405288570032005c37e827b089a094475292f30d3e18742b3847f00ca176402c9079052a1514053804284a31134128427b8dfa043400792111a0507fe00c80a51186003c0a28e4f08920f1c2b385d90b0a58bc4b0410d918e1c0c38086fd014a0434a5e879d0f425d2c768410d801e043426880a50dfa215c03e81ff0d7e4d0430b830104f6087c6859267087e136c6b3d35121cd342e8e98d0b1a05087e226821f05dd07fe0528857159a043400784d100fa1bf40ff900b1fe2) (ReplayFast.packedGroup 6 0xdb2566c059123d2ac642b8cec95570db41b283971eba03da553d2a326e9236624488d919a51cae3ce8e768e0300640ec879a8dfb3bac5e84695a65a23d4b3241d9896e4ae202cc7030e0201647f686fd27320764768800f14fe192c6d5434f966a349488241d980b2003c380870314fe1bf49cc8fed0c96004cbb480111dd60074427907a82b7498c0078a7f118a2cd4077c3772375036e3258c7680b3076437e800f069e036c077843f18be21844d28929060e016481388ab0f320dbc0ad434f83b2003c37e8c5f10c20d3c112924e869f076406d9267001e03bc37e8c5f10c21c0c38088cd11a21e741b7970b2eb25c9c3c990b121321fbc3fb82210ac61a5401d80bd26620fe2077c9252371036e00786fd18be0d3cb1a800f0dfa317c1a789d9089a036c6138e09119a2ebc3d7938f1729036e00786fd18be0d3c07786d70e021c0c0ec825d01b6016455389d9089a36ac62f8c3d24b257f45438e651c123de46e48b7f176a3acc2bb88d10e560e5c9c780ad01a64dea553c00f13b2113460c88cd0f5a1ebc6008b930fa24e3c7e249d9ac6a24766d58c771799222e5f78c771789036e62f893d241e247444588cd0f4e2d7c58f8adb188230ac5fd8be717a2360462a875506fa0c7c46d80da911731ac44540ef83b243441a780ee9337003c66148ed86de4f8c85948d582f63e22445cbef178a0df446a434f801e1bf462f834f03b23c7c43088cd11a21e74a628793044a31ba1a7c1d9001e1bf462f87030e020d3c49e925d09af3a84b8e434f83b2003c37e8c5f119a1e74bac88c522b107660ec800f0dfa317c1a7843f09ae440442b8929060e016481388ab1c1a1e6624e84a326be456c160816b08211a3e6308e768a6730fc7718c4689af003c37e8c5f03b226921d4cc1d18ea30620ecc00f0dfa317c1a7926703b23bac61541d9875207641a7886524ce003c37e8c5f237639dc3ce84d72e2a4b7c85843a9869e003c93386fd18be080e7758c1c83b307641a7843f10ca499c3818701237639dc1b7879d2e8a080cba18db7028a0b8c16d938319462c1485841d9801e0d3c93386fd18be307410681d917250d3e1a786fd001e317c1d480590a661a3c6128bf11cca2de44688c77071a2f1c3e88b948d1f0ea437e800f0a660d3c02c8c5f0d1e46ec6d5872a8f1735047e8472b97ee34341be838d16fe2f343e88b9a8d1f2fbc4688c77071a0e3c5e28b930fa22dda30acdab184d182e24b94488bfb30f43d68c068a67003c37e83a918be521a24ac7a127950ea600786fd069e1b5c24a88c5075211fc72397430bfa317c30588571cb214cc30a862d97e231dc5e34615a282288c6a08fd10c2346ec5fe837d17a5182e5f788d106de0df49c18bc48bfb215c22481451b6e0f1c16d927d0bb222b481d85851c9d0ea61a7800f0dfa0ea462f853daeee233229bcbef1c362e4a29ad0f9172914ce2709086892b003c37e8c5f069e45641d4c7c92e290d3e37e80d70752125400786fd18be0d3c26b87b31855135e26b86fd0dae003c3d98c4f17ce238443287b90eae1eec6068b9f05fa13848a08a23111611349d044d7801e417a24ac8650892245c462893c89172fec1edcfeb17710ea600786fd19863b3c3d98c4118563fac5fd43758eae025a1a7c00f294d0bf63e5879884071e74b8a87bc839339c4606410da7e630243df8c4881df1bf406bc00f014b317c4d2400f801e029406b86ed124e27ca06bc0a5021a2124007847f05fa1afc9a0904701ae24a41a740d7918e0bf49a080a5021a212435f9047221e5b4c06b81c9001e080c1ba807b075219cc07786408753247c0c8844f2576340c34080bf09290dd6086800f014a11fc0e480d705fa21249a086bf208e0dd488796d300225bac8d943758ba61584a9742fd918e043465380d70392029442487391186441c009869b025e003c23f9347205a396c59a82fd12522af448d8415086e135c97c92890ff24b1217ec10d194e035c0e480a510921ce459a92ad205a396c009803b1a364e6429e8fec8407583c05240d7801e029408696b901ae1afc29b40d7918e043412e808103921a6c0978e5b014a21248a6800f08fe087c715808511864b0c06b84bb18ca080c339863f1faa190428f841505d20b7c01580d3015222b403e87f92b7a14e40f282fd258a2efc1ab89c326850bf65f48bfd17a61d543d083d10bf9080e00780d7014a072434d810d1cb621248a6847f043e38ac12e8081010a5ae463286110a6e276448a891f00c204ec0b0889d05d201f4afd95bd0406096491888d0843f0204042971d1ff9035e086825d0102072434d94f7025e396c0528849229a38ac042800f2d72230c245861d0ce6276448f87f9082a00ac1ba92c518e2035a0e4c10d0dfa1c0438181c9043e5da4008801316420bf21a7c30d11550bf6052821f109254240528abd1cf6498a10fc0a5125246e20e4c8c7021a029410f81c926821a3c795421f8e061c0437e91b28393029400786fd08fe043442481c9241e245c01592d918e2056a0e4c0a511860bf4205800f0a6613443818701021a5ae4424861b0a6e087c0e4853502ea01f434a93650fed087e052810d001e5ae429b806110920ea4299861b1222230c17e840b0dfa11fc10f8017027614d405582010222044c071826f18ca456446787bb069d087e00784d1014a)) (q (ReplayFast.packedGroup 6 0x164b0c80092a3e003c26b80dd2d0e48ac48f8a7f002a004c7f688491dc600720adc85f02b62452101c0590012003c62f90c509ae03744d2415b8ac2329458888f5050a1fca06ecffd10b2112c48a8e850ac25c7c29f8832801300240ad80dd00b2389c49480d682b703740078c5f0c2a0374101815b001e317c27785e70a6d182e36e81dd045514de6d58ecd29de2f345f18cd90c1513be0078fbe8407003c02c8c5f0012037421b951b13490376004815b09ae016406e820309de236421e8e270a76218c29b94ef1bd630ac6208be713062ee49d08ad108562e7c79e8b8293070c6c4c14537869614dc7c148d989de080c02c800901ba056c46c94ef1bd62f446158c4117ce0c7c4c1cc4f29821d5c4874949978e0ddc5d748d980b2002406e800f02b6317c26b84371cd65864431894907da236400a80131d1d252602c80dd11a21e2e775863397a20ddc5dc4537887a050c46c95d904463e72277c00f18be056c02c800901ba511a101c009001e317c0d3c00f00b2080c06ec84f19b5036e48f8919109e24f2004c00f18be292c30a8ab11336292c29b80db001e056c62f84d71c3636ac2ca88cd0bce53bc1a5800f15a62c5c61e95fd17ee49645f1878b1a1a2a1c5408a23146a3de40d38eb91d9a25c43dc84c3064e0c94004894913f6260c27780dd0c65386e62f8c991b5636226d0c44f085536265fb8ed11a1a113c2158b7e96b336ac61e478b801e1e2a558ca4b001e056c62f93b29497056c06d800f18be135c02c8ea11496213c02c891f089e23346c993452eed292e49e8d8912323bac756453782b6036c0078c5f1f7e003c5f784d700b2267c49e884f0a6e23441c68d93172514de3e48536933f36244cf89189337036c1a5815b09ae01647608447123224f442a8e1a91c3184460f48d98286112c1e340db801e317c06d89d887b75d340a1801b2581036e6f5800f18be135c02c83db2bda1c0406d884f123e1144466879d2ee1036e60e8c4117f6036c5e843db801e317c31683db001e056c62f8ab11336135c4278059123e112c3ce934711c2236426b884f00b2247c225879d268e292c5fa8bc11fde4cbc3dd87b916e62a1c5c78bed00823de427c85d30a8a12ec5ac4a4b89ae213c02c891f08961e749a3973d18ee38243dd8ba5171636ec03f943b2a2d23863ce8059001e2f4c9438fef0f722e14607804109f2174c94e854491b32fe463b8bce87b7056c49e8059122a362426b967d11b1056e0078c5f09ae01640ad83db124a10644d289151232110467988bc883324944f743db9c46135c02c841911c20f6c615923719e63682470cbfb246e33cca6b43db8832388c02c815b11c233cc62088c507b5238602c84d7149623847568ec4949731047f6844f246d267e2278a7e91c323147f593088833056c0078c5f14950ec64708971064e0c9420c88e1064e0c944a18009133e28347458273076243641074ee9933246ea759c2b10521122e4628bb882b7135c02c848b124a3c6c48c8d890882056c9cc448b80b23d2c6f58c41185623142454ad1802235f45684ead889e51fc9f295048857039c2154e59806600bc9198b0a9c9f08749ef4e479bf62f42711c8c5001e317c3ef4e1f9cee2c2a70dd5d11f05236600888d89c17112ca5797629bd71ecc4cd4dbb842e5c1a69ccc6518f92c2648a8b0900fe085c3cd85b11a2323c434b4b09801e5c3c84896fc960b1ecc58448d990c63afc00a80131f060df469c46958f661ee460644d7960a016400784d710c2453434a8e2b0e023f5448a88d91a2236dc32f8c3d179636cc5fa4db798322fbc5e28db38f424c2a692c31f1a49366e5ed865f17c1344626b869510c2003c5828059229a38ac3808fd5122a23644ec4ab1801e222a475cd4113a2349246cc21f112e52c2380cc5f0c591a5602c84d710c21a5447544d7801e1a5446c8b0500b21c0455888571c56453426b8d109a4b0f4c88b4d1180b20214685ccd313b1135e0078059160a236434a87011562215c7ea808519a6020426b4c6d810a5dd4688807c9563003c46c869500b25d5c5828701010a31b2380cc5f0e02215c715914d0c591c06bab8d0b184d1a5602c88d915621c0443089150d2a020404288ef2a151a566928861123e2454172869529613496040948500f931b666989a48e03021402c88d918da334c38089a48a6714cc60d4cd3801e1924399956b0c8213ccbba470198da2364040808500b2003c370886505d21c04bba8d1b0c8213ec3248eeb18df30747b78c0c98db2c1402c800f18be304c6128c2b18da3b8c6134c6d8dc249a4226862c91b301642248c6f18da23642248b050102021402c800f1a163f5448c8fcf05ce24f4b5f800f00b25d046698d251b07307432f89a49a4b334c46c80590892003c6368919127a3b8c5e2820d243e2e4a685cc5f19eb31d46154cd398da112402c88d92c32003cba0825d160a020460b8c251882334c61f8cf51886586c5268ef72c0613849954c6d889201640079741160a30646138c3d1faa197c42b8eeb189123662248059123223cc46c4b0598da016430f800f18be2c1442b8e2b229a2762676c31f0ec92c166368b0499a730f43d38c408c17182c6254c6f90ae247a636c00f0c3e317c04080590dc25d04432843f089a23343ce9780963b0df46364b058c3e035a568c3652872) (ReplayFast.packedGroup 6 0x249c376974110ca45341ea83eb0c9e135e6158bf1099b32b45e343eb978a2fbc6568c1c87ab222c31682038bce080c1dfd19d17a1080ea779447028e0c7ca3e4147828e53a44688a87236a519a0a3d47d07a6524a06dc1b507a9035e3818f6080b712dc2824059802a004c00fc01125824ae40088a9f0acd002e9d3924a8013002c02c8009003e11847ea80db087a016c29d80d7034e0a94007808309ae4a741018d1b0c7e0fac9e980eb06c219242a985a90fbe151402181470d364ad499986d5104a05c41df4147808653dc5628147239a0efe456825506923262101c4611faa10f429d80d7034e020c00784f70b621f7c95c86970d420cec00b92b5266653dc09d88c9038e2cb41cb8349024609146ee41a78106140c8c4855307d5036e02c8009003e002c230891502b624a402d800f01b6158465392b52b1e1fb206dc0590012007c0058461122a056c49480db0c7e19244d2801f0012002c02c8461122a056c49480db07d615742a9863f0c92346c7ea847b0902003c02d8083034e19ec9958eef047e005c34d92b5248a0d2474081fc834f18fc68d800f0d1a03943cd94fb0f22085c3ea40db803e002400780da8017007c00480590016111c76091c510aa16e408cd7110c7d002e02d801f0012003c005885f0ac23534915967719fe04f40a283c300fe411c65c400b80b6007c041800900b2003c00582030c7e192408c84371faa58647df88552656236208cc00900b2080c31f86491a36003c02d929d003e020c26b88c9192e069c00b80f526560464087888b077e154c34b85890b7a215446c43bfa4fa0d2467d941e8407002c007801f001213dc2dc87331faa10dc4ec400b801e002402d8059253a007c04184d7238a140c431975b2dfa10dc68d863f1cd6069c00b93c903ba03d43c888c90232043c87f8349077e002a0d3c4d700b2003c03f8ceb256a0a44a8b97371ed5056e23080751fa9016e00f800900b233cc007805b0ac2056c1f580db89ee140c39989a480b7007c004805919e6016c63080db299a34442d893f081b701640d3801f088e036c76041a780b6007c004805919e6020c26b81a708c253345a68fd4834f016c00f8083001201640d3820309ee346c9958eef19d61a8447885b51145080e007868d2d9d069e00f8009034e19ec57441a780b2007c679805b18c2003c3a240db923216d4688405b803e00248e2850310c6346c9fa800900b2007c2818d1b2eb6249404184d72bda016c07a88f119d5016e281863f1a36218c679808301ca19ec5849180803f002426b80590a7e007c06d81a7089e03cc02d8da7001e23220d3c1a701b6007c02c84d7001214fc007820308821334277870111eb44245bb865f16f91c06004801f00b2135c29f81a70406110438047df801e1a34a9044ef99ae003c07483db1a364a5428392b52b1e4e8a101c1a7003e016426b80090a7e036c66b805b28be066c68d86410a0e19241ed87e2834f007c02c84d7001214fc06d800f1ffa21640cd8191032e494489a8d1b0c821a8434d868d0ab61b540b892e127ae069c39980471c1a048a0d3c21712a5036e02c800909ae14fc00f8203034e517c06d819b1a36141c1ed86410c92113c22087e2834f002402c801f01b6431426b853f18c2069c0798cc6834f036c00f8059218a318400492bf09ae14fc0d394c307b703a490a41a781b6007c00480591232135c29f88f12529036e02c84d70012007c29f8ffd09de298a00fc00900b2135c29f801f01e620641ed8cd322f5007e02c800909ae14fc40c89191faa007c435892907b6342a00fc0590012135c29f88190fbe3f5406d81a706964f549d38da7003e3dca0d3c3db00b2002466984d70a7e20643ef800f01b6069c9d288d909f60fac699818f01d20654bba869b0aae1b540b9817111a249141b790990692126c1208d1491b353047758c551882313c60684c90f7254ea40cc19b032e224c68d47df80b2135c004853f1faa48dc43587df27aa4e9c68d8fa522a64f5a3efc00900b2246449283db19a623143ef453f80225c4a101cb1110320a141fd8f6b1972080c7a896ea87b7002426b80591df20f6cb894203889652bc00a96ea81af158442f8a6f0d4204ec845400980b2002410180d710be48ac2b0853f0fee4ba400b8a6e912f33d4613476594fe110426683a888a33ff442c8c9e844f31dc5e940d78012003c26b8059044e20cc06b843d099a029206bc05909ae00241138833001e035c62f805b089e531a02dc91f00b62462113c00f18be135c11384510eca1104a634765801e0024113845118be0164380c9a5099b24a4a8c445198be2762113c00f01ae080c0048c5f09ae01647fe88591d0a245420a844128be4aec0c8893d11161c042f3822721e61e4c28282050fbe13345fa8bfd17822f5c35388db063e3fbc3b28b73138a0d541b78451298913363ef88d10fc60dbc58e8451842e51d4803422790b21f1c3e488970a0a1fbc26681e1044d035e00480d710be01642b090ed1229035e004845100b2135c06b88339ffa21642278e8488a30024228885900b2035e86280d688a32b3402c944b09ae080c228891509df23c454c42038012135c02c820309de0d2c223922b2a3e3e0a277c20300120164277885f223e39aa277c4ef089610dc00784d718be498c63b967a8a6f337436a44ef8406))) (q (q (ReplayFast.packedGroup 6 0x5046b98d1b0c9219e49eb8fa50fc5135e0a381d9001224ac49381190dda003c0a281430a7e1d1c38184f709ae2fb43afcbfb1e662fba26bc14700121bb408c81d9028614fc0a287470e0613dc2448419124e003c26b8c1d181a198c4d2474780121bb449044d78012003c38184e10b6213dcaf086a31dfa2a1c76d84ef1e6630243d38ef68913140c8e284470e05051e0a38c290012249c0078c1b233a313a0a3c489001224ac493800f08321bb40a38c1317ba2fc461583d30ffa40a45438a891db63cd46868f3316f2300c26b82a50e0223646139463072e1e9c65d87ab2baa578c10282f12045135e00489271856003c6098f33180624ac5f88d0d16f2135c1b7838706fa0e345d78bc7172a4e8472780410f961f0a26bc009124e072663e8c2a828f00244958927001e07245fd8bef0c9e1f7c08c8419001e12240e484d7001224ac5f7864f0bce249c5fd81470e8e3afc4318e770f3a1f046c98b8e8e8f0dbc2278747175242cc1c5821d27b62dca3a3d3a1085618b65c7839116e5051e004892712562f5c47194ef17820c7c0a344d7801e002449591bb17dd072620c88e3091253bc0048927001e046426b8be7183a0f4c316838706fa0e345dc8bd1173e1a3c47193a1043a3ab4a6094e927be1d5c5438f71039118b60048927001e46ec60e44d78912106408c862d09ae0df41c6919d0b2a1ff40048927001e2b0c5a38b0717b62f145c98cdf150e2a245408a8d1db627d44ad87470752522460c8c6b10560ec665d8ef70ebe188c1d84747801e218c6c98e4f0f3a384c60044d7823218b48dd800f11a219646008c85160230645c98e4f09ad18b60078c7d070e0e3c1be919d14fe2eb45bb8da1178912260048927001e18b42448c1b189e30a462387438c9e31d2244c62d09120024495892708321d1c44b8c2717e230ac3d388cf06de0df45e384470e85225e004892b124e003c3278c19183a31ac29d8447119e0dbc3a1cb31040a582c3a147478c5a00244938747112d1f7e63a8bf68e8f003c00489270c5a1a3c1d4474391c6002437696191dfa40a435183cf200a556a34ecc75179918b624480090dda218c760862d09af0024495892709ae00244958927001e193c1f5462d8912002437688631d82020c49589270c5a1d0c39d88d106de4dac94d869d17f62f0477894c500822fb234ec37d163a2f440208ef1178518b600486ed0912218c760892b11a23194a648119010654fcaad886300121bb448f8dbb042e07d43ce87cb03c629c41e1869c8913002408c86ed2e9e1222308cc1b0c9e30a2244c0091256003c53f93991f0637ec75f44198232002437684890832359448a88190a7e33142da956f08c2346c3508679088e3bba20cc4890832003c3089143276518460078c2d183e0024376975b122a24643a392230c21106608c80090dda485c35b89190c5a331420c8d1b2bc216d495644198c5a046400486ed001e106494f91ef1da229fc5559398883318b4004921702321bb4bad8419117918b600486ed12321adc54c441980121bb47a5975b12320464b3e84192cf6382c6568f828913046400486ed001e249c4958923183e31542448c4b0f4e18b40ec8ddf220e1f7c0ad8f111eaa2e123efc0090dda1f7c490c4471d8216d42dc95232bc118b662a8c4b0f4e003ca7144898012249c4918c55001e307c37689d90012248c493800f2286511a08cc0090dda04643168539091118b622689188a7355746b24489801e00243768119091214e41528a6f153e24844fd870110ae246c16f88b10bba18b4331864f180518b63168aab8f4239da54fcc13183a215c715891b11160b7c32c88b10bba3002490cc19184e31245e6864f1c562482537c11900121bb429c800f10e61c044fdc43f12312386b358c848dc32384616453990ca2452244c11900121bb4aa543d58b8a0bdc4da8a1283b30024376869b11261cec31f411987aa002449380810dda1224226914d0dc20bac8a9853918da076408c45398012249c24486ed089a1b848a682eb16620dbc0f5448987aa0024491892b124e1224a7789fb14de298c29c899a94c700245f38bfb17a20c7c1be8a63138a3a5c63b80d30c9235ca531cbe71b0235044e88a628a7353bc3fe85390eba1e9c54f8a4d1dee4ca4270956a953f00246a09413210a153435195e08a73002437697730a72192409788932ad513be2778bc494df020404280090dda3b9cbba8d730c9219e43f14a6380121bb45f38bfb1a4a2f424fdcbd317fa31541be89fb1497321462549fb801e307c00486ed13b345f4b144489801224ac49386ed2e821224627899ba8ce321462344898012249c49586ed2e8212245fd899b17a1122600489271256248c376974101020f5422496190e0613843ef89d90f4e3bdc2448a4c93b30024493892b0dda5d045e68bf71337318498547df97a6312c5fe931318a91c0e00486ed1a364e4c31f43d5801224ac49383d50e061f7c00788d9001e260e60e8c2b17f651545dc48d991b21e9c63148d998323ba461347df80121bb48a682eb089a02040428aaa8e031c043ef48a38c9e322a381c3d5001224ac49387030fbf30ac5f88bc72626309a244cd4109111c0e00483d5001e24ac49387018d1e14ea244c0090dda3bf481486a3079e122229dcbc517de13be635930a87ab003c00489231256) (ReplayFast.packedGroup 6 0x17447a740dd803e037400486ed10be547449189270c55037600780091256249c00f86ed01ba050412e8119185630745fd8ead043e46ec1c3838f177210ac5c1421f802a555208cc01f01ba097400486ed0232003c49582a5043d097600486ed0282046412e80f30a7d0a96004801f01ba24ac16782a485eb4ab46be834e859f0b3c00486ed028232141c3838f0e864e645d78da116f10b3e00486ed0282003c53f844f190a0e1c1c78bad08562dda152c0090dda050408c800f1832309c8dd8d8913310506430914c82333ff4226883281bb003c00489231256249c00f80dd0232050400489271256248c06e86ed054a003c0d3825d0676158c1678bd317822efc5e683d30f4e4f4495688611faa10546bf82df05ea35046a88cdf0d461fe434d950b015229ea17ac9e305ea5a32167c00f00121bb4493892b1246037415281a704ba0cec2b182cf17ee1e9c9e892ad10c23f546bf82df0af62e3c17acc8506de31949b5826d04ce03940fa8034859f003c00489271256248c0d3825d01a60df416782f511b60c7c20b8e970a76271217ac009124e24ac49180dd06fa32145f142cf86fa292a12ec0090dda35cc68d86770e76396c28341a7834e2f1c5e687431789069e0d3821f97e2135c5f741a789de0df40d34119803e0024493892b1246003c06e811902832f9c62a8c1d17a22fec46d837d14c646ec6154119803e002400786ed023245f40a08bc51e662f0a0a0c009124e24ac49180dd0dda003c8be81410e062fba0a0c0090dda45f40078141063e09720a0c37d043e00243768ffd082a21640a0800f00121bb48be825dad2e31da10fc0090dda45f4491800f25510466007811902b72f1c8ce8bc48233003c004801f1256248c49380dd0dda1b8408c8bf117de45941b7936b298a39dc7fe879d0f7e087cb8e8bed2576064434188208233003c1be8119063e051e5ed91bb17b904661be80090dda3ff420a8859023237ec5ee8141859e4c2c4e2879d1baa42aa08cc00f07d5037600486ed04ba0374b478cd7002a0044768801d0f4e51ba02cc179029e45a200fc0090dda05040a3801f00b2118448a405980b230a40078c1b0c9e050400f975b188e5904b904059828e00243768141003e5d6c15281190752016400486ed02324f745e38141003e5d6c0078c13010630ac90f8b95269e269208cc141003e5d6c02c8c27028e2f7400486ed054a106447194ef001e2fc41e99641122a30aca31815b0ffa23643d390292aca0bd47de8a87119e2e541788edb06de07e47fd8cba80b3051c00486ed0282007cbad82a500b204641d4c8552df6246a08cc1190282051c00f80592eb60ea434780090dda4f74bad82a52a3a003c5e28c1d1e4a238490f8c0122b62e4c2e8839f15ba019c18481f92daa3b2c13343a9801e30648ce8c4880b3051c00486ed0282007cbad82a50b2a1064007805906962454b2088290b5e16e4380815b0d4642145438a8915022a3476d89f512b61a3c3ae8ac3168e2c1c5ed8bef183a31ac1d883a88e0330645fb8c490c9e29cc468838d17363ccc9948db5181101668e78700803f050408c80090dda007c6b288190a7d007e08c8009003e080c0a380590232050400f800f00121bb426682a5122a076443589190e8e4c046be80131da2498cbb291bb0af60dbc69491048e8f3afc5fb819123764dac7108e770f5a2fb202cc1190282007c266800900b2080a266c0090dda4f7406b8ebe84074e649808bf080b3003c004811903b21bb40a08419122a213c0a3820326020162101c64f0405076653f930117dd007e20c81470282046400486ed003e076406b88bd1229076600780090dda238c0ec94ef099a304c5ee8bc707a60c7c20b853b06fa278c2368d0d18ee068c5bc86631c42300a29dc0090dda23aa266c00f00121bb422e81d9099a37ec5558bcc899b29fc44595430cb206dc7108c0083b321ac48a401f8282046400486ed122a213c00f93991856035c266401f823210640a0814703b200243768919122a213c29d80d727ca51fc00f453b8c9e1174101c8e30405076600486ed122a213c48c845d001e29fc4cf8c1d178a222c0cb819b03224c2c32495430f824cd459e874d17260104ad086b9025604941d180d0828f050408c80090dda59f424481471aca245429f8cc52ade16d468d86792d81051e0ec81190282051c00486ed0a7659044f78bfa8a77050400486ed03b20464b3e89ef1d7d076608c800f0282051c00486ed091259f40ec9641183a391c61541d9801e4e6453f8dfb1f05051e0a380090dda122400781d913de21cc29d8bf109af1d0c5fb41d9801e0024376814703b21226223891883b31174439853b034e0df45e3864f0d39069e8dd8c85184d056e00486ed19ed051eb3e80090dda003cbad8919273229fc7c180150022004c21b864f18ee29f20a0c11900121bb4493892b028e07640ad8c4f09121eac5fc80090dda003c8be81a729be14fc63b8819032a05045e78d1b1f4a4f5a244c009124e313c0ec892b0dda05140a1853f09121d1c4cd415b828e046426b815a8f57377c29f93290f551c0e7998bec82b70764004892b124e1bb438182a51bbe14fc230815b1faa3c443d586490cee1cec02295e10b62346c1b08363062a1ec446647ab80121bb457495208e070764004892b0dda069c29f8819032a)) (q (ReplayFast.packedGroup 6 0x4ab489b873d09961bc42bc4523874a148c0738765018a04243d886ed0ba2175c95684390a411bb608784830a46231c46287b10f9a1e7407086ed263610f437b94248f63231ca1e84828f5713c42a14765918e120c3ce810f074a1d9482a4523918e120c3ce810f074a0104291929b0ecb070466140538012014a291c4830f9a1e74070810f074a0104041819b036a067482a80ad018a148403287b109c2148c2948509096e006c3b2943d10164c6c376476583361484032819d0102020ca0d879d0e9657142c98c5f0ff223142998701103e328c14787f710521f7c3d587648fbf285c7bc8d09150e09f46cf8ce28f63066c290879d0f624bcc26785430bae330a3d8c19b0a4206743ce801b0af2330a3d5c7470dc218123a3c5e718451c067758c408af3175c2a1853b9c6e1d2a299c73d099737e445d448381c2043c0208483010603a40da8b450996006c87e44cb821e0e9424181b520aa0384073804109330d1ca17448381c2043c1d280410a7641542bc81bb09964ab427b90a509e216e42d585330a96005c07188c5285e08ac0fc826d00ce0c3c24c848309aa246c38044cb821e15e407083a500820c0c36e826d03ea086426580e509e618f4b75453b81c2043c1d28041019202f406281090c564bcc29d854709e213cc95680fb0e070c0cb6f462b803607d46fa80130a6613dc872453ba5e6133c8ad8067061218aa070c10f074a01043e587c301c24ab427c85790a9202f42d78d931b0e03ea070c7cb074a0104971810f01c2066c0da807b20aa13d406285490a8e161c290d15b2642019a087c3a5008214ec3e592e3021e020c3d587b122b5043e02083a50a761f2c3e18703021e045433d86810d064ab427c852122b61f7c3a383488fbf456c3e587c3255a13e472580fb0032231426e84a50a8a174c49a45218a761f2c02085210e751f0e10d830304d91ec6070807b09ea4ffa3d5c10f0a761f2c1d2804125c604541a48597255a03840cd807b093613d43a3c2410f2d1cee27c85318b961512290c10f0a761c0c3e583a500824b8c08a86810d06133c290858f0b1a00dc1f380e30152231429883490b2e4ab4b83879104822144b274531881a1f2c32483ed0e7609b410d845b094624d49d485308e770c3c34f87428e0714ec3e5864900121c0c36e830f0e851c0e29d87cb074a010497186490e760c0c12087028e7700243e5826d04361cec220819d274a1d0e7758c368e774dfc7554703a6924ab4070926d00f514ee29d83a5022a192475089a5061e24a471492d51b7a11046bf453b8d0219ec29d88c50e0114ee08a83a500820c3c3e692d50dba0774315915b03ea19ec3408703006e2314267870100821f342ec853b0a891c0e33d8681074a010407188c50e021f342ec853b03ea15142c788c50e020c3c456826d05d608aa380cc610ddb14e473b873c8dc3453c61c462b8b2e09b424d83630455165e0428081060609b46bf849a8af30e9402090550a92151c0dd85870ae3456c9fc80668a770e94020853b01ca13dc27980e9006e37dc956453b874a010429d826d0dba07742658f9701c6086495684f10a65132e11580850102132a29dc30f118a318429c8e77118e1cf229cc571185d14ce01b80fb09af07d410a826a899b163c45980a489971424230c01901f510661d280410f964b8c20c84f909ea29d41f38e05276d106646383a500821f2c97187970f22087420c8a7521ca0f9c324970b10a23bac62b4419874a010400c93ff22b60d240fc824100ce06ec0919055093619ec0cd80fa87d7066c22d43e781c206d480343b19f5a087483243a99ada2d246a087571efe3a4c2bc83e686af16bc2dd8750869f0c4416d82df07890cee07293d70f350b3e32080e90a7d0a960048bde84bb3b7c15341d9977e01e45d2417d925a49ca0a0c8c317a65de444a40d782fa05ec1ab400f801e117436b8009028231646288c552ef2035a0a0c00f03b2050463088c312ba230c630845d0dae097406b853284bb318400494a283b31ba446288c303b22f4460e8c2b01de2ee20ecc00f118a1ba436b81d9118611743d980d72b61076600494e08283003c461814117a2310460e865f10621e743dd87b9173e30340ec86ff0df6087c181821b11a20dbc1c0826d00822e0a0eccc1d185603bc24541418f6623140a040d791ba20b475a80d70eae1fec4678a9515262a5c8008f7114b23cd43b88f5319fa21e411c82a30b2e15b416384ca8283076466186d7028220b475a80d70ff6233c54b84bb21623cd4466874510f2192427d87cb248d076600494a51dd503764639530803f2fc43278bee801f007c0078c1d17f62f441be8dfd237631043748c2a801f037400741a7a6162ffa0a0d6a3183503764628d3881af1d5c3fd94531d69007e461800f97a62ff4bbc930a8013007c00486ed01ba46fc00f80dd034e0024376800f2152002437685c32602087a007c01f01ba069c00780090dda483c06b89151092087a007c0090dda3b5c0a0800f21520762101c815165222aa0eccc1d185631244518bd083870aec16084a0834f007c06e800f00121bb44398ed70282097415281a72372080c98081d90c9e070a152d20f0999050600486ed1aca14e429f819b032e050212ec45d00121bb476b8873001e069c90780d7059e3b420a0cd731a361a8433b84bc8233) (q (ReplayFast.packedGroup 6 0x21662d6970e906719acb454831969e00245b3482b8db62f54410c009179120667638dc28ffb2ffc0048bf28ad315a43efc0090a651b4603086d08f63088c3c94747a1e6211c96d87ec8e1b4d2c956437b970a2ff45e98c5928ba3b4c6e68a951dbe37247e6837a8e1737345e34701a2520024293461597824a2c5e9460b87960f140cb92268bf3449483b8a6c8b0f4f845f44579a12e2f4a2b4d07518b114ce61c87ff186914c62648c0e8a5b176cb6e45278e8e3052291d7291c69132e8cc923d078d121e99b8bfb17723a345e8448391ba30d222acbf308422f2220cc21d1a290f9e870836906ce1bd43788d7e85870f7c8b94241ae12159a08ec19d01fd043e136826b06120802070c041074a1f0c052830f280e1b746be81b501c2018415f82b1057a0b0c2528f1703361a0409180d1264a043c3c78527207d043e2a28891210d038602080a5061e0e94a0386dd042e0802052c3a5008203842b4811d0f961f0c971824100ce029418794070dba0f9c6be81b5024602f408784f52a890f9e2ec873b10a2163c45640a58ad209040338041023a1f2c1d287c308aa02f41f380110e76163407080a50d021a0c27c8aa7118a19ec324972b0f2202ac34b882910c6216c0a58701083242b4a60820d2b06511a22ac8c50ad20904033811d074a01043e592e30f86029433d8683090e1cec22a84f50905121e3e584cf00fe120a22ac8c50ad20904033811d074a01043e592e30f86029433d86830e761154241ca7700f62a1401c8a79003a28a49a3826d23b61ecc004882905e2400c9db4455814a010408e87cb0d021a0c55394d4848304743e584ca823b2314052867b0ad21a04341864901c20e94020811d004202b42b8900700ca068c0da82411d42115418792d5040a120c24380ab0a4614b40a58d952d9a1262296c5d9003215ac0a2852d0dae4a742a285090bf216e495288ac8a5b403c46687a116ae2c5c60c8c3d184e31345f1852d0bce28d45198d411a3a356444d8d8e8a5b57f43928c3c8a47312c61c945d0f4207ec9aa942288ab5c440524241814a192475083a5023a02b402080a50c9211540fa82410a4609b2266c4cf099a0052120c0e1074a04740569007036a15a42b880410072133c1208d7f099b13c429842418072029434180e1074a04740569007036a11541208483090e068c2b485710d0219ec3248d37093a126449a82eb0e1a043c2ec88ad096e1fe440985910d2e52ac8568c39229e23945458a3b0e4a2d62243c0a50cf61a0c0708da70932021417582e901fe247a241c11d015a115412080e1074a401c2b48571014a192423c84931a6e126417590271349115607083a5200e0d2424786dc823b029433d86810d061924070811d09c214b429389a5061e11546d389291f0e126222ac6151f7e23345ac85e708aa288c50c86050f4257f222ad1411b561b6c626411d814a121c08e80bd0ad214cc22a80850d06192407083a50082120c291826d09321b740ee8da70686043c49a8e9c890f15a42998455010a029433d86810d06192407083a5008215c480384830a46172c24c85451a6e121c266456981c20e9406281bb200d14ce0708041074a06d40918081014a192424185230dba12641a1843b1ead148e18789a489330e94020860b04d911560528649074a010422a80bd002215c4181848304da3f3c4d285d9115a163c2a24455814a192422a84838f9a269222ac041074a11540528649134a043e1d280412e2e019c1d28041061e176496a8545099e00e2052c0e1074a01040948e250f62340406480bd036a043c24184550a46126405284990906038468081b500820e9409480c90f961f0c00a90e4814b029494985472d8e161cb8b8066814b1f34052449981c201041d28129017a043c68081b50906115429180c91c4a50f40708d0100820e9409480bd090606d422a803b09ea005425584988a47191427994008907043c0708de709061ec402087cb09f215242e58067099707e418486dc8907038402083a5025202f40648e25287a02941d28041061e174c13686dd0a9207742788038821f23140708041074a04a40648e25021e42943ce87cd0f96014c24187051985120e61d8c39186608bc61b410f81c234040da8041074a04a405e8e2501fe1154b53804101c234040da8e25021d11560fa85ff0025043e32180ff8e16002438840e1918a14cc265852301d20394070848300a6043c3d8814901d60e94020856908aa0c0c174826501fe07d40338037099e1564b1b4455a55a116c27b83ed07960a141468067006e133c22a4569887e44dc95644cb8a66043c24180e10a46231c07480e50f9a1e741d28041103e15a401b857903ea533c91f840d0bfe4ab489b873d10ce16f437884ca8ad3043c3d8852301d6231c070848300a6010400d84f30ad2150c267915b00ce07e407f838504551ec61d280c50ecb06ec82a4569a99e12e42bf85a90ad114ce29180e901ca043c1d280410a6615e4279854327fa043c1d2876520aa06ec2b84765874a031408485208af300dc0fa85ff255a13dc2a185ad225914ce29180e901ca231c07084830f9a1e7408783a5008215e40e08109037614cc9568571099e00dc0fa85fe8ddb03fc0334533a26e14ca2bcc523118e120c91f80e101d21f343ce810f074a010482a80c50a42133c97981f50bfe) (ReplayFast.packedGroup 6 0x65c22c4c6bae7e4a4a631c707043d2d861e38cab02ce019a5a4ce5b19d601ea5a2c28d07952cf642184271209282e4998a0a862b110421f821e83530c5404081a8803b07cc00e950e965313d458ec4d10a810bbe5c1865b1855088610f822126ca21741774ac18dea2b02584c221211e1e4a370c5010c9b18fc37886398c86225431f4289831e1d2a07acb830cce3072072c8f5279e550c07286490c8618fc0ce86f10de60a2410f80f504a6459c3ce87c710ba5c6c80a95fe85134f3c14487cb2a861924072864301e242646f04451a7561fb49058555043d0a2632480e50f6a550a129d72b2e150396aa184fb279d00e646280a5118e0e7c07280bd0072094c03d821703ea078c15a87e9051a1f9c1448793104e563c99f858b0c9a140c9b28b090c9218e433c8451186e1b846024b0981d206d4320812b033e098c584464d8a0a16dc58886492c6631a21a3c19d2535094e01c8501014a093646382478d2a510c588403981ca02f446380a52d42091c42d879b042e3f2401c4247873e091c3c8879b0f3a086c129824d043e399c78b424781ca231c05296a10fca1f9c05e8347097201ec10b81e2829710d41e240e5873e0d2407281b50296091c19dc85b04ab217410f414b81ca06d40e0839f118a2c742b885852662231c052814b0a061934588414ba81e0e7c10f8b2910ba0c0c10d97510516127449a80091ffa052c07f93d7067602aa072c39f118a2c742b8858506924cc4ac788c7014a5a840728255167a04b2072c39f281e029424d8b4516922ca4042885b0fee4ba49ab820d2a7e02ac0728b60848f1e44123879a96c31a545a6ce7718452ca65949751043d2d260cb969a968b0e7c24d940f014a01ec25c84ff16521fdc662819b024e2cf63248b1096534ba41728b21886a087a58ec06300c2209a588c69511992c2624d811b04c9093610d824d1eae087a12bc25709491b3e03386cf06125b5257acb8707022f52574c38117052b96323864109f61a3256ed0af12052b463d98c36959b1f24187826680ff4ec49d0407d91ce30e203dc07b00fe01f410f4ab1ab5223323a3c1970935069e0d38c45153e2f544238acd14522ac43a38c10959b069c54f8bd5108e2ffc1be8ab1988a23445148ab122911d1e1c09531014a2e1a124cc45145230420d9c847102622b42bf87ec834f1f2442381a70366092440985db115909260d381b3153e2f544998bff06fa1f244238f1f0e8e20541248e6318424c2c8dd87b9185e2ac689a8c1084931f240d98f1f0e8e205482388470f222ac4124821e95632ac461d8ac5826e1a7a3a3c847115a1cfc39a85d5043e1ce43a34249ab6a30ea0d9c89f0616211c0d99423187506ce18587c9108e018c0d98ac50fd906ce182821f1f5e30ea0d3ca9f17aa1f2442381a705e20c3c185830517fe0df412480670366087c22c8e3f0baa30bc45487f9102231644488beb159a2b44b95874e95a306f49cd9429078d2b360b68acc8367211c3e481b30f252b3646891bb0c92308473187528493204c2ed88a883672a7c0d3830f060a0c2c3e482170492092c5ea8bff18ee211c0d987ed115215fc56241b38c92411c45081b30ea21d4c8b6819d1cc605c40919542834f1f2442388ab204e22c42ea8f1f043e069c40a88470fee2b1655890f2834f1f2442388b10baa22ac82385dd1e3e087c6088815204e2a7c5ea879303661ee410b81a701020a3c559d35f086a1282558d2b125b52a9e0e086831a012a7e10e87c912ed2a664298851043d2a163a7874d0bba1a2253fc51510f129f6414925494f724c4693849e94f313e48434a77a9424b3a53acbd71c322e32539cc2f0012308a538c009186d29be382870709f6223e17e821e83ff07fc4474a6d855e0c4a531c39721a5247e3418041123d18ae279862a9497010487080eb1daa064c9404a3d833e0f6a51ac0e912d928a63dc902a93f700bc0188b6515ed0b6648182d9120d27be1d28d54889f113c10f49d997e62bd45cb407580ea245c2dd8918933f021422c4805989a002461943e5900a0f9480d420986fe08245b0499b882a34f2491cd37083524861c382a6803b0abc134401380220074009491f8bba1f342a448eb861e1f347e1421f8022087a3cfc31b1a9d0bd621e836a8077031c0de8124806b175c7fc40118022004e17a88ce802319240098015002200ec01a92ad06de1e7c75f8387071e2cd48f3864302524e6406495368f3f19240098015002200ec956879f147a190c32480150026004401a92ad27322c8432d8e2523cd1e7e1b7864900260054008803b006a4ab41c891e70256190c0e08b2085eb4b740088d7d0026005401d8dec843f234400e82f51d7d0076466879d06de00540098011006a35f400e8ed118ea1ebc10f8d29147900761b780150026004401a8d7d0f3e28f4a0387b300391e7e00a80130022436c1bf8b350f3e29ea17ac015002600444688c77071a0e1c17a8a7a91c320a43ca48d980c20a1499646579566240a1bdc715185a2e1432b837a917b19dc6b148a38d8a3fd2315c67b00820e8c07480e50c5600ea44dcc210d4e316244bc0e901ca5ccc01b48958c7a0674b8547b58c7e5cacb85819d0c851b8660a8c3118721b8498f87b491232b94851488ba64e1e5a435cdad226a03a49d448678b72152225ad03b02e6163425a91a100cd))))) (q (q (q (ReplayFast.packedGroup 6 0x70449984a48bd72cb40758f97223515ae0408cc08783164415f904710490a060048b9684530c1c21f84a282f72e5c1148b8907162dac85990b106de002420d8b8d086205ec071836682f708a45cc8009216242cc5c4841b171a10c41b7838b16d6434c5ca865519b621d40bd93c1078a04f40a1856b19c61694aff83c1061a0a0410f8a9922ee5bf40138859115916969a888cc8ad710c465590470782134e6d58b9a878357fc1b28223052105ee43a8229173200245d190b121662e2420d8b8d08620dbc1c58b6b21a62e5436d865519b60f3c9af83f3174205ec1e0901b15022a2c68e8a3b119a3a9c393879d105216fc21785850d2e1b649a880ff2eee16dc843442f915a124445443c18782156c1f243c18ff2002434b869f0db21c442dd83c10fe60f963ff8b9c82f72e241c5837704522e640048ba3216242cc20d8b8d08620dbc5b590d3172a19541e783f3174217ac46b935f0ad60fbc43a86db070e2ab45978aef085e2a545498dc91a82406c82087f907ca257c4a78993035605dc0bd86311d32072c8bb85572c56134c518871087cb0f3c0048ba320361fe41f28b9d0ab6419a217c8d70db63a9c6c782d902fe10bc4ee8985132a01cc0d585a51f4637248a845eb91ae2e5436d8b2f15de2e4c8d886a711d22a1c54085eb151521d61148b9900122e8c85890b31712106c5c6843106de0e2c5b590d3172a1b6c32a8cdb06ee2cbc57786a319ee2e8446b8875079e4d7c47486bb150e2a045458b93236217ae7bc8dc91a3a356451d85eb221a0b6446a872490eb42cc114800908362e348588cdb19ee21d435d88c890eb42cc85882291712002420d8b8d08624f0409e8cdb19ee2e843518b9917460dbc1c58b6b21a62e5436d865500ce55ec1868b9d0936068c43a4b618b2240ec5b04cf7925e5012671cf510cd645da66dc22917320dbc85890b317120e2c5b58ce321a62e5432a8cbb9dd62e7a233c9251e363e5c228c885122d08a65c490b306de42c41c58cdb12622e844998b9f12562e8c05b8b8d19c62dac0e08cf5079e0fbc9af83f11f2e119c1b280e3040a08a40a48451173a40a45438a811db6347475a86d72de601ec1118b9b0f4e32ea228d5652b6a0d9410f8fcf24e108a61e681e105c608a4aec9177043e4eac27f85550b9a11442de858f210533d624d94811e4e0d9266dcb6b03822e2466d8ce30946127c15c8f2706ca338e21e8431174602dc5c64cdb96d6070466d8ce319d733ac4054ce396d6070466d8cf5094a0c346714cf597422dac0e08cd919ee087c2ea8cdb0d460f3c81d8cf5082a10f423b8ba32e0252a267acb6b038233d267bcb6b19b6070421d849f19eb128c15c8ce3aaca2e5a66dc1c119b2336c671821f0876039c24f84a3057233d43418047024605bc233841099eb07048fe937899c707046714cdb8382336466d821f19c71754671874e99d710146b74ce38dd62e5a670c8fd08ee4d4a66dc1c1087629ec36585db25de1d3a66cc3072811335e68383350c0d267e7139301133d1bde21e8f1b2602245c37b82e1043d33560e08cd38d061d4a663c82d1ecd222e4458790938724c447e499f8dee087a4abcbaf17621b6c0048bbc92872ef40048bb08183030403d48838dee220a442c5bb01fd0c4e24f84a505be0c4a441c6f9043d1f9e2db819d043d1e963e48a9f043a1f9c1b687970f262a640ca819d0f491f9e54f821d0f921e5c3c997072e3a49dc0cb87a5912630ea260c21d0f925d52229c39d27b10d06425884d043d0aa695886d8841306440c7836c81ab020c4cf40cb9286130465f407d9026411c40887f9105221343f3884b108e220c4428889110e1f94424821f032e064403e80cb198e31646258209055206440cf819b086a12949dc841518962f4c5dd836f08a62e841d28b8506321e949f4956d06aa035410289570f422c8c5b1814d1a0a0d040f28c1f04d2457c02247a598961e844e289c91ada29449a1827d2cb6234c25d84e1181e19242a044538632373c4e18ce084131d545e98c590796114c5f48d4917421e947708a5113920822663c849108e204482387e5109a212c10f881300fa032c0c88197111222143f388290ff210546698c4d17aa1d5466b836f19b2114c5f5831f198e35245d187a519a9331e5f58415177a403c663807899b3204442687e7108e2124425821f032e411c40987e500fa0f2a66bc4a50551334e42488471022411c3f2884d1096087c409807d0196065c3f38cd3055206444448885094a0dbc6b84cd38322065c4448885105210541548435094a0dbc6698cd71a92378c5cd4cd797c61fe4aeb4cd3950234747f342a98796114a065c197033e44741548445201e10ec41487f9082a2f5c5f580cb120a2e9c5498d411fd10aa60cb819f223a0aa43508c3a85531114807843b10521fe420a80cb120a374406140cb888a403c0c8819f032e20a43fc84152c721a8c0ba949124ae032c8a7407d8322067c41487f9082a0f3c81d949124ae4c7c669843b088a102c03e8a811a3a24146228c4d0f420aa2669d31f079e105466b915b19a5335e98f83cf082a114c1fb8cd39872239c663ca811a3a241462687a12a79330e42d8f0c8acb1fbc3fb85850ac9329e85b8dcc994b067c10f4c9f873236520c0c4430301325e041808508ad322e6068c0f045e3022636c3cb078a) (ReplayFast.packedGroup 6 0x13ec42c8c9a93e729dc5f3858714ea0a4c339867b16e20e044f94a778b0e29d41498be110d62dc43368d6894eb13ec6f645878b0e29d455c8a7717ba2344467865b16e21ecc6f18be7171a39ac04180e095730d2c1bb83812cb22e9c0528b7094ef161c53a8bdd17c2195474d88d1171a0ddc1c08ba714ee2dc253acbdd14ea2f6c3278c7717ad29d65eb837d0696230c4638be91c462e9c961954d18fa2f9c53a8e93193a2f943fc897721e6211c3f687ef040a3bec55c806500124b6a53aca87150226f468e8b5518ee4c2c3b189730c422f7c6e68e0a8b0f2f745df858717b6231c5d38abd17ae0e1ca7a88c7174e2f5c1c38a7509820e7478c8b70957b2f6c4638ba7083e527a2c3c293177e2f74327858717d22af472d8f971cd651f255ec8c5174e51545eb458797ba3a0469e858717ae2efc471864f11fe24dc55e88d09d032efc5ee864f083e3a6c5c64e6b8bba24cc2918a991d55396e5df841f171a47445b8441f843a3eac1cc9064834b107c0d2847081ef066c07b48358dc620d2727c4fb20312ae65f58bbf15722cec57d8bd70bf20972723cbbf07ce0a4a71ac1c10736128a710c7cd1f0d21d671088749c472fa46ac80091b3d386e3278bdc8b4f169c166896a93e7234464289f317c536b65969185043245b253bc0a5118e29da6a2c30f0bba1f3447588b3102220746b58e3d141606fc2dd801386e61284176801294ef5a5c7078bd893e7366c8be8bdb0cce2dc46d68d9b17b6199c5b886570de200440758bbf13e6214c5f387b3119e4c2c1bb965917ae02945d349f381d613ec17e8b8d2cb2378a32bc6f501d222f22c3cbbf17ae195c55e8d451c6a386c5f18bbf17ae0a9432b8abd052629d454f92551052388c53b8beb1186161c54088d11a3a19644818bd917be1b5c4f94e23aa9a388c5f44e35977e2f5c1528beb0cae2af49dc8e23918629da70dcbd7177e195c55e8d709a8b231c53b4abd86de0e1c1c68ba7171a231c5ed864f1c364e8410e87c920c9195e5eb8be70cae46745ed4a77a3762f6a383c4231f41195e4638cbd174d11fe36b863d0cad0a4e71a8bdb118e2e9c6a28bbf1c8e2dc41498e091dd62f5c5f38dab17c64efc71142938526231c5f086552b122f7489090e317c61e8423f901525dd11feac48be10caa2f748908be31b4637c45d3870f002211fc3e88a768527231c5d38be1157a1954ac48bdd01d644846f890e317c61c1c0088293282235c255ece091dd62f5c5f38f97073610f455e939706c9391e5f08e3517b6231c6bc8ba69c6b2f845df865f1c6a386c723865f1c9e36fc5d34e4f843a0e549d08f6920c9391e5b8839d0cbe23346d5879d07622f8a71acbe122662e32705c00917d535165f08bbf17d2230c4628bdb174e197c6a28e0b1c47436c5c64e21801253fa705cbe717d2230c5ed8be10cbe23145d38e0b070e2f5c9df8e1b9b562f8a705cbe917c2230c6fe8bda9c0b0e74700c67b149535165f488c317b6477c5f04d3d854a2faa03acf4b0f92351403a8d3c819744c43b8876f03d2032a6fdc7b317a137de0dc874e9bdb19dc3264deb806e04ce09980aa9bd3193c700425d86e209726d0c8e31b41379e18c975e935351dc4d44ddf91c63f42419c00910650d36004834c967b237c59e48ed91da31926eac13f2e69374e423908a82fb1b1c0be41458012529209cc19d2e0501ee09c807a826704cc03d413f827e01ea078c0f100f502ee05d807a817f02fc03d40bd817a01ea068c14500f5026604c807a8033006406841498032052200bc017029103de00b80f681f7005c07d4dd189ee19ec3224dcf83461d2a6e1cc85119e1ebc5cf4d4f873e353a4cfc92b241e267a644c041191105ae0b58161168936f60df91a89b775cb462c4db5803614226d3c1352b6534462528d11093d3686ae48cdf240a2fba08bd759022d363e61e8d7916fd36267ef8e7300f50aa6ab282a89b03540c610413b827601ea6acd669201e2fa2478c8d7120e1a8c6e948efab664ed467f448b8bce193c6ac42af83821a0c3a54117843e216c75541158cee37a2054c0a90915044645f865f0c0902a618d8be706322f446be89310862487455083f3118623c44778d9506ca02a40ca900505c6087c03d8d810522019403082af0292126cb878fdd2106045408884df022e42926c0c66b186d35f6218921d15420fcc8c6849d093e413c53682af00ce365473980a900f60a4493a88172d6e19aa6b7c591093e12740b682bb00cd29c638a8a71252d119e21e84669a230b7c9c44b6991be2da2071c0e701c634421f3c0eb07cd3596538930e84bb09748e04d638c4e5be26aac627120d0a9e15383df20d118e628086389a9f100424d4d3d833e5c7259cc0c923c52066a608ecd1672332464588191e1e312259ccc531672315a69cc9d71d9216a402096209a53452c3ba4d2595321e521bdc37b188520ae5e5882b178d346e0738d3e9a235bf403d4d0b8a021e4259ccc111672313267dcbb711ba2ef2225c44b043d33de82d8c3899c7020c0dc86f52669336ead28bfc99835bfc5c348618e0a466a42fc85f10c2087a55bc2171a2926de18d89b694631b2c69349dd860e54024cad52d1841264e041808110e126165f9841d17bd02ae055807a91ab110425040ed97d60c6c5de403781da00da43acab7186921662dd86388e23)) (q (ReplayFast.packedGroup 6 0x8da0a4c8e3208a39ac0418e471a6615e44688149004e0e0411b80e11b0d05260a48a4791c641147358e471a6615e43fc89330372291c18788b30bba176c11b8aaf11a20dbc1bb84a522b65b62557c6490cb219bc28c8d870dea4a3a523c8e31c8e009c4688649148e2abc28c864f04791be637c8d209d7f10d48354eb9a08a19543348519226a08da735c7f9208a391c5298d331cd6146475c82371d0a411454c87910a06225a75ccd330ff241147238a531cd6146454c91349d5b174c10f4e6b91c625642bc86551cd6052446896d9046e009c1c080a51b0d39ae471857906ee39aa72bc027119d391e82288e30f92009c6f047ff8ffe2f92699d04511c6395c69992551c8d3a762db85b10d2d3a5e37886f5043d3a3e3e4821d0f293a164718e4787ca009c8c14d339d0a411454c8e470a32238c0798d329d0b411454c8e470a3203cc72b878f06d20dbc3b64d339a6614ca723d0451532395c32c8e4694f3214453c4e579cae08da740c8e31d01395e4718e571d03009c6f183e49cd7380c4ac4e5b9c6e1d2272bce570832146272bd0450ff2395c1ce8d8706de3c6272bc21d26961f1c7d68d3f0336087c54c82df2dc20bf429588ac9c8f238c28588d1004e087472380e708a6361421d96d9070e323a723c8e3004e0dbc8228d87008a0e3ca038c8e9c4724a4abb4e0b8dfe1bec10f4df3915627c44384ded8ffe311a6e8c027052932ce3ce925f26a12abe3fc904514a606e44998aaf11661d4c646c30d1cc52abe82283e511c6009c2ee9183046d294e4998a9924762aba523d0450ff224cc5298503155e323427d82371966238c523857901d2361c3378d689967238c32086490cf219c46c38cb3275a34dc4644d2188824e92659c8e31ad215e2529c7f9208a3234323917d0c7e08dc33c867114a603cc7578a991a1603c2646c9330de21bd45574a539b0e238c5298578955f2a6410f83071155294e1c08f750479291e280850301e65ccc0784a2583ea2b32501c39d097d271e321863f01d2094a44bcf1f043d1f7e2808503112d139e54c88ac897f03ac69f4485870e079e46396d8829328a44ac40e38ffe203c56b4027a9821fe41b78ded1c16079c1f284bf06fe15e43ef8f971532052469b95ff06ca087c111967f09fe1e44299802701c505263ef8ded03ce0f941bf85791c1612fc27387f92982382c25f87df1bda079c1f2837f0af23e5c54c93b1090a052411b87c512ff384c28c44859c16079c1f2837f0af212fc3ef93b1298237b47cb8a990ff224cc24288c712fe271c3e38aae938f317c1f28df3046d25fe0f38ded097e0f941bf85791c16139c3efc4bf03ce0f941bf85791c1637b41b794c10ff24d443ef81fb12fe24cc4638df10e8925fe5968a631bba07740fd80eb12fe0c3423b8349018a37c403387d30b9e4134454497f93e24d4c6e887d292b31ffc61f47df83ce14642d281e7097e183e32785a1918e08f22ccc68323f9154637285a08a331ffc61444bf83ce0f941c496d8847b1ffc60d42378ffe302a0f3cba103ce0e245dd41e79742079c1bf857883cf382ca60928703ce24cc46394e483cf53041b78ded1c164a1c0f381fb2d3a039c8838cd90382555a118c4390876087a0fdd3b114c5079e3ef81e7298237b470592870ff208dc1188b2d1ba2081436b85bb029207ea11bc1e71bda382c94380eb0463530411885bb2bea555a118d4c10ba61fe40a488a900a614ca0f3c1e70fbe31620f3cded1c1653041b7823109ce3e5c54c8c51100248a43fc947703ce57fc69b8365043e088cb3f84ff181e08dc705836f298235cc2a88c8d0a65079e6078c2d0cb23e5c54c928706de2e8456f8b2310e610c49d88be9046e1c542ea86ad295211dc4638c1f2ac214c40f38d071a42291c3518959138e181cb1380ad144a0d220f3c36f03ca079c11e8349015a181c50b8a1d12e2280419384bf19661662273c5eb0a6508c660780471bda382c118918f046f28a46214231981e4a1c5d08c2d0cb23c046258c0f185a139c29885190c1e08c411b8f8f0f4514665268a531ada280c4bf823d0a31382e7058ba1071a2ff2705c3e50ffe0e345fc4ded9bda361c1c883e49bdb2e841c88b849b0f1ffc5c04d739266456c24f849d037e0c3403341498f8e174c45440178292065400b4149ab9606540a44d459256395a69ec6711937140c31f48d5837223525ebd06506c929de3e580528b0f19e453b429385262f647b7858695730ddc18c842c93e7211c4bb82031df524863e4830f251222b4499859c8b0f161c5ed487f884224822c3c29317b21ee44638ba71c26233c4668bdd06de41f41bb86491c8d0a4e149858717c61f2c5c6879d119e0e24b2c8391174e2dc446391212bdd161e149877700a62f7a152c8f91a890a4e43f8bdd0b0e2f8c1498ba7118e0a92149c87f17ba161c5f1829317d2230c152caab17b50a4e2c38be30f420a4c8f68bd685270a4c19588e31192161c5f187a1054a368c2ee8933119e19f4195836f20fa0e240e08cd5171a186482a429390fe2f7414989f31c062f8243fc58717c621fc55c8292957b070449989ee90ff161c5f1887f15731e844f988ce90ff19dc5df8ab906de391c5b8907d071e21fc5eb4ab98b0e40ba43fcbdf0cee21fc6b980f32d0129de1cd83e693e70df455c8bd68b0f161c4f988599b0e) (ReplayFast.packedGroup 6 0x662762c00906413ae65ea8e9d86fe2e8a742c7c900a526ce3e5821d27790c864d98c570f6631144668c7d145237e4324866d229230446108b87118e2ef4a9e838921c603ac73a8ba309ee010476a84ab06413a062198cb51cd7156cabd4e57827206d40a18435030e0682723c6d901fe1a5a4d9cc571c8e26cc5ff4e47988a197c61088c72b6e31f26fac21d04cd07463d981d0958b05cc0b78ac50ac602aa6f6d5ff2bd60d9a6f2c6b302865a226ebc6790909374615e816f00cd370609d964c9b2b0e6425583671c1608c474e864684ff21343f7827f2845361e6b08f908c973e6432584bb0e46579c8a04133a60604ca699c8331cba4d02559c1b9156534866668b4499e3423c437460b878a182c63682e90f2532ce1e284450886087a647c08501021c4a631d1412bf2288a59cc0bd01552c7648b92d912290a061408ba2955f365475293c0946b564c625451f8dd219c4359874b146a1ba469586b30ce252d4ac696b51dde18bc28f8a47818e187251ac6e91a561acc33884850c7e5ad4a7b851f0c39287e42387ee93cf030405549b7a1261e840d38c4c936711744668dab18ee525c3d98c4d17aa1e9462b45b393664b1c34d869f0b66087a4d9c14319e126c646e882d1ea526761cd899d185639d487185b70462434a4cecc0d0cb22c424c8c67f0ffe30aa4bfc231043e4c8410c8f4c92331f2c72447ff81d6121487184ab0de2087a3fec50b0cc62c423c1c6db0ff91c1605c80032c590956ad990a12e3e050c12a462bae4e4bb4456457991060bca2b4cdef1b591466379863f2e0a4cd2225c2ed2acd112648b89150892220a1edc1b9043d0c063aa84c9143e26da179c44b123108f647181490ad108de16293eb07b6087a0abc3a316710526180823700de41144718dd10f9a0bcc11e85190cbe25640a48c8f1a1a361c0ab85791ae1004627984f7008219243158129025602f40db81f51bea00422bcc301046e0524647904511c60dbc1be83870af2135cb6c45198292323c179823d1a1a361c180823700de411447188cd11a231dc3ce935106de0e1c2bc96d909ae256422f8e010a31135e02084d70bba1a0caf4854b096602f4191d67f02510bce17983228c1f0e7452545a189e62c7229dc6f127d5121637a8fa88647121446742d78f060b5c3bf43018f720c8c733830086471ee44bf430191c60c042bc83230a6512160a48485191d0c8e3dc8149191e233c1c783871b0e0c8cb6c43018f7205249858c8e8293055c18087a10292256481582368603055c3d0830087cb02fc09443e389e6134426d434f8cf601043e88ed9036a4384852821e86030c0428c88e30292256482288cf119a37e401386490cda08f43e68d87118e0104b6c83770af2438c76c87d1214a0c860c9821e860305244ac8655119a0bce3d08156858b1c14631425d92660c3c0f3414982923a02108ce6324e50526822893302ae1fe418781e7046e1e840a441e78bba37020a4c1492092361a0abc06f1bd90526822893311c607040a4823d0cfe079cafa80e3282a08dc032830d0baa1ee410889ef2daa08c48ad857902ae233a108ce85046d079e3fc904500de24cc0e081e711c6395c47187f9208a01bc49981c103ce0c3c4f793532daa08c40cf8579043e4eec2ed88cf22b6055e1bb96d882930704822893300de1fe40a4815703cf1e749a88cb313de4a242d782ed122621c20abc14911c614cc3748e770a31052682289332bea3dbc11b40e39cc63942037c8e300de15a206bc9271f1a220c48a406f946a25640a48c8f11c634cc2bc837d208a1fe446b925b00de31dc98580e30c921e7411b85dd01ae1464327823d034a20a445682f102ae27944f08edf1a3a37343138e8d03cd06961f18fe71cc22a6c0ac89e681af0b1427d8de480df0524699925b146a256464788e30af20df482287f900de2a6c4ad8c77261619243ce80e3046e035c0d28f191a1a146411e82c50de23dda0d2c071146a256482285dd1bae052464788e31a6615e41be96b3101a0ab465f89910ff2361c0d68471279a0bc417996d9115a0f941d195e90f1e4b52071c149191e238c69985790f724c2a06bd04501c605dc54c8dd70292323c699925b11c615e41be806f1536256cb59880d055a32fc4c8895f133a2a54985879d1dbe28d44ac87770ff2177445682f1034a11c4851846b1366035c3ff83cf06520c841028211269608b410f8301069d038e6eb8149191e34cc92d88e30af20df40378a9b12b65acc40682ad197e26c44c8930b0f3a31dc3248a3512b2411443987f901c6165412e8237058a1464327865b047a06b49e681e6858b177437084fb1fb20b1437a8a99043e22b416e8794858b177489a88bd1eee2a640c7853a84bb19bc8c181ad05f211c2037c1491a66496c46b880d1aba01bc034806b01c501be0a48d33191e238c2bc8c77029234cc92d8fe71052323c471857911ae37346ae837d101a411403780e30e0e05fc0c485191bce44d4b6c82370cc61682037c1491a66496c7f38829191e238c2bc88d71b9a1b5c6eb9045058a01bc41f82d704ba5b645238237226a183c28c4a47946a25642858aaf0cb2537c0088d3d0a3128d60a48c8f11c634cc2bc8c77208a19b432a865f0cd23ae46c38519047a08dc51a8a98829339ac5238959029219b432a865f0cd2361c28c823d146a))) (q (q (ReplayFast.packedGroup 6 0x2bc19090470d7e04be09e83f10b6502be0978ba3015e3044471931f285a403c3dc86b31bca56d410f8099119d02be0579548825f43e4a0b40dd9d0203742ad856126be3afc10f40dda4fe34ca057c8e3263e50b480780af188a0c843e6830f2d72069c9af9013189a0374219849906610376b5c934c815f238c98f942d201e1acc6f295b5276e02646b88c4d0f965d6204cc36f250a0372038c30900cd01766108c2f0e02017454388e7066646ea02ec973065e46ea011d27f1065008633b8e4e800726ec171805d000622345d14003815e0084011812f13a2350446d83d7063601e447482ab0afa253c3b3898d13d202640388003039e56ba0a9c25d207602c633e91fc815f0b8c0ed805d18ae27444dd8d4111b60f5c18d832b11d23cfc0a99031188a0edc1c595b72a62105405c8b8680bb350446d83d700ba23a403c802113a226ec18d815d02a640c41db954f06de0e2c6388387082a073c5b98aff21a602c45f84099804227448f481cf00e1017604c845d004207944e889bb1a82236c1eb831b065623a402e815d0d56054c8188a5d076e0dbc0bd8415061e0ee40578c311d0a434c36e89f1184a301c2fe8e1282bb350403c88db07ae23a42be80210556008c09789d10636253c4c6876713d201c400181cf063a0ed2038c0211a8201e415588db07ae23a42be812f0046259c4d6894f131a274418d8e9304f2028c09880710306245a02ecd4100f2236c1eb80990042076c4dd831b065630dc02e8c4102ba17cc26287590ece0cd44f495331e22522a0aec1db18822c7c1d782e30656565c6a0807911b60f5c474857d00420aac011812f13a226ec18d8c1d128a05740a995332a9e26440e780b18556008c4e88d4111b63a4c3b3827913d226b42f785ed129901760ed8c37075e0b8c19595971a8201e446d83d711d215f435180210556026407e8023025e27444dd831b00ba41044a7896712be25ec4d681e91d260de4382953301d6365204cc1db01322e0c8e180b0813317ec04c8b7b1af230c204ccd4111b60f5c2fd88e90132144c35396248a2702c45bb40999a8201e411e87d711b60f5c474857d00420aac011812f13a226ec18d85f301323ec419c9031129e259c4bd89ad01621c1204cc5f31a8217ec03c87f911b60f5c47486a3047a19ac2898e85061e15f401082ab00460794097831b0732099c10a809901622bac5be904103d21d9c4b1894713d217b45bc80f11b2902c66a0807911b60f5c474857d00420aac011812f13760c6c1c580b11af225124f8c3991be917ee51589f11376350446d83d711c60ebc4748a5d0bf640c43ac45fb92660cac1b78fb10bf605ea3acc8db063604bc01080231a820f5c47480790afa1d9c4f482ab0e2a26ec3ac833894bb26ec4464a2b8e2a1e7486b8a2b16d63a145bd4a2ba3862a8a4f8c7151456350403c8a5d13e12a8e0108d4100f20aac46d83d711d215f4011812f13760c6c1c5916e94bb1fe40298faf047928ae2ea89331a8201e43fc88a9109608f24f8c0211a8201e415588db07ae23a42be8023025e26ec18d8b7b0716470c8b746b18382147c38845fb861e08c425186b10372097410f80452dc1147e2ea89f11162293c81d925687730cac1c4817b06ee2f2c5e08abd1f6102e618780af926638d204fc037043d00864dd831b07ae0cf46a088db11d205740108f85015e17ec04f83b9071602e21dccd4111b60f5c47480790afa04bc4bd84a9129d0c761dc8429026102be4dd83d71f0a0e2c18d8d4100f208f43eb89bb07ae0cf46a088db07ae23a40ae80790afa008409789d1063612a418e894f12ce26344bd89ad0e0a02bc13c41db9a824c8a057cd4111b613141eb88e900f2274418d85fb015e27a4098818323d2526428f81da922f0a748f445c38de624ac2e1892b23ca4c0410f49158452220a3acc5fb12891ac624e94190f3118d648b8915087e220a171c0091376350435880790c6a24a41718bf28c6b00243588d4100f208f442487f913a2245c20a863523d11ac66a09323186d147e038813086f31d9c4038b1f289e30aa097c9bb1a8201e40978b3f05c70e1c743876b119d04be6a0831b11b61d645a38079100e2d7c1eb88e90d4608f43fc89bb111a2cbc4e8851f169e20c4917812f043e0d04a5887ef04e20b8c1da8e43084a2cda097ce85245e2d4c18783d706561b642ad812f1696195435888290fde22b454885df1b7e1b74595412f81020ebc70583790d360184097862f1e0e365459b46b18116023c36d865514b9147e3518b4715ce01b40358069009a2a8c024804b075e1c544998ed50682211c0dc8f630eaa27a45a786b10cd61bbc28f8a2b1a562d2c99c81cb1d313b5694489ab9d0a2d3a4c5c7c925111d666a08f21169e1a9c5a989bb07ae0c6c8e18b2b0eb2179c2fd8b4b06723c441bb8b368eb30c6c1eb8d4100f226ec46d89e90eb202bc3b3833c8eb3236c18d89e91a8201e40358069009227443ac898b135604c40ed954e8eb3236c18d89e915ce2a8c3ac831d128d3b4e0048b0e9da30c1c49981c10e22128c81d93ba9d97019403086d29bbb2cb46ee90d29d8f198c3278c1126da30ba0fec1fd06913b160048321001231347628c2f0f42014cab286b3184236ac3338663170e3044788953d008219240fc83a3002250bc00d90e49d8b00243d08ec50d66) (ReplayFast.packedGroup 6 0x388a171c0c9165e02945a18ef116bd076e0d381db16560e2c1c78b33167e0b8c0648b2f00da01ac034804d0092012c19a88cd06f20f0e3d08f6286f3214403f433581922cbc18788eb16860114466879d0f5a392c5ab41db834e076c171ceeb16bd022641480c9165e0224047882f16ae08743cd8d9309c21f2c28d8b4283b70dbc0d381db16660e1c59f80c9165e0c3c4998abd046226ac35841db81922cbc2b48b4b03b623340648b2f0f3a135c3d98b5e83b738545a141a786de032459781db167e0e3c1be838716562cdc5998569034d076e32480c9165e076c5a582e3168619bc3318b2b168e1ffc59b8377118e2cca171c0c9165e0b8c59b837707022ccc0528b2a85c7076c5a580c9165e0b8c5958041231d0b8e1c5866705c62cca0edc8cb0c920dbc0648b2f0c3e196c327865916562d1c5a180a5008207045538b33025a0ddc0638b3701ce0de41e181db1cc625fc2e887aa83b703245978041154e070409680e7014a2ccc046808f01622d7c19a88c316c6201c4408a6503b62cec21883c7250a2c3499084cd10d10f0e1bc92f3042a0f0c03388a30bae00d42a587cb20f10f0e184924886f31354268806725e60d36184821524910cd60e080b116be03245978041025a031c0528b33066a0324597806d00d601a402680490096349c9af806716c62cec1848f4d03b6351448c8205149a2d9c6cb8f62866b2a9c0e080411146175c01a8cd50fce08647ce40c99bc60e240648b328553148c75540c99d36378c1bf838d07222cdc59f8b2b063a2d4c0648e6f034f231c15440c9863a2d4c0d380c916964db45a140c98cc619bc064431d8cbe0b8a101c84710221fbc3f688ab1152080c16d85a90afe0c4410f8d2700ce23f40b38ce913e50b8e4638b46856b0234045841708d10aa65a5864f168d069e32d864f01932d1c0648b2a815f1e6c9d5836880fb0b2c17b402398b20d7c13e4021815e01f40108023034e0574467953d06de48bc1188e72834f008c5de81a7170e0e2c02e41a7804201f49178023015e069c617815d2a7a08c499d41a7804602bc03e80210cd6057430f88cd2a7a384c8a4967f154e30420aec9b70f66315a011c0af00fa008433580230552069c0fc96010ab6456c4638067018204ec34d8175028a06fc0ae8320834f008403e82a9245e02bc1cf866b034e0c8417193b7196a156c8ad83492b82030403341a7834e02ba154c0af00fa008415481a7834e31343d082b4855307d419082a92b6a0c72154c33507fe0aa219ac2a906123bfa18ed50b211e4eda057c0af06422e8c62b87c121ae2ef463e8eeb243e231c1c88bd518423b1c5c342e3a6725a22057cba300fa008c5f582e3108e1fbc0578bbd0836435c499879d13e502be4639093015d0b8e5d18c4d0f5e435c5de82b5918e02ba010c02300420ad435982e317d6069ca9a42e3856a1acc010802317d6014ca9a89b7118e31145de88cf2a620e2c4668a29170e45241a78c10856b00844db80af815e23320ccc5c70e4904be0dc8741068252a206ec3a10e2102be61081450cbe198c3338c4518225abc5c3402198ae0c840108c7c80fb01f402e80af18ae0c84010c7b31dd61acc3248c21028a39dc3318667185e30445c390e100422f547628e9c815f411c4db86b90d7e528a04ccc450cbe308203ec7f900462fac057807d208e26dc04c8bbd01da01e487c8a8715022e8c46788cd1ee2069c1c58649189a2e1c3aa934312e212ec2fa8a471841026603e9047136e231c04c87e50ac203749db85130e7103766108401060e37e44678c4506de24cc7e0409980fa231c4db85130d2d01f662b83210f6601f404c869b0dd2037204cc07d18ae1ecc47183210132209c2ad95e101bb30bc46381988133008c03e8c570642488415d83ff266253dc0dc874680fb315c3d988e30642008c5de90f91746233c466953d06de0e2c3248b8703823c446178e1318222a9c02095b501ce53b44bf83f880bb31f446789b718ad008e01187f9015e01f41458433078a0f347db8b61079e0fb4668884d10ba239c5de8c57064231346308a872bc21d547b890f9195e233c5d1809900b901f601180dd00fa2d84abd8b490ab6204c34f83212432034203ec0dd0046238c21a93b70ac201f457687f7077a0f0c2d986a106f24d040a2815c80fb158421a802300fa49dc19086a12b3a131406840dd80460a3406e8cff025e4edc1a0971f0b7616bc62b8321056a10c45ea921f17463b14ada42b580462d841e295d303071924775412f886a585206ec7e50ac22c84850402380465aec93f8e81086a15849db402381ba008c0c18c2080470d34198956501a2008cb2985b2815f238c807942d263e0c7409780af05c649fc011834d2ac902be471900f285a0c74097931f066a02bc15a904718ae1ecc2fd8f51086210cc5ea93b72b6a5c7c1f845fba6be1df4289c14511990ad6471900f015e3254471931f285a403c18e812f208e0cd415a84c52b3a48641458433078913162b18c5700ca5b4c6559013086649dc5ea93b70d2e216c1f8cec5243e2e8a1bccd1f07f10ad606883cb056a0fe2097d31f0d7204ba1a6c3ef06990cd637784352a3d0cc62b1866b1cba559218ec0af184250b40c1cc4503060c82171c55b26be019c7408ebf0fe20d320c1c65f02bb26dc46640af91c64c7ca16900f01ba)) (q (ReplayFast.packedGroup 6 0x19bc3338b1316062c1c29d93b11ae20e3c57f43c3872a0d6c5858367271e39cc079821f01e213f46d586490cda18fc3788b1285c717f41718af307862c4c77185fa878717f42bc893112560f0c59145fd8f4215e41718af3163e24cc5898df90bf7231c583457995fe0b8c579835b161615e458387a11ae20dbc1c7838d06fa2bac5778af70ad237e4589457985c615de4638af285c70d6c58587a1119e23341b7838707160ddc3248aff15d62bdc86990e105c6321a266c37715ed103e666828d081d12b67698b2686b72c3c1ad8b1308d319546d5435b8f420d6c30f8f251c3e2c0c33e8b0686b70d6c59187a10c3e387c256435b9e4a2c0c1ad8aab160d0d6e3598009164e133441c8b1b2b6a11a458f835b0c3e1ddc2ee92930f42233432d8aeb118e010457990f915dd13362348b1f00122c9c46b80331e4a2c0c2ee87a11b3a35c45288a97119a240c32d86d715d650544638aff095f0e1c579446980120f0e1178b2686b71ddc0298b0e86a71f1c29142b5978a193c5e340d9809237142bb80d91a3a122c48382d906a646b20edc13b0155069e41c8ea9095e5a1206bd5291806198c60940c992ae2eca048c28d050a04fc09a855900cd02360408083196631b2045c7cd251102260da92f51a0101d67c985ab116101b6650882b120501ae248806984da09bc10b933c809b0b149fb404b86e2379a024c04916a602240258dfd168d012e23487b916861e845ab804916a6076c5a584fb0f3a19cc4e39291034d012623487b316be1e845ab87b916861e74048808901922cbc2ee8049167e24cc4758a990f1e06e4af485788093012c5b184690f722d0c3d98b5f0bba1e741e18b3701120234024804d16ce249c06b88a916761fe4448404d80962d8c23487a116ae1ee45a18091040a0f0c59b80890116108446b89e513c23b7c68e835b11a2373406986d70c4e22f45a5404b88d21ee45a187b316be177404880c9165e1e845ab821704361e741e1892d054a2cfc02488a91022206c821804b009a2c74305404d88d21ecc5af892d01922cbc3dc8b43054a2cfc3d08b57012208141e18b3701122cec03a8f9116ce3b7c4f2808a8097024410283c3166e02241e7935d05690126025804d00d201ac036804908d21ecc5af87a116ae20a4427884709990ad659d8d870569146e2ea8a4f0e9102460488b4301121db228cc6c5101111c6495851888d30224467408b87862cdc044808d01161084238409181222d4c2348b5701922cbc68a8b4b03b719540d340918122076c5af44cd96ce146c56b409181922cbc2348b570f96024454c87928123012c036804d00d6012403480c9165e11a45ab87cb12ee2b5c0488b67099a24cc59f8d2f0a351336025806d009a01ac024806901922cbc2348b570f9625dc56b809116ce177404484cd1052146c59f83f9037215e6595857911a1171e06988bc8af3192432d87510dea2d2a28dc3c3166e022421096b3219e3d62266c0c9165e11a45ab85dd0f9625dc1e18b37116222a49c382bb169638f47f781a7165619240db8752898b1f342ee8f87110623ac12e830f10aa087c0dc88d520761d3a06bc92701ae3e3442a857888d302246b843f9861e0fe206dc041074a0704553929b033a066c071830901b50a96152825c882f206c69343ff905223aa1fcc3a525a901ee03d80668787022446880c9165e0f0c5a5865b16560e7404488cf0f3a1e841d88b5687870fe4044806d00d601a4026804900960ffc595866f1686233c3ce8a7507850ffe1fc8f11169d0fe61fc80c9165e2d4c0d386490cda19a432a8b2b1686183c5a543f980960134034806b00da012404483f91ae23d8a1fcc08901922cbc9df8c7d16bd0fc6075933b1a26438c171c5b70461076e0448c7c834f0224468408f872a08749d087cb20c902260648b2f06de069c5a981db167e0e3c1be8b2b166e022432486550cd22d2c5258b42811320c40448b5f03b62cfc1c38b3306fa2cdc0d38b5300da01ac034804d01160124047804b05c62d2c36d8727146634741fc80c9165e01b40358069009a012402593a1153e105456b831d91ba241a171c1db167e0e1c599837d166e0e3c59581a706de0324597806d00d601a4026804900962cb410e8f63119a1eb47008b428113076c59f838716660df459b838f16560324597806d00d601a40268049009602245a58b2d043a31d47b140899062076c59f837d166e069c5a9808b011e1b6c3938a390f6602220edc1db16be069c5a9836f01922cbc1718b3307160ddc5958b370f66233432486550cd2197c5a58b43168e03ac6f78c87008213cc1f240899e6a280404442e383b62d7c0d38b53063a3baa044c089232d076e0d38b5303b62ccc1c58b2b06ee2cdc17180c9165e0c3c1b7806d00d601a4026804900960fc45a1804112320fe66d58f6287e328a45a942e381922cbc33482e30f9a2d0a171c0c9165e19543348b4b069e2d0a0edc0c9165e0c3c1b781db16560e0459b82e316ae087403f87c91c924d2c02242e3834e2d4c18e8daa83b7069c5a980c9165e02945148b42834f0dbc0648b2f034e076c59b837707020df45998b2b167e0704171830f12662af406e8415079e456c20183ed0bb62d8c1148b67066a1d3c36b819f2df25d7422d43358d4616447948e608453176c49982290882220c10f874f0b22) (q (ReplayFast.packedGroup 6 0xf2a13fc3a10dd61bbc10f803302b7231c01880a502a7054c5ca8b011855054e8dd88cf17261f0460e40338d0607042ee8ed123f900c6463803106fe00cc5e59133178900ce463803106fe00cc4998bd10f82520c5e4803106fe00cc4998683118a09fc7279678806700c41bf8683118a2f4c13f8bd5074207040ad86d7118e054c5e885dd23fa00cc15a8313094a0c34ab28bc886271a8c1e7903b1e0a20a4750842e82a700c4439815b06fe0e8434188c5038202940a9915b0bae1d4c35a8bc882a7054c6888313093e0e140cf92630b5a1bac765875282b700c41bf8683038202941d087512bea175c2e88bd122b6231c0a98d110626127c1c2821f147a056a13fc03106fe20820fec92b03822454afa4153894a0aec189404b8d06070449991fd282a3b4424f8033110653640cf8712806302944638b9300621924327865f172a2e640e088c51742054c8fe8b9f03fa012c5d141fd92561bcc3a641538062192405288c71726197c5cc88c50382193c5ca83a10066054c5d180091a1e24ac76585d722b60c4a0a9c0a5074200c432488c71726193c5ca865f173200cc5cf88c51742012e13f8e4f045e2e6a019c5dd282a3b4474b4031814a27dc01880a51716231c0fe8a23152623345cb80a517261ecc5cf8153001200cc46b8ba2806702943d98b9f009600245d180331efa2a04435802f17262ab45ca91b10aa2036436b86db2d5e2e62019c7b3173e2e4c11e87690ec200cca1091b1171a0c7c8db41fd809602945c98b8b1a822e5c0048ba311ae07f477588e5173e08f48ff9421236233b45c641fd97261a8c3538b9903821a0c8fe8cba809702942694031814a134c05288c700620e8402588c517420d240fe82b704fe00245d188cd014a2e4c3ce87b311162e7c27084fb01ba2e545cc86db0d4e376c3b48c6284ff02945cb404b814a00c446380ad018a02f45cb80a5118a012c65d868301ba1774a0a83072431012e5d0800917462e4c5cc86a71dd62e7c0258a871efa08f43fc8e0704fe19ac10f92b51cae4e8a025cb931ef2181446691b110d64d42018c0a51716231c1f68b8d063e02942018ba107da2e3446d915b079e00c45ce804b1199054e35186a7173201fe0e0859880971e743d99351173e211c2ec8813085d00ce3d9935123fe2e7a018ce930eae233454387b326a225cc5cf886b236100be03f88c700960dbc018802f15fe00cc58b8af307120ddc57789b315ed012e4678de315de012c58981530f662c7a0a9c03100fe19f40178aff00662c5c18789330bba23ac54c81b902a60dc61b987508097378c57788d10cda012c575403180fe15dc581876d00622c7c0178aff06e22bbc0198b1706ee4efc57b4371a3222c0a018cb0300622bcc7798b130f7e233c1b8838915de01fc338802f15fe0ddc1c58af70ffe2baa194c6f11a790566715821e809700cc58b8655095900c6463807e805f386403f83c315de012c575815915ee0df40198b17006200bc82b8b13161e0024593842111ae0ca476f8a951b9a234478c86d70cde2c2c8be8b02895b2c2c33480771605012e03f857702b22bdc0198b171da62c9c985804b00ee1ee4581404b82b22bdc1be89fb196201fc5858feb00960f0e4618b2282b3056470c8aee82b301fc2bb815916061ee48f643719c262c2a0acc033162e08743e5815906e213e41e18aeb073a41946f643c396160e3c78c437180662c5c3e58c7e82b300cc20c8b1680ff2c1c1b88aeb0cce01fc6d28afe80ff01fc58f8b0706e22bac3338eea80ff2c1c1b88aeb0cce05645778033162e0f0c58991c311a228a4579838116062bdc10e934b00fd0f0e583837115d6199c0ac8aef00662c5c8e188cd11a22bcc3dc838116062bdc1bc88ea86e305645778b0700662c5c1b88b1f1e662c0c03b87b31c3d0dc658383711ede2c0a1b8c033162e056457787c9160e01dc0208b0b23760dc457f80a5061e2bcc72584cc86e300cc58b87c9070e0df45798af7043a36143e8934b2bd505663dd815886b73e5c171ca99271505665838e1f00662c5c467837f07220e241c68af715d62bcc57f85eb161d013633c9715009901de3e584fb0cf6271a025c049084226e44f08a81006200bc54e807723f63fa418c837107be012c4e58159055a15f419c8a15128a180472c4033895a0d6c57b8033163e32141bb837d06fe0e045798aff15de2bac0528b03118e3ccc583403386b62bdc019937715d500ce1ad8af700662c4c6b8837706fa0dfc5798aff15de02945148b0280670d6c57b87a105c600c4017803313924bdc57d88cf06de0ddc1be837f15e62bfc57783ed1a6100ce018803314a236621adc35b16061eb425788cc86b70d6c58583c30a7615e22fdc39d1bdd15e61e1835b161619ec64384f70af22bbc1ce933b0462292a2bcc4af07860d6c585857906de0e34869823115fd14ee7888b0e895f19241ad8b0b078612bc58186690cc62c4c58390e3090a1bc429d8d70895f1e8432483c306b62c2c6b8836f0bf62c4c6fc8b0721c639d427b90d3033e12ba2fdc36f06b62c2c07582e3022a14ec0db86f502561d4429586448a770d6c58580eb05c6087c2578a6311da4fb416e8e34895f08c46bf8aff165a12ba1e1c3c30a762bba2bcc7af11a514ee57583911ae10f0e57583c315e60e2c6b843c3878636ac1ad8b0b0cda) (ReplayFast.packedGroup 6 0x55c10f8703038d055e3248c691fe20e740208009185e317c2cf8ac70272039c0da8bdd02522fc40ab88c3083a02b458a850f185a0e1c161460da14a047407f81930255167e35f80c70a2205840d7869b23ae03fa2cdc6db070e1c5422e88d707be444c20a8421178e38247f888cf296e0e747d6854f8f42309a288c39d20a9141660a80eb1846193c282893317e614445cb839d09ae38245d84511982a18ec6114505982a03ac611864f1d362e5c2ee868300821f34af487d10a961f9c2598e5a89af1f3426b447d9bf230c2224c449263d1196a5485d50bb62acc10f444f886a0d02211d2ef11090f5625b84fd2c090dee042808101fd083e2cc89a1041d0d460db92f502490bde69389c285a344d47bb896d0f8e214444a42c9903623f214fc19f25ad074e03286d0834f1054754415f889a113a025cf3b177900063d3815f0eba20bc02581a71d6a000452d8a591db6299456c41a78f4e2a5454b8edb1e6a2b620afc75d11ba20bc2cd8903152a2a4c76d8a590efe167c357404b91ba1e9c41781a705ee3ad400089f514b22a2453288cd11ca21e438d804a80031e9c16482d1031616644d08577141a17ac46e882f0d5e3af40008a8715123b6c79a8e9f119e21ec1a881d30466083a000d01b11ca057c14f856f0a7600042a742f78f4e2a4c54b8d4114b23cd446688e50d5e21e42b7871f0b89069e16887a7059223744178a0f1426069c2bc89b51206233ca1f900108462a4c1198d4114b20bdc80d829f1d790b463d382c90eba237441789052dda3aa46429685152a2a4c54b856f0b3e3b6c6a08a591e6a3a7c466901b1d7a21ec43c871f053e1194119851107a9069e3ae8fb30af2062c3728ea9034e13b2164c75d11ba20bc1648a9724020b2c16887612ba90b264178f3514a221ec1648e9e857b2eac03c8bd884bf18fc281933481bf02141cc8231145d02861bb83191082210c5438a811dbe347446788d11af22ae43bd87790caa16645b289731302028406f424f96fe196c61341e3a4fa4b1a0f0c15f0c8905065db8377179d04e6007801b0286020409c8141086a3c540f095d8828300244618de50272231c007801b0286020c49c824f082a067c0c88445244a1a6cb268d2d112631c435186190c1a52ac0f1863f057a014c4c9825f074e05041bd872d061614947c943a7847a239212fca81196e049c09283a704be09640ff865308f90af66f0879683c7050c007801b118e230c09c824f033e1a6c3068d2d1126111431f81e2849f050c0409199078e5764562841283c7379409c88c70286067c0c8869b0c3218341278d02801f37940a18009001e141434d964d0d461af48cc8285082a06440cd8445086a02341e783f520760af491286190c1a1fbc63880ab0c8220a40f1824f06f6398402e424f824e049412783a68a5f35c46264505801e067c0ce81e1a6c21e0c36c400f81065c940cf93610db2159c2bf8143079a37540ef81e104e2500c0c383cf033a064c37f8de50012231c461836d12c21414324914918d23fc468090b1001e15042848e951052233c8d387bb1d062e72007c79d00a61f1cb0f800f28b220b474145059c1a231c04185671186258400486ff0afe161403180810a0a2a0c30e868b0a5e014c4c9842f134914be29795110f35141646380830ace230c4b0857f0b0a06740c986ff01020024309861d02461a04023878f0a0a2b34436478f80121bfc0298993085e1eac0074613918e020c2b388c312c200242bf8585033a064c37f80810c2604ac3c7805324ca264c2a0842f1e461eae63088bb103214e23c7c5050a5f21b45668a368a0b1e6c3c9852f0a091e0e0a183c72332156cad98ac500cd1df6375867f0d2e16a43a5476981a21a7a3b3c929087a246a3b0d5f714c903662d78866805f00bc06c4049805e012443f4759805e01248ee40cb809200bc06545a7809200bc2d34747805e01244ed42a7809200bc1534741805e01248ec42c3805e012416143a980920ea202cc02f0092016239cc02f1d310756017804903a91c96017893e8dcf012401786e68e0b00bc0248f1c8da7012464945e9805e17a2362c02f0092437a355c049005e4302322c0491289183e017804921711806017894c8bfb00bc4a345eb805e01246484599805e01244b74579809200bc4b54577805e01244a54575805e01244b24073805e0124039453b809232fa269c04912bd13361a0908a895f2e6c1178b9e895b2fd43c18bf0880716ec38943c39b4223921c2c8af27760c4207bc36901ee0d9208bc7cd0a8100ce3e58116806300cc33d8031014a0a546f08858862706d4074812a85b706d4074812682b324a4430815883fb02f41d58126806700c401988c703fa31e213fc2db14d907f646380a5074207f40a9415ba9b630aa025c5750b8900ce0198031118e31e2019c031014a00cc49988c702a500ce462827f0bae00c40528cd50d8a054c1d0815b118a09fc2eb8313009600cc66a85830b221a0c0e0940d0ea201941c2842f0a820d5c3f38713024e0f0c423907900364c321e1c34326ce264c27a878f03c602f21c2c0311bc10c4e1d08033118a09fc2eb81c10d061d4466a859100620fb424f8435043e16ec6f088a884ff1a0c8ad88c702b6070401880a50742054c2ee91fd00961b4c062831282b709fcb57815a86270d240938c7b2836)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6741444251808209a41288217043e02fc1a8468b8516087a329c7ad1de90b5e3aa8d9905ae083a321cdab179918ee5e98d69170911462288e268c5b5a54316444991c64c7c82d8927109211220c8c5d50bb624cc5a0915b1a9206440df8d7f0dd9184e33b86128c5307041cb83ed0862127c4998cf48c2713ec3e38eaf0dc203c4321447786fa108423b897d1b9911de54d895b11a21c842364441887e110410f84772076388a2f1c2c30fa2087a2e5c3a51dc9166e1c985db0baa08c46b945819b5e202a2b2c30f2da9156624d889f093d0d361a687f28a6b17f4504405bae12016a296c0650a5914960db80e70255143e10f85d50de25602284c01907550bce7c68861058a0bca26dd39d0589102e9fa8646826304c44c485ea827f04fc1e3437b842a394a1acc7f9143d0d362b0821e867f438464386d709c245e448143238b6e0da4158c19f1afd09ee7368d611c2d074e2c685810d2d01d618787c900ea1e420e4cbfb06fa2f420d7d0bd215e2faa0c6c4fd1f9105ae05f83ab0251055e063816a810f3ddc27d86ff04a500760078ea321f22c52007cea3162a007432a8ff118be31a43248b9902ae003c07d808709aa019c063816b17ea0e1c0d787cd031a30c20d7cc7d1881021e00e86550c9231a462f8b9902ae003c7f880411d462c5430e80c700ce06bc6208087197a2fd2043c01d0caa19246348c5f1732055c7f88041001e18740638067035e31043d980fb187e3a8c58a8acf18ba021c8d383a9149a31f41bb8bcb0b36010426d8eed09c208c477b8fab187906be3e685d90a9503ee62f80fb0a1d05ae1d2876481f7003c00e86550c9231a462f8b9902ae3fc40208ea3162a03ec30e80c700ce05ac0d781c9187a1f2c2a585bf0bb2162c2bf8c4124fe201c3d98be1202a000c1368a652205072602081c90b363bb20e4c777003614242cd84da835f085c10a8c3d1bfe2f2a0b5c61d018e019c05f8559097213c47238c3081f7003c00e86550c9231a462f8b9902ae3a8c58a8ff109aa134403380c7039206bc02080fb02520494a3d839d034605ac5fa8bcb17c2000c4f18e6c81f7238c07d81a30376044c0b58bf52a9a0e1c63e8c4117c24b5400182f11b1903ee2889055283603ec1d281750336369c20541af818e010410081af006630f43d081cb17960ddc0e9827b20aa0e949858bf484f70104089826b18fa1f3462041d3824a058405541cb873a59fc1b441c99fe2317c0078c6909aa019c063814d09a212ec00e86550c922e640208ea3162a07240d7803303960e7419141cb845621f4042837b05d637042b241af818e06bc97a85248393081432a875b159e072c10b8215187a2f2c3d0875506320ddc0e4880f101a134c39c88c112d2273452883590c5236620e4c205042e085461e8bcb0f424d0c18c837704f5003e00e8655173230c403281571fe231a40208c5f0c9229dc0c6800f214a29a2007c64918d2317c7f8815700ca29dc0c68087001245248d38ea3162a007432a8e470ac607240e988bb0616205415880bf03e65b6cb7386dd001e102a158cc3d0f420184020834d1fc62f2a0e9c6550eb6018402086490c360d345e58033001e0a4c0018425138a2a4c6aa93e883930194020861d212a136c05f88150a120a0c50f418d831a391c2b38ec9096e136a0c6c0411dda429469c869682af007432a8ff118be055c1d2839d179607240c686bd1861063600e865517ea1a8c7518b15234e074c3ad80091caa452454084211eb634746aa4157803a195462f818d067e19246348c5f1fe2055c7518b15003a195418485350562166c0208c6b010a0b0c24c42b198820c2403280410f9624643e186dd056e42545e582b103e60afc10284bb09a2185c18c8377011204a410f80d309f20d642a489c50b5216bc6b687f31ec914d619f8ff118d2010432487cd0a6a167c0704535803a195419f8c691fe21f340208535057e0ac40f283f903ba081422e864918be055c7518b15187a1d543d088c3234e074c2e584bb09a2185c3b9834d025228fc5e595950772034cb1845cb987a010426d8eed09c214246cc8a4d1ada341465c8958867f3fc463480410c92317c0ab91e30c2e072403280ad003a19545fa86a3067e14d484a859b94ee30c229ac7cd061609ba19fcea3162a007432a8c5f03ca0cfc287c8c3234d0cfe1c3875b07be0cfc72a41c9803a195462f818da68230c20abc0c702da415200ecff118be31a432481570a1e2f1c1bb8535178e0ddc02085cb1186063406392cb0f96136c2a584f5017e085c00e80670bb207220c6c377185a4b2c30e86a3008230943e584db0a963bb427a85890bc603840c68bf112a61e4c1ef8c2f1052166c78245cb978e0ddc30d81c9178e0ddc96587cd09a201046128bc70b3e063407088c317e2254c4bb8c2d07be30bc11e84210b365be20c6c21b042e1f2c020859f043e4bd4092818d0155167e27c85d30a9114d66f18b9482af317c28781570a69143e4638b14869b0e7409491e3069a59fa0abc1571845071e020839d0586087c10c826d06060b7caee91e282af3fc46348041073a317c324859f14ee071c1618157043e0f960738c88858701041ce82c300ce3bb426882b7042a59fc1f242b784d60adc13642c389aa172c2a541c7843209b416f836482af31a453b864918be3fc42cf8041073a) (ReplayFast.packedGroup 6 0x2e5c3a9838918b5105e49984171a4e1b2c2ed881b0e9e123c45744179266105c2aa8d6b114240722aac5db12664c1417b88a72a0d105e499858111fa282c6b5409198fa1c0c61c8931082e0de45d8838907162e5c5bd86cf0ef501ee14582850122087c2aa855f00f5105e20b86f78e0630e231acc3304362e5a2e6c8c31829105e439841706f22ec45e483770ec1105e1bc8bb1082e2dec1c5871f082e2dec0bc83990b9a01c64988d2714f612740df80708b9b0de45d8838b0bae30143df8f38882f24c4439817906f22ec41cd81c11c6a127c53d86f707e617342eb8c3b17be301405b8303043e114c10e8c331bae3c94611417986f22ec431a817906ee0e241c58c3917922e5c5bd89310462070420b8c370d9e1dec2d685d10e3a1d32367c9310d8e1b3440586cb080a1b3a3bdc1c119aa1d4c38ecc050c923bc220bc931061e1754a5484170ac918d620a837917621c5431a8c3b0ef630e498f871d18fa30dc2ea85dd04621d946028bc917be3c0c00189c515262ae490688d10cb21d6238ec7ab0e3a1d823d5c9330ec11c7638e8de111611dee38e89310ef631f461b94a9116216046b5879d037e316c3a9478f926223f43a781bf19511dee63e8c37118630542ee87799eea30123b2c433164118d649586348e3b1c743b0cc7d186d1c7e5808b968e3b0c3c5cb837921f22ec21bcc6bd07a21b445e488cf0e561c7461b830f0e3e0de438d46d18d7a0f441a588d10da202723aec6bd0e870f44467472d861e0e7c24e472b8f762e5a38fc79d0e3a30dc49988b1204e3f0c8ad8c0501ba1f140228191172d1c7635e870387a231f235ec8c518711ac61e888d08bef37c40fd43d182f20f4404e45a78bae33521e8c17907a22f241be838117e62dec01886d11c1e30122b4cf3318090f46179817907a215a432786630cce308c602813116f515a61e882f302f215a41c88b971dd630dc499830f0b3623343ce87a111620de461945698ad23a6c5cb456996f60f44179817906de15a405285a718450f46179817906de2fcc1c6838f172e2dec38183d11845169e60287b91ced0f4635e8c3709ae0f42179c17918620bcc5cb87bb118e169a179c17906de0bcc3ce87b90f42301461985f717924e841b18d848bef0df41c08bf3014a2dea179cc3105e6169e6fc8c1485e7231c0bc422f9fba24ea0bccbb1070e0e241bb838b172e2dec0bc82f317922fcc2d3868102ae0f942fb8c37038e1e743e58c33045e30ec466801d01d612ac11b41c78d02055c1f281c68bef1a043e685e287cb06d41f245a7986211ce5148c0485e70e1c5f9837717920dbc1c48b9707162dec0bc82f300062f7c2188fad18662af461b87a71a8235b42fb8755100e0f763b8833311cd0bce0d685f703822a4c1ee82f3191e24aca0543dd835a308c33f81c107ba30cc7928c052d5e055c4518c3700ce08bc1848d4518750f760d68c23043a0be41e8ce1518090be633f81c100821f2c0ab88a3056e019a179c6d7110630ec4818907082a2af461b882f1f5630ca0d6c67f0ffd05e61c58b7b06ee2f241c48b97070e2fcc60a817901d612ac0d681af9d2e46120d6cc310cbe37e43ce8a03186631d43d68c37069e30120bccc1506ee2f241c48b97070e2fcc611864f035a30c40bc8c3300522f7c0018a93119a1e746408d932b7e30ea0d6cc230c9e0e2c5bd837717920e245cb838717e60dbc3a180b9061e24cc118872b0d6105fe187871082f330545558c2282a330ec49382f282634db4018409d918e3052027cc310cd23014618801d0cda38145bd404d997a013461d83af035e11744c281551e5a0f441c38f451aba027423688d121f2013a04ec3d1063627944f189bd13a20ce41da948f05a6061404e81510261013e0268c3b075e11744c281af02aa35747a28f2d186e0f441c3817f08e605e44f1846b0b4e0b344c789af0eb20be432d804f035905e61e8831b1376274419c83b5291e041c169805882ab0f4418d8387152a2a4c54d89bd13a2256c7438339119e0ed4a47846d07ba11ac11d8155058e05e404e8986809b30dc1d78387009a1b5c38f8c31124e1bcc4418c2311a2233c32c879d180a1d742ee830506a62e5c13dc7af1865013661b83af04f6068c1c388d1119e1924239879d1862249c3a885dd180a1eb43e286590cde30cc5cb8c23009a2dea239c71d0e3d09ee1e88387119e1e743b0872d1872000c4f1847305e21d74611827b182a470c6fe8b7b1862249c9f74761870e233c5e48e6d13c6000c61c8f4b0e3509ee61183af070e1d84618871f0dae23446bc864916f6190487180d304f62f223b0c9270ce21bcc69a92af0c7d1d761c38feb11a230c432486590cb6249c6028b7b0bba38a4458885711064bfc10f4739918646ec60a471f8e722f7c1c3845d11a235e44678dfd0cd22dec60a8c050e3e26e468e8f45187608dc42b91350e351c7e38f89d88eb723145d847399fd6308a396d23719e6057a224c4491b3d17de471905b133e4c7a0eac049137a3b7c51085f703a91c8638188cf1c322e5c38fc0770e371e84619465781d62cb453183970ad204545cb8d7f0f5e195c619470386de0e341be8b970ad22f22376d17d18091b463318667180a00c45bd46bd8f662d32357d30b17922334467836f070e0e3c5d88b7b118e15a460a864f18450d8e1b190648513)) (q (ReplayFast.packedGroup 6 0x32b461b409d80262f2422a809d00262fcc1be806f1eee308c56588d10c4e231c5d89739009102760098bf3195a30dc224837d159637344678a931a82231c5d88319054e1dac7f4406f80262fcc36b8379013a308c114806f1876323c0f083d1063a177423a8c330f8e23448dd8f191c32192460a8b7b172e231caf48041176216dc3f3854b07be39fc01d8ac908aa374c0a496f888eb07841a9c3d11ae10c760f083d1013a11d461141e180262fcc61c81e1063906960098c7717e501be04e8c2300262fcc0378bc906fa11d44418229124e17741a98c331c422e5c3d7801317e60694037c229124e01ba226c6b1187101be441806f22d508a62268c33013a308c61b87a70452430c73b8c1488a7231c5d8444d80262fcc1bc840304520c7618e8c3888070df41c6838717922e5c9d08bb0863b0274112c7391845027674b831d1872027461b83d1119e2c0464286350ad1027618e8c3907a21bcc61d931d00262fcc74b806f0dae11343ce8225179211546e68a93153635044ad840307be2ec42298c050e422dec686809c84f70c143fc827a88a70f443d6918318663c7c5cb440391ce11ac3fc82f104f722ac39a88ac844b113474b837908064f9c1b68b97044a09ea201c44d00de18f4201444d863a0fa63a18c38863b1d6c18e8bc900262fcc74b806f070e233c22982190e550c760098bf30de630ec74b837900de1b5c1be8421118a2ec40268bdf24e230d418e8a951dbe4704467820508a50de6156837907d224442268bc9090630142ee8e2106a62e5c2bd8c3289070de41f486f3184611345e4801317e60df470844759c2230121f4c37905d202140cf806f0e260fa4229c7bb0f421ee45cb8c33270e30121f4c01317e606940098bf305d2110c5ef804d17622cb41f48b7a86f3067c037801317e6220c7c084590b6e0de461b8403082f105c70c8b96882f004c3578bf288071eec3d08b971d1e30ca1bcc873055b1d84138c01317e60f441c3875b187101be2dd841700de30ec441885710ca30cc61b87a700262fcca4a86af172d06969858bc880df01bc5cb80131c322fca037c01317e601bc41486d70e2a2b2c1388bdf15ba26145498a9b1a82256c1bc8c3907a2069446783d31aa24b9423587f9055a15f417888770c8a30dc7ba81e718090de60098bf304e22f7c026875a84e3004c5f9837917920df422982710ec2211c38d427186f22f2436b8829002611544848453152629646a08c350906100c23a8c390a662b4474987570fba2a641e7827123e111d60098bf30dae23144618ad117621d5c4298ca71d2e149a229c01326162fca201c01317e636cc619437986f230e41e888cf15a21c6c10e8e7915310f866b88c3286f3024446788c3182a1e843dc91bb1866301420c8c228123004c0f08bf280df004c5f9890d00de4c7c04881e1870e1d6a048c90d00de4c7c496876080df243461d88290dae004c5f987151596240c5498d4114b202444968c3907a2233c3d083e118662a64423806f0dea30d41d388e7184633e42b791bb03c1024648685bb00262fcc0488c8f080621bc3b0837d071a0e3c229409180262fcc74b82eb0ad24c2c4678bc906de0e3c1b580eb16f5004e048801308ea05e41bc8931045230e220bc2ed19490de60098c37082e024423a85bb06f22ec42c08c8f080621bc63e86c786ee0e241c5845397922e5c2298b7a8b031604009847501223a5c17582e10ad2405425145818026105c04884750b760de45d881c103722dec2018fcf0716233c2b4cc370f821efc3d38b97180a3454619441788ea004c61b80910de6220c611886518661e9c20b85691f962dea2b4c09108ea220c0098c3705c2244c49581c11c6a128c5e483a5243e2e5a20bc09108ea220c170891312560de45d8836f0716105c251455fa376308a229c21d08a511d60098c3706f22ec423a8c391262157c1c4838b172e2dec0e086cf1ca21d3460a86830ad1157e009876088eb004c114cad10e8502e6aa188d08027024405c8229002630e2114c887111224cc40d8d6b1a4e1b340df84a10e9e05e6176819f0b76087a009c3d1012202e444388891266233c468864902f21d4c1ab87512076004a0bcc09103722a6438d40b98172301412e8b970f760de45d880b9180a097486b8b96817305e461c80b904522e5c23a86c71d86305223ac2290d96142c3e98179187202e43dc893311fa0bdc2ed88b3091e1602114c6cb18660de45d88229157a596c5bd422982f230e449986cb18661c7447e83f305ee0c3c04882ed0e06157c2aa84750452067c22d471d86f22ec436386cf182a35d45bd455f82f230e405c893308f2157c47e470382f230e405c8933012208c42dd855f11fa11e42aa40b992660de45d8837707120e2c5e48b9716f602e40e086cf046233842aa46cb81220de45d88a990d960ddc1c4838b17922e5c5bd843b01711b2e0488a99037205e461c87b90abe0bdc2c0cc5b1011157e3dc86c72cce30522aac93320960bda0bcc7b90e8502460bc8c3901221d0a217c07b0fd902460488c370f721eec60288eb172d105e0e08b7a82f305e40488c37082e24cc217855f0aaa1cdc45084a08abf10bc0488c37126605e42c088fd1ad606fc24f84a10ea60dbc187864924a62e5a217c091186e24cc1bc8bb11a4e1b2c2ed881b085e22bc3ce830f091e) (ReplayFast.packedGroup 6 0x77c4688d4d0eca328c05388cc844b08940554229851632d42c88730844b00246ac81a504221d946968225079a0a2c7054225834a30b460f80091ab202ac1088765194646ec05394e2842334b4004816d0dd659d491641df801235640b881d51a5a0064651876502f21bac29b41d5a286356446894e3014e02f45c2863b071e2ff42188ca2814f35645dd838721b60ddc5fe817b17a600a40538c4b0f4e31520d2c0091ab21a7c2ad85b326be49f45fe8e09177505b698f8d5918b251dc042884b0ac206940b686a1250e1bac0e5c01d119905b662c9477014e2f4c98f8d59010a06942b086a10dd6310c0418c2d2b8622d47038ad519ba2be40b987f9183e4d340b68d5f01a603e452a91bb14460ddc6b68bbb1ce20294607416d983e4c7c62c94772b86381c0b6817102e62b540538bd31d0a02142b086a11ab20694616934d0156357c841830f2d42293c8dd84810702401c5c240a7a63e356445a81210682029c10f85610396075437586a083ab22d46ac931f02420d04053821f034a2a7c0ca8c4a839704f470341a59c1659ba0cac01d1b55048654f8c4b0102111409c81432a3e307c1e395b323321b5c377819d1c1600743c18ac5185a1b6482380670b1a162409091bb22820dbc513836b14a208143f688290f0d048674284e12c7e2bc408b85450156048434340a78516110c05340b38cce180c30280b30e81061e66d8bfe82fb311446794970f420124626416983be3aca0a4c2571a210286004800a813b472c00540938b7616bc3a5406f81a2002a027c85f244d013635d934126be347a024c8d1145200743368c1100ee2e1a005c00b00de30e2009c9a7140a09dc2b6809280170f44468800b11c64c7c82d8d9f002630c432f86690cda007460a8c0500922dea005c09d176201bc61c804d17e60f7c00580131862382405084771792013c1c18b968143004c618866d16f619a4602801d013a2ec40378c39009a2fcc1c3800b1caa233c3dd8b97009e01dc5e48149014230ca0a4c09d176201345f9806f18720f7c005801318622f2422a84771cc101be04e806f176102764638148801702740058bb10293052435e415189ee087a0a4c013186230541e88dfc813b114c005c00b187201be0268bf3002630c464185cc809359c411b400b9876002c1a98c32801701345f98387002630c40058bc900de30dc427838311a22e5c334801d009229bc602406f809a32b45f9404d80260524619806f176230c404e804d0f761ee45cb8c0500ee35e45bd404d809a0fa204ec013013a01360a48c3302d20544611817d00de2ec4009804d186e24bc0c3870f032a43e45cb4195861e1f245274187925e0524619816900de2ec40098c31033e064c363818713de415c5bd4187829230cc0b48151184605f403780130836061c5ef404d8f6605440268c22830f0fcc0c3404d80de2ec44678377009a2f220bed269058905460b48149186601bc5d880131862187c32a8709001605420b4c149186601bc5d88013186201240be816907122e5c10e88cd1f5608c4568934b08e505a60a48169186505f60a48c33009201bc0a88bb082d32344024c0131862197c0248c1482bf0874661815984623eaa0a8ce7b179105260a48c150f42004c23e414986a6430a037c8c500de004c04ec01d08990246494809115fa0b12048c92924d60562037c6d10eba1c6c0378bc9043a1caa037cbc9012201bcb5893c7186e1e74118871b0a063492037cbc9165a01bc5bd4091965a2dec439856900df004c80b8c30809b004c6188ef3119e37e46bc8c05071230545bd83f1172d01260098c310cd200747bb8c04802f0074468400b8026005c61c800b09b600743584017802e002c26d8224802f002c26d801306de01245cb821d009a2fcc1c7840316f6057c48985b7002e3ac40e5404d887a249417a819d08a10126009838d07222fcc2338b7a8017002c61b884f1e961d9c61c83d10026378c468804f172d002e0058bf31e361bda005c01300162f7c0268bb118fa0bcc35e4017a7ca13fc3cd400b80265d0422384891d82218c427821f00162cc41b681951b221234479893c8017004c760974110c6087c005801d109e30dc2238ffd043a088c5cb95d90f82065473e83668027004c5f984170092005c03787a70f7e1bb4619404984e2157c04e4017802e2f2404e806f0092193c3338c23230a2dea024c6b11872024400b8bc9186e24b4009809d0be601bc5f991bb1eea234468688cf184630143248b7b0f3a1cac2ee87d10ea2141432b839d008206dc08a8168802f005c5d8801317e60df4468809d00262fcc32786670cc6308c5bd87211809005e0098bf306fa30dc04e804918721de40098bf3009a2f7c1be88d10bba24b404e806f0c92193c3338f2f0e92308c5bd81bd036e23ec6e586410a7e005c963404980262fcc0268bdf06fa30dc04e806f159606943278663184630140a884210092075476f8c330b8e3a3204ec09d180a1ee43a190c31829027604e8c33182a052461b87a711860fa20a4c06f182a05f461c83d107c2027660a806f1eee308c04e82ad02fa30e41e881491e322dec0f0c39d09810526156806f182a05f461c83d1227d02760098bf3179202743e38148813b02740098bf302922f2204ecc1500de17740be8c39013a30ec493884f1152084415d88b08293))) (q (q (ReplayFast.packedGroup 6 0x5600a800a8043249c3a74015801235640268143002a034414680210fee3edc04a8cd10ac21d94a288458804300246ac804d002a034414680210d26013c3fa402180123564026814306823594030801501a2235c0108321027a0174ada87e5043e1a5c84782ed057e3d447758413118e0512030c04d01de00246ac81430682359400a80d1027a22e445a977900ba1fe43f28697276a16ec12a8f5119e20f3c16081e500ce32bc466858f1492192405389c10c3a231c056833d25e10176abc922f00ce087c969908e809f00246ac804d02860d0400a80d101de40ecac788d71ea20afc010804f1ca60dec5ff822305020e342974015801200540ae805d00c2233202ec009002a057462c8021119a233c7b68144802b235c0048d59009a04f4077866b208e5de400d8b4901f2158c0a188cd119e01741b78065050a5b4c2dd8179002a3f3caf9975106d64bc41bb9678814f00240a2873d11ae029a030c0091ab201340a1805d2da60d042b1869701de235c19080210d663084331864f182230bc8be8ec5292d01762b180091ab201340a1813d00ce017434b96f32176074c2c88cdd18be12e41a0850107a901760048d59009a04f403386490ac6006c0a186910cd6163c841801505165d443fb805302f23f3c170805d11ae029c60f88c70c3a0f14b528201221645841d2826680bb158c033866b0b1e420c00a828b0fee05e40048c59028a00844638db0809b0174004804d021e235c2b1869f02ba34b436b8d59116e22d41e683c723324d8414584b5207655940a28e0b09721fb41908c2f09c220a44238f4918990176004804d021e235c2b1869f02ba34b40bc8af90a2501360048d590242013496383c707962d1414285b32aca4d04030821f1a9a317c02e80d480c3067c0cd86a1248602aa02ec0091ab201341e582850b665594105934111ae308432f815d1199013602688d700ba002402688d700c20084adb4061801204846ac83ed24fa0fdc2ad840f19ba1da2026c121001235640268bfd00c20e3c1c3837d170a2eec5e98103024a2ce2030c009009a04846ac806107ea49f41fb855b081e1da40b688d0809b04840048d5907de4d7c2ad8cff0ed205b40264061824200246ac80610302040c09280ab02de132cb5283bd088a0d32092c0091ab2048408181812cfe00dc0788b85043e30b4ae1865b01a9040e67f95b30ac25142030cbfd12c22eec1e78121001235646dd8bd30272040c207809500c205cc413910b1d0a04940ee8fe30f4225dc625412580123564ad994cb19dd040e08180ab01a63a344e28edf137627945aa846b08da2344467823b03461924083879d17422e1497a83ab185a450c8d386590d661df460797790c3a00cc8e495e8820700246ac88b9119e0ce44dc89bb1962278c1aa93e908d611b4468820501a608d40d181030c922e845c28127024a096472980aa827305bc26596a5077a1fba090c0091ab204842ad85610fd61f941e683cb296249f410f813911910176004805c82431a840048d59024216ec47787692aca4d040bc83cd078e0a2c705801d023a02ac0ea88d70042290c5ff88d1017a064e1c78b8682430a141e582c10fe9043e0048d590ac634b434f810f02da0484b69416daaca4d04621865f183d04862dd82851cba0b041e491f305da0052077c0091ab204f434980ef21162752077c0091ab203bc06886930286048400a82ed196a164481d934c824300246ac80ef01a2050c1a0977918aa20a4349813d116a216c2dc8c4b00a62bc425d858d00ce397415d82bf0ff21dbc51f8d6d1a1229943c088cf10f608141b7823304ce2e82077c693001235640a1813d18b222d41468cff0fea20a41a087f90b2240ec62a8067269a5de415f961d198a08146bf971f0b5e312c0298d97149a3b6c6b68a670ede233443c84bb0c9214542a08c0e81ab043c0048d5901aa03443498cfe81ab00246ac810f0242018c0b986b902e21afc963934d168a310c0ed80ef043e03545fe967f1cca2e12090c0091ab204841468d2082430024087804d17fa04842b08d4d0d421bac6218e65170a05b4055967f044d05b605f81d4824300246ac821f05163334963410f801235642b1810f02da30b42b1801b0d4600246ac8c59116e22d40268d2d17fa1b5c0d28139033e1bbc0c9819d183e310c73283c7170a40ec25a87ed097220a42708dc72376345c056836f071a2f4c0918ba10242010458841a59a5a006c0048d59034a5b4c57c9565042203fa0d2c8852aca4864198828505820bb41e4416d8ac6006c0048d5902da013469686ff1c160a2c0c08cb50fee40ec02783c882db158c0048d59021f04f40a184cd288d03e60048d5901a204f433590472ef223340048d59027a034433590471692158c0a180a7183e03e46168461145a469c32c88c72b6a4864607910b051629dc10c8041073a1fdc08781a881f3158caf0863d18862bc433484d1181d029e0048c590be6197c8a195e10e3101360048d59014e03e402680ee81f3570c34f87651cd503be60f80091ab206940778765086210d42b08d4d02da2f4c07c86a1185a315437591bb18860ddc7798bbb0062303a077c0091ab2328c1e6957b17760a2c2c191c30d422e14705967f185a03bc5e941a5801235642b18d2d042206743b282290029029e0048d59034a013411280091ab2) (ReplayFast.packedGroup 6 0xec45c443e986de47dc06643e786560e2c83e800317090d8e3e38bd684a3088c5eb41f3923e13e402085dd16520c2c12882bf03e622b405f835115310ba60ea821e82f32cb41748a6280a72ea40008c6507162dcc0298bf1028b0d9c8c2405380023194859817917ee2ea41c58b7300a6187c0a28bed0f9a010448f86830bba4a4c278907916e617743e6861f05f60cb600f8daa837b06f41ad874a85f71a0c161834f20e505160bc951480a72ea41c58b7321663194000805302c22fc2029c17917ee014c5f6968317f5014e5d4838b16e642cc632817900020dbc0a2805305f606bc5f842fb8d060104292821f065a12ec5fb8bfb0f4e0d8c1b582fa86c702841a6928d25322fe2196c61f0ba2150c27885b120f20bee5fb861f17f61e9c466801f03530d3c07d414598ca00045d4838b16e61a0c1b790b3008214940bc8bf717f6138491a8bf106c60cb40a285430ba2087c0d482fa865b188c63a414582f22fdc1b1875509762ea45fd81451ef628fc6728a89118600545fe8971065a239a0a2cbfb100e230c0a2436382f22fdc632800117520e2c5b984e1246a2fec3d395ce85f72ffc4618cda80fb01f417d406d91be01b202ec09500b90d861b0836280171a7c00543e18d36002a1ead339001504ee09d800a87a3157400543cd8d86002a09bc13700150f06348800a827b04f400541438286002a1dec55700150ee6360800a86f71bfc00543798dde002a1b5c6eb00150d9e374800a86b71ae400543558d6e002a1a9c6b500150d3e359800a869b158400543398df6002a19ac55300150cc62b1800a863b156c00542f591c6005482042f391c6005472a42e18036140444540db8b120cd2008c3a30021032e34080da80d712340354025804a032a162c8e31351021e04390dc85871a0416142b18f8e0d6a156c39912fd0a9e0318dbc817702ec62f42a5870e0ee20a5c3971bb902360a5808c85030e5c26b42778f9a0d3a138c93119d503863e580e084b30e7c290425788724baa0abc68102ad09563e3859e84771f2c20f42379252131211ac6730b4108ce1c9969c845340ec6b742278bf636b2112c9310549084633e88a284170e7c2b840358cfa00d201dc67f0075080633c83e683bf1f343e841db886644520eac6771b9501ee146807a83a735ac1e041a998ca42cc10c836f2701014e63290b317520e2c5b98219008205e41b7836505be014c13641a58c02268a0bccba907162dcc00090b318ca0dbc004817917d9002602086830a4a00220bcc36f18ca42cc5d4838b16e6346c1b78c6521662ea41c58b73097e2fc406191a517f5030e54c9254801308740208178800342cc632836f00020e1c1c58bf516e6030c5fb800917f604647798bec823301043e58118801331948598001070e030c5fb838b16e649545018a9900122fc209cd33b056204e2061c001070e2fd40618a8f17d905ce35180fb8d2e002a06cc6990015014e029800a818700041c3838b16e631948598e05032900068598c6506de2ea45d9838f16da05cc00e8baf01b2030c07d8bab008205e4000899882f31f2c69f81192dc21c320b9d0b318ca2ea41c78b6d00564cea0b6ce0b001503ee5148bb281b342cc632821d133250cc8598c65043a26645d4838f16da187c00e800180025912061c0c308d22662061cc65070e0e3c5b680e721660dbc69f404b8d42002a004d0b318ca0dbc1c3838b16e6039c0048d3f17ed002630f81948003319485987cd0fa201044cc836f0002002402585250bba57a44968b350b7216dc454903f0e92204471e404b98ca42cc4cc8e0502e500263248daa80032ea40a280a12b6e0004341867b0d022ecc06c8bae800300040258009001500060008c6521661f343e88999045a030a06cc45f1759012e00080a12b6e2ea40a290b300821f34632836f00962ecc7028baf0c1a117c7538bad105251cc005404b8002319485987cd0fa201041b785250bba57a406c8b35207e16dcace800a8013002463290b30f9a1f44020836f01f6012c36b90e1019214942ee95e9166a152c27885b12a3a52e426e40fb80022664859822d18ca030e0618e0501f636aa08cc21d12320adc8fa8fac8187036463290b317520e3c5b68161175e26641b78a9515262a6c7bc8d4112b63c945d580410d06149459a80a10ba22ea41c78b6d0d0642cc0208c65000205845d7814506de56dc0b690a50232152425d84f10b62030c67f967f025202b405f8bad0bce193c30340c397522e9caa695f1083a030c35187f90e921d2c49b81a3115a0bc423740d998ca42cc5d4838f16da05845d7899906de02847928bab00821a0c0b6852501b22cd20b6c7cd25e105868c28e97043204e2000c00b176e05144cc800902c256dc5dc84e3000105865d4838f16da26648598c6506de05b45d7817328662ebc02980412bd2177434192930a4a1bac2d885b9207e559434c874b02c2178c5558bac82e72c546d5416d9e2238145d98a8f175505165dd838717f904e6075839d06d1049646f890682431ccc588410f8756333a027c3ab009d040e46788d10f42363c85f40f99b562344321838116fd03be13483a5008903562558439124503465148bc2817723d4702873280b7016c3c840a78f9a2c92030c7cd00821a0c9494015802a33dc00494aa80bb10bc3f7404f817602aa026c57714c1)) (q (ReplayFast.packedGroup 6 0x54c41948a811a3a2a2479a8bd3002a42c403482210b7e1784812857f0b163d02110c3290382574c56087531d2e124423d821b24f208849e2847f017e4dba034d0b118ca40ec7318309056601a4397863f0f121fba034c08918ca03340e084712a62097c4cd83e8807b0f3c044966d0f7231940348bcd007a18cc1388bd32cf2201c13687a90282384c51489490b862f2a138c0892cda1a7433184f8807b01a45e68755011259b43dc80cd18ca1174858836f10e60c3c138915d09c6349c20285bf0bb6409c3288bcb105200f433488c32cd6132428e89ff13fa35b46848d071ffe1e02138d0b118ca0c3c044966d0f722e94066836f002a2f4c23c8bcb054a0704499851f082a0c543b29531177e09c40018a93119a241c32495de88f30224547966c80d303348588c6506de01a40e081b50376124c23c848f1796136c54c898b204e35ac3cc406980d214a62948bca8a673bcc31945298112149e514966c80d342c4632836f00d20c0c10d826703ca2a44294840307d2149c319452981020214b8e452798ca42c41e780892cda1ee4498847b002a2f4c9098807105234a47dd8515119901a6044966d0f7203346328069126618cc70988cd1e6625243248509978a0b6e74b8329059d01a6034803d011259b43dc8ba5019a42c4632836f0a12100c187851f082a1d9410f8bbf0df2067ca9882db04e21d3c72885bf0bb659ac69384c917a6147400189fe84e30f3c351827120762f4cb8088aa85b70dbc324866318ce104416d86191789142604480cd18ca14243248c67138e338c9d7426d802a3f4c5e94069a16231941b787c300d601a4178830f091e09b226dc6330112136a136c633011259b413685219de62f2a136cc65079e18cc136808914621044284c0890a0b383cb36434782560d1c3a644118c92319c74b874c84db0224b3687b9002a2f4c40388e715123cd470988cd145222044a48649179616fc74b8750811302242088bcc811309b431980cd011202843bb8bcb2cf23b8c27c44ff9bf259aa27cc8c3178913c64618ee32cd5139e719850889a3007463a4411819a02248588077003a09b43c543bf869a1fb2136cc6521620334175836f01121f341fc8041061e09bc0ee826d077e1942175c3f90f9a0c3c175849910a203821dfc0410f9a40fc2e980e10c8509b65e580410c92007432f8bc507c605aa115c003177d05263e6830f010a174c2738498811342c40208c6506de070434184f104da04b40a485d700e202245ea892b07d2127c184816f26be1042044c26d0ba213c40a490b1008231943418e2503820dbc044807701d22f3410f830309f1022647f808909e242c4632836f029209b42eb807104562c64b3c422ba1620104341836f18ca07044a484f104da175c0968529056e019c06383bf2cd502268588c6506de13c40a4826d0bae01c42e880410d06389427f821f01d202242898db504550226858804118ca1a0c712826d0ba20dbc27881490bae01c427f821f01d214143e582170a8e022426882b50df914168588c6504da0dbc27881490bae01c4b3c44ff843659e2136c0cd09e205248588c650d0607041b785052a6213fc29083030436128c1368bcc8a4301043418e25038214840ce8e97253514863418041038204b400c8751126259e4289c6830382010403b821709ea022494d44ff8d0601040e08e2509fe2f343e58077056e4a6c25a82888a0b033463283f711064c6a27fc683038213e418495a709fb24c4405875289f3128c136c9312b4d0526341836f2162010463281c1025a38940cd929b00ee2f3427c826d1a1e150c00c95310de23a5cad38d7f060624c4a06814884db42c4632836f0bae174410f8315060654c46bf814984da09946e895a71262052200cc68300820abc2a181710c2e006471b44f9a1620104341836f18ca0704712819b253601dc5e684f70c7a087c6bf8315060654c413685292b4e24c43a844f1819a42c463284032d5e247c14f83f889c724bc1879261103635ac69385ca89b73bccb3644d786560e240bd44cd919a31cc6df8b7f071631d45c144cb8eca0f1a244c5fd14210eb61aa80fa86db57fc244436580de0f8216ed185090a4e6c3a64113925a17749dd82dd03ce22bc175811285bb24b42ee93bb060a0b74089c5dd125a23141b68365075a044c66944c586f22a1225fc6d701f50c4610f8a9922cd0ae604285d510a222bc45482b90f920c4225bc501097112d61a9835b00cd12362a485b925251226006821e890706e454c448186f211f61b5821e88eb17545054473866a03ea237c14306f20f82235c5d506d61d3a234c43d043d119e1b3874c88ab192494793ce88a7456c2ed958088a312dc4bc416586ce03ec1f081650c5e35dc32384b7097a140c2b3442f832e0362120c04b07c2160c12042e185c210bc71d40ef861e03bc566444d827a019a223c3cd088d112603780aa878b10c41e29359231a12748029730888f0ee403341698c92438462f408d810205a404643c1925e23141f98439243a0f1c1e683b91522050c1e08067114a5794186821f00de127425084fd038a044c323443f82da2b9221ec143078d10e64979440885f05b442992de882f4e846c287c9043a325c079844b2e664f140784413925e262a207c0fb2b0e002a201c0cd157a42c21fbd0b1125610fc18183e887eb) (q (ReplayFast.packedGroup 6 0x2eec0668c6503820bac31988cd0c92005440388e71f762a042df8d1d1a8e1d2a175c0c9044300841bb88cd18ca08840eed0b118ca0c3c0108377019a08b45d9800f0cd259b43e683f902ae21ac1f186dd0932077404083ab017e51a2169c2eb01150326858802106ee05040668c6506de59ac064863305a62eec799966d076a37e44668e77176619244a481c1154e4154273817100c60bda1dac02106ee3b3a18ac93106aa23f2169c8e3019208ae06690b100420ddc319966b1e6659b41158baf1d9e39da115c0a1035701dc978414f8c66477cb3540c9acd642c4010837701422ef40a080cd01fa319422e836f061e03243888bb30cbe05bc00a8bbb0d4e23a45408a8b1a3a28ec46691110f3a053c5d381ab09363d5c0d187290b7e22b41758a99045506ae858802106ee02845de8c65061e050406684150eca10d47308149105259b44568a8f0b564b420a7c8e91502347481e8a8b1476273c212831f1c9a3c1c1da882905a622b42bc85bf131e1ca40a781aa82df00ac08040c9acd600841bb8c65062a2ecc32f80c91776349c7508c65125e42c41878da90a4d0326b35802106ee0c545d9865f216202845de8c65061e0504066836f11ae1a9c4748a811516347451d88cd0f3a0fdc0648a292cda21ac175849901160214249816e87ef240cb248722862b00841bb82e598ca088601584028283033401090b118ca0dbc0a0830f057e097cb3683770f720fdc5d9840312661c4418a82e504410fde8588c65019a05041b7830f057e149a172d03b038224cc33f851901c61d4c033882526be067c44380c70142116c30e82e52ec10fa678f816d07bb271c3ef864084bf0c3c6b5892f04bd0afe02087cd0ca20afc13743478de2326a199c50302da18fa02ac1c1126232a402a85cb11ee39041818e97068d0a860e082a1103d0b1e29a856c839f1d5441790c6830735b46a083dc8283008463290b106de0ddc31980a1030605049788077039e0a8e00e8eea839f01dc02081c10d062a9c94d8f17033a073c81d93212b1d073e3e5874d0e9601ac2eb9321104d05060c1802106ee3b3c85880a10c6631941998141227233ec89e81cf1766070434182a192620c54411858b09f9073e28590b100420ddc0508bbd0ff21c541f483af00263ad4064807709e22ed2009ca9515262a5c7b88a591e6a3a446578df9136233f443d887905460a8416381cf0b82004c4f543e9974e10948788cc72e322a542e08f711d2237e433a4333830642c401083771d9e31941b78ca9102e055cb3583e91f69060e01083770c6659b40c182a79de62eca0c1c333216218cc63281c112620c540c182a687d300ac03842a7901624c427e82a70b16019a199c63303060dbc63290b10c6600841bb80a1177a2eec767966d002a3bcc5d981c106660fdc97883e91206241465086d7082a2e9c3a5858b104e4d7c99043e980420ddc63290b10ff259b400a8bbb1de62ecc1b78a93152e350479a8e131e6621e44a4966b0b7e0fa21fbc7f90d4640ecac796ed082a4c82199cc6500420ddc85886331d9e0284b36801517763bcc5d981c125e2207c1b788291c263bac79989490c9259ac194833307d22a0468e834f01422ef4560874b043e1b5c4838f13082a49c45d343e9865207040508bbd0ff23df447386a3079e2b0410f83b7860600ac24d42a5854a18ca0b7c67b00820edc1eb812d043e139c0b7859687af03a41dbc67b1a010cce2c585e0862b0c2416096d485670d3407d42a59e6659b212fc4070b9508aeb368a8f1769076602d8aed096a03ea0c2c34d02ef0dac07d40898e9617842d480930fe501a633c86e080430224b3680cd216231941b7802100d218cc0508529038205dc20a849f093624c418196791de21924331850918cd05de0668c650a52070401080892cda1ee4858817712625b541848303101610444664177819a319429481c100d218cc050953100420224b3687b9174a0dbc00a8bd32cf2201c0bb88cd120e5be43318c67152a2a5c19983d7178a3dc479a8775177e0ca428a876522fe22020bbc0690c662f4c40380a12cf214a438a8021011259b43dc8ba5019a2ad463286d702ee2a4c6a08e13119a3ccc0ec89490c922f141d4863f0652050432085010eca3d441d541778dae01a43198bd3100e0284b3c85292a6200840668ba518ca48040a0822b02ee1b940c28949258a19e47738bbf0c7e19041d585030eca3d42115c0690c660284a988015011259b42948715120a20dc3dc8e130eb101a6044966d019a0dbc0108c6521620c3c3888a29179500f618e80fa80430224b3687b9174a03348588c65079e00f40348bd1061e1f245e6825f17960a940e08933082a0084a98826d002a2f4c11586a301b623a4730935f1502210c9618bbf1a3a273c0928e13076e09c60c28758845724cc0e08ba504561b5c733826084571054466890708222a4c219822a84db24cc693840707e635ac51885db29b24eec65285548043033463281c107ee220c18a85d50882008212fc479179901a6044966d0a420224b3687b900d20224b3688c304433cc4b35406998ca00f404488730f9e03340e083cf2cda1ee45e9826d150e2a247b88f351c2623344a4864908e254c403481412b2220b428a902480d321cc0448c652cda1ee41e7826d1c2625244668649019a07047998bc508e2) (ReplayFast.packedGroup 6 0x35da208c4110806233c33b879d18c213ec3264479863a164a201c4111186231420187b31305100e20188cf08f24c2c1c6838f2bc6123c73b8bc702322de2247c47102322dda23fcb0528f111ee3ab8cae8807100c5f88c2b184e332c5d7440398c239dc201447997f6007c7754471a0be11a69858bc4882310445f688c30ebd11061bc821e885f087c0a183e088231044461842f0882230c34a8b111e664c2c70c93cf172205845e1444191861044217869529f110f6462800e885f10bc5e2843d162238649e78161172510f660080d71de1032e65480ca885f1a549854411918631ba026c04d1089101661087fd18210eb61b383ac88072eb41c388ce8317062c37343ef860a3e4a1bacbe706ea313a1ebc70b17e10f263dc8c06877f2fd46e68bca87770c7402e800a84d30864134439d80a60e3c8754119873a04621dbcc7d17722e0c1778dbe876b233c70994e6834311140d04387870e014a1b0cc57083a2f9a1aed69f18ad0be600590f507c10bae5fa8e1917310b9e5fa930b179505de1e8817685cb36ac626426583ea099216fcfad1a7e1f2c1b042db97fe0e345d140f7842a03da132c2151ce60da4132819b05be115a068c0d11c1e2fb2153c4ad06fa20aa068c37d01a22f2a0b1c1630c390a960e0867f0a310a2603f8c8d1c6909c611180f6821f13ec33b88530f8e177468582fd211a15240878042825f0d4c25a915b061a205409784a484cf099413387cd008909b618e87f484d75c6c43682e723d505061f68140844306d418788b314d608844f7426392421fb2125c3310fd908ae21a8f56844316240eec19f085d076e1368abc82df06d41eb406b8d02055c03b87cb008207040358aa6829324c41388a3119aa175c69341418032482c42d876508d104fe33c82ce819b19e474b80692d9500861bc80fa8033482c04a87ed069a0cc418e8765043e4d7c09f400f80420ddc00c966d001e2ecc0a4853281932a643c8409390b60efa007c0192cda00841bb800f174e088406483cf21620334632836f038205fc31981412cd619fc0b7849b0606024c16d894881270dbc63290b1019a03241e7817f028259ac0e0802106ee08840078ba7003259b4319816f2642398c24d8303087a087c30f867f0106024c94d826304961e548d585b701f505be3b28329029f46945d7414180320a92065c0cb0fd900660108377001e2e9c858822101920f3c0668c6506de01043e5807702822ecc0e08683154e41540b7929b2836127c0ce83c9152209ac28980190e7e0f820a0c02106ee0334858822100ee2ebc32a8c65028203843c5400f8292003c0a7822a82df010403b86831e2e4a6a0a4c22118ca00840668377216203241e7830f02821f240a4889700563d5a0a4c851207222b2070c0e101060522007d0b104420334632800f03b603241e7836f019a3194858830f0e220774282400f80420c7c1bb80a1177a10940a78bbb002a08840a080cd001e2ecc1448fe71e2620a489c86d7054e05bc4e9834f07c20eec3f742a78cfe0ca431f86410a0203a4a8583aa851303340108377001e2ecc33f8c65038203248588221079e0dbc54a816f06520edc167416f9dbe03340108377001e2ecc33f8c65038218cc18f90b101422ef4212822106de2ebc8d2966d00822a9c94d80d3033a0d7410282f8801f18cc858802106ee0884066822d0e2a3bccb3680771d9e003c466414f98ca42c406483cf00420ddc1b7814f02de2ee20a7c8c310e600841bb8c65216203340a080c9079e09c40a78bb284e324c4b6a88fd0612202a110c0c9079e42c40108377014205040668c6506de2ed4110863318e64bc4138966b1dd63b8c7998e770c922eccb368949038224c4553905511fa05c4273427180420ddc050822111864bc2110c02106ee2ed43d090b100420ddc06483cf06de0334632830f0e222ecc11084fe83571fb4b9180cb863a019a064c02106ee02845de80c903560a24065827122760774466427180420ddc0658bb3216203341448271205659b2138c0770395032e13881ab10520324858802106ee02845de8141019a31941b781c10cfe4c6489d82a70082055c553807700d74a6c0ce819b0422019c065806b26410a9e858802106ee02845de8c65028206ac41482712632032489c913b019a19fc144966d1c2625241949759059d09c60108377216209c43e6966d14522ecc010837705ca09c614481ab019200841bb90b101422ef40a080cd0c6644e489d88370f9659b415387150cfe230c00a8bbb100e239c5408d1d139e384c4a48329059e482c5d384251e0e09c478942cf9d2e0b3a0d5c1ab05130324465802106ee03348588c651d9e1ee46d5966d176a076e020868104aa038202ec143068201720d5c0c9216200841bb80a1019a08b446188cd05d6076c5d9800f0cd206acb3641db85d618cc06488c3216200841bb80a1177623343248015019a31941b781c1076a076cb368041154e4bc440380771f764a6c2df828883b70dbc63290b100420ddc06488c3177603340e083b505d618cc4668649002a384c4a483ef03b63a5a1dac0a1177a398c18483b487df033463281c10e9616fcbbd43b58d46398c7268e61174e10541f7849a83b7033463281c100420ddc0508bbd0192230c5dd836f076a1a8c7318e4d03b62e9a1dac0c900420ddc0508bbd1186))))) (q (q (q (ReplayFast.packedGroup 6 0x3a5a221d65d02f501c6010839912621d343a985d70b5a08c4038433b86763184221433b86762c14221c8c5001e233a201d5590526193ca8941c380420fcc0e0893106aa0c542d38cd5104617443b281c2867700ac201833b088504d601089310eca3f9490e880b0269110e01088c30c92035caa1804102920e9402a44038056230c15bc2b70c920dd6010893106aa0eb41b384910e9215fc22842b78c92008406b82b72a8503d60ad8c1d01ea198c03b8c0c826b04d4345433b80420d541d6836706760c748be85e11a4e1e3a015c9a506ea00ac4668b0508321a521bac37513490ff660d899524010dd601588c5001e0d9c8be83fc86770d540c2402b8056269215bc2a1029102be00788d2805713e446288d1056e0dbc1aa802112620bdc19d80af09ae05ec015965d1c6a57fc6a542b789f223441aa88c511863bac010893106de35f460e948b1772313c1ba84d707161d5c51f8a17043a2e0c15b8695181a132466b42b7804224c43e585a70082052415b8822815f0e6410e93c31f56095c05782310fce0aca0aec15d11a50bde17b8020826b00841f9843511fa0f1c09a8ca885ef0de418b83e105ee04dc65443fd8d2a234a010c0a100410fee3d08bf6859b0ef41be82cc8773204402e83fb07720eea1fdc18126ba0f1c1e58445050a087c033834d079a02721decbc50cbe2f2a139c41b1b3509a660d865f187d080e5fa8bf12c862fda029c4e90da617f4139883b14123a2a010c0211186014c1018bef08062fd2101c0530042230c10181650cbe09a215ccc3f1a3230f2101cc190f42233c985838d178a080c6d5405380a600845fa88c307f9014e01083bd05720ef401088c3083a2f140298e651c322ddc5018b9280a7230c010841d178a014c00e8a291c32234460083fb172510761be8e65145238644688b7718022e4c03b8c5e877b230c01080530886305c20e80211186305c0298c251c3231e473b8b9906de0ef41e44443982e2f2c1be8d0d18f24c2c5be886b0791059661e87a117ea36ac70c8164883b343470c8b7d14062e62201d63b17ed0ff615c8bee87f70dbc1dec21d06c50c5e1dc803c8623236406583cd07fa04f41f092c702d90b9e1b782de8573231415c42dd9aa62b1a15cc0011bf9014e02980211186318446682b9059b2fbc32f8bf48573318446788cd071a05946fc84ef040702ec5c9416585ce02ec5cc4113983630745f7847120be2f6c20e8941172602ec466405380a6008446188c508fe044c47a80770e65044e00088d080a7008400e88d1118a0002010c403095a00840b2864900a6193c3318203118a204449688c306aa23f40898387091a0d9c16e4113a622044c5d742038806008446284ad125a2a7c10187c7175643e45c8416582ca09a64628c9883cf0b342d14165880612b401088c5125a2a7c10190b32471014e46288c3175a0e1c7e388c3118a2eb454f90fa804300844618c2117fe12b42018165189a079c324864f0cc630bc608805310ea2fac46295b7177a14545d1865d0bea1e7a0f3c02102ca313446295b71d11059601088c3184212b420187a521260b6c469864f0cc630bc3098c10822b309c5bf81df035d044e18b88cf070e04545d54053890a24b42ee81d5043e110c0298753022635ac47c8fd680a7202c47d9444804300842568403125a230c462835500a60d9c1d683e11482461425e839d279e0114a14864708d61d3c079821f0bb6159c00d81e702ca23f4b7b8899114209a49a888d283cf0d54496847d157d014e46280211186079c5fb8053003e3a220f3c1e708062314010887311860ae418b8c992a86035c327891f18522f7461384e1083a0b263d08ea8857321d45ed8bad16b610740aa969083cf0d5420188c5004212b449688c308fa23f49ae82b903ce1f4c29642b986aa24b423e88fd26ba176c27f850906d6044c10f41e78bb6079c06b89ed0919079e3e681e70a1222a4182836b10e100862568403057224b44628355059200841b383ad230a0f8422894290c8e11ac0798310804324b415c88c506aa0b24461802121660ef45c7801f24a50ef6462892d05720d541648021216621d41de83fb21f246f21fdcbaf17121eec73b402186aa1f2410e92550f2e2a642288020877b231443988c317b62eb420e815521f25a4453e8b92870b0dbc1ce90b31a7e039c06142b9918a24b4461835509fe2a6492a847d11fa0fec9ae82b92d7a176c296961706220e143c6923f214e0ef42c9447d89fe0d546b588f9027a4b1c23e83e0895b100c25685130806231425688c3001e13f228ac8c31842100c4968f751d12304432486670bba1f345c3891f008213cc008854b09ba38dc16444098eae1d8ca568be4859310241644513925a0d541b383ad07c2290425e84910c8e19e477744fd91a2233c324879d10b238fc9e797771e3e0b3a246c8d1052a233c324954301ae1e742ee8041091a22a2256c8c3118a003c27e84ad1b6d14263a4874f2d560f8227ec4fd08061f1c2ee892d06aa29e4291821f06f2597c3a78505a8520f8227fc35508dd12b646787a1095913f646180d709f32314278c00f11a1139e1be8bd482730df43dc8bc2822b0e740759185022a04e226dc67709f61242256d1bb184d10462b380d88807104420184ad118a05861ce8161216512b621e841089230d9c31f448f86ce) (ReplayFast.packedGroup 6 0x21e048801300ea0284043950c8123004c050807507725432045ca790f8e13ecb8582e11d5e0dec1ea8240810f008449783f308622a8417f813d02860e6c6b581c508721284186844680eb021c04888c514e6022c0078013004201d41128091010e028406580df18222ef4461865918421c0405a408b802601d446181d080eb02440438a73011602440108013061e24bc04380a1118a45245ea88c3001e2ef46108701015e02d428b82a31bd201d462640b598a61d5c5ea83190026008443a8661016a3a247ba8b87189a304412f80e0815f0284043914902b9022e00981db015e024404380a1118a20148a48beb11862ef43aa87a118421c040458c5310ea040404b8c11147e341c19b830081bf00841f9847d0629024600988ff01be0b4c0488021044a0c3c4978087118a0d54461800f0d12090c3e48f1f0a36087c150c37905410246010892f0121090e06b824280eb214453c8074854700841f982a30eca40d410f42df801e005a169c087003a037c27c42b7a3763062065c02110220d5418a908105ee101c1a080ca8487125446940df8026230c06f81d1804224bc187839904420894043835504ae087c2ea836b2c21037e00980df03a1076e9df802083a3021c00e88ff00424efca4381018042095c1cc830f125e1f346d48df31a4e097c08084a504623f745278e2d0095037e009808b80420e64187892f01160d0421d92b30945022e15b881100420c3c49788af011616748f040af80420e641f98431020102460e081db0ac9021e46288c305be0084009892f010e097c04881d1061e02bc07584ab02da191c7cb933b198a087c2d59500815f125439980ae812305441694087802602440e882df010e037c121881d00420c3c3e6892f1b52349c22382fd001e040a17ec39904ae12940b68fdd07c1090e010830f0f9a24bc6d48d27011637cc47e899305da090a06fc021061e1f344978da91a4e20440459261068238bc1b98e30810f0b7c34688f503a2004c0438495015e0084497839901be15ac0b686410c7e12f407d804b079a18ba043c2df0d1a074400982fd02da190431f808701e612f41a091e085fb2044010884d196a16744ee40918122008216fc2df0026008411281d1061e24bc17e839908e208841aa83ad07c212f4323825705fe18bc23a821e85ff00841f983c485fb0744289801285bf004c0e88513056f0084408830f125e0e6412b82210682087c2ea9500844306e421d84a283a3230c15b80130f920084187892f03a201dc27d8da91a4e088454c88b105fa3ab2110ce2f06e62b920e8c02100261f2415b892f03a2097c27184130b3a088454c41d18042004c0e8830f0f92094c34687c91e3e1ed40b6850115ca3bbc12042b780261f2478f8e3f1d2e0a8410f42a380420fcc3b284a0854300840dc835507c2155409b8d6a84a70e6450180451c910746010892f108e20444c540138142004a015c67d0a95004e009802b188a074462b415f85421f2c27d837b04a502a6118836c802723140098bb901522e7c26b8de28153008400982b705460e6c054802b02be0b7c00e89a518563104538801d189e1d5c46e8bb9005208745f382ff183a2554a45919f0f3a15cc27088e085ff26743e581c685bf31045018c6112ba28a41f88c0c82bf004c01082b7054600ac620815f003a26941cd82df1621057e01088c302be360a151c8c500562d44009c8c5002505be1188dec80f72c144664013854601ec17f82b7005600843d9801311be106c19d8cc903963bac324865f0cd20cfc60483f11831004e3d982ff056e00ac010801302de2e9c26b8c7c80271ecc151807b056e0bfc015833b19923b3418b887517ca1fec7798bd90026240c36b91552b710c5e3d982ff056e00ac18b433b9406072a151c07b05fe0adc0158719224e2ecc87c8b990546280c61e833f0c922d6218bc02102df462c0e5407b85fe0adc0158021118601ec20d8eeb18be1ccc0a8c0eb067605bc255815080f7230c15b87b3062e01ec6fc8bda867719ec643431785fe0adc01580210e3201ec5f0841b11863bac3248c5f02be30f4877833e80f701ec01042ff8056230c47a8eea81bf00841cc83f308622a847ee921d01be4c84739829080f710c45508fe5243a0a2c03d8143027a087c65480670fda16ec18b42b7918a0ada167c0ad04150ade01582b71882003c4618dfd18390ade21e8c7c829305b40a4402f8bce347481e802e8567233477588d115d237ea150cab720e200cc777930303870cc40254149856610ba09acbdb1ce22f6205bd5b91549021e31f8641097a3bbc0254071970619b462040558f96021a015c071005600844618c210cce193c5c38c2f0b0e01c401588c31842193c61780210cce2e1c3318c1103821924498805503aa0b3c05b8a31101623dc17f94b1094102de01081c11262119a02ac071005619244618c210cce2e1c3318c1100aa2e8c3278c2f004204c45de8bd50632315c62987fb23f2070c43a405580420e94020814900aa0a82038c33b0056008415b88c5118601c42018587279e075409a8293016e5562038c0211186192412b847f0382161c06b814911ee01c223fc6492a8611fc9e742b78056192419d88c3056e0dd4201447f890a0ba205bc667016e2db2201c02b004224c4aa1839b118a35f420142b7856e00aa238c02104ae)) (q (ReplayFast.packedGroup 6 0x278c46788d10f3a125432485dd069e02c41b3874b03464f340b4960c81630d3c2ee864917ee093c053836b05f61d2cb0681a32799027600a802b176a2fdc1ef8ad30e2a032c2f98d4100063a4c2548fe923f62f8c62387f9101a1a8c322846f029a0d040d5409ba95211942ed900c812f17744758eb7022d025604a89330056032c1a7836724e6125446740959ae2012401588cf11a212540ed824e80d719c42484059802600ac6b88c4a80ab0d3c36b9272809b5abc03f82891cc608c440a830d26a501260158294807719f43e385dd048206f473182c1057622c454c81b906e100ae0508c7d005500ce5ee8029178d00ae0158033188a01240158e38806700ac019876d182100ce065802b18ae136c617803300763c645c3403381960d3c0158c5701c22e8c120838317fd00ae01580cb00b200cc1218c4100aa380c61540338486032c1a7806b17f600ac070877709b630ac04a87d7009a11bc019404d8026005462a8be706c2000c0aa8f2d1aba278c38381e700990256009801518563154070806b17f60f7c01594e911a22a1c54082ef1dbe347408c8a450c4e121a02cc013005601ac05f80591272032c04a87c9002e23443249009138e0f74281816d10a60fba04ac2d1002d01663e480cb01c20d3c02c846f1532030c0588097012a041c823805b0139025e065823d11a2192404d83670652025a04dc01518ce56a418c80fd02120f7c64e8f0b15762a1c540809b1dbe347400a84211b9a24146ae81890c4e183a084d38d17d9030e065834f08de2a643e4803b0cfa1774084836b043e086c18288ad016207fc72296f680b31c543e480cb01c255340618059153e211c2fc810703b21b5c1bc836b2df209ec10f41078ce209a202cc015047a239c4688a81151a34744ad88cf0f722f645f695db18161b7c9628f2d279a357441f810700b1030e3e4803b0cfa177406185f902121b5c1bc836b2df2087c3fc9373047904261a785050e95030e33e85dd069e0874061837904121d2a05fc01300d6038406580bf188604245148c0e8213004c6218bfd05a23fac61640bf802600ac06580bf03e5025e06f86e1012d02fe009803b05a22e1478c8c2c81630d3c23780c280570a8403580cb0056005c1688276805700ac26d8276812f0d3c1b283e101f6050c4eb97330c3a058c08482608057038406580b1017e233c3dd9777171e2e5401583df171623442108d631e1500ae1a787c70bba19f4594802b012e211c4bb92df00e2186c1118eab1bd6411a04bc4bb012e0be40a1806f15321ec204bc01522b255344738a8715023dc44de8d1d21ee43e4a5b961308122e3c5c680970c423d1205fc7f9047a211c3f7825f04ed02c60099287119d025642380930496482c04a844106c901c6423825f0fdd00ae3e3867d0bba2ca4015861d0086047c12880be80d70a6c03580b1002e233c03888d0816301ac06587c901620b44468864907d24022058c01700d702c403584db04871a54467406b8162233c1db879d00d61a52058c2a901960d3c3e493bf1266090c0588367065219c413486e101be0f743a48eef0bb61042058c015069e02c449988d12b5209cc55e8e51150210546ab42a98026032c1a78c55016207ca14dc2a105360aa446888cf0f765ddc5cc886b0cda2daa154c01705370a6c15042a38c7e19043a48e510e9a14042ed81bf09b21f6430e42a1960a233a14dc0cb069e090413bd777119d01c634a807700e101ae06583a502ae2a9c020806b0f86039c161821e84e7005449988e511ce1a8c1e780b10aca56a2134c7c90dc2211c87997591e864e7c74b93030c81090e3e487f9047a211c98c41f38eda303a0dec9330f8e09042ee90b51cc500ae3e385dd0055038663e824301962ee40708ba9119e1ee45d581bd176639944688b6d00ee2c520dec4db175e09a401dc67d0bba1f2402081f3123e152c26a8067037a00ec78f87e681c32ee446787b9175603845b688d11e3242fc26d8bae816302c424188ea84d33c645b6425f8bba1f1c31542439bc62e2200cc7f9003208f2120c7c70cfa01fca6e8043153209547e18307043d08be007823b09ad074611793c081c308ec0e880e0844b23d413b8c5e83db21ac47a4019908e00620d7c933038233640d741db84ba074618783a5057d05a68aa815c827b03ac25581ae80bb04f4823805c82bb0d9c33b85dd14821d2c1f089332851033642387c92eb23d0c0664101938e1f7c06fc3670c81032e00988c8810f0cc425b407592660c3c1cc8221018500860a1846f233212d200ac015002723144618013010e032c0108087126201d408082a102d2037c0bd88d281bf021c08080df10ea028403a802102ba250c6108c5301da135c8fc81d10ff20c520b4c79d26a25ddc54c85dd05510576043816902b9074604382a100ea008447c88d30f3a4d4454c930482d301d4010836f09ae0a6a0aec08724a604061aa80210c920dd4aa1807f01ad02d63b2821f0372127a043c8c5010d026647a80310e65021e461808701320b7a057cc29179e1b6c017409980260284043800f00ea02d404c88f50e660ef44358101015e09ca080c07504d2040432f8fc682032e645d98c1703da30f2057c0210622113c05740b5810e13c2057c02107e60f041e3813d1ad5021e46280868123192447a8169190e03ac1cd832321a9) (q (ReplayFast.packedGroup 6 0x1645dc804907162e0c0e0800f0c92032c0d68c2b0cb2303428880ad02ae0f9402088cb06ee0dbc0038431006a1b5c108935f2642013201ac049001e10c4324800117720e2c5c18059019606b46158659181a0d3c1f285f3119601ac01a8a9280d70d3c1778209030a20a4938821e806b000456d8bb90e2a0ea46278185254e0602003c00118ae30346248755019617cc5dc8059078a0c8c18d8003149a2a4c866805f00c216648088035000e07a419e89bf19ca1dc46bd8772806b0d3c1168c4905ae083c270835d006a0614156806680c31b94214812480b3000402c8061029a0f0c63a815480c3028402c800100c22ed485f964480c30004190805900c20e2cb49406180c201ac6428c3c80d7018402c8c8520ae2dfa030c0590002297a02cc0611ace028403080010836016426b8bb517722e9c8c584d080b30164000832100c25734642959a80c30184007804880c30284000832105fe3184466801d0cd205441b24059a316005a026c44d2ca9004e000814d190a0552000c0490002003c1c28012800300040098049001e01d40bd965d0092003c009800100ea24cc1b781c10196336401d867f054a011c0968525018e2a6410f80670baa0c34356875320761c42000c04900020124009800f277e135c5d98443056228a45d540138142013402c8013175e2db432d92e6809b012402690b3002601645d780d5001e032c98883b50cfe01843e682c30d92029a02ace771759013606a89330196013436b834f1ca1013600980cb176a012406a8bbd02d601645d7800f1e4a2eac03f804d0d464beca7e404d92660132009c0d500b201241c584d7070e06545bf8b870092135c1c381951266003c06585f30eaa1e8400981c700aa2ac2009c38b155205a41b7893309ae0c3c110871500260ea40c1843117021fe41a0806a838f2a4c55883ff04110656499830f0092003c55e8565038208c42ea80cb0cfe0d5c3a9903b2951035602c80d5032a2ed206ac04909ae0e2c02c801d0002003c065949d01aa05866d58b7e81ab1f340e3405981aa012402c8161001d06b600784d7035a0e1a144c2350ce618fc12b816c846b13cc27b82310c11035606580d5046a2ecc5da82d516d908d606580d5009200041c58b8716fa2dfc11a90091b5508d602484430be6187c007850b0f9a0a24218823485131e843aa838b155205a4b2e800f069641f4009831b149a2a4c02f83ad206e16642f5857513f20a2454382610be212c416b40d58092000400780eb21c6462c0b68001001e12ac06a84d7174d0036222800c87f306e449985dd0dea19dc3a841a184365b42010c4350041040608093ce8303060410f8379036e039c0d040618bba01821fbc0d711a10fce8dd810287e31a8c6e743ef86ce061407d84bd0662191c07996e501e10fa60a6810702060b7c32981f287cf1ebc3d68b9087c724cc235823109450bd646881ed98be07b439941d18862462c0e8421980ba012c1a684ca8407080c5fc40a78bba1f3402080a7058642948394215810a212c232417788de086410a821f2bb205dc037405980b2032a134d12304d10a8e68e8dc5077a18da0acc34f030a056202cc0591266032c338834f06ce136c15142898512131c17a853a846b02bc30485d3046902be64f82572dad005600a80ae805f00540174053802a014a0e7c015039d0f5e00a83d6830700540c143df802a0fda1dfc015077d0f3600a8a1a8027004c1f343c5802659821e1c013228d0f0600993b2830f004c0c343bd802a20d21d3c015074d01f600a807c8047004c01143b9802a0f0a1dbc0152419009e0098026875b0054286439b802a15421ccc01314690e0e00a848a86eb004c6604373802636ea1b8c01319b50d960098c8a85b3005416c4361802614c21afc0132ac10d560098614867f004c44d4337802614e2016c01300590c8e00987e084fb004c13e431980261e8a18bc0152ca10c5600996788623004c9784305802a4512180c0130e790bfe00988ba85fb005439242fb802a243a17cc01329c50bde00a8e8a85e7005452242ef802a52fa170c01325690b7e009835e85a7004ca7242cb80265302160c013092d09e600a8278857f0054a7442bb802651c2154c01505950a6e00a842c85130054254427b80264732139c0151ab909a600a896884c300544b9425f802a25c2127c01513d1090600a8fa68427004c56f4209802a240a0ffc015120907ce0098c5083d7005448541e7802a241a0edc013126907660098938837b004c5e9418980262ff20b5c013177505a60098b8482c7004c60f4155802631520a6c0131895047e0098c428213004c62c41078026303a081c013185903f600986d481c3004c41240c3802a239205fc0150fb502c600a88e68137004c5d0409580262fa2035c933013501661a789330ce201ac1b3874d0e92394493981bf0baa36e42838e690c390126050802b03d6004c00a8049005601646b88c4b187a2ed46268bf7002e0f7c4679351092a025454981031c0a2f34b0691131b990256009801518960f7c6a0800305e63fa45f186a308ee08f404a8bcc813b01741e392c70eca05b41a6804a812b557c0a44059819600ac0248017119e1e749a88495061e19cc0818151074a0fe41f180410932084c0b54049814200ac0f58d71012a0164024802b01962ed46268bf7013a) (ReplayFast.packedGroup 6 0x21ac3fc88d1003e0ad409e80a319be2a1c76f8e170c4e52da051c01f027a4b34a4b40718056004c045802b014600ec0768071002602042ee87c710d61a0c2fc823d11a2007c15a810f027a1a8c467889121260bc475d96ec821f00ac00f82b5021e1d2c0db8a99115a0bc4448813d9c362f6a087c379153222b41788891028d03b600980a300561f1c076810f0116045600085dd0d060e8c02097170a96163c070410f800203b400980a30056411c2e4808a81db004c051802b0116038e00085dd0f8e1a0c1d18041123e4b8c12a84f501c602f41a840e395324dc410f40818056004c0458001005600ec06a80a30bba1f1c341839705c6094404081b70856039c20a8f9b024e1d2c05e86a309ea43cc3c8823d1052233cb76909281ab000410e839506c500ee000802b007600c4065c0130115031e3e38a9914a63f0c13d8307061a019c10f858f0e7502e649981b9098902b600088eb09065b8a053d17d021e3a5a01dc0a3005624cc11d803b0562184c05c40a380260bd4015408b81ca234203fc00100fa0ac403c86870f8e0e9c351841f008609541198ea5023a0f8203ec0010f8e0e4c12890f314f20b8c27a8037046501e620c91ff011501ce5c38b7d16de37645bc402b814200aa035cc190cce2dfa026c00103820e8433c812a80930b74561403f800224cc1c98063037e0d6c6b9846b046100ce1f38c090f8a2e6a015c02b1ae2309c00982b6805714bc024802b007e17e4009902f1ae22f344678c61092a013433b85dd0e2a2fdc1e9861f06ce00cc54089e12d920fc4236404d983237f461e4033884a0c7c68e8cb100663c4a01fc049002635c44688001183252ec333803116fd00ce1db82730065008e0008bdb2d2e199c0188b708007000400187f9072606bc0b4814d0eaa0424109871500a2041c1b083190556013416f802303e62d742728801039a0bf44cb8a0f007e07c2026c00100a20e4c0264061828a01840ae835b208d012602480130c3e35c460c88cf18c24d4424a91870229018633b84850922037c1a084f709e6542c078405998c24d4424a825707f20ba202bc0010b3624cc1c9822100ab1fe411e8341115d01460008677090a5a04248404d825e0fba024c2950026012405d88d08093004c4678c61092a08944684035869a16f2019c29b0dcd00b63d08c4c805735c40a64013918e0002007cbf717ea0b545b940038656000601580010006004c5dc8049001e42cc1ce8119140600d2015c0a100020c44009c003070e0122003d35f009a0a1495e400584521054b76400381420014000800302d60554003836f001e08bc0158107234a040a001c001000a00b40038003177a315c617822f234a3042001c007001e00b4000800317722ebc019817b0f8201540008bb902f61f040288443000a004c1b7800f069e05bc1b585d1055d00ce5d780011d9e00cc028ce13175500ce11d80048007001c007802d0002004c002822f09ae00a406580510066056400086951c260004165869517b20af4605800306362a043ab88cd1526097c3108eb48067000400280510d2a032c1a580130066300c00188072646299454388cd1ee205646149435105a29fa028c6951856384c6064035829e2eaa016c00706de003c015c0050026032c19480a8804b2f0c3318bc480270284009401792ea2b0a009c001004a2ee400b800f06de004c00e8005119a1e743e083f4804b005c007800509ae004c00e88cd0f3a107a00bc0170027004c20d8007001e135cb548442802700040028007001e280c20c90091621001e0158005800a05ac00381690716004a003c001000a05540b5800709ae01fa003c00500020554065805902d601240d68103000e02841cc8109004a0e940a687a71b5600b45268a9304fa1894104402d8eaa003c06580011ada093c1978771014e0b2a003c005012a00140038103074a01640e080cb0092003c016892b1a8a502c1848034805b05343aa816b063600040aa87a70732042401281cf119a414c3128a4d15c100960a68dab0c4618845708edd0411001e02c8001000a05540a6813d001e3212002c057100a015c02c8049001e2ed426b838b16fe0dbc0038001019631840028431027a0d2c22e834f00f20d3c23783af100e17cc6138ad30e2a311c66483a914ca2a4c43d83bd00d60c5c15486e50e8d00160038057100e01640248bb507162dfc065867f0002318400784d7027a309c0e083890e2a11745f1802d0636000c9918a6515262a1c54088cd1c260ef48c980611ee226f44e796090af201cc2cc85eb154e14444d78a0f135a27e406980ad067a07bc0f4807d110221ec2e2882d00a209e414e8025014647a400289010545015e02b80a100020c4202bc0590092003c02b84d708620dbc065834f014e05dc9ac40a7869e01e6942807480af0284024838b0712001c3d3800f069601640538beb01da2b8c5c38003149a23340a28c2f0eaa201c03c8a8715123dc413080571ab6188c2f685ef03d206946cc40a7814201241c48007001e0d2c00080a7105e1e9c6d183370006293454988cd04122cf403083bd0c4a1e143bf81d7041d029e26b800f00b200041b39185099a19242488235097a06a49e7407f960232145cd407588de061410f40078002001c4d240359106038a003c00118922ee400384d71b85001e050800118ae)))) (q (q (ReplayFast.packedGroup 6 0x17c0098163126605a404a88730222027c50b8a1d03e634246728a0100064162032c005029a00ac01981690722026c3d08381037a0c3c084809504260dbc01a89330442097447587f910520d040f9801302c6199c032810306be014e3aa81170dc61b9405f8a4d1b3a2d74102826703ca09a46828327064a28fc52b8052817f35b467380be822f1d547a484eb09d202fc5118a4d152618c45ae8fb903d502fe6b68a59049e1dbc05f8327064a0b1a032c25705d100d6002814d00661e841e188cc80670014015836f0066041c0a783c0806700040188055000202949a8801305a50016000800500ca00ac01a90990062231c019967281ef00044638307061a120425a812329a2584201ac02b000a0dbc01a805500ca004caa185a480ab00042cd893303823364240874f06a612d48ad830d01b9001600280650056015400995431b5603ce5bf83811799015e000915b16825b8ca6c82ed07b501560008005061e019401a893300560dbc01888c7157a05fc06b8415079e10048ad83530bb6584436b837908b601549dd90472df231345f58bd5185e304438083cd18a5001601a8065000a00ac1b78c2f022e2e1c32d82e4800b00ac1b78117061e015c0098005092a2ac2002c93311d6097441480f30d460012079c00111d620a412e8117126603cc2c2812b0e5a08c41b580f682570f3c80d8a811a3a12fc10440f3800200fc5a080f306d608c208bc001061e07040bf83e306a6456a032c001006a24cc015836f022e019484c8eb9006219e40e0804701b704ac074850f060e129425183cf22b6105406d880882a32e8c1c88b86825f2f141c08b76822f019401a802b06de0d9c08b8013025e4f3ca43412f80020d9c08b8933091e0fe4520825d047e4cc425a41178002114c0bf41118002095c02f8e970b0e004c01f80f70d460d4c167866481ef00fc23980f38002082c06783e0813f0004499812f0309019601a801300b2161c02893cf119900d60008065006a007407980f880cb019401a8091803a1692032c035003a2d6401a801d05ca00d400e9487006a0244015836f00261a1c00e87cd013e044407b831d00c903de36d8159150e2a045458f791b92347451d8ea716b61a9c325406580ca204c07b930c8223309c16a8b78813f00043e68035012200ac1b7801302221a1c187801d22b6027c0ac8a811516347451d815708a2103408b85bf0ba608c40a8849a82af004c18781570d460b8407e816701c2012c36b83de82b308f472f8fbe82af000400580fb1d4a1b5c5b4409f8026055c198834d0002095c07b809f0465055e00080f702ae002c07d8ea51e6e08ca0abc25705c203f40b3828f0096108c3fb415183461c9c39486db28c904465f182d516e10246000801d014a521a01ac0350122044407c413397960e045be4111800200d404880f38062521a01ac03501221692058cb9907222df201ac09100560a4c01a948680bf0004b6b8232806b054411a87cd0a16095c1b7828902da191c079821f0b2a174c0b08035022220a42da805f150205cc1d3405f8c3e347468480b1187a311415c805f03163f9a058cd1d1d9a02c45438f7902ae005c099415785aa3132099c00114ae342468e861f206e3f9c20a84270d8a3624b588599140e129c10289f909da1e1c6238c1905ee0ecc13a85e904bd04460008035061e22b42de827b0b0a0f44105871725e5041645f8327064a04443528603020a130c2448198816308f479f83a701620cfc35387b70d520f6481b8ac3026500d642580348123024400080130131024600088c70121055600090090e6603ac0fd90e30b6e38720a7c0010cc6231c0b1403b80020e5410e8d8514064f14022826501e100ae01d802b18fa0552015c03b002600ac0b18f75020d00ae01d80130056058c17a84db07e504ce26986ab026501360e083670cf201343a5955101b1044e5d187c5182100ee01d81130485051e000839306d234dc323843b2231040608080d6826b08f46b68d4101623e5409a83d317da2fbc3ab8e70826b1d5c09a413b8f722fb2091c00112660e8406e81c1060e0c34235849f043e066c1bc81232c220314b4c41138076044c13b4137a75a102a099c70503fd044e009803b07ee00ac009803b02022342087c7b92c8d04063e48649020207b2051c7b917b1024e0009047108e1f2478f8e3f1e86342c10f80c10265013600083a10cf20704a75804c8113024c0878367027e19e40e083e1007a21740518088821f000405081db0bca11e48ad80cb0b9606ec062830302ea04dc10f40cb8002456c033820b06123bfc05e40a38496028c033945705060f5410f40a3849604dca85813a811700045318b2d044635fc05e95528103211c131407180020e4c040809302dd00ee050803b00e2004c0764071819600ec038802b09b60c8404580a3022601dc6fe82ea8117032c11e8071011617e401d802b1eee25b436b80d305e65be454a83551dbe4324a7a40cb8026032c01d80ed91a231f40ad40cb8056022c01d82a100ee057a045c02b0026032c045408f811e0002065c02b0196004c01d80710232054a065c03b0056106415040a3811600aa038c071019600aa040c0010726024c11882332d6257fc1b68ea50446087c01b819d038501c6000803b014a0a8201dc0a10056004c045803b0102004c076802b00e2) (ReplayFast.packedGroup 6 0x15c45888a90616024c0704057a25e177a013c001005653243e4806526d60dbc03b88c700820a9c0d092e32e2e09041478a931a820ee41ac8dde802b0004013801b0056005484c8031118e035c29e40158002009c00d800300560dbc3e4830f002a24cc02d8067008a064445888b31532015c463859103721a244044067800202b412e88eb0026456c2c880b91531016e0008933061e1f2405288c7157a05fc8ad85db204e56ec54c819f2c210056001802b004e006c00a807f00b62bd40998013025e1a9c03383a71efa1fe40404067805604cc57a8a871502372468e80b7145201cc1c08bc280b7006c0138003002a01fc00e830f00560dbc0098685010608f4124805b10522a6403184151eae0f3c1628a811a3a233403680a280c75bb408788cc80b70054009802b06de006c013868500b6018c2c2859100ce06d420781272836067406c406780b6000c00a801300560dbc00d80270d0a018c2c88585061e1f24813807d08c2103c033407d8002016c0018015002600ac1b7801b004e1a1403185910b0a0c3c3e49027006e02f4033941b0015019e00081270252124c1a482450f25018e02d830f00061f24456858900fa0054490802b06de006c01380130d0a018c03381b5081e049ca0d811d01b1019e3e4821f01fe086c692938513be036202dc0010006006c013801500560dbc0098685010600dc3e4915b00ce09ec070820b01fa07e4b8b80ef0236086c2ac845b00b60772033c00122b60c3c45685df010a536414b895103765b0c033408380020c3c3e48081208e03140dd8d4f024e5d641f5407f803a383c08340158002000c013801b00560dbc285803100261a1c00a884701050056015801b026601fc09786a715ea0074439823d074e2a1c5408a8b1ef2372468e8a3b009202dc00a80730eae0e0408282fb178d020e3e48083011613d4879408b80020c3c3e481b322b600dc84389770a56091445683490182411a041c001061e1f240d9915b280e0684b8b82551df6087c03381b11a92020c27a87ef09ba22742a540838a92227450f407993ce0002013c001003600ac1b7802721323ae4018804700f2020c49981c10cf2036a041c0010056006c013909900625ddc0098099119901e604d837f0379009e000800300560dbc3e4830f004e01e449980a7008a06440d0826f116222cc74b8847153209ec0e98df680f300ac013800306de00dc3e48079008a0684009868d0666087c21f8639260501f642885cf115901e6015801b004e000c57a82d1000200ac8ff84fb00fe0dbc01b830f0f9201f40698a7900f2066c981818f1a16353c4a88d15105209641e78205099e0b14a6a8a871512153476f89f519f20a4c97b8bce80fb01f4572407f837a0e040b4407d89f60ce41bd80799532223a013c0030f92009c02ac0e90fbe0322013c02b06de009c01bc001042e2892013c027112e00dc280837b0c8d00de00080bd07aa02aa013c7c91c7d006e015803706de000c02a84c1003618b4009805f00660b6c29e800106de1f1c2ee868314f20b8c1288ded036e039c0cf8415024e1d2c05e86a309ea1e448798829004e5bb200dc00100aa0074015803706de000c260803325420b6c4638e9b003501560008037000600ac1b780550c5a01868698179192e3e6c0758d430115015620b8000806f004c001802b06de018403c93bf00aa09c407280430a7a000403e80c7010610ec1198d73006e133c27a820680ab00ac1b7805500c101e600080a910a2140c3788eb1028e04dc07893951ae50186001802b00c24efc03c8c2f02a20ac460881131c2501e60018061277e007403c8e9b013501e6009800300c24efc015807901621a1c021807f2eee2ac203fc001277e007403f8255150e08cc6e480d31d3656645c94079800601849df801d056214f2030c00300c2004c04a80e50a7a01e4001409580c20ac40aa853c80c31f2420c830f04a5001604d839102d1000e001800500c2004c015801f123a0cb45fb401f856a0df400f4061805601840098011123a00ac03080132c6a00469b594c900220096ad6837d00490046000891f0f9a0042030c01300c101960c4837d0379018601582cd2c6a0df4321403f89ce2ffa002c00300560dbc002803f0c5a080400985a500bf4a84327801f00a70e345c9403f800600ac009803f00a6003c3d0954680a7000401f8013000a0a0424a9672807f00040158003000a089c00787a1000200ac0018005044e00d400980010056089c00788cd0002089c32493cf090a124403082e909c24da40d3938e806b064c5ff400f96fe0e3c5fb4005800600ac002800f006706241c6809a801f00ac001800505b6003c95080130396006c1c687af17ed006e5c78b9908be2e4a007c001005618b40a5817914c6006c64b8f9b249900160018005029a004c05d8daa800b000c00980bb000a233401687a1187a3064613845f17ed00160018013017600ac002800f071e0582002c001000638140bc8a6301d605b422b8647032e12f4025400380560dbc002814d012a0424019816907220e0404d81bd0f420194083866f006a004c001800106be040c0b1830f126608842cd8169020e19bc0a687550f42084c01f805f03e60b7c1f4805308c60c1452688030dae0c9c1928a192c221a8c059405f8682411c4574003820e004c0b1836104ae)) (q (ReplayFast.packedGroup 6 0x233a005c0010532017425a800b00ea0c740f140318002005c46383a300821f3402b86830bba247cb8b854b096612d4206802f20f203ea017c36701f500ae0008017118e0514140801981ae006200bc015002e00ac0098733119a018c468402b802e004c3998019919a00041d1879d0762125200bc0150032005c01f817c802f000400c87cd07460104b8b8015118e076400183af006600ac01c8017006201dc0d092e3052231b41e782c511a22a1c54082a71ef2372468e83d7077e079c16c80490bce00bc1c1839b08be1d1a018c91d07f5005e000800300ba00c4001805d002e0f2c96383c71abe1164025819b0fd60cc43f48079035500e60008015118e2fbc60b9051083a2f12015c1ed00564142019c00100320054463802500562332018c28d168a49f4409826c8057197c0f682cd1ae230f2012c001002a231c2348bee8033000400a88c70f9a381405d80d503be3efc466854f005600b40ec8019004a0e9a015c7a1058100965408d1d02ca117c10140198006017400b83c7082a111410f83410ba60d34454804b00161fe436b88f0802f000400183cf24fa1764001805d10260c741dd88a900961a8c41486d71e09005605080010032000c01286290062005c4638015162200040018019002e18a401887d5008e07041d088c70c92035c331812d06260d9c02d8ee7068e019c0fe4015972600548ab40258002005c00c8003118e076c01280310241009600083a107da10c424e827f257900660508001004a005c0528b110002000c0e088c7041a029400b83a10c92035c331836700b618fc00c83470a0204fc3b2826b03fa0a1c90940258002005c05288c70241006600083ed0072050200bc0010006005c1d088c707da00640239777004a1d1200cc0010006005c018918b056218a404840178002000c1d083ed014a05fc00b81071452047a00bc00100060fb4187822b014a231c1d0817f003e1d1424a8a99005200dc1e4810f0f3a1ccc106801901862a1c5408f79002e092401587b91786096c0178c02805700046858055017a1122012c1c112660374874849f086a143c07b401f80020c3c1f68d3b086e24a4a13401180020fb404e40038142000a002c011003d000e000802b000a0094a6482db0c5a000c1b7803300c200ac0018005004a2c14009805f119900d60298bee806700cc1b8838d095d0096000801300560014012936b000600d49d08d85192e112c026803b009d01360158005004a4dac00182e7006b00d41b8838f06e90096009802b000a01340018025003e01c6466806d8f660722012c01300da00ac002804d0006072403b80251dd501b60158005009a000c0c3837d062901360028003009a280c08c869500d3004cb39404f8006091a026c0010026000c180804d044e1a3c19b404d8026000c1808c61004f37e417f4015a0662e4a002c013002a000c0158b05004e0544002803d81ca2332013c0010006004c0278031048e00040018015009e00c43ea804700560dbc01e8027038219e4034804d03f9019e000821f2e3a5ca45848343093501360008679009a124425a850303ee2c2409f404f802a009c0018b050026161c6c080270b0e00540018b0500260be40018015160a233401e802b06de05bc0138587002a0704001801302b604f40278a8715122a047b88f351a3a464c06b85d102b619242ca80850e2a12043a586a3096a019c03686110c9e407c0c5920080db2c145c9880718365c34aea823908f5019e42d834d15d9013e01e802b06de05bc01385870026035c2e88649010a0704240874b0d460e9c7be87f900e100f6000802700260054001802b060200f419b858702623ae43fe8364807b0c045828e76804f000c00a8b050026348c0018015160a072c0098003024200042fb8030800b0014b498391095d0056001804f00ce004c00a802381ca0aca00ac0010026000c05282470002000c0528013002a058c3fe8106802b00040528013000610140008003014a1a5446680010006029400a8679009e004c015836f00462a4c6a083670922037c01384550a02140c15f821f07560f3c0fa85ff0216503a013c367004d008e000804f0026000c07a80670046029401e83fd29be198c8788bc2807b0004001804f0026019c01180a5002a01b43318bc3007a3c4a036c04f002a000c009806700462654092803d8dae009e00080a5004e0d4c01e4067809e000c009806701ca08ec58840678002004c00a8003014a161c123404f8002004c02780030056006c18080a50ffa016e1b28c10809f00540018c61009e0dd40098f550601013e00080a50b0e093200ac003002a004c09040278002456c26f8039010e0224065817102ce503c0274015800200540018031002602641594015802a000c11d8695004e402446640278006005411d86950675006e18a838106e9005600a800318c20bfc80b8374802b000400180a5021a0c8417f902b06c9000e01580150036000c01f802700b653249b58013003e015c4668063827204ea02dc02b29924dac02b87c900ca19e40668013026a2a4c12086d707b9015e00087c90b92038c8238114804f0004015801b002a00fc2fc800303b2009c02b8ea301a1015e013802b299201949b58013059a00ac1b780571052211c11e806280af00043e48d0b1e8602f402b82bb204e418c1a440578f92) (q (ReplayFast.packedGroup 5 0x14003816900263d540b140099266002401d802b0015006e01080c6800f0014003801300790066002800327824af402380cf18f600fa00bc003007600140238aae800f001c00988cd000a23d49e79543052a18b40289098802b001403540078142004c0028007002a551a003c007000a530a00ac013119a000c00b9285001a001447a82e9279d001e00280132a8e000c009820d000e233c002801506ea199c4d2401580063b3411e8013000a0054079801901862a1c7b88edb0ede233425d864911ea025c9e7401980060834015803b000a1a8c35381331266013c1b3802f08de46340df83e1043e033c19a8056802b00ac01d8431257a07449428e7300a60a42005c049061e02d40df904704290026219828b00b5001e0018007000a004400d88ce800f00ac00380af08621824942818d0b1a0522002c00500122c1400580091cee009c00a94b6801700240098027002a001401a81528013004c0138015000a0024005806d01d9002e004800b1cee009c00a8bf126162f1a005c025001300c4005801d0026009c00a8009003100c605080130072009c0028030807300146304031866e39dc1804027803a19e40028015000602840a28367004e45f431f80df068e1404074821f0756588c143803100721f543054027800a00740a280a1062a318400a930b030d0076009805f004e0054002812100c201dc00e4061802a0014a6482a0803b007403880ec80bf009c02f801300c2001400e807a80c3001489087bd0e89017e0098027002a001408c8120804f004c0028c610142009c18040018e5a000202dd1eb0001015e105800080ab5c5c0004053907a0002027d6e3000101366c580008097254400040499a920002023c393000101066518000807f0d24000403b87da000201cc1f5000100c61a2800080570e7c0004017872a0002005c3a3000100160508005002a005cbbb9571000a005cbbb800b028a01a200bc005002a00ac00b94c911a1005e0158003000a005c2d2402b800a00c400a94c9002600ac43588cf0066193c9ad40338f762e4a018c0030026002c0028015028a017c14a8017802e0002005c00500165ddc0098744802f1f1c00b400b802a0014009800b29920bd4015d4c90529002e000800300161e749a8801785c61114215400b919a00041cb8003002600740f690d3029637c4a2840058002000c0028017118e002c0b181f300563dbc083402b8002042400a828100ae247c1b9814d09c20b2200bc001023e00544638163002e01946fe40178002047c46381630cbe07841e04005802e00ac0188001118e00540028063092a040446840058002231c00a88cd000a) (ReplayFast.packedGroup 4 0x120004002801301ca00340048007002600cc002800100165ddc58280430006004484c8dfd0036003c0034011800600ec00c400f8f762e62005c0090002001400980e50016003631688d0801700240038013000a00040728b052eee47fc00b909911a1002600480070d2a0004002808f0026008a004c0a10016004c003800d027641746868008801b002c00280010026039406a87e28017004c005830f000e1e740158005008a09bc02a80010f8600dc001803b001a50c4148808d00de016c54c973b2e390036002802b000600040229407006e00a401d801100ba020410c80410796411cb5087e920fe0a7c25c80788017000c0008a791e3e1d9410f81430081002600380050f722dd2000c0090002002c46840098026001c3d080148003001c24a935118c2000c0008237003d0006003935118c20c3c001803b001e12543ce8009047a003400b801d12663f0c0008829082a1d942dd85b5004205ccb764021805a001a006c00726a2000c01d849518c2003400e8933000207543b2401d8026001447a80f8801b001c9a8802b000600ec6308005009a10c40068059038a012a004c00700264d4463080050006002447a801d002e03e200ec003000e0044630400f800e1e840a6400b800e00143d0800e800f))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2436731 : (runProg 6 (evenMask 217) (s2436731,get4 s2436731 0) p2436731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h45 h50 h58 h59 h60 h64 h122 h188
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2436731 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u50 Z2759 50),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z896 u114 114),Z3656,(R Z896 u114 114),(R Z896 u114 114)⟩,⟨Z1519,Z4102,Z1519,Z1519⟩,Z2130⟩,⟨⟨(R u71 Z311 71),(R Z2885 u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3873,Z1035,Z1035⟩,Z1620,Z2264⟩,⟨⟨Z531,Z3231,Z531,Z531⟩,⟨Z1193,Z3954,Z1193,Z1193⟩,Z1786,Z2422⟩,⟨⟨(R u7 Z697 7),Z3425,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u60 Z1385 60),Z4027,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u70 Z1938 70),(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2801 u114 114),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z3716,Z937,Z937⟩,⟨Z1541,Z4122,Z1541,Z1541⟩,Z2171⟩,⟨⟨(R u1 Z383 1),Z2901,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z3898,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1637,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z568,Z3292,Z568,Z568⟩,⟨(R u57 Z1231 57),Z3972,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1827,Z2448⟩,⟨⟨Z735,Z3501,Z735,Z735⟩,⟨Z1413,Z4046,Z1413,Z1413⟩,(R u7 Z1973 7),(R u60 (R u50 Z2649 50) 60)⟩⟩,⟨⟨⟨Z187,Z2823,Z187,Z187⟩,⟨Z978,Z3776,Z978,Z978⟩,⟨Z1570,Z4143,Z1570,Z1570⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z453,(R (R (R u57 Z2929 57) u58 58) u59 59),Z453,Z453⟩,⟨(R u70 Z1103 70),Z3916,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u50 Z1699 50),Z2363⟩,⟨⟨Z619,Z3318,Z619,Z619⟩,⟨(R u122 Z1308 122),Z3990,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1846,Z2476⟩,⟨⟨Z784,Z3570,Z784,Z784⟩,⟨Z1462,Z4064,Z1462,Z1462⟩,Z2019,(R u60 Z2665 60)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2847,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z995,Z3825,Z995,Z995⟩,Z1589,Z2236⟩,⟨⟨Z501,(R u57 Z3123 57),Z501,Z501⟩,⟨(R u71 Z1146 71),Z3936,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1746,Z2392⟩,⟨⟨(R u70 Z661 70),Z3373,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1354,Z4008,Z1354,Z1354⟩,Z1892,(R u50 Z2542 50)⟩,⟨⟨(R u65 Z830 65),Z3614,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1496,Z4082,Z1496,Z1496⟩,Z2060,Z2724⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2767,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z907,Z3665,Z907,Z907⟩,⟨Z1528,Z4107,Z1528,Z1528⟩,(R Z2143 u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2889,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z3877,Z1043,Z1043⟩,Z1624,(R Z2273 u124 124)⟩,⟨⟨Z554,(R (R Z3236 u59 59) u64 64),Z554,Z554⟩,⟨Z1200,Z3958,Z1200,Z1200⟩,Z1798,Z2429⟩,⟨⟨(R u7 Z704 7),Z3443,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u60 Z1390 60),Z4032,(R u60 Z1390 60),(R u60 Z1390 60)⟩,(R u70 Z1946 70),Z2626⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2806,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z947,Z3722,Z947,Z947⟩,⟨Z1550,Z4127,Z1550,Z1550⟩,Z2179⟩,⟨⟨(R u65 Z405 65),Z2906,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z3903,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1644 1),Z2343⟩,⟨⟨Z577,Z3299,Z577,Z577⟩,⟨Z1237,Z3978,Z1237,Z1237⟩,Z1831,(R Z2461 u64 64)⟩,⟨⟨Z758,Z3519,Z758,Z758⟩,⟨(R Z1424 u124 124),Z4050,(R Z1424 u124 124),(R Z1424 u124 124)⟩,(R u71 Z1988 71),Z2653⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2834,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z982,Z3783,Z982,Z982⟩,⟨Z1575,Z4154,Z1575,Z1575⟩,Z2223⟩,⟨⟨Z463,(R (R u122 (R Z2998 u114 114) 122) u124 124),Z463,Z463⟩,⟨(R u7 Z1116 7),Z3920,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u50 Z1707 50),Z2368⟩,⟨⟨(R Z628 u69 69),Z3323,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1316 u89 89),Z3994,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1850,Z2482⟩,⟨⟨Z790,Z3577,Z790,Z790⟩,⟨(R Z1478 u125 125),(R Z4068 u45 45),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2035,Z2680⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2854,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z3829,Z1000,Z1000⟩,Z1608,(R u60 Z2240 60)⟩,⟨⟨Z507,(R (R Z3181 u58 58) u64 64),Z507,Z507⟩,⟨(R u71 Z1153 71),Z3942,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1760,Z2409⟩,⟨⟨(R u70 Z670 70),Z3380,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4014,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R Z1902 u69 69),(R u50 Z2553 50)⟩,⟨⟨(R u50 Z854 50),Z3620,(R u50 Z854 50),(R u50 Z854 50)⟩,⟨Z1502,Z4088,Z1502,Z1502⟩,(R u57 Z2072 57),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2781,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z3691,Z921,Z921⟩,⟨Z1532,Z4112,Z1532,Z1532⟩,(R u122 Z2157 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2893,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z3881,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1628,Z2306⟩,⟨⟨Z558,Z3247,Z558,Z558⟩,⟨Z1210,(R Z3962 u45 45),Z1210,Z1210⟩,Z1804,Z2433⟩,⟨⟨(R u71 Z720 71),Z3470,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u60 Z1395 60),Z4036,(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R u70 Z1951 70),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2812,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z953,Z3756,Z953,Z953⟩,⟨Z1561,(R Z4132 u45 45),Z1561,Z1561⟩,(R Z2193 u59 59)⟩,⟨⟨Z433,Z2910,Z433,Z433⟩,⟨(R u70 Z1089 70),Z3907,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1655 1),(R Z2351 u45 45)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3306,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1274,Z3982,Z1274,Z1274⟩,Z1836,Z2465⟩,⟨⟨Z768,Z3546,Z768,Z768⟩,⟨Z1433,(R Z4054 u45 45),Z1433,Z1433⟩,(R u71 Z1997 71),Z2657⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2838,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z986,Z3789,Z986,Z986⟩,⟨Z1581,Z4160,Z1581,Z1581⟩,Z2227⟩,⟨⟨Z472,(R (R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64) u188 188),Z472,Z472⟩,⟨(R u7 Z1124 7),Z3924,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1721,Z2379⟩,⟨⟨(R u6 Z638 6),Z3328,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1327,(R Z3998 u45 45),Z1327,Z1327⟩,Z1879,Z2486⟩,⟨⟨(R u1 Z800 1),Z3591,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1482,Z4073,Z1482,Z1482⟩,Z2042,(R (R Z2695 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2858,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z3837,Z1004,Z1004⟩,(R Z1612 u64 64),Z2250⟩,⟨⟨Z516,(R u122 Z3196 122),Z516,Z516⟩,⟨Z1163,Z3946,Z1163,Z1163⟩,Z1773,Z2413⟩,⟨⟨(R u70 Z677 70),Z3386,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1376,Z4018,Z1376,Z1376⟩,(R u6 Z1915 6),(R (R u50 Z2563 50) u58 58)⟩,⟨⟨Z866,Z3639,Z866,Z866⟩,⟨Z1510,Z4092,Z1510,Z1510⟩,(R Z2086 u45 45),(R Z2749 u113 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2788,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,Z3708,Z929,Z929⟩,⟨Z1536,Z4117,Z1536,Z1536⟩,(R u122 Z2162 122)⟩,⟨⟨Z368,Z2897,Z368,Z368⟩,⟨Z1057,Z3885,Z1057,Z1057⟩,Z1633,(R Z2324 u105 105)⟩,⟨⟨Z563,(R (R Z3260 u123 123) u125 125),Z563,Z563⟩,⟨(R u57 Z1220 57),Z3968,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1823,Z2437⟩,⟨⟨(R u71 Z727 71),Z3491,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1406,Z4040,Z1406,Z1406⟩,(R u7 Z1965 7),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2817,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z962,Z3761,Z962,Z962⟩,⟨Z1565,(R Z4138 u45 45),Z1565,Z1565⟩,Z2201⟩,⟨⟨Z443,(R u57 Z2925 57),Z443,Z443⟩,⟨(R u70 Z1097 70),Z3911,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1687 u105 105) u113 113),Z2359⟩,⟨⟨Z612,(R Z3313 u124 124),Z612,Z612⟩,⟨(R Z1292 u58 58),Z3986,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1841,Z2471⟩,⟨⟨Z775,Z3563,Z775,Z775⟩,⟨Z1453,Z4059,Z1453,Z1453⟩,(R u71 Z2003 71),(R u60 (R u50 Z2661 50) 60)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2843,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z991,Z3803,Z991,Z991⟩,⟨Z1585,Z4167,Z1585,Z1585⟩,(R u60 Z2231 60)⟩,⟨⟨Z490,(R u57 Z3110 57),Z490,Z490⟩,⟨(R u7 Z1130 7),Z3930,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1742 u114 114),Z2387⟩,⟨⟨(R u6 Z648 6),Z3337,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1346 u59 59),Z4004,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1884,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u1 Z809 1),Z3602,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1490,Z4078,Z1490,Z1490⟩,Z2049,Z2707⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z2880 u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z3854,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1616,Z2256⟩,⟨⟨Z525,(R u122 Z3202 122),Z525,Z525⟩,⟨Z1186,Z3950,Z1186,Z1186⟩,Z1778,Z2418⟩,⟨⟨(R u7 Z688 7),Z3415,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1380,Z4022,Z1380,Z1380⟩,(R u6 Z1923 6),Z2595⟩,⟨⟨Z882,Z3645,Z882,Z882⟩,⟨Z1514,Z4097,Z1514,Z1514⟩,Z2122,Z2753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u50 Z2760 50),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z897 u114 114),Z3658,(R Z897 u114 114),(R Z897 u114 114)⟩,⟨Z1520,Z4103,Z1520,Z1520⟩,(R Z2138 u58 58)⟩,⟨⟨(R u71 Z312 71),Z2886,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3874,Z1037,Z1037⟩,Z1621,Z2267⟩,⟨⟨Z534,(R (R Z3232 u59 59) u64 64),Z534,Z534⟩,⟨Z1194,Z3955,Z1194,Z1194⟩,Z1789,Z2424⟩,⟨⟨(R u7 Z700 7),Z3427,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1386,Z4028,Z1386,Z1386⟩,(R u70 Z1940 70),(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2802 u114 114),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z3718,Z939,Z939⟩,⟨Z1544,(R Z4123 u45 45),Z1544,Z1544⟩,Z2172⟩,⟨⟨(R u1 Z386 1),Z2902,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z3899,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1638,Z2329⟩,⟨⟨Z574,Z3293,Z574,Z574⟩,⟨(R u57 Z1232 57),Z3975,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1828,(R Z2456 u64 64)⟩,⟨⟨Z739,Z3505,Z739,Z739⟩,⟨Z1415,Z4047,Z1415,Z1415⟩,(R u7 Z1976 7),(R u50 Z2650 50)⟩⟩,⟨⟨⟨Z188,Z2824,Z188,Z188⟩,⟨Z979,Z3778,Z979,Z979⟩,⟨Z1571,Z4145,Z1571,Z1571⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z454,(R u122 (R u121 Z2978 121) 122),Z454,Z454⟩,⟨Z1105,Z3917,Z1105,Z1105⟩,(R u50 Z1701 50),Z2365⟩,⟨⟨Z622,Z3319,Z622,Z622⟩,⟨Z1312,Z3991,Z1312,Z1312⟩,Z1847,Z2477⟩,⟨⟨Z786,Z3572,Z786,Z786⟩,⟨Z1468,Z4065,Z1468,Z1468⟩,Z2028,Z2666⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2849,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z996,Z3826,Z996,Z996⟩,Z1593,(R u60 Z2237 60)⟩,⟨⟨Z503,Z3158,Z503,Z503⟩,⟨(R u71 Z1148 71),Z3937,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1748,Z2399⟩,⟨⟨(R u70 Z664 70),Z3375,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1365,Z4011,Z1365,Z1365⟩,Z1895,(R u50 Z2545 50)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3615,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1497,Z4084,Z1497,Z1497⟩,Z2061,Z2726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2768,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,Z3668,Z913,Z913⟩,⟨Z1529,Z4108,Z1529,Z1529⟩,Z2154⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2890,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z3878,Z1045,Z1045⟩,Z1625,(R Z2274 u124 124)⟩,⟨⟨Z555,(R Z3237 u59 59),Z555,Z555⟩,⟨Z1202,Z3959,Z1202,Z1202⟩,Z1799,Z2430⟩,⟨⟨(R u7 Z706 7),Z3445,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u60 Z1391 60),Z4033,(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R u70 Z1947 70),Z2627⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2807,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z950,Z3742,Z950,Z950⟩,⟨Z1552,Z4128,Z1552,Z1552⟩,Z2181⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2907,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1076 6),Z3904,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1647 1),Z2345⟩,⟨⟨Z578,Z3300,Z578,Z578⟩,⟨Z1269,Z3979,Z1269,Z1269⟩,Z1832,Z2462⟩,⟨⟨Z760,Z3521,Z760,Z760⟩,⟨(R Z1426 u124 124),Z4051,(R Z1426 u124 124),(R Z1426 u124 124)⟩,(R u71 Z1991 71),Z2654⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2835,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z983,Z3784,Z983,Z983⟩,⟨Z1576,Z4156,Z1576,Z1576⟩,Z2224⟩,⟨⟨Z466,(R u60 Z3072 60),Z466,Z466⟩,⟨(R u7 Z1118 7),(R Z3921 u45 45),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u50 Z1710 50),Z2369⟩,⟨⟨(R Z630 u69 69),Z3324,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1322,Z3995,Z1322,Z1322⟩,Z1851,Z2483⟩,⟨⟨Z792,Z3578,Z792,Z792⟩,⟨(R (R Z1479 u89 89) u125 125),Z4069,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2038,Z2683⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2855,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z3830,Z1001,Z1001⟩,(R Z1609 u64 64),Z2241⟩,⟨⟨Z510,(R Z3183 u58 58),Z510,Z510⟩,⟨(R u71 Z1155 71),Z3943,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1763,Z2410⟩,⟨⟨(R u70 Z673 70),Z3382,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1373 u123 123),Z4015,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1905,(R u50 Z2554 50)⟩,⟨⟨(R u50 Z858 50),Z3632,(R u50 Z858 50),(R u50 Z858 50)⟩,⟨Z1505,Z4089,Z1505,Z1505⟩,(R u57 Z2074 57),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2782,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z3696,Z925,Z925⟩,⟨Z1533,Z4113,Z1533,Z1533⟩,(R u122 Z2159 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2894,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1054 u69 69),Z3882,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1629,Z2311⟩,⟨⟨Z559,Z3257,Z559,Z559⟩,⟨Z1212,Z3963,Z1212,Z1212⟩,Z1805,Z2434⟩,⟨⟨(R u71 Z721 71),Z3472,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1402,Z4037,Z1402,Z1402⟩,Z1952,(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2813,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z956,Z3758,Z956,Z956⟩,⟨Z1562,(R Z4134 u45 45),Z1562,Z1562⟩,(R Z2194 u59 59)⟩,⟨⟨Z434,Z2911,Z434,Z434⟩,⟨(R u70 Z1091 70),Z3908,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1670 65),Z2356⟩,⟨⟨Z607,Z3310,Z607,Z607⟩,⟨Z1280,Z3983,Z1280,Z1280⟩,Z1837,Z2466⟩,⟨⟨Z769,Z3550,Z769,Z769⟩,⟨Z1439,Z4055,Z1439,Z1439⟩,(R u71 Z1999 71),(R u60 (R u50 Z2658 50) 60)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2839,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z987,Z3791,Z987,Z987⟩,⟨Z1582,Z4161,Z1582,Z1582⟩,Z2228⟩,⟨⟨Z474,(R (R u60 (R (R Z3076 u58 58) u59 59) 60) u188 188),Z474,Z474⟩,⟨(R u7 Z1126 7),Z3927,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1724,Z2380⟩,⟨⟨(R u6 Z642 6),Z3331,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1334,Z3999,Z1334,Z1334⟩,Z1880,Z2487⟩,⟨⟨(R u1 Z804 1),Z3593,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1485,Z4075,Z1485,Z1485⟩,Z2043,(R (R Z2697 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2859,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z3839,Z1019,Z1019⟩,(R Z1613 u64 64),Z2251⟩,⟨⟨Z519,(R u122 Z3197 122),Z519,Z519⟩,⟨Z1168,Z3947,Z1168,Z1168⟩,Z1774,Z2414⟩,⟨⟨(R u70 Z679 70),Z3388,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1377,Z4019,Z1377,Z1377⟩,(R u6 Z1918 6),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨Z872,Z3641,Z872,Z872⟩,⟨Z1511,(R Z4093 u45 45),Z1511,Z1511⟩,Z2117,(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2793,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z3710,Z931,Z931⟩,⟨Z1537,Z4118,Z1537,Z1537⟩,(R u122 Z2163 122)⟩,⟨⟨(R u1 Z370 1),Z2898,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1060 6),Z3886,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1634,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z564,(R Z3261 u125 125),Z564,Z564⟩,⟨(R u57 Z1223 57),Z3969,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1824,Z2440⟩,⟨⟨(R u71 Z729 71),Z3495,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1407,Z4042,Z1407,Z1407⟩,(R u7 Z1967 7),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2819,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z964,Z3762,Z964,Z964⟩,⟨Z1566,(R Z4139 u45 45),Z1566,Z1566⟩,Z2203⟩,⟨⟨Z448,(R u57 Z2926 57),Z448,Z448⟩,⟨(R u70 Z1099 70),Z3912,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1693,Z2360⟩,⟨⟨Z613,(R Z3315 u124 124),Z613,Z613⟩,⟨(R Z1293 u58 58),Z3987,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1842,Z2473⟩,⟨⟨Z777,Z3564,Z777,Z777⟩,⟨Z1454,Z4061,Z1454,Z1454⟩,(R u71 Z2004 71),(R u60 (R u50 Z2662 50) 60)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2844,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z992,Z3805,Z992,Z992⟩,Z1586,(R u60 Z2233 60)⟩,⟨⟨Z493,(R u57 Z3112 57),Z493,Z493⟩,⟨(R u71 Z1139 71),Z3931,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1743 u114 114),Z2388⟩,⟨⟨(R u6 Z650 6),Z3339,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1347 u59 59),Z4005,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1886,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u1 Z811 1),Z3610,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1491,Z4079,Z1491,Z1491⟩,Z2051,Z2721⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z2881 u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1031,Z3861,Z1031,Z1031⟩,Z1617,Z2258⟩,⟨⟨Z526,(R u122 Z3203 122),Z526,Z526⟩,⟨Z1189,Z3951,Z1189,Z1189⟩,Z1780,Z2419⟩,⟨⟨(R u7 Z691 7),Z3417,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1381,(R Z4023 u45 45),Z1381,Z1381⟩,(R u6 Z1924 6),Z2601⟩,⟨⟨Z892,Z3651,Z892,Z892⟩,⟨Z1516,Z4098,Z1516,Z1516⟩,Z2124,(R u50 Z2754 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2762,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z3661,Z898,Z898⟩,⟨Z1522,(R Z4104 u45 45),Z1522,Z1522⟩,(R Z2140 u58 58)⟩,⟨⟨(R u71 Z313 71),Z2887,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z3875,Z1039,Z1039⟩,Z1622,(R Z2270 u124 124)⟩,⟨⟨Z539,(R (R Z3233 u59 59) u64 64),Z539,Z539⟩,⟨Z1196,Z3956,Z1196,Z1196⟩,Z1794,Z2425⟩,⟨⟨(R u7 Z701 7),Z3428,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1387,Z4030,Z1387,Z1387⟩,(R u70 Z1941 70),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2804 u114 114),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,Z3719,Z942,Z942⟩,⟨Z1547,Z4124,Z1547,Z1547⟩,Z2175⟩,⟨⟨(R u65 Z396 65),Z2903,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z3901,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1639,Z2340⟩,⟨⟨Z575,Z3294,Z575,Z575⟩,⟨(R u57 Z1234 57),Z3976,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1829,(R Z2458 u64 64)⟩,⟨⟨Z745,Z3515,Z745,Z745⟩,⟨Z1418,Z4048,Z1418,Z1418⟩,(R u7 Z1977 7),(R u50 Z2651 50)⟩⟩,⟨⟨⟨Z189,Z2829,Z189,Z189⟩,⟨Z980,Z3780,Z980,Z980⟩,⟨Z1572,Z4146,Z1572,Z1572⟩,(R Z2221 u123 123)⟩,⟨⟨Z459,(R u122 (R u121 Z2979 121) 122),Z459,Z459⟩,⟨Z1110,Z3918,Z1110,Z1110⟩,Z1704,Z2366⟩,⟨⟨Z625,Z3320,Z625,Z625⟩,⟨(R u122 Z1313 122),Z3992,(R u122 Z1313 122),(R u122 Z1313 122)⟩,Z1848,Z2480⟩,⟨⟨Z787,Z3574,Z787,Z787⟩,⟨(R (R Z1476 u89 89) u125 125),Z4066,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2033,(R u60 Z2667 60)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2850,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3827,Z998,Z998⟩,Z1598,Z2238⟩,⟨⟨Z504,(R (R Z3179 u58 58) u64 64),Z504,Z504⟩,⟨(R u71 Z1150 71),Z3938,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1749,Z2401⟩,⟨⟨(R u70 Z667 70),Z3376,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4012,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R Z1900 u69 69),(R u50 Z2547 50)⟩,⟨⟨Z845,Z3616,Z845,Z845⟩,⟨Z1499,Z4085,Z1499,Z1499⟩,Z2062,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u50 Z2770 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z916,Z3670,Z916,Z916⟩,⟨Z1530,Z4109,Z1530,Z1530⟩,(R u122 Z2155 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2891,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z3879,Z1048,Z1048⟩,Z1626,(R Z2275 u124 124)⟩,⟨⟨Z556,Z3245,Z556,Z556⟩,⟨Z1204,Z3960,Z1204,Z1204⟩,Z1800,Z2431⟩,⟨⟨(R u71 Z714 71),Z3446,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u60 Z1393 60),Z4034,(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R u70 Z1949 70),Z2630⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2808,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z3746,Z951,Z951⟩,⟨Z1553,Z4130,Z1553,Z1553⟩,Z2185⟩,⟨⟨Z421,Z2908,Z421,Z421⟩,⟨(R u6 Z1077 6),Z3905,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1650 1),Z2346⟩,⟨⟨Z579,Z3304,Z579,Z579⟩,⟨Z1270,Z3980,Z1270,Z1270⟩,Z1833,Z2463⟩,⟨⟨Z761,Z3524,Z761,Z761⟩,⟨(R Z1427 u124 124),Z4052,(R Z1427 u124 124),(R Z1427 u124 124)⟩,(R u71 Z1993 71),(R u60 Z2655 60)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2836,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z984,Z3786,Z984,Z984⟩,⟨Z1578,Z4157,Z1578,Z1578⟩,Z2225⟩,⟨⟨Z468,(R (R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64) u188 188),Z468,Z468⟩,⟨(R u7 Z1120 7),(R Z3922 u45 45),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1715,Z2371⟩,⟨⟨Z633,Z3325,Z633,Z633⟩,⟨Z1324,Z3996,Z1324,Z1324⟩,Z1852,Z2484⟩,⟨⟨(R u1 Z795 1),Z3579,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4071,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2039,Z2692⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2856,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z3833,Z1002,Z1002⟩,(R Z1610 u64 64),(R u60 Z2242 60)⟩,⟨⟨Z512,(R (R Z3184 u58 58) u64 64),Z512,Z512⟩,⟨(R u71 Z1156 71),Z3944,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1768,Z2411⟩,⟨⟨(R u70 Z674 70),Z3384,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4016,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u6 Z1912 6),(R u50 Z2557 50)⟩,⟨⟨(R u50 Z860 50),Z3633,(R u50 Z860 50),(R u50 Z860 50)⟩,⟨Z1508,Z4090,Z1508,Z1508⟩,(R u57 Z2078 57),(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z3703,Z926,Z926⟩,⟨Z1534,(R Z4114 u45 45),Z1534,Z1534⟩,(R u122 Z2160 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2895,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1055 u69 69),Z3883,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1630,Z2317⟩,⟨⟨Z560,(R (R Z3258 u123 123) u125 125),Z560,Z560⟩,⟨Z1213,Z3964,Z1213,Z1213⟩,Z1810,Z2435⟩,⟨⟨(R u71 Z723 71),Z3473,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1403,Z4038,Z1403,Z1403⟩,Z1958,(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2814,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z3759,Z958,Z958⟩,⟨Z1563,(R Z4135 u45 45),Z1563,Z1563⟩,(R Z2195 u59 59)⟩,⟨⟨Z437,(R u57 Z2923 57),Z437,Z437⟩,⟨(R u70 Z1093 70),Z3909,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1673 65),Z2357⟩,⟨⟨Z609,(R Z3311 u124 124),Z609,Z609⟩,⟨Z1283,Z3984,Z1283,Z1283⟩,Z1838,Z2469⟩,⟨⟨Z771,Z3551,Z771,Z771⟩,⟨Z1450,Z4057,Z1450,Z1450⟩,(R u71 Z2000 71),(R u50 Z2659 50)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2840,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z989,Z3792,Z989,Z989⟩,⟨Z1583,Z4163,Z1583,Z1583⟩,(R u60 Z2229 60)⟩,⟨⟨Z477,(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188),Z477,Z477⟩,⟨(R u7 Z1127 7),Z3928,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1730,Z2381⟩,⟨⟨(R u6 Z644 6),Z3333,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1344 u59 59),Z4000,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1881,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u1 Z806 1),Z3596,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1487,Z4076,Z1487,Z1487⟩,Z2045,(R (R Z2699 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2865,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z3840,Z1022,Z1022⟩,Z1614,Z2253⟩,⟨⟨Z521,Z3198,Z521,Z521⟩,⟨Z1181,Z3948,Z1181,Z1181⟩,Z1775,Z2415⟩,⟨⟨Z682,Z3390,Z682,Z682⟩,⟨Z1378,Z4020,Z1378,Z1378⟩,(R u6 Z1920 6),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z873,Z3642,Z873,Z873⟩,⟨Z1512,Z4094,Z1512,Z1512⟩,Z2119,(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2794,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z933,Z3712,Z933,Z933⟩,⟨Z1538,Z4119,Z1538,Z1538⟩,(R Z2165 u105 105)⟩,⟨⟨(R u1 Z373 1),Z2899,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z3895,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1635,(R Z2326 u125 125)⟩,⟨⟨Z566,(R Z3262 u123 123),Z566,Z566⟩,⟨(R u57 Z1225 57),Z3970,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1825,Z2442⟩,⟨⟨(R u71 Z730 71),Z3498,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1409,Z4043,Z1409,Z1409⟩,(R u7 Z1968 7),Z2647⟩⟩,⟨⟨⟨Z141,Z2820,Z141,Z141⟩,⟨Z965,Z3763,Z965,Z965⟩,⟨Z1567,Z4141,Z1567,Z1567⟩,Z2214⟩,⟨⟨Z450,(R u57 Z2927 57),Z450,Z450⟩,⟨(R u70 Z1100 70),Z3914,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1695,Z2361⟩,⟨⟨Z616,(R Z3316 u124 124),Z616,Z616⟩,⟨(R Z1294 u58 58),Z3988,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1843,Z2474⟩,⟨⟨Z778,Z3566,Z778,Z778⟩,⟨Z1456,Z4062,Z1456,Z1456⟩,Z2005,(R u50 Z2663 50)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2845,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z993,Z3806,Z993,Z993⟩,Z1587,Z2234⟩,⟨⟨Z495,(R u57 Z3116 57),Z495,Z495⟩,⟨(R u71 Z1142 71),Z3932,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1744 u114 114),Z2389⟩,⟨⟨(R u6 Z651 6),Z3341,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1348 u59 59),Z4006,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1889,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z821 65),Z3611,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1492,Z4080,Z1492,Z1492⟩,Z2054,Z2722⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z2883 u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3866,Z1032,Z1032⟩,Z1618,Z2260⟩,⟨⟨Z527,(R Z3208 u125 125),Z527,Z527⟩,⟨Z1190,Z3952,Z1190,Z1190⟩,Z1783,Z2420⟩,⟨⟨(R u7 Z694 7),Z3422,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u60 Z1382 60),Z4024,(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u6 Z1925 6),Z2607⟩,⟨⟨(R Z894 u114 114),Z3652,(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1517,Z4100,Z1517,Z1517⟩,Z2126,Z2755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u50 Z2764 50),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z905,Z3663,Z905,Z905⟩,⟨Z1523,Z4105,Z1523,Z1523⟩,(R Z2141 u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2888,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3876,Z1041,Z1041⟩,Z1623,(R Z2272 u124 124)⟩,⟨⟨Z540,(R (R Z3234 u59 59) u64 64),Z540,Z540⟩,⟨Z1198,Z3957,Z1198,Z1198⟩,Z1795,Z2427⟩,⟨⟨(R u7 Z703 7),Z3441,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u60 Z1388 60),Z4031,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u70 Z1944 70),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2805 u114 114),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z945,Z3721,Z945,Z945⟩,⟨Z1549,Z4126,Z1549,Z1549⟩,Z2177⟩,⟨⟨(R u65 Z399 65),Z2904,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z3902,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1640,Z2341⟩,⟨⟨Z576,Z3298,Z576,Z576⟩,⟨(R u57 Z1235 57),Z3977,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1830,(R Z2460 u64 64)⟩,⟨⟨Z749,Z3517,Z749,Z749⟩,⟨(R Z1423 u124 124),Z4049,(R Z1423 u124 124),(R Z1423 u124 124)⟩,(R u7 Z1978 7),(R u60 Z2652 60)⟩⟩,⟨⟨⟨Z190,Z2833,Z190,Z190⟩,⟨Z981,Z3782,Z981,Z981⟩,⟨Z1573,Z4153,Z1573,Z1573⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z460,(R u122 (R u121 Z2982 121) 122),Z460,Z460⟩,⟨(R u7 Z1113 7),Z3919,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u50 Z1705 50),Z2367⟩,⟨⟨(R Z627 u69 69),Z3321,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u122 Z1315 122),Z3993,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1849,Z2481⟩,⟨⟨Z789,Z3575,Z789,Z789⟩,⟨(R (R Z1477 u89 89) u125 125),Z4067,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2034,Z2679⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2853,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z3828,Z999,Z999⟩,Z1599,(R u60 Z2239 60)⟩,⟨⟨Z506,(R (R Z3180 u58 58) u64 64),Z506,Z506⟩,⟨(R u71 Z1152 71),Z3939,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1754,(R Z2404 u45 45)⟩,⟨⟨(R u70 Z668 70),Z3378,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4013,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R Z1901 u69 69),(R u50 Z2548 50)⟩,⟨⟨(R u50 Z849 50),Z3619,(R u50 Z849 50),(R u50 Z849 50)⟩,⟨Z1500,Z4086,Z1500,Z1500⟩,(R u57 Z2067 57),Z2730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u50 Z2771 50),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,Z3689,Z919,Z919⟩,⟨Z1531,Z4111,Z1531,Z1531⟩,Z2156⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2892,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z3880,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1627,Z2304⟩,⟨⟨Z557,Z3246,Z557,Z557⟩,⟨Z1207,(R Z3961 u45 45),Z1207,Z1207⟩,Z1801,Z2432⟩,⟨⟨(R u71 Z717 71),Z3469,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u60 Z1394 60),Z4035,(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R u70 Z1950 70),Z2639⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2811,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z3754,Z952,Z952⟩,⟨Z1555,Z4131,Z1555,Z1555⟩,(R Z2191 u59 59)⟩,⟨⟨Z431,Z2909,Z431,Z431⟩,⟨(R u70 Z1086 70),Z3906,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1653 1),Z2348⟩,⟨⟨Z580,Z3305,Z580,Z580⟩,⟨Z1271,Z3981,Z1271,Z1271⟩,Z1835,Z2464⟩,⟨⟨Z766,Z3545,Z766,Z766⟩,⟨Z1428,Z4053,Z1428,Z1428⟩,(R u71 Z1994 71),(R u60 Z2656 60)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2837,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z985,Z3787,Z985,Z985⟩,⟨Z1579,Z4158,Z1579,Z1579⟩,(R u60 Z2226 60)⟩,⟨⟨Z469,(R (R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64) u188 188),Z469,Z469⟩,⟨(R u7 Z1122 7),Z3923,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1720,Z2377⟩,⟨⟨(R u6 Z635 6),Z3327,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1325,(R Z3997 u45 45),Z1325,Z1325⟩,(R (R Z1874 u5 5) u45 45),Z2485⟩,⟨⟨(R u1 Z798 1),Z3589,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1481,Z4072,Z1481,Z1481⟩,Z2040,(R (R Z2694 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z2857,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1003,Z3835,Z1003,Z1003⟩,(R Z1611 u64 64),(R u60 Z2243 60)⟩,⟨⟨Z513,(R u122 Z3195 122),Z513,Z513⟩,⟨Z1158,Z3945,Z1158,Z1158⟩,Z1769,Z2412⟩,⟨⟨(R u70 Z676 70),Z3385,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1375,Z4017,Z1375,Z1375⟩,(R u6 Z1914 6),(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u50 Z863 50),Z3635,(R u50 Z863 50),(R u50 Z863 50)⟩,⟨Z1509,Z4091,Z1509,Z1509⟩,(R u57 Z2080 57),(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2787,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z3707,Z928,Z928⟩,⟨Z1535,Z4115,Z1535,Z1535⟩,Z2161⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2896,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1056 u69 69),Z3884,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1632,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z562,(R (R Z3259 u123 123) u125 125),Z562,Z562⟩,⟨Z1214,Z3967,Z1214,Z1214⟩,Z1820,Z2436⟩,⟨⟨(R u71 Z726 71),Z3488,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1404,(R Z4039 u45 45),Z1404,Z1404⟩,(R u7 Z1962 7),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2815,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z959,Z3760,Z959,Z959⟩,⟨Z1564,(R Z4136 u45 45),Z1564,Z1564⟩,(R Z2196 u59 59)⟩,⟨⟨Z440,(R u57 Z2924 57),Z440,Z440⟩,⟨(R u70 Z1095 70),Z3910,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1679 65),Z2358⟩,⟨⟨Z610,(R Z3312 u124 124),Z610,Z610⟩,⟨(R Z1291 u58 58),Z3985,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1839,Z2470⟩,⟨⟨Z772,Z3560,Z772,Z772⟩,⟨Z1451,Z4058,Z1451,Z1451⟩,(R u71 Z2002 71),(R u50 Z2660 50)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2841,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z990,Z3801,Z990,Z990⟩,⟨Z1584,Z4164,Z1584,Z1584⟩,Z2230⟩,⟨⟨Z484,(R u57 Z3106 57),Z484,Z484⟩,⟨(R u7 Z1129 7),Z3929,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1741,Z2382⟩,⟨⟨(R u6 Z647 6),Z3335,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1345 u59 59),Z4003,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1883,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u1 Z808 1),Z3598,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1488,Z4077,Z1488,Z1488⟩,Z2048,Z2700⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2872,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z3841,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1615,Z2254⟩,⟨⟨Z522,(R u122 Z3201 122),Z522,Z522⟩,⟨Z1184,Z3949,Z1184,Z1184⟩,Z1777,Z2416⟩,⟨⟨Z686,Z3413,Z686,Z686⟩,⟨(R u60 Z1379 60),Z4021,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u6 Z1921 6),Z2594⟩,⟨⟨Z876,Z3644,Z876,Z876⟩,⟨Z1513,Z4096,Z1513,Z1513⟩,Z2121,(R (R Z2752 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2800 u114 114),Z35,Z35⟩,⟨Z935,Z3713,Z935,Z935⟩,⟨Z1540,Z4121,Z1540,Z1540⟩,Z2170⟩,⟨⟨(R u1 Z377 1),Z2900,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1065 6),Z3897,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1636,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z567,(R (R Z3263 u123 123) u125 125),Z567,Z567⟩,⟨(R u57 Z1229 57),Z3971,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1826,Z2446⟩,⟨⟨(R u71 Z732 71),Z3500,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1412,Z4044,Z1412,Z1412⟩,(R u7 Z1971 7),(R u50 Z2648 50)⟩⟩,⟨⟨⟨Z161,Z2821,Z161,Z161⟩,⟨Z973,Z3775,Z973,Z973⟩,⟨Z1569,Z4142,Z1569,Z1569⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z451,(R u57 Z2928 57),Z451,Z451⟩,⟨(R u70 Z1102 70),Z3915,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u50 Z1696 50),Z2362⟩,⟨⟨Z618,Z3317,Z618,Z618⟩,⟨(R Z1295 u58 58),Z3989,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1844,Z2475⟩,⟨⟨Z781,Z3568,Z781,Z781⟩,⟨Z1457,Z4063,Z1457,Z1457⟩,Z2011,(R u60 Z2664 60)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2846,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z994,Z3823,Z994,Z994⟩,Z1588,(R u60 Z2235 60)⟩,⟨⟨Z496,(R u57 Z3118 57),Z496,Z496⟩,⟨(R u71 Z1144 71),Z3935,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1745 u114 114),Z2390⟩,⟨⟨(R u6 Z653 6),Z3372,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1353,Z4007,Z1353,Z1353⟩,Z1890,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z824 65),Z3613,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1494,(R Z4081 u45 45),Z1494,Z1494⟩,Z2059,Z2723⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z2884 u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z3868,Z1034,Z1034⟩,Z1619,Z2262⟩,⟨⟨Z530,Z3211,Z530,Z530⟩,⟨Z1191,Z3953,Z1191,Z1191⟩,Z1784,Z2421⟩,⟨⟨(R u7 Z695 7),Z3424,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u60 Z1384 60),Z4026,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u70 Z1935 70),(R Z2615 u59 59)⟩,⟨⟨(R Z895 u114 114),Z3653,(R Z895 u114 114),(R Z895 u114 114)⟩,⟨Z1518,Z4101,Z1518,Z1518⟩,Z2128,(R u50 Z2758 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2436731 ok2436731)
