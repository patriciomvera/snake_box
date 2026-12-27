import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1876667 : Store4 := (node (node (node (node (node (lf 1204359) (lf 8265118743802991411352) (lf 3441021) (lf 1204359)) (node (lf 14966841503) (lf 108203214782563847118798918) (lf 16107044904) (lf 14966841503)) (node (lf 991287) (lf 69826572574827) (lf 131955757547606) (lf 991287)) (node (lf 13758980293) (lf 16980476092) (lf 13758980293) (lf 13758980293))) (node (node (lf 1679493) (lf 121510733455565) (lf 16644087928) (lf 1679493)) (node (lf 126455045701766) (lf 62129454227529) (lf 139650057355316) (lf 126455045701766)) (node (lf 103916399665309) (lf 9372026984762366017710) (lf 139653010145376) (lf 103916399665309)) (node (lf 16040714439) (lf 8523817057) (lf 16040714439) (lf 16040714439))) (node (node (lf 1450129) (lf 123710025195735) (lf 16644104312) (lf 1450129)) (node (lf 12685025453) (lf 1925227) (lf 119859250413626) (lf 12685025453)) (node (lf 13624729795) (lf 8121131093) (lf 138554572243056) (lf 13624729795)) (node (lf 1744981) (lf 3416479) (lf 1744981) (lf 1744981))) (node (node (lf 837756402579759250) (lf 1013431976714698912) (lf 125354526933016) (lf 837756402579759250)) (node (lf 132503030849709) (lf 132507057873069) (lf 138551887888456) (lf 132503030849709)) (node (lf 99135754527523827993837576) (lf 2040040) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66526963769431) (lf 3391845) (lf 66526963769431) (lf 66526963769431)))) (node (node (node (lf 1597603) (lf 14967070923) (lf 10201636888) (lf 1597603)) (node (lf 11476967587) (lf 128108608413863) (lf 12080037940) (lf 11476967587)) (node (lf 991285) (lf 132507192090831) (lf 123159932829786) (lf 991285)) (node (lf 14832771277) (lf 8523735135) (lf 14832771277) (lf 14832771277))) (node (node (lf 918828892453732484) (lf 139103053766813) (lf 1105960) (lf 918828892453732484)) (node (lf 129204227498147) (lf 132506789404901) (lf 14362001462) (lf 129204227498147)) (node (lf 139100905971885) (lf 9372022478413690945710) (lf 138553766936676) (lf 139100905971885)) (node (lf 101553901350691461298487312) (lf 1040481) (lf 101553901350691461298487312) (lf 101553901350691461298487312))) (node (node (lf 1220629) (lf 140202833862871) (lf 10201735192) (lf 1220629)) (node (lf 8707709976289488486564) (lf 130857723322570) (lf 128655343566906) (lf 8707709976289488486564)) (node (lf 125907840344261) (lf 7852564565) (lf 139654889193596) (lf 125907840344261)) (node (lf 121510599237829) (lf 3326223) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 12684861595) (lf 7181475939) (lf 138548666662936) (lf 12684861595)) (node (lf 3959857203) (lf 139104127639757) (lf 123159530176596) (lf 3959857203)) (node (lf 128107132035271) (lf 8523849851) (lf 128107132035271) (lf 128107132035271)) (node (lf 53332287332377) (lf 3424615) (lf 53332287332377) (lf 53332287332377)))) (node (node (node (lf 1351813) (lf 53332555817045) (lf 13422862408) (lf 1351813)) (node (lf 99517413499043) (lf 1071984270166769830) (lf 117659824472116) (lf 99517413499043)) (node (lf 105016045559979) (lf 140203907735759) (lf 138553095848026) (lf 105016045559979)) (node (lf 8707854109071898132676) (lf 17114710206) (lf 8707854109071898132676) (lf 8707854109071898132676))) (node (node (lf 1695879) (lf 8265136760400524181660) (lf 14228185172) (lf 1695879)) (node (lf 129205167022243) (lf 136904835915977) (lf 15704342582) (lf 129205167022243)) (node (lf 1135011022027194524) (lf 132507057856721) (lf 136354877866086) (lf 1135011022027194524)) (node (lf 8265082710607389065360) (lf 8389533793) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 963857191810515078) (lf 140202699612319) (lf 15033573472) (lf 963857191810515078)) (node (lf 16040468655) (lf 130857655943338) (lf 139650460008506) (lf 16040468655)) (node (lf 8412670170696942895236) (lf 8523800679) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 122610110881991) (lf 3375445) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 12684861589) (lf 107598678058756990325784612) (lf 13422362664) (lf 12684861589)) (node (lf 12617949332) (lf 139104396091565) (lf 136353669906516) (lf 12617949332)) (node (lf 1663051) (lf 8523833403) (lf 1663051) (lf 1663051)) (node (lf 136904298930391) (lf 3482023) (lf 136904298930391) (lf 136904298930391)))) (node (node (node (lf 1368199) (lf 123709890978005) (lf 15301910628) (lf 1368199)) (node (lf 1026915284114751620) (lf 57731273498665) (lf 128654940913716) (lf 1026915284114751620)) (node (lf 104466222637210) (lf 140203773485231) (lf 128657893703776) (lf 104466222637210)) (node (lf 16040730831) (lf 8523849841) (lf 16040730831) (lf 16040730831))) (node (node (lf 927837191354318982) (lf 69825498701915) (lf 15301927012) (lf 927837191354318982)) (node (lf 11879686315) (lf 136905372803273) (lf 17046683702) (lf 11879686315)) (node (lf 139650796044462) (lf 1085498367650955440) (lf 136355146301546) (lf 139650796044462)) (node (lf 1761475) (lf 991345) (lf 1761475) (lf 1761475))) (node (node (lf 120407194837147) (lf 9371954918370892693662) (lf 109961363914776) (lf 120407194837147)) (node (lf 12819226791) (lf 68726792478821) (lf 125357748158536) (lf 12819226791)) (node (lf 7896134315035445444742) (lf 7986798647) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 48934106603593) (lf 3359063) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 12819112095) (lf 129757943210180) (lf 15033172008) (lf 12819112095)) (node (lf 450613) (lf 9298240007368015970476) (lf 123159664394326) (lf 450613)) (node (lf 129207314768067) (lf 8389501021) (lf 129207314768067) (lf 129207314768067)) (node (lf 136904298930377) (lf 3473779) (lf 136904298930377) (lf 136904298930377))))) (node (node (node (node (lf 1335431) (lf 122610379350219) (lf 3383707) (lf 1335431)) (node (lf 725166411895472272) (lf 108203214782563847118798886) (lf 16643981352) (lf 725166411895472272)) (node (lf 8120623145) (lf 69826572574823) (lf 136353804124246) (lf 8120623145)) (node (lf 14832738507) (lf 16980345020) (lf 14832738507) (lf 14832738507))) (node (node (lf 1417373) (lf 139103053766869) (lf 16912523388) (lf 1417373)) (node (lf 126455515504774) (lf 62129454227497) (lf 12482723894) (lf 126455515504774)) (node (lf 139100906021045) (lf 8855513644349823500462) (lf 126459138850916) (lf 139100906021045)) (node (lf 16040845519) (lf 1040505) (lf 16040845519) (lf 16040845519))) (node (node (lf 1712273) (lf 123710025195727) (lf 16912449543) (lf 1712273)) (node (lf 12684992677) (lf 109412288176133265261609034) (lf 123157785346106) (lf 12684992677)) (node (lf 1663171) (lf 8389566565) (lf 139654083887216) (lf 1663171)) (node (lf 12544308438262711230532) (lf 3482023) (lf 12544308438262711230532) (lf 12544308438262711230532))) (node (node (lf 981871590655615122) (lf 1013431976446263456) (lf 126454038577176) (lf 981871590655615122)) (node (lf 97318457409680) (lf 139104127639781) (lf 139651399532616) (lf 97318457409680)) (node (lf 99135754527527676485877768) (lf 2040024) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 53332287348761) (lf 3457381) (lf 53332287348761) (lf 53332287348761)))) (node (node (node (lf 873787397950718084) (lf 14967070875) (lf 1089576) (lf 873787397950718084)) (node (lf 11476983971) (lf 130857454854342) (lf 102266661453876) (lf 11476983971)) (node (lf 3557105689) (lf 132507192090799) (lf 125358956118106) (lf 3557105689)) (node (lf 15906513101) (lf 14093884496544902529118) (lf 15906513101) (lf 15906513101))) (node (node (lf 9961593105864873607174) (lf 139103322218701) (lf 12080701492) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 136904835916005) (lf 15033172022) (lf 129205167038635)) (node (lf 139100905971869) (lf 1974385) (lf 139653278580836) (lf 139100905971869)) (node (lf 132506252353743) (lf 8389599345) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 46732801155093) (lf 140202833862863) (lf 1187880) (lf 46732801155093)) (node (lf 1433647) (lf 130857723322538) (lf 131953878499386) (lf 1433647)) (node (lf 125908377215173) (lf 7852564533) (lf 125908377215173) (lf 125908377215173)) (node (lf 121510330671253) (lf 3375433) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 14832345243) (lf 7181492323) (lf 12080021544) (lf 14832345243)) (node (lf 3959873587) (lf 139104127639725) (lf 125358553464916) (lf 3959873587)) (node (lf 128107132035269) (lf 8389615723) (lf 128107132035269) (lf 128107132035269)) (node (lf 48933972287513) (lf 3457383) (lf 48933972287513) (lf 48933972287513)))) (node (node (node (lf 1613957) (lf 68725987057755) (lf 14228168788) (lf 1613957)) (node (lf 125905692565667) (lf 130857387475110) (lf 123157382692916) (lf 125905692565667)) (node (lf 105016045559963) (lf 140203907735727) (lf 139652607492186) (lf 105016045559963)) (node (lf 6376005711) (lf 17114579134) (lf 6376005711) (lf 6376005711))) (node (node (lf 1433759) (lf 9298167940976408625308) (lf 14362402902) (lf 1433759)) (node (lf 837765199746654370) (lf 136905372803301) (lf 16107044918) (lf 837765199746654370)) (node (lf 140200551866543) (lf 1085498367919587536) (lf 138553901154406) (lf 140200551866543)) (node (lf 1761493) (lf 1024113) (lf 1761493) (lf 1761493))) (node (node (lf 720660063086346376) (lf 140202699579599) (lf 16912449553) (lf 720660063086346376)) (node (lf 11745452199) (lf 1941613) (lf 116561655005256) (lf 11745452199)) (node (lf 8412670172895966150788) (lf 8523800663) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 999917878962077846) (lf 3391829) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 14832345237) (lf 130307766132933) (lf 14227767336) (lf 14832345237)) (node (lf 12148048020) (lf 139104127590605) (lf 138552693194836) (lf 12148048020)) (node (lf 120410416455883) (lf 8255266907) (lf 120410416455883) (lf 120410416455883)) (node (lf 136903762043081) (lf 3359091) (lf 136903762043081) (lf 136903762043081)))) (node (node (node (lf 1630343) (lf 123709890977997) (lf 15436128358) (lf 1630343)) (node (lf 1026919682631049348) (lf 62129454243913) (lf 131953475846196) (lf 1026919682631049348)) (node (lf 103366643761306) (lf 140203773452495) (lf 131956428636256) (lf 103366643761306)) (node (lf 13893198023) (lf 8523849825) (lf 13893198023) (lf 13893198023))) (node (node (lf 663569) (lf 69825498701911) (lf 15436144742) (lf 663569)) (node (lf 11611234469) (lf 1117024664621465828) (lf 109963645616186) (lf 11611234469)) (node (lf 139650796044446) (lf 1085497268139327664) (lf 138554169589866) (lf 139650796044446)) (node (lf 1761427) (lf 991329) (lf 1761427) (lf 1761427))) (node (node (lf 120409073885339) (lf 1843297) (lf 116558433779736) (lf 120409073885339)) (node (lf 16040452263) (lf 68727060930661) (lf 126457259802696) (lf 16040452263)) (node (lf 8486430125394151096454) (lf 7986667575) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66526426882133) (lf 3408215) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 14966595743) (lf 129757943210148) (lf 15301640232) (lf 14966595743)) (node (lf 3691421737) (lf 9298226494919463764140) (lf 125358687682646) (lf 3691421737)) (node (lf 981897982156300482) (lf 14020088513050675347548) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136904298930329) (lf 3506547) (lf 136904298930329) (lf 136904298930329))))) (node (node (node (node (lf 1597575) (lf 14832853195) (lf 3408255) (lf 1597575)) (node (lf 1008894837821505680) (lf 108203214755541699262988326) (lf 16912449576) (lf 1008894837821505680)) (node (lf 434217) (lf 69826438324327) (lf 138552827412566) (lf 434217)) (node (lf 15906480331) (lf 139104060407996) (lf 15906480331) (lf 15906480331))) (node (node (lf 1679517) (lf 121510733455517) (lf 17046741118) (lf 1679517)) (node (lf 102816082665643) (lf 57731139051561) (lf 13422362678) (lf 102816082665643)) (node (lf 139100906021037) (lf 9372026984762365821102) (lf 128658162139236) (lf 139100906021037)) (node (lf 8781650092566125297862) (lf 8523751521) (lf 8781650092566125297862) (lf 8781650092566125297862))) (node (node (lf 10134659219) (lf 140202833862875) (lf 16912539772) (lf 10134659219)) (node (lf 15906218149) (lf 131407546245323) (lf 125356808634426) (lf 15906218149)) (node (lf 1613893) (lf 8389566549) (lf 138555109113976) (lf 1613893)) (node (lf 12544200349672429617172) (lf 3514795) (lf 12544200349672429617172) (lf 12544200349672429617172))) (node (node (lf 10805813403) (lf 1013430876934635680) (lf 131951596797976) (lf 10805813403)) (node (lf 131953275011216) (lf 130307900350669) (lf 117661971955796) (lf 131953275011216)) (node (lf 128106595147973) (lf 16712007896) (lf 128106595147973) (lf 128106595147973)) (node (lf 53332287332425) (lf 3359079) (lf 53332287332425) (lf 53332287332425)))) (node (node (node (lf 1122437) (lf 999920078253801626) (lf 12080685108) (lf 1122437)) (node (lf 93469629776035) (lf 130857454854310) (lf 109963242962996) (lf 93469629776035)) (node (lf 335897) (lf 140203907735783) (lf 126458467762266) (lf 335897)) (node (lf 14832738501) (lf 140203773386943) (lf 14832738501) (lf 14832738501))) (node (node (lf 1302663) (lf 139103322218653) (lf 1105974) (lf 1302663)) (node (lf 102816082649251) (lf 128108608659657) (lf 15301640246) (lf 102816082649251)) (node (lf 851282596235411612) (lf 132507192107241) (lf 128658296356966) (lf 851282596235411612)) (node (lf 123709085556937) (lf 8389599329) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 7822122132367603810436) (lf 140202699612375) (lf 12080783412) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 1071986469458493610) (lf 136351925076026) (lf 11879702699)) (node (lf 7822338331541218279556) (lf 7852433461) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1761367) (lf 3490121) (lf 1761367) (lf 1761367))) (node (node (lf 12684894365) (lf 107598678076773038304280644) (lf 442408) (lf 12684894365)) (node (lf 1482805) (lf 139104396091621) (lf 126458065109076) (lf 1482805)) (node (lf 128107668906181) (lf 8389615675) (lf 128107668906181) (lf 128107668906181)) (node (lf 53332287234073) (lf 3506535) (lf 53332287234073) (lf 53332287234073)))) (node (node (node (lf 1122439) (lf 68725718605909) (lf 14362386518) (lf 1122439)) (node (lf 125906229436579) (lf 1908841) (lf 125356405981236) (lf 125906229436579)) (node (lf 105015911211163) (lf 140203773485287) (lf 125359358771296) (lf 105015911211163)) (node (lf 14027448523) (lf 140203706269886) (lf 14027448523) (lf 14027448523))) (node (node (lf 1695903) (lf 1826911) (lf 14630838362) (lf 1695903)) (node (lf 1053937981860438178) (lf 132506789388489) (lf 16643981366) (lf 1053937981860438178)) (node (lf 140200551866527) (lf 1085498367919587504) (lf 139653412798566) (lf 140200551866527)) (node (lf 1794261) (lf 1024097) (lf 1794261) (lf 1794261))) (node (node (lf 972865490711134344) (lf 140202699579551) (lf 10200875032) (lf 972865490711134344)) (node (lf 12819226795) (lf 62129722712165) (lf 117661166649416) (lf 12819226795)) (node (lf 8412670172896167501956) (lf 8523800631) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1777753) (lf 3473749) (lf 1777753) (lf 1777753))) (node (node (lf 14832607389) (lf 130307766132901) (lf 14362001448) (lf 14832607389)) (node (lf 103366241058964) (lf 139104127590573) (lf 139652204838996) (lf 103366241058964)) (node (lf 129207314784459) (lf 8255266875) (lf 129207314784459) (lf 129207314784459)) (node (lf 136903762043033) (lf 3391859) (lf 136903762043033) (lf 136903762043033)))) (node (node (node (lf 40134926082057) (lf 139103322218715) (lf 15704563818) (lf 40134926082057)) (node (lf 56628540153895) (lf 62129454243881) (lf 136351522422836) (lf 56628540153895)) (node (lf 104466155389082) (lf 140203773452463) (lf 136354475212896) (lf 104466155389082)) (node (lf 16040714443) (lf 1040509) (lf 16040714443) (lf 16040714443))) (node (node (lf 1187977) (lf 69825364451415) (lf 15704580202) (lf 1187977)) (node (lf 12684992683) (lf 1080992019110461640) (lf 116560715481146) (lf 12684992683)) (node (lf 139650795946142) (lf 974899) (lf 139653681234026) (lf 139650795946142)) (node (lf 1794243) (lf 925793) (lf 1794243) (lf 1794243))) (node (node (lf 120409073901723) (lf 1013431976714764496) (lf 117657945423896) (lf 120409073901723)) (node (lf 16040583343) (lf 139104396091627) (lf 128656283091016) (lf 16040583343)) (node (lf 8486466154191170060422) (lf 2039929) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 48934106603545) (lf 3473751) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 12819095707) (lf 127558718357668) (lf 15435874344) (lf 12819095707)) (node (lf 450601) (lf 1957999) (lf 126458199326806) (lf 450601)) (node (lf 1053955576194228418) (lf 139104127525053) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 136903761928345) (lf 3449251) (lf 136903761928345) (lf 136903761928345))))) (node (node (node (node (lf 1335443) (lf 14832853147) (lf 3441023) (lf 1335443)) (node (lf 11208532131) (lf 108203214782563847118569510) (lf 17046683688) (lf 11208532131)) (node (lf 434201) (lf 140203907735787) (lf 139652339056726) (lf 434201)) (node (lf 14027432133) (lf 2089087) (lf 14027432133) (lf 14027432133))) (node (node (lf 1679533) (lf 139103053766861) (lf 10201653272) (lf 1679533)) (node (lf 102815948431523) (lf 62129453998121) (lf 14227767350) (lf 102815948431523)) (node (lf 139100906021021) (lf 9372026984762097385646) (lf 131956697071716) (lf 139100906021021)) (node (lf 62128917192777) (lf 1040497) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 10403094675) (lf 123710025195679) (lf 17046757502) (lf 10403094675)) (node (lf 15906349229) (lf 131407411765419) (lf 126456320278586) (lf 15906349229)) (node (lf 55531042054213) (lf 8389566517) (lf 139654620758136) (lf 55531042054213)) (node (lf 12544308438262711230484) (lf 3383707) (lf 12544308438262711230484) (lf 12544308438262711230484))) (node (node (lf 10537361557) (lf 6913040483) (lf 136349643374616) (lf 10537361557)) (node (lf 3691421747) (lf 130307900350637) (lf 119860995244116) (lf 3691421747)) (node (lf 119311039013063) (lf 16712007896) (lf 119311039013063) (lf 119311039013063)) (node (lf 66526963769429) (lf 3408231) (lf 66526963769429) (lf 66526963769429)))) (node (node (node (lf 1220741) (lf 1810525) (lf 1089590) (lf 1220741)) (node (lf 1351717) (lf 127558852591782) (lf 116560312827956) (lf 1351717)) (node (lf 991273) (lf 132507192058031) (lf 128657491050586) (lf 991273)) (node (lf 15906611405) (lf 17114710238) (lf 15906611405) (lf 15906611405))) (node (node (lf 1433735) (lf 139103053717661) (lf 13422878792) (lf 1433735)) (node (lf 129205167055019) (lf 136905372803303) (lf 15435874358) (lf 129205167055019)) (node (lf 1135011022429847708) (lf 132507192074449) (lf 131956831289446) (lf 1135011022429847708)) (node (lf 132506252353741) (lf 1024121) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 7822230220957683957892) (lf 140202699612367) (lf 1187894) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 129758144315562) (lf 138550948364346) (lf 12819243183)) (node (lf 8412634141899923931268) (lf 8121147447) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12618104422856315822150) (lf 3342673) (lf 12618104422856315822150) (lf 12618104422856315822150))) (node (node (lf 14832378013) (lf 107598678076773038304280612) (lf 12482723880) (lf 14832378013)) (node (lf 12617949348) (lf 139104396091597) (lf 131955623329876) (lf 12617949348)) (node (lf 128106595131529) (lf 8523833451) (lf 128106595131529) (lf 128106595131529)) (node (lf 136903762043093) (lf 3441003) (lf 136903762043093) (lf 136903762043093)))) (node (node (node (lf 1237127) (lf 68725987057749) (lf 15033475168) (lf 1237127)) (node (lf 125906229502117) (lf 57731273498697) (lf 126455917625396) (lf 125906229502117)) (node (lf 104466222637226) (lf 140203773485263) (lf 126458870415456) (lf 104466222637226)) (node (lf 14027448519) (lf 8523849849) (lf 14027448519) (lf 14027448519))) (node (node (lf 1695919) (lf 53332690034775) (lf 15033491552) (lf 1695919)) (node (lf 1053944579064430763) (lf 136904835899593) (lf 16912449590) (lf 1053944579064430763)) (node (lf 105015844126878) (lf 1085498367919390896) (lf 131957099724906) (lf 105015844126878)) (node (lf 1794263) (lf 8121098337) (lf 1794263) (lf 1794263))) (node (node (lf 972865490711117960) (lf 8265145767599913156766) (lf 10200989720) (lf 972865490711117960)) (node (lf 16040452267) (lf 68727060930667) (lf 123158724870216) (lf 16040452267)) (node (lf 56630687899719) (lf 7986798679) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332287348821) (lf 3490133) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 10805829787) (lf 128108474179749) (lf 14630469672) (lf 10805829787)) (node (lf 103366241058964) (lf 8855504637150434525356) (lf 119861129461846) (lf 103366241058964)) (node (lf 129207314800843) (lf 8255135803) (lf 129207314800843) (lf 129207314800843)) (node (lf 136903762026649) (lf 3424627) (lf 136903762026649) (lf 136903762026649)))) (node (node (node (lf 900799099506311300) (lf 123709890977949) (lf 16107217008) (lf 900799099506311300)) (node (lf 127005338427555) (lf 57731273269289) (lf 138550545711156) (lf 127005338427555)) (node (lf 103916399665325) (lf 9372026984762366017742) (lf 138553498501216) (lf 103916399665325)) (node (lf 14966972615) (lf 8523817073) (lf 14966972615) (lf 14966972615))) (node (node (lf 1319057) (lf 69825364418591) (lf 16107233392) (lf 1319057)) (node (lf 15906218155) (lf 1117024664621465800) (lf 117660227125306) (lf 15906218155)) (node (lf 13624713411) (lf 13651140118578578866226) (lf 136355548954736) (lf 13624713411)) (node (lf 1794195) (lf 3350935) (lf 1794195) (lf 1794195))) (node (node (lf 120409073868947) (lf 8302034753247350751392) (lf 123155503644696) (lf 120409073868947)) (node (lf 8781505959783715651750) (lf 132507057873101) (lf 131954818023496) (lf 8781505959783715651750)) (node (lf 99135754527527676485877828) (lf 16712007896) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 53332287348809) (lf 3375461) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 12819095703) (lf 129757741613220) (lf 15704342568) (lf 12819095703)) (node (lf 450585) (lf 62129856929895) (lf 128657222615126) (lf 450585)) (node (lf 5436448837) (lf 16980476124) (lf 5436448837) (lf 5436448837)) (node (lf 9150593986187843240136) (lf 3416479) (lf 9150593986187843240136) (lf 9150593986187843240136))))))
set_option maxRecDepth 524288 in
private def p1876667 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf5e216800a87ab111400543c7886e002a1e0c44100150df6223800a869710f4005433f885e002a170c42b00150a96213800a853310ec00542718872002a137c429001500be017800a805b00b4005401b8036002a00cc019001500c6018800a83430ff40d0416987fe05a20aec40302b906a61fd833e83430fdc19f415d87e60cfa0acc3f9067d05461a48270829b099c1ea404b852e012a076c349078d00ee01d81a88087010c076401380261362072c0130549038e00d8158809b006c0ae401f8026054200ac015003d003e007804c809f003c02740418082038a041c04101c900fe01f80828147006c0d040518032028a00bc01700a1026e009814c8023004404d4085807e0212050c0190141054e0098152829f004c0a741558026055204cc011013109560c0859084a7004c2bd424985be0b84014422f817e02d2109c21309cd07d619a818b067107be045811683a7074c1aa835b0a0d074e2548353097104ee29a835309f904e609d803302710746115822d005106c601280270259062607980ef00e20132076c18b0361012e133857c8043008421680fd08510086129844b07ae112c0f9825303a2012c0db855900420c4c067838f049216bc0ad8189066e0b7414a80ed0912103c25284ab07c604ac1c1822f041e129c0f2826e81db112c129855901da06ce07e846e81db112c0f9825303a206dc0108313019e0e3c12485af02b6062419b80eb01fa03b20b4c3f5067d03b616e82d3036603b20adc2b3016f12b407e847a8043112c12981d103e600e412a807f0372056c0e981f500420d8415981ee8043094c225803904aa074403f81f30372056c0e981f503aa06cc03c81690ab2008422d810d08e5008622581f303a206dc129803904aa0e3c1f2859f06960a64051859d05fa0d241b0832d070201d41188021004e152c05b808d011e09c40a384db09ba12ec23884a506b202741e0858284df0d242ce82d306fa0bbc118807301ea023c138826f028e0f7c26d84dd09761294201835907e6160a1a5c20f0b3d07be230810d08f5071e07e845681db0a64239834908ed012e0db81d10abe0d2c025843901d30acc1b0404b84a6112c1eb81d10abe0d2c129844b0ab216ac07681d503de07d41c18381041e0bb4291850b0a4a13142d384eb08c209ac074804b038e0f4420183f307e20d6425641d184a6112c186859b0ada0abc1c8825503a20a442b7c0190add157e129844b05ba0c1c1c083910b5a04442ac82cd000a15e21a5c25308960d2c0f7855f0b550d2e129844b06960b4c1c080ed0abf10d42d985a08697094c0f9844b0b4a0d2c21ac31302660e421a5c34b0b4610d42d0425384a6155a21ac59d087610bc21a843d086210b414b855e8b4b16ac0f781f301da0e0417682dd05a6161414c85a48b5707cc076838105da0b74169856d06be0a54196838f049a16aa0f9c1f303e103b60db85b100ea112c2d6831106260c3407680270b6600e412a839300f201fc0b481b3046116ce082842881db16c403a80ed025916c62cf85ac8b4703a407385a28b5b16b41b045af866a0ce417781b08b5b112c1c8838f04a60954124824d052a0abc15982b9031204dc067833705a60b742d5c1b30b4b169c2d285a981d2039c25145a7869a0d2c27545a58b4a03e425645a5820a11de236859d08fa11c423b847f08e6157e1ac81470abe09b41e183f883130cc40d8818906fd168e251842d0b4300e42ac82550725167e1bf832d06c1050e106814302f9167613382690a59164609f817c87ab0a041e4826c839f0cfc2c881ce84e3070c1ea827087bb0d5c1ee459b861a0e3a1eec1cf05020fac1ee459985fe09ac140459783ea0d8a2cac56707a1164e04e833f07830a0c1e083f487d30ff41f4459187b60ffc1fa43c786ae055c0a381cf078e070a2c7c1bf00c1163610e83828b170c14140444b889603f4227458982ae0a122c3c3050505161615783608b070dd4075833e82bf0f2c0af4581828e09b22bfc157039d15f60a3826d07aa070a2bdc13f0302054a117c383070208bc1f1430f861e027c14645798ab605ea26cc18d02990a960c6815285470a942bc8471054613622bcc2a7054211ea2bbc30f06710a9629384df054a120214cc29909b60a9423e4299852e0a642384555845215522bac0c300510f96183838e8793159c1ef43bf82ae0a02015c02b077e0f221e5c3e508060f2a2b9c05f02390f8e17783e28ae30c6c1c743d787220f5c1c9456f81b200e22b6c2af06bd0fc61a6855e87c30ffc1f043e385e200a20f8c2b906bd065e17a802882d307c4124826303a606e40cb835f02d2056a1e0c3c107cd0f5e12a831300710f161e283d687ab0f8c1f883d487a70ffc1e9456b85560d7a1e6c3c5079915a617183808acf100c1f24565831a00a22b1c349028e09c22b0c1fb06c5157e1b9833e8ab7060c2ad41a18342037401c455d830a02fc014455b830a0dfa2acc135026600e22abc311071d0fae1f883ea87b30f6425543c387860f8a1ecc0fd08f10f1e1ec83c707a1155611380288aa7049c17442eb85fe0a0a0f3c1e70a390ba617582e9005115460a384d68a9f0d5c140454d827e0b222a5c1b90376002a0f3c10109550786080810f821e11b2084c101021212220edc54b03b613940f084e883b7079c0ed84f88a9713c428181d70a39) (ReplayFast.packedGroup 6 0xd8a0f1c343068a13aa0eec3e103ba116c0f184e883bb075c0ee845e87c313e427281e908b90546297852709de146c133821702a10a26144835b06b213f2144c4d9095105ce08981730aba0e12089c20d02260e120d2c3e104ee093c01b857100a2023408a820d033a0e3a026c2770012026c0c08187041a069408a804d051202321f0c24f0ae20aea1dbc3e10a8215141db851e8b6b06d40a9801f030e05940d245b385960b7c12483d3823e0f4a19fc003067d1666135859885e304a41788380869f0ebc1ce8546821f0d3c08745b186260e422d7c3ab0a8516b60678336867f0004002833e8b57068c04080dd00051306002800100060f5a137c1bd037e09ba132c36106c607f415e407b84ca01ec12e437386ea0dcc26045a581d612a2177c38306fe0bbc226457b812204a407a455f863a0e422aec127024a00a2225c44b0abd01c622580708ab3112c2bd422d889608b22aac44b0ab9102e225840a889b112c22641978896065a173c44b05cd1096225842484f7112c13d442b889610aa001c44b000500062258000800b112c00241d188960742124c44b04910f8e22583e28aa7112c2aa445588961562051c44b014500a6225802885d3112c174444f8896154a031c11b022e01f40314429889610a400080050006006c14842cd85ba0b32110c44b044a088401440f78896113407b8380886f112c002843680970b64025411f8896047a07bc0c501ed10e6225800508710f861f083ab075a146a1f0c51d076214fa059c2cf0592035c05943a38896089c114844d08490a16225844f06fd066e1d1854482f7027414f82848283066c0a0817a872b0c741ca43db855a0a321e9c05b02350e2601a803702790de6182849884db051c0ec826708aa09b41ed417982f2038a1a9c14703b20d4c1338157052e09b41ed83e708aa0e24140426d87c20f4c13683790385122e0a38157052e053220ac1d90095085620a848a80ff01fc09b4213842613a410a85088b3310cc2cc45a381fa12122d0c0dd0645162e2258003000a00041e040db81b610a6225842889b30d5c25743fb853a1362160c2c107f50c861a8858a80cf112c0338028863f0c7c01b832089b30d6426c457f869215fa1fdc34307f5162e135858a88a30a6c22842a184d20a822cfc3150525152e044854a8b27112c0018001000a09ba2c8c44b0002001400183f48adf112c2b74429800610a22c3c007012a06222c1c0890131160609183848aff0f4c0e14011802202322bec2dd06fd15e609e808b023915d602f811a85430d241508574808b03ac219401780aa015c022801681e702c4167407181e603bc03885788af703bc08fc11f024200a22bcc0c7005115d616a85808acb06fc0de83c68abf063c03a8028845b157411681d107c604941c0455d87060dfc09383e2889f0ba409583828893113c0018001000a0f1a1d1c3af07461522138c449000600140008270888f05b4009440b8816111a226c40b0899065e205819685cf102c17344258816109213dc40b04f510ae205842a8853102c214402f881600ba016c40b005900c620580308033102c00c401b8816006a1fac40b07e9074620581d08493102c1244189881606221f1c40b07c5155620585548ab3102c2ae4029881600a2174c40b05d1154e20585528a9f01a4030454b817602ca031c06b00c5142e03980f089ef0c541c844e78732002a222c09d0889136617f826b0b25103e12283928817102c07e840e88a3055c135845089130a3414984778562038a237c26b07b9118603e813688ab0d5c2bf445185fe153a173c2e705ca00a217dc02500460bea1e5c3cb02c51136094812b0051111e1c0837f025204ac2b2427b87020dfc13d80750ae911161f382828883046405e811c845f046408d80d5045d01ee03d803e87870f0c13643c588a2000c000837c85d709ac17541a9878a06a21e1c3c302b1065e1798196887f09ec13f82b7013510f6171838488771134000800500060a62109c217042510e60018014886f000c1a5443387d60562218c105083d10be24d8303092d10ae1c1838105ea1552082c10508550d960fe8364885b041c22a442b81f211b2214c00500020062213c2e704fd0aa6154827a884b0ba41c04423813a0ff2118c0750461077e0ef84e903b2135a0efc1d703be134a210c487020a128220fc46b083b03f4244441b82ae0f7220cc2ab06c1105e24f8105090907de0fb8362882b03ac2444413821208ee2418105093908e620982390a1208f427c4239847208ec27b44138a42141c11b851288230d2c08083c6881b12c416c84ac8813035c06d808c8807027c14943ff86da0dac26443fd84d60d442c342d785ae14f416c852a85af14f416b852a87f7167416c826c87f30b8401c82d784d209b201ec2d70a6e0b64293400d807a00321fbc1c708da03fc22a41c7821a071a16bc2d705b614921fac01b00320a4a1f9c0f301e2030c04c436585620d921f8c2b706c9012e1a4804a81db0764076400b883e002a1ebc41507e50f5620983f0878f103c1eb43c188460f521bec417078d0d2e21083c0867f10941be42e1883a0d2a152c411067d0a6620682e084e31024152426f88360a6201cc41904e10056205826e801b003400a4005800a00e2001c003007100060008038801710fc00543f38866002a1f8c4310015)) (q (ReplayFast.packedGroup 6 0x2a400b813500ae052c0068219044a02140e5818d04ee040a02bc011002e08640248225026a021411081cb015206340a7816f0206015c06180f082070e1402bc05706dd02f61d783b50a39005e008804901ca004c15a8017017a087402640bd81ca0edc2a981250855005e00880e500260ad40b78277015201240db818d002e08742ac834f02120d6200bc135031a06fc10380bd07fe005a05ec18d023e01cc08d802900df029c208401784660dbc0378016815307242234049820609dc008818d037a012402ac1b5087d01260248103002206340de8055043e086410e802900260ad40df8205059e02a41a583c10756002a02ac1bd036a0124081827700220634009844702de02f419e813700fe01e402a836e817b081403982cf046600a405e856883b7076c1d483a70a35076e29083bd0a85071610f802882730e9409c40f5820a1232024c1bd009101ce039807501e9043e1b4849a809306d4081827700220a5400982ad056a063421f820f028a06dc087838d0aa608740ed843d009207842788539090614c425a853f038a165415d443d837e078427884cd0a72120c29884b50a7e0d2c1ba80eb07f615ec1a6849c87ff102c08483f98a3a0ef429f43ad89de0ef4274438d831a10fc12ac255075e0d661d9853e84ab15141dc8540841303742d64115873a0ea428f41118b4612da081c1b5002206f4072410181d60f0a008c10306b2095408081b50021040621e8125024e04440148181059d0046081833d00220404040813c82030044081825504ee0d640de811502ea04fc21f82b5009900460818011071a0824164401186b204d40818255067a09dc00881bd037e045401883c702ea10fc0804385823e03d216ac4b301f2126a12ac1b506b2040c008825300fa06fc08a825505920e340d1800505aa0b3c088838485ab007c01882d505720ac4193425581ba15340174115841a04541674241837e00b2081c37f002209040aa825502060acc0df8265000a162c1cdc3b30015040e008835902aa040c12a813c820704cc12a81bf04ca040a080c101086d0d1e1a384f3069a127a1a3c347068a123a16ac39b04860cfc002800105aa162a1cfc3250b210e5e1cb84f4809b01342a48545073e150209fc181027e026a1d2c3b309d50e5e27181d90a0d0bfe29e84e30a86141c29a815704d60bfc1ee41b38366128a1bcc1bd037e0b1c1e04255806a095403e436f8212119c083849c86b300440de81bf02aa00b409b4241836a09021aac379092d05360ab814c86a314ec1828532858f0ecc1da851a84830dfc1208011058d0bae0f284f8820710dc224810308710b561cb834a858f078c129807d028a0a541328449000a00042c5801f05c200e40db82d909820fe41ad83df0ace0ebc21b82b90562002c21c8593057702741754265837a06fc0184241802205520e9c1d306e20dbc26441d389a20dd429e404d809a151c1cc853e82d715041de851e82cb0ffc26783750a7505560de81bf005d05460b5818702a904be0128027025d04e61208548821b0aec25c83590a6900460da8010809b0e5c2d7403d807a0b542944011809a0024086801104ee044c09c800300ba0204106825502ea02c404d82cb055a0ad4193413981b202b40464113826604d40014011821a01340048145052a054c129801f004e061c079816d02ca044c04085ab000615bc05681330806054415c801103c604e416381d304830e9c2a041d3873213aa09cc13903a60994120846e85ab14ec16a854082a3020400180cf02a100462c0801082a316ac0a841138226083402e8003026605cc15c825d05af16dc1d242c7890e152429a853d0a8612e416b809d07be159c175419b894e03f4239413989b2066a086c04d08a2043413b82ad075a095419e8003010204e419e8051011a0b1c1c7433d81ba0354165410d809a11440b58165001205140a9825300fa00941d6800301ba0b2408681388337066c2a4426584ca0aee1a88355095d099619e84870a6a14f41fd84b882a30cdc15d410d800e01841068003019e0374122824d066e100c1bf81e30a4a0a240478295057609940ee810d076605420f1c1e30a520d24279410d899e14a42a0853b06ea0b541e180eb08da043422b44518012007c04d827703020eb61d6807d810201f410643ad800615bc06a808c874304ec28385350b12138a1b4c49709221264228848c809b0134188c037006a04da141c26b0505043e08783110a050d3e2a28485020612da188c10f06ae14c20d2c24f041904ee22e813b0a0d066e1b4836f0a7501360da804c82e70d3c0cd404d834a002402682b90566007a026c1a5006e00d40b9813d056a093c18881b7009905ce0d2800902a6009c0c38173034600dc2ce41738012069412985b502a6061c00f816d02e609741cdc3ad07360e822dac24f062216d21d0c5450742147a1d6c5210a8e0eb42a4439b872e0e6c28e459d80820cda237c5430b721502231c47d021a118a1c4c5010a8614bc29b8389060a11ba1c4c52f02ae137a0d2c1a5071104ee1a8813a874b15042a483a50a3d14962ce852504d6148a2dbc5b70a8616e61cd851a8b6f0e641d8852089d70e742a144d986d20dac29e445d86ae04ea0d2c0370012093c0d2845d056e09dc1558051036a023404d81150302083222ec1b5001206941f0c01f02da) (ReplayFast.packedGroup 6 0x6f409b805904fe06fc0ff4101808a0b1a01dc1b7007501861e582808077044409d803b02ca042408682b7008a0a54080806102dd040609d80170732132c29b84ef04d60d14080403b821a01140a4803b04fe025c04a80b302ee055419381a6821b06dc08880b703c6011414a810d071e0a2417e814b029b0ecc265414b84ce0db41d98100821b01141d24101890212cc0e284448073000401c40e582d6011602283e50097097c1ce8110808b06d402580450a6a0e74299404582120acc02582b9052a06dc022810d09aa141427f84e509f605340a380e507920b02022c1cd027614940b281e302de040402283bf02960f9c267818d096d011623884dd09761294022842282970efc1f383eb02960d4c0b484ad01d613120a5c4bd094e03ac0ac4101839a04ec080814b060a055c23f817b09610536283830509fd040e1aa84a08203137418284e2809706d40d68109071e06dc15982b9052a077c17e804b020609ca025c1010512077c0f1852502ca09bc0a684c9097a133c25d84c502be012a0d6c1b502120e3c0db83930566078c197831305fa14940b282b9052a0a240d68137041e01e413181d504e6040413781b3029b078c0cd80eb096e12b4252840d028e0532080c28903c614940b284c70a5a0404299427385120bf426a84e509f603940a3857f07cd09be144815907d60efc054425587ca0fe41f2825387720eec28d423385e6089c1bf41018a4613b426d84af05b2051c080417b81d610cc0bd417d833a05f210ac21d071e080c0df858d0726153c2d0819d0419081624a8267092d080e01a80330645016617382c5043e016410641ff812a00b20e2c18d0965061e0c384ce82c700940c78162835b0cbc189826100f204da0d3c2cb0a9609fa0c8c0d5059a080c2be418d81d605a201cc003000a00e20c4c38f065a0dfa0c3c15d01d612da0bfc1350226001400083d482eb0ba4114844f070502ae055857482e70e8c142416d843606b412e40f385be03ca0a9c33102a60f8a0b1c58f0419058600283c4802306bc008415380da0982079c17501e505461e9802880230b7c00882df02ea086c0c840bb8176160a03bc07700cb019401f414b898e0c14264407185da08741bf403b84ea0b94038402b80560f3c0b0816302fe00ea0a4c273002105161278556824b04942a9413f800210da097c21b0389045618283dc816b046408d80d50169005604b8558802300540c681b5002206f40a940e588ea13f427f84a9013a0a0a008c011037a08ca008c277036a00540c68115002200540728553040e1102072c0e504a904560de843e81cf11e428c83fb095503960da8015031a0ad40de809a8193099c1df40bd8b4e123c1a48494815311c407e84a48133093c128855f000900560de8014801f003c1f9408d822a15241da85208113055c0ec83dc81070e5c17f40678762002a02ac05d0239013621d80f9089100c60cf81a30525007e053808c802b06d401883e1036a00c400f81bf036e01540088145052a0acc15b813f009a03cc164806707aa0a9413783d70016005417e840f03b2055c1ab837d0aca069c04e814a809b0dfc01881b5003e0adc159804d00220a540418139056609dc1c98391049e10241914083836a0d1c0df81b705320a941e0826f07ae002c170815706ae0dac2b280e70b31007e15582b1003d00c60268412805f00bc018802d073d01be058811c809b06d402a804d031a039408f827701dd013602a804d02da007c0db858100de08140ff406f809a05b400f8277037e01bc0fd818880df004402a8581081e05ca026c05500221604026801f00de0ae4041816a80df01542c08085009a01542c0815100de05ca043c05d048e0832026c0550022013415980830b0205aa041c581081e04e2030c549068a13d2026c27700aa00442c080610552013420783910726157c1bc831b04a2000a030c0550b0201840b982b50136061c042806f848a0972030c055002206fc03082be80cf03cc01882c9017a0c9a030c2770292047c1c28117023201bc033405580c208cc02a837e80c306d421881090466007c15c821505ae0424119801f05620ae40b68151042a0044072825302a6009c012812f010603bc04c8089010e001c16780c900c20c7c12180df015108ce0da823302120adc009837e846706d4119425f890e03f425c4233821209dc21f8277025e03bc2184215842a04240da837f070206340728553018610fa112c47d01fa12ba110c0fd0959086624080fd096508560da8214842f005407e83c6842b00440848215003e0ae4207816a842b0044084840f040b0acc0b5c2c702d5077e0ef84d505d61392081c1030a09072e2a082170a35072607e84a682df134429e8535090e12e4075809d04d605641f583a082bf133c26182170979053e123820d00ee09820a5c15f050d04260f08048820713e410b84e481e3164420183f48193091c03040bd8592035c16740a98002162c00184e7067d0186106825f00ee018202fc5a90429015611180e4802306f40084017802e0c0c180852c802f14bc1828536802300440c6801700be09dc02a405f802206340da8152802f06f400b405781aa033c0644049890603f425a40178022063402480170396088402b8413023e0e1405d80910236017402f802f0279021605e851f0776151202bc0490022))) (q (q (ReplayFast.packedGroup 6 0x4d4099804c801f06dc073801701ce003c0fc81f101ce007409c821d02460e0a00ec421074e0b52008c0230261003e07380170106039c116802b001e00cc21880110616035c06e80d10a4a045c08f81af043600fc11a801d052a010200ec02d067500460738083005610c4007822d0022033c06a801d00fe016c0d78331023e054402b808f0096149427985330a9212dc242809d02e9016e04180e7045a003c218802b002201fc104802d85a600b4025c39d04bd00b62a4835100c100760fa8335010e0542008c0e7005a047c0d78011046a007414a804b0a4a0106020839d0a6a13d428384e301ee14aa020c50509e614cc2a484e106a2022200ec0e7005a047c0d78053003900b60208116803b097c01b803301ce0cac09d825b06720ccc06680e1005a0bec097807b03aa0e7400e404b815e0b2c016c24900b60472008c033007e04bc05280e1066e037c0a981ef0141003e015808301ce08b403b83610172003c1978011027a00fc10d811f029e1562008c32f006a012c1948079016200440de8261023e00b4055812e801f039c041802b017208b403b800f035e06ac036811f00ba046c020c0bb01dd003e007813d008200fc19b821b025e021e0628558801f021c03c826104c6086c10f812f03f606fc2ac8091001d021e02e80410232110408e8337024204bc22a80868173039c041822d082e0e74210403f807e07ec12e40778486091c036c18d0b15018628284f30a6614a408084e08083010405c80c1022d012e01a80bd065100fe1308077007e01b408c402b81ce012c041401584360054097401d8a0a14cc229844309c214ec1a8858b090a11a40ab826b01960a7c00e832100c20f741f68193047e0f34015408381ce020c00bc105002d020e0bf8235032a020c083819b0316040c0ec83a70711069e0fd82bd06bd06560b1813883170e9c26f40838a6a138c2a1829b0105061613e80c504f105fe0738127827203e610e858d01f2049c2ae818b0ab6098412e808703f600fa0bdc0f90aaa08a41f141758a52138429d82970ac60f241fe417382e6134c0f4845882e707940f6845a82df145428d84d705421462073c1b701cd041e083852f08fa0a9c26d4131818e04c20b1c17501f1053e05d811681e710d40a281250981039e218814f02160d740738163086a051409280f282c710c40b7814f86ba039c218816b02460e0c0b480ee81e7162c1da8160816302c403f85b30612000c02e811b01e6047a03fc30b015e16ca012c449000201fa011c02500460be2092c251026a0e4a087c435028a017c0c28251072503e61bf8125070102f602e806f037a090202fc13302fd005e0d9805f002e058c025800d048a04e2025c2b301f1005e02f800d048a04ec11a819b0096042c10e82850a4a074c12f80170179040e1d38500817b0e2c20283a7029d01c60fc836280970034122804a80bf003412284970942017c13582050932065405e405f801a09142508371027608d402f80bd043a01c40ca81030716101c1f4810f03f20fc205ec39d093d017e006824509420dc411a80bd073a127c10e810300be0e2a081c4a1020615f421740e781ce01220b7c10b0119039e11281b3020a066c0b7817b009e05cc0b181a50956039c28d41a5877a0862073c0eb0a3214541ba834901cd05ee0b5816f82de042c20f416f801a08d40b7815a82ef0d14088415b82b60d820b7c17b022205bc07b8176832306442d84195843a0b8c1bf405f80be101a0c6c39d067d010e19c804306690616000800503090626000800500060a920c2c00307a905f6100836282f70ae41b04177876a135a0b7c3b509f103de14b80f681930a5c064416d85e207441774141862a0e3c122824b072202042b782930b220354168833d030a050207bc34304d9009e01380f682030d2408040c986ae03220a9c0c70895017e02f81a0829f149c1a481c48297061417b412d843a053c2c6837f018e06c40b6812c8293042c218404f809e126a083c107053e0a6c240410789be0a7423840fb830a09e207cc05307ed030e07c84b280cb0984032820c80ff03f421c406984e2041c21d405383f60d9a022c3b309dd003600683608077099c0a38158801b06d401d8109029600341598045046610ac1c9838f06fe06f4171819702fa168403481a4808b042400682b3029600ec21581490aa6030c2138044801b00ec0a5816f001a08742c6837f018e054c096821500d2014a02cc0590a5d00360b78109001a0af403f841f03fa03ea03fc3630211014e1c7837f058a0832027c3bd092500360b7803b0212052c1c7839301ba0ae4010800d031208a409b807f00f206fc027836300a608020b7c03b0296042c0b9804482d3089c2a9844d018a0e020a5c03b029605a410e858d04660dfc171819702db01a40368143041a065413041698212052c15981da82c710ac119844c82bf071c23c41598352070a0a5c14b0861053e10e858d06fe11340c2818b029e058a0a5c1090076042c15e81db03f216340b6844c821b0434239834908f5043611083490391042e178855305dd00ee01d822481f710b407d810b08ad00ee01d843082030d5c24540e5828e0f0a02cc50109de149c20a84de807706d401d404582020e4a01dc1110076011402c80e5081e04061c783110b41016601d810d02920404207838f0632) (ReplayFast.packedGroup 6 0x165c09d816d0472004c28384b90a6a13440758018802707040ef83a90a2e13e4133815701da004c10782850a3100660ec826702ae03b40e7820f0afa0012008c39101020e3a004c02500120c4c1c7400586e613241bb850e80070044086800303360d34235819b069a1074001c0270006165c2c380190007000c1c38005003e0cac0ed400388320014000801f0656000c12f801b000e16841c7808100110016002801d0256065a00fc219003e0432013c1770335008e1bf82310701007e074801183360d04024400380220b8c1428569081601d4001401d87020e0c17a81d080370e4c1c882030346002200cc1bb0372085a005c00b03e6077200bc4e90986145c255834901d600ea00ac5a5097d004e11e8114800f0c441c881a3072500060918383000e005400082230025001e09183810706063c003850b084a00a41178047004d005609183810706063c03180bf0a1600a2008c12307020e0c2b4819705ea01ac039809501690036107800105de0032007c55502460e041f1807300d60062006c2130a22147c10884f2801705cc26b81eb08bd002612b800104b100161c0837f04561132001c2e704fe025c04a80b3030600a2000c1b5021200340008017048a000c0048141081e118400282ab001500160da8001048a0424006859b000a01140db840f0012000c09b8141025a003c1c782fd02ca078c01e8011005e14dc259852701d609a401881a102e2100403e820f06f500461d98005800204242078245036a0034001800908c20504096859b001e005c0b281b70a0a12dc1ad80eb000a002c0da810900120004122800d028204b42cd84b7036e14141ad84f30a8214ec0b281e3005a14a40c383df054203fc270836508d1003e0a684ce801715ac00781f9043604bc0de809b03090016279829505560ac40f1803d005a14a407284e080070c741c74001836a0004001800d09ee0c541c7801b003d000e001800104aa093c1288040800702140008255006e008a000c1b7036a002c008800d002e007400082510b3605aa000c001000a000c0b0801500ce162a00ec55f063a0364067816b055e00d2008c085001706d4025800d00160abc186801c801706d4025800d002e010c0058393071e0c7409b8461007e00ac1078553002205a409480ee8063132c29b852706ea0d2413481a107de0b0a008c1b5001a0eb401c8011009d00be019850080230ef4061400b836a012c006804304a2002c09b8011075a00bc1de84cb0a6e12cc29380ff06ea09a42328365006100be27c84c30956146428a837501d60d6c1a4826902be05741b283df005d00c615180308073130c01c836502bd002e12880170abe026400080030015012e011810b03ce0eec11d4043836a00240bd8022808304fc1dd8160807f0aac2158233001e054c13d4039895603ac0ef84f90956146428a803906b60dd4134834902b100ae1bf8383005601f201cc4e90aa2145200dc1b5001a0c64128824f049a036406a801b0b3e0b441588178806f0c640c840358ada0a4402181670aed00ce1ad84b280630d2428d850103ae137c0a384b301d60d6c0ac83c3041e072c169837e802306d4006831d049a0aac01881bd002100c61ed809f02a900be0b784e8805b14ec13485288057031c0a5402384a60fe200fc24f04a21642008c24f04a2004200ec017071e0e44128801a802f093c2b84015855e0052008c0e30021002600981250026003400482af086a051400ac30d08510026009800d003e09341278015056200240df80168013002400180e3063a100a00bc013003e093c00e815500550056009801f049e003400a8017000204cc0118572802b000c089831d0029005e009801f049e00340aa8005002d007e009800d003e00b42b88002805b00740df800d0026007c132802b800a002e0b083bd0015007e0998394803b004c0068245081e15c407c81330226162c00280010735006605d811a802700640068013055e05ec00f801d061e000c123808c803b003400e8012803f067c0d1828a80270064006801f037e00ac00481b7041600b4019808100de0c9400a8477002500ae006802b037e06f40b1802e8057007c00c800d037a06dc105802b005a00cc040811d00de022c1928488805b000c056811d0036037415880e3080500ae0df81bd07360f02011c0d301ae0a3200fc019001a00c401b803504ca082c2bc4019801a16140938018803b0abc0de81bf002d006e008856f01460a3200cc1db02f6023200bc01900360a3a00ac28d013e022c02a842880270a4c078808b00a9004614780db0515003e1068143030203ea006c0e700e2039c0078245001a03e41c782fd081e04d409981b70022004c087814507ca03cc0c48113000a00e400085930b160b8416c81008027039c0078245001a03e4008838f05fa103c09a81b7034e004c18b819d033200f40328061041e0ecc02c4013826a04cc0c4811300be001401c80010b26162c260800b05b60402008c0e7001e0914006840f002600440a282b300a60072009c00f01ce0914006840f026a04cc1c78561004a06740cc801500c90046073800f048a003407c840f026a0e3c00b81fb003a0c5c0ce819900ca04bc0de8265040e004c04980a704fe004408d401d826a04cc0344017848a103c099838f00a2005c0cc825d025e0994049801e802f)) (q (ReplayFast.packedGroup 3 0x340058019001202dc008814705fa0c1c0e1800507a205642b380150192118a00bc00f000200840e08361057208b40be400f81d2003c00b8430803305241b082af01d214942be82dd060e0b240c18022802f004c00080210382000c0a4836105720abc14a80e90ac200340ef8289000e002400882fd060e149400280b7028e070c0ac801507a2005c2b380c90a19005e0e08003028e005c0ac8237083612bc07584c680270d8415c80a8801f003c218400186c20ae4000801302da03d2009c3610572000427183a909ad00060a484310002144c0b683a90a1100061fb81c10862056c000800302920d8415c82af052a) (q (ReplayFast.packedGroup 1 0xc1da83d8800300040d240038ac20fda000c0030002066a001c1f707ed00060e0800302920d8415780e900020084009800f002e0a24003843102da) (ReplayFast.packedGroup 0 0x1e1000603f40008482800712d4000c0050002000c1ec40058222)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1876667 : (runProg 5 (evenMask 217) (s1876667,get4 s1876667 0) p1876667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1600 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h64 h84 h91 h96 h105 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u31 := (R u64 (R u32 (R u28 Z1594 28) 32) 64)
  have u30 := (R u64 (R u32 (R u28 Z1600 28) 32) 64)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1876667 := ⟨⟨⟨⟨⟨(R u65 Z25 65),Z2271,Z3876,(R u65 Z25 65)⟩,⟨(R u71 Z732 71),Z2615,(R Z4044 u84 84),(R u71 Z732 71)⟩,⟨(R u32 (R u28 Z1382 28) 32),Z2808,Z4128,(R u32 (R u28 Z1382 28) 32)⟩,⟨(R u70 Z1938 70),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u70 Z1938 70),(R u70 Z1938 70)⟩⟩,⟨⟨(R u70 Z276 70),Z2360,Z3934,(R u70 Z276 70)⟩,⟨(R (R Z948 u84 84) u91 91),Z2659,Z4062,(R (R Z948 u84 84) u91 91)⟩,⟨Z1513,Z2854,Z4146,Z1513⟩,⟨(R u71 Z2003 71),(R u64 Z3270 64),(R u71 Z2003 71),(R u71 Z2003 71)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2409,Z3974,(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z2700,Z4081,(R u70 Z1097 70)⟩,⟨(R u65 Z1679 65),(R u57 Z2949 57),Z4163,(R u65 Z1679 65)⟩,⟨Z2117,Z3331,Z2117,Z2117⟩⟩,⟨⟨(R Z627 u69 69),(R Z2485 u128 128),Z4025,(R Z627 u69 69)⟩,⟨Z1193,Z2783,Z4111,Z1193⟩,⟨Z1823,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z1823,Z1823⟩,⟨Z2229,Z3776,Z2229,Z2229⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u105 Z2313 105),Z3904,(R u65 Z33 65)⟩,⟨(R u65 Z824 65),Z2630,(R Z4048 u91 91),(R u65 Z824 65)⟩,⟨(R u32 (R u28 Z1388 28) 32),Z2835,Z4132,(R u32 (R u28 Z1388 28) 32)⟩,⟨(R u70 Z1946 70),(R u64 Z3219 64),(R u70 Z1946 70),(R u70 Z1946 70)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z2365,(R Z3946 u84 84),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,Z2674,(R Z4067 u91 91),Z1037⟩,⟨Z1525,Z2858,Z4151,Z1525⟩,⟨Z2035,(R u64 (R u32 Z3274 32) 64),Z2035,Z2035⟩⟩,⟨⟨Z421,Z2414,Z3980,Z421⟩,⟨Z1105,(R (R Z2747 u113 113) u125 125),Z4085,Z1105⟩,⟨Z1731,(R u57 Z2954 57),Z4167,Z1731⟩,⟨Z2154,Z3390,Z2154,Z2154⟩⟩,⟨⟨(R u70 Z667 70),(R u57 Z2493 57),Z4030,(R u70 Z667 70)⟩,⟨(R u57 Z1223 57),Z2787,Z4115,(R u57 Z1223 57)⟩,⟨Z1831,(R u57 Z3106 57),Z1831,Z1831⟩,⟨Z2236,Z3787,Z2236,Z2236⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2330,Z3916,(R u70 (R u65 Z67 65) 70)⟩,⟨Z876,(R Z2645 u123 123),Z4053,Z876⟩,⟨Z1456,Z2840,Z4138,Z1456⟩,⟨Z1952,(R (R (R Z3259 u123 123) u125 125) u128 128),Z1952,Z1952⟩⟩,⟨⟨(R u71 Z310 71),Z2377,Z3958,(R u71 Z310 71)⟩,⟨Z1048,Z2681,(R Z4072 u91 91),Z1048⟩,⟨(R Z1533 u96 96),Z2897,Z4155,(R Z1533 u96 96)⟩,⟨Z2059,(R u64 Z3278 64),Z2059,Z2059⟩⟩,⟨⟨(R Z526 u91 91),Z2424,Z4000,(R Z526 u91 91)⟩,⟨(R u71 Z1146 71),(R (R Z2752 u113 113) u125 125),Z4089,(R u71 Z1146 71)⟩,⟨Z1743,(R u57 Z3010 57),Z1743,Z1743⟩,⟨Z2201,Z3707,Z2201,Z2201⟩⟩,⟨⟨(R u70 Z676 70),Z2565,(R Z4036 u84 84),(R u70 Z676 70)⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z2794,Z4120,(R (R (R Z1318 u89 89) u92 92) u122 122)⟩,⟨Z1852,(R u57 Z3118 57),Z1852,Z1852⟩,⟨Z2255,Z3830,Z2255,Z2255⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2356,Z3926,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z894 u84 84),Z2651,Z4058,(R Z894 u84 84)⟩,⟨(R (R Z1477 u89 89) u125 125),Z2847,Z4142,(R (R Z1477 u89 89) u125 125)⟩,⟨(R u71 Z1994 71),(R u64 Z3266 64),(R u71 Z1994 71),(R u71 Z1994 71)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2385,Z3966,(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),Z2690,(R Z4076 u91 91),(R u70 Z1086 70)⟩,⟨(R (R Z1582 u91 91) u96 96),(R Z2910 u128 128),Z4159,(R (R Z1582 u91 91) u96 96)⟩,⟨(R u121 (R u105 Z2104 105) 121),(R u64 (R u32 Z3282 32) 64),(R u121 (R u105 Z2104 105) 121),(R u121 (R u105 Z2104 105) 121)⟩⟩,⟨⟨Z610,Z2433,Z4020,Z610⟩,⟨(R u71 Z1153 71),Z2758,Z4106,(R u71 Z1153 71)⟩,⟨Z1794,(R u57 Z3014 57),Z1794,Z1794⟩,⟨Z2225,Z3716,Z2225,Z2225⟩⟩,⟨⟨(R u71 Z720 71),(R (R Z2588 u113 113) u122 122),(R Z4040 u84 84),(R u71 Z720 71)⟩,⟨(R u32 (R u28 Z1376 28) 32),Z2803,Z4124,(R u32 (R u28 Z1376 28) 32)⟩,⟨Z1895,(R u64 Z3172 64),Z1895,Z1895⟩,⟨Z2266,Z3839,Z2266,Z2266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2304,Z3881,(R u65 Z26 65)⟩,⟨(R Z786 u96 96),Z2616,(R Z4045 u84 84),(R Z786 u96 96)⟩,⟨(R u28 Z1384 28),Z2811,Z4129,(R u28 Z1384 28)⟩,⟨(R u70 Z1940 70),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u70 Z1940 70),(R u70 Z1940 70)⟩⟩,⟨⟨(R u70 Z277 70),Z2361,Z3936,(R u70 Z277 70)⟩,⟨(R (R Z949 u84 84) u91 91),Z2660,(R Z4063 u91 91),(R (R Z949 u84 84) u91 91)⟩,⟨Z1514,Z2855,Z4147,Z1514⟩,⟨(R u71 Z2004 71),(R u64 (R u32 Z3271 32) 64),(R u71 Z2004 71),(R u71 Z2004 71)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2410,Z3975,(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1100 70),Z2721,Z4082,(R u70 Z1100 70)⟩,⟨(R u105 (R u65 Z1684 65) 105),(R u57 Z2951 57),Z4164,(R u105 (R u65 Z1684 65) 105)⟩,⟨(R Z2138 u41 41),Z3335,(R Z2138 u41 41),(R Z2138 u41 41)⟩⟩,⟨⟨(R Z628 u69 69),(R Z2486 u128 128),Z4026,(R Z628 u69 69)⟩,⟨(R (R Z1210 u84 84) u96 96),Z2784,Z4112,(R (R Z1210 u84 84) u96 96)⟩,⟨Z1824,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z1824,Z1824⟩,⟨Z2230,Z3780,Z2230,Z2230⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u105 Z2315 105),(R Z3906 u84 84),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z830 65),(R (R Z2641 u113 113) u123 123),Z4049,(R u65 Z830 65)⟩,⟨(R u28 Z1389 28),Z2836,Z4133,(R u28 Z1389 28)⟩,⟨(R u70 Z1947 70),(R Z3237 u31 31),(R u70 Z1947 70),(R u70 Z1947 70)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2369,Z3948,(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,Z2675,(R Z4069 u91 91),Z1039⟩,⟨Z1526,Z2859,Z4152,Z1526⟩,⟨Z2045,(R u64 Z3275 64),Z2045,Z2045⟩⟩,⟨⟨Z437,Z2416,(R Z3982 u84 84),Z437⟩,⟨Z1110,(R (R Z2748 u113 113) u125 125),Z4086,Z1110⟩,⟨Z1733,(R u57 Z2955 57),Z1733,Z1733⟩,⟨Z2161,Z3652,Z2161,Z2161⟩⟩,⟨⟨(R u70 Z668 70),(R u57 Z2499 57),(R Z4032 u84 84),(R u70 Z668 70)⟩,⟨(R u57 Z1229 57),Z2788,Z4116,(R u57 Z1229 57)⟩,⟨Z1837,(R u57 Z3110 57),Z1837,Z1837⟩,⟨Z2238,Z3789,Z2238,Z2238⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2332,Z3918,(R u70 (R u65 Z68 65) 70)⟩,⟨Z878,(R (R Z2646 u113 113) u123 123),Z4055,Z878⟩,⟨Z1457,Z2841,Z4139,Z1457⟩,⟨(R u7 Z1967 7),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u7 Z1967 7),(R u7 Z1967 7)⟩⟩,⟨⟨(R u71 Z311 71),Z2381,Z3960,(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z2684,(R Z4073 u91 91),(R Z1051 u69 69)⟩,⟨Z1575,(R Z2906 u128 128),Z4156,Z1575⟩,⟨(R u121 (R u105 Z2093 105) 121),(R u64 (R u32 Z3279 32) 64),(R u121 (R u105 Z2093 105) 121),(R u121 (R u105 Z2093 105) 121)⟩⟩,⟨⟨(R Z574 u92 92),Z2425,Z4011,(R Z574 u92 92)⟩,⟨(R u71 Z1148 71),Z2753,Z4102,(R u71 Z1148 71)⟩,⟨Z1744,(R u57 Z3011 57),Z1744,Z1744⟩,⟨(R Z2221 u123 123),Z3708,(R Z2221 u123 123),(R Z2221 u123 123)⟩⟩,⟨⟨(R u70 Z677 70),Z2579,(R Z4037 u84 84),(R u70 Z677 70)⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),Z2796,Z4121,(R (R (R Z1319 u89 89) u92 92) u122 122)⟩,⟨Z1880,(R u57 Z3122 57),Z1880,Z1880⟩,⟨Z2257,Z3833,Z2257,Z2257⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2357,Z3928,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z897 u84 84),Z2653,Z4059,(R Z897 u84 84)⟩,⟨(R (R Z1479 u89 89) u125 125),Z2849,Z4143,(R (R Z1479 u89 89) u125 125)⟩,⟨(R u71 Z1997 71),(R u64 Z3267 64),(R u71 Z1997 71),(R u71 Z1997 71)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2388,Z3968,(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),(R Z2695 u84 84),Z4078,(R u70 Z1089 70)⟩,⟨(R (R Z1583 u91 91) u96 96),(R Z2911 u128 128),Z4160,(R (R Z1583 u91 91) u96 96)⟩,⟨(R u121 (R u105 Z2106 105) 121),(R u64 (R u32 Z3283 32) 64),(R u121 (R u105 Z2106 105) 121),(R u121 (R u105 Z2106 105) 121)⟩⟩,⟨⟨Z616,Z2435,Z4021,Z616⟩,⟨(R u71 Z1155 71),Z2764,Z4107,(R u71 Z1155 71)⟩,⟨Z1795,(R u57 Z3015 57),Z1795,Z1795⟩,⟨Z2226,Z3718,Z2226,Z2226⟩⟩,⟨⟨(R u71 Z721 71),(R (R Z2589 u113 113) u122 122),(R Z4041 u84 84),(R u71 Z721 71)⟩,⟨(R u28 Z1377 28),Z2804,Z4125,(R u28 Z1377 28)⟩,⟨(R Z1900 u69 69),(R Z3183 u30 30),(R Z1900 u69 69),(R Z1900 u69 69)⟩,⟨Z2268,Z3840,Z2268,Z2268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u105 Z2307 105),Z3882,(R u65 Z27 65)⟩,⟨(R Z789 u96 96),Z2618,(R Z4046 u84 84),(R Z789 u96 96)⟩,⟨(R u32 (R u28 Z1386 28) 32),Z2817,Z4130,(R u32 (R u28 Z1386 28) 32)⟩,⟨(R u70 Z1941 70),(R (R Z3209 u122 122) u125 125),(R u70 Z1941 70),(R u70 Z1941 70)⟩⟩,⟨⟨(R u70 Z278 70),Z2362,Z3938,(R u70 Z278 70)⟩,⟨Z1032,Z2663,(R Z4065 u91 91),Z1032⟩,⟨Z1516,Z2856,Z4148,Z1516⟩,⟨Z2005,(R u64 Z3272 64),Z2005,Z2005⟩⟩,⟨⟨(R u65 Z396 65),Z2411,Z3976,(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z2729,Z4083,(R u70 Z1102 70)⟩,⟨Z1693,(R u57 Z2952 57),Z4165,Z1693⟩,⟨(R Z2139 u41 41),Z3337,(R Z2139 u41 41),(R Z2139 u41 41)⟩⟩,⟨⟨(R u70 Z661 70),(R Z2487 u128 128),Z4028,(R u70 Z661 70)⟩,⟨(R (R Z1215 u84 84) u96 96),Z2785,Z4113,(R (R Z1215 u84 84) u96 96)⟩,⟨Z1828,(R (R (R Z3102 u92 92) u122 122) u123 123),Z1828,Z1828⟩,⟨Z2234,Z3784,Z2234,Z2234⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2326 u125 125),Z3908,(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z2642 u113 113) u123 123),Z4051,(R (R Z840 u89 89) u113 113)⟩,⟨(R u32 (R u28 Z1392 28) 32),Z2837,Z4134,(R u32 (R u28 Z1392 28) 32)⟩,⟨(R u70 Z1949 70),Z3257,(R u70 Z1949 70),(R u70 Z1949 70)⟩⟩,⟨⟨(R u71 Z308 71),Z2371,(R Z3950 u91 91),(R u71 Z308 71)⟩,⟨Z1041,Z2676,(R Z4070 u91 91),Z1041⟩,⟨(R Z1528 u96 96),Z2886,Z4153,(R Z1528 u96 96)⟩,⟨Z2048,(R u64 Z3276 64),Z2048,Z2048⟩⟩,⟨⟨Z469,Z2420,Z3984,Z469⟩,⟨(R u71 Z1139 71),(R Z2750 u125 125),Z4087,(R u71 Z1139 71)⟩,⟨Z1741,(R u57 Z2956 57),Z1741,Z1741⟩,⟨Z2170,Z3658,Z2170,Z2170⟩⟩,⟨⟨(R u70 Z673 70),Z2562,(R (R Z4033 u84 84) u91 91),(R u70 Z673 70)⟩,⟨Z1269,Z2790,Z4117,Z1269⟩,⟨Z1839,(R u57 Z3112 57),Z1839,Z1839⟩,⟨Z2241,Z3791,Z2241,Z2241⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2335,Z3920,(R u71 (R u65 Z115 65) 71)⟩,⟨Z880,Z2647,Z4056,Z880⟩,⟨Z1468,Z2843,Z4140,Z1468⟩,⟨(R u71 Z1988 71),(R (R Z3263 u123 123) u125 125),(R u71 Z1988 71),(R u71 Z1988 71)⟩⟩,⟨⟨(R u71 Z312 71),Z2382,Z3962,(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z2685,(R Z4074 u91 91),(R Z1053 u69 69)⟩,⟨Z1576,(R Z2907 u128 128),Z4157,Z1576⟩,⟨(R u121 (R u105 Z2096 105) 121),(R u64 (R u32 Z3280 32) 64),(R u121 (R u105 Z2096 105) 121),(R u121 (R u105 Z2096 105) 121)⟩⟩,⟨⟨(R Z578 u92 92),Z2427,(R Z4015 u84 84),(R Z578 u92 92)⟩,⟨(R u71 Z1150 71),Z2754,Z4103,(R u71 Z1150 71)⟩,⟨Z1745,(R u57 Z3012 57),Z1745,Z1745⟩,⟨Z2223,Z3712,Z2223,Z2223⟩⟩,⟨⟨(R u70 Z679 70),Z2580,(R Z4038 u84 84),(R u70 Z679 70)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2797,Z4122,(R (R Z1320 u89 89) u122 122)⟩,⟨Z1886,(R u57 Z3123 57),Z1886,Z1886⟩,⟨Z2259,Z3835,Z2259,Z2259⟩⟩⟩,⟨⟨⟨Z161,Z2358,Z3930,Z161⟩,⟨Z907,Z2654,Z4060,Z907⟩,⟨(R (R Z1480 u89 89) u125 125),Z2850,Z4144,(R (R Z1480 u89 89) u125 125)⟩,⟨(R u71 Z2000 71),(R u64 (R u32 Z3268 32) 64),(R u71 Z2000 71),(R u71 Z2000 71)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2394,Z3970,(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1091 70),(R Z2696 u84 84),Z4079,(R u70 Z1091 70)⟩,⟨(R (R Z1585 u91 91) u96 96),(R u57 Z2922 57),Z4161,(R (R Z1585 u91 91) u96 96)⟩,⟨(R u121 (R u105 Z2107 105) 121),(R u64 (R u32 Z3284 32) 64),(R u121 (R u105 Z2107 105) 121),(R u121 (R u105 Z2107 105) 121)⟩⟩,⟨⟨Z622,(R Z2482 u128 128),Z4022,Z622⟩,⟨(R u71 Z1156 71),Z2781,Z4108,(R u71 Z1156 71)⟩,⟨Z1796,Z3052,Z1796,Z1796⟩,⟨Z2227,Z3721,Z2227,Z2227⟩⟩,⟨⟨(R u71 Z726 71),(R (R Z2591 u113 113) u122 122),(R Z4042 u84 84),(R u71 Z726 71)⟩,⟨(R u32 (R u28 Z1380 28) 32),Z2806,Z4126,(R u32 (R u28 Z1380 28) 32)⟩,⟨(R Z1901 u69 69),Z3204,(R Z1901 u69 69),(R Z1901 u69 69)⟩,⟨Z2269,Z3861,Z2269,Z2269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u105 Z2309 105),Z3883,(R u65 Z31 65)⟩,⟨(R u65 Z821 65),Z2619,(R Z4047 u84 84),(R u65 Z821 65)⟩,⟨(R u32 (R u28 Z1387 28) 32),Z2834,Z4131,(R u32 (R u28 Z1387 28) 32)⟩,⟨(R u70 Z1944 70),Z3211,(R u70 Z1944 70),(R u70 Z1944 70)⟩⟩,⟨⟨(R u70 Z279 70),Z2363,Z3944,(R u70 Z279 70)⟩,⟨Z1035,Z2666,(R Z4066 u91 91),Z1035⟩,⟨Z1517,Z2857,Z4149,Z1517⟩,⟨Z2028,(R u64 (R u32 Z3273 32) 64),Z2028,Z2028⟩⟩,⟨⟨(R u65 Z399 65),Z2412,Z3978,(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z2742,Z4084,(R u70 Z1103 70)⟩,⟨Z1707,(R u57 Z2953 57),Z4166,Z1707⟩,⟨(R Z2140 u41 41),Z3341,(R Z2140 u41 41),(R Z2140 u41 41)⟩⟩,⟨⟨(R u70 Z664 70),(R u57 Z2490 57),Z4029,(R u70 Z664 70)⟩,⟨(R u57 Z1220 57),Z2786,Z4114,(R u57 Z1220 57)⟩,⟨Z1830,(R (R (R Z3104 u92 92) u122 122) u128 128),Z1830,Z1830⟩,⟨Z2235,Z3786,Z2235,Z2235⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2329,(R Z3910 u91 91),(R u70 (R u65 Z66 65) 70)⟩,⟨Z845,(R (R Z2644 u113 113) u123 123),Z4052,Z845⟩,⟨(R u32 (R u28 Z1393 28) 32),Z2839,Z4135,(R u32 (R u28 Z1393 28) 32)⟩,⟨(R u70 Z1951 70),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u70 Z1951 70),(R u70 Z1951 70)⟩⟩,⟨⟨(R u71 Z309 71),Z2374,Z3956,(R u71 Z309 71)⟩,⟨Z1045,Z2678,(R Z4071 u91 91),Z1045⟩,⟨(R Z1531 u96 96),Z2891,Z4154,(R Z1531 u96 96)⟩,⟨Z2051,(R u64 (R u32 Z3277 32) 64),Z2051,Z2051⟩⟩,⟨⟨Z472,Z2422,(R Z3986 u91 91),Z472⟩,⟨(R u71 Z1144 71),(R (R Z2751 u113 113) u125 125),Z4088,(R u71 Z1144 71)⟩,⟨Z1742,(R u57 Z3003 57),Z1742,Z1742⟩,⟨(R Z2191 u41 41),Z3696,(R Z2191 u41 41),(R Z2191 u41 41)⟩⟩,⟨⟨(R u70 Z674 70),Z2563,(R Z4034 u84 84),(R u70 Z674 70)⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z2793,Z4119,(R (R (R Z1317 u89 89) u92 92) u122 122)⟩,⟨Z1841,(R u57 Z3116 57),Z1841,Z1841⟩,⟨Z2252,Z3805,Z2252,Z2252⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2341,Z3924,(R u71 (R u65 Z125 65) 71)⟩,⟨Z889,Z2650,Z4057,Z889⟩,⟨(R (R Z1476 u89 89) u125 125),Z2846,Z4141,(R (R Z1476 u89 89) u125 125)⟩,⟨(R u71 Z1991 71),(R u64 Z3265 64),(R u71 Z1991 71),(R u71 Z1991 71)⟩⟩,⟨⟨(R u71 Z313 71),Z2383,Z3964,(R u71 Z313 71)⟩,⟨(R Z1054 u69 69),Z2687,(R Z4075 u91 91),(R Z1054 u69 69)⟩,⟨(R (R Z1581 u91 91) u96 96),(R Z2909 u128 128),Z4158,(R (R Z1581 u91 91) u96 96)⟩,⟨(R u121 (R u105 Z2102 105) 121),(R u64 Z3281 64),(R u121 (R u105 Z2102 105) 121),(R u121 (R u105 Z2102 105) 121)⟩⟩,⟨⟨(R Z579 u92 92),Z2430,(R Z4017 u91 91),(R Z579 u92 92)⟩,⟨(R u71 Z1152 71),Z2755,Z4105,(R u71 Z1152 71)⟩,⟨Z1754,(R u57 Z3013 57),Z1754,Z1754⟩,⟨Z2224,Z3713,Z2224,Z2224⟩⟩,⟨⟨(R u71 Z714 71),Z2583,(R Z4039 u84 84),(R u71 Z714 71)⟩,⟨(R (R Z1321 u92 92) u122 122),Z2802,Z4123,(R (R Z1321 u92 92) u122 122)⟩,⟨Z1892,(R u57 Z3124 57),Z1892,Z1892⟩,⟨Z2265,Z3837,Z2265,Z2265⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z2359,Z3932,(R Z190 u84 84)⟩,⟨Z937,Z2657,Z4061,Z937⟩,⟨Z1512,Z2853,Z4145,Z1512⟩,⟨(R u71 Z2002 71),(R u64 Z3269 64),(R u71 Z2002 71),(R u71 Z2002 71)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2401,Z3972,(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1093 70),(R Z2698 u84 84),Z4080,(R u70 Z1093 70)⟩,⟨(R u65 Z1673 65),(R u57 (R Z2929 u41 41) 57),Z4162,(R u65 Z1673 65)⟩,⟨(R u121 (R u105 Z2109 105) 121),Z3328,(R u121 (R u105 Z2109 105) 121),(R u121 (R u105 Z2109 105) 121)⟩⟩,⟨⟨Z625,Z2483,Z4024,Z625⟩,⟨Z1158,Z2782,Z4109,Z1158⟩,⟨Z1820,(R (R (R Z3099 u122 122) u123 123) u128 128),Z1820,Z1820⟩,⟨Z2228,Z3775,Z2228,Z2228⟩⟩,⟨⟨(R u71 Z729 71),(R (R Z2592 u113 113) u122 122),(R Z4043 u84 84),(R u71 Z729 71)⟩,⟨(R u32 (R u28 Z1381 28) 32),Z2807,Z4127,(R u32 (R u28 Z1381 28) 32)⟩,⟨(R u6 Z1918 6),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u6 Z1918 6),(R u6 Z1918 6)⟩,⟨Z2270,Z3875,Z2270,Z2270⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1876667 ok1876667)
