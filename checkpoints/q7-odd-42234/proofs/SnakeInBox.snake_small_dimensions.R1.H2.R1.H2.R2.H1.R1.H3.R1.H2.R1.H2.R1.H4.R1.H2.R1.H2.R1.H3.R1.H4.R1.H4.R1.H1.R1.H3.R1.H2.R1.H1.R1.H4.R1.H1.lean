import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2223158 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 35737953558581) (lf 9298167940976811278492) (lf 3408183)) (node (lf 47832447000599) (lf 69823216705591) (lf 66527500754985) (lf 3539327)) (node (lf 53328528793625) (lf 99135754527523827993837576) (lf 132507192107217) (lf 119856968712216)) (node (lf 1400875) (lf 120960776175764) (lf 70927023841345) (lf 136352327729216))) (node (node (lf 319495) (lf 35737953443865) (lf 140202699579599) (lf 3408201)) (node (lf 84626873552489231146975240) (lf 35738356162593) (lf 132506789388489) (lf 1966085)) (node (lf 2617548835) (lf 5167996997) (lf 991285) (lf 126455112319016)) (node (lf 12685025453) (lf 53332287348761) (lf 141304224751809) (lf 16107880534))) (node (node (lf 1302663) (lf 1116998273120665752) (lf 8302034753247350751392) (lf 3375457)) (node (lf 87421711769747) (lf 13356277955) (lf 1630363545428901930) (lf 14630838362)) (node (lf 56628003282983) (lf 7449862223) (lf 2089213) (lf 16643981364)) (node (lf 16040452267) (lf 136903762043033) (lf 3482023) (lf 139653010145376))) (node (node (lf 10403094675) (lf 106115557187757) (lf 1612349146718330918) (lf 3252619)) (node (lf 1302559) (lf 47834058006599) (lf 9298240007368015970476) (lf 14630920282)) (node (lf 8486322024707295297670) (lf 12396644407632502292496) (lf 17249050813) (lf 117660227125306)) (node (lf 3557072917) (lf 999920078253801626) (lf 3522841) (lf 138555109113976)))) (node (node (node (lf 1204359) (lf 35737953558569) (lf 69825498701911) (lf 3522871)) (node (lf 100615582834835) (lf 106115691405471) (lf 66527500509225) (lf 425989)) (node (lf 87046200935750735069642768) (lf 119311039013061) (lf 132507057856721) (lf 128653061865496)) (node (lf 10994520702001000833058) (lf 1540279456911376406) (lf 70926889590881) (lf 119860189937736))) (node (node (lf 1630343) (lf 106115288719529) (lf 9371954918371161129118) (lf 3178833)) (node (lf 88520954929301) (lf 96718788228421268019740704) (lf 128108474212521) (lf 16912449541)) (node (lf 11476983971) (lf 14832738507) (lf 1675407239156629556) (lf 139649252048936)) (node (lf 15906349229) (lf 66526963769417) (lf 141303956250849) (lf 123159932829786))) (node (node (lf 1695903) (lf 1414163272302936090) (lf 9445746396616225063072) (lf 3359079)) (node (lf 981871590655615122) (lf 11953940561512599404548) (lf 13429788191944442740780) (lf 15704580202)) (node (lf 56628540203047) (lf 14966989007) (lf 2089195) (lf 105565330604086)) (node (lf 1450033) (lf 16711885001) (lf 3260685) (lf 136354743648356))) (node (node (lf 29138736029715) (lf 139100906021021) (lf 131407277777063) (lf 3539321)) (node (lf 10805829787) (lf 127007083520195) (lf 61030076833839) (lf 1966225)) (node (lf 89464347826477860678565896) (lf 132506252353737) (lf 2089087) (lf 16107651130)) (node (lf 1396149973103861782) (lf 53332555816989) (lf 3391779) (lf 1396149973103861782)))) (node (node (node (lf 1597587) (lf 66524279136297) (lf 52232909938719) (lf 3350935)) (node (lf 100615985488019) (lf 140200686117039) (lf 128108608659625) (lf 12885991488)) (node (lf 123708011454623) (lf 8560262142083443753096) (lf 9445818464107210014928) (lf 11274715176)) (node (lf 1417261) (lf 122609976533143) (lf 141304359002361) (lf 16107765832))) (node (node (lf 7379382255801213173892) (lf 136901614297257) (lf 106390194929471084095537184) (lf 3424599)) (node (lf 7969714099905612644488) (lf 106115557171377) (lf 136904835670185) (lf 11275395112)) (node (lf 125905692565667) (lf 14832738501) (lf 141303956185273) (lf 13422362676)) (node (lf 7449485359) (lf 15101272279) (lf 9482770506746634698944) (lf 138553095848026))) (node (node (lf 401425) (lf 35738222026805) (lf 128108474179749) (lf 3506535)) (node (lf 10537361557) (lf 13758963909) (lf 139104127639781) (lf 16644104312)) (node (lf 127005338443943) (lf 14966972615) (lf 1925307) (lf 125356540198966)) (node (lf 106114751783081) (lf 136904298930329) (lf 3244303) (lf 136354877866086))) (node (node (lf 10537312403) (lf 1135011022429847708) (lf 127558852591782) (lf 3441021)) (node (lf 10671579287) (lf 127008023044291) (lf 132507192090799) (lf 16912621692)) (node (lf 101716705222823) (lf 8855446076609906933904) (lf 14093889002892771967038) (lf 109964048269376)) (node (lf 101717107859607) (lf 14832853149) (lf 3424553) (lf 101717107859607)))) (node (node (node (lf 1122437) (lf 66524816023605) (lf 140202833862863) (lf 3522881)) (node (lf 6715326495144419672198) (lf 9371810785588751483038) (lf 136904835915977) (lf 15033475168)) (node (lf 7084274890716363292816) (lf 58829979607107) (lf 9445818464106941382832) (lf 117659019165736)) (node (lf 7315365933) (lf 122060220711062) (lf 141304358969537) (lf 123159664394326))) (node (node (lf 1679517) (lf 136902151184537) (lf 123710025212065) (lf 3391835)) (node (lf 1269787) (lf 9445602264933595545776) (lf 59930564976683) (lf 12483354682)) (node (lf 1368103) (lf 5436465227) (lf 140754200363192) (lf 15301640244)) (node (lf 11879702695) (lf 123709622509769) (lf 3195139) (lf 128657893703776))) (node (node (lf 1450129) (lf 35738221977645) (lf 129757741613220) (lf 3342701)) (node (lf 14832378013) (lf 8412634141899923931268) (lf 139104396091597) (lf 10201735192)) (node (lf 127005875364007) (lf 1712209) (lf 8389369917) (lf 136351656640566)) (node (lf 132504104607917) (lf 1558297154291458122) (lf 3408153) (lf 138554169589866))) (node (node (lf 30238247673875) (lf 35738356244511) (lf 66527500755045) (lf 3408255)) (node (lf 14966579351) (lf 8486466157489772093574) (lf 140203907735759) (lf 102264782405656)) (node (lf 8560081976655523119240) (lf 14765719748) (lf 17114718431) (lf 125357211287616)) (node (lf 101167352037526) (lf 139103322218701) (lf 3211569) (lf 101167352037526))))) (node (node (node (node (lf 1204357) (lf 31339772813353) (lf 1826911) (lf 3424567)) (node (lf 47832446984211) (lf 69823216705583) (lf 57731273269289) (lf 10200743941)) (node (lf 53330676293663) (lf 99135754527527676485877768) (lf 132507192107185) (lf 123155503644696)) (node (lf 58827831877675) (lf 1761367) (lf 70927023808609) (lf 138551351017536))) (node (node (lf 1122439) (lf 66524816023593) (lf 140202699579551) (lf 3424585)) (node (lf 84628054252196339615170568) (lf 70922862469153) (lf 132506789388457) (lf 1966213)) (node (lf 1306066984232058915) (lf 7315497035) (lf 1024101) (lf 16107503656)) (node (lf 15906250925) (lf 66526426882121) (lf 141304224686305) (lf 136353804124246))) (node (node (lf 1433735) (lf 1531963) (lf 9445746397716005191840) (lf 3440993)) (node (lf 102814874558611) (lf 13624729795) (lf 16040960235) (lf 15033491552)) (node (lf 56628540153895) (lf 100949364644900102929465414) (lf 2072811) (lf 16912449588)) (node (lf 12819226791) (lf 15101272265) (lf 3547567) (lf 126459138850916))) (node (node (lf 10403111059) (lf 106115557187741) (lf 1612345848116068390) (lf 3375481)) (node (lf 2214846491) (lf 56630151028807) (lf 1957999) (lf 15033573472)) (node (lf 1384489) (lf 132506252353743) (lf 16980353213) (lf 125356808634426)) (node (lf 11363464596172608667668) (lf 1810525) (lf 3522845) (lf 139654620758136)))) (node (node (node (lf 1335431) (lf 35737953558553) (lf 69825498701903) (lf 3391803)) (node (lf 118207768879251) (lf 106115691372719) (lf 132506789404901) (lf 1089588)) (node (lf 106113677910173) (lf 8560226109437932765320) (lf 141303419347153) (lf 16107372568)) (node (lf 102815948431523) (lf 12617996333166656798742) (lf 70926889590849) (lf 123158724870216))) (node (node (lf 40134926082057) (lf 106115288719513) (lf 9371950412022486253726) (lf 3211601)) (node (lf 101715094462613) (lf 106115691421857) (lf 136905372803273) (lf 16912523388)) (node (lf 93469629776035) (lf 14027432133) (lf 2039929) (lf 12214255668)) (node (lf 8707709976289488486564) (lf 53332287234073) (lf 141303956250817) (lf 125358956118106))) (node (node (lf 1695919) (lf 12685107371) (lf 1876069) (lf 3408231)) (node (lf 2214830107) (lf 13490495683) (lf 132507057873125) (lf 1966087)) (node (lf 88859811120685952352403462) (lf 16040730831) (lf 2089179) (lf 117659958689846)) (node (lf 35737416622121) (lf 14564270233) (lf 3326221) (lf 138553766936676))) (node (node (lf 29139004497941) (lf 139101174472877) (lf 131407143297191) (lf 3187075)) (node (lf 10805829783) (lf 118211393167559) (lf 69826438324303) (lf 16643981329)) (node (lf 97318121824421) (lf 8265082710607389065360) (lf 1720445434923434078) (lf 136351925076026)) (node (lf 1396146674501730326) (lf 15101305051) (lf 3227943) (lf 1396146674501730326)))) (node (node (node (lf 1597603) (lf 66524279136281) (lf 69825364418591) (lf 3375425)) (node (lf 118208171532435) (lf 140200686117023) (lf 136905372803303) (lf 13422862408)) (node (lf 123705863938201) (lf 1663051) (lf 9445818464107210014896) (lf 100066832859176)) (node (lf 7315234859) (lf 122060287959238) (lf 141304359002353) (lf 136352864600136))) (node (node (lf 7379454313395251101828) (lf 136901614297241) (lf 106390194929471084095471648) (lf 3473751)) (node (lf 7969822186296669536392) (lf 106115557171361) (lf 8855486620552901755048) (lf 425991)) (node (lf 125905692598437) (lf 15906480325) (lf 141303956054201) (lf 14362001460)) (node (lf 4228243495) (lf 14564384969) (lf 9482770504547611443392) (lf 139652607492186))) (node (node (lf 663569) (lf 35738222026781) (lf 129757943210180) (lf 3539303)) (node (lf 14832345243) (lf 125907840344261) (lf 139104396091621) (lf 16912449543)) (node (lf 127005875314855) (lf 16040714439) (lf 1794235) (lf 126456051843126)) (node (lf 132504104607919) (lf 136903761928345) (lf 3260687) (lf 138553901154406))) (node (node (lf 10537345173) (lf 1135012671898615964) (lf 1071984270166769830) (lf 3506557)) (node (lf 12819095707) (lf 127008023109831) (lf 140203907735783) (lf 92369177608216)) (node (lf 128104447402121) (lf 14832836805) (lf 14093889002892771967038) (lf 117660629778496)) (node (lf 105015642742935) (lf 15101305037) (lf 3457321) (lf 105015642742935)))) (node (node (node (lf 1220741) (lf 31339638497305) (lf 140202833862815) (lf 3547567)) (node (lf 7895918115861830975622) (lf 9371810785588483047582) (lf 136904835915945) (lf 15301910628)) (node (lf 8264866511433774596240) (lf 981897982156300482) (lf 9445818463007429755056) (lf 119858042454056)) (node (lf 11611234469) (lf 1777753) (lf 141304358904001) (lf 125358687682646))) (node (node (lf 1679533) (lf 136901614182553) (lf 141302345490649) (lf 3440987)) (node (lf 50031738724379) (lf 9445602264933595480224) (lf 61030076604459) (lf 12886007872)) (node (lf 30239321546787) (lf 5436465223) (lf 140754200232120) (lf 15435874356)) (node (lf 12819243183) (lf 136904298930391) (lf 3219847) (lf 16107962464))) (node (node (lf 1712273) (lf 35738221977629) (lf 1062977070777794724) (lf 3285391)) (node (lf 12684861589) (lf 1630279) (lf 139104396091565) (lf 426001)) (node (lf 6715398561535624495238) (lf 53331750412361) (lf 14020102025498287898684) (lf 138550679928886)) (node (lf 132504104607913) (lf 1558297154291458074) (lf 3424537) (lf 16644964472))) (node (node (lf 47830433718291) (lf 69823350956091) (lf 57731273498697) (lf 3441023)) (node (lf 14966841503) (lf 1646665) (lf 9372026984762365821102) (lf 105563317338136)) (node (lf 8560118005452542083208) (lf 14765719700) (lf 1153061708313116862) (lf 126456722931776)) (node (lf 855785096552431766) (lf 139103322218653) (lf 3309873) (lf 855785096552431766))))) (node (node (node (node (lf 1335429) (lf 31339772813337) (lf 53332690034775) (lf 3473719)) (node (lf 47832447049751) (lf 69823216705567) (lf 66527500738601) (lf 10201636888)) (node (lf 53330676293657) (lf 99135754527527676485861384) (lf 132507192074417) (lf 125354526933016)) (node (lf 58827831894059) (lf 1540282755513507910) (lf 70927023808577) (lf 139650862661696))) (node (node (lf 1237127) (lf 66524816023577) (lf 9371954918371161194702) (lf 3457353)) (node (lf 84628054252200188107210760) (lf 96718788228421268288241712) (lf 136904835899593) (lf 16643981317)) (node (lf 11208532131) (lf 7315628109) (lf 1024053) (lf 136350717116456)) (node (lf 12684992677) (lf 48934106505241) (lf 141304224686273) (lf 138552827412566))) (node (node (lf 1695879) (lf 1414164371881812010) (lf 9445746397716005126304) (lf 3490145)) (node (lf 102815008776339) (lf 111063963566275) (lf 1071986469458493610) (lf 15301927012)) (node (lf 56628003266595) (lf 14027448523) (lf 2072795) (lf 17046683700)) (node (lf 16040452263) (lf 16711950553) (lf 3178765) (lf 128658162139236))) (node (node (lf 84672462880915) (lf 139101174472891) (lf 13208364209916567142438) (lf 3424633)) (node (lf 2080595991) (lf 56630687899719) (lf 69826438324327) (lf 15302008932)) (node (lf 89464347826474012186542088) (lf 132505178579145) (lf 141304224653533) (lf 126456320278586)) (node (lf 1499191) (lf 53332555817037) (lf 3408159) (lf 139654889193596)))) (node (node (node (lf 1597575) (lf 66524816023607) (lf 69825498701855) (lf 3440955)) (node (lf 118208171548823) (lf 106115691372703) (lf 136904835916005) (lf 12214902838)) (node (lf 106113677910169) (lf 8560262138234951729288) (lf 132507057660081) (lf 136349643374616)) (node (lf 1053937981860438178) (lf 122610110881991) (lf 70926889394241) (lf 125357748158536))) (node (node (lf 110512261243017) (lf 136902151184567) (lf 1843297) (lf 3359063)) (node (lf 101715094446217) (lf 141300197744825) (lf 136905372803241) (lf 17046741118)) (node (lf 1351717) (lf 14832771277) (lf 8121032761) (lf 12482723892)) (node (lf 3288719399) (lf 66526963769369) (lf 141303956119745) (lf 16107913306))) (node (node (lf 927837191354318982) (lf 855787295844155546) (lf 6778560549) (lf 3424615)) (node (lf 85837127663781805736280084) (lf 125907571876035) (lf 132507057873101) (lf 1966215)) (node (lf 127004935774371) (lf 13893198023) (lf 2089147) (lf 119858981978166)) (node (lf 35737416605737) (lf 16711884953) (lf 3162383) (lf 139653278580836))) (node (node (lf 86321931657363) (lf 139101174472861) (lf 130857454854342) (lf 3219847)) (node (lf 12819112095) (lf 127008023060679) (lf 69826438324271) (lf 16644186232)) (node (lf 101716168335525) (lf 8855378520966094717072) (lf 1720445434923434046) (lf 138550948364346)) (node (lf 11437260579666835849238) (lf 14832853197) (lf 3375401) (lf 11437260579666835849238)))) (node (node (node (lf 873787397950718084) (lf 35737953542185) (lf 123710025162959) (lf 3408193)) (node (lf 118209782145171) (lf 105015911309487) (lf 132506789404873) (lf 14362386518)) (node (lf 123708011454621) (lf 58829979623499) (lf 8892402629997261095088) (lf 105564391079976)) (node (lf 4094042157) (lf 122060287959190) (lf 141304358969585) (lf 138551887888456))) (node (node (lf 9887797121271134814212) (lf 106115288604825) (lf 106390194929471083827036192) (lf 3490135)) (node (lf 7969822190145161576584) (lf 106115557105825) (lf 1925227) (lf 1105972)) (node (lf 774711505958748292) (lf 15906611405) (lf 136904835801273) (lf 14630469684)) (node (lf 7449468967) (lf 16711885015) (lf 3162371) (lf 125359358771296))) (node (node (lf 1187977) (lf 68723839311931) (lf 129757943210148) (lf 3391851)) (node (lf 10805813397) (lf 15369576645) (lf 132507057823949) (lf 16912539772)) (node (lf 127005338427555) (lf 16040845519) (lf 1144052859522465978) (lf 128655075131446)) (node (lf 106114751766697) (lf 1794139) (lf 3293455) (lf 16108044394))) (node (node (lf 702645114753925252) (lf 1564735) (lf 130857387475110) (lf 3359103)) (node (lf 14966579355) (lf 7896134315035445444742) (lf 132507192058063) (lf 10200973336)) (node (lf 101716705222821) (lf 14564237461) (lf 1720444884026638398) (lf 119859653066816)) (node (lf 104465954168998) (lf 16980386013) (lf 3162411) (lf 104465954168998)))) (node (node (node (lf 1351813) (lf 66524279119913) (lf 122610245099727) (lf 3195205)) (node (lf 7896026205551422750854) (lf 9371806279240076607646) (lf 128108608430249) (lf 15436128358)) (node (lf 8265006124671624773776) (lf 1053962173398221003) (lf 1024121) (lf 123156577386536)) (node (lf 12684992683) (lf 53332287348809) (lf 141304224751857) (lf 126458199326806))) (node (node (lf 918828892453732484) (lf 864792845495894168) (lf 123709890896033) (lf 3539291)) (node (lf 50031738740763) (lf 9445602264933327044768) (lf 1630363545496281162) (lf 13422878792)) (node (lf 56627600613411) (lf 6376005711) (lf 136904768684216) (lf 15704342580)) (node (lf 16040468655) (lf 123709622509721) (lf 3227907) (lf 136354475212896))) (node (node (lf 1812127763) (lf 68723839311917) (lf 1892455) (lf 3482023)) (node (lf 14832345237) (lf 47833655337027) (lf 139104127590605) (lf 1187892)) (node (lf 8486285992611741450374) (lf 53331750395977) (lf 17249050861) (lf 139650191573046)) (node (lf 7084346957107568115856) (lf 1558297154224209946) (lf 3473689) (lf 16913399932))) (node (node (lf 30238650343447) (lf 69823350956087) (lf 57731273498665) (lf 3473791)) (node (lf 1318945) (lf 57729796874311) (lf 9372022478413690945710) (lf 109961363914776)) (node (lf 8560118009301034123400) (lf 14497120404) (lf 2105473) (lf 128655746220096)) (node (lf 104465886920854) (lf 16980353229) (lf 3375413) (lf 104465886920854))))) (node (node (node (node (lf 1597573) (lf 66524279136309) (lf 69825498701915) (lf 3506487)) (node (lf 87421443301523) (lf 106115691405495) (lf 57731139051561) (lf 11275378728)) (node (lf 87045020344130017658339344) (lf 128106595147973) (lf 141303419363505) (lf 126454038577176)) (node (lf 58827831861283) (lf 1540282755513507862) (lf 70927023611969) (lf 117661166649416))) (node (node (lf 1368199) (lf 66524279021593) (lf 9371954918371161194654) (lf 3457359)) (node (lf 84628054252200188107194376) (lf 96718788228421268288241696) (lf 136904835899561) (lf 16644087928)) (node (lf 11476967587) (lf 13758980293) (lf 827445) (lf 138549740404776)) (node (lf 15906218149) (lf 66526426882073) (lf 141304224555201) (lf 139652339056726))) (node (node (lf 1433759) (lf 1414164371881811994) (lf 9445746397715736690848) (lf 3514795)) (node (lf 837756402579759250) (lf 1613893) (lf 1941613) (lf 15436144742)) (node (lf 56628540137507) (lf 14027448519) (lf 2072763) (lf 102266795671606)) (node (lf 16040583343) (lf 15101272217) (lf 3195149) (lf 16107995236))) (node (node (lf 1220629) (lf 139100906021037) (lf 1612349146650951718) (lf 3449251)) (node (lf 86441664369572614550798358) (lf 118210990497987) (lf 61030076833871) (lf 1966097)) (node (lf 89464347826477860678582280) (lf 132506252353741) (lf 1153060608667254972) (lf 128655343566906)) (node (lf 1396149973103861798) (lf 68725987057755) (lf 3277089) (lf 1396149973103861798)))) (node (node (node (lf 1335443) (lf 31339772715033) (lf 69825364451415) (lf 3522875)) (node (lf 118209782161559) (lf 140200686117047) (lf 128108608659657) (lf 12483338298)) (node (lf 123705863954585) (lf 8560262142083443769480) (lf 132506789224625) (lf 138548666662936)) (node (lf 1053944579064422562) (lf 122610110881943) (lf 70926620958785) (lf 126457259802696))) (node (node (lf 6198790635083801870468) (lf 101717107875993) (lf 106390194929471084095537232) (lf 3408215)) (node (lf 6789122479188201341064) (lf 141300197744801) (lf 132506789159081) (lf 10201653272)) (node (lf 125905424130211) (lf 15906513101) (lf 13872528070709319761976) (lf 12885426228)) (node (lf 4228259887) (lf 66526426767385) (lf 141303419248833) (lf 136354072559706))) (node (node (lf 270353) (lf 1548349) (lf 130307766132933) (lf 3457383)) (node (lf 10805813403) (lf 15369543875) (lf 132507057873069) (lf 16643981319)) (node (lf 100617059377319) (lf 16040714443) (lf 1925339) (lf 123157516910646)) (node (lf 11215841098488869093392) (lf 136904298930377) (lf 3211535) (lf 16108011622))) (node (node (lf 10268876947) (lf 864795044787617948) (lf 130857454854310) (lf 3416479)) (node (lf 14966595743) (lf 127007486173379) (lf 132507192090855) (lf 16912449553)) (node (lf 92919941079177) (lf 8855446076609906966672) (lf 1720445434923302974) (lf 139650460008506)) (node (lf 105015777091751) (lf 16980353243) (lf 3408169) (lf 105015777091751)))) (node (node (node (lf 565253) (lf 35737953542169) (lf 123710025162911) (lf 3440961)) (node (lf 118209782210711) (lf 105015911309471) (lf 132506789404841) (lf 14630821978)) (node (lf 123708011454617) (lf 58829979639883) (lf 9445818464107209818288) (lf 109962437656616)) (node (lf 7315267629) (lf 118761685827734) (lf 141304358969569) (lf 119861129461846))) (node (node (lf 1417373) (lf 136902151184553) (lf 141302345490653) (lf 3539287)) (node (lf 7969822190145161560200) (lf 7121298999747529801888) (lf 61030211084331) (lf 12214919222)) (node (lf 1026915284114751620) (lf 8707854109071898132676) (lf 140754200363224) (lf 15033172020)) (node (lf 7449600047) (lf 14564384921) (lf 3187075) (lf 126458870415456))) (node (node (lf 1319057) (lf 33539064504349) (lf 127558718357668) (lf 3457387)) (node (lf 12684894365) (lf 15369609413) (lf 132507057823917) (lf 17046757502)) (node (lf 127005875298467) (lf 8781650092566125297862) (lf 2072701) (lf 16107618358)) (node (lf 132503030833321) (lf 51133398212635) (lf 3375385) (lf 136355146301546))) (node (node (lf 1237015) (lf 35738356244535) (lf 1908841) (lf 3383707)) (node (lf 12819095703) (lf 8486430125394151096454) (lf 132507192058031) (lf 100065759117336)) (node (lf 6789194545579406164104) (lf 14832672917) (lf 141304358756543) (lf 123158187999296)) (node (lf 104465954168982) (lf 15101304989) (lf 3178801) (lf 104465954168982)))) (node (node (node (lf 1613957) (lf 66524279119897) (lf 122610245099679) (lf 3375433)) (node (lf 1253401) (lf 1581121) (lf 136905372803301) (lf 15704563818)) (node (lf 1335331) (lf 5436448843) (lf 991333) (lf 125355600674856)) (node (lf 11879686309) (lf 66526963769431) (lf 141304224751841) (lf 128657222615126))) (node (node (lf 9961593105864873607174) (lf 1116994424628641944) (lf 9445746397716005191888) (lf 3318163)) (node (lf 50031738707987) (lf 9445602263833815416992) (lf 1630363545496281130) (lf 14362402902)) (node (lf 30239724216359) (lf 7449747535) (lf 1153058409375531192) (lf 1966132)) (node (lf 11745452199) (lf 136903762043081) (lf 3449251) (lf 138553498501216))) (node (node (lf 10134659219) (lf 68723839311901) (lf 1612349146718330950) (lf 3342709)) (node (lf 14832607389) (lf 56629748359235) (lf 139104127590573) (lf 12215001142)) (node (lf 8486322024707362447494) (lf 12396576851988690042896) (lf 17249050845) (lf 105565599039546)) (node (lf 8855301943827497320592) (lf 14832853147) (lf 3490073) (lf 17047617662))) (node (node (lf 47830836387863) (lf 69823350956063) (lf 66527500755017) (lf 3506559)) (node (lf 35736342749209) (lf 99135754491495030974873608) (lf 141303419363565) (lf 117657945423896)) (node (lf 8560118009301034107016) (lf 14765555860) (lf 70927023841377) (lf 16107700288)) (node (lf 1515577) (lf 16980353181) (lf 3359031) (lf 1515577))))))
set_option maxRecDepth 524288 in
private def p2223158 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x640174031803200c2006c00d0099002e005804c8013002402640158d9a005232ec6bf0029196e35d80148c8f1adc00a463f8daa005231cc6c3002918d636880148c4f1b5c00a461b8d920052308c6bd0029183e35a80148c171abc00a45f58d8e00522f4c6c50029179635880148bc71ae400a45e18d820052021c043002901060208014805300a400a4027804e0052011c023002901160228014804b009400a40358c2200d201fc63f007d0dbe32d836e86c3196c1b040018cc200022eac66b0be9048e33781228ba719bc31c45cb8cde182a066c61b0199172630d860e8b7b186c2f045298c8e18d21a1c65d06850dc632f85288687189c1a141238bd2048a073c5e501cd03362f180cc807f175401f436f8ba600fa01ac5cb00690d862e48034800316f400042c980421ffa0e7c02911e9041e253884e80a301440e7404f809e041a084c04f0211052e010814a802f005c164405380a60d821afc05306bd016e02d88ec86db00a4441436b80b60dc217ac02905e90be601482f885ef00a417b4033804600ca0eec05b06d5046602d836e80eb016c1b6401b803601d202cc05903b9015e02b8118805f008c0174031804600c208dc0570235201601488048133009404c409b804a026a0afc02702bd056e013815a813b009404e41df80b2077a08ec05702390586013816082bb009c0ae42d9803e0b6209bc01d026d04d600e8134922b129c29e4657820a085c153434b8a260d2c28d46558cba195a2e6c66f0ca9133e1b38444899b1334267803c836f173401f41b5836e06d40f3440d881a15ba489c40f07092446040820503d622c41c5466d822a0aea0d7c1af035a079a30ec66d0c39243e01680ae921b2054457490b827207aa484c4e50ad5241e2568538920b129c29c490385a6114a440c4d71101240601f85cd0bed23fe0a981f491fb0a0412348fb84f61d2247cc15703f9231604088c511ed21a607b886891ef02041d2838891eb0bd41a383530a2923ce1ff83fd007923c61fc83fb007923be01c803b04dd23b6197836a91d7082413b81e691d304bc22a45c18906050c2e0845e90db009c43648e7893e116a472c1a104dd238e1da837a8b9b19ac2e648e18b2a14da333c67b0bb7199c2ed48df8b3214ea46ec5ab10d5188e333862291b70ecc3fa46098c36182246cc38508be235e400863291ab22d42b548d3891a11ba468c3af0a5d233e16d8384919b128443f48cb89a6016c02c859d093e146a464c27b0ad9231e040820b115e09f4462c8b103d117462e8803e8fe3122c22946758cea1fc429748c3891214ba376c8c30dd921be43784309187148436e46458c8e1912460c105115e22fe21888bd8c5a1902378c6f10a4a1b72449c2330169193e04788928b83193c2e0860503cd22ee08284309173050c23048b78cf6180e3338602916b19ec326c6670c9922ce1408574916318d43238606915f02041c348ad84622272445c587111522ae0ab8470907b09ec41e46198d020a9c2e1c5c30c3122a6272845e914f10242b548a589ca1182451c081114309dc0f4467787c60b1c1bf45ff8bfe19dc2eb45c78b8e00fa2e2c5270db916de2e280348b6b16dc2da489f8306061c1ed83d9017602fc18c83150ff521ee1b3887a913b054c0be483584da20d244dc32f0656114a0aac4f702aa11ba44cc22903e9224617988908f1f086c01580a68e4322643c784870e41226623d847d0e2d225e2a085450fc6101c3d7489589e611b2449c3b7072d189632e8624912313d4236488f827207e2446c4530aca0de2445c409111309f42b74887881221cc442c815070918c633386308c5b19dc316433f85ca117a19ec33d067d192632486770c3d220e16082f69103135401e45f18cce17c243fc2d508a521f626c851a90f7135428d486789b2219a43cc2e5070921de14381f690eb054c2374873881215ba438c2ed08d921be416864090db070c026486b892614da434c0fb10110cfe19f856a90cf136c01e48658ff217b22efc6470bbd218e25585368b7f19ec2df860303cd119e272846690c30b441bc485f8bfe19dc30946658b7e19921a0c56f068215b242ec27d03cd216611685ad10b1216e0ed82bc90b30f1429d485785ae0de242ac2d7007917ce2e085f290a7137c01e48518936213e11b8538909b1234236484b8b5a14da2fec82d0bf921261da853c908f0ed429d4845845a0a3c0fb4843876a2106246853c907f160c41ec4070add20ee2018394907308dc0ed817c906f0eec406483584d600f2419c5a10a7520c61678378905f0b541fa8378905b19dc33a482b85c6117a414c3c50a6d17ae33085ea904f1684412c22d0a71208e2d58821876a14da40fc5a1103b08b429d481b891a14da40cc3c90a6d205e2ba88158c62199c33d481389ca15b2408c2ed101f0ecc1cb480d8b5214da405c6770c9120261da8394900f115c22a833309ae00f2402c353038e0132401c6051003197432747ff828e05242dcc5b900011ff604081e88b9f050c0f345c78b9e16ee01a85bb0b8d16d62da80008ff7000401a85b50cd617123fcc6770bfd1fde140856c8feb0bb41c945b9807e16e433685ce8fe7173c01f47f18cee198a3f7c08f072d1fb60a984708fd708643a447e98fd21e641d487868fd30e7c1d1878a8fcf08343a482190e550836103820d0e5d) (ReplayFast.packedGroup 6 0x262c32949d38b3214da368c5ab0da127462cc86ba90cb07ac4328164925f004400d440b881624ba4e7c6530c1221724e6c587080e22224e5c40f10f127262468538882701fc2098386938f09f43fe47ed89221fb2152c5210db9065e0cb82a4938b0e8c36b49c3900219f432d49c18a4e1b724dfc5250db902de05b80b500be02724dec1db0a2526ee25682310a71260e0fc898303ed26e61d286d6936f0ed41bc49b5866a037c01e435789ea10541ab49b386d20f0c21f49b1892e054423746df8b32214231cc6df001600240068638935f16940ed851a8db311bc23682e902ae00a22f4c6d90016003400485e8935b08040f3496981b6006a001c00312d125ee001897a90a7000c42948558006215248fc003123d245e00189168d5b000c35640438006010a020c003008100960018024808b000c02240278006009a34fc0030d3d00a6001802891e7000c479488180062202478c00311e1133600184cc90cf000c4334835800620d2403c003100d00f6001803c9357103c2b549a981b2046a217c409085d269e1a481dc934b12b429f49a381e2026a34dc49710e917d61e78536803b025c003c41f0729001603b81fc8007000c0038005003a17d434d49a1812e07f24cfc0eb0579223e03b888e9313103c1c348e780ee09d40fb46a7881e15ba351c405070d0cee2cc85388367168429c401f8456023c43b401d803e00740d986a706761a8c26988e69307070c0ae433b8006001400389830c6906ce00380050006005400380050006007c00e845909a626220d6c1b3035a0a92029c33b00a526762a086349337180c33d888a93330edc1be4997892e11ba4cac49b0a79264e29d8537094e08f22ffc0a30bfe07aa4c8c14305ca24424c7c5ab095614fa0dbc4eb036d263609c868e931718240f549898a3a18d24c3c46d08e213dc0ad4985847614ea2fac5270be9260e29285f4930303bc08e48f787620dea46bc38911ae118a150c14301020b94241802b11ee18cc31b85f30b7a18240b380a5054207b24bfc369061d255e29287e48dc703bc02b46278dc6002c0048626926716ac499485586f60df406f885485a30b444ab497d87ea10fa4bdc00b001a00924bcc39706a20db21d7c3af074a1e8a284c509089125de16b87f092eb0d9c224497380be006a4b8c0a50b7a18da4b7c5ad103925b618382c105b125ae1f5837a92d3105c20a891690a71374429496787ea0dea4b2c3590891258e249853c927b088449e496184420414154495f8b4a1cfa4aec48f10fd256e16e838492b30b544abc3b306f10dbe1db837a82130dbc084495587a6197a4a9c2d506f9224e04783c111251fd61df87f492a309ec2b7494f8996114a4a4c48b09a611521f4c3e91291253613d894b84a2195a4a4c0bb07b5179e015830086df0dbc2f3494782b211d24a2c0d100c2006a4a1c2470b9618524a0c80108c924fe1ad82e1060524f613d825492770f2c494448588ee1214244873910fe1cc212ac255020a0a9a36ec6dd0012003400585f4927312ac39f49378456052a49ac00b0bc1186e005861a925b1d64496870c9267127c412493189ca1f42497c35b086924b6201840907ca1e8a495c2d508b524a616a8378867b102c19e492789561f7241dc6010cf207a42b780771075249607e82be92370f4c48d49238f0a09dc3ae492187821af248fc15705e6245a48ec22b05710cf619e842e9237129429b48a78472229a48cc49f0a71245e0068009004d0c8e25f8323098123ee245845491eb134c39f48ed89de11b22e4c5c90d01229e1e0853a9137100c03b880887cb0edc0a0c08f072904f60a0813d0b710d761f2835d085d225e22b8453034e04d2441c89b03b9052e04781f6824305a40b3812102951ffe0a188a48ff720542b547b385ca1e423d4c5c30d011e5e24f87dc8dc3127c39f46d785ca236236ac49f08a91b4611c853e8d9b0a040f446c98cf215aa363c35305e91b16245873a8d870b3c1624285868e0772141c2850506171a360c4930a711afe1e686bd846614ea05fc0bf0ff51aee1e686b880471b8400680090016008a35cc2390a750d861198538809f013c1b085e684471cd42028732843b087411182190e21087638a821d0e5d1ade35b8211043a1caa35bc711040e1c4a35ac6b50d6e1ea420787988d6f101c20487968d6b1f043d384050f65108e44b87bc88431084211800c8d630d241a8830e8d5f02041c546ad910200f416b84588d5707040e2812a8d3f00a401283968d3b0d241b54699820a10ca349c6950d251a5e13d82810e911a562b7842711f51a4e3af88890e8d109e140856e884b109c02484248d2303e404d468f916207aa02ac0550d1e0ea41d787028d1f1e2c1d686fc80ab1ef438683ab0f2500ce02a80328d1b1a34389820b0de51a3611082090ded1a2e06e840106f103761be80dd06f11a1e04a81f68d0b008c1f386268cbb1cdc399839f0e81049e093865c8cdf1bd4119872a8cd71d4411987048cc30f2432fc4a50a7919760cd81348cb715fc45340158d460052323c6950cb918fe348865a8c731a3432346358d5618fa313c6990c71186e35386348c231ab4313460f8d3e186a305c6930c2117d6345860e8bd31a1430545e58d3a17d22f1c69b0bd1178634385e4809b1a3c2f140238d2e178200cc019004500ce00c8032805f)) (q (ReplayFast.packedGroup 6 0x2bbe508856e95db0d241aa851695d71df4444875495d3127c5364ae780b2145a572cab30ad52b8e3aa827d0ef92b860c5812a8ea71dec13e8752942328443ab4adf8a461ed2543c7910f421cfc38583a5150d2b7638888b90e552b6e03a80490692031a56cc53104661b8a56bc5270e7d2b563e18ad38a4e1cea548ca910fb92b462a787d891d7050c4754acf92a21dfa3c3c745075f1cb44a8872e874f080c3a043a387460ebc1d38786959b0d4417b4acb840e1cfa491c9f90885018e03180248edf248c3b74ac98eca09ec3bd475f84fa1d7a527ca4f0fc52b1e3db833f0f152b163bf82770ead2b0e02f8024843f081c10f86f69583149439b4abf8ebe09f43a34abd872e017c34f4abb8f4a1f4c43c879487471bfc1d186fc88831db4140875a81d30f8422080e9018d2ae63b1827b0ef12ade3b6827b0f051d9e3b3827b0ef92ad613b877895671f3c27287d49563127c25582d8955f128c25782d88b1316243df87e10b1e1e0a2c4c5890f0216343de45898b12162c3bb4aad8fbe1eec2c3877e954f2a9c3ef4aa980922aa237cc76101021be2079c0f701e6019402041bb838e06ea555caab0f7e161c3c14aab8b0215fc3bb4aa980960a72546c1d915192a9e3bf85850fb52a965418aa38f92149c3a04aa1848e1daa54fc251048d2a762728574818f031c1f049f593ea1cea54dc2a1116e15d23aec75d040e1d1254cc5ab10392a5e20e800d00121a7a063c0c706f52a165428950952b0b0417a4a938fb213943e94a918efe16343dd47eb94de1cfa106c20d0eb208043c0420d841a1faa547c7df0fb6160c3dd4a8d8b4a145a063c061018d2a2e3e68a898a4e1d12228c45102552a1e3e787230f221d5c38589910f410e361c682f4950b1ea449e4a838a3e148439c4a5194a21f72540ca530fb929fe45a87fe94fb151453340c781a2031a53bca730a8a29da53dc49f149929de53b8a4c94f3149439f47e98fd21e4c3d1839d0f7929de24f8a6794ce29d6292851d0e8129ce2a28a6c94e31cdc2bf874494df149c3e34a6d936a297a498c9310fad29ae3e284e50f8529a610e852e94cf1f84290874294cb14843a24a638fba298629187c694bf1f2c293874294bb1f943d284090f7d296e3ef87a108121eea52cc39b14af1e843ef87cf0faa1ecc46cc4e511b129563ef87cf11aa1f523d9c7b30f9d294e3ef857f0f7529463ef85810efd293e3d184090f79293639f8a4b8a4a1f72506ca0d0fb92926290873e948f0b240f3489589262252138c039007609c2308c00b0c2125d62d78974948b0cac19884489487076c24b817c94830f0c51e4a3f892211ba05fc0bb017d28f624789fe9477149c2f144898912234251cc08f077a0e5251bc4ff08a90bae1d982ea88770df406e801a884310840a781fa886f10ec21b8378932f13cc4cb4a3585e200a20ddc1bb0a2d1846004800d0c210c0e28c8511034601620b3c5f30c4a059c18181c906b21462519c4f30b3615ea323c00d0012002c32343018012002c00a40538602014c182417b82fa05ec0cf81de90af215c01e4a31868e0bd20dbc4ed036d28be24b89ae945b13944d84a2b91c626dc06d8333007928a6039803c944f0ed41c94a2589620f24118853c8dc71124371843e94470f2425588e0944304bc22b48d589ca23544524a1f8a4e1e6a363c46f0d8e11c2134c5250e65098e13182610079099e13482670079287618a85c683330a1c0fa41978332065a4dac5230a4a1ce22e2c5c51369000e2e2800290a7171442948558b8a215248fc5c5123d1ab62e286ac8017171400540098b8a0022006c5c5001910862e2842091e7171447948818b8a2202478c5c511e113362e284cc90cf171443348358b8a20d2403c5c5100d00be2e2802e8063171401848058b8a201201ec5c50079286e3d886a70fc928662e286f100120034005802908e50fb62e283f107da00f250bc40510f12856117814a8c371714006861a9427171447984e094231f7c13e877e941f09f40f449358b8a003449a49e58b8a07e423889e508dd28363ed85890f75282e02f809886b70b8c1ad8302941307140ad4a078b8a0fcc1fb803c940b15cc45a8460940709f42b94a0186361cfa4ffc5c505aa24a4229845701ba0cd40d3803c934b050c2418462863708dc2d589a485870d34161831a93fb02540fe46ab825e1aaa4fdc01101350d5e179836306ad27e606a805693ef122c23742eb85d60e4a4fac4e50e79278625789e08427084c39545938b261cfa4f9c5c50a2614440ec836711e220d42b34093812601024f8c27b0e5d22660a7889893df0eec1c949ed82b211ba450c201114127ae397872b0dea1cb412ac20b04ee09524bdc5c5001225ea4f4c08d0729279e2e2800b001a002431a49e581ee20124f1c02d02fd2786016817c93bf071437849c7812e0e52378c5c50de104f61d2813c938b082c4e342a1840a1ff209ec20905410086010813c936311fc4e2493d8b0e24f212ac58d04a925de26a8976929b161c4a6493f873a24fa4d1c4f71361245e1d889668bcb17140058009001a179231fc5c500160024006863e9197018c4d1486d8b8a21b2378c00b122d1bb609a84588dd30b541bf46e58502079a2e2c6f10b8a1b9437488cb0dd927761ce887893b7003c00d49d988e20bd400982cf112d275e13e89ac93ab) (ReplayFast.packedGroup 6 0x4c2a3813702ee04e42a187df15661dec3b285710e0d1d9646a8767140915c656487b70e761d942b8894b8f52252a481c3b512051df61da877d104214ec5c084a7093608c44bcc05f10c6240e4bc880890c70ed42bb86a3809203e42dcc36d144d15de505809906f600441fe82d88a1712b42ce882080bf0df421d805f002220245668396855f02041d086a28297224c157814a884322045c6803c86170f145bc42e380260b4e09286c6859b134c46642b785be0b8c2dc41d18b56218a0d3c5770841066e24d8b7a815f151c3b4408785d20b34185406d807a214c481402d805a08d40e881db1486278c378810d00da069c0cd81a5056e0f2c584406d805a076c11a8a4313c60534169810d007a04dc0368b1705d20b34185808715fe0afc07b80db015d021e2858ba280db08d4036808685a700e401d8365026e0b4c4408b690615243e11a802d172205f20e8c15103a205f2043c087021a243a47fc8ff02a627925d1c48f08a50c265d08453009606f418485109743114c1a5851b06130c244414b9f8a4a1cd2084c5a31365038e51e87308197038c065810895ff043457f4b9d970e1e0a5cdc5cb153d2e6626b8514972f122c2364b9586da114a5c9c12902b52e464f18161824a0582565cacb0ead2e3e0a98a3e956b201c099803c944312341a747e7956a1ce2106c20d0fce1d0210fc4a91441084e10f82130de92d762478b5c96d70ba41624ab58ea22ad45b54b8d826211525c5c7bf0eda1e0c4a58742856f075415b816d03552e262ca86c0970f1494397417b82a605ea10ac2150de52e161e68b5a9707047406a80d906f52e061e6898496ff149c39b477d87921df240cc4a51031262e172898a9433124c50c498b934a050c4c54b7d85ea0d3a5bdc1530462279447f4b798b3e14da50cc4f314312dde2d5882496eb180c5a1415582aa002a5b9c78304fa1d6a5b8c74313ae1e0a5b7c35106aa11b20dcc1bd037211ba5b6c1bf038211ba5b5c79b0ea20a843824b6988d614525b3c34f10da20142374655897a19542b64027804e00a42384b658b422142501c409110a280a1a7c47113be11b21a6c34f069a11b25b1c46f06a611c258fc5a9095a14fa390c7210f1a2c7c3e1460f8dba24d431f800d0bca183c31c4b618342146a307c9cf0c1d2d7e04086fa816f08e408b80b696bb115c0d38452827b1e943e987950e1e1c9c09e875a96b708ec48a4b4583a60a2c5a24907846e16ac4834b49811e08cc5a4814a8f7312b450b471d8f6e1c7424187b896b3025c4bd4b578fa61efc38787830eb61f64082820b04fa18625aacaeb0ea615ba5a9c6f50a4a1c3a5a8c75b0a4a1caa08cc30f061a0cac08c475f83d21b343af4a1784762cd2482c23112091df625885368ef71dec46a877c883b107420f800b142d2d3e10082090e212d363ab873f168708040f4445b8266116a571cb430ea62d0c4848ae296532ca43e74b4b826611525a4c86d03f12d1e012802703f12d1615e82b901ae046a2dfc5bf0ad9255611c895496872acc2b94b4189aa240a191c039006e13820c4c18906452cfe29287be940710245014b31893e253a590c3d309622c8205bc3d1016d2b66040868e952f1c143a88a8d915e22c44514a2b91620a8202dc51900b6144a4c7c23907a6263a305c009001a002c30547a796621e9a197c32f023121f61b2887c8a6b14d45154a17883e2a5a2e2c5c5142d291e0f480850106291a443c39d110d2a162bf8a84945708b456c49cf842a273a074c3eb01d127ce2d789f289b7136c5464a17835228aa509c3351425247e1ce8a1682b3056448f469784861a5a593c29f164d189e2d28626967b0fbc1bc4899851622621d1c52b07450e361a8838c8b8b06a42e249e3846a278a59dc4d108a905160a28460967305242304b37881224223b8c78b0ee21cc44a686fc8b9309ec46485c9153d2cd61e0853c9667146c1a581dc96631dcc2c38798965f1cdc39785870e892cb645b86cc9657041430c4b298f22120c391453f87a208ec29f4b27964a082c37a48a38416228a592c201040a1bea591c5250e752c8611d853c963f120c38f4b1d8f52253256dcadb01d12c6e101821b0ded29ee53d8a6c80bb09dc02e4b1987d60f141bc4b0380122c0a4c5c653041e02044c5485f90be23aa0f6c8b703d91af61e886bc962f0494013488785ca221a58ac5230f492c4e0088098962327d43a24a6b94d61f32587c19f034a0aea26fc4df02621162586c7690f9e2c2e3bf875711d61c8a584c0ed01ee02d2583c1d5056d0c060068300960b118c328852910f12c0e005800d0bc52c0608a844495ff08d415e462b8116009230cc61910250eb639b83ad0de908663bd82190e75189e26d826b0acd10ce006862686bf08d408b82be820718ac3f9835f020610ca49ac0091269228613285668593168c2b340e58f9e22943ea405d953e2284072805d0591195632a867c81130224012406980d2008257ecab30ad92bee2e684bc95f31e5417287a489f313e428b4af7852e0a5400549cf8286273c3ff461b8012186a3dcc71d0f721ffc3a74273834a09ca34bc6970edd10f621e82ba95eb149439e47c195be1efa3c2caab0fca1f042c6878495e7148c3bc4aeb8ad613945754ab5956a1d8a578caf10fc61e042c387bc95e32bc42c285830eed2bc63e0858f0f09))) (q (q (ReplayFast.packedGroup 6 0x244df86350a8a008c2078a8d0099082e006800b001226742a580230012002c00680b50c8e02dc31f81370c7202cc2918b03093e23841e283cd08661a142f4858d080a230205bc5ab016e082c41086468417082c12c8a230c15096610580b7026e18e450c85e50de2003400580090032096449a85ab131617a411c8538816f1bc4006800b0012006412c8935026e18e41058a190bca050c2a58023016611dc255860b04b6191c172846311ae194404085290bd2247c05b843284b7003400580090169082e378800d0016002400c825904161b7212cc4ad1071082e3088935026e18e42d5800d0016002405a86bb0c8e17a40c4860b041610cc1e2886b13161792105c1890c1616ac35d85e90012002c00680b50c8e24d409b8639016600a420489910bca124c4c341898792074209bc00d0016002436e8137126628ea09bc0090016003436e81370a4a267209bc009001600344bd86f10dba149431a813703f902d61da869e816700340058009032a082c2f480b304662d1a059c3010012002c006839b032a02d4059861111c2127c08eca3b0db902d610585e906020024005800d0736065434f86470032263c05b860b073a10ca059c009001600341cd81950d3e191c180802900321b740598433073a182c255830d05aa28ea059c1950166082c2f486dd04760024005800d07360c040c485a910d6183c29285430c6902ce10585e9060206540c4839b001a002c004801912f6258c05a80b3137e035431a811d163e150c307420b86020024005800d0736065434f8647005200641d283a10c1610cc255897e832b0a9430d41898736002c00680090052006423b820b0bca06240ca861a8313002c0068009002a002c0068009005225ec12c860b101e0964305839b001600340048029003211dc0c4820b0bca178c23e85e1061e0da4219864716420e842f4418984b2182c1cd800b001a002401484770032062212cc20b0bca00340058009090611ec2f08b030736281418d8b5b132617a42d483ab0865082e00486f100160034014847708e1065623c847f1606182c0c4c2d5061905261e1882e809b151c0264147832a14ea070ca6d0f7e28243c1870f020a1d6c10587e504fa1e1437786a90e861a4c4c982430b62127c29e823d02c603843e9846d0c062dc45a18147029201dc40484030cae1f645498b5715d620ec12c825b0d0217342e182a900a217dc2fc85d5031216ea32bc49f166227fc481446d8fa61d6c13e867b1026102e2a887d8832b14f425685b082ff0df419888e281c3124c0ff870f0eb6241c3c1874302fe0ed441b882101c223843df857d06f61f94349810507c6102c3ca83ab0aa60652205c81111b601dc2018746832b1f943d888bb0ee905fe3ad89070f061c3c3d2817f07360f143df8a090a961ec42028a8d0a9a1db20bfc49308d903863ad849302fe1d0c48387831346058c0ff870f0dde1b4c1da8837112223843df878513ce1f9408280e104fa1a4c2a987b1117627343a3867b0cfe1a0403b86030c8a170c408865705521e540ca81af00a20eac20589008d271e14349446d91c221ac50485a90f7d05fe387875b02fe152c47084f30f620e6c1da83c508da11bc3d287bf05b604e420289110e8505fe033875b0e4e07fc387823d0b56208429b87a507360f241e280810f2a297401580a30bfe175c09c862d08e20b6c357416182c205fa504c42d10531e943c2882893fb0f1c418497980b625e418146ab811a022c0aa8024869f0e4407c834e888f21345048470804f1fb4178815309222d8c5c789fd004e23e43558b5880af10fc22380d900ad25a61fa891712d2159a502c2311229278e471837d05ae10024e1c9c3067d25ae1e2896a92f3077401d805891771f9420387b090531c3c3c188290eb5226e3a885230eb520a63f28a5d10511dee3bd888a90df2c543cd48638e0a148c38748298ef622223bec70f0e4e1efc3c1875b0f621e543d28105055e00ac04089708ef719ec30189c48eef004c16089868eeb21bc4e6476f892616a4414476785ea28c402587668d2f1dbc34b8abe8e9b1d3413e87748ecf13d418147658dfe1e6445d87728ebf1a5c0f34753972e13d45104747911209f45ba867a8d271f943df870f0eb61d0c3c1876d0ae22532285ca6d0533142c14c87ea8aef1bd429387048ae3184c41686170c061a4c44d875e89630e5c1c980f90aed0a6600d877d076a0a6416b82cf0962238c2b88133025e00f4038869e8ae3157422a44b191e615945a5445b8d46282a14cc01b0efa26dc479856508b505de0ef875f0e561bdc3a4894d0e8d05ce1da897880371df42cf85a10b22142c1da84a7096214c424d801b02ee023c1f2864f12060d4406e8b3d130210a4449886902e607ea0bbc4770b4216442be817711e626dc48180770a861f7c14c8ab30c0a180c400867b15c6100c51382db08be1d4c2b641778b2216842be83b502ee0e5c1c980770806150c3ef8ae30cf6180c14c41df8e6e1ddc0ef874e853328445a6877e83bf09f45a14177807625b40bb401b8efa006c0bbc55f136d04de2a38298803712c424d8903094e218c04a8137144e25b401c83fd0036238a09bc3b5094e12c42a2849b1206218c04b877d0a6211dc2cf85a10b2215f428584030852012c09b855f06f504de04a8031003600e401b82d903be) (ReplayFast.packedGroup 6 0x1d8e47388728ec3148c53546f792121bdc4544729876a208429e82370b611c6e2a287dc8def100c16d8a2688e70d5c23944ab89561bdc39582170e911466397827d0e8902361e6823b1329001e1e0808d000d0efe1df887082e311bc0b8851881db0afc15c80ed13511bfe3ef87570e8e1cfa37cc395130202c236cc0910fbd1b5611889948d6302443f541c381b60694137415f8386057a2cec5ab0f7515de24f88e08a1302443dd85890ead121e2438b3e842b142437d82150de91426284821b042e1c52284c72f04421c4202bc2f7068e012402b44ab964e2c94397448781221eea0e5c407121105d6048877e81cf0c5c50e40b78a861f52048c1750122124c56a8545016e1674073881d076a0f142a086b50122150c0ba86bb0956072c249847706a6149c382879b14d626e21a9c6f50e662c444dc40e7812212ac0ba81cb0122124c0ba8ad50a8e167405b80e71242150404884ab092612b40ba83b50a76017c0ff890300ee025404b854306a6289c28485770806121a2bbc7c50e721d8c38287790f6a1f34128827b0b0e2caa243c4870d6215dc1d58b7e8d632a2429d81ff0aee00ac5bf85270e5e2cbc1d781050cf6176c052417784f6221a073c54502ea039c048849302ea2b542a081750122124c0bb86b10b3a02dc35f84771516103c2a18577137229ac2938b108cd70b945824177812212ac0ba81ca82e71c6c2078728816f19ac05b859d0d7502de36a809109262b4c36a817701221b542568487012212ac36a80b7012212ac249817502e61b6437a86dd93161cca36cc5270dab02442558493095a05d438f878d0f861d44382817313161e6a348c1f703ea1a44007815c8d7b0fe441a450987ea245c4b489f90a110d4e152896d00960d4c1a3803b09b22b9a342c79d11aa1e7a258c393072e12c407c8a0b06f919ae0488493095a11dc0ba85410cd61ce438f87510ef21f0c3e689cf0a861f12335c09109262b4c2a0866b0a4e024425687450e221cac397827d169e173a335c0910926150425684770c0a2004293874515ba195e2a189f4890f149c38840e781ce1cd20e5c78d016f149c398409182ea16742a085450a8e14e429b81ff07360ed41e283cd0d6a072c42789bb016e121c04881778a4e1caa048c6b50d2e02dc04885270d09024633d86810c06170c0bb80910df1171e34b87610f321bfc3d387330ee61d2c4a58888839715142a0859d0a6e0ed41e286b5079a0e6c29c854702ea072c11684870b8e149c38f87630f361d4430587048b8f1c44399872b0e5a182c37a44878a822a2a0e5c59d0a6e0f341e283c9076a0e6c29c85470a8a15040ba81cb0d7a1f320e5c23d03ca072c39c8ab90cae1ea433541cb8d6a149c38886db0d661a2439a87330e6e1cb43978b2f0dea1cc41d7861b0056121c33d86790cfe072c0e686230c62174c322893f08260fa41ae85c68d7b150454446b1943e1cca34fc2810ff91a4e024804709f91a3e293872e8cd71ed43cd866b0ef11a162b487350e662cbc353466b8b0e21ca32bc7b50ec619ac4a6877880cb019402042238e661cdc111872f151a1bd2048c7e70a4e1ccc39788a30de90096048802486e70a0454e4175893e167429b83c50cae127c269845508a6167429c817506120ac41b985668caf134c24f859d0a6e0f145d04651881e2a32184cba1061211521dfc3bf09320bb43fa8355084d191e08b85af057d18fe0238b448c7312845a0429183a60a4415e46358fbe1da43d687a1081e2542164c3f50591186e13d883d0f522582308c5a70acd183e39982230812152c3a2460b8102083c45788b10d9914fe2cf853e8bf30b6c271884c8bef15143d645e981021a3c15745e5910e1e92184c309033e016220dc6590991106620c841a82030b6c3f6406984360294051810100d1178e2d081068bc3132c36a441b883600522eac33f116a26aa2cbcb6313b111a6009800f162e11a422a45898b3e1af227dc00f11561b641a984fa81670124059447d81f6005223dc2f316de289a23cc67b139911b61e2804506f620c4038c071008110ee2d78b00843f0b5410f443385e20e4c20a8427872e0d3c1c943a387461e8c38683a50f2501165038856808711bc5b184fa80830104022804300290a263f1870d0f5e1d643b587a3081e2434213417d84c60a2415d4161895a0f344dd803102c205f21abc4f709ea005219dc40f0f610cce2cc8824861f16242a08af08603204446d849506ae0d3a045c89107260e54045808d02aa28d2152c2f706da09e6008843a84b722c44c44259824a056a07bc3c712cd008e3ff88030045009e5c7802702a61fb440280f703f108462078884841708d442d4195894e0cea09bc40f11b104762cb853682330eec5bc40e78a4e1eaa05bc79b0ef22a5c3b140b586660de2059c04b053501361d088c080530ed4176849911b61ac408c40238422050c3724019892211c200ac0090329003605e80ff04f2104403f8b9b01cd002e4c4840f0ff500260058009001a0054006800b0012008c30584ab003200a41e4830d05aa0472011c00d001600244e08b03004617a40268b850bc10136004800b001a02d4323802913822c0c3a985e505ca04dc31c80b70c7e082c308827d028626943298609135a1b72011c00b001a002405a86470416184405b863f026e18e4059800d0016)) (q (ReplayFast.packedGroup 6 0x1cbc5a7823d0dc21cec0a186f50e62262c39983b500be240c29e853b00ee12cc2d4859514ee1cdc3a285190e6a07b44e646e18e761bd4330873113161ccc37088488ffb08f43fe873b0e7e02445368661093e212442247fd847a1bd4395872f0ffa1cdc3bd8733076a258c39f47fd878a2104442853a89131bd42b485190e5e1cac2c2888d0e7615b433d86030cca283c3fe80770e6620442448730911b050c2df4179826605e2442c59f14d921d649789db1579186e00d83bb136e23dc4fc8449148a186a438ca0b16260b641be47ab8a9a119a2bdc57b078a1fec53c83c50af61fec3d5443f807a281c21f832b06f1069e3ca81a70e1d211639586dd8e621bd436e87108d2307fc29d463f822200522bdc54114d905b624684f3132e21340b68a9508ad141658d86f5041e1caa208c7a5081b02443d0428f877625ba066c49b10e9026e24985ab045a18fc147884503ea1a440ae857b013614144cf406b80d6033203fc41100fe0e1a13fc27f08190bae20a82ea90d7105c4e3485b80720d9c19886e290af154c233483d876a20f2425c3b50a7a20f6119805e90730f3443546c1847a1b02417c415082e00522cdc0c5049913e62cd84f8903b144c1a584fc901f0244536432d865a0772355c2f105e61aaa146c5ab0d8103c6145828d0029004600880f1001d004603180f1002120364f281f4900b1cb423385210ed50ef61de87ee8417045c2d7820a90070f1442547ff824a04d23fdc49f10191fd6197887e8ed30f3436844678e5a1da404885250ed90e2e484867b0c6219341c5888f08cd1f9e1f385348fbf16544dd47cd92060df229ac405117e247a0a3c231028d0d261e6853c80eb159c06d853500ea01241a489228f8b21ec269883511f6159c09988f08f871484396475f80e6214c22982d7059e1d7c01e47b5876627fa3bec96707ea01cc4188853008a1d7e5c6806e8e370094060c0c100c9186e03a8347082a0e4a1a9c3530e7515c60f285708b8f15a42e3438187021df22c3c5870c3512060f2875e82131c6c50640238902008a064c5871079030e1fa81088083030c02040c181820102062c0c50081025604a804080df01bc020406180c20102008c0110191003e00780c88133003c04c409b801e026a04ec00f01391d263d887bf080a1e9238dc57d020e2a4238ac5250e611bfe29286f48df717543d2468d80361c2a31acb730fc9146628c872a8bef006c11e453f8f7e1e0c082870e8a13166440e413d827a1e0a236c073079a02c221bc3f708d90e0634686fb0e2a083c3a44201881e1d2c13e8772834f0e94546411d8fca1db43ad87a50e4e182c387404389a2132c526401b8e7e292c2fb873f00361d5c2c4877f0402069c02183cd07021bfc21b87bb023a1f7c28487a1081e18d438d87230a7e292a31ac3cd0afa14da284c8210afa18d221bc6ff0e7e006c3ab85890efe08041e683810f22010c3e78509123e1e8450b88210e4610dc52545098c6219ec4e687df0a1214da3d5c5410fb91bfe37f87a98fbe1cfc2a08a4a8dff16243bf81a70e7e006c3ab83cd0702010c2b486ff0afa29444c284770f9e1c8c4e780b68dff1dfc3ab85690e7e080431a87a1081e1c6c39184a714dd18d62b4873f120601dc37f85250806101c3ee83930f760db41a3859f12f9162639f820314950f4e03983f106f5080e11c83cd1065069e1e68a790fba069c11c8832834f0f3453c87dd167a1eb439f801b0eae069c391820300860f4c29d84378afa167c2c887bb0fbe101c38d43d394f21f740d3872300361d5c1e683810f22010c3e783d30c0a20044d282db0f661e844cc80ab072d0f4e2a38b0c834f08ec39f83cd122a29ba00dc73f086e1afc11983cd0702010c2c487a1011e05043f783d301ba0d4417b801b11be069c4c080331125006e21b83cd0b121e8406e86bf07a60504119853d070218d44c085b11126006c0194635879a08cc31a4589879a08cc2c486359066292a2c4c6350702010c1e682330a7a11dc35f87a90b12292a3d4c3830f221eec2d88a5b073a150c52b46358d7e14262c88a4a886f1cfc5258043079a08cc29e8a770f5a1f3c1c084370f421afc2be81e50f22168428485910efe247c318867b0a8e18d221bc08f12050f4e21b8140870329e439f87dd07a60e0429387c7094a0b54446471b8fbe1f3c3ab8a1115de22dc2e7438192361faa021c0430f421ea438d839b14f21f742cf87bb073a1e4439f85270f8e257416a856510a601cc1c0471b8e7e1ea438d85a114951c6e29387c7091a1dfc3d4857d0e361f7c02183cd108208cc3ab87ab0f762de452547ab908207fc3d087ab0272266c42e47ab891a234c23884e305b6280a38dc71b0f531fac3d3c3cd10351c6e2c88a4c8087010c298c48d0fd5010e02183c1149a12662c88536877f12641df40438782010c11c8833108229b2021c73f0782010c4208a6e80870e4439f83c10086206c53740438e7e14c402187ad0a4a1c6a021c77f0fbe0f542be87570e7e080423d85250fba167c2a187bb080e273437f867b00ee180c1ca885d085204e402380428d0f004c1788446872308cc1e081410fde1e9c34383908f4f0f043f782f3028203ec5a44391946a0e4447c479f81f62d9a394c2990e511e762a28a4c8eeb14944fa405b895a08dc18d85ab03b60f240b0804b00b5) (ReplayFast.packedGroup 6 0xd405e81b70cb2132425f42678a420924189832115061ccc13382d7106a1cbc2c785410e8a101c1eb433796661cfa133c42d05a220d4133856306fe070c22c42d180720ff4168833706fe0de41db845313b625cc24484a306d61a741a38398867b22441ab89ed00290926290873f0a422a0c1908405049218c44c085410e8a10b41898365067a20d42d285430ace1cf446688f30e62076451686c516650cf62908a830642101412486310cca26042a087450b060e1416d85210e5e150c2a3873d119a1cb4398827b145a1cec2458b97067a11c4271852d090a04e438885bf0fda1caa1b2c2d707fa0cdc4bb83650f8e1cea1ebc24f0a421cbc3a286890642099c396878704f619e42e585d3048e09141eb889f085f150c39e433d8a5629a429787ed04190926541852111ea0c4c5418321080a19ec4be83110c861834290833d049e099441a872d05ae0ff419b854106b21d142c1842f0ad60f5c2718249030212ec262873c867b0c84202867b12fa0c44321863b0a421cfc2908689064216942a085430a8e159c3a2873d0e5a0f8c47985830ade0cf418a83e903220a0a4c0c52111ea2a0a4bec97d064125fe16b84dd066d25f62c784050a420a7c33d85410e8a25ee2a383ae92e3091c4b4c24507ae227a190c3210a8a22c62908734864314ac53340178642005a3aac3eb15b51ade01487da840f1f5c39e82070ea917f626987da82b31c6c0ac45eb8f7a1e8c52784050a961eba2e8c5eb0ba10e9e35b8725074e1d620f1c5fd03c51f2e457868c800300042e847c793ba1cc238bc7330e62262c37a45b58b6a16da32bc7c701221f2a2e7c2090b9d170654985c085431c640b987110de61c5c15088b10cad258619387268d5f1ccc39a86f50d5e1cc238fc78d0a461e52359c71f0a461c9a193c7a50f2a262c387404f864e013a073c3270d66039a034c32700d10ade3598327056d032e3598327019525761938a4680bb0c9c02e41038d660c9c08140bf8d660c9c05f41b78d660c9c0db4283864e1acc14140018d6600022dac6b30b691fce35983270fe5174635983270ba100fe3598327007d00d619380348b770c9c2dd45b7864e16da010c3270041227e3598327113d13c60cf8b3286371dec37a416181221d5a02dc5ab00b60c6c11b81db09e20f240b0495789060cfa4aac5250e211706393875b0fa61e5457c85c092971cc4292879490b7216c1bc493f940e23da42dc85b05b124e607d89e8926b2ccc2b381d911e51f160ed84970f8924ae0ec88f091db049c26246cb882a28e2359c6cb0d651b3e4ea84628d971b2c29086ce8da724ac09988f28d971b2c04886d30a4a1aca449c60f0e6d1eb625789bc8efb1eb404887ae86770cec3d243a187422442377cb3f0e6d13e62698835059110661f9897485270f1c3be423583b608d44f0429186ce16bc148829308320054222833509f11bb6251887a8dd70f341f2889301de2e0a373c2f10dd91b6e5878134864f1b6c37583270dde024437346eb8a421baa193c5250db50b0e265894f09de153c2628327058623b2497c7b112261e92430c03d140e218221bc45308aa0b5c0978133086e00f22fdc3c50ff501462fd80509247128c4de492185ae2cca3cfcb6f0f3d246e11b89148e27141438982050de524365338a83078e0fd441847f78ad626ac3fb84030e6628e4395474d834a036c01e42018ad615b4100874c92031c8c38587570c161e82473c4a50b3e17d2060c09301811b6636c874491b7236c3c248df8afa236445388db81222ab2055c0ab120523662be88a70f09029608282210149235e42088dd047921c61da88dd00bd03e61da8a27072e03e443848c186ce230246ac4e311a523461638b1891830fcc37146d98db2255a45fc04b008e10aa44ec5ad020d06f640c81bd12aa16c20dec8190cc216c411b802f061902b625282d5109202b44cc417b819a22740de817a9147152c2a287e48f530f2451e467780ce19da394c233069114c622b8125112d06ce11c8348805300a43d440af880a0132014c5310d1a29e43ee85450f5a228c3ab80290e521e84040840f070e18dc304830b0f761dec3bf81b303fe1b34057472994f21f742b485310232228c00d882110921ca445ac5a1047900a653c87dd0d1a006c55985690a620e6c5bc87bb07560e843c887a10e5200bc01448a394f21f7434685450f5a14c4413877f06161eec39f80af111f2c74064488592e22622298c7a90a622aca3fec68d0f5a1eec3fe87a090231a343d687bb0f421cfc3fec75714560aba3fac3cd170601bc05846ed877627bc1cb841716251a1e24686868d5f0e944e546698a4a07b2188c5210e5d0c3616a84a507920c4418683470fe9195e17283a50d5d162e44b845708a6049427f88d2891300ec26e86ec884310a407780b1091a25dc236842100dd120604f80910d1907b624087430dc212043a180e303da1d04395872f169e1c4432b8488890307b453a40e383da299c39f80e303da1d04395872f169e1c442a0874509121cac2718a8313ee151c09c84810e59038e0f687410e5e038c2c587430a8216143a240e38e561bd40f687410c1219a43978b4f0e22147c39c8a670ffa29a4468839b01c51ff647a84848dc315043a241ed847a07b437087fd0e891b865c4873e83db08f40f683c9127214f20f6c72b0e22)))) (q (q (q (ReplayFast.packedGroup 6 0x180c50780771012100c444867f0d0219142e182a9054e06bc12e825f0ab2041434c8431063e0ce41d585bb020500fe2c686170cf60aa4153827f0ada0d040d8825d007e0142080c027138a180c33d86a70ada1cd42a786b6815f2e1437a81050e66183c05784310e56190c51286310e62247c1c281010e7505b629289070e7d0096066852508ee05b41cd83c9078a0ed41e680250e7e09de5bb87110e6e1ccc37a872b0a0a21143078081115e1cec31b859703471824485402582da0f140668525004a1cbc2c68736804b05b40668525004a1b6439f83b50792149423b85950e221cc4241873b0b2e13cc2988b97059e1d9a012c16d019a149453c872f0a4a0e6c1e483c5076a0f3438884770e6e1cc439986f503da183c2418105150a1cec23385970aa614c40ab8735059e0dd401283e705b610c445e891282db05b43fd817194f203320b6c0cd0a4a1cfc066816d0a4a11dc47086d90a6e16ac0b882cf05ae14f438887370e621cbc241873b024a089c5cb846f050a092401e817d827207fc1bd83f101a61cd40bc872b02ae099a0bcc9cd116e2172092c5370b561cbc39887370e22238436c82cf05ae14f40ff857d023e23ec0a484e306ae05e409281310b2e00f443480731342235a0bcc06700de2b0c37a8105075600ac05385d7105a15ac20183950c1d05c623b85370e7e1c44398858b09061cea0b6c47713fd033623b80270fc203343e98a6d02e205b4393848313fe1e520b6c47714da2e14502816c81c314dc2d480e082e3009c3f080cd0fa60e6c1e483c5076a0f343ca87a515f21c3c24187270fba241c3c18743042e03cc3ad8829118a09dc3d540f3920e1e943df82310fbe1f943c28a5d110e2adc2a8838b0fb1033653680270fc211dc0798b85019a1b540b6c91b0fba1fec070c8e101c104760d18178819b2e141e483c5076a03343ee410b8f4a020410287e514ba22bc31b86310c1219ec0f5856b02722352066c031120e042c41488ad019a141c4dd410b97121654279816d172e0d1c0b840f38e8611dc173839b07920f141da83cd0b2e14c43ee82d7059e0dd4190884d0ea613cc52e802502ae04942348829023a201c27f8503021605f2012c753088e03cc01289330e3607dc440853306110c8639383c90f2a0f34387802b076a1e941e287bf07360b6c17a804b0642056c49987830ece15f429985950fca29741c286370c6216f433d876301490c8609c87a50f7e055c3ad89110812228c3a442e78e8611dc40d88410afa1f743fd88dd11c225dc3d487bf0f061f94019858b059e06d41138b9708de04e4142824905ce00f40ab875b047a275c1e9860308f21ec2173c7e50f061fec3df874306f604d435683ed01a6036445d82670eb608f43a3807708d9099e0f88064849300dc5cc819f100d089e40d858b059e1ea44bb88e10ff6210427f84f706ae13bc47d82270d8e049412c813503e20dec01b806507be1002113c12711c621a41138135012600dc404841f0801089e5c6803d10aa0fb4069824d0aa906d640d858b059e1ea43ca897711c223743fd857d10821c9c3a1811f11f605241ab81b50b2e21a41138b8d007a2684039823c844f2b0c03781fd11ad06d627180670fca1efc092846b158601bc1cb870f0a7e29741d5878f0cce15aa0a4c8fb172e11bc09281351586067c5cc81cf134e0e5208fc81b110213fc039807108de055c46b407f879227fa013c52b004e299a03dc1b5167100863ca86a915f2179c30f880b0c5a118c1c4807f00f60082027c7950f4a2be44ab86490bcd009e2908a83004e013c0a48736809f009c2908737009e2604124404f8a42013c3988a8311ea1484013873707ea2a0c19085410e8a150c2a3811f04ce1cbc2c2822684cf15041fa883504da0b5c01d845306fe0ec423b89db06a6124424442278a8223bc1eb411f8806103c39988f707620e5406d8972807700ec01c8044809f148401387370a5624341e383f50d122a0c19080f705260de4039854100de113c16b803d0e8a047c0c882270a861cf42a38319062a1f0c05f804e844f15f42c28567106a0c42027c7c30a420a4c2a082270e8a0fd41e3837905ae113c3fb86790b96013c124c2c90e7d013e127883513e2091a013ca830a420c4c2168027073e0ea4398839b0a420b54494837d11e6137c1d6873304ce01ba013ca830a4214ac18982490e66013c01382d50766256451e837d11e6159426f826700de2b0c39f85a509421b4c0f682411305099e17386c2804f013c2908321004e101c2c98744804f14842178521049226040278733085a099c4af85210e8a1cc42be8a830a5616cc01383370e760d9438888c30cc620b44bd4365950625dc47d84a31122114c099812f007a268c16780710182005219bc47f0cea2422013c5210e5e14ac0ff8225041a087401386f50c9e128c1f283511729099e2908593009f148454188f506422a0c29085430e7a0c5434482670ace0f8c1fe88f30a8e15040c8872d0e8a160c2038365053e0dac19b82270ad619ec33f804f0cca1914388852f086207540ff8924844f1d1439f848b13e9013e33d86790cfe19942e986450a5e0fa41ed8431044e02f40274337885a148443f8455033e0cda1b5c52108ee121422a81330e210d9620385830a421cb4344851f0a3a0ebc33c85d30b9a0fa41ed889f0b6e) (ReplayFast.packedGroup 6 0xeac0f8854f00b60aa441488db015d010e1908525064e1f4a01fc03f149a02c401f80430aae077c03c848d02f501e609680b1007e010c1da805f12060ce403b8a0b11c6245c2af884703fe02dc350868d0e461d5c3dd87910f9e1cfc1d580790056050c0f085fe827b116c481400388f605340a88003002a024c404412d807e0a6452640b1803600fe02183b5004a024401f87b9006629b40f885fb093e15dc3778b3503661b640ff812d0eb61e0c3a180b10fa6036603d89cf15a20aa2058c09114da127c0d985fb0f720ed40458891036a0d3c47180b101b21be2096c03f0122010c3dc8a6d093e2cd40ff83b50aee1b6441081b30bf6236437781f100660c4c292872b0e5e146408f80510b16022c4488125069e10841e986f8823f1cec0a1807b0b7e0aa42a78b10807f024402183b503da047c256803f14d9047e0488a6d008602440f683b511ae04f2021c3b506ca281401981cd06e2052c1c38933093e15dc46d884903e20854377894b16a600ac1d58389058e047c4818077008602945ce404380560ed42bb86d9093e00942ee85d70be6189441685e7060a0b6c1ac8393080615ac271812d00861dd4549412d8a2a11540e4812d02d1047e24f884907120b3c16b83b5140a0cf4448809710d22684213839511f211ac07a8065023e05221c4c49f10420ed4502858b1079052e37588a70466052a1c3c1cd14990dc61b281cd0bf629321b5caf50fb107361da8091103e07341fa859f10d6186a0e6c3b5103e0d94502844b00fb02442a08aad0db2151c23385450a86155c01386a10d1a1df4391877f0faa1eec2c38315020a088413d888f039a01f401a837086cb1ac453643478e1e1f4c3ca87a50e9226e21a0c6ef0db20d04292870f0fa61e543d28a9314ba26e21a0c7310c1e0d4a079ca05078a0e6c3e9879515f203ca057c52507ce02bc39743398d46240a19bc4a500fd0cc6198896d01f10136292872f0dea1ccc307804c86431c5c39d41ed8b560624438882114da0b5c1678ab0827b29b411e81ed093e1984424852502790c7e37d87d28637127c00d430d8d1e1de217ec67b0c9a0adc173c68d0f220eac52b42b7958e1e62129c4290b7102b614c809111ce0c34056802e828b0c5418c8025017a02fc05d80e709d20512091c4a907fe214c369407d84a602ec4a182a680f7050c0bc40798056050c107802510ca059403e80790bde17b440587f9134a22e403d84bb02460ada154cb9f0f6109fe292816c84bf012c0238b7c844f29b40da822684bb1ea4019842d0a4a0f9c12e87310e5e183c399839d0b1a0e141c382db00ee213427184f30db215ac33f8645086203f408286f5079a0494058403f807e038212ec7690b562374410839b04ed07c64aa872683c71ea42cb41df90420a6445a884882f71cfc0b8c5270cad05b613f872e804b009c012816d02e217f4013802502da05c40ef87db08ee21fc22a845305ae05ec47983f509e105ee0b88027004a11dc0b681df08a615043f185470ed60b3c16b887f0f2611542a187d70a8a1ebc2b3824f034a1d3441a837b0f020e6c0bd827b0f7a0a4c48b870d0f46103c463875903c61f44272881710f1078e17186c702a604d20efc0250a8e00942a1802702e2077c3eb417b804e05c43b586a504f60324203817a83bf009c0b8876b0e821a9401285450a8215843ed87af0fc6169416487810f7a108c13d8251019205ee33c85cb0ba625a4550417182da009423b817102f60f2440c89290aca1b4a0bdc02502da05c42f18b85053211dc185809103c6097436c88db0552119c12f84d10052151446486b50cf61a0430185c30ee205ec1cd8a050b8e0e740ef417b804a11dc185825d0db20aa4233816d02e2178c5c288db03c6024412f84d10052232434085c30ee219ec31882990a8a1ad401881f105ce08c40bd87ce84bf0aa4233825f004a11dc185816d02e2178c12e88db0db22e1414c80910a8615142af845508a600a435a8133025e0b5c167856b007a19ec34080710c62170c1bd8771073614cc0f882e711fe1f3a173c8790f410aa62a3802484ff1cac18d873283bf1c0c3cc874f0102077a12fc02508ee0c2c0b681710bc60a640488545120a151c0f8425d8a8200920f8c1f108cd088e111872a83e31cfc56287fc83c7178c0ba41af810226344574171804a11dc185809102e2151441385a10d76208429b839b0a8e119c2a086d90d6a24020b8c02508ee0c2c048816d02e200bc1868b290f761cfc2a180290a8a1dfc0d789c9109215f42c886d90d6a15ac34085c30a8e06c6233894d0e1506be048854300520c2c017830d042a08f40d783b50b2e14c40ab81f1059e0dd42a3854100ca119c36c88db017217220d7c30b093214dc36c88db0a8e15742af846708aa0dec0968067119209440f1417189020092056c0ad061905b60128557004e2a8c081c657019b024456b402594da03340128a7480a30bc43614025819a00940b68b850a4a11dc39786f502e217ec39b858d020a00fc1cd83c9076a1cc4399860f009a1cac3ef86d900a210c421a83e705fa1cd41c286310cf6196c271854f171e27d2026c58d0ef601343a283e70a961cd2028c6430c8218c441689dd0cb61cec2718b8e807f2e1429286f50e5e17ec39b81050b1a1a240b1853d140a23840ff872b0a321b643bd8733007e)) (q (ReplayFast.packedGroup 6 0x18a45cb847500a61f2409c844d02c901e64d9849506d222fc1814067804e000438687d107ea168c14f802506260ec448b830106f2019c3c982c7005601e403b8395072e105c16d89f912ca0bfa03cc2210d9a028415180ff0ba2048202dc3f50806103c3d183b1122e0e5422180a901d627e2027c001004e138c27287d1092e1a6c23787590272275c3a04043804e00043528247048a02ec05e803f830a060c07340218002009c01f4017804e00043de80170f5e101c06486790b96174c010803f84a21d02010c02700021a944b8401794fa000600083370d620004006c33714d9000601f80010db215ec2a086ef129629b4027800d13a22d4c1d580170a4a293400dc49f04ed005e00086d90a82013c0f8894b001a27445a9802b0af61bbc1d5859914da152c154803f004a1e943a1821b002e24cc24f8b5100860abc44a84f30b2e18cc16d813902cd005e00086d90a82013c0f8800d13a22d4c3a1821b007e1e94536857b0dde152c1548549004a00a41a3848d03c60ccc09c85e916a1003600086d90a82293402780010db21504536894b0af61bbc2a582a9007e15dc2ca849f07360f3429c830916a608f426a8017001a14941f387330e5e006c39d400d80021b64027854114da127c2bb83cd0b2a14e411e857b0612135400b854b007e00940068346802f13cc02d400d80021b642a0874314da15dc1e68b530a9a119c2a582a9007e1e943c1800d093e013c2bd85950612135429c823d073607c42a4836b0632112c18b802509c6016c3e9802109d2005c30e87f280b716542bd889513da0a14181404f80021b642a08a6d0af61bbc2a684670a9600fc5c2804f00b61f7c5a8804d0f4a1d240d3878280b7000436c854114da013c2bd86ef12962e145a983ab0a960aa401f8109015e1f72027c2370329006e2c681050a690006000801b009e016c03c807d00eb02441e2896f0b3e0fd44b3853b06f208c4259803b089e01d203ec05b009e02442a185470a8a006c0008569007e009435a873f00fa296440f407d88ce00a42b488db159e19ec340864d0b860adc0d8877e80f3016c027854708ce02442a180290a8a00042b4803f004a0c2c41386b511b60bf4567405b8002066c000804f00b602442ab817b08961234413807c80b702442ab83c50b3e206c0bd404f8036000401f802506262d4c4a58a6d009e12345bd81f10b2e04e429882c700b6138c42682db152a01245b780a30a4a1ccc1d285e70c3e18b41c2891308120aa403c86ee814715a401283130f4a0e942f3861f0c5a0e144978a5d00f3154c1f583c5018d016e536848d16f607c45a9802500b61d0c05b87a5074a15a452e8079010b24cc3ee4079843600ac2b4853f11b615ac33d85db0be21e3c0f0816480b729b42468b7b03e22d4c292873300b61bbc32d867b0d0218c42e18a4d1266097439782a9127a215a02dca6d0bf61cfa027ca6d1296006c5a980010ad200fc012805b00f215f448281f1009e14942c08a7110b21cba027c5690f4a1f4c1d289b9009e0cec4688a5c80f3016c4a5801b16a615a401f8025062601e43d287d3063e26e4154840314ba25ac1f5894507c101e602d8a6d1296006c5a9803f004a0c4c29287330e76270c2ea89b90dde0aa420183c50bf6154c01d875480b729b44a5801b16a600042b4803f062601e4292873f162217ec2a78a7100b60aa203cc4e314da1f7454984cb0bc203cc476405b89c629b42b485250e661cfc58883a50bf6132c2f08933098a1bbc057812680370004394848114f5000602d8091003601e401f80010f32103443785fb0f41000603c803f02020214051805b0122150c2a380010052119c3c5878905020f142cf840f0a7615d40ff867b0c061a7a02dc05b0201028e080854500b502160808079007e1bf4381800110c617ec34640018122150c2a285470052119c14080a30d061c0c3848701078a167c18583170632103c29d857503fe19ec30186cd03ce257404280830e0e126c379813b027e0002051c545004e0e9405188c7081e1df2051c54708ce0a0404885430052151408583c512ce019c051859f13260c32051c3a5010215a441981ff046e1a7c30385df0a52028c457802b02e5042e2b487370d6a2a6a080c0790e9e058444d85fb0ead01e603c80e982c22d4203cc07900b602c6048879080f301e402d839d081202442a185470052119c14085750cf618c43e54079807e1d2c206805b8ad200fc536805b091a01e45a980b10afa206c4e4839b078a07fc3778a8111b615fc48387a514ba06bc2cb40b180f22d4c536805b129615a401f80b10e861e941d2810b016f17ec3ee40b180f22d4c536805b091a252c01f85250e660e9405886ef0e7e01344838276816315a42fd88030a320404397407994da016c2468569007e0c4c1e68b5b03660d243d3859703fe15f409c8531059e02c429287330a321cbc2df81e709c6180c426867b14622a5444586a716de1bbc03c82a8816329b402d848d079a2d6c01f85970a620b3c09c81b30f4e15f41a481ff0ad20c4c31a87a50f0616fc0f384e30c06213433d8a31152a222c50d8b6f0f7e01e62a980e880b7252c5368569007e29342fd849f0dde016c1e68b5b03660d240f888db03fe01e429286350bca1f4a03cc5690a32047c397405b94da17ec377894b007e00945a980430682) (ReplayFast.packedGroup 6 0x7405b84810b3e05c418583c5091a01d44c940d98a8e0072066c01d0a8e007405b809102ea03343f5828f0232123424083f500f9033600e80b708ce05d4066857b0a8a019c24086d901b2040439c87050f1a1e6c3a882050d3e02041d2825a820315ec2a2806701221b64240889d01c21e842078a8681c3123440140d9803a02dc0ba80cd0af615142a1859f0122207c412839b0cae1e84246847700ce1b642078a56816f0f3c00e8b79094a040a053c3b50b5621c41988536810b0d440fc80fb10d9007653680b701c2021406c80a7003a1c3c3c28a5d0f061f942a98467156e254434085c31715038604280d90a7e00743d283370f2a1efc1ce80a70f0a29743f28067020214d421880e10fa504061f180a700ce021406c853f003a20a438787a5066e1e543df839d0f2e1e0c3f28743042e223c3b6810102122dec2cb872702ae14c43ee802b06ea0b3c442801700ee220402080648213029c03387e5003a1e9404287830f7e03643878743111e1db419b8795073a1e1452e87d3157618c433d8b370815040605380670fca00743d280850f061efc06c870f0e86223c3b68829066e1e541ce87970a6e28142d8872702021f4c2a8848300b61f62080c831140a165c00b837b02ae01c444040d98f2e0364394875a81b31e5c06c80790e4d036604287830412058c0f287970f7e007419b80a70fca03643e987a70b2e16c42c581390eee05e412f87b104b20f341e9880681b302143c1820902c6029c3f2827d03ca1efc00e833708ba01ec09085c0810b007419b80850fa61e5c3ee8933120e16ac3ad87270a7208e41934085891a200c0808727010a1d6c24680d900ce00743d283370f7e1f743b485970a0a1c3c09c85e88203241c3ee40e18c861904318882d122617e44d540d98fba03843e980d90f2e06cc387801d0f4a0cdc3df80a714ba1f944998907051a1d6c3a1859703fe020409c83a103d60b6c301884d0cf6138c2a984410ae903863cb81b3003a0cdc3ee8933120e040206cca77100500763ee80d9003a0ed446e401d8fba0364084849f02160ed4070801d0679042e3ee80d90212127c448810b014e0ed40708427067a0bc404b8869002e23e40fe888100e20562084c7dd01b20cdc085849f106e1efc05387e507820e4459a88dd0eb607fc3c1800700ce05e409c822713ed001e1c886870782237424f8891006620dc003842702aa1aac3fa40d982161c9c3ee849f106e1efc19b8795014e1f943e9848302120f0459a86d10e8607fc119878301b21d6a090c54f0f6104263ee849f10461c3c3e9810b0e4e1f7424f8837014e1f943c187850a7e042411081210e86153c2a987d908ce2adc128861882431f7424f88370f7e0cdc3ca83ab02161c9c3e98483014e1f94033884b12061d0c03b888f014a1db42ee85d70aa2200441686f70fb1042e3ee849f0f72241c0848231109104261da80e081e7129407981d1037903ce2d685f4814f029c1e480f311c21f7207fc1bf172503ce49380a78fba03cc08587270af61efc3ca80ff0f4a0e742a580670e921f742ca853903fe04241b083330e1e14fc015811f0fa62aec57c84830c5e18cc31b85d30c4a16f400085e7014e19dc1ec411f866616542bd84f3112a27b44bc82ef0ecd04263ee85950a6e0f3407f87a50eb61f742ca853903fe042c2bd87bf0f2a0e742a580670e1e0e041578081021218dc27981a308dd042e2a684670a9603fc3d2857b0e921f742ca84ad109e1f7c29c87830eb608ec0d3410981fe1f742ca87d30a722ddc11c810192c21d6a052c02b014903fe3ee859510421f74079c49f14bd039e2928892818f155c02686ee815f000432a40a98a56148432e40a390be095203ec9b7027a238a03cc23b0691005e24f87a911f6049c00b855500f2009c0ab847b067a2bdc4d0407991f6049c09a81a5033e01e414b859a80f3127c3a9833d039d01ae246881b020e15e442688d3071a0b042984067855214ac3be4053859a019a013c2d308a9005e24582c28003009c00080170fae150c533404f80720b5c244804393b60dfa012c8350c21005e00080270fb6010c00b804f00a5005e0138001154601e42a280270efa0c5418b80010a821f8c2a3876b0fb6005c3c085a500861a9401284d300ce1f443a084e500fa20d427c85670f7a108c1f188f30322076459984a30e4a02843ac80a30aea09d414182b904ae0fa405d822b057618f438680fd00d5028e01380010d4a19ec33c864d0ba605141ed40a194fe0dca03ec4d306260ff44bf82d706ce0b4203cc00114cd010e0008a67004e000400b87810086014c3c987a30fb600942a285410efa1f8c03387d100b60e6c1d187e9022e13e41fa897480cf134c2d28977091620d427c893480b70b9409b40538002009c55140438002009c551802700021f6c1668a66802f009c00080170ed600042a38a66802f009c000801704f6010a027c4a10f69005e0138001002e010e3f1854114cd00861e184a113fd005e0008a7d002e15a4121829f004e00043ed84b50f5e15542d18021008618342e585db0be2180c31186310cf2016c4a8857509ca1f4402780f71546122c3af404f804e00043ed84b50ad2090c2aa804f0e4a13943e884ed09c60fd42d187af062a0c5c216829f004a1c3411080670f4601e43c983a30056104c48981b705b6))) (q (q (ReplayFast.packedGroup 6 0x4403b862b1586024c0b0837d06f6010401b83f107fe037c1fb801d0a9a094c025818d049a09d414d891b0092208415688488093007c36c855101d2127c0148a530ada19ec301873f0e2607a2020c0111586154c1da862b00ee007c020804908ee127c2a3854d003a278c33485ad108e07fc001801f0db2154407487cf0e46050c4ea80e480930ed442481df047a200c4f14041876a0a64253801d13c6149441b873e80230ed40018809072e0d4419b82f6801f0ed4001800f00c2018c0b087cc801f03342a98011001e03d4404403388f621a45b34031804e165c12f815a80071544020855300ce000c01485470a9a007436c8a530061000e2a6809100060d9400c8033091a010400f80c100920ed423d88d7084e1aac045879f085203bc07a846d024e201a024c365091a000c00f80c10102162c1678091003a153400c80330082165c12f80ff02b60964013880709fe213417a804901660274069846d019e035c12640d3803e031e06380e88183024400e8365091a00640208003036616ac46e882100370e6c292801a810320e43604041803e1dbc1e28003008203842fb88408083151c3b78a6280631eec005c40700a21b22004c54d02dd000e24d808d00062d944288237120e1b7c2be8849132a1b642a98551003a00a403387a10736007c00580e88007151c020854d077e0ed424d808d0aa2007c01880090ede1fac3738003086e02d408e84e08013126c41083b50b62142c4bb88910aa6268c3458009059e2ad4022814d025e28dc51f404580e20302021c3b500860df416c82c101f10106046801f01d2151c00e849b008214dc1e280c68083151c046801f0956126c2a880e90afa034c2bd83c50ede1b640148553040219ec3018041003210dc0188323008a047409c80808083151c02040d3803e03a40468547018e0072068c5ad0205020642e81eb16be1dca005c0810015031653c801c816b0cd405a408181021bfa03fc0911021010e1da817e808326d400e401f8aa6153406c81910082010c1168287033221dc09c8077136a02dc330855100520314594801f0252162403f83b5012e017c16b8263049a003c066c0d101a6238a03fca5301ce295200fc043045a26d43308041016e064443b80770332154401480c51652294c09c82870aae01fc0ae804b008e03341e6801f01120be41678831058a0ca434540cd8db2019c06683b504a6017a066c07701ce232c34289fb049a002c56182610241031652980670db224541cd83b5019901fe0df824b031a057401b8b07170a03ac08d40438086064436c804100ce154456f840700ce1b642ab8aab00a219e43b0856a80a3174c1f3813a808715442ab81910082010c0de85b1120a1f3c3ea85570db22aac0338b290f76101c572867b0c9a16c435f88a905b601441da839700ee0402028c5570db22aac0338b290f76101c572867b0c9a22a421281728087064402880431581014624f807e80871b640338407093e155c0c88aab0082014411888490085014624f87290082014409f890300ee0314080c67b014b176c292872f0e221bd439883ab0149031636c8067080e155c0c88aab00821494080405180821b6403384070aae064455580438a4a127c394873b0202205435740418322155c03386d9136a0064246872916f615440ca8aab14f20144073859702ae14c41678017098e135c440807100822b04133806507ce258c03b814b0736010c127855b0ce219cc318864513121d92028c48d0aa225dc0a88b7b02b20cf402889a1002e055c26b85c5018a010a0cac5510db208b414688770052210c4208a5300ee0e6c06641598926212414b829503de05640044127824e09cc1264191878a14944da87fb0e7d0616292801c82f70844353417385b61ecc51387a082e3119c3b5416f8db21f8a0b4c319062a16d20b3c4a308a505960eb81aa82c30ecc4a9406780ce22c43d7415985e611ca0aac5010a0616bc26c8867106a0fec08a82bb088a071c07d83550029042e2d784cf0049021e0ed86ec80db16bc036883507f20d9c26c8445056a145a036c5af00da021c433850d0cd9021e1b385af13e60094287843c80db16bc08585670876219a017c1db0c8d0066247887f003213440ac89fe803300bc10f82d5091e27fc1e48b5d10fe055450986e9003201b2021c0430499006624782d5005e055422b82e9010e05bc00c406d80e201b45334155891e05520a8c34d063900be24789ff079221fc01784d314cd010e5b6818c805f123c4ff83cb005e0f2416a8b5d08ae21fc043804309ba134442988f306fe01c43a680d50a8205840a884fb048215740dc828b0575058624787b513fe0f2402183cb0736290454785470a8a2924144408794820b54247887f010e2dac1a2832e8087123c4ff83cb05aa2d7422b887f0ffe225c0b08a130646010a0b0c48f10fe130c23741598792299a0aac87f09a61ea45334151891e203416a8b5d091e115c0a987fe829707cc4f241498a421caa0a2c0a700f904fe1da805e827b174c09dc00107b104de3af837a80f312b403c409587720bb424a88ab086602541cb412d8a4a01d2090c39b10a90466429807306f9042e26d88f08213045c1fa83c70832189c514837a82070f4435c41018ad615444fa40cd80161e8205bc5ab123101d603a801d01221cfa03ac0cd053e) (ReplayFast.packedGroup 6 0xce00383330fbe026a018c00b001a00240018467006203a41408033003a14942bf8733110e1cea019c00308ce00c4074828100160034216807e8063019c00684070ad2002c00482fb000e00c40488543104e11dc1734031800e08b400e8a79016e29b2005c007076a002c40f8a990189002e003800b04061aec008c5ab1499002e006800b0db203a40338407076a002417d800700be240c03b8011003a07b453c40118006119c14080070122150c419802903fe2cb42ba400b876a0e0c00482fb000e16644e885091042017c074807d0662002c2bb87ce801b002417d80070a5600341c180110f6e0ed4018816f001614240744031876a001c019803115321eea019c0070b3a1aea018c00308ce03a414083b50e6e002417d80070e06017c03e820512060ddc03b804303d2246c3028525100200742a1871c802301d41dd80070b5a002417d88470d76208442c805100be0fcc19882cf156229e2006c0670012001c006807b0af61b64096873301a2103c401847706a50036033800905f6001c0018467001a15ec36c812d0e661cec068840f10b20f1437a80e914020e94140860b0541003639b854303090026004804d001a00441e48031000e03cc5364031815a1ac2008c00703121e82006c0070b3220640c487ea80130024006878b0e2a01d2006c337000e062400887ba8013002400680070792207c116865f14d90036058871f000e00244998790801303a4003800308ce14ac0268189001a15140048281006d002621683831021001e003808b0006119c3bf868d0e7e002436c8a4d111e007e2a28066802f02fc1ee40098a822934003c009000e16542498a231042005c3ef8092802f024400e80410012124c0038595104220e406340078012124c048801d0006119c04580410db2236c00f8a6d000214940f880190e5e09ec00b80e901c6020410483cd0692162c16781250062001c41d836f00ce174c1f1840707b100c600c8597006205f4440401781220074020800308ce007c292872f03e229b436c80090926022c00b872901ce2a145a94017876a124c41080910006162c19e8033059e011c04b880911f210740228017099a155200fc00903360024046804111b61b640018091003a018c04540098006024400e808b0082002436c88db003e01e4030806381d212ac03185710a4a27aa031c27f0115018602088db0db2000c00e84670116051c51283b50a4a1cbc39d873102ee1cca00fc06100820024048801d14da14940f8873b00c6039c3da801e80c71cbc02088db0db2022c00184670f0e2a1433d86f50c060d24475866e80c30244574400981220074020800308ce152c511859500c60e6c1da83cd001226ec0308222801300243344063812200742bb89b48013022c00486bf00c500fe25f803f0979024e249811e8117010403dc4870e6d018e031873b00c21f3a031c0630e6601843d04063809a018c34680610de9018e2a58067123e18cc400810500c600740488b290a8600a419f4063873a16343f3404d8f2202444a5400980121cba00fc091003a2c8c0488041009a007c377404d81222e1c00e401f901e024400e83b50aee1b6424f88210afa21240ff800308ce010413d804d0e5203a400f852503e22c44446404d812200744aa8091003a203c09f890300ee0ed42bb86d916a6000c233893d014a185a020c04100ea17ec4da404194f201d200fc091003e07fc5748848803f024400e86d90a4a1c44397873700f6153c033400b8016007c020804d05321c8a028c3b506f626dc055807c809b0314020c3b5012215dc47084ad0d65007e005857b0f321c643d08091120e01e4026801c801715ec00584030a9201442cc801f02860ed44048a2710421a4403b82db08ee07ac020860500522502028c5490016100c0a181630af607940018467003e0ed44048a2700ee0b6c0208029165211943298609161501060a181630b2a15dc34887210d9d007e073841080171524024857b00161e641da857b0aae1eec2bb87c0801709a400f800b09061c5200fc3b502c6079400f805100c616540208b8680c712cc4e9877e80a315dc346401f8006119c2a5806711d60144300400b8006119c04f820f0146079403e83b5001600a42bb80a715e5002e1da814308c2194c30481eb00ee240c02f40098a4a05d400e40038006151c0c240038e7e000c00f800b01d2002448385ab0e761c440c486bb0e2d0026004872e80c302440c2400980120a7c030854d11b501862bd80750b021b62004c06101220074291800880c32b5c00440378a8205ba004c52b006e0022024c541003900de06c801f01d209f414f80370cf6180c29289b5003e03a413e829f0016000c39d873f0bf61cdc2e7816d170a1c4201bc5690006007c005855115fa15b45aa8a6b0bf6039a005c00b101e00da020c8a7028900de06c800b14c1004653080748017002c00982cf00222e1418d889680230ed400582cf04f1003e09e86788017004419b83b50006007c005805f12060ce404c400b8022002c0988ae10316003c001801f170a057c12681a90081002e0058003066e0ed401e82d7016a017c18d8452801700442a980670a8e0074001801f0a9a0cdc1da803701ba240c19c809900e624fc46f800a80830c6c22a400b80061b642a885251622002c39b4011801e0ed40018551003e)) (q (ReplayFast.packedGroup 6 0x17e044800f0022131c006808700ce042402f40678a8216bc417828b03a6023c012856706ce019c034838f03ea0acc4ba408f8872158c15d40878b5e0da425086390a3624ac012405f8b5e007c018805f0a82100c03e808713e6023c229845501e202ac0538a9502221a4c45586da811f0d8c1aa8510810f11dc24584a100361b5c01940758b5e159c015406786ce16bc0fb81fd05620acc0348067088901ae26380c7001901a60e981c50a2d019e1b3887b0a2e2bb424584fc80c3081400e405f8a8205bc2718003091627ca008c045098e003c02080890022002c006803b808e15041fa82c90a8e05bc00f817100be0de44b382d70386036c04d8949100e00a4028801b08ee273a008c00b0112003c008803b0112019c0074011811200440198041001e0f1c00e83b1006216bc03089770036262c043805080cf13e4006406189f200aa02fc39b07620f1c01886510039004602f80c50021017e00780210015017646684a303b62484229400f801e02a40b74043849214540b587fe801f003c015c097006d005e1678452801f151c00b80b50022003c0304027806211dc02d400f808a13940b88557002e15a405a8011009a0124263800f003e101c01380350c5e19e403a857506e6233413a8041006624dc4ee8030801f011400781710aae005c05a80110ad2013402484c70056007c01ac0270cf2072a015c57d00ea159c41a82d702ce0292013c407000213942e985cd02760fa42608325032600d2007c171002e02d400880450ad2013402484c707c623cc013802904d6101c02e801d00be006c001800f0afa01d405881d900a203b446680430066015409e8005890600ac2ec86210c9619e41ad845f114a15d416f813900d209d4002400f809a009c20383e3001e242202ec05d00c3006c02fc05300150176479826b004e157c02f805d0cf1017e272804d080e15a40e5857506e601d413a804103b2247202ec04d004e101c1f1813c802f02d40088045009a011c049806b006e030400e80170036000c030867b0cf2180c318864d0b96174c02f801f0a8e05c402e83e30275017602e893b00650176024891f00620edc09b84770052117c45280b305b60b7c02e864f0081005e060801d00d600dc05a8011008a151c00c84c7002e23cc1fe800b1292122c0cf855f1665005e02381710052094413d80190066024c2b4804d0092017c00f80cd00ce00c403186a702f619e433f82dd0b96174c322824506ba12e40c98187002d019e1db836f0c9e0f94047883100de0bcc47c893900cd033600f805f008e05c4014825104f60064049804d0082023434a81790cf619e433f8681027218c42e586450b86091403c81970302061c05f83b706de20c41bc813708a201ba05fc033009a0124018806312b60d7405f40c1805201ac01b80c1008a01ac01b8047009a024c4a6827b04a2185430985cb105a091425b805f0ae50186409890904fa018201ac0350835031e2d288a0818b149c01440c18a8e05c205bc5d307d102d622580888167139c41540b18946075c5c68513016204cc0b240b18382063a056c73700520ea404e40ab8452076c44c863f057902a62a0800c810b023c3f78085028102960528088814f0f54215406787aa10a2013c3ef00cd004e0098026814b013c006403980722302051c3c310c1026e2518ab4805b127401640998eba05ba003c5210e5e089437a800701361cc2003c0990e66028c44980a90e6e2a0c00686e10e5e089437a858f043a02340ff80a509c62e3c10c873f13ea221c2518275129e2cec0fd82cf000d02964d8856b0e7619ec3f68631119d026610e808d01321cbc11286f5142a0874046814f0e5e089437a80a507ca03ec1a886f0814b193c0464099811a0874397822501321bd2051c383112602a410e808d0272054c10c80a30e6211fc33540a38e5e089437a809b8e7e026c044409d919a1cc204dc8cd05aa0f2c06e88808133023c11781f8812f14940144003800624c2049c003061d02460018206811b000c106408b80060e9a044c0031549020600185ea80ff000c553407d80060e8a03dc00315e101e60018aa080eb000c547406b800629d2031c0030fd10186001892c80ab000c02a405f8006108a028c0030e49013600187bc8093000c352404780061e02022c0030fad010e001823e8083000c3ac403780061f82019c0030f2500c600187a28053000c3a0401d80061c3200dc0030fa1004600187c8801b000c533400b80061f6a004c00306221e02003c12f0111000e1b2800700061684008400380120bec005800701c212340d9882110360e6c4e481ff104a03a408385970272003400d80030052149402486b48007002417d800b000e123441089c903fe20940748003020e165c09c84670a561b940f3816f04ea1504035801d146629e2014c00308ce180c292867b003a02442a18541005222cc36c401b8e66224c37a8ad9115d0036003800b091a2094083800905f620842cb813901d227240ff80e10006119c2a585450db2007414086e501ce180c292867b14e215ba005c00905f6001c0058545003a00342d589070d7600c401985fb093e006c29b403394e6002a018c0070b5629dc410400d8f3a002e295803102de150400e8b2300160034216852b006205bc00389d1003a29e401980e9120e002417d85250db9) (q (ReplayFast.packedGroup 6 0xcc241805a800700040158089002600a4026800f00a201242a18045004e007c2a0816f080e014c00d8003059a00cc004801d00aa00440024013800200ac04485470a86007c22585570a82005429087450d121cf43968583080e014c588873b0ad600d40094009876e002200ac5210e6d003e0158089002a15040074015800200ac04484d3094626bc2d281db002a21f441a81230acd005600085a509a60d2c441400f80021694251854309a6248c3e2800103b616940aa881d135e071c1b38835087a0092004c22b010a24da003c001011e0f1c01682928003150c054800100fe01ec1fa808909a60b2400380450076010400a8020800f0024000858514c900062a0854300020224003801902de011c00780450006151c0b8827b015d001e2a1800102de011c00780450a8e05c413d802f0002151c0b8816f008e0224011800704f601140078075001625dc4a4848b1122077405784e3008627da003c00102de011c2a3817104f600a4128804500460134018808110e619ec33c867f0c62172c3228079048a060c0c380bf003d000605480090a42022452484d30002008c00387450e6e1cec05685470e5a007c064867b0cca14bc23f809c8003148404480191492122c269801712ee008c00387450e621cdc05685470e5a09ec00f8407107e19ec33c86030cca174c46180010e220f74474809b017201c401b869b0e360d5a01bc48b09a623a400b8977013601c439687450e561b3403b80648047150401183f50056168c01c8917076221ac01b803d011227e4269805f00d6110a01bc91707ea025401b82eb00ce01cc433403d87620fd41bc89170a8e1fbc365807305820bdc4338069059100e6015854300460fd401e801f007e022426982c9002a00e201fc01f078e168c1fa80c306d21124089810f10ce029c164804b06aa016201ec02b0a86008c1fa80370112134c1648015003e00e60108a650a421cf439887330e76103c51640378b460fd41e18038805b113c08c40238a820fd401b83c7004600ac2d1854701860da42248113021e219c16480a304de23940ce81a5059603dc576851700de277c0954023806e0f1c04f802d07ea00ac2a185a30a8e007c34b80230092011c020803302de00a40228171007a00c41b7807310ce00ec044403d84a210b4353840f0cf619e433e86810e8e180c2e585c30106217454f8245054e06b405d80cb030e060c07e816909d60b844b28342804700ac01b8a650a8e150c1e383f50112134c4fe82c906f223bc09b8aaf0916148440287110e761cf4011872a806f0fd401b83c30056168c01cc3690dc6112406a837a806f00ac2a3803700fa00fc023803d003d00de2d183f5122e0ec401c803709a6159c06d874d0dc621d44a48363054900de1d883f506f2168c01b885a807f01f429080090e8a1cac37a8733118e103c00f403d808205bc00e81710ca200c201bc2c1096100be00180ae805b022c046808703b60174036806103fe025c01b85a5005a00f408b802f041620d41488056807b017404b80370a8600fc2a08547007900fe02e808d011601b40438097006e16940ed8497145e2ccc19587f1011100f6043805d00da0184045808d006e00f408b809300ae082a01ec087011a017401b85a502e2022c0ed806d00c207fc01e82bf05720434052403d80ba0134043808d006e024400d80990006009c01e8049049e007c20383730cf2172c2e680b711fa02f401f40a58b4a0aac554829d0ace0cb40dd409780ba025a051c3cb06f1024e2d3835f0ace0754478405d801a022c0368061011a2b2c08485a500ba0222016c02d0f59023e1fa83c706f20b5c012406d80da0222030c03d0426018401440879596002a03ac4d3001501b60368acb001601b6269800c80af16bc41a826d04ca219c35e8367155206ec23e810a807b0524020402d846a12bc0ed81c5121e13d4016402b9492002a009c6790023000457d400f8016003c00884c7004e00ac0098089001a00862a085a30ace05bc001801f00da15040b780470b46151c0b8827b0036008403a83b1007a28e4418805680eb00cc018840f0aea19ec318864d13960cfc03e8477052501b62a0816f008e151c0b8827b003e006c20185750cf618c43268021006601ac018833f139611dc1cd813700f901ae20a806680b30da428b8511034212bc02c40678b46159c1d8891706f2036c01e836d01460da41838b60807b245c06d83b1072e0ef44b940138026003200ac48b004225dc00b88fb034a1d3401e893f05c61b1c12f871b02a6016400a835706c61452009c00f098e0044013802b0b46159c033854700d2022424589490042004c3f8406987620de4435801506ae017c19e894711de25b2033c04b06c613d428b85110342125c02c402b801e0fd4015405f89160cf2013c00f004e0fd40064027801e131c0338027055601d2013c00f00ce044408a85af00be26cc0198045098e00ac2a080250c4e159c036816f003e0d9c15a8357087e146c00d839b0762009a033c05f001e16bc263844506c601d4007802900ce0fd40434067805201ac263800f0022017c0338069004a021a009c013152a06943f6813480d303c42d7836704e21114036806902220d5a035c00f04c60fcc035406981e216bc036883507ea13f41b3810b00d20acc0fa40878a4a00da033c5410055) (ReplayFast.packedGroup 2 0x3400080030112001427c802a800b000c044800707ea003c02740038a82150c044801302de01340018041008a002c00780510002151c00f805302e2101c00d82cd0142120c01940038056003c0008089003e150c009804500a2000c018854100a605bc00d82cd00c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223158 : (runProg 6 (evenMask 217) (s2223158,get4 s2223158 0) p2223158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h58 h90 h106 h123 h125
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223158 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1376,Z2379,Z3574⟩,⟨Z484,Z1547,Z2656,Z3886⟩,⟨Z746,Z1823,Z2888,Z4023⟩,⟨Z1004,(R (R u106 Z2169 106) u122 122),Z3268,Z4099⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1392,Z2425,Z3653⟩,⟨Z548,Z1595,Z2685,(R Z3931 u56 56)⟩,⟨(R u1 Z795 1),(R u6 Z1912 6),(R u58 (R u57 Z2950 57) 58),Z4042⟩,⟨(R u70 Z1097 70),Z2230,Z3303,(R Z4128 u56 56)⟩⟩,⟨⟨(R u71 Z308 71),(R Z1427 u90 90),Z2483,Z3758⟩,⟨Z607,(R u65 Z1670 65),(R (R Z2726 u49 49) u61 61),Z3962⟩,⟨Z905,(R u7 Z1978 7),(R u125 (R u121 Z3132 121) 125),(R Z4060 u90 90)⟩,⟨(R u71 Z1152 71),Z2259,Z3335,Z4146⟩⟩,⟨⟨(R u65 Z399 65),Z1509,(R (R Z2616 u49 49) u59 59),Z3854⟩,⟨Z686,Z1751,Z2803,Z3998⟩,⟨Z950,(R Z2035 u56 56),(R u125 Z3188 125),Z4080⟩,⟨(R u58 Z1289 58),(R Z2324 u105 105),Z3439,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1380,Z2388,Z3579⟩,⟨Z503,Z1563,Z2667,(R Z3907 u90 90)⟩,⟨Z761,Z1836,Z2897,Z4027⟩,⟨(R Z1025 u5 5),(R (R Z2194 u41 41) u59 59),Z3276,Z4104⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1406,Z2432,Z3689⟩,⟨Z554,Z1612,Z2689,Z3935⟩,⟨(R u65 Z830 65),(R u70 Z1940 70),(R u58 (R Z2972 u42 42) 58),Z4047⟩,⟨(R u70 Z1103 70),Z2240,Z3307,Z4132⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1453 u25 25) u61 61),Z2487,Z3784⟩,⟨(R Z628 u69 69),(R Z1718 u42 42),(R Z2779 u56 56),Z3970⟩,⟨Z916,(R u71 Z1993 71),(R u125 (R u121 Z3142 121) 125),Z4064⟩,⟨Z1163,(R u106 Z2263 106),Z3376,Z4150⟩⟩,⟨⟨Z424,Z1517,Z2627,Z3864⟩,⟨(R u71 Z714 71),Z1775,Z2819,(R Z4008 u56 56)⟩,⟨Z977,Z2054,Z3211,(R Z4086 u56 56)⟩,⟨(R (R Z1345 u25 25) u59 59),Z2333,Z3479,(R (R Z1345 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1384,Z2395,Z3613⟩,⟨Z512,Z1569,Z2677,Z3914⟩,⟨Z775,Z1851,Z2906,(R Z4032 u90 90)⟩,⟨Z1057,Z2214,Z3291,(R Z4109 u56 56)⟩⟩,⟨⟨Z189,Z1410,Z2458,Z3719⟩,⟨Z575,Z1624,Z2693,Z3946⟩,⟨Z878,(R u70 Z1949 70),Z3096,(R Z4051 u90 90)⟩,⟨(R u7 Z1120 7),(R u106 Z2250 106),Z3314,Z4138⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1482,Z2583,Z3791⟩,⟨(R u70 Z664 70),(R u106 Z1730 106),Z2784,Z3974⟩,⟨Z931,(R u71 Z2002 71),(R u125 (R u121 Z3149 121) 125),Z4070⟩,⟨Z1194,Z2268,Z3385,Z4155⟩⟩,⟨⟨(R u106 Z454 106),(R Z1532 u90 90),(R (R Z2644 u113 113) u123 123),Z3876⟩,⟨(R u71 Z723 71),Z1786,Z2836,Z4012⟩,⟨Z982,Z2062,(R Z3235 u61 61),Z4090⟩,⟨Z1356,(R u106 Z2362 106),Z3510,Z1356⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1388,Z2416,Z3619⟩,⟨Z521,Z1584,Z2681,Z3924⟩,⟨Z786,Z1869,Z2910,Z4038⟩,⟨(R u6 Z1077 6),(R (R Z2222 u105 105) u123 123),Z3297,Z4124⟩⟩,⟨⟨(R u70 Z278 70),Z1420,Z2465,Z3735⟩,⟨Z580,Z1635,Z2710,Z3952⟩,⟨Z898,(R u7 Z1962 7),(R (R Z3100 u122 122) u123 123),(R Z4056 u90 90)⟩,⟨(R u71 Z1142 71),Z2254,Z3319,Z4142⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1492,(R (R Z2592 u113 113) u122 122),Z3817⟩,⟨(R u70 Z674 70),Z1742,Z2793,Z3980⟩,⟨Z942,Z2011,(R u58 Z3177 58),Z4074⟩,⟨Z1204,(R (R Z2297 u41 41) u61 61),Z3433,Z4160⟩⟩,⟨⟨Z477,Z1537,Z2649,Z3882⟩,⟨(R u71 Z730 71),Z1797,Z2840,Z4018⟩,⟨Z1000,(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u125 Z3251 125),Z4095⟩,⟨(R (R Z1372 u89 89) u123 123),Z2369,Z3546,(R (R Z1372 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1377,Z2382,Z3575⟩,⟨Z490,Z1549,Z2657,Z3903⟩,⟨Z749,Z1824,Z2889,Z4024⟩,⟨Z1013,Z2170,Z3270,Z4100⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1393,Z2427,Z3654⟩,⟨Z551,Z1607,Z2686,(R Z3932 u56 56)⟩,⟨(R (R Z814 u25 25) u49 49),(R u6 Z1915 6),(R u58 (R u57 Z2951 57) 58),(R Z4044 u56 56)⟩,⟨(R u70 Z1099 70),Z2231,Z3304,Z4129⟩⟩,⟨⟨(R u71 Z309 71),Z1428,Z2484,Z3760⟩,⟨Z612,(R u65 Z1679 65),(R u125 Z2728 125),Z3964⟩,⟨Z907,Z1979,(R u125 (R u121 Z3136 121) 125),(R Z4061 u90 90)⟩,⟨(R u71 Z1153 71),(R u106 Z2260 106),Z3339,Z4147⟩⟩,⟨⟨(R u65 Z405 65),Z1510,(R (R Z2618 u49 49) u59 59),Z3858⟩,⟨(R u7 Z688 7),Z1752,Z2806,Z4000⟩,⟨Z951,Z2045,(R u125 Z3194 125),Z4083⟩,⟨(R Z1290 u25 25),Z2329,Z3458,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1381,Z2390,Z3591⟩,⟨Z504,Z1565,Z2674,(R Z3908 u90 90)⟩,⟨Z768,Z1848,Z2899,(R Z4028 u56 56)⟩,⟨Z1035,(R Z2195 u59 59),Z3277,Z4105⟩⟩,⟨⟨Z161,Z1407,Z2434,Z3690⟩,⟨Z556,Z1616,Z2690,Z3936⟩,⟨(R (R Z840 u89 89) u113 113),(R u70 Z1944 70),Z3052,(R Z4048 u90 90)⟩,⟨Z1105,Z2241,Z3308,Z4133⟩⟩,⟨⟨(R u71 Z313 71),(R u125 Z1463 125),Z2541,Z3786⟩,⟨(R u6 Z635 6),(R u106 Z1721 106),Z2780,(R Z3971 u56 56)⟩,⟨Z924,(R u71 Z1994 71),(R u125 (R u121 Z3143 121) 125),Z4067⟩,⟨Z1168,(R u106 Z2264 106),Z3380,Z4151⟩⟩,⟨⟨Z433,Z1522,Z2639,Z3866⟩,⟨(R u71 Z717 71),Z1777,Z2820,Z4009⟩,⟨Z978,Z2059,(R (R Z3232 u59 59) u61 61),Z4087⟩,⟨(R (R Z1346 u25 25) u59 59),(R u106 Z2356 106),Z3501,(R (R Z1346 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1385,Z2401,Z3614⟩,⟨Z513,Z1570,Z2678,Z3916⟩,⟨Z778,Z1852,Z2907,Z4033⟩,⟨(R u6 Z1067 6),(R (R Z2217 u105 105) u123 123),Z3292,Z4110⟩⟩,⟨⟨Z190,Z1411,Z2459,Z3721⟩,⟨Z577,Z1625,Z2696,(R Z3947 u90 90)⟩,⟨Z884,(R u70 Z1950 70),Z3097,(R Z4053 u90 90)⟩,⟨(R u7 Z1127 7),(R u106 Z2251 106),Z3315,Z4139⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1484,(R (R Z2588 u113 113) u122 122),Z3792⟩,⟨(R u70 Z668 70),Z1731,Z2790,Z3975⟩,⟨Z933,(R u71 Z2003 71),(R u125 (R u121 Z3150 121) 125),Z4071⟩,⟨Z1198,Z2269,Z3386,Z4156⟩⟩,⟨⟨(R u106 Z460 106),(R Z1533 u90 90),(R Z2645 u123 123),Z3878⟩,⟨(R u71 Z726 71),Z1789,Z2837,Z4015⟩,⟨Z987,(R u106 Z2154 106),(R Z3236 u59 59),Z4092⟩,⟨Z1365,(R u106 Z2366 106),Z3512,Z1365⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1389,Z2418,Z3620⟩,⟨Z522,Z1585,Z2682,Z3926⟩,⟨Z787,(R Z1900 u69 69),Z2911,Z4039⟩,⟨(R u70 Z1089 70),Z2223,Z3299,Z4125⟩⟩,⟨⟨(R u70 Z279 70),Z1421,Z2467,Z3737⟩,⟨Z590,Z1637,Z2716,Z3954⟩,⟨Z900,(R u7 Z1965 7),(R (R Z3101 u122 122) u123 123),(R Z4057 u90 90)⟩,⟨(R u71 Z1144 71),Z2255,Z3320,(R Z4143 u56 56)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1493,(R Z2593 u122 122),Z3823⟩,⟨(R u70 Z676 70),Z1746,Z2794,(R Z3983 u90 90)⟩,⟨Z945,Z2016,(R Z3182 u61 61),Z4075⟩,⟨Z1207,(R (R Z2299 u41 41) u61 61),Z3434,(R Z4162 u56 56)⟩⟩,⟨⟨Z478,Z1538,Z2650,Z3883⟩,⟨(R u71 Z732 71),Z1799,Z2856,Z4019⟩,⟨Z1001,(R (R u106 (R Z2166 u105 105) 106) u122 122),(R Z3262 u123 123),Z4096⟩,⟨(R Z1373 u123 123),Z2371,Z3550,(R Z1373 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1378,Z2383,Z3577⟩,⟨Z493,Z1550,Z2662,Z3904⟩,⟨Z758,Z1825,Z2892,Z4025⟩,⟨Z1019,(R (R Z2191 u41 41) u59 59),Z3271,Z4101⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1394,Z2429,Z3656⟩,⟨Z552,Z1609,Z2687,Z3933⟩,⟨(R u65 Z821 65),(R u6 Z1925 6),(R u58 (R u57 Z2953 57) 58),Z4045⟩,⟨(R u70 Z1100 70),Z2232,Z3305,Z4130⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1450 u25 25) u61 61),Z2485,Z3762⟩,⟨Z618,(R (R Z1687 u105 105) u113 113),(R Z2749 u113 113),Z3966⟩,⟨Z911,(R u71 Z1988 71),(R u125 (R u121 Z3137 121) 125),(R Z4062 u90 90)⟩,⟨(R u71 Z1155 71),(R u106 Z2261 106),Z3372,Z4148⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1511,(R Z2619 u59 59),Z3860⟩,⟨(R u7 Z697 7),Z1754,Z2817,Z4002⟩,⟨Z975,Z2049,Z3198,Z4084⟩,⟨Z1322,Z2331,Z3462,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1382,Z2392,Z3593⟩,⟨Z507,Z1566,Z2675,Z3910⟩,⟨Z771,Z1849,Z2901,Z4029⟩,⟨(R Z1053 u69 69),Z2201,Z3280,Z4106⟩⟩,⟨⟨Z187,Z1408,Z2435,Z3716⟩,⟨Z567,Z1620,Z2691,Z3938⟩,⟨Z845,(R u70 Z1946 70),(R u58 Z3067 58),(R Z4049 u90 90)⟩,⟨(R u7 Z1116 7),Z2242,Z3309,(R Z4136 u56 56)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1475 u89 89),(R u58 Z2561 58),Z3787⟩,⟨Z656,Z1722,Z2782,(R Z3972 u56 56)⟩,⟨Z928,(R u71 Z1997 71),(R u125 (R u121 Z3144 121) 125),Z4068⟩,⟨Z1174,(R u106 Z2265 106),Z3382,Z4152⟩⟩,⟨⟨Z448,Z1523,(R (R Z2641 u113 113) u123 123),Z3868⟩,⟨(R u71 Z720 71),Z1780,Z2821,Z4010⟩,⟨Z979,Z2060,(R (R Z3233 u59 59) u61 61),Z4088⟩,⟨(R Z1347 u59 59),(R u106 Z2360 106),Z3508,(R Z1347 u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1386,Z2413,Z3615⟩,⟨Z516,Z1571,Z2679,Z3920⟩,⟨Z781,Z1860,Z2908,Z4035⟩,⟨(R u6 Z1071 6),(R (R Z2219 u105 105) u123 123),Z3295,Z4111⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1418,Z2460,Z3722⟩,⟨Z578,Z1627,Z2700,(R Z3948 u90 90)⟩,⟨(R Z892 u90 90),(R u70 Z1951 70),Z3098,(R Z4054 u90 90)⟩,⟨(R u7 Z1129 7),(R u106 Z2252 106),Z3317,Z4140⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1485,(R (R Z2589 u113 113) u122 122),Z3803⟩,⟨(R u70 Z670 70),(R u106 Z1733 106),Z2791,Z3976⟩,⟨Z937,(R u71 Z2004 71),(R u125 Z3155 125),Z4072⟩,⟨Z1200,Z2276,Z3388,(R Z4158 u56 56)⟩⟩,⟨⟨(R Z468 u90 90),Z1534,(R (R Z2646 u113 113) u123 123),Z3880⟩,⟨(R u71 Z727 71),Z1794,Z2838,(R Z4016 u90 90)⟩,⟨Z988,(R u106 Z2158 106),(R (R Z3237 u59 59) u61 61),Z4093⟩,⟨(R (R Z1370 u89 89) u123 123),(R u106 Z2367 106),Z3517,(R (R Z1370 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1390,Z2419,Z3633⟩,⟨Z526,Z1586,Z2683,Z3928⟩,⟨Z789,(R Z1902 u69 69),(R u58 (R u57 Z2947 57) 58),Z4040⟩,⟨(R u70 Z1091 70),Z2228,Z3301,Z4126⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1422 u90 90),Z2476,Z3741⟩,⟨Z596,Z1638,(R (R Z2721 u49 49) u61 61),Z3956⟩,⟨Z902,(R u7 Z1967 7),(R (R Z3102 u122 122) u123 123),(R Z4058 u90 90)⟩,⟨(R u71 Z1146 71),Z2256,Z3321,Z4144⟩⟩,⟨⟨(R u1 Z379 1),Z1496,Z2594,Z3830⟩,⟨(R u70 Z677 70),Z1748,Z2796,(R Z3984 u90 90)⟩,⟨Z947,Z2022,(R u125 Z3186 125),Z4076⟩,⟨Z1210,(R (R Z2302 u41 41) u61 61),Z3436,(R Z4163 u56 56)⟩⟩,⟨⟨Z480,Z1541,Z2651,Z3884⟩,⟨Z739,Z1805,Z2858,Z4020⟩,⟨Z1002,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3264,Z4097⟩,⟨(R (R Z1374 u89 89) u123 123),(R u106 Z2372 106),Z3563,(R (R Z1374 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1379,Z2385,Z3578⟩,⟨Z501,Z1561,Z2663,Z3906⟩,⟨Z760,Z1828,Z2894,Z4026⟩,⟨Z1022,(R (R Z2193 u41 41) u59 59),Z3274,Z4103⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1395,Z2431,Z3684⟩,⟨Z553,Z1610,Z2688,Z3934⟩,⟨(R u65 Z824 65),(R u70 Z1938 70),(R u58 (R u57 Z2955 57) 58),Z4046⟩,⟨(R u70 Z1102 70),Z2233,Z3306,Z4131⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1451 u25 25) u61 61),Z2486,Z3763⟩,⟨(R Z627 u69 69),Z1693,Z2753,Z3968⟩,⟨Z913,(R u71 Z1991 71),(R u125 (R u121 Z3138 121) 125),Z4063⟩,⟨(R u71 Z1156 71),(R u106 Z2262 106),Z3373,(R Z4149 u56 56)⟩⟩,⟨⟨Z421,Z1516,(R (R Z2620 u49 49) u59 59),Z3861⟩,⟨Z709,Z1774,Z2818,(R Z4007 u56 56)⟩,⟨Z976,Z2051,(R Z3210 u122 122),Z4085⟩,⟨(R (R Z1344 u25 25) u59 59),Z2332,Z3472,(R (R Z1344 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1383,Z2394,Z3596⟩,⟨Z510,Z1567,Z2676,Z3912⟩,⟨Z772,Z1850,Z2904,Z4030⟩,⟨(R Z1056 u69 69),Z2203,Z3283,Z4107⟩⟩,⟨⟨Z188,Z1409,Z2456,Z3718⟩,⟨Z574,Z1623,Z2692,Z3944⟩,⟨Z875,(R u70 Z1947 70),(R Z3077 u59 59),(R Z4050 u90 90)⟩,⟨(R u7 Z1118 7),Z2243,Z3310,Z4137⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1481,Z2579,Z3789⟩,⟨(R u70 Z661 70),(R u106 Z1727 106),Z2783,Z3973⟩,⟨Z929,(R u71 Z2000 71),(R u125 (R u121 Z3148 121) 125),Z4069⟩,⟨(R Z1186 u56 56),Z2266,Z3384,(R Z4154 u56 56)⟩⟩,⟨⟨(R u106 Z451 106),(R Z1528 u90 90),(R (R Z2642 u113 113) u123 123),Z3875⟩,⟨(R u71 Z721 71),Z1784,Z2833,Z4011⟩,⟨Z980,Z2061,(R (R Z3234 u59 59) u61 61),Z4089⟩,⟨Z1353,(R u106 Z2361 106),Z3509,Z1353⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1387,Z2415,Z3616⟩,⟨Z519,Z1572,Z2680,Z3922⟩,⟨Z784,Z1866,Z2909,Z4036⟩,⟨(R u6 Z1073 6),(R (R Z2220 u105 105) u123 123),Z3296,Z4123⟩⟩,⟨⟨(R u70 Z277 70),Z1419,Z2464,Z3724⟩,⟨Z579,Z1634,Z2704,Z3950⟩,⟨(R Z896 u90 90),Z1952,(R (R Z3099 u122 122) u123 123),(R Z4055 u90 90)⟩,⟨(R u7 Z1130 7),(R u106 Z2253 106),Z3318,Z4141⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1487,(R (R Z2591 u113 113) u122 122),Z3806⟩,⟨(R u70 Z673 70),(R u106 Z1736 106),Z2792,Z3978⟩,⟨Z939,Z2005,Z3158,(R Z4073 u56 56)⟩,⟨Z1202,Z2285,Z3432,Z4159⟩⟩,⟨⟨Z474,Z1535,Z2647,Z3881⟩,⟨(R u71 Z729 71),Z1795,Z2839,Z4017⟩,⟨Z998,(R u106 Z2161 106),Z3247,Z4094⟩,⟨(R (R Z1371 u89 89) u123 123),(R u106 Z2368 106),Z3545,(R (R Z1371 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1391,Z2421,Z3652⟩,⟨Z527,Z1587,Z2684,Z3930⟩,⟨Z792,(R u6 Z1909 6),(R u58 (R u57 Z2948 57) 58),Z4041⟩,⟨(R u70 Z1095 70),Z2229,Z3302,Z4127⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1425 u90 90),Z2482,Z3756⟩,⟨Z599,Z1639,(R (R Z2722 u49 49) u61 61),Z3960⟩,⟨Z903,(R u7 Z1968 7),(R Z3104 u122 122),(R (R Z4059 u56 56) u90 90)⟩,⟨(R u71 Z1148 71),Z2257,Z3333,Z4145⟩⟩,⟨⟨(R u65 Z396 65),Z1497,(R (R Z2615 u49 49) u59 59),Z3849⟩,⟨(R u70 Z679 70),Z1749,Z2797,Z3986⟩,⟨Z949,(R Z2034 u56 56),(R u125 Z3187 125),Z4077⟩,⟨Z1213,(R u125 Z2312 125),Z3437,(R Z4164 u56 56)⟩⟩,⟨⟨Z481,Z1544,Z2655,Z3885⟩,⟨Z745,Z1822,Z2887,Z4022⟩,⟨Z1003,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3267,(R Z4098 u56 56)⟩,⟨Z1375,(R u106 Z2374 106),Z3572,Z1375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223158 ok2223158)
