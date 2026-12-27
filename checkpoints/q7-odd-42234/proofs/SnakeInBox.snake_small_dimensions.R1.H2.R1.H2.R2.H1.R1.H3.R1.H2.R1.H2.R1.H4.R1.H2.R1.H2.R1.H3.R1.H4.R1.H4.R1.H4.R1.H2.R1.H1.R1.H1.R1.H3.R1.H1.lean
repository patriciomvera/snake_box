import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507192058031) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 3219847) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148527) (lf 48934106603593)) (node (node (lf 927837191354318982) (lf 17114783959) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686309) (lf 1106016) (lf 11879686309) (lf 11879686309)) (lf 55531042054213) (lf 995415378645057692)) (node (node (lf 6715326495144419672198) (lf 3227907) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363464594523139899412) (lf 100066832859176) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1663051) (lf 9003074083391570215076)) (node (node (lf 6375596055) (lf 3277117) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719529) (lf 116561655005256) (lf 106115288719529) (lf 106115288719529)) (lf 5839151171) (lf 59930564976683))) (node (node (node (lf 565253) (lf 132507192107241) (lf 565253) (lf 565253)) (node (lf 8486322024707295297670) (lf 12080021509) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551866551) (lf 119311441764505)) (node (node (lf 10134659219) (lf 8523833451) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 11275477032) (lf 16040468655) (lf 16040468655)) (lf 8412670170696942895236) (lf 140202699612319)) (node (node (lf 88520954912905) (lf 3260685) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002857884217955877012) (lf 105565196386356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1053962173398221003) (lf 131407277777063)) (node (node (lf 106113677910169) (lf 3375445) (lf 106113677910169) (lf 106113677910169)) (node (lf 94905178115550791936065562) (lf 131955623329876) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 48933972369429) (lf 1062978719843958954))) (node (node (node (lf 79791760605864921497911300) (lf 811091) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118005452542083208) (lf 15436128358) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421881) (lf 122610379350219)) (node (node (lf 83417800140907063963435012) (lf 139104597278908) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751766697) (lf 14630920282) (lf 106114751766697) (lf 106114751766697)) (lf 118211393151171) (lf 6913024035)) (node (node (lf 10404224882845128286226) (lf 3490073) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015642841255) (lf 117659958689846) (lf 105015642841255) (lf 105015642841255)) (lf 15906611405) (lf 7047274597)) (node (node (lf 15235113123) (lf 3342685) (lf 15235113123) (lf 15235113123)) (node (lf 33539064504365) (lf 138553095848026) (lf 33539064504365) (lf 33539064504365)) (lf 9003002018649834406084) (lf 132507057873069))) (node (node (node (lf 1679517) (lf 16980549845) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 12080701492) (lf 129204361715875) (lf 129204361715875)) (lf 5033730115) (lf 51133398294605)) (node (node (lf 30238247673875) (lf 8523849825) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550840499) (lf 98966247473176) (lf 12550840499) (lf 12550840499)) (lf 119311039013063) (lf 13134568226422340206660)) (node (node (lf 1946378261) (lf 3260721) (lf 1946378261) (lf 1946378261)) (node (lf 3825655861) (lf 126456320278586) (lf 3825655861) (lf 3825655861)) (lf 16040845519) (lf 128108608659657)) (node (node (lf 125906229436579) (lf 3539303) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100906021021) (lf 139653412798566) (lf 139100906021021) (lf 139100906021021)) (lf 135804653084887) (lf 9298240007368015970476)))) (node (node (node (node (lf 1597573) (lf 131407411994831) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 3441021) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705567) (lf 5973401673)) (node (node (lf 401425) (lf 16577650871) (lf 401425) (lf 401425)) (node (lf 15906218149) (lf 15436144742) (lf 15906218149) (lf 15906218149)) (lf 112713432342723) (lf 1826911)) (node (node (lf 1253401) (lf 3350935) (lf 1253401) (lf 1253401)) (node (lf 103915996995733) (lf 116559507521576) (lf 103915996995733) (lf 103915996995733)) (lf 12175256455500821782594) (lf 61029942616135)) (node (node (lf 14966595743) (lf 3342661) (lf 14966595743) (lf 14966595743)) (node (lf 106115288703129) (lf 125357748158536) (lf 106115288703129) (lf 106115288703129)) (lf 14430150867) (lf 109411845445267746617638954))) (node (node (node (lf 1613957) (lf 132507057856689) (lf 1613957) (lf 1613957)) (node (lf 89464347826474012186542088) (lf 12885426181) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551833759) (lf 119311374647448)) (node (node (lf 10403111059) (lf 8255266875) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 12215001142) (lf 12819226791) (lf 12819226791)) (lf 56630687899719) (lf 1144036915530023070)) (node (node (lf 119309428007061) (lf 3211535) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638441930775) (lf 119858847760436) (lf 34638441930775) (lf 34638441930775)) (lf 5436448837) (lf 135805726941383)) (node (node (lf 864779649745617040) (lf 3490133) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 103916399648923) (lf 14362083414) (lf 103916399648923) (lf 103916399648923)) (lf 12544200349672429731860) (lf 68727060930667))) (node (node (node (lf 7379454313395251101828) (lf 2023669) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 25841543503907) (lf 16107217008) (lf 25841543503907) (lf 25841543503907)) (lf 106115691389089) (lf 122610245066955)) (node (node (lf 99516339626131) (lf 115457101795695841518534718) (lf 99516339626131) (lf 99516339626131)) (node (lf 7084346957107568115856) (lf 15302008932) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7896134315035445444742) (lf 15772459235)) (node (node (lf 102814874558611) (lf 3211553) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505322647) (lf 126456051843126) (lf 135802505322647) (lf 135802505322647)) (lf 5302214727) (lf 62129454243881)) (node (node (lf 55528088969251) (lf 3490145) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723839311925) (lf 15704342624) (lf 68723839311925) (lf 68723839311925)) (lf 9003002017000365523092) (lf 139104127639757))) (node (node (node (lf 385041) (lf 16443416757) (lf 385041) (lf 385041)) (node (lf 1053937981860438178) (lf 12483354682) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14161584323) (lf 53332555767885)) (node (node (lf 47832447049751) (lf 1024113) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388643) (lf 109961363914776) (lf 12282388643) (lf 12282388643)) (lf 119311039013061) (lf 128108474425509)) (node (node (lf 10537361557) (lf 3473717) (lf 10537361557) (lf 10537361557)) (node (lf 3825655833) (lf 139650460008506) (lf 3825655833) (lf 3825655833)) (lf 114912858317001) (lf 128108608430249)) (node (node (lf 125906229502117) (lf 3457387) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472877) (lf 138554572243056) (lf 139101174472877) (lf 139101174472877)) (lf 122609976631447) (lf 62129856929895)))) (node (node (node (node (lf 1335443) (lf 140203773452495) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 3441023) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117051) (lf 53332287332377)) (node (node (lf 1450129) (lf 974905) (lf 1450129) (lf 1450129)) (node (lf 3288719399) (lf 16107233392) (lf 3288719399) (lf 3288719399)) (lf 125907840311491) (lf 69825498701911)) (node (node (lf 88520954929301) (lf 3514795) (lf 88520954929301) (lf 88520954929301)) (node (lf 134702591025317) (lf 125355600674856) (lf 134702591025317) (lf 134702591025317)) (lf 129206375243971) (lf 108203214755541699262988326)) (node (node (lf 12819095703) (lf 3342663) (lf 12819095703) (lf 12819095703)) (node (lf 864792845495992472) (lf 138551887888456) (lf 864792845495992472) (lf 864792845495992472)) (lf 14698602707) (lf 131407546245291))) (node (node (node (lf 581639) (lf 1085498367919390896) (lf 581639) (lf 581639)) (node (lf 128104447402149) (lf 14362386518) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588751483038) (lf 51133398278219)) (node (node (lf 14161240211) (lf 8389500989) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 12886089792) (lf 1450033) (lf 1450033)) (lf 98530627489893313900199942) (lf 106389051217826615441096736)) (node (node (lf 7969822190145161576596) (lf 3391763) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93696104730989123407855638) (lf 128654940913716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 13758980293) (lf 9076870068535266394310)) (node (node (lf 11208532131) (lf 3424599) (lf 11208532131) (lf 11208532131)) (node (lf 105015911211163) (lf 131955757547606) (lf 105015911211163) (lf 105015911211163)) (lf 119311307530389) (lf 68726792478797))) (node (node (node (lf 9887797121271134814212) (lf 2023651) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 17046741118) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7121298999747529801888) (lf 999920078253867162)) (node (node (lf 117108525703317) (lf 140203773386943) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959857203) (lf 15704662122) (lf 3959857203) (lf 3959857203)) (lf 8486466157489704943750) (lf 15504007363)) (node (node (lf 120407194820755) (lf 3309861) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653869361651925142) (lf 139650191573046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14027448519) (lf 62129454227497)) (node (node (lf 55528894308389) (lf 3424613) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557187765) (lf 126459138850916) (lf 106115557187765) (lf 106115557187765)) (lf 47834326425623) (lf 132507057823917))) (node (node (node (lf 1433745) (lf 974935) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 13422878792) (lf 4094042157) (lf 4094042157)) (lf 15235342531) (lf 121510733455565)) (node (node (lf 100615582834835) (lf 8389402689) (lf 100615582834835) (lf 100615582834835)) (node (lf 6863008549520194945170) (lf 10201333784) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 128106595131529) (lf 130307766132901)) (node (node (lf 12684894365) (lf 3408183) (lf 12684894365) (lf 12684894365)) (node (lf 3825639465) (lf 119859653066816) (lf 3825639465) (lf 3825639465)) (lf 1080978823360118928) (lf 132506789159081)) (node (node (lf 8412526040113556504708) (lf 3391859) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7084401006900703232156) (lf 9076798002144061571270) (lf 61030076833871)))) (node (node (node (node (lf 1089541) (lf 9372026984762097385646) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 1089553) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117039) (lf 53332287234073)) (node (node (lf 1812111379) (lf 8523849851) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 17046757502) (lf 7449468967) (lf 7449468967)) (lf 125908377215173) (lf 122610245099727)) (node (node (lf 88520954929289) (lf 3260681) (lf 88520954929289) (lf 88520954929289)) (node (lf 6936804533563976614036) (lf 138549740404776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 129207314800843) (lf 128108608643271)) (node (node (lf 1318945) (lf 3490121) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 14227865684) (lf 1531963) (lf 1531963)) (lf 14698569875) (lf 131407411765419))) (node (node (node (lf 1630343) (lf 974947) (lf 1630343) (lf 1630343)) (node (lf 128104984289445) (lf 1089632) (lf 128104984289445) (lf 128104984289445)) (lf 35738356260913) (lf 104576584825608357357895706)) (node (node (lf 46732801122323) (lf 139104664395965) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849709) (lf 14228267092) (lf 132503030849709) (lf 132503030849709)) (lf 127007083520195) (lf 6778806339)) (node (node (lf 1269787) (lf 3162391) (lf 1269787) (lf 1269787)) (node (lf 101717107957927) (lf 102266795671606) (lf 101717107957927) (lf 101717107957927)) (lf 14832771277) (lf 9076870068535266164902)) (node (node (lf 11476983971) (lf 3359067) (lf 11476983971) (lf 11476983971)) (node (lf 846779546229620890) (lf 125358956118106) (lf 846779546229620890) (lf 846779546229620890)) (lf 119311307415701) (lf 68726792429613))) (node (node (node (lf 1286277) (lf 1859763) (lf 1286277) (lf 1286277)) (node (lf 102815948431523) (lf 10201653272) (lf 102815948431523) (lf 102815948431523)) (lf 869299194036617376) (lf 1810525)) (node (node (lf 7822122132367603810436) (lf 140203706269886) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691405347) (lf 16912621692) (lf 3691405347) (lf 3691405347)) (lf 99135754527527676485877768) (lf 8634112179769926238370)) (node (node (lf 981871590655615122) (lf 3408169) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515577) (lf 117660227125306) (lf 1515577) (lf 1515577)) (lf 14966972619) (lf 7584161865)) (node (node (lf 99517145063587) (lf 3359079) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399665325) (lf 139653278580836) (lf 103916399665325) (lf 103916399665325)) (lf 103367511432038939215052822) (lf 139104127590573))) (node (node (node (lf 1695879) (lf 7986798679) (lf 1695879) (lf 1695879)) (node (lf 11879686315) (lf 14362402902) (lf 11879686315) (lf 11879686315)) (lf 1613893) (lf 139103053766813)) (node (node (lf 118209782161559) (lf 3162371) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638464533) (lf 131951596797976) (lf 31339638464533) (lf 31339638464533)) (lf 8560226109437932765320) (lf 9003074085041039229124)) (node (node (lf 14832607389) (lf 3359035) (lf 14832607389) (lf 14832607389)) (node (lf 3825541145) (lf 128655746220096) (lf 3825541145) (lf 3825541145)) (lf 6107603027) (lf 1080992019110232232)) (node (node (lf 56628003282983) (lf 3539315) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808193998979228) (lf 9076798002144061472918) (lf 132507192090831))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140203907735759) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88858040197222780681601030) (lf 3375485) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148511) (lf 5973401685)) (node (node (lf 1187857) (lf 17114783927) (lf 1187857) (lf 1187857)) (node (lf 12685025453) (lf 15301640199) (lf 12685025453) (lf 12685025453)) (lf 55531042086981) (lf 1135028616763703452)) (node (node (lf 7895918115861830975622) (lf 3260675) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11363464596172608667668) (lf 102265856147496) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829979623499) (lf 9003074085041038983332)) (node (node (lf 10805829787) (lf 3350935) (lf 10805829787) (lf 10805829787)) (node (lf 106115288719513) (lf 117661166649416) (lf 106115288719513) (lf 106115288719513)) (lf 5839151123) (lf 58830516477995))) (node (node (node (lf 1122437) (lf 132507192107217) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 12080685108) (lf 1384489) (lf 1384489)) (lf 140200551866543) (lf 119311441666201)) (node (node (lf 10403094675) (lf 8523833435) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 12080021521) (lf 11745452199) (lf 11745452199)) (lf 8412670172895966150788) (lf 140202699579599)) (node (node (lf 101715631349909) (lf 3293453) (lf 101715631349909) (lf 101715631349909)) (node (lf 9002857885867424645268) (lf 109963242962996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1053962173398212802) (lf 135805324288199)) (node (node (lf 106113677893785) (lf 3391829) (lf 106113677893785) (lf 106113677893785)) (node (lf 105016045559979) (lf 138552693194836) (lf 105016045559979) (lf 105016045559979)) (lf 46734814781461) (lf 1071985919098699946))) (node (node (node (lf 110512261243017) (lf 811059) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 15704342533) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421873) (lf 122610379350171)) (node (node (lf 83418980732527781374738436) (lf 139104060407996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030833321) (lf 786449) (lf 132503030833321) (lf 132503030833321)) (lf 127007486173379) (lf 7181459523)) (node (node (lf 87421711769747) (lf 3522841) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642841239) (lf 119858981978166) (lf 105015642841239) (lf 105015642841239)) (lf 8707854109071898132676) (lf 57731273498697)) (node (node (lf 8338730055520019054755) (lf 3318163) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 33539064504349) (lf 139652607492186) (lf 33539064504349) (lf 33539064504349)) (lf 8117540287063797563540) (lf 139104127639781))) (node (node (node (lf 1679533) (lf 16980549813) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 12214255623) (lf 129205167055019) (lf 129205167055019)) (lf 5033746499) (lf 68725718605909)) (node (node (lf 47830836387863) (lf 1040497) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170915) (lf 100065759117336) (lf 12148170915) (lf 12148170915)) (lf 114912455614601) (lf 13134568226422340206628)) (node (node (lf 4093878293) (lf 3375413) (lf 4093878293) (lf 4093878293)) (node (lf 35737953558569) (lf 128655343566906) (lf 35737953558569) (lf 35737953558569)) (lf 8781650092566125297862) (lf 128108608659625)) (node (node (lf 99517413531813) (lf 3359083) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557138605) (lf 131957099724906) (lf 106115557138605) (lf 106115557138605)) (lf 119311441649815) (lf 9298226494919463764140)))) (node (node (node (node (lf 1204359) (lf 131407411994799) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 3359103) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405495) (lf 5973401625)) (node (node (lf 663569) (lf 1144050110474928310) (lf 663569) (lf 663569)) (node (lf 15906349229) (lf 15704342535) (lf 15906349229) (lf 15906349229)) (lf 117111478853827) (lf 53332690034775)) (node (node (lf 84628054252200188107210772) (lf 3416479) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 99517816152213) (lf 117659019165736) (lf 99517816152213) (lf 99517816152213)) (lf 120410416455883) (lf 57731273252903)) (node (node (lf 10671579287) (lf 3162439) (lf 10671579287) (lf 10671579287)) (node (lf 101716973658265) (lf 126457259802696) (lf 101716973658265) (lf 101716973658265)) (lf 14698586323) (lf 109412288176133265261412394))) (node (node (node (lf 73735) (lf 1085498367919587536) (lf 73735) (lf 73735)) (node (lf 89464347826477860678565896) (lf 12885991488) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7084410014100092207262) (lf 119311374549144)) (node (node (lf 12013723795) (lf 8255135803) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 12482723857) (lf 16040452263) (lf 16040452263)) (lf 47834057990211) (lf 1144036915261587614)) (node (node (lf 119309428072601) (lf 3244303) (lf 119309428072601) (lf 119309428072601)) (node (lf 31339772698647) (lf 12080382004) (lf 31339772698647) (lf 31339772698647)) (lf 6241787981) (lf 135805726941351)) (node (node (lf 1335331) (lf 3539285) (lf 1335331) (lf 1335331)) (node (lf 103916399583387) (lf 125358687682646) (lf 103916399583387) (lf 103916399583387)) (lf 12544182333624451366932) (lf 68726792478821))) (node (node (node (lf 237585) (lf 2007267) (lf 237585) (lf 237585)) (node (lf 58827831877675) (lf 16912449541) (lf 58827831877675) (lf 58827831877675)) (lf 106115691323553) (lf 122610245066907)) (node (node (lf 117108525670547) (lf 140204310388959) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855234388183685070992) (lf 15435874321) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8486430125394151096454) (lf 15369789635)) (node (node (lf 120407060603027) (lf 3391779) (lf 120407060603027) (lf 120407060603027)) (node (lf 135801968320663) (lf 128655075131446) (lf 135801968320663) (lf 135801968320663)) (lf 7449731143) (lf 7047274569)) (node (node (lf 55528894275619) (lf 3514795) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570810925) (lf 16107044960) (lf 68723570810925) (lf 68723570810925)) (lf 9003002018649834291348) (lf 139104127639725))) (node (node (node (lf 647185) (lf 2023543) (lf 647185) (lf 647185)) (node (lf 1053944579064430763) (lf 12885426183) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15235326147) (lf 68725987057749)) (node (node (lf 84022336846697872777953286) (lf 1024097) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 116558433779736) (lf 12282388627) (lf 12282388627)) (lf 128107132035269) (lf 130307497681093)) (node (node (lf 12684861595) (lf 3506485) (lf 12684861595) (lf 12684861595)) (node (lf 35737953542185) (lf 109964048269376) (lf 35737953542185) (lf 35737953542185)) (lf 132505178595529) (lf 132506789388489)) (node (node (lf 6641602578041397330052) (lf 3285391) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472861) (lf 139654083887216) (lf 139101174472861) (lf 139101174472861)) (lf 118211661586583) (lf 62129856897103)))) (node (node (node (node (lf 1597587) (lf 140203773452463) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 1089543) (lf 100617059360931) (lf 100617059360931)) (lf 106115691372719) (lf 5973385289)) (node (node (lf 1712273) (lf 860249) (lf 1712273) (lf 1712273)) (node (lf 7449485359) (lf 16912449543) (lf 7449485359) (lf 7449485359)) (lf 125908377182403) (lf 53332690001951)) (node (node (lf 84122774184073) (lf 3547567) (lf 84122774184073) (lf 84122774184073)) (node (lf 134702591025301) (lf 126455112319016) (lf 134702591025301) (lf 134702591025301)) (lf 129207314784459) (lf 108203214782563847118569510)) (node (node (lf 14966579351) (lf 3375433) (lf 14966579351) (lf 14966579351)) (node (lf 833265998702641304) (lf 139651399532616) (lf 833265998702641304) (lf 833265998702641304)) (lf 14430134467) (lf 130307900334251))) (node (node (node (lf 1122439) (lf 1085498367650955440) (lf 1122439) (lf 1122439)) (node (lf 128104984289447) (lf 14630469637) (lf 128104984289447) (lf 128104984289447)) (lf 9371810785588483047582) (lf 51133398278171)) (node (node (lf 7748434236364146507923) (lf 14020088513050138345532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91882494649641645491191824) (lf 13422362641) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 98531217785703672605851654) (lf 1859683)) (node (node (lf 7969822186296669536392) (lf 3178773) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 93696104703966975552176150) (lf 131953475846196) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14832738507) (lf 9076870068535266394278)) (node (node (lf 11476967587) (lf 3473751) (lf 11476967587) (lf 11476967587)) (node (lf 855787295844221098) (lf 138552827412566) (lf 855787295844221098) (lf 855787295844221098)) (lf 121510330785941) (lf 68727060930661))) (node (node (node (lf 1286289) (lf 2023635) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 1187847) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 869299194305118384) (lf 999920078253801626)) (node (node (lf 117110136316053) (lf 140204243271902) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187619) (lf 16107044881) (lf 3557187619) (lf 3557187619)) (lf 1646665) (lf 15504007331)) (node (node (lf 120409073901723) (lf 3326245) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076626847213796245654) (lf 105565599039546) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14966989007) (lf 7047258185)) (node (node (lf 55528894341157) (lf 3457381) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557187757) (lf 128658162139236) (lf 106115557187757) (lf 106115557187757)) (lf 103367511432038939215151174) (lf 139104396091597))) (node (node (node (lf 1695889) (lf 974903) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 14227767303) (lf 4094009381) (lf 4094009381)) (lf 14161633475) (lf 139103053766869)) (node (node (lf 118207768879251) (lf 925793) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 125354526933016) (lf 1482805) (lf 1482805)) (lf 119311039013001) (lf 134705812644037)) (node (node (lf 14832378013) (lf 3473719) (lf 14832378013) (lf 14832378013)) (node (lf 3825639449) (lf 12885688384) (lf 3825639449) (lf 3825639449)) (lf 1080978823225868432) (lf 1080992019110461640)) (node (node (lf 8412526040113757855876) (lf 3424627) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808194401697964) (lf 8191327264458147414166) (lf 61030076833839)))) (node (node (node (node (lf 73733) (lf 9372022478413690945710) (lf 73733) (lf 73733)) (node (lf 6715398561535624495238) (lf 1187973) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117023) (lf 6510288921)) (node (node (lf 1812127763) (lf 8389615723) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 10200743953) (lf 11879702699) (lf 11879702699)) (lf 125908377247941) (lf 140202699612375)) (node (node (lf 101715631349911) (lf 3178765) (lf 101715631349911) (lf 101715631349911)) (node (lf 9002857885867424759972) (lf 139649252048936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 129207314768067) (lf 128108608643239)) (node (node (lf 87045020344130017658339344) (lf 3342667) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 34638710399019) (lf 125358553464916) (lf 34638710399019) (lf 34638710399019)) (lf 8043744303020015894674) (lf 1071986469458690250))) (node (node (node (lf 1122313) (lf 974931) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 15301640197) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4362592313) (lf 104576584816600607743361050)) (node (node (lf 29139004497941) (lf 139104127525053) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783081) (lf 14362001425) (lf 106114751783081) (lf 106114751783081)) (lf 118211393167559) (lf 6778806307)) (node (node (lf 50031738724379) (lf 3277079) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091751) (lf 105565330604086) (lf 105015777091751) (lf 105015777091751)) (lf 15906513101) (lf 9076870067985174806694)) (node (node (lf 12013854883) (lf 3391835) (lf 12013854883) (lf 12013854883)) (node (lf 855786745484361882) (lf 126458467762266) (lf 855786745484361882) (lf 855786745484361882)) (lf 134705007206597) (lf 132507057873125))) (node (node (node (lf 1417349) (lf 1728691) (lf 1417349) (lf 1417349)) (node (lf 129204227498147) (lf 11274616839) (lf 129204227498147) (lf 129204227498147)) (lf 869298094524989600) (lf 53332555817045)) (node (node (lf 7822230220957683957892) (lf 1148553160883421374) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959840803) (lf 17046683665) (lf 3959840803) (lf 3959840803)) (lf 99135754527527676485861384) (lf 1876069)) (node (node (lf 981886983952629915) (lf 3522857) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35737953558581) (lf 119859250413626) (lf 35737953558581) (lf 35737953558581)) (lf 16040714443) (lf 7584161833)) (node (node (lf 125905424130211) (lf 3408231) (lf 125905424130211) (lf 125905424130211)) (node (lf 103916399665309) (lf 128658296356966) (lf 103916399665309) (lf 103916399665309)) (lf 103367511432038389123694614) (lf 9298240007368016167116))) (node (node (node (lf 1433759) (lf 7986798647) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 14630469639) (lf 11611234469) (lf 11611234469)) (lf 46734143692867) (lf 139103053717709)) (node (node (lf 100615985488019) (lf 3187075) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363464596172608782372) (lf 138548666662936) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8560262138234951729288) (lf 9003074085041039229092)) (node (node (lf 8117414157133615939732) (lf 3391803) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288719541) (lf 131954281152576) (lf 106115288719541) (lf 106115288719541)) (lf 5704933443) (lf 1080992018976014504)) (node (node (lf 56628540153895) (lf 3252619) (lf 56628540153895) (lf 56628540153895)) (lf 1564735) (lf 9076798001593970114710) (lf 132507192090799))))) (node (node (node (node (node (lf 1204357) (lf 140203907735727) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 3391869) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705591) (lf 48934106603545)) (node (node (lf 139273) (lf 16577781975) (lf 139273) (lf 139273)) (node (lf 15906250925) (lf 15301927012) (lf 15906250925) (lf 15906250925)) (lf 97926090784102505085681668) (lf 1135028616763637916)) (node (node (lf 7896026205551489900678) (lf 3293443) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101716973740197) (lf 105564391079976) (lf 101716973740197) (lf 101716973740197)) (lf 58829979639883) (lf 1892455)) (node (node (lf 10805829783) (lf 3547567) (lf 10805829783) (lf 10805829783)) (node (lf 101717107875993) (lf 119860189937736) (lf 101717107875993) (lf 101717107875993)) (lf 6107586627) (lf 109412288176133265261609034))) (node (node (node (lf 1220741) (lf 132507192107185) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678582308) (lf 12214902838) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866527) (lf 119311307448473)) (node (node (lf 12013707411) (lf 8523833403) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 12080783412) (lf 12819226795) (lf 12819226795)) (lf 8412670172896167501956) (lf 140202699579551)) (node (node (lf 119307817394325) (lf 3326221) (lf 119307817394325) (lf 119307817394325)) (node (lf 1499191) (lf 116560312827956) (lf 1499191) (lf 1499191)) (lf 1679437) (lf 128108608413863)) (node (node (lf 725166411895472272) (lf 3424597) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 105016045559963) (lf 139652204838996) (lf 105016045559963) (lf 105016045559963)) (lf 48933972254741) (lf 1941613))) (node (node (node (lf 6198790635083801870468) (lf 679987) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034107016) (lf 15704563818) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691421857) (lf 121510733439179)) (node (node (lf 99516071190675) (lf 1139544861982818492) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607917) (lf 1187936) (lf 132504104607917) (lf 132504104607917)) (lf 127008023044291) (lf 7181459491)) (node (node (lf 102815008792731) (lf 3277083) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642742935) (lf 12214599734) (lf 105015642742935) (lf 105015642742935)) (lf 1695823) (lf 57731273498665)) (node (node (lf 1351717) (lf 3408225) (lf 1351717) (lf 1351717)) (node (lf 68723570860085) (lf 15301640288) (lf 68723570860085) (lf 68723570860085)) (lf 9003002018649834406036) (lf 130307900350669))) (node (node (node (lf 918828892453732484) (lf 16443547861) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167022243) (lf 12214919222) (lf 129205167022243) (lf 129205167022243)) (lf 13356277955) (lf 68725718605901)) (node (node (lf 47832447000599) (lf 1040481) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170899) (lf 102264782405656) (lf 12148170899) (lf 12148170899)) (lf 128107668906183) (lf 13134550210374361710628)) (node (node (lf 6241361941) (lf 3391797) (lf 6241361941) (lf 6241361941)) (node (lf 4362543159) (lf 131953878499386) (lf 4362543159) (lf 4362543159)) (lf 1712209) (lf 132506789404873)) (node (node (lf 125905692598437) (lf 3391851) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557138589) (lf 138554169589866) (lf 106115557138589) (lf 106115557138589)) (lf 135804250415255) (lf 9298240007367613317292)))) (node (node (node (node (lf 1335431) (lf 140203773485263) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 3383707) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405487) (lf 53332287332425)) (node (node (lf 1187977) (lf 974953) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 15704580202) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907571876035) (lf 69825498701915)) (node (node (lf 84628054252196339615170568) (lf 3449251) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103916265447573) (lf 119858042454056) (lf 103916265447573) (lf 103916265447573)) (lf 129206509478091) (lf 108203214782563847118798918)) (node (node (lf 12819095707) (lf 3211591) (lf 12819095707) (lf 12819095707)) (node (lf 106115288604825) (lf 128656283091016) (lf 106115288604825) (lf 106115288604825)) (lf 14295916739) (lf 109412288167125515646877738))) (node (node (node (lf 188423) (lf 1085498367919587504) (lf 188423) (lf 188423)) (node (lf 97318121824421) (lf 13422862408) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751548590) (lf 119311240331416)) (node (node (lf 14161207443) (lf 2072701) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 12483436602) (lf 16040583343) (lf 16040583343)) (lf 56630687883331) (lf 6510338141)) (node (node (lf 6789122479188201341064) (lf 3260687) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 30239992635415) (lf 125356405981236) (lf 30239992635415) (lf 30239992635415)) (lf 7315497029) (lf 131407143297191)) (node (node (lf 2885984291) (lf 3359063) (lf 2885984291) (lf 2885984291)) (node (lf 105015911276715) (lf 126458199326806) (lf 105015911276715) (lf 105015911276715)) (lf 12544200349672429617172) (lf 59930565189709))) (node (node (node (lf 368657) (lf 2007251) (lf 368657) (lf 368657)) (node (lf 58827831894059) (lf 16912523388) (lf 58827831894059) (lf 58827831894059)) (lf 106115557171377) (lf 122610245001371)) (node (node (lf 117110136283283) (lf 140204310388927) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 15436226662) (lf 1466419) (lf 1466419)) (lf 8486466154191170060422) (lf 15369789603)) (node (node (lf 120409073885339) (lf 3424547) (lf 120409073885339) (lf 120409073885339)) (node (lf 7010591510958326464662) (lf 131953610063926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7449862223) (lf 7047274537)) (node (node (lf 29140078370853) (lf 3375461) (lf 29140078370853) (lf 29140078370853)) (node (lf 95509714830349899919622172) (lf 16912449632) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1761367) (lf 139104396091621))) (node (node (node (lf 9961593105864873607174) (lf 1040503) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064422562) (lf 12886007872) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624729795) (lf 53332555767837)) (node (node (lf 84023517438318590189256710) (lf 1024065) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 117657945423896) (lf 12550824099) (lf 12550824099)) (lf 114912455598217) (lf 130307497681061)) (node (node (lf 14832345243) (lf 3522869) (lf 14832345243) (lf 14832345243)) (node (lf 4362543157) (lf 116561118134336) (lf 4362543157) (lf 4362543157)) (lf 132505178579145) (lf 132506789388457)) (node (node (lf 8412490009117514285188) (lf 3482023) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100905971885) (lf 139654889193596) (lf 139100905971885) (lf 139100905971885)) (lf 122609976533143) (lf 62129856897071)))) (node (node (node (node (lf 1597603) (lf 8855513644349823500462) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 1106053) (lf 127005338427555) (lf 127005338427555)) (lf 106115691372703) (lf 5973385241)) (node (node (lf 1204243) (lf 860217) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 16912539772) (lf 3154468903) (lf 3154468903)) (lf 117111747322053) (lf 52232909938767)) (node (node (lf 101715094462613) (lf 3383707) (lf 101715094462613) (lf 101715094462613)) (node (lf 103915996881045) (lf 128654135607336) (lf 103915996881045) (lf 103915996881045)) (lf 120410416439491) (lf 108203214782563297027211302)) (node (node (lf 14966841503) (lf 3408201) (lf 14966841503) (lf 14966841503)) (node (lf 864792845495894168) (lf 117661971955796) (lf 864792845495894168) (lf 864792845495894168)) (lf 14430134419) (lf 130307900137643))) (node (node (node (lf 1237127) (lf 1085497268139327664) (lf 1237127) (lf 1237127)) (node (lf 128105521160359) (lf 14630821978) (lf 128105521160359) (lf 128105521160359)) (lf 9371806279240076607646) (lf 104576584825608357357961290)) (node (node (lf 1220629) (lf 139104664527069) (lf 1220629) (lf 1220629)) (node (lf 97318524526761) (lf 13422960712) (lf 97318524526761) (lf 97318524526761)) (lf 113812943986883) (lf 6913040483)) (node (node (lf 7969822190145161576584) (lf 3227925) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 93696104730989123407757334) (lf 138550545711156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15906480331) (lf 8781695141208057757862)) (node (node (lf 12013838499) (lf 3490135) (lf 12013838499) (lf 12013838499)) (node (lf 855787295844221082) (lf 139652339056726) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510599237829) (lf 62129722662957))) (node (node (node (lf 1417361) (lf 2023603) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 1187975) (lf 102816082665643) (lf 102816082665643)) (lf 869299194305118368) (lf 990912328639266970)) (node (node (lf 117110136348821) (lf 140204243271870) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187603) (lf 16107315312) (lf 3557187603) (lf 3557187603)) (lf 99135754527527676485877828) (lf 15772442819)) (node (node (lf 120409073868947) (lf 3211559) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651826838) (lf 109963645616186) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040730831) (lf 7047258153)) (node (node (lf 88253503491431971867082756) (lf 3506533) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557187741) (lf 131956697071716) (lf 106115557187741) (lf 106115557187741)) (lf 103367511432038939215151126) (lf 139104396091565))) (node (node (node (lf 1302663) (lf 8523800679) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 14228185172) (lf 7315234853) (lf 7315234853)) (lf 15235375299) (lf 121510733455517)) (node (node (lf 100615985504407) (lf 925761) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339638579237) (lf 126454038577176) (lf 31339638579237) (lf 31339638579237)) (lf 8560262142083443769540) (lf 128108474179749)) (node (node (lf 12684861589) (lf 3506487) (lf 12684861589) (lf 12684861589)) (node (lf 4362543145) (lf 125357211287616) (lf 4362543145) (lf 4362543145)) (lf 1728595) (lf 1080992019110461608)) (node (node (lf 1368103) (lf 3473779) (lf 1368103) (lf 1368103)) (lf 9298023808194401697948) (lf 9076798002144061571222) (lf 132507192090855)))) (node (node (node (node (lf 172037) (lf 1974385) (lf 172037) (lf 172037)) (node (lf 8486285992611741450374) (lf 10201636888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 105015911309487) (lf 5973286937)) (node (node (lf 3422740499) (lf 8389615707) (lf 3422740499) (lf 3422740499)) (node (lf 11879702695) (lf 10201735192) (lf 11879702695) (lf 11879702695)) (lf 7822338331541218279556) (lf 122610245099679)) (node (node (lf 119307817394327) (lf 3195149) (lf 119307817394327) (lf 119307817394327)) (node (lf 9002857885867424759956) (lf 100067638165556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 981897982156300482) (lf 135805726957799)) (node (node (lf 88521357631641) (lf 3178833) (lf 88521357631641) (lf 88521357631641)) (node (lf 94905178124558541550665770) (lf 126458065109076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1744981) (lf 1071986469458690218))) (node (node (node (lf 40134926082057) (lf 974899) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123428) (lf 15301910628) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4362575905) (lf 104576584825607806998102042)) (node (node (lf 46732801155093) (lf 139104597410012) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849705) (lf 14362484822) (lf 132503030849705) (lf 132503030849705)) (lf 127007486189767) (lf 7181492323)) (node (node (lf 50031738740763) (lf 3375385) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091735) (lf 109963377180726) (lf 105015777091735) (lf 105015777091735)) (lf 14832738501) (lf 1908841)) (node (node (lf 15235080355) (lf 3440987) (lf 15235080355) (lf 15235080355)) (node (lf 1548349) (lf 128657491050586) (lf 1548349) (lf 1548349)) (lf 121510330671253) (lf 139104396091627))) (node (node (node (lf 1679493) (lf 1108019663920054450) (lf 1679493) (lf 1679493)) (node (lf 129205167038635) (lf 11275395112) (lf 129205167038635) (lf 129205167038635)) (lf 1597507) (lf 68725987057755)) (node (node (lf 7822230220957885309060) (lf 1040509) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959840787) (lf 17046839422) (lf 3959840787) (lf 3959840787)) (lf 114912455614661) (lf 59930430971973)) (node (node (lf 981886983818403986) (lf 3195179) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339772813353) (lf 12483035194) (lf 31339772813353) (lf 31339772813353)) (lf 14966972615) (lf 7047028777)) (node (node (lf 99517413499043) (lf 3424615) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021045) (lf 131956831289446) (lf 139100906021045) (lf 139100906021045)) (lf 119311441748119) (lf 9298240007368016167084))) (node (node (node (lf 1695903) (lf 7986667575) (lf 1695903) (lf 1695903)) (node (lf 12684992683) (lf 14630838362) (lf 12684992683) (lf 12684992683)) (lf 55530236715075) (lf 139103053717661)) (node (node (lf 118209782145171) (lf 3195139) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464596172608782356) (lf 139648178307096) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8560262142083443769480) (lf 8707908163813707907236)) (node (node (lf 1302559) (lf 3440955) (lf 1302559) (lf 1302559)) (node (lf 101717107974313) (lf 138551351017536) (lf 101717107974313) (lf 101717107974313)) (lf 5704933395) (lf 1925227)) (node (node (lf 30239724199971) (lf 3449251) (lf 30239724199971) (lf 30239724199971)) (lf 35738356244535) (lf 1777753) (lf 140203907735783))))) (node (node (node (node (node (lf 1335429) (lf 140203773485287) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 3416479) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705583) (lf 6510288983)) (node (node (lf 270353) (lf 16577781943) (lf 270353) (lf 270353)) (node (lf 12684992677) (lf 15435874311) (lf 12684992677) (lf 12684992677)) (lf 97926681079912863791333380) (lf 1135028616360984732)) (node (node (lf 7896026205551422750854) (lf 3326211) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915996995749) (lf 109962437656616) (lf 103915996995749) (lf 103915996995749)) (lf 58829979607107) (lf 57731273482311)) (node (node (lf 12819112095) (lf 3195205) (lf 12819112095) (lf 12819112095)) (node (lf 106115288703145) (lf 13422559304) (lf 106115288703145) (lf 106115288703145)) (lf 6107586579) (lf 109412288176133265261609002))) (node (node (node (lf 1351813) (lf 132507192074417) (lf 1351813) (lf 1351813)) (node (lf 89464347790445215167578120) (lf 12483338298) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551833775) (lf 119311374647496)) (node (node (lf 14161191059) (lf 8255266907) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 12214255633) (lf 16040452267) (lf 16040452267)) (lf 1630279) (lf 1004422578034032798)) (node (node (lf 101715094446217) (lf 3162383) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772796967) (lf 117659824472116) (lf 31339772796967) (lf 31339772796967)) (lf 5167996997) (lf 127008828350631)) (node (node (lf 864779649745649808) (lf 3473749) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 103916399648939) (lf 119861129461846) (lf 103916399648939) (lf 103916399648939)) (lf 12544200349672429731908) (lf 62129722712165))) (node (node (node (lf 7379382255801213173892) (lf 13651140118577370775602) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 16107044869) (lf 1400875) (lf 1400875)) (lf 106115691389105) (lf 121510733373595)) (node (node (lf 117108257235091) (lf 2089087) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607913) (lf 15301640209) (lf 132504104607913) (lf 132504104607913)) (lf 127008023109831) (lf 15504023779)) (node (node (lf 120407194837147) (lf 3178785) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802505322663) (lf 125356540198966) (lf 135802505322663) (lf 135802505322663)) (lf 5436465223) (lf 7584161895)) (node (node (lf 29139809902627) (lf 3440993) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738221977629) (lf 15435874400) (lf 35738221977629) (lf 35738221977629)) (lf 9002984002601856041108) (lf 130307900350637))) (node (node (node (lf 253969) (lf 16443547829) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 12482723847) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624713411) (lf 68725718605853)) (node (node (lf 47832446984211) (lf 1040449) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550856883) (lf 105563317338136) (lf 12550856883) (lf 12550856883)) (lf 128106595147913) (lf 128108474425541)) (node (node (lf 10805813403) (lf 3424565) (lf 10805813403) (lf 10805813403)) (node (lf 3825655849) (lf 138550948364346) (lf 3825655849) (lf 3825655849)) (lf 101553901283135817486237712) (lf 132506789404841)) (node (node (lf 125906229469349) (lf 3441003) (lf 125906229469349) (lf 125906229469349)) (node (lf 139101174472885) (lf 139653681234026) (lf 139101174472885) (lf 139101174472885)) (lf 122609976631495) (lf 1957999)))) (node (node (node (node (lf 1597575) (lf 140203773485231) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 3408255) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405471) (lf 6510288981)) (node (node (lf 1319057) (lf 974937) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 16107044871) (lf 1433647) (lf 1433647)) (lf 117111747289283) (lf 53332690001999)) (node (node (lf 84628054252200188107194376) (lf 3482023) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 101716973625493) (lf 11275075624) (lf 101716973625493) (lf 101716973625493)) (lf 120410282221763) (lf 108203214782563847118798886)) (node (node (lf 14966579355) (lf 3227975) (lf 14966579355) (lf 14966579355)) (node (lf 864792845495992488) (lf 131954818023496) (lf 864792845495992488) (lf 864792845495992488)) (lf 14295916691) (lf 131407546245323))) (node (node (node (lf 319495) (lf 8892402629997261095088) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 14228168788) (lf 92919941079177) (lf 92919941079177)) (lf 9371810785588751548574) (lf 1794139)) (node (node (lf 12013756563) (lf 8389501021) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 12885426193) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687948871) (lf 6510321745)) (node (node (lf 7969714099905612644488) (lf 3326223) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 93696104730989123407855654) (lf 126455917625396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14027432139) (lf 135805189808295)) (node (node (lf 87650737709102135901454371) (lf 3408215) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105015911276699) (lf 128657222615126) (lf 105015911276699) (lf 105015911276699)) (lf 121510599237843) (lf 59930565189677))) (node (node (node (lf 630801) (lf 2007219) (lf 630801) (lf 630801)) (node (lf 58827831861283) (lf 17046683653) (lf 58827831861283) (lf 58827831861283)) (lf 106115557105825) (lf 999920078253867210)) (node (node (lf 99516339658901) (lf 140204310257855) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 15704342545) (lf 3691421747) (lf 3691421747)) (lf 8486466157489772093574) (lf 15772475619)) (node (node (lf 102815008776339) (lf 3522851) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361651925158) (lf 138550679928886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14027448523) (lf 7584161893)) (node (node (lf 55528357437477) (lf 3391845) (lf 55528357437477) (lf 55528357437477)) (node (lf 95509714830349899516968988) (lf 17046683744) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 48934106488855) (lf 132507057823949))) (node (node (node (lf 1302673) (lf 974951) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 13422362631) (lf 1417261) (lf 1417261)) (lf 14161600707) (lf 105181121531399715726917660)) (node (node (lf 87421443301523) (lf 8389533793) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550824083) (lf 119856968712216) (lf 12550824083) (lf 12550824083)) (lf 128107668906181) (lf 130307766132933)) (node (node (lf 10805813397) (lf 3359031) (lf 10805813397) (lf 10805813397)) (node (lf 31339638497305) (lf 117660629778496) (lf 31339638497305) (lf 31339638497305)) (lf 941365585509941392) (lf 128108474212521)) (node (node (lf 8412526037914533249156) (lf 3359091) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100905971869) (lf 135804116066455) (lf 69826438324327)))) (node (node (node (node (lf 873787397950718084) (lf 9372026984762365821102) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 1187845) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117047) (lf 6510288969)) (node (node (lf 1543675923) (lf 64878166081592) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 17046683655) (lf 4228243499) (lf 4228243499)) (lf 125907840344261) (lf 69825364451415)) (node (node (lf 119307280507029) (lf 3227913) (lf 119307280507029) (lf 119307280507029)) (node (lf 134702859460757) (lf 131952670539816) (lf 134702859460757) (lf 134702859460757)) (lf 129206509461699) (lf 131407277777123)) (node (node (lf 8191210140627843104918) (lf 3457353) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864792845361676440) (lf 119860995244116) (lf 864792845361676440) (lf 864792845361676440)) (lf 14698569923) (lf 131407411962059))) (node (node (node (lf 1368199) (lf 1007735) (lf 1368199) (lf 1368199)) (node (lf 97318121808009) (lf 786437) (lf 97318121808009) (lf 97318121808009)) (lf 1581121) (lf 104576584825608357357961242)) (node (node (lf 29138736029715) (lf 139104664527037) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751783085) (lf 14227767313) (lf 106114751783085) (lf 106114751783085)) (lf 118210990497987) (lf 7181475939)) (node (node (lf 7969822190145161560200) (lf 3277077) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015777091763) (lf 139650057355316) (lf 105015777091763) (lf 105015777091763)) (lf 14027432133) (lf 9076843046387410583718)) (node (node (lf 15235063971) (lf 3539287) (lf 15235063971) (lf 15235063971)) (node (lf 855787295844155546) (lf 14630518874) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510599237781) (lf 68726792429645))) (node (node (node (lf 1679505) (lf 1859795) (lf 1679505) (lf 1679505)) (node (lf 129204361732267) (lf 10200743943) (lf 129204361732267) (lf 129204361732267)) (lf 869299194305052832) (lf 999919527894007962)) (node (node (lf 6641530511650192507012) (lf 140204243140798) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959873587) (lf 16912449553) (lf 3959873587) (lf 3959873587)) (lf 99135754527523827993837576) (lf 15772442787)) (node (node (lf 837756402579759250) (lf 3375401) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076653868811560468630) (lf 116560715481146) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13893198023) (lf 57731139051561)) (node (node (lf 95119098552483) (lf 3539301) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472891) (lf 138553766936676) (lf 139101174472891) (lf 139101174472891)) (lf 103367511405016791359471638) (lf 139104127590605))) (node (node (node (lf 1433735) (lf 8523800663) (lf 1433735) (lf 1433735)) (node (lf 7315365933) (lf 14362001415) (lf 7315365933) (lf 7315365933)) (lf 8338874188302428700867) (lf 139103053766861)) (node (node (lf 118208171548823) (lf 794689) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638579221) (lf 128653061865496) (lf 31339638579221) (lf 31339638579221)) (lf 7969930299079227113608) (lf 130307497435301)) (node (node (lf 14832345237) (lf 3522871) (lf 14832345237) (lf 14832345237)) (node (lf 4362543129) (lf 126456722931776) (lf 4362543129) (lf 4362543129)) (lf 5839167571) (lf 1049465172316979368)) (node (node (lf 56627600613411) (lf 3506547) (lf 56627600613411) (lf 56627600613411)) (lf 9298010295745849426076) (lf 9076770979996205891734) (lf 140203907735787)))) (node (node (node (node (lf 303109) (lf 7584211025) (lf 303109) (lf 303109)) (node (lf 8486322024707362447494) (lf 11275378728) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 105015911309471) (lf 119311441764553)) (node (node (lf 82814444134824463330082835) (lf 8389615675) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819243183) (lf 11274616849) (lf 12819243183) (lf 12819243183)) (lf 8412634141899923931268) (lf 140202699612367)) (node (node (lf 119309428007063) (lf 3244301) (lf 119309428007063) (lf 119309428007063)) (node (lf 9002839869819446395028) (lf 102266661453876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1053955576194228418) (lf 131407277777095)) (node (node (lf 106113677910173) (lf 3211601) (lf 106113677910173) (lf 106113677910173)) (node (lf 94905178124558541550665754) (lf 128657088397396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 48933972369477) (lf 1071986469458493610))) (node (node (node (lf 79791760533807327459983364) (lf 1007715) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560081976655523119240) (lf 15435874309) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4362477601) (lf 122610379350227)) (node (node (lf 46732801187861) (lf 139104597409980) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607919) (lf 14630469649) (lf 132504104607919) (lf 132504104607919)) (lf 127008023060679) (lf 6913024067)) (node (node (lf 50031738707987) (lf 3408153) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107859607) (lf 116560447045686) (lf 101717107859607) (lf 101717107859607)) (lf 15906480325) (lf 62129454243941)) (node (node (lf 12013887651) (lf 3490139) (lf 12013887651) (lf 12013887651)) (node (lf 35738222026805) (lf 131956025983066) (lf 35738222026805) (lf 35738222026805)) (lf 134705007206549) (lf 132507057873101))) (node (node (node (lf 1417373) (lf 16980549861) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 12080021511) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 53332555816989)) (node (node (lf 1237015) (lf 8523849841) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 92369177608216) (lf 12282405043) (lf 12282405043)) (lf 128106595147973) (lf 57731139018789)) (node (node (lf 1286173) (lf 3309867) (lf 1286173) (lf 1286173)) (node (lf 31339772813337) (lf 125356808634426) (lf 31339772813337) (lf 31339772813337)) (lf 16040714439) (lf 132506789404901)) (node (node (lf 125905692565667) (lf 3457383) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100906021037) (lf 138553901154406) (lf 139100906021037) (lf 139100906021037)) (lf 122610110881991) (lf 8855504637150434525356))) (node (node (node (lf 1695919) (lf 17114783975) (lf 1695919) (lf 1695919)) (node (lf 15906218155) (lf 786439) (lf 15906218155) (lf 15906218155)) (lf 55531042021443) (lf 1135028616763703500)) (node (node (lf 118209782210711) (lf 3219847) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363446580124630417428) (lf 98967321215016) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8560262142083443753096) (lf 9003056068993060733092)) (node (node (lf 4228112407) (lf 3178813) (lf 4228112407) (lf 4228112407)) (node (lf 101717107974297) (lf 139650862661696) (lf 101717107974297) (lf 101717107974297)) (lf 6107619411) (lf 59930565173291)) (node (node (lf 56628540137507) (lf 3187075) (lf 56628540137507) (lf 56628540137507)) (lf 35738356244511) (lf 53332287348821) (lf 132507192058063))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe8c62888d5179d24a65628a81113222745e78bb718da234a3c9cc3304ca2a0451c8c5d0f26215c42d8c11189a2edc451889d179e2f34494879b0f861ef45e28bcb18e20ed42108411168a2dcc63e80170b1e31d45e24c7f921e274a63ec58d18e931ee072833098f307ec1974c778baa16a4632cc65135931d641b8bf30e9e0d9444b4c7194722a0461982650f2631345db892911462f3c4298c3987622352494ca39150230cc1328793189a2edc44e8bcd109a31743c888be8f2730cc131825d158a2a0451c879312522f3c44c88a3179a2edc0a98155029a02046228c2d00ca1e6c33b85610c9d24a63c98c3304c609745628a81147230e45e6889d176e054c0aa814d18da24a462280650c9e15043cd4c3998661e4c1d88c5d187231c44608c7390922352638cc39186631743c888c2987330cc3c983b118ba2b145408a3902da30b461c8929031e318645f8c4f9092235a61ccac5147205b46168c5d189e1e6a3c9c7930cae2edc4518bcf18c2307c63087930cae2edc4518bcf113a2f3463887bd18722362638cc5d0f26195c5db889d117e2f32630ca81158a30cc62e87930cae2edc4518bcf113a2f343c88929084a318262dc5fd0be22fca61bcc1f11811e4e62e8c3304c6099412e8c5b176e228c44e8bcf179a1e4c637879b0f7a2f2c61b8c3304ba09941318c5b176e22745e68c5d11462f3c6348c6f8f222344630cc6107691e4e4258793117d31a61da885511a9316e5628a81147219546368bcf11322f3462d867900c93176619826304ca2b145408a39075631745e78c69179a22745db8c4d0cae31b6350869f010131a662e8bcf18660e8c5628a3907ae318c5b98c6918b131ae43f86cf10b931a63fb88d518cf21443cd4c65922a268261fc00303a630fa62ecc330756099412e8ac5150228e444c88a3179a2edc1f0806518b719dc32a8c4d8b32165c00b4c33958a28e46198c4d10ae21641dc8c5b18ba2f3c44c88a3179a2edc1f083df0caa317e33b806498bb316c6198c4d10b20ee41dd8857158a2a0451c8425084624a4040879f18c62f3444e8bb70d3e195a62dcc33189a21641dc83bb158a2a0451c8c51179e109421180810a1a146462d4c4d98662b145408a39189a2f3c63289290f4631741dc83b705da0bbc62f801698bb2a045628c4d179e319449487a30f3a30cc51c8c6318ba2f3444e8bb70a3202042118c53077531966268bcf18662b145408a39084a0edc1dd885b05da0bbc00b8c5d0f42318c5e6889d176e1a8432b4c6387c230b262ecac51472146c2888c5b976e22745e683e107be0192626cc33158a2a0451c889911462f345db8c4d0a3631441dc8c5385da0bbc00b4c5191322f341f08c52989b1e8461683e10cf20ee442d865498672b145408a39186605ac626815302aa311462b8929179e22646298bcd185a314262bc79d0f460a2c29a8064989b30cc0b58ac514722edc62b889d189930ce5628a39186605541778149176e0ecc44e8c5b179a30b43ce8c4f909622fa619cac5150228e46228c3302a60534627801705da0ecc62d879d0f4630b428c8bcd0102226462e4c3394722a046228bb7114622745e78bcd1866005c17683b318b610443ce8b730f7a3162619cc6302b205b45db889d179a28e45408c4518660ecc62d8c5f0f45318e5db889d179a228c5e78a39158a05142128c2d0766318642788be989f2b145408a3902a60534623851b185a1e8c5e68899189d317e5628a810a36145c5db8081114631762118bce98b706345628a8114720ab4040880d0ab62f3c628889911462f345db814d1859315e5db889d179a228c5e78c51158a2a0451c816b07ae0f7c5b980650a2214cc2868c57029e005c36b879d0fee316647a8bca98af2edc44e8bcd11462f3c5628a810102203c3ce8c55909622f2629cac5147222644518bcd176e0f7c289806498a32b145408a390f421e7c36a86d7002e05540a78bb71146313e5e78929901e2034040491d925223fe02888ff123931366168bcc98971fa43874c4991f2000a623c6d50a361e82622c6d50dae005a621c0bf1883000c61fc05111f227fc48d4c3d93fe23e261dca0d12dd30be4508bcf029a05540a98ac5150228e461780810d3e193c28a850b002e019417682590faa0ecc61ccbcb186f1044618c8f516e530be4508bcf029a2b1451c8423185e14d4032827f186930be4508bcf084630bc41b814d0c9e1a6c6188c35876630ce42788c09863108c5628a3904aa0a6c03287d70fa62f145e58ba91732180c3a7889711ea0d642298b72985f21844604c2d8f961f240324c2b8a321a7c3274c2990c22312613c2e107a20ed2605c85910aa302a612c4bf0be1308e28a84769843213442488a1114e2f3c5db869f183e156c32b83b111ad307e42488d2983b0d641b0831b1655306e0ff82011833000c03688fd140224a260bc92900d924364868a08982b11ac233879a98270e1409a4c118b26165400b4c0f84161cda606c0f90bed302e10887369813034c2e34c0781a60c7a602c36d1675300e59d8c0186ea2c025ffcb9d0e8e2e825fecbfd1752185c5c14bfd8c0e18245c34bfb97f22cec1b68b1c97f30d841b28b2097ef2fdc5e8874717a92fde3a0874f17b92fd65d5860717892fce5f88b950c0e2e625f8c60f0c062ea25f7c025014605a40ab806f00c9) (q (ReplayFast.packedGroup 6 0x22f445f83e918bd35a62c886570c9e17ec054867902ad359e2fa84e10bf535960c2819108ad317e33c8c5e9ac7156c2a788329ac3200c2b588329abf105c46b4d5d87ce0c726adc4bd0e61356642b85c69aaf21b444b4d5590e6225a66ec62119b9354e3b2873299f305cc2a08cf89aa30b1c2294d4f891a1bfa6a6c2c10489352e3b882449a9307646a3c207048135161048352932f27b44cb4d438ffe1cc26a0c75d112d34fe0fa832e9a7b0a1c0324d3b83ea0d4a69cca0d139926c64fe89b09a6f31942e94d35941a26b2699c8f7146d34c6254870c9a5f0e1c66a4ccf870e333a696c2e107a20c6a497c387058e1142484c06d121224ba695c3c5073d34a64ec8a0d1325349e23284ca9a4b0f5c4604d238f9e01924adc3e71181244e489895a9a4327343724d1f9986325a659c021003e32ca68ec7d31069346e3e688be9a33102c1da4d178fa633e268ac883082e335a689c90d1349344635a870c9a1f1ad43884cef881633ba686c2110e65342e1738421076934263728d0799f62562682c6a31a0720444694d01897e1cc267fc2a9010125fe4bf83cc92cb281c4b24cfd8e96225a67dca07139d33e63ea80649283272c4a04cf78fde1c5267ac2e707ae0ed2679c3e706f61152678c3dd076933be173835099d7008400e8cea99db126c0324ceb8aee16aa674c84719cf258c50689ee99cb1f640324ce3858e115a670c7fd11a9334e4378cd299bf19ec45e4a05940e281266ec5890bed336e2088c2699b3242c4ed4cd785be0dec1a84cd5858e1162669c74d112d33463a08896999f0b1c22d4ccd877a116a4b6c91312d9332e3fe88d299930fa40324cc790de225a4d4c5ab122324444d44cc58dca330e2d58cc193a627b44d34cbf85fe32f64d489cb12d532ee50389a2997331fc4b44cb7870e079c11e4a0b941a282a65ac69b0bf532ce35a86e492f324544bc4cb190e2225a657c4bf194d32b624c84fe933324444cc4cab8f8622fa2a6c4af0ba615343864ca9897e1cda4c7c9fb131d1a5643c857f0d2a12bc2e94ca78b12187c2fb4ca58ffa20ca651c3e708b5328643183e7117d327e16883c505f53276167835d03f60bfc3888963193728344ec4c998a7a019264bc4810dc9325635a86e29927126c2dc832107ca32361f18064991714cc6464c858dfe1bec29f87d100c9320e37f86fb0a7e1272617c55f185d31b6409855f0101316635b87a70f0d30de3fa87a293c728344f14c2f855a0202610c6d3002d1e4e3c98bc9113622845e68bcf1842320c6178c37185e320c6108793179222845e7889b179a229c5db8ac5150228e41f083df00ca3164328865310a6142c64288da98b31e4c5e48c2f190622845e783a511b130be3c98bc9114e2edc645814d158a308444d8bcd147231b461783df00ca0f5c45e8b730fa63162617c7931792229c5db8c8b0c96308444d8bcd185e2312636c7931792229c5db88a1179e2a045628c6d0846320c6394c8b8f262f244508bcf15022b144538bb718da108c6418c731915324612f83ba99171e4c5e4889b179a22845e78a39158a229c5db8c2119062a0463684231915323e3f48bc6991731a446a88bd07c20f7c42980650a6a1952641c7931792226c5e68c2111422f3c64188d115022b144538bb718da0a9c61a83d716e6201462c4c8398421e4c5e488a1179e226c5e688a7176e2b145408c83190a156c3278653109a0e944604c8398421e4c5e488a1179e229c5db8c830ab6193c644c85311ad320e61087931792226c5e688a7176e2b1451c8c8b19060f840328c891092214c3278c8d8a6a22f2644c7931792228446b8bce99071e4c5e488a7176e2b145408c8307660ed41538c8899171e4c5e4889b179a229c5db8ac515020f7c64183b3076a0954644c1530101320e61087931792226c5e688a7176e213c42d88c5185e1942610c793179222845e7889b179a229c5db8ac5150228e433b867900ca0f7c61088551906321446b8c6d0c86321e12a83b6990b10942118080990730841778a8114720bb400b885b10aa1e4c5e488a7176e22845e7869f0a2a195c638c3af11ad30863c98bc911362f344538bb70cee2b1451c867900ca0f7c5408c7107660ed413f825502a6020461088be98e31e4c5e4889b179a229c5db8677158a28e433c806507be19cc4508bcf106e2a0420884250842108c5b98081168a31b46388849110221fc5f988bf06ca1f643ea8bf7112d31f6366885c98eb200c4694c7191422f3c469880318b1314607480e71835313657880bd165530ce4b9892993da277a3c9c79312522f3a3c9cc71179a1e4c619826304ca09745628a811472228c6288bb70a3614642898c4d002e0204032815505de19e463a492998e22f3461987930f2a09745628a3918fa0f8403285331252320642488bc92532b14619879304ba28e46388bcd18fa0f840328533125131f66388bcd18661e4c3cc879504c62b145408c7d19021094040855911a5320661987930f2a31c45e68c7d0f322352638c7931866098c132825d158a2a0451c8899113a2f3c5db851b0a32144c626801701020194638815505de10940bc83b498fb212445f4c75876a06543284c718f2630cc1318265158a2a0451c8899113a2f3c5db851b18da005c62ec1550ca1304620783b4925330cc3c987990f2a098c4948bcd1186) (ReplayFast.packedGroup 6 0xc026d5c1290bfa18840698625157a2b145528ab510e21d4c6cec89711ca375456e40a78bfa36740538daa9bcf15dc2d44dab95b2015c02a86db0fc6024c048808f11da23744748dab15622b7456a845b10620d643fe8cc71599029e36d81091b3a371c6da85fd00ae01540298a1b117e23043ef85b701ba03640088013014e0b946f3885d110621fc5548acd06d233426f3c6d9194a37963b2862c9bc7085c39d4de1842e1cda6ebc05700a616dc3404dad8a3e195a6cecad11b3a1eac56c8dd71b5932d64408cb49b5b2b446ce87ab15b21e940848db500a6286c06e85b7117936761de80b511f22b4435b8d9d154a0dcc1818969121e274c371873d0e821d3c6f08acc9b3b375c6de4d138fde1c32603cd131165243616b8330921724344e848f98bfa23e4485897113b637440e28ad10122023c6038d9d154236b4436887315ba2aa41c08da29b5b1adc048808f011a36b41ac83870702225c5528aa90e7a1d043a782cf047e2b3456a81f5194a0cbc56e83fb080a115c1eb8aac9b5b0244047808d047609140fa873d112e116c1f38aa506c237545548add04222b346d2c7ef0e1d3676048808f03a21d5455283e71b3a0f9c048808f10e62aa46abc37b08b5301e0e28ad10d6e1b6c048808f00ae015456c87e31aae2a840e88c07154a21b44398add1552105c1bd84589aaf02440468d5710de21cc5668aa904220e0411d4d579b5a024c048808d112e0d64474823b048a2b540fa876710622b343f3870e980f02440478755112e0d641b388dd1b49268e3aa891a91f317f46f48871180e2a843aa88f912370d6444b48fb8b02312247cc8f91bd221c42e68c0715421d540e88aa5038a36d42fe88fb011e02340378a5501a60c7c09682e505be041a47ccde9180e2a843aa81d1154a07240e789f1139e268c5688db515721eb447c8ac491f72a741bc889691f31adc55c85771aae21c42e681c50bfa18a447c85a9016a0c7c1c48dec91f31adc2bb8d570bfa294c50b80830cd619b456c8051123623ec47c8de31bce0c6c23f83dd00062ab416e8de49bc704a41bf83211bc62aa26f4cac5180e2a843aa81d1157a37a455285fd06b2225c47b88731be137ce0fd87109be32ac41bd8aa89bd336f46038aa10eaa07240e789cf134617f45688a53142e020c6f48a9d0c46188455a8ab9158a12043d68df1016a16b42d5866d0af615f46204df1811e023409680f915520d9c6aa4de9980e2a840e88aa5038a36d46f48ac51bde36d419185b7118137be1f38ded91ee2ac26f4c10903a22a940e28dd71bd137ae17182e5002d1eb635b87ad09061b826f4c05314360c6c19182e501b124f64b78a0d1279379e35b85771aae16ac05a831e9bcb22a44234d5785be355c43e8aa89bc70f745568ddd91520b5c4234d57859a0b8442388a91559301e6038acd139e2b446ab8ddd1bbe378656a8ca51b8d377e35b87a70e9e1b826eec6b70e7a1d9c37087a715a9355e6038acd038a1b7c6ab4ddb8006255447eca0111f9247648e806c9aaf17f4048808d1b922b543b38245194a0d646ab8adc980f301c6e54dd3859e0cc2603c70515a236d42fe8093012201cc0388741180e1e943d5883115b2206c45f8dd3198e37545528dd787ce37426eac091011e0db41b08db11561374e3a085fd1ba5369e05d82fc980f1c144e781c515a21adc6da8091011e02343708dd5156a120455c8dd706b208ec6038da7154a0db45588459158a105c6ecc8e515b9369e1ac8091011e0b7c18f831b01a62a741bb8ab108b20f9c20b8da715b1301e1ac807114aa2aa4110836106d206ec5528c071539375e2fe8cc69bab17f4048808d0ee209146e9c359198d36d66da8dd19b862ac2668c86f19a1373e4738adc994b024c0488ca49b8723dc5624db59b7a217c5648863154a17f4049809100e601c46e188b71b5a36d456e886d112e0dc455088e315aa20d441887671035373648d80509b6b21246e68db511a937366e68db5882e36d41b08aa89b9b0244047845906b2225c4378acd0ffa372e56a8dc991e62b126d6c09301221cf43a78dac9b8736f442f8ac90122023c6e1845b06b217f46da8dc795ba37164728ac49b6b024c0488417155221cc44b873d0e821d3c6da4da1914222a46d08adc9b87024404784569b8315dc6dfc0bd0b5136f656c8dbb91d62b126dcc76906f22a826dbc75309021b826dacad5194a2b32624c8fb189136ce25485d29b63368c5544daf88b62ac26d6c83515a936ae39e8091159235dc6d4c74f15a9369e46e8adc9b4b2aa456e8da3882e11626d0c4111559367e1b888969b3b225c1ac845a9b3712046ccc6e11b2f33042d3447390ba11cc6c1864511793656125824f0c6e18d409d813f0a0e140c6204d9399721b8a1b7c83d017a07441b782fe87eb119c29884a287e70fd402f83f29b2306c419f831e9b1f162c3284cdf90c2333466487d319bd333643088c1117e19f468b430185fe0c041ac8ccc9b1b02ac0804d8b87023626108824299930fac6644d878a7614dc37c4d8587020d3a6c1cc8b0a39360646988d7083630ba6a1c4c71a8535fe29e849c9afb005426287310e6e200410d4d7b8a7a128a6bcc801106535de02a805701261f8c41a4d6f9ad61f5c3ec8d6e9aeb290451e8d738d8e1bfa6b8cd6b0faa1f4c6b7cc5f00ca35b61f588c09ad7))) (q (ReplayFast.packedGroup 6 0x15fc45580df0bfa294c048808f010601bc52a8a171552041416b887d023e17544d789b5140e272c4bd89bb12ea23cc56a8df515a23654716839d06620ef41b28dae9c5b024404783fb07fa11645584e2b8bfa0c24048808f00de295471588d710aa21ac441887f11022aa45668105020e189408f80a9156a1164678874b17f2225a715c4111bd927264e589c8984b16246124e29802605546d64e27910217d2712c0df0bb138762bf8df88c33108446a43099b7a1864184807300de19cc3534c3d800630f44a346198c322b7470e8c769c470b841da4e21811e02341ac836106d22a9454e862101a604da70fc40b15593876184807300de19cc35446198c32372a6d1c091011e368a70dc7e91c331af43864dcf859e0bea6dcc3fb11a936762538d9c93b302d44ec4d39819a0c824efc08f011a0d641b2837715522a7407c862102690e3e1c780d30729186602980570d361a14562861913be22ec048808f10e623dc5548ab1082e115a4efc093012220c43fe886f1599186656286191bd9276623c85c692df382442e491583a2325230cc0570d36014c3428df515a20c245628881012602440478db91c2a20c446a873d0f4a22ec3e683fb082e104422d8aa9155a0d6430c8acd0eca2762487cd3912dd186616b8ac90d6e0d6430c8ac90e0a1cf4049808d15421ddc0fd861f065e25bc4b98915121e27344ef8dcf0dc136e634d805300ae1a146fa8ad1158a0c240498091011e1f9c46887fd08b2115c5668359077a22ec1eb83e70d7a20d45568aa50e7a0b4430c89d30ed6276655a8617112d186639e83590ee20e3455a8a9d0c32225a4e9cac90e7a2b34049808d15421ddc0e8861f05f6258c4b48915121e27644e9870d1b721b92184c05700a60c246e3869b0d01385e0e886e49c2b024c04888329c2702f417f4e1183f61c3a707c1fb19b3211c3878cd913e1383650889dd93fa2772700c1d105f632e464b4dfd908e27bc48a8963139a0bfc2d286e49bf71ef440d4df781f20e0c09a4db58c2a225a651c091011e0d641b28ca3156126b607c8134861301cc03786ab00ae014c3438ab9157a2b144d685ff1b6a0c2444188cf0c522aa46fb8091011e37ec22c8ab106ca38026fdc359071238045584df7955217fc6fe8aa49b6b2b144d68db51bea11ce4798ad4861301bc55c8abd158a17fc4d68a5508e618a44388df705be0b940838309112e23dc6fd8ab086130b7c5548091011e02341ac8365025a2ac4184845a9bef17fc5528df71c0b0d646ea4dfd86c237de47b8df7156130864da89cb12e911ce6fe885d00de01cc353864315722af456285ff135a1a24048808f14aa286c6e88c2108e61b2c36680170c52381422d83e7154a37546fb4e058252047c05944738cb21a2455c8abd158a17fc5668ac91c0e2ad470289ad0122023c3148e0d1bea1dd41c6845908b6234420888bb08e538365648abd011e02340538e091c1a04b41ac8df69c1b0244047806f14aa047c6d181069c13004400986d8984321743598ab9157a2b142ff857718d61b1c6108ad11592029c05980df1c121c5c46a8417082221c45548aad0baa3774705c9af140e27c2704cac915722af456285ff00ae01546528ad50fbe22fc1f38aa50c5221c43a7811f1baa225a703c8790aee12a424085d318ca169a702c093011a3814238846b09f13816049808d00e6295402b8a1b09a2128c27c4c2194aa286c3688c209c03239c4768add15b221c40498091112e1cf447a8ad51bff20cc41a87fd0f9a2b343a08ac89bf71cf40498091011e0f9c22d8457070e234455088331bf531de46e8ad8935b2ae455e860318ee1a2432c807300de015c0298ac50d561a1c47b8ab1135a2a746fb8db18122023c1ac83691b6137de43880930122023c44b873d11e62b54419883511a222ec22b49ad8c0621c42bb8093011e023409a812f071a0d6405a8aa11bce268448a89ad0ba6225c253873d0eba37da69bcd371bcd373e3888db988f2129c27b4c7781be2ae455e85770d1219640498091011e02346dc8aa510e2180c2ea8c77135a02d405e8915153a268409b85a706b211e444b873d09fe2ad43ae87590e962a8456a8acd071a20cc55887fd1b9d36e66ff80df157a15dc049808f011a01bc52a88710c0617544d689151342169c23c8db9020a04dc1ac838b1c0936e623c8abd0c0621c470082e5002603c454e8e071b722ad42408ac910ce0c7c0f38aa106f235026dccabd10e2024c046807314aa13fc27b873d09a236e444b4e07812602341ac837d1c0b225c550873d0eba380e27f8ab49c03023c046806f14aa040c083837f026d37fe06f8abd016a180c63bc57710e231da6fec05700a618fc3404dfb8eb62b526fcc87101ca17526fbc4fd1569339e67382fc88e722f4039807100aa37dc13381bf038211cc3cd4df780e6015c3cf879d0c8211d428e4df5812602443fb87bd106137c624085a69bd315dc2d34dab836e21726cec7e70e19339e69a8962860319cc32740a7958a2b446da88f9014e2a746d58ab9016a36ec56c81290d6e17f41808abd0c462ad43a98481192e274c48789a70b5a16ac32c883b1b3a2a9447b88c107ce2ac2180cad111f2029c54e8dab157202d46dd8ad902521adc048808f10e215dc47288f715ba2ac422d845908220f9c20b8aad154a2aa41688ddd19ce) (q (ReplayFast.packedGroup 6 0x2ffc6298ba511ba2e8c1eb8d1b90be346a629cd230e7a29d455c8a2f11aa2e646298edf91d60f5c5d149ed9a461d045cd49e993da27a276ec22f09f13b6e2468d729db3010c09b4c5388a60e3474e885908a60e3422b8e8d1d3a0edc42782ed054e314c3c88ec498a71be437d8c53092e07940324d43910a350a680c74b1a45315e4428d0098a71be437d848d03b6314c62b801692cf27f44b34ed7910a21724f2ca0713c93b560b384549da721fc46a4ed18f8a1e6c29886f89d9f060c1da4ecd831e0ed2765c57f172933e645f8cf911813b263df87c100c93b1e12e83b2924f218c45f406d924e01b2762c27f04d138662548e18924701444e189229d8715fc2e94ec18cba2e5a75fc82d0a7620ca75dc18908b13ade4728b989a47348c59f8eb706b20e3475d8aea9d7b217c6b748fd91fa000a74ece9d08ad3aee4398b990c36225a75cc2630765261e50089869d6f3ab4757c2c71d5e2e8275ac3d7117d3ace1b088969d630da444b4eaf91e62e62756c45307ae3aae5d188eb17313aa60d981f09d4f010c0964ea5837606e41d94ea390b21b24366826907653a860e281f504793a7e13d83b28e0721ec0ff86c10e1d1bf637e884b0e053a7674683b49d3709941d945f390a617ca74cc8eb17453a5e0e282fa9d2b123437c4e9383ce219c6964e91896e17c2747c69b11b53a1e2c8885c9a470e0474388831a462e92746c18302ce0692745c51708ed3a1e1c082e7069e08346778a7515723a1c5d288d511ae15840c980809d1315fc5cb4e878702348e47188dd17422e8c16383d708a5315e0a483b492df125c37c47dd87760ecc0b58c568fa31f4469147db8fb6018c3ee40b1816225ba4c5c9ff13153a16108834e9d0721c44398b409d03085c1ab442f80c2017c3ef442d8c9e0a2c0b58c8b00c90d56217807b08590d361aa8855069934364438d0c9bc31b4c4438de09cff107c6174e7d854e09a273dc67d0cf6019273cc06100c60fc273bc5ff1bd139d618f831b02ea0362739c41501ea0d42641cc831ce300a437f4e6f8a7615ba6cdc6b51b350d8e1b182d707fa0cba6ccc5790c1a36624f8c9f1108d39b60ed86fa9c9721ec0fd8e4b0e1933fe01b8cfe9cd72014734c42311a9399e15e8e65900a20ca731c0250052171a6f8c60d0af237c2730c42911ad397e16882cf167139762148e5b8d4a235a72ac1d11caa245272cc1910bf5395e00980151c81382e35a86b717b5377643e8ddd1c1637e2493c9ff124d395665c82fa9ca7119c28f4e51804a05d468b4dd9908e382c2e94c77804a00a42e4493b925a2b641848acd12762b7443f88e911a61ff456a493b98ee24b61848ac51bb22b3447288f315ba274c56a40eb80da03ac49689eb127537665628ded010619cc72185cd158a2fcc6ec8ac90e82328c6634da385a20bea651c3591946368c5544e4f8b4e33043724e4d88420d5a6fdc8791bf5392e619832e9c931cfc3704deb943629546f549a593fa2692723c2e710b927464fe89d09c2f1ad43a28e16984b187c6124c4580e2015450d8a5518893916066831c9c872af46e48dc692ef26144bb4dc99b922b5404183091b7a19cc52989d3158a2ae4566860f1bda220446b84171552328c6634e3f802602a46d64cad8e821d2c5648ab50c3e32b271ec8eb15b131160e08c4504d138ee05781569c2b1b1c701c2df10ce21726f7c38d08a1020e02980570d022b140418472984b22146124083958a0c240418dd913a71ff44e7c87f11a5020e5628def1592020c5608acd0e821ad443789d31c2a1f9c4e78abd0afe1a2c30389df156a12a46fdc5d30e1a375649489b293bf024c0468a5500e613f427f848b09a1273e4e98e150fce2b344378def15921ad43a08ac501060c240498091011a16246ea888113be38dc41a84a70f4a1c344ed8a07139e1b8466384790c2e380a6eac9d31bf638ea4e9cacd1bde2b243a08e3b158a274c6ea8abd110237626eac86f0c0e239456e88831552328c44b49d3959a21bc6f78ac90d6a1d0471d8ac510c2020c1848a5500e638f44728add11ae234c3f38821117e0ef447b8ab107ce105c2088aa5155237541678e3f157a16244e98e350ee2132c009801508e23906178885c9c7f181c44b4e3d958a239456e8e3b158a218418488d711a6208445f84411bd937ee049809100e201cc70a8dfb106938ee02980570d0937be02980571bde1a12656c73d0e9632b271cc6c910b932b655a8093011a32b26f7cdef1b9538de44085f09bdf1f3404980911bde1d7c41a4def8f9a024c0488acd106a2b1439e876b0eda2ad4550886f0c2e37bc6cf8aa49c6b16242f84def8f9a217c6f788be9c671b1c0f387630dfd38c644088d29c5f1e9c7104e2d98420cc2715c011002a166a710c6b70dc537fe1988c51065d328e1ac8dd519462a92495c92b00d9375e25485d69b5f1cf444b411f8ebe1be2041c5fd1582023c046805300ae2b1434086851bae020c6d7812d0c4218941ac8abd156a21c44728add023e225a6d7ca9d158a17f41848dc515ba23dc4798ab115aa36c4529889710d621cc6af8aa894a7024c048873d1bfd020e6ec85fd061219647158aad0106187c2f28ab513be047c47b8ab11abe285e6aa8aa893bf38844ef8aa91abe2ac208fc73d0e961d645668ca515a9020e04188831abe37b2041cabd0d16) (ReplayFast.packedGroup 6 0xdaa79ec2d7065d3cee12b879e9e731a8c352800e9e6f154c2ae84fc9e6b3c4423885f69e6709943ee4f318fd21e1a797c8ed140d3cb643480d507ca0c72795cf2b16020de45714f2b86d20d9c56f4f2996961eac5a34f2797b21d5458d4f2583120692791c7d100ca126c3804f21854e0aac0e14f1f842a1cea78ecec90f353c6e03f85591e331e8c53682669e2f1d943984f15913e226c5b14f138aba156423b4c7780ba01643428c769e2300e401a85f68a4715642914f0f913a226c5de4da58d7a21d46d24f0d979219745de4f0b8fd21e12784c18f02ad029e0538ac89e0f382c3d586e08f531ea45f187ab17a939c60138e709e0b009c012831e9e071b5c780c2e310b93bfe03c80750d553bf644f889916d13bee2c686d510b93be60c981029def3bdc30b861d15e13bde5c3861b15d13bd624a84f69de7122c27b4ef18326041a777c6d10e61323e6478bc89d530c7419182e303d9012604680488f531ea43d98bd29d03001400382f099eb33d45d4860b15e139562e381770b81381e172858f10b929e6184867114f135f644e889f16b533de13c879c99eb181c30d8aec992727f43038a2c950b119c2478a8494eb21a400882e514e92a665958607164d2a561788035006e0d32548c06102ad2a36013802506452a2601c80370e7517462e88332950b1e6c53687e495031c04534c1b314d129f60e88c9e94f3190433a8a6d00c929d60668a71863e0c7414381ec86d70b441b581d105f529b63cd827f0f4529a613d81ea94cb073c64a4a6190d2324a52ec7451ca929563688d7c949b18047034a3590ea33da00bca49002d28b65188a54941b28bc5064a079456281a500ca25140127fe52689fe93fb28e44fe49fb94a227ea4fcca4513f127de51689f693eb288c4fa49f3943a27ca4f8ca4113e127be51e89ee93d7287c4f549cb944e272a4e1ca35138529664438e809437102c67a4081943602024c1ca1b130500ce0118032942b009c754404980460122022c0230089011e0118046807f021401f4041810a010201fc02b007d0106015804081032854040400f801e0202006c00d0101002e0058080802f2a4400b4a5594f2005a506ca75002d281e53680169403299400b49ff952a005a4feca81002d27ee54c801693f32a3400b49f794e2005a4faca61002d27ce52c801693e32a2400b49ef950a005a4f5ca5d002d272e5348016938729f400b498394aa005a03bc077002d01d603a8016807300e400b4037806e005a019c033002d01e603c8016806b00d400b405193060142001c9830005254e4c18952920b270c482490793d6241a481c9eb120525864f58960923327ac48c490193f6240249ac9fb1269245e4fd891692bb28044ae493993fe24e24a6c9fd129924964fe89249377281c4f841af940e06ba04fca07013d26e650389ba92f7281c4bd494b941a252a4c2ca0d137124864c28920928726144a149bf939626fa4dac9cb1369211e4fc8846929f27dc423494d93e6211a4a5c9ef108d24c64fa8846835f252c0d74925929a06ba490c94f035d027e498809e80a32494028491f923e0142483c92100a1000e4838002920b241400149039206000a480c901000537fe43d8dfe9b2b22a46ca4c9d90f63272649c029192538063ab8e009b371d0c6cd4d7d801e35f22a6c8790a9931460168c50983700bc60d4cf9811e33e2058c0af016138fe2cc8e3e9b6b0dcc6da4e298b3238a26c0c0391b013b463648ed09b230ba46c84d77812235da67bc6bd19ed256e431895a9dd721fc6704e7f807239fa740c2e91d013a164438eea9ce7221c7424e15870639ca678c2e119e132c64438e14922b1d1448a4c6d8c0632c261bc03918d903b601680ec8567022415945678d9e30da0cdc0870335030e00e80c283ab007c0ea4203805e080a102c02f040912c601884b0896700c425944878042121a242c021090900fe00d803e8117022c2b3404180360102060c01d01813aa613d8ea89d270e1c7494e6f812639ba719c8671c65349e01c8d269aff00a46bf4d5f9106357a6bdc0291af5363601a8d8c995f221465744d180721342264c0390991133601c84cc899f00e426744cb8072132a250c0290941012601980488ae7024c2b9456f812615ba2b8c0930ae1035e01280d681b3009406c40db804a036a165c09105950b2604882c88353023c0d4404580660112023c033008d069604781a4985f00e46174101806a0402081c0350205041601a8104843f00dc10f421b806e086a083c035020d1276014849c81bb009406e41f3804e07ca0d3c08f034d088601b8220843b00dc10e44a38052128a24fc029093d129601484a483e3009c0f841ed804e07b20f7c02703dd07ae01381ea9d1b023c7464e538a62394a1fac02907e93bb63058df89dd70b9c74243f980c60fe2774c04302693b9e28c864e9dcb14643d04ee38ad213da770c3d719f2116a76fc4c70e7527b64f6841117fd3abe3de88be9d5b068c22d4e9d8ac2154c4194d23905a155441a4d018a321b3c404879a98a714642b149ed9d5e27b4629887f17fd314e4f68d23157228bc6808b9b18a62e043ac8ba119c22e9446e8ba307ae217c67c845698a72ffc6808c53173534064f68d230e9e2e846708bff9d6e2e924f6c9ed10aa3ab41c68ab917323b7c74e49ed973a34045c08d2313da)))) (q (q (ReplayFast.packedGroup 6 0xd9425384cb09ca39c41208a3d13d61d047255061a0ee0024003800505be2894439884f151a0ef41708a2710aa0b3442d8a1914260094011801900ba28c483088d711a61ff440288030fee27c40408a450a3e05f420d8187032206344548657145604b44e1836513e615fc072860b066225c44ba897b136a0e741cf85d7049e093409f8c18a0c328c483b82df144a213c546885500b2009401180050d123bc483c907f143a04b4830844511aa42064028803010141fe0048007000a21cc166885b109e00a401280e506d20cc44ba89b51dda40842bf8a0d13861724339907d93fe41ee4758a38a0f31a245188009000e001443982cd004a008c35081891926270c096857f13e637e407283691c5941de16f8a2505c2289c0048007000a2154012802307f6101452888d511ae1ff440288030fee1a244f88081148a1a94350818903261af45188c93138604b42bf8ddd13e51ae635c86bb1891405e2408c9705fe210480b507591aa1a94351841901013f1e7e382fe99cf15dc30280bd19ce37e2839c87d18f541c609b8133030a069a837c7bd0f353fde27d8ff709fd41b63f38dfaa0d7120c23f8c40a0d317fc2bb8df918ca36fa833c8091e3141962ac8654a0c7001c00283e707ae0bc2830c189034d36ce43c8db29c43074c710505f8f8e1f14032505d80c2017c3f1505b90f2175c6eacdd50e2134a669484d8a0b311bc2a884d0983312b42578c18a0af0fb41f78064993322fc45e83ed07de326269ec8bf117a1bec0bc8d3ca0a70f7c1f09052a0ab25dc42350539cf6019429f88bca0a31194268504f82da0ee2826c3b504fa0eea825c5c717493b1671183b9054a3b12824c86703ce1bea823c37f19e9411621083b2a087213c75a50418f2622ac5ae5015a02a1b8281fc89f207b1e4c5ae503b958a003400589fc987f072c61f4cbd878a198c17e8cbd0b5140e61c48d2ca06f2204351881111b540d60c58100a06702dc16a82fc99db17142e3817919d932367968c8ca0631dbc817c04309f5312e35e8c4a9e33216478c502d801a003c01a502b8fea1cca093c49910ca3f142e5885310b6049c0898350a053126c08f5027858a115a812c5790c6d408e1628830a043180c7ca501f8e9e2c4280ec2830595406e488894ea0330a2c1f84e2f89be119424f47518ea207447175017997a16aa80acc7f126133963eb8ce4a02712046ef50118532074456342b3909221342f84291806200b42eb422b845608a414882b2a01f1af44dd4fe38d8e3f8a7f3c2e91fcd403624c88650df107de36081f70e1d402e23390098a62127a48bc917123d03b62c4861f0b81025e04b80eca00f18842e2500590c2162c33985c4a00714c432a50018932171a7ffc5810ba53ff6099813502de069a7fdc5770ba53fe617582e9140d3fde2a885709feb012409b4feb9fd6193a7f9c7bb0df13fc63808a690f413fbe2cc82eb10b93fb63af86c70f9a1bea32fc65f027618da7f5c18f0ca93fa610c873a9fcf084c1a74fe582d2028c06b4fe38ec2315a7f0c85f0f8623127efc1c705fd369e3e1870088130b441e18da6880f10242038c169fbb06243554a658f7229927edc52f0add2a96552800b001e00344fa4fd98c0e2ed2760c66b1d813f5e24c8d729fab05cc09b4fd387063f4607c888906a13f3e35a87450dc93f3600689ea9f97144c2b74fc989321bf27e3c96b128204327e2c865093217027e1c1c71881026e2c1809b0ba915f62be80b90b513f0649489309f0b218433988bd1182162c7c2842c9f7f1adc5984fbd918222fc3ec8c5e9f771d9462b4fb98d223e527dbc7ef17913ed63b5882c9f6715ec2be88fc9f6311e437f4faf8372099a7d6cf99185a35aa7d5c57717693ea64a589cd0dc53e9e17482eb13f53e9644380f91f3d3e8e17c8c969f4322242c88f9d042e17ec34c8f8c9f3f188c25f85f69f3b085c2638f8c85330214044822a85270a4c14c82249ef322247bc4f9b8d6e2eba7ccc6791ad93e5e36b825b0f393e562bb85d49f270b441e18f91817e0bf27c7c18908ad3e36007800b006d3e2e363875f0df53e161f58cc9191614fc32a8f850b9110b646088bd085a19427c4cc2d117d3e1e2ac8e529f0b028c7844cab90be32aa7c1c3711ed30b447b445a385fe21042d186e4997f02f465f8dbe987b30f40cd4dbf8c2236fa7c0c58712013d5e4308f56981b22246064f7f95962a1c48e4f7d8eba2e224ecccfb12ca1b944ec82fe9ef702d42e34f7981f217d27bbc6c31eeb16144dd4f738c4217027b8c6ff0df20a240f54f6f8f9a20aa7b6cd870add3dae07c83509ed30f040e682fa9ecf21943e18f671cf622f26d2c1fb1b493d9e3ec88650d9222fc143827d0e021e743d084930ab6360a7b2c01d003e0bfa7b1c97d137a36541ce4f6190be1b243e188bd117e1be429e81790d013d7e2548dfa9ebb163424984769eb721641a84f59827e31027abcf4f0cfa19ec6168cc9117d3d565e28bab0d162ee2560cac1001e002c00689c29ea7121c00189889ea325dc1974f4f917a23041f58c2c9e9b0ba410e4f4b991611dc29f853d11793d1e35d86b90d6a00c42d38de7090202e47a34f49806215247a3c4b3000626427a2cb290d162c9a7a1c57f0ba93d067a0837506da2bfa7a0cb0506e22c8279fcf3f06ce0dc458e4f3f95fe0d84580436b877e) (q (ReplayFast.packedGroup 6 0x2f480b4a41947241dc0028009000e28b483f8a49147200644728a511abe1a948408a40a10b1b3c405805ca0fb201c46a507b8316040a83ac86110b9405e3ab84811986166a7e1c57f0d16174a7dcc4cb0bf53e461fd88d69ea303fc1ab40818032016420b8d5f0102064c1a840818032016420b8d5f069e235415580809e0b099c3ce4ef18afe3bc22cdc1d10b36210c64b4ef18d2e175272dc57f0d161752040c561010138b643b8fb89b5f15dc2eb4da78c9e15843cd4d75870603e46774cbd90923382522c2a9043928f620b88d494631b246d34a2f87ba0c82515c89b201d289e3028df8944b15e433185a894471d9c3994019803228aa50cc84703f63d42509c8f5002d270e1318423077507360e68fc2878f0f1c7c8498f914e1af44a749818d163bb249ec1d11b260bfa36fc10d127a0cca2cdc1d10eae405a284c5570e75141e4a78847122225b42d582ff0dbe225a224c58b0b910f361e68337920e260200cc0191519008e4718016803300640114027863e1104190402588c21422011c005000e002483e4019944a00647828009000e0014431836113e900665128027066e2904518887d0d1228645098009000e0064002802310962124431885f10c223544fa8a3d145e0fec208841908360b3c6d78603144e02042a2869f1e36270c51c8a451156196c35b894d1376253c6ec89bd1ec625c4488865f0c6a0f0419788971bd2141c293891f0e161d4c4c784b2804728940138337148228c443e80051de21a240048007211e27d41678a230aea214c46a83fb0832106c040869f0b36324c01189f301ca38b46fc4023804a008c65e88c10b5e04cc224812e997b00940118445088204b2520c88120e9288e5128873066e009c52083fb14462352520c007000a002484789f510e60b3c3448059197a217446a86b30822106420d8a2701021a8c2ae869f1462270c64988ab0afe211c6ec8977065e225c0fa873d0e161ce45204337804e289460f8a1d11a638c44358a311e0a0cda65ec86b144722045188337a0f60cda50fc5791979287642988d2805303a42ea4027804e288c0048007000a28e450e8863005128760048007000a423c014c8eb13fd009e0048007000a421420d8027145a220472d40278012001c0028a25210a01ec0118027143a426439e802914921ff44f882210e9a287c163823e80531cf401480270e9e1d1c6ba507b8012001c002885110fe41ec4f85099800e002400285cd192635561b08d54a12f1a843274337912e00a40128009000e00142fe8603066d41ee01480270e7a1d0437f8a3c943b21242e68009000e00141b08873083600940119097143a068446b8193192604b41c689eb20f627fc42f8e811479425e305836110e6002400380051472225c47988eb149227fc3fe885f13e21d0451e4cbd817a32f284ac41b11ad423644088d6a10b42344028009000a001c8424daf8012001c00285790aee36ba844d089002d424e208909187ae0eca847c059004a009c1f383209e0b01641ac83611e0a288a846c0810012001c00288032109422e1e883b2a11323a44ff4059800e00240028059210b005c83fc8f31471383e3f486bd1c1d14ae15082ca8a5314a42958de8a0c7188c2fa4fb383963eca725c38d1e490e9e1d382669b5f28b434d89c298ef23a400b49a3841a104c1a643378b8e283202ec2630f39016e47689fe80b328ac02d83590012001c002885510b6213c42c8029004a009c725908914a2016450685c900ba1ff4402880313e2020420d88d703121a8463b833711761c046688a3c866f213c22b8825117d017642a8009000e001446988d50d1206541fd833700ba10645128389010227cc351907f146101668448a5120c6392c02d8359109e2164014802700b228f46d786fe80b30024003800500b227ac8448a5120c6392c4d1805a9d031d5444b4059a112294402d835910aa0b3402c8009000e00141c38381071a0b1c4fa805d144a0bc44f988d511ae39ac40186891e4a020422b86a5077a339c5184e718eaa420a725c85b109e00a401285fd0b8e392c5174e638fea3eea02dc05b151b4224528405b951a016c02e8a2a80b7213c012885b000a0024003805b141a398c2fe8a8d13ea215401188d511ae1ff44028803147227c4040886f0312064c09689f306e623dc7388a0680b72a3442a8a2b2112294402d805d11aa235c4028803104a3aec040405d8822105c740405b9456422452890630b3a017402d50638012001c002885510e621bc5008a4119c3105c670405d90aa213c02c805d117e22f48319085082e357c46a88050d021a84040405ba11229447258a2b000e00140048a8d13ea016c02c8e7106e20d8450f8a01058e0b9c20b83f708a539c67388896a113239451c508386e2074435b86e3139a275c4a5896d05fe168444b4e71909e216401180270e7a39c451e87552105421e0ca818f076d421602c805d18ea1a7c3404a2b945623dc51c5061832204b2725c60f14712a367258a5120c2392c5288009000e00144278a8d07ce23744ff5083943e41e61638244a0c3239c5154e4b90aa418472586a30d4a28e4040880511aa106483bc8f71455392e830907705be28940048007000a2154166885b109e2164011802711ae234c3f387fd100a200c3fb89f104420204522841b03221af451585f50bf6) (ReplayFast.packedGroup 6 0x2b746fa86db125a2b1402a807100de01cc3828ad50bfa183c303861715722af455a88611102162404688c1014e21742e289d7077a0b346f580b512da2a9470282fc95ab371456e8ac5198e328c6f649df9aee2b5247cc7f708222352046cdc515ba1b6c4968861117a1e946fa8acd011a23e43a08c94811b2fbc36d892d10c222f43d28acd0d6a024c04684ff13be11e465686e097df1b6c4968dc515ba37d443080a7117a1e9456686b501260234039873d192a1b8447c847917de13da6bbcdc515ba1b6c049809110661fdc6bb40a78b1a122c0535109859e0cca053c5c1014e1722883c4171b09354e43f87fd1aa5441600980d6a207040c52251018d6a1c3a716c5ff1c5943fe0d881eca1fb091412190fb836207c287cc46d099543de3de88bc9c8f22247234a8589262a127a6c3511e9a0d3287ac943021943ce0dc83baa1e310841a850ef870239ca62ec59918b943b60f083209ebf03641904e3f8a36193a6e4c2670f4536ee234885c9b63217c45e4d93863e028473a4c4588e213425f7c0ed09a12b660aa83b8955b1eac3714a9d90b221441c0835094a7031c31549838c123d7a49dc46b094516860aa8654861334d46d9408f88d6127a041c35d14b9015e235909e80ab371c6e58dbb15b2215c42580930122023c046805500e6015c6fa893b159a168436586cd0f9a147c4c188bd106a372418480830ed638a43398e3f0cae2b145fe8ab50c4e2fbc47b812f156236c454e45a19ba236ec56c884b125a22f43d288c1077a37d449d8e09188a2b245668ad114a6216442b86b301260234038806f00e6328c4ad9093154a2ab445482d114ba2a842d086e10dc611e447c85c1157236dc55a877109fd1686437885710961acc4e689d7129625b417e82fb198e02d447c85a10b8a2ae249dcdbb15b2294c6fa885910961acc049809100e201bc02a80730e0a1b1c3698ca50ffa2b2449d82690ece20c44608aa10f4a0ef46e18ab11946256c8498aa5155a07446c98da298f726ec4b88c7a9b6336c4875c86f19f9387e16782d11c3e2aa27efc2d31fbd43a609b81350142041a39cc8510e71439e443885ca1cb21a406985c4a0a313f482884fea1c7102c8718169184d438e1bd831d10ce017c205837b063a0c64424834f07660ed40dc816703da08b422850e1858e20b2191c7630645437e1f58c2ca1bb0f7417083b2a0fb21fc83e45d190fa21142e85009982a4022522c353148a0d4286dc1771afe436600980d8a1af09943d050cf863e0c6c0ba90cea1ab0b8418d90d387b20f6c03250d190ce0b8c366831f06361bec37f81750a7e433e1458064a19b0bb41778a00a19721443ce4dc190aa0ed41dd817904fa0192302c6051b81148e23a8522a1931b343804f818a8205e403245858b0a3e02863c3df117d431646088bd07c2345a861c613112d430661683ef118142fe3b390bd841e1cca85dc4b90e6d42e668290b7216a1a9484a50b79026106446a50b595520034005800f140142ce1638834a16342c45be88e717d942c646e88ed16fd42be17286cf10aa0b8c54482df05c23c6429a846708da1cc439d821b1c660c8e3b387e486330c8c4278318a15b034c434831ca0cb162c8328d8ea15702b477c50a9953a0034007800b13e5416627f905909f5429e0ba80d6a14b13bc6bf405380aa014c20b842107e136a65298da89fff117c7ff4c998d9e201c3984005800a3262829c00520a532360028c8ca0af001482b502d800a40b2672c00519c9417e002905e9f1300147c44f57800a3d5a69ec0051a7933b60028cec885b00142164fbd800a3ef27d6c0051f5935ae0028d6a9f3b00147ce4f8d800a3e327d0c0051f413e160028f849e4700147914f4f800a3d3a7b3c0051ecd3cce0028f3280ef001403b4eff800a3bfa78ec0051e3929e60028a7880eb001403a4035800a00d254ac005152901e60028078806f001401b4f11800a3c4201cc00500712a260028a889e6b001479a4cf9800a33e2770c0051dc139ee0028e7a8fa300143e847dd800a1f7275ec0051d793b260028ec89ceb001473a4ccd800a333268bc0051a2d337e0028cde9adf00146b74cc9800a33226b8c0051ae1317e0028c5e990b00146424065800a0192616c0051859318e0028c62a14721c444b88f314a62b52850c17902da0eda84fc53f093d427631280d6a13723cc00b507fa0fe0a4a84cc625025d423e298851c874f09f41d3508182d6055a83fc0051306337c503907791ee27f2742c26d05193a0646885fa99c309ec1334023804627ea4f5c9eb052530fe43183e702e62302528c16f08ad27ae528837b140221cc1c489f3070e27ac1ac886307ce27f430d88bf0f9a3a044f74a8d82e60692528c86313060f9c52882c7058a22fc00288631a2e1f34754817711812946002886307ce33e422d4a498d9e221c39d4a418d9e21fc39d4293802e23cc4fe41f9890611fc61f41cf83f20a4c38741c9839e07246204a398702102c74240818e9e225a02cc005006e00d416682cf05a228044e588831c99006620b800987020d32003c0e50215001654680190012001c002888300b228e483f88f71492338450340598032220c52085cd00b200240038005147241fc47b80811492281c1c183811abe105c77c88d506ae201410e40818012001c00288f711ca281c0408a50a02f))) (q (ReplayFast.packedGroup 6 0x14c82b87cd12dd3cd6029888706a61cdc79a87329d9b156c4bfc5910cae01cc327816d21f1152e47488eb179510e647488ed16f509c60508100839f108c1d982a711b505fe0ca8ecc80db0d740fd887b0e8a1ad40e886e5139a275c64d8c3b122625b48808711065e0ccc0e7822505f60bfc2a5817f04e210e40b1806d12fd459e42a88590e6e3bbc8b2c2ab0435458e00980110946018c0f851618ce219528afd15f17da22745e1515f9132228c5e0515d97d222645f5515b97e6225a8acc7a10f360a9c13349cb80a60034005800f1395454e3cd91530f3d455e42888cd0f35455602987f71e3a1e7c46a91538dae45461528266a29f23cc5db514d80a619dc33c90571f11430602990c11179452e02987cd12de34f28a4c05309323f1437c86ff1caa15041448064a28f155c236851ca28b005428b826899531da4654514381fa0d5a8a0c81311b543e60c590f8a2670654899513f8ebe1cca89dc7610e6544ce0c68650a25b1d045975121897617c278dc7711e3525462cf86e4920b0da458e43cf8852109c55241d583f607fc0ea433783aa24144a8427384e62cd44758b2a84e744bc59b8849225a09cc46982ad22722ccc63a8aa5083644da139d12d10be2cb48978b3711a244fc58e8873066e09cc89d43378e7a1d0488d8b2e84e7014c8978b37225a44fc58e8861164a44840ca868907f6217c59688ad1546288452f9137086e104420c8b1f154a0b5c351869f16562fc459491330cb622ac3d287bd1a2e2cc40af86b71296253480a89cd1ec6120c3718273066e0f3a89fc417226d44b642f8b2d10c22c948978b371092235c46a86890ac244843f38b2b11ee183c4798b21166620143fb87fd154a382c59786a5031221bc3a08b2713062c8c896891b224944b642f8b2d0e8244fc163912ca27f014c42f8b2d0e82115c45b8cc90ada44b43b88834a27b246c229513b966644e64798b2aa26f2c8447b8b2aa26b0ae44185133a25e2cdc42484170836106458e8aa510e6200c63a8553106220ac163873d225544c620d8419154944be4728b2aa25b3cfc663512b9e7e225a894c7a50aca20aa7edc54f1fb5449e0778074a24b213c4248193032a0d42891c20d1b0944862bb8579164e1a6c594511f8416090288ec9bb141e232288dc1951092212c39987310aba2b2288cc2870765445e24086010aee1ad46d989af115f33ec65d86e1115e169a88acb1f05ae2c72889c5330a3d444625f82b2a21f0644215510d909a442e32b864f02da055a87cc0a902ad435e02988d71e6a234a85fc053001640b2724c6b51c913b067608b990cc62eda621c0f301b604da2bdc57b0396310a851c54f0a5e15c2841c3f50cae193c83dc16d0a7a1a1a70bc4791c2d411645390359f82386a814c20d069d06a60d381a902de010c09950218aee17fc6ec8847095e12b44bb8dfe9f5f109c7c64f9f8d4620344694f8d901e23527bfc2ad10293dde35184bb05653d76029800d001e002c4ff4f4989a23d1e27d84fd0a6e128a79ac191185d3c7e02182449e37010c1214f0785562b160298ac49d0f014c3528f39001a002c85a8037006a0d5a3a4c5771e8d166e3a4859a99cf0b3c6734e3d8efa3c1a710c8651d0d383e3d78e209a2721d4689473990a238f239ac05302d20192341c7390e6919fe33f80610d05166e43d8e0e83931d5c2cd401f803e07220fcc01f03f130660188c1893071d2c4c14ef190d2230250fc2d1143d049e312812699cf0d7c6734a8588d62a1251fca3f1efd3a1e3e790288cbf22ac32f446388c63d2273ac8a71eed390e2b08f1a9a271af46894e3d90ae3cd252ac88514a929963a28a649a0b22046824e1f900242fa703c6031bcd21de43b8ef09c0b21c48104df5910a3e7a6f6c6d31e3d37ae4348e069ba31b5c86b4a41900e29024d1c3811345373e17390449b971b2c7ae4dc785463eba375c55721f1015e3758056874f06fc1d34ce1836633826e2c0a92069370e27d855109fd36f6029800d0016003c4f84d5b80a60034005800f140d33fe6ad8ad0994702a483d4ad180a6002c007800d15112b260298cfe958b00347c6447383d61c02049c8891d0d02464a189aa80a7014c5628473012602445688834956b219424c85c880a72b140298ac919462ad43b584729b530b5c1994da186f6105c1a74d77880a3cf265ec8670022078473a435b86b6373a651cca31ba132b6176885c9947328c6de4ca59102162442e4ca39b8e014c564885f158a185c6518cad194a22f265ac87f0e6132b656290a31c8532965688dca97df220c1738421069d2b7616f888901f20dfc1a94ad58022035a568c05315921f346de4acd8026055a55ec0bd06be0bf255cc0d315630e2c18f4aa990fe2172550c1bb0435285e3038e5a93bf06cc0f6492d90c60f74462490d8c4a1712053c0b506310236132879c80a7371456e80530e7a1d3c6d489de80a72b140298e3c80e7164465a4053958a014c239407184120d3a037c3fd121901561c5862501a63b62029cdc515ba024c048807100de01cc6fa8ad100aa2b3443f8ca50ffa1d9c41888d515421e94029886110c62ae45528dc3156232f470f8da1155221cc8414053958a01545668dc515ba32943b28ab50c2e1ff443f88d50db624b44608ac500a6256c6f6405380e201bc0398aa500a6381450b40559b8a) (q (ReplayFast.packedGroup 6 0x42fc2f59201043221741a7886306f642c2911c80b101242fa910c7ff100242fa90fcb7f243b23d45f5521b906620ac14282c8a4331a9407f842900f6296439691f30bf6165403a51efa3de4864352842910d6235a90cd1ef10e221ac8d9842919ae064c6af52178ffa236290ac2df06fa39ca909c4c5098e002c01c5203842e1b4c00688111dbd47be8f78d1510de47b4901842723de3454438886b24114846007800b001a28b2907c2df06fa17e238cd18915a21c6442b85faa41346cc9048e310d463ce4906d03b241723dc6ad5209985e20443fe91f3240f40ec005800d2135480e8f78cdd05be21bc435835724060864562881111a947de10c8f9d0bf547be66e886f23ee47bc901cbc711d623dc5ef8b7706f6480a902c3e50349480e1f3895b151a11528f7c86f23ee47ba8fec17701b147de8fb80fd10d647e48fe92010e76131c2f690bf084e2362900c6d30da200d28fed1f923ee03f41a28219205a1a8c46c51fb8e66086467f51f790e246cc438886f175a47e44358a3ca3e30a0416551e98aa2132266ec2df10d60dfc66e91e923e247dc07a91f923f640b48fe8079042e1b4c39d855d11a547fe43381e1063d47f68fb80f523d221ac16f837f19ba47c48fd902d23f21b44261873b068a21ac46a51fb8432109c1a751f99022204c85f4d5d90c635728fbd1f123d233741bf82df10e221ac68a835306a2086410b8429006e2b2426191f3236547d643381e9219e1c028f9cf390b2617ea8f8c86f10e22eb466e837f05be21ac7b591ef882e47b65bb88f7178d47a666e837f05be21bc438886b01e20d4c1a88429159247a45d685950d4617ec2af88d2a3d321ac1bf82df01e20d4c1a88cdd08522b2421380c5002247a44388211102247b48f78857109a46c453891a30092189c09951ef90d60dfc16f80f106a60d442148ac91022084406280110166234c214869f1962056c02f816b03da0c628f6c5951f3a1a8c2fd4cdda3d20dfc16f886f10da21c44358bb517c22da47b58add01f208641088217003e00dc2ca80c51f4a02cc024818d025a3e8421881a302b5007e436886f17c2084458d821910e22ed407c8a9715b620ec41c886b106e117436884c50b2633747d285f70bf62e945c985fd0d1206543ae8bcf15923e842b08f1317863bbc23c865b0b4e26844d3898518fe409432f88f3027e2fac3af8bd9094a1b94292801ea3d30dfc16f886f10da21c443591e9176a3dac20591eb96fe23dc5e751e986fe0b7c2108bef06a23dac07a8bad04322b144088ed2a3cf21948a451e58e823aca8f1c29d059547861c18ceea3bf1d9c85951dd883623528ecc7ef0d7a260a45dc863117647628edc0cf0639476618e80cf1a2d17e6108888706a517ce2f985f8a3af0f941f18064a3ab14fc03251d1a3a219428e9c58b1b1e4746327814d0a2601928e7ca6d1b8d3b1e1ef8ec6a39b21bc4398b48a3974724573836515c547261bb83691675471e45488a716b533a6666886119d2471645f88bd0cf6415a6c2c211110e105c00c8d8501ea21646058c371a19470e13e826aa383220c46951bf87ce215418d88bf12b60a242a087dea37b076c37f51bb83b20c6a8dcc8c1117a33a63e9905686d70dac35a8ce8a36f078438051b18b1246c48d3d1a717650986130800ca36316248d88bb1236b337c8d9cb6f11ee2ea28d8c589235146be42d884d03ba0fb419051ad842e08243bc51ab976246a64798ba8a34f23ac5d451a587aa0f4c03251a38ec233fa8d0c3e1233f0f7c032519d918222f41f08ce4a337140c48e5199999a465e1ef8e7aa32b102c1a751938ff21fec005490d818e24328c8d19116221d345e851918e821d5458950df97ae1d5458c405380a6437a7c0c0531f0137060298dc0a19f014c86750d580a64352862c0532189434602990d0800b014c002505380a6414a646c0531919415e0299056a05b014c8164ce580a6339282fc05320bd3e260298f889eaf014c7ab4d3d80a634f2676c05319d910b6029842c9f7b014c7de4fad80a63eb26b5c0531ad53e760298f9c9f43014c7d04f8580a63e12791c0531e453d3e0298f4e9ecf014c7b34f3380a63cca78ec0531e390036029800c8017014c005400f80a6003a79cc0531e713b860298ee09cf7014c73d47d180a61f4273fc0531cfd1f7602987dc9d7b014c75e4ec980a63b22728c0531ca133360298ccc9a2f014c68b4cdf80a6337a6b7c0531add36060298d809993014c6644d7180a635c262fc05318bd29860298a60986f014c61b4c8580a63212022c0530089011e0298046985f014c617406580a60192616c0531859318e0298c62a31f014c20888d51186410c1d983b511ae0a9c2b0817f0c86002c0ac518d8eca1ffc8c5c4bd0d0546260298ac50016003c00680390d05461e35a87410dc126b61c289aca30b1ef43cf518380a619d43388064a303162431085c6a2ff21a442d858d0b1e0c7c0ec80349baf18246eb420590de21cc1024aad8d6e2ab28bec28703e145ee1f3831d0142040c4f585f108ee16e4252806101b145e61c28f6aa2ef23547838356a2eb014c73d87e0a2e714fc2a085c8a2e3014c0f3886720921bfc29f90cea2df2d140fd8bc6a1a7014c869516d85160a2418c4ea9819e0e24754516b80a630b43ce41018be217ec31181009f9b014c0078fcca2d3) (ReplayFast.packedGroup 6 0x391c5b441af892621947b8875f248102de22e8a9715b6293c41e883903a2081467d89650dca1b8c1b782fb05fe11e42968ba5116209dc0b180b708ee37345f68517189221845f381af1c8e093c5b44205927e25641148225007a0ac45c98205174a02f40858199087e11645bf4205984a187c2a98ef2828721b44388bb5003e03e457e80fd10de2f8490080ff01be2244447888d152e0c4459b8a4f107621ac0a18beb24421cec3998fbb094e131c26285e30ebe2e4c85f89fb17b200f414781ab03a2405c5d28339016e0d044ac89950452135c102847d1bb50d0641e883919f625944ec86e305f621844588bec867320f47e3414390da48fa04fc0bd1122223c41e883b007a043449f8cbb12ca16a42d584091ed23f7c330847b1b9a312409f809e803f21b44378be110e22ed4435801f10b20ba47d384c50bf617dc0a1873b0e6e483c1a691eb07062f3c47988eb17d620dc5f641439f4e1314427885906720d045e788f711e623ac5bf8beb17da3d2c6648cf908a9007e43691eb10da21bc5f08871176a21ac00f82170da6296420a8413001a131c71a85fa803f21b40a1801f15fa22441888b3710de2f844388bb5107a20ec43589fb0da213142fd85f7089a0d5c10c8bcf11e623ac5f58bed0bba32bc3b28ba51a86003c34e8bc30cb632fc0e281d117b2217c76d45dd90da2f3c4758bed11e62fac66f862c889b21c44368bb510de2f8426286d115fa22444468311166e20e443584150826483c0078eef0e763c4c2ac81f508f213bc3168b931b9600f45ec81d11a1208a200fc86d10de2f8443591eb23c20e0c5b4835106a6007c918433b853e20c20a1c22310da21bc5f08871176a21ac059814323d60e0c2ee835282870044436886f17c221c45da886b23d6050c8a18353031a102c22084130016484c393920f0d321cec5e7815b109623ac0b688c117d9050e435886d10e22ed44378be1044647ac2ee833b0e3617ec2fa91f7097e1cb43928143089929d642f8c82889b2f3c31688f311d62fac5f68d17105a0b142268e7b11851c6e10c818f00163e745e78e8d0aa615842fb88f311d62fac5f6871b1a2e20ac41bccdf1bc91c6e0b6816b1186115c4148731109623022eec21906a233bc0c68ac91f4247dc2b0815b00be05b40b58167179e116c47591e317da230c414911b11810c46437886d10e221ac8f78bb517c2177418884c7247217b441b431190da47bc4388bb506224894435871b14ea27ec07e883694eb47bc436886f17c221c45da8311244a1c6c90a85dd19ba0b7c43586d114ea064c66b90bf0ab215847898bcf0e763bbc19f8d9319e629c443188eb17d933ce5e788f711d62dfc5f68cf302de06926c9c8671b961bd46c94cd797c20b7c10c922894eb21b48f78871176a0c44912871b10d620de66b91ea8e3721b466e91ef15fa21c45da85dd032a48745648bcf0c360d144378be104323e845e18211008a154c19d8311241e0fec3448a9715b6293c16f883d107620e443588370bee1c6c7778731223627ec36786c714e229d45f38bd91e4e02d45d2862d0cb613e42d488f708f226945bf8e4f081607145b4831b077a3d8a38dc86d179e21bc5f0871b243e23cc5f5521f8ebe1d94316886914ea29c44fd85b91e25487643691ef0bba0c44907886f17c221c45da82df10d61cec36889fb01fa48aa907c1950ac20ab4825c00b001e27ea188c5dd10da21bc8f78be110e22ed443582170da60c4490792150bda38d68bd873a862321b443791ef17c21b4c10b85dd10e22ed466e8afd05be21ac58d8e35243a2e4c30e803d243e129c26385df0bda179c1ab8353032a003415281c3038a0784188830f17b248cc4ea899909ae11e4240904aa46720e43728c9708f2412a90fc6d3042e0b7c6f0873b0ac245ec52c8193217e488479081e10ef5487643691ef10e22ed44378be10da6085c2ee82df10d612fc6f0873b0eca2fac8bd834f06f623d45bf517b8ac20654156800c9c6b1cf43ae8de1097e2e4a393c0fd0b2a17ea2eec72710da21bc8f78be110e22ed466e82df10d648cc43185dd16360df4108920f032203f49008ca91e6a1d8c3b38beb11ea2dfc1f392370636131c0ec873b13f6156c2c9917a8bbb21ac43691ef10e22ed44378be10e4e33742ee923b24860b7c2c485950b2627ec6f08cbd0ebe0dec90f45dd844621ac43691ef10e22ed44378be10e4e48cc4318cdd247a490c42b85950b2627ec10b8de10e7617744ad88bd16fe208490e45dd85be2ed4919924310ae16542c989fb042e1cec6f080451c6a35ec2ee922b86a60dec8f545dd855a064491585dd217e1dec2aa84f6a48717ec0c8922b24832fac91fc8f3179d38d643182df236238d473d85fb0b6e0fb419e831ca47b47bc436886b10e22ed44378be10e4e48ee2639239979e23dc5bf9237882a2b2416f837b082642fc1a9523385be2fb485888e906f610542098beb2466131c91ac00d242548ce91585fb06a616542c99231842e27ea915c0fd068a4884913d2010e751c9e436886f23de2f844388bb505be21ac393922701fa4804915885d10c648be5f6922d91d62f3a915c0fd240203fc16f859313f6085c914c34f0e760dec910921ea44f29642fd92258b2a164c4fd472785be13149128cd706ae296439389fb0b2a217443190b0a44b131c16f80ff01fa))))) (q (q (q (ReplayFast.packedGroup 6 0x18c1fb4fb18ed640327d3c60f179d38fe2cb8e3e9f4310042018c169f3b079c1c3831899fb007c1b98cfc9ea300348254a4f8d7a40d2306c2bb082611622d6c2c70ece090a2b9c8c300c622fc00f8b9310be2f642408753109a21244258927166e2f3c306826f0cb22a5c5278adb0aca15bc2b985550aa615442a7879b17ce16b44ca84d51f3a225c7a88be09f3b007c3a98cc723ca12a41b98b51176a2bf47acc0f90bf516b635b857b890233ec65d87ad192e15f42d6857b0b4d3d464618f9d16363d445bf836d1eb13e761ba8b7f06b2230c29c837106f20d9c59b8afd16a2218c16f8ddb215a0c6c5d281e917b22e4c3a9801f1186184c44b8f5116360dc47acc927166d3d4629c82c70ece3ce6691856e9de7317c1f486791436102c0a98edb88a6115c1c181a49d070fb43ea8926945f218c1708a2e9d03162c8328e530ca938d6339858b10ca3ef46d887c319ca05ac0ba90650caa394c2e44e01906220ac14d82790eda0b226f2c48909f214bc23b4ddb80ca475c8ed4dcb83b2447a6c9c53d23ad34262bf868b0c0e174a679c80711b533764258859063d335e36387310e761d8c10d4cc383c60c62657c8f3169929d64798b4494b321a4069918094731b1c3b1873290e704ec7ac486d91d62d1200fca39003e21cc741886b10da2d448e690b9167529264758b4e947321cc00f886e94470aa410d4a1390d2329249ec3f509f121c635286a3158921be47b8b44803f21c4435801f10de24f44a149ab8d8e468a4d3c8650d8e1d848a4496b831e0b9c1dd817f04fa09a24a1c9430ffa46aa4a1c8d5082e46ca49ec86f003e21c4435888e91632c3c3ad8bca81bb1a9435188b10432037442c82e9040a1cea06ec21906ae03742f68dec91630bac00582192285223e44786a30d4a22c407e82eb0016109c8bb48b1911e1a8c35288b111aa109c20b902d241122c644786a30d4a204c3fe8f392406224600b88f32075223e6828d5f11ae38c438d842708521ff4901831180160c42437c86f178e223c437801f11ee357c5bb488f803e21bc4388bad0d461a946de8427178e21ac41b88f317b9223645e88c107d6339241ec65b1b7d20ee07c883987060d3241bc80511a91c9e30f9120881310245ef471b884e10a400745e38b8e395406b45dd841a0d3226bc7690972302a226c8f7207510fe15d823a887b108446b440991d62f1a1b7c00f098247ca1a0cfb10b550ce6408918a83931da410884bf19523784605868310ae03740e48e808623284c6ad42b1885208a607a834c844b1ff45114205898a00e20e4c0ff23f1037601e8357228647e4900809f006900f62148f50803f21b44388bb5003e16242c9922501ba00f458d40dd862221b459b8871176a21bc5f0801f244a085c42d886b03920d5c10280dd16fe179c1128b69077e12fc5c9835306b216245d2884d10ae20f441c8e0117b223d48588beb0f9a1d7c69e8e79117d0816435886d10de2f844388bb5003e489410b885b03920d4c1028afd070647aa102c10910e221b45da81c910de2f8400f9225042e216c435835710ae1cec10285f30b1218b4438886d176a21bc5f0801f244a085c43588570e6e1d9492041c990da21ac4378be110e22ed407f801f244a085c2f581c9248108962638e7f083a107c38c4205a2f6483a0e4c6d30e761ffc400800c835f03fc20a835681bb131c20a84132469027e262873a803f21b4920886d245e21b41028ba5003e02d4448888f06222cdc4378be110e22ed441e883b013e19640bb85a901b603744d5801301fa0bac7d2896d05fe07140d78bd903a22c6c1c285f8835f1b1c3af8a74813f21b41028ba5003e02d4448888f111a0c4459b886f17c221c45da883d1076027c58d81af11860ef40ba82fd01b603744b4896b00223e9463f8911172607242d58bd908f21b1c3af885f1ee1027e4368205174a21bc5f08871013e2ed2102c86d23d621b45e788f311d62fac66f8bec835f20f441c87a50f9a24f45ec41439e4a115a085ccc91185007e436801f245e47ac5e788f319be2faa05bcf3521dd007e436886f17c2007c58d8871176a2e9404fc09f1f4e00f44fd80fd0bf20e048f5403d90da3e9c5d2886f17c208444388bb510d61b4c654803d17b21d8c0ed8de11a1a320c2638f2110be0034858841521dd00f6436886f17c221ac4388bb504221b4c6548b931122223c4468311166e20f441d8839090202dc06f80f901fe2bf405e85ab134e26ac63f894312da1b9408582fd038a06641de843d03862dfc1c08a3921de116c20982c7058242fc5f5826b098e00f452440b790da21bc5f086d31122223c1888b37107a20ec2fc8a59070a0e0457e8b7f017a23d42d58beb13561d9c4b68de11a1a0bf473f83bf16d1027e436886f17c208444478311166e21c45da886b002a1b442628ca90e761cdc5c987630ece2f645f588f516fe00f42fd920f001100f6240883b01f203fc9118afd17ce02f46619012803f2244447888d062221b459b886f17c221c45da886b0446007c06f80f901fe03f49008afd008a050c0fa8345067e086410b8ac51f3a27ec05b8bd9035e2e9405e803d08ee027c2ad885f0e622fb43af88e917d500f641d8479091a16ac5c989ab007a43d204fc22310da2a5c56d8311166e21bc5f08a4f10e22ed47b884770ec214545c98bc3013e) (q (ReplayFast.packedGroup 6 0x16442cc8efe9b2f0fd48e684791522365a8e6c69f0c9e38f62cb859900f1365e90786550ca6003c0058ac91eba215c2ba88530b2223445068a2d207627e44f7873b0bfe19ac6cb8e3c9523003c0058a91094511066d5889b07ea09ac03f807b055a0aa414f925f0caa193c8e684ef09e24854933926b10621aac913877512b6230c8be8441047549ae03d83f504d6497c32a8acd242949a693488a511422d8a934cb6911522f9a933c07b08322b3645e88c310c639e40b58acd0945485690a9142a493028c9245227a02e221405492269e2b3c545b388a917c9497e2cb859900ed4856156829f1b5620c28f7cb8d0c262e7a8e6c4a1094a004c5484dab89d614dc252489b89be1194250426b84d6473492d800d24be36ac8e68e81074a30a4135925b113536ae13591cd24b6003415282ad242a1b3437a849909361e747298e811b5605ac61492670019237e46f91ee8bbf177c2645267853e0ab4932c56f24a1496e0ca818d1b1d1ea63d4925b17ad498e8a19261853e0ab44185215a42a497e36b9252a42b0a7c156807b239a00540088e8102ae05ac0308c29093e13ac92851cd84d6005490a91cd0d9a1bd492c925f001a054c0ca86531ca6144c132849d0f3a1d843b58818a4bf0bb4154925d84be070a92cc423084a00328e6d21504d60fd492c91cca4b72f943d38be8a4b306540068423081a42c435585910caa0e9446152579096215c4629245874a19528e6d1cd0ca6054c44dc00d081a108c85848999136226290ac26b248a48543b592559b62450a929c2ad054a1e7290ac26b248a13ac00a84a307ea41940309214913322645f652519062450a7d3cfa7174948560088157001a0a7c156865510624852922c0150942127436686f500c214c46d5cdab20cb06540c686529b5700440068ac902ae0a9432a885b03850d1e2148427001909ae1a38dab04d64914277807d002241949249005247149260b48156a48b01f41a3807f04d610c46d592490de6126c9229238a49301f41a38dab002a004424f806102ae4192135cdab0b160d1c03f807d00221a7c615864f20ca142c2ab855b02ae017c0b4816b02ce09ac924924f89de307c2e2524d85a234aa924c58b002a127c36686f30dea49249258779242621740e18883046a08cc22d842aa49721fc39d81bb10b94926366876d0ebe391c909c85511a5391e42e81c31106087a6d5c0151c8e1bcc6d5850b093a1dac90952478b2222242f8523f8d7a1c3a919cba10aee2ec28b7d16f161d46b62c88e369b570d1c723807d00fe48cc21a84310dea1bcc3668dab247e15843cd91ad092e450c922ccc91189490e8eb837b063548d65ac857716ad46b61748015093a46b491a523f80fa0054008865302ae01840b590f5228548d60e1806304d536ae03e834700fe48cc2188e470de636aa919ce47068e01f400a8011241e055c030816b21ea48be24e92298ed6450a723c34700fa0fd40088015094601840ab8e47242a1952907c69f0ca5391e1fa807f00fa447c2188655109a36ae6b89238868f01fc176920f1b5641942c583b11c8e1b3437986f50eda1d7c0e1885d068e087a723cdab20ca0e94614920f1c8e48e244cc89911422f928edc869063547662238830a2930e248564e47a0ca05342c5807d002a1a7c401911f0a16155c24f84ef09e21dc471b842100ca10440d38c1f0b8a0e3c8748fe503ba43526d5d20f002a36ac36686f30ed61db43af849d00c614c429b8dd11c8e452434486990ac222f4176807f2462102c445885d0aea48bc91588dd17222ecc8ec8be4a293483c6d58e47002a1dac24e85310ebe1db437a86cd05da01fc8ed86530762070c10f840b2161391e3b5869f1006391c8a44daba41e0bb403f801508f2128c1fa84a100c2018c29b87650ee236ac42b884d223e48fc2b0864b245207cc0d983b907a248c2914c56105da0e6403f8011246a23149149231081648ca91ac2ed074648d40e1523f802a483c1fa911f23b648e291ecbcd247723dc5be511f8d3e200c88f4dab85da01fc32a864f07620e9434c869f0ac236ac4259235038607cc4969239a45e23744728bcca46b087c20592309b570bb41cc807f00222314918840b2466222c6d59228a4674894916c8dd245948c61648830a45723945e3522980fe01f418d832101b240e41bf8432a44b2f5c5498ad717be2c645a78b3500db0b3c036521f97d62ec43488bcaa43b2f742548b8e91c3382c5e986bd17a1237e46f8beb11c22f2a46fc8df11de2f3a44dc89911362f9a907d20f0de6484a723c6f50de61b34176807f002a1644723885d0c9e1944442850b076212740e1876f043d483e9079065074a30a48a14fd99fb22f3a907c3f5241e48564269213917a450a907c655074a47ca904c31b06420e2c06c5203925a450a8f9c8c3228547be5f488e317d947868f0887d10f62eb28f0cb4110f22d228edd1cd0a16468487a51cd8c9e194c42691a3874a23128c5c41122f710e45f488f516f9452637a86cd05da005424e85310a6e194c2b183b1099a1c940e151438a962fa44798bcca24321fc681511f8c9e162c25184a10a6e137c2b150f5918a30a437984a2a17314dc24e504ba3623f1281ac35906c20d4c85a5017910a17da809cc1b065d3f7e03285131e3926660c580a9020d1356254857709aa26644a74fc780c2) (ReplayFast.packedGroup 6 0x1e5e1d6858b17f2016c8c186730b7614f424f84eb0f2e24346cb4f3b85d20bac03c490d921a38fc8a14ee7979a181c5d94e3f9006408a486c42b121a4704408855b1c120eba6cbcbf91ca6002c1d74bf980fa06347298656921b105c441885d05d20bac83b8ff88f2f016c1d684eb0ce6498a1d6c05b0a7a0fd444d8dab1af624ec009859704e20eb432b873d0f2e065462f890d001e10c42b0902324dd2436156829f106249ba1a1c8e311ce2dea049c88901260d0c2fb4797832a165c00a801311a21a6c467869f001e1c6c56484190e7647843cb88f1924e22fc466c27317e62fe444b47979172415c72043ad80b635ec6d583f5075a48e2324c3f51af6165c21cc013075f09c432b43ad802609c42cb8657032a234434f924f001d09c60b6826b831a055a02dc05b1b2e09c437986e7087209ac91c858b075e2344467879d075a21721d7c58b23a6363c12e83af0f3a233471c44399fc20f7c1f083a300ca14c43d0426ba47209c437386f31b2e016c13588d1119e40243ce8649075a38e2135cd970822016c138826b1c7e317477389ff0cd61dac21c43a5a1a60c82138cd9724ae162c1388c2907be0f841d2900300c909c691c925724b6365c3cb827100b61044468869f1ab6305493d903b11e23d72138c79724ae496c2c58d9700b609ac03f82ad084610749298f3b2012212c428900b09de137c48685c504e2329c3554797a4ae496c6cb805b04d638fc62e8d8f00ee01e41d28c291eba499c135805b1b2e317471f807700f2496c6c783a518523d748e9825d0b16193c208928310a21e5c46952838f3a1fdc21c52579b2e016c1fa8ee72012234491c92570f420ec41d18655109a2312804c79b0f3e215c1d886549e770ab460a80769dcf193c329885707621e826cbcf3b1b623cec6cb849304d6496c02d86e724a63b9c721800b13fe48e46cb925b00b63cec373925304d6124c7738e43001623443ce92272076099c13c883111df23bc00b4ee78b16494c6c78ee702ae017c0b5915118521e744ff92671dce193c28c87f7002e23bc81d4d9780b63cec373925304d640240ca8e43001e002c6cb876b002e23a46d88f5ca013016c79d86e724a609ac71f8d970ed640247738db121113b9e2cc8ee7001540260c680750b3219426cbc66b1b2e127279dc05b04d63cec93d9008a4a323747a85009a4724024135805b1e76496c2c58c2b1eba09ac02d8f3b24b640242c58c2b241f003c94350658b16193c328900b249213bc2e2500980b60ab492981392012212c275829f055a22f49284f3b87ea419409c8f3b1c7a193c72185611276018c8a94f3b87ea2a4400786550946215c6cbc06322b104e61568f3b22a5016e09c8db104d6016c6cb9238888331742204d978822365a2d0c5990b41365e9418423241e1a7c6cb520f88464a0c62e927d241d016e09c8db100b534e68eb82e51a71016e02d9238a5031d7c46f4e038c12180c5c049f99c062e92335c53108ce1272220d27d0c9d016e02d813904d619ac2c5849909363a0422088cd119e193c729854f24fa052c032902322851106941924900b6106420b81390dea1b9c379826b0882217434f88d1015e2b4491382f123ae0c647ce91d90ef119ae20c84171e2a4a0c37386f313f219ac467864f0a62119c9175211a3ae0c824fcc5970b3238f44f8d28713fd19ae94184790882217434f88d10d360b3485a800f00163d74568903b242221f44fc89f1141a17fc33585770d7a473680d8de880b704e46d8805a9c072e4c3008bb480b742c409c86e70de609ac70184930b163a048e688cf1c6a2174057805aa39b4a0444184409c07473446781390dce2344941869f244e394c6d886f304d64a1442e8655015e380c17884270e364a267ae928791d640ea701c6e71c06493c21552858b2e166402dc05b140d4a0e03e8e5320c9497e16883bf073d0cf6097833d026d473613591cd2502165c2cc925f00ea10aa940c6510c9e0634729927f80fe10aa8e6c1390dea1b9c379826b0852220c220885b0b2e166401b8033006a49f41a986532492055c030816b02ce127419084ef0ede04bc1cb444190ba194432780af24f904e622081391d020e9461491cd082248e28e6c441027209ac740815524fa0e94614925b2162108c8e6800f1eba356c47889fca4fb394c23380788273110409c927b90c222f293cc2df063d49de5a88361166d49d61bd8a70827304e491c52738d322224007800b1e2134ae26f8c0588ca13224e5c0a9020525e6913883082733c54220858b04d60fec23c873d1d0204e40c69249180a1a7c4689227249e003c00589cb1eba27e44f781570f561adc3708061139a127c4bc84ef0b8a21a413980591a55493e14f9250a48b0e2c18e522789d614dc2b74c0588823a040c692490b16193c72985310ab6119c927849e888311041fa8c05117a230c4269244980b3014220826b244d49c60058016a44f489c91c526791ba27ea913c3f520ca1044907d1cd1b2f356c4768f5c980b11041fa826b081a108c92f8655074a230c8584bf997f23012220c3f520ca36ac13584411b2e489c218920f152238f4327856124ce49be920926b91c649aa936c2df1ab949ae4728bcaa4cf20c422188c2a44f0fd483291cd1522195490ac84d1179365e1fa906511361cf46cb9238a41f0fd432a86530b2e))) (q (ReplayFast.packedGroup 6 0x440c790f924261aac03f821d19020d5a802ce81200a499e0c79248a4cb4834219927b0941493e32783f510c21a1a2e8cc9b187617443884e0d9c1a2322923caed0c122ba291ec367112d40b6005902d158a0d5a909c8890bed483605592389d63007c5a88eb115f93cee805849f0a7a193a055c02701562134429858b11ae35ec45e883722c102ae01380ab086622f4424886111ae20dc1fa86a10d3e2a4432a44338ce635ea055c0ab09d610cc0138ff91e7645848d6c80523170afc41851618d3e4536350890c9e7713bc26f89790ee213c484188d711b212544248855100a200c41386871ca619d42de8657133223c44f8818308b242641c949f18016055a478d1d722923a3422b46878c9e419403e8e528867009c44188d70d421a7c3438a3d100a3c1c85f8357109e35c42194687804e220c46b86a10d3e20dc90644339e760ba4175807700ea27c2055c0271dd6402c24f84a10eee018429b853d22c2447c84b81570016201415e883080b70ff45ba4027804e016c05586f30c8a10ca19ec65702da1a1a055c05b067a314c02d853d094a13bc19e80ab08ca009c39e914d18be0f7c9378421082225e400f88f0a29b009c19e918b11bd440e44285f0a1cf108c34f800e8ac72d1c1b08b2c867b016c19e86730867009c852923887630b9c873433d815611ac233802700b6484c62f833d072f09743d0433da426009c02d8c5f07be19e429e84a50ee21d9427884ef1b5602ac23284670b2e00545fc833d081a35c4811800f10c615840f786570762158a19ec3df229a165c93091ad08660054009841f05ce069c45f884910c6036c19e83972205158e1469261104e158c0075213804e02ac23384651b5648e48a6c423084a003c34f88030ac502ae02d80ab0ce6453491c51e18eda1dc424f4bf9832a2fe27cdcf9b175546b68d68433032206542f951ad883e491c34c800d24e5453602d80ab0ce6009c852c4111ff348f4781c8eb1dcb23b45b949798d3646b21d2c2e1074902ae02d8d7b1afe1bcc3b580ab079e35ea49dc191217d191662f813987be3ef2055c05b1af635fc3b5876f0ec21bcc013873d012610848f084111275024e34d8092804f016c09c86e7004e494c055801506aa390c0ca800e886316d485240ab815604e402d90090de635fc3b583cfa47235bc1a140ab804e04e4373805b01561904468879a8157016c0138355015604e437392530de60f3c2c584990ce6460c218844d0c8a1db48a14645804e04e437387790fee1e6c3ce851904f225e2226c6e70de621fc680876318d6201c6958aa10e7510c69298429082e220c42e8f3b089a3fe21aac59706a90f3e0558bf3004e04e437392530dea1bcc02d853d0e7a35fc3b0876f0ed6007c2188f0310a6216c322879b101a0f3c10f8ee50836453489843cf88520f3c783914da17e40d444b4f03a4a614f4772841b1ade1a1c0b686570a324a22772c01f127724ec8a1443188623b9442d86451b2e1e84343806504fa32aa772c85d1e060b94149443190aa365c8a68686875f217478182e500e902ae01381390dce494c379805b0b22220442e8355012616d48c185f5032202ac772803486ab004c28d83ae812735fc85284df2359009e9098139004e0654379809324721aac03f8d6f0861024e90981390126009c0ca86f30d32003c913924f06aa104c930834386864902927d239242704e4049848d002a004c013819500b618fc37386f30a7a2344467869f10ba1c6c00782f1053e00149324093a426016c8048092a427016c04991830ce6009c34f922711a2450c0ca902324c24832049c02700b618fc09c86e70de61cf46bf90a509be1dbc3b5924f11be0d54049921286ab35bc1aa526390aa0b8c1728f10a49f1a6c927443986420c6c1bf80d8804f009c2cb84670872016a92bc0d907120c6a801cd9f16353f8658c8d9f1669365e0bb81790641329603e9002899b0df493c4027804e016c8048fe0804f3f840138c5300b50cee8eb8f9c804f016c09c86f30dce3f842c5833b17f216d42de867509321bd439e876d0ebe13348d6801f17fa3294913855500fe234c2158855004e44aa652d1830b16329420c8e3f1b2d32962c58bf924c210aa19dc42711060cea266c58b099a1bac6528e3b0cad3f8609c86f300b61cf46bf90a509be1dbc3b5925711be19e490985911fc1490e16f9242a4b718543018aeca4af46b4927d143242735bc8e0c01f12772fcc00286499e82225a1d6c37f24f10cee6cb8f3b10b904e602d83ad0676065432081390c9230542b0800e8c930eb402d833b0c8204e40ca864923063b94339853d093e13ac49d88df0ce6065434f800b11df40ec4778f5c927748e40ca88d10d3e408c8e0842a8c9314f46bd893b002a390c007433b80b6192419d90089dcb096c00686d71dc9443e16f92748677016c324833b18a719cc8a1433b80b60eb413584eb0a7a38bc3fb8c150946162c2de918318a63e5c81187f723820cec215910f031a01d490980b286771fdc19d51c18852109c906426b8a7a1294805849f0b1619d432b801304d541de8eb831c8f2f0dec18e43ad80b60eb43cb90098ce648e27f0cfe1248e17cc7298191200701fc21a4fe18be643e432b479780b60eb433987970d3e489c34f88d1032a493c486d20f1eb91e5e1d6858b00b61e5c0098467075d) (q (ReplayFast.packedGroup 6 0xbb4149464b909a22f401380932472166442d885311ae49743258c9122c1178609789f2871f09941dd41158126009c170811510d20e3c29e85bd2306434c74f83a4871f024c496811510d2162c1708027071e13bc2dc87352016127c79d85a100c614dc4788cb10bc201dc4ff826907660f4479745e18b163fac43482e10da6178442e8aa90c561c74355807f1af63d7c0ec8ab09ebf48c43bd4d7b85c20f448a44cb19fd634043678c6b0bc21aaa478c2e10eee23c40ec925c91e31ddc94a8ff88e6b21a437a849b07490e3e049892d022a21a42c580270b8a03540668735071e32c48058feb1af61b4c03b88f09af70b84554923899630b8424a90d300ca0ecc711825904aa054c478c9ff00f2483a1c7c0d510d20b8437a849b0ec632c486a90d300ca0e3c1d98e2304f223c239ac11510d2162c2e280cd012624b492e8093022a162c013892d21ca21a42e280d5019a3d7c6bd8531092a011c3bb8feb22861cd488f92389af70b848698d7b00c93d7e8a1886905c21b9c37a849b1e46434c6bdc3b304b2497239ac2e103b2003412f8207057a0ecc186823a822b024c17080270e7a1cd429e84311af635fc86986f30dea137c3b7876b1c460c8418d8d9702aa190c06c81151ebe3f842f991c08bc316442f0864ea07341f446f4735812624b439a92389e4300349148f21053a20c239ad039004e024c39a892d0b4245ec92e82e1223e3e5c006825f07660f447fc525d93fe23ac4fe5229a4ba003281cc093004e1cd4496917b0b421bcc37a876b093a01847fc8f5f85c20f4481c8f5ea4071fdc7ef48198f364a4c40c517ba406024a7f0c6f50de6125c86983a51c46053406c903922f51cd6170853107ea434c37986f50766388c1d281550e6a097412c927c9c7708641a748cb8b1649cc7408e5300fa4922136cb7707fa2d22055c85b0caa3fac71d409381561bcc465826d0ce635fc3b583cf0156232c13686731afe1dbc379873d1ade024c8e0426d84da02ac3af914284db48e446584310a7a02ac37a86f3004e1cf491484990cea16f48c192a917fa007c8a18ff90eda4abc13691d71b3f0e4c4758fe087272c3c6cf8b2a86c707ec1b1426d858a115c229828d25564ab413681a107254abe81188d90aa6489a136c8050fee200c006826ca55b0e0c7928d5ea55748441c488551e4a235a954c88112f23a3c2af84caa45348a46bf52a781ea42fa465c0ab0de622f446545e18bc22172952c5771f814a8e5be837516314a861a7811506ad491e923861d0c162e0a4fccac5217e0d32184cbe1174a2e4c4fc8bb51f5616ac18489a0a49f166492740a9815200d294fc39308b14a760c585fa9f573eac5d2529b9c021e72465c8cb24714a6616084569b4f14646d35297856e0a32945c2df06fa0c6a944c28307ed232e05586f3117a232a93cc6510caa1a7c729525b978e34c45c3524f90b6214c1ab8ac5042600da90acc3117950a5e92d8b950c162baa129c3a1073e0a5c1295097913e49e2465c8cb22863e5e350807d004e235c42990970ca214c472987f71f2d40b681680649ecb2b343274ed58fee2362465c8cb22852a467b28a2091972a442c588cb1856489c05586e70fee09843ce88311c020b1415f82669197232c8a14c8982d63b52465ca911d02162c05586e70de6009c7fc8acd0c9e1a7c9138c89119620c415f92889913217446a8e3b104e05ac0b384569523009c5488853191248548a1421390b6214c1098356a42b1a7c46a8805251129460ba8a50a2c7068c0974a919522450a62ac45308ae0e347464acd9ca63c2434f88d8952302ac3b5866b093a193c32a80610a6e1a7c4f8880510620afc7fc40aba51602ac219921489e32b446f68a8881574a2c21980ab1fd649ec1fa40ab81564a2c219927b09e10286050803489e310cc25183f500c2018c32a8157002231548ac40aba51610cc92780ab004e1cf454887730eea13bc278900509460fd4030865524de055c802869f0d3627c400f88bd1092218c8b18acd11aa0aec155823b06b2456a6efcddf17912a4654880ab24dd2a469458433249e1a7c729865524f621fc54890b715994a561c3831ea5271e6c15387a095c70d841b98ae2a523075c11d502d901e095c3ce4cf390fe33ca4e5d02d041a0d3c1ab838513954a3e409820f0e754a3646d8f090c9d4a2e0559142a50f078c8ed52678aee405288ac8131da51a1e3438e8124ce1712784c55b1ca502ae055911508663c2442690f69e13445421980ab250e212c43084a307ea018432786551fd61e6c8c98f08a50f02ac88a843321ed4456055911510ae162c1fa879b250b1fdc91c528388ae114c1c48a8ca4f30f141d05115a22a48e2130c6d704c21e727cbc14702a23e5c03252738c9e499c32a5265a0161ddc3fa86cf0f35445605587f7222a14f46bd9183093e13ac8118ff8a22b02ac3fb8027185644542758ff911b2235481188310d42214415f879d001a099a7cbcf9700e9445605587f72016127c3cd806100c621448aa4e5f97662f7c6d98b909903397c88a40ab81563204426858b1af6483645e923899034834219924f24ca13bc80284a307ea19540308f090eca382405780ab003e1dc426f80270e7a49cc640888b17e62174895c8632255320687c8c810bed49d61b38cc6a4e710cc80283f50caa128c0308f09015e) (ReplayFast.packedGroup 6 0x165c12c865702ae01f403d8ab11ae233243bc881905823a12325d02700c9191640a88d88b6b2cec1d48896893b04e404984670b2e0964011811520f6195a19ec077102904e609c86f30c8a008a09cd1430de6045412c80230a7a1dac335849d0b2e195c0b6806502720454011853d0ed619ac12c849d0b2e0cf2275c3a505c209ec32544318d6a34c208ac0230ce6450c21880230b6a14f46cf8e2f12f219cc8c186750b16096401381150026119c245865709d6055c0c18ff90eee0b0c5fe801f0e7a246c22c44eb804e0964011853d1b3e0454233918309161ddc2c586570ce63a7c7fc41158862009c12c88d71106008c29e8d9f0ce6460c23c8093022a127c8f083991b8213ac91281531ff246b471f920e9b3f008c3399143004619cc24981150932009c21885b525521db46cf4ec78d7a1c426cfcbfd003e1cf46cf4e9f8586469462a4e9b807200d42f949f3a34a097422081ef058a4694146443384fa1e8215ad1a5076d09664f98023086619e462f82590a7a009c69582b524de1a7c3509115001d0ad615a87749c970b046d342b5a4d6490434f86a1001e0ad46d38d00800b218c0024da79992115c72584529a573af4680d21511ee2dee4798b7a93e7008c219867918be27cc12c84650c7e14f40138d2b1b4e340415c8ab11d7a3a6c27784a49d3735c4664845708a62124792811b0bed321e1ef8c869b4f34ac011843318be14f40138ab119920b1422b84f11fb934ae011843318be096434f86a1244e003c402913488730b7c21c443384b210cc91c490b92162ab24f9c0230ce6096421884338d4227ca218d00900450d0e22b8ab084b3008c013809304b210cc62f86f30271096629e8259245e128a12cc53d0c863704218863f2306096482682ef06850966176825907750d0e03b91610685340634c869d001d339e2b0881699630b8442e4c9187660a6c22945e1a34a178403249fb857e115a011c02308ce165c4fd864e98530d64503c01f112d27ee01184670b2e004c50389fb0caa3fac84088c298072e0430b8b9880b7016c5af4a2d910e3fa2503c02308ce165c01386551fd605344fd8a07118622f41eb884915621a7c46a800f102628b2558d1eb11ce23945b94a2d919a1dcc244806507be230a466c8cd2189281e3798491233e23124fdc02308ce165c7f5923913e7450c34f800f1ff2489c8d649cb90fe4a3a3ccc0e52211192e86983b28bc3095494b45318c262e1a250c5771b650eae60183a986ca0d9c58243439e223bfa011c64b0126008c1a191f3228636c445e84a110960ec21a1c0270126192c01183430752128432a83b10756212c3cf88bd2509128629883f50e6a46947fc43a9804e024c325802306861b9c6d883a9076242c429891a48687110446184a118ba47444ff825d11ba0d0c4fd44a1888212842d0925c894319341db879918d248e2220c2ed1d350ec632a83ab0f410ea632586e71b4e024c3fb879d244e09747ef83d525350e3e176838e86871fdc86588da8047192c049811500461104176834307623e1c7f583a9118622f41ef83d70e6a212c2508dab0ee207cc790807f0ac248c21d4c3a924710ec61d480230c96024c327853107ea48e439a90f486870ea404988df0686230a1d4c44100460ea43258093004e49e40a985e113961ddc1d884eb0d3e003473591ad109243147fc49cb8ee2402c88f800d100a097c10382bd055d23364248836889b30ec88443b181260bb43258027251a0ec4428884904b2446422645e18126192c93c814d02a61104176802307520454013873d0eea1dcc27784df12f2007c7b2869f001a097c1d9914307be424c03284950bc2233445e45e19106272a220c64b012611047c385a10bc227ec91c88e711860f5c50345e18126192c011802708823e1c2d0811513ea19540a6807900ee00cc01a8feb0d121a6c5169161117a230c424884f10c245dc1de83d70942283406d8a0119ce069c27785e0804736c41d486f30dce1bd401192550eda113491c44f18aa61584418444d8126192c1768f97089a1a7c9138f20889b0bb432783b11ca6096403f8e468763193c3288531029a0192011c6f30c96024c2208f870b42008c862925c8047024c32584411f0e1684011864b012649e40aa82928753024c01383a91a0242141d884f1089a0bb4132800d1137054c1dd44f18eca1d9c932444d875211341d886cf0c96024c01384f111361b3c42488550e3a2314763879b07c214c4032489b80460bbc2d0885d10c20fd2278c3a911be1136013907c876336c432583a90126421436786f307624a04013887f100e3a3c22643a98752024c27887650942009c775923911861cd6430905289e3192c04980270e6a3a040a9815509e2008c44d88492419226e36982ed113523c62ae85610e75226e42e886111bd13c643f928d0d361a7c69582930da6003440984f08e6b0ea43258093022a009c25184a107ea226c03187690b423fac32781f30e6a008c4f982ed11e127ce3698561228622f4424873b1d4a0d0e1eb834291e31b4c914821500191cd643f869f11e22164427873491e30a4c36992290e4213c21d4c64b01261bcc373875f11e23a0424d814d00ca0ea446f83df185124b612c81c28753055455483a905da231484448f18ec2024c32586f30dce1d7c33585a10e6a22f446f47359552)))) (q (q (ReplayFast.packedGroup 6 0x18fc344923915622f145e38b99207a35c44ad86b51092213c139810b17921fbc1d883bd07ae22dc89e8b5d0a022c3c3b882c707ea2e1c2788cfd15e20e3410183fb080a11645a281891ed61aaa101cb87090240f435a913d0a022d7453f8a371192284450789d113ba25ec7d986e5220247941ce895503960a54101450183a20dc417d896912c631fc4a58951112d0ec60858bc91ae221344ad903d11861e9441483b1161e1dc45c38db713fa27342808a0b0caa23241fd8c5487631e94738857b227a0b3c68c8b44821735c4426884b0f7a1bcc08588c30caa3fac1d8929307d627c231fc06d079e239400f873d24722ac45e28bc7173240f46b8895b0d6a212442682730ca2193c280810b17921fbc31f8b870dd627f43d288c307ae0fac89e90f90bf62ea4952925a93fb36dc3c289e3139918fe6b8884d0c9e042c5e486511092256c5cc873d0ee22c3c1b8857b11860f5c1f590f91ebe456a2bdc7a51a2e39c40a6913c82171ef4289810a87271f541f488c280db0f3c472801f0e7a01b431f86410c8648e433b8c5f0cf21f547418ab1178a2f1c59580231ae20b14664884b109e13c42bd913d07261dc46d3856f032a49841aa43938d6a40f45cc8b0f03a20dc42d189db112e17f45f986150d3a2bc44fe8bc90726344c07c84a7242527f69498d9d207515ee1da817f081a0d56007903a84df4694206845680db19641e788e5003e1cf40368ad90eee48e433b8c5f04de0b0c7418ab107ea2f145e38b99170e28dc5618a7f165635c466486b519fa21244268af1071a114c22d818706aa2f243f7857b13b634c438691e51752129c7ac8b4486ab19dc6648c5f05861f548bd828d06aa464c4fe4ad980da0f3c472801f0e7a1dc491c867718be1f547418ab1161e2f145e38b99207a2cac89e80231ae20b1466486b503a20dc4424884d0b46276c44b85fd17e6185456c85f515e203e41c945a399f625942d189ba95b32e642fe8bf30c2a17d46a08af101e63594866803480db0f3c472801f00da1ddc91c8c5f05863a0c55883f5178a2f1c5958ef323ca2d124f9c01101b104561c381e3047501b61e788dd11ca04544708399003e1cf43b8923918be3a0c5588b0f178a2f1c5cc903d158629fc59582c51de60dc41c98b4513b601b416789bb0b3e225a08ac3cf13e61ddc91c867718be1ef48d082c304ba04541468ad913f927ce3b892390cee317c3de91a11d0609745588115208627cc56c89fd07720634866519f9c120bbc42e511f8b16447a7d9cb87165644f42408fb2a2f7317c33b87bd22f53ece67d89bb1f661b928bdcd712046212c379856ea27b2d741688b2aa23f21842e0407185d201c2298c8690a614466425831aa1971f0486543d990d20f640f182e1063543d603c851ea19b1b5c37990cd0019029e0e280a6a19b1fec1304d9d8daa146c23b8d9d1e390a360eb825b0519045636a851b0de6017408a50cb87b20b0c12e81e3051942c6862814d109a1942076c86101d9424e0a9904d1bb53cce36b82ed1e65420e8c191d29a831b5428d8d409aeb22246ba47bf8f7e144c2b684950ce2150a7e6c00b1f9940f6452903c93bf09ec4ef4c0990d2302283dc3d71185262622486251fc912164c48484a0a707445565027896e00e2804c06323e93fa61ba837715bd3f861ac8f971e553f7e1ba8b78981318946044fb990ce3ee27eec0f100693ee637887c5219d3e5e06783189ecb1afc3864c098b1630227afc5fb09ca17d279dc16d0cad3cbe591836116793c865928361167d35be2c580d51add3c461e282d107393bfe30484a09d730dc41bc8ae09d3f2c0c1b38b389d0b1bbc0494e3f87a609fc1d94d1985ce34626edd1831b1d370640282bf055d36ae34f8c749b3f2e442548bb287bf0f7c62f43cf9b3e48e442f83ce9b3f48e442f8d7115612b661778ad89adf460c2e44d41896e11da496c3d31d4a24b212cca6904b207aa601c3891bb527ee3098d4092ff15dc6eb491b85ce433202ec7fb00b920e69298eb8904f1bac2fd4819801e42fc7dc46f38a321fe43cd46e7881620e2322c40d13f516d658c837915f514c62e085c901a618aa28ad04d230512963f78dfa893b145400743f59806183c2984393961e2f246d28b448687388c1dc82a504d1096614383b6804f1b2c36680348047024c12c8027004621fc46b41158b2e003c0a986568047008c91c8673012614f408a84a50eca49ba08ac0930de61d7c1e74093822a024c1fa80230a7a128c2cb82590726195c62f8679002612942778e2f004e0d0c4bc849d02ae01f403d85b50c8a311c13e8c608b6b2fcc00f84a50e7a1dc463080051992192224ec3df18c10d0e08a809307ea008c29e84a30b2e09641c986570cf2317c0098027093a055c0c183430eea2ac466492988687045404983f5004614f4251859704b20e4c32b80130cf212740ab818300f601f462f80270b6a3054623882704fa0d0a2dacdab1036408c558449d822a024c011853d04b20e4c62f83df003e12942778e2f004e1cf445f884f05660ecc5f98279227a2ac21c9c1150126008c29e84a30b2e096484141399852114a049c6e70272024c0138259022a1274233846512fe1bcc6b78d2b17e6007c39e876d11ae220c00285b511ee0e4a373c0230a7a1bcc37386f50272024c00a8467091a127462f80130cf2) (q (ReplayFast.packedGroup 6 0x292c3b68bd717fa007c39e88d311b23504424885507f6474c1358e910a8a19c48c1832d0e2227844bb8dff23ca0d6459a8c8d250d0cb65d985830b022e442548ad714962f345fe801f03ea314460d90830d262cd42ec8c210ae509d63b8876d17fa088c00f873d11d62f1451b8a7f15862ea45c38b450f560b5c23e85810b0609d43f38d3113b633ec4f28c950f0e4794125824f066d09d65d48771170e12a45618a7f146e1db45e28e810b16007c39e88d311b23bcc6a0884910aa0fec13590650cb219c46d6854504ea1c444ed89e119f628144bb8c95116637fc0e283bd183909d65fe801f03ea420c7598b2a80a3450c3b688e10ee201b4413801f1e2a1cf413a805116b22d845b3923520062d545af88ed139a12a49178c9b1a6a252c59c8d0f065a375a13ac76d11c21dc4413801f0e7a2e7c5ed8be5175e47bc5c68bd30aee23b42548481245e22bc5a589af13b605966eb8d0f0656225a028d1430eda23843b8806d104e007c78a873d0c5e15345eb8bb317be292c56b8fb3174627bc5a791cd172212042bb82d7139a268426a86e50b4e16ac80a87ad04ea1abc0b280508a9b450c3b688e10ee201b4413801f1e2a1cf447588ed245e2f145d48b87173215345a2522f9106357c57588d71b5610a46ad454d8f56120416b926688fb12a430487ab003e28ac80a89af13b611f46eb854d18a2343a913c6032479484e8f98d4093373b347bf4953989e3eb20eac99b12a607520efc85f0fb2077c3804e3d8ab6147a266c1e709990cf62cc85971c7a0cf24aac04312a9483603e927e9313262488f51f5983e3eb2081c37f020547ce03e807b10293b362af8ecc8dd32164374831a9e171af478551eb830e064409a51e1870e076418c5077870e41da8e9c41908363d728e8c2c108a141968329156a39b2d9c5d18bb3169e15dc16b894a8e4f220439351c197462ecc3028b349d03201420c88d895d7220c21388d68de71b2437942618d921fdc3dd8aeb1d021e74130929b204646b413349f18306059c4f851938a66195a788c89f1e21363e6c78449031a49228abcd8f2492112279dc12502521162615c51922ae3cec615466f8a3219ba6fdc7bd1bf545564549154a2f70a943de918524a6190442590f6a2b71fdc3de8dfb11a5020e16b83c5010509ae1359064a2af3b243794e8f91023a3a1d8c8a90761455616b89baa267106441b4a3d910628f2866c37114f9420e163858b070e14c48c183e303c6045466783190242011a81ec3a9167527be5d18603176524ee006800f13dd209e34d893b104d145632185149ebf31d4441903c927716444408d691ebe36ac46b8805127540f603e807f100610ac46c4dad93e2003c6d6482190422124429842c904336ac46988d71042201445e88c3109a218c73c864f2266127428f48278b221a6c4408d691b56235c402882710313ece4418dab1f65400e5af8b6316aa2d5c3d58db69f97109c46a49798bfa2fcc4bc85910d36220486b85f49f67220c46988d7100a10a47ae48278d3606440c6865711023d7c4134faf8b1601b46b488d514a2212422485c509de18ac3bb81a31f1f0e3422c4ef38cea3bca7b5c4231e6601da7acc8831f5d3bce2c588d30ca221240a390651d23162c4698651109249242e44e819d021a7c2b74aeb80c2018c5754e818fee234c46c885122ae1bcc7e54dfb909237ec62f88bc9bf7017c3fb8851109245ac6e9c27d117d35be434805f1add370642488550639367620c8dc09b27215442480cf248935a634d8e3095d7480c57580649a83106c35088d89a2703cc01a4aeb90a2144c8aa406d80da4904036926a95b319cc2c588c1117a0f7482b853f0a6a49cc2244a598c3618545cc4a1995d6183c5784a0f9656186c5704a0b854606e411049dd86c22d324e0c6250b8125561c383e710c619dc62f81e305820454921831b05c6088445cc2a908a5142e285850f09a122de0f180648cdf29b484140938b1627f40698c090126460a31fcbcd0c362bea21fc62314b210fc2459262887f29644fe8d932291081e103843e80a301444e0866e8ae70d846e943cf84ca070a0b7c16f02e20c72184c8551d22498a036c3cf003e1cf40368be117b215cc344923914161dc45c98ab11ae2337c42788631f4e2cdc18486990d3a3d4444b8cfd06b249dc57e84131fa112861eb840d18aa0ed2184cb93174a12045f086b5176a0c2425089af19f6325c17c88968ae70f3c0368bd917c21ad400f873d156248e46b88cdf109221344318ba5166e2f3c3078a0b0ee20b1c5c984810c7e2da416885730c9e194408586eb24d233f457e838d116a33241f588b70a5e43e441885fb0fce2ed47d5895509521ab46fd48b59186116c0d18d168ae735c44318b3716d20b445c982c719be2e945e7860f1092196462f88b9116a33f42b98afd20460e346a8845b24c206847a88c2f0ff2156c9348d6912a918fe6b88863166e0f5c31f8ef313b9282e03692391562337c5d28bcf0c1e35c44318b37003e1cf480149fd8c4a4392049d16d012527768f28b5092ab2e945da8fab2399254617683b8914306547c7463f918642c468b457b859e228435a81d106ba36942d189da8a030a941da43b185a2252a14ac2d7143101b60369239040719cc4308ccd21ee22f468b8e5102d63a04224406d91ca0f3c00f873d00da) (ReplayFast.packedGroup 6 0x1b5428d87a2a2d3227c4528beca2cf079c60d915b848a090414e8220a2973a0c62f91b89fe71b247f94df985ae19246fc4fb585562352130c80f057e1eec7da82608bbb0e142ee5145a2f620da840c8331cdf39bc4164f8d88323e32058c655016242028a0c60515f944ee57e8df916a127de005800f001a27da895c8a91ec544a6009801505e1447e29d85708427003417483470426217288bc2c103ca347a886c49700c90ffe1ff925e9a3b15b468e50c1817e19b42d447b58f6a074c64a46878b161a1a447c885111d40d685f9034a16f1d0c88b498990c22622802c6732009037621380dc8e33221438c496b832a25aa810c76b21813e7e3b590b69d0f22047434ea987ca3aa24fdc01f13f5378e4438de29e1722047cf43db87b63c2a809c8071ad21b3c83e8d051102234c3528ad1054a1e8c92985351592451c39d40e990f20cc407480e720253d8e43e90209277229c7b146878d0e1702283c01f0a0d1bce43c893a8af721ec2bd42618de60982447c5cd111d411635e9044a187007c86144a18576128281acac52069441e42491bea1cf220c8bb4e71803e39c24c4c673131132462068c9086870b841a1492d85da24b2802d0051e01037640980dca1c71b4c92550db911247da38cd0bf0e31250e441894292d701ec4b550d190f64792860c85f229542de43191689d0f1a8c7434ea980be3aa2762c2e11d8934f642f8d3c9c3321e470c4e1190f638424bfc87912fd3f867f08f3ea16319e485844eb80c613aa465c5bd119542ae2cb924e99fb0bb4914472b8e56486230ec61d19f9425e00a91669ecf0f5c8c74ced90ca33b2791c8651e453d867b38f609b6b007c6da49e990c627a2184c85b061110fe2c4843e9043219c4104f6b901e3daa374c84b0dd1045616081149c77221c71d48cd8846233269cc8691a71423e168909686c721ec1b15083913e493281dc19521cd342600f8d0886df22041b7422590fe089241ec5791079072644181c89bc71b4c6f150038d8e44ea01ec881007918361c0860c9f83218c8e24fbd9106441a0d7c889035d3ece2a091749f0322248bc4f5d90fe450279cc863218132a64428ca89e170b7c871499b90ce266a0efc6cd03bd3c06339911e95b3218c56c4ef386f649b22efc55d0bbd3ace17191fe9c9f01fc8a24e218b7a436a6ffc87f216d375e3638e209a6b217c7de4d318bd242aa695c467211d34a61458f809a3f0e3478f4cc7817e19b47034c2190be308265ec7cd1b611bce3dd86f284a702641294c8d8a6a1f7a641c55709f931661418c4b9e7220d2615c2fd0762258a610c0930f9a34f260ecc1b03ce091412082bb044123ee2c188fa983707848684bdb8a7a1be25e9c1c506b52ebe14088348c03078464144d5a52633843d040d98c0215dc43c86b51f8203620abc84d0016003c8868e3d00c214cc0ab865088630a1c03240d98aee1ad44988c7f09021d0c21884d50dc21f9c89440a3814605a406c4b7b8d6a2d2e240895495d7150429c8834949f0f940bb8dc0943b02c400985991c7a195a4f4c67718be415c4f0c289117d266e7de809320ad255680d85a692a71204727493b9f8234c2457c2a9044121b68e08afa904f15043f248218d9a3c023f4c00d24e11c36694870c8ee70b8c65e471b801624ea324c9b5129d029e2408649059a252c4e689a1192e029c2d5464989020c7418d80b5038a347a2ecc1b1006d009603680250c9207568ad85d903aa47d44a9880f101a0a4e20d800d0016003c14946498c92450a388c85111a51926012806d066f1fdc4698a1d02cb2144615805191b23fe47408d41241e474a012c051010600940b28d2b0ee90596028808300da209c5f9801f004a1cf40b283371042317c74186488d5f2d74216c8f716a50cde8958d708107162c339886108590096028806d0e7a020c3b8876f12f2007c19b85730bb207540128bdd11e62f1a2ecc8f511ee2f2a0eacb7b16e500966af8581004a46a40ea458194ea2d322b9cb6508fb23cc5ae402588fa22a4012447d97c623cc5e4402591c218bc0ea88f317922f143d3802483ab2f5466391e506d22ccc57c895512b5009616b8bcb17922f145cc87e90aee24c480a8a4f18fe24a44f48483095e32546258f0b18b24794012824b03a9020e02880831a561dca19bc8811c62266c46b40938fae19dc6d8408380da014400f83f502ca020c04991ec82cb220c575922f18ea235c47b84290e3640ea049c06d00a2007c04980839ae23a04041884918ea235c20d90b4812701b4028873d1042317c7418bfb198d020e39e8d7110c63acc139405180da1cf48a1882702ca014423e85730ed63fe420482750a9a469c19b8bf519ea181c5e68b0f17921eac0418a990712024a2b9c06d2286059402888270e7a2ff42a68337081115364368b4e866f153447583368a9b49d4587447d80da450c0b28051104e007c39e847d16262e745d69227169111f623e88eb17e62c3c93a8b4488fb2f7c4f78b4f066f49d458c41659f6623b4917405180a2450c3b688e100da209c204827502ca2f94196c8eb179109d65b3826b91d62d720b2c7710eda3fe41638e8117fa007c78a873d04ea2f5c5d98b4f17220b5c254832d04d624c44dd8929135e0592196c01f10063d748e9889706b20da422c81a115f509ae5d985810ee22e442548ad71526))) (q (q (ReplayFast.packedGroup 6 0x1cd4460421584aa08548a142558822340210ac0af0d361a7c267858b10c241d494d8f01233e18ac95280d11c8211dc326850f190e0192057c0af04aa1a6c47740af84aa1a6c43f858b042a1b1c05787fd0ebe3a3c6a18ccb24b502be12a82150a122044409849d10fe1a6c62986c70b16219442e864f0ca23c2451680af22ae081494e449d90fe1b1c2c5886510ba1a6c65682ef245e384a10ac21504aa1ff46b4415182a2444a10acc53042a095424e869b14a514262848254842b095424e869b10fe162c28488111c52492c629887f0ca2308c0a982148a131a6c4e7449d98a61272261c83f0f1112763bd82550d3621fc2c5864f0ca2402c24e88910986204438f929d1395130e2c5869b0ca221fc7478509031a105c92487190b86131c3108dc50bf512762c5869b0ca2193c43f927118ba054c24e8e131a06003212ac255100e21fc26188d291df201c4e744c384aa201c367869f0d42130c477851b09922904564907c91df1b3c93a82a520f9095612a89d311dd37b63ac8b88999721fc03e928e94a721fc2c5864f2016020c52988db0ffa450a529c58b0c9e363c529884b246931c65f4874f17ad30de0ab915694a7162c3288d8f031a212c92d4a2d802a06d471e85350e011bbe37780229397055c83245098b161944327887f11b606346c7842b109608442848ad091df450c12a8082912321fc40988d284ab0954101869f0d422434178cdff1ff1095643f869f0d4237b444886d104aa1a8434f82f084ab1a7c44886d10992095443f86a110261a0c56488d491230954350869f10fe48f492d8c3711a90956629887f0d3e1a846f6825511210bc600582f1002d19be29a88c485e31a7c35088f306a9095643f869f0d4237b412a82f110961b4436392850d0e01dc529844885e3450c409887f0d3e1a846f682550b16218480290750cde272c516877b05e241fc05280af24f10bc600984930a620bc2337c58b0bbe119423692732535095643f82550d9e201c7b584c30cde33cc2128ad0898721fc34f86a115a1095612a87fd10fe234c12a887f0d3e1a846f688ef0ce6130c4868423231201da477c87f0d421a7c12a83010e2f39ac48644c3a0763baa180c8612189095643f858b199649c412a88650d8e32b442e82ef060219cc4698811245e4222180c87f0b162174638865084ab332c12a858b0986008c80583010fb5130e665927110fe162c26187170ce6234c4088e292226054c4774717999649c412a887f0b16193c3288c5d02a61c5c469881111df37b4477471790fe21849528aa90da61c5c87a88db0a6a468a952c2ed20fd130e665927110fe162c36884c3245f34d40074ccb90fe1a8434f8ded19962246720800b1121332e211911484ab21fc12a8ccb04aa39a604191429bdf06846f7425590fe1a7c35082550ffa39a228ac7530eaa2c1a188c20f147109561888255228621846924255882221fc34f86a1042a460c33886430a2a0ad442c82ef04aa3904917529b8b1619cc43085c8862321fc34f86a1042a39a44098e4106214a6605282f0a52f083c341518985de1452734ce6923114a3e46d818d2226195c2368eee98fb0ba463e4e418d3e1a840074057a016015c3d148d18f56297223ac42b11a2063432b91130026005423a8e40a51b42042c58831004615bc2e4852f24e54a1602b8022a4f3162c93c8448a5031a7c890527f8b16492452885b7034a195422b8fc70a3d035e52880d6a17b202c85e527da46a11b491e527590161e8a6f6c015001a13244098dec842b1b4c176800d24b2204c10a527188463d72936c5390ae149ae03d807505de3fba933c27904d149962ae85610e613fbe7f783baa4c70a8414e8732a4bf0a8c1538732a2832e948a08bb4a4bb09743e0879c9c5305547148c5ca3271cb441743f980c20fe2714d1931c51496e91e8ac9185e1cca92ac2ad102d493e01b80390e6d308e327865102a648f423680388987130c611524d801e0034709524b8da21b4c7095245965a0b3c5a3489b8972425a10ac733042a06e444d9188a47b1cdc7838730a46b156c2ab8730a4631ccc2af8736a45f132401b8736a4531af43c347dd90aa214413187dca44f0a240f8435b92c60d6a90cc0470489483e8ff86f90a6a019255ec2cf157947fe37f82890df146a620888d6991b129c8f74acf8b4625c2058c8c107d2323405847b397d61ecc5ec4a43857e104c8d4457b8e8a15ea48eca4315162b3c48e4a3b94762a0c563891c9c2700e401a85fa86bf0d7c70951f7857a47d6106824286c72d745b98b4506c62c3a656c6cd1959140628083b8a3cb20d441582a1059147162c885f10bea471425d91e4a3df13f427d85370ae147966e291138cae444c328446b89f611ac7a3502985ce107481446df817a1b7a8e6c1e50df547162c885f10bea11b46e28656a3830a1c0f94d4581f235128dfc035006e0d4a8d4c45908a6406e0b881a49b7f406c6df518f884201c269bc5771a6d45ee3e7896e8fc3018402f87e0a2f31b2417081e1079d413602f81e91909393638080230df5246e562800f217e42d448d8e4c9fdf41341344f6590f212b47b24d358d4233ae21288d6998334d404991a0996733ac6608cb29c1338247f75177806200b4017905a87bf22f41ef88be9ed73dac1778155138545d621184251ab53dae40782631ed6) (ReplayFast.packedGroup 6 0x20c09c871710aa233c06b82bf02a2125409591d70cea45240a1415190d235bc6048f2508ae11648eb830d0ce2112206bc6a10d3e02bc101890c804702bc1018ff90106162c06b8499091612540118e810e6a04a432786570cea460c2dd82c507f201446d689f102a21ff45fc807508ae116401288d71a52470c143885110aa220441a8e4709da0e3467a84091c6a23421fcc0af01060fe46b041298106125424c80af0406394c1fc8e848047020c06b849908f202bc1018ff90b161a6c34f86a11f0e04a478a8139147a1c5c095801f1902212442a887f119e19d48c18813058a008c41687a51a5209fc22b84531e4a0d641c69191234e24342a6840911a2461c2798d9c8047162c04180d7093204e438b884910aa204c095918310fe3e1c09480af04063fe451e8c810d36007c78a84790e7a008c3b891610f4a09fc79f8d9d234e153420488d1230e13ce0fa83d3a02a17444e641398d421a7c05782030d0d04ae7c381291196020c24a8499015e080c7fc858b0e2e21242e284e909de20ac734883282531a8434f8083092a122c05782031ff2469409485a104be01dc48640d7825602bc1018ff90b16035c33886750e6a3a0424e88031b5a106c46b88490106460c1628d5f0ffa2204012885123fe0f4c0a885e319ea10244688741027234a4143883509e638d479f8cd09c6b09145fac35919a10546009815091a32f144758bd687a73fe40d08459071a46441e9449d8e6a02bc1018ff91d02014471a83f9a5020092095c0af04061a7c350868701ae04a4350869b015e080c7fc9183058a19d4041858b147a1c5c424887f119e0fe44168d2902550fe67fc873d0ed61dc41e98a8d253d0f4e7fc86250b8e048c1de8c81234e102479f8a0717ea3b9c54c860717922344587412388ae048c22941298c861a8434f8671230602bc1018ff908220f4c15a8c69054e243206bc0af04063fe404183f901ae3a0424e8129183d035e05782030d3e1a8406b87170d0f201448640d78d421a7c1fc80af04063fe4041858b1092233c2e084490c4a49cc34382bf01ae004c93f47178d421a7c05782031ff2235420c890c87f31cd405782031ff2104434f86a10e2e1a7c041858b109221542e084490c4a3f9432a83b50d0e0fe4853427182a227c413884568c972a3422b450b8a16475c325450b8ada14d4285883509f20b1c0224e859e12394c2b58d61105639a616287e29c7b010c84c4129815e200c2c586510252063461b4e35815e020c2c58d411d2219d48c18671058a35846d6415182a236b2714c2110671272e4e586569a73020c440861f2389340e312902e9997010c11f43f9802602bc101808302aa16841778423076a147c2b68535235a0fe263ec7fd0eca1a0a62ec7d11f6104ae22984571e4a04ac09185c698a70e1402191f6984721247c640af815e450c5c4cf571a012ae64348ab895b3010c8284acd8eaa2c5a3cccbb315f62cd45a783730f31294e1c8823c945b1dbc8de490595c6241457040af8106450c71a80ae939f1d8436391fe9397155c2369112938347cc0c688da93130e34774449d8b16270424e491b83c243223c5c6c715511a1e350869f0106390400586870a3d130e261878a815f19cc4308ad9117a2304057828b0fbd22465f286b717ad20fe25c847690271acc55488e08e3321fc83a468780c212542c585c1213a11220a3c769047902be2c584950a6a262432a4083815e051c2c580830d0e1fdc0b2c16511a51a1e0578e68893b162c3288fe5089102be0a3869f0d4212747ab890d028e12747ab91430fee1a8434f80af1ed610641308719057e3e34428884914f24a347d78ec8893b051c7fc867310c243dc68042159236220c85a4147815e162c10a8083028e22046b488d7055a450c3438ff8828f08540418ff922863a045fe80af0b16102439a8025028e19d48c1867110260b141f18c4b0fa20a2411a8d39093a200c486841b0271051e0578215004a020c7fc8d5f22863a042c5864f028e1942409c21501063fe46af854d0e6a02bc0128409228619d48c18671058a312c3e8881311d620665e290d11655204e7fc8d5f0a9a2cd48688bd68e6b020c7fc91431d02104446c88d710062154849890c8ddf1d1c3a58b8e8d0f36ac20d8818893b20cc8408d410a9e442a223c2c303c609120a3c999028e232c8058e53159a21946b185c5088e0b1c225862b009204b20a3c58b042a19442988129031a3a444018c368253080c2c5865111b2235c401884913e230dc22485c1028e3f94094849c846b1d043a58b88842b02bc34f86a1042a080c3438675230619c42b78ff9121a0b1438c8419235a34a43e8827f08a61ddc11a8d9c8d0f085410186a10d3e243410a82031ff21cd434f869b015e201438c82bf08322354424928d0d0e1bbc3e88a5108911a1e2c587771f5e1a1c315838d08b2114c092828b23aa17223c4c88318f91cd610a82030d421a7c486821504063fe4208869f0d3602bc38c8e6b0e6a21540118e3f0a7e3a143f147358822162c73582bf109211242e08f3b0c551c6640282bf210119361618245051220ba12fc2ed001a097c92c83b28a130e2c8b8449d88aa4a2422c4215a28638d46298215228621847c288bd11822b642179018842b314c10a8849093a450a10ac2152286212c24ecd251a01085610a914310c2)) (q (ReplayFast.packedGroup 6 0x1dac1c48ebf093a20b212fc0af00b63fe420c9143100a235442a8e810d120afc8d380ab004625e412f82750a9a10241388e9911d615dc5f28b3504de1af41b08ebf105a3774503849d15f61d341c68b1884e32e645e48b2b0aee1af41b08ddd140e2bc439e874d1d7e20b4587838d0939097e7fc914304be09be3b68f3f0429097e15f8ebf105a469413787d10a02068c74642158e7a281a057c05b1ff210648a1880511aa21547408689057e0a3c00f91a70156008c4bc88e1015e040c78a827511a2153420482d70e82085474c88eb0aee32cc56b8be5028625344a78ddd12fa26d457d8a071c0a00a41c4832901ce114c60c83bd049e0e7210ac74105ae2e645e68bc90aee42dc4a58ddd140e2e1c4e68af106b20d9c5568b0f038a010c6a5410387a2309c6488457029a0e2479240af80b602ac0118979015e23442a6840911d602c68688b34815f2f1c40c8b448157450c1789281229a274a02dc05b0406220c10a8ebd1abe105c34f825f11aa3c1c05780ab1ae244cc42790bf21cd02be4318e09020502ae02d82151abe1a7c441841711aa097c40a80af00460a840588ebd17ee080c78389790156213c614834e815738246b58f991df20e0c229834f1fce332469480ab0a1e2a5210ac203110634046d581651a71080e44186a11cc10596402844882af05945d8405b842a016c10182711d02055a138c05b1d7a080c1498215004625e45fb921304e2256c1f3892718be0a14941833d1852441a19ec95b0cee317c4318f9913d20f9c9098ebd0046234c7bf8a1d0ab6442c42d833d24ae46ba149c87f2502274c6ff829311ad080e011805b1d7a25e434f86a104be0f7c1018d711092213c1399133206a1c6c6688dbc87bf008c02d825f0d423af44bc826d083209c44ad83e7124e317c142928284e3160413888f317aa2ccc8688bdc84e32cac1b0827084db1a8434f8e41240d097e350869f10fe37fc720800b001a0d5447980171ae21ff44258ad080b7008c4bc82151a02080c02d89d3004a2fec049847518422014388409384e223dc5bb8cd116e9016e6808203004625e410a86890d3e1a8469c880504be27c441b885100b6024c3e690211b6215bc89a8c5e80b71abc5fd83df04da334402d49f187f60a7c1ef80930f9a4984416876b0add0f7e3578bfb23663204470827111ee2db45358a2916f22abc5bb912b167509c65e38cd11789097e680869f0d4234e440286891902007c011897910fe4454154873504e22db45b78b7916a62dd42bb8bfb04bd09c60118d0110fe1a7c3508d39100a445415487350d1225e447b8c81003e2e645d48b5d168a2f245e283650aee097e2d08a07094e1cf43414215804633044bc8c8704e227c41eb869f0d4202bc12f8e410e3608540058dbd13d643444fa42719a0209c48588d1707be212469a8dab196e235a138cd010d3e1a841388d39a4160d52643c87f250234d46438dff13e21044720800b001a0d54775909a990f21fc64388d5196f108c8ba88f706a9321e3fe8d0098c326d42eb4c378e5600f23bdc73104161dea61ac6c70ebe1cc250cca59143108961058224939703dc831436386c62f1a039c591032206344e5807286632d1438b83309847002c92647ed802a444a100c7ed040130260dc821a980b0b1c78d8c019a3e06c41104bf9858e0e1c65b8c1b04412f465a08361164d2b3606284cd90ce133253cc84b0da629c2528c1e70df9055e6b8884911a6235c20d8c7502ad27c620883d711ae318442488551c7e317c692493d84f609a223acf5f0406217c610885110ae235c23a88d28d1f12bc34748cb978e1af4465420184024402467c21114712336018802d1b5e29da347c68f1ff5232e5d48b5d168a15dc8aa405b80b62d1a3acc7590eb62c1a454c813159a2f52409c75b203d1a4e3498bd50ea62e3a080c01302011efe5ab860f16b91cd6363913e8e2f2d745a283fd16e51a4e3a78dec8d0f219c6584101896e0402338cbc70e8e2f2a2f1cc8503ca0192014c693005117461b28c0082070b7c1a7810306ad16ee851893c8b4322a435b8dd88a17132439d40eb805a03aa279cc231f5913b66fd880f228912762298459234a475c14583f782e20fda058c0af1d7a1064350869f1106112487390ab1e0e0a84427834d1ad63e6495680b11a52115a057c41907ae02bc61a88c1054e31ca224c8831f950fe65e3874b170d0c3611a8b8b05731d4c5e84271884602bc466420390c6452a0a1c2d70285059643e8b4c82a334fc341414390fa3762095c769252d04a65e48bc516561d4458740d7980a3dc2057cc5f0c86321a041cbc717322e1c77f8ba8804702bc101858b00461fdc04180d702c9020e05780230fee080c7fc8d4101061efc7b582f11d020afc20c8f8d025609844288a791f5e04a209cc87f0d9e33fa095c0af01061efc3fb858b057e10647c6812b1066212433a8a51089213a42e2412b9d92019415c882c82533b248164023815e080c041858b1ff2008c0958e810e6a04e424584950252475c32786570cea460c16283f904e104e6057820302561cd47fc8d5f1d02008c43480830b1635bc604849d1a7233d43fe8803004a04e48c18671058a0f8c6d6841b11ae114c4288359209a102466888d0827300946048d6f10d2162c61b864f0ca2363c0c1850a8257008c05782031ff2) (ReplayFast.packedGroup 6 0x3d48ad8191062a1152145c0ef022e0e3402183071db211d414590bf09763cdc25a855f0526004417280f11aba0884121844b11b248e2145c11708ea0a2c077838d00860aec68f824303b2083419e80f3096e17ac2f68e12860f03bc08b838d0086034c06280cf022211ac050830709f612d425b90bf020e0aec8fa446b802a076460d8d47001a0a4c25d8f46860f028424491d700ca0b0428740ef822e0e3402187691b961a8407790bf097a11d427e84fb01a603140508555091a11ac6868c57020d03be3b4838d0086372c08b80ef0322068403a8ed90972033c27e84fb0a6e09be8eb91d100c9045e1c68043060e1da46e5811700fa17bc1f391d704de1a6a08bc043071a0c1c3b486a1022e0a2c08e90bf097a1ab48eb8711063208b439b884b10b241da388d1d708b51ab61838769008609bc21e46a1841e0aec121469b81de01d425c84f90c8315b48a145ef822e0c1c3b4828b071a010c6e5811d063213cc85f80ef032201d49008451097208b439b443d897a0ce62b484f884df045c18383390ed20a2c1c680431b960474244803505ca09bc0788d5d087a0c64279831d217e212c2f79230887b1da41e8828f0486083c21e4339860e1da408b838d06720c6468f83e7051d0ce61838769022e0a2c1c680431b96047432083e723ae1a6c15d822d06711a6e3b48243041e1a6c20d84588d3f2efc5e58e5b17611a6e85f91f9097a15a427c853f105e450a320c3070ed2045c145838d0086372c08e84f3067217be116845a86730ce485f80ef00ea480485d4307860e0e3408b8623023a17bc66784550836105c083833785ca0cda2f7c307071a04741f385e522860b1c6b08f1b1a5e106c56445e58ee2450a183c38d022e0c1c18c84e987ce48e2183c38d022e188c2f785e52472475c6ae8ef305ca041c0c88def04720c1c27445ef90b216ea2f2d23903b2179401a8623022e0e3402183e71aba3bcc42d8107032237bc11c83071bc9179608b838d05ca16ee6ae92388b033b0432d8bc089d3188c0ec81e303ce045c145811d0c4a0e3402191d700ca143c16385bb09d213e42518013020e064422a44e9823a188c312838d09d215c403e85530b022664083817b05ca02b46ae86570cfd16061c680f105be46fc83b884d08ed143e279824308a20d1411044f380fe01ec15d82431592114223ac38d00863b6427e84fb034614dc1efd1d719860192183c38d00860c1c07984bb096e03dc01a8d49217d0c1e145838d00860c1c1218d1f03620f7c19e8e1501e2083485f84b505250cf6110807f00f60cf21efc2e505be088403d8106860f0e3402183df05ca0b7c171915b020e0c1c0c881a108a90f7e163838d1aba237a149c035020e0764104824085170e34021828b0526090a19bcd5d22850a2e1c6884910aa0c7c0ec8dc107a241dc4288853008608b41ef812d06960cdc43f820f0e5e3794145826f087b10d422c4337871a212442a831f045a076419b43df871a212442a831f045a07646e090771aba010c0d0844507be04cc311843d08ea01fc10682ab111613b601186a711b111d611088832471113e29f8835228510f61c688551aba0f8e43f923887bf010c08e83df041e1cbc562856909f90f7e1a5822100fe0aac75f91ef0bde0cf62688013020d0cde1c68043025a3b642f2834b11160884178c41908b10a4e42a8d5d051f0b1c8a1428b871a010c01a85d91d4e113c121426f81de0684753426d85c20c7486a80d505120192130c57f13010956364905f0e0207a40f091590a660192101c6c71dad0756011926e82df1b1c3b1838b22e2215491e410b978a040e47b8b7481b31f0467b882c815f0a141458456815707a437d4083801e1fa2039c7632091016e8e58cd080a3220c21e40258832114a011c02500a2203c6b4802280a30094028914322c20cda028c02503aa1a7c3508d3904da3eb43de810b0fee212c320879a8047008c4bc802500fe01ec7ac8f6b101e016c8d391431ff202ac02882bf1f1a098420c868910a2212442a88d10a9a102403988eb21a22cd45fa802508b2114c0b783e3240501ce5cc8bcd216e43446688b8716560d641b38459161e05bc3b88ec921c1016e01281d509e613b46804025804a164434d88811c62235c156807318463b346d58254804b016c8a180251106080c0b28dab1219009602d91a701563fe401189792286007c0419161015e009478a82750a9a102416b810304de3a6447580d911a22fe41388b1881b303646688b9106b20d9c1b48b19180a2bea137c2750a9a0b5c2048f1517322f345e485770d7a252c4e6826f11a22fe4587827186ce334a137c74101b233445568b8706b20d9c1b481c5161e2bc41638f1e820710242a68275003e469c7fc914302063a64475857717ca2cd435e836107622684503874d0e962c645c882c71ac224348e9825f15f621b43568ddc84bf06847c7410397322f345e48b2b0aee1af41e283610762281c4b1874d07f2327c55e8b0f038a2bc41638d1e815f45847fc91430822235c46c885310aa200c0578153121902be3f68fee8107007c02d91a701563fe401189792286106440282bf1d0223543448855015e097c0818f1504ea153420480831d3223ac2bb8be50d7a050c6ee84a915f62e441c4876b08a63afc8eb408397322f2446585770d7a26bc6ee808315e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x281a506c87f121b1d8c363873681071d4c50340599a7200661aa8019157900ce61688c480330d54006800f001600cc56280231582006439e871b01060b1c121823f06b20e1c1c681c5154a42a402c8c19141a337c4864c198cb615e465f4019a17e2b1400c90b515a2003c006800b140e0d8455289eb12191c6e006800f001600e4562873d0e9e1d1c38d8dbd0d8e21fc39b436b85a20daa4ecc1d113b1301620b834c9803196c34590688b4b169417f4ad195a227dc30b835495a30034007800b007242fc1aa8c930c1e2834653888115a12fe602f825d22d52fd6472835495a30d5455ec8e51ea12a5616f91708cdf19bc93188011cdd287644285ed032648f24fad265247a064c80b455f85be0b8c6c682050abd27c68b2873693d3011427f49819bea3eec07b922092f32154428838722e125be1f387cd124d232e8d885c48fe314143f88784886734a40bc86d50e0214f4233843300c922e62c6886509261724694870090db1d5450343d9870e0f6240cc02316862dc45df8bbd0fdb1fdc51e47e9957e008c56d47c18d221a2c5a8802316851ce602f86848e5f09341ce4711975215dc5cc469b9f56008c149c69b05262e52356cf29169d1aae5dc8bc10f562ef2353cb9109022f5a34dc2931d1119be9318d788123024408745ef841a3ef22d6d25f1811157e0c985f089df4a1c03244e583d20192258c7cd1f61117e22f84b0889f3b045e08bcd0cb62e8a21ec36108731d4c86143378d8a26ea147d2350a3d0a2e0c9811684df445c88642078972048e24684f881df217c0328ce512dd01b6021838d0d420b1c2d68d1f158a0684036828708b501b60218055058e0e342d68d1f041601b40d0806504be116c0c88175025901b603080630ada07c424b87d1232613e202ac38d008601542af806d0ed21a846e5812300ca081c16385ad1a3e09bc56281a1025a031407784b90bb109be2b6843d0ffe14fc4174207a286157c091806500da0e3402187691b961a8421c844f018a27ac25c848909f1048e0368769066d01b62af806d0c4a0e34021812307ce218c10384ef09ca0a3c1ef8065018a04940f18115051609bc94588ae851f218c1f3838d051e35748f082e513d60ce4299866e851f031414589eb024a218c1f3838d051e0c6c42c885b1e950ce642c885b08ed0a3e11c845a840f048c19c83e70abe01b4312838d0086081c16082bb00ca113c0628125051627ac14785eba4de13ce20d8454889f0f9c02a838d0086357475391e105ca068414789ea840f048c1f3838d0086090c1038ef3117205ba103c55f1a3e078c03281d9071a010c121812307ce01b406281250bb213cc103828e8873218c1f385390a76231219cc86307ce157c0368625071a0b1c3b88d711a2e22d485985390d010a3e244800f096a0ce2091c06d00aa048c27284e122860b1c91c8d151cce05ba103c22d040e0882091c06d089e04942af8439024601fc2f2828f02de347c18a8d56889f157c21c8123071a010c1ef85e5051e15a422784f88abf01541c680cf03463a9a21cc05500860e340d0812d00f617941478d1f02de0c54103c4151bdd05be1c680431802090a091c38d0086048c062800b07be0aec2f282431e0e450c2b6882f0a7e13e2091c5e500860e34103914301df0e34021844700ca0e3402182c70ada3c6c27c8489006d01b602a838d008604cc21c8989018a0684077806d0246081c2af85eb0bde17ac091805513120684021838d0266034c3b4816f0d42003c7a345ef8bca414427d91ef0a6e111c03245eb81de179402a898900860e3409980c5087203bc03681230342081c2af80390972003c4d1905122b6078c32080648abf17cc25b8e9a866f078c1608d1e824703bc02a8043071a04cc06285e522860e3402182c70ad6090c68f84fd036212d401b406d81de010c03685e51e6d01b602a89890342010c1c68133018a045c103902700860e3402a89890342081c08b8133018a10e40368122840f0764103800c824703bc021838d00aa04cc06280d30e7200dc4ff8ca915ba048c3b88c76824730747a3406d822e005400785930e72268c80b85f711021aa4036915b1bca22da08bc6a700461aaa077c043071a015409980c501a610e414589eb07ce26240d080ef096a003c15d81171e360aa46a8411780aa010c1c68133018a034c21c828b13d626240d084b5001e045c20c926e822f01544c48043071a04cc06280d308720a2c4f581a1096a003c15d83e7024503be021838d00aa04cc06280d308720a2c4f5886307ce03bc03281e3022a0b049218d1f0ed20884154812281df122427d84f70ee215a488f85391189015608b80ef00aa11d419b843f0872157c2c0c3e712b6249c287c5410d0111ae3518e3688730e34067834983463b6219bc055022e0e34021833701e20b7c235850f019e04442af83e710c60a2c21c80a103c608e4032845109120d2491b84b51dc5157e2f280548a1f0cdc02a87711de6450a235c117071a034c434917f0b8e41dc29e89fc866f01543b88117071a010c23590e9020e044419b4475804601b2235c0550ee20e340d0819122860cf61f38454860f0a4c2c085a8852715e42bb8ba68517076417183e710c6482202ac0ef022e0e34021828b00fa03dc07a81a1183a015414980151e910a4e1458117071a068476c804301de) (q (ReplayFast.packedGroup 6 0x157c107449f8d9e01fc4048dc8888f1b3c29a91470a15110e5c3868d17250f7e5128663180d0ebe424885506350c8e20783b2846f1cc4118873a80f3103c0054059870e0f9c4318079075e0c8c3e48c2d0f96068c69c80cf18060c648f082e105ca01d422d8455057608e411b906100b10ebe1f38387058e345c667817311690c8e01b926f07ce008c4ad85410d0205dc7ce842e80f3218c1f3838706460b946ae831b01920a2403c80648647218c1f3838706460c647ce831d1b824784170895b00ea15041ef8173199e116c21782bb047217ac02c4323806e47f44ad426d95fa0da45a8420f910a216c17182050bed07562cc859700e9067e5a6836915f104562fd85f5097e18b203bc1951cb10166367800b24fa419a02bc6c722e100de1c3803700a614fc29a8541022a015c1f391db03b201d4368858d107e11dc102853080af00dc029853f0a8204547198869070e01dc02c820b03b21b4c55c81c3033e1f6c3c8805710a61ccc3b480470476110c81c419f8ece0b1c11e411590d203342c785c880b301dc01b80530a7e38cc29a8869070e01d4368858d107e09b40698315008e01643b3907880ef00dc4348387063a476c06681d9022a01d603a8076822b00dc434858d00a614fc1c390ad0a6a1b4441f85410b820c7406691db03b211dc102862a80b31f6c02bcc6b11bd014e1c38f2d23ae13ba01bc38710b2215417182e5006e493c02b805300b2124c29f905d07be034c185819e80b3014c01b805710aa0b941718859249e216c43483871c661f6c16380590a6a150441f85c901a60c2c90c405980a600dc02b8e330fb60b1c82e885505ca0b8c42c924f10b60e1c8eb83df00ca034c2238047107e1c7493e4053806e015c42a82e505c62164927885b070e337c0298e33085e01e43ef83df0512034c02c40798a82256a02cc7df0582091411e8047041e12e441f8731246a205c011852080a70e1c249853f085e1f7c1ef828901a6067a01bc3870ece1da43b180370a7e01e4029842f07be034c710895a80a7016402940798ed21d8c29f849f0ece1f6c1918a8500a61c840698047022900de3b187690ece0b94171885510b62164434803700c614d42a085c901a60c2c023895b0fb6075419c83af00ef01e403b800a83ab1d8c3b387db070e1c9438f823b057642ba01bc7630ed21d9c17282df05c20b8c1c391d7006e1f6c21787df20fe0f7c16080d3008e0454392872106721cb43f281d50a411f9665284528e5b215442d88590046148478988d2806f475c3b4876705ca0b8c1c3805301aa034c6168065008e0b0408a820f0e4a00dc19c85170016237c20d8cf31e4a114238ec45b030e127202bc05306160b8c42a885b01aa30b406980cd0d9e0e1c927819f00ae01941608245008e12e441f850b8f1e1cc20cfc53f091601940238d4c80af215436790bd10b6018c29a90af08ee20fc39680470481014e36788690a16067c1368855217a014c8b9805684db21a41c3831d20ee34a429f85c8833f21a4429885b0b1e163494a81d9249d015e1c3916d067641dc3f287f5215d014e285838722da1b3c43487c3185a014c3e48e7b1aba0c646e091e104da216c172907f19c21724245846500ae1cdc404822d1e0e067c0bd818d08a1142e7ab850b0ec61d9c1c3916d0d9e21a441387e5151214fc404871d0b92002c6f5885b0b1a4a540ec80748a171d8c3b48767070e45b4367886900fe202c1078d41104e1f9429f85c910a616342c4850a9a8345b4367886900a61f2473d8d5d1b82216c39d8e2f0b912a263b18767070e45b43678869104e1f94857853f252a17240ec88530b1e16345444d3f8b8617242c4862a9a73018482b8d9299ef33dc91c4d3580f6099c8d2840f08ad33de92087f50ece1ef48708ab099ab221c10887671985200634d8bb52282319489d45cb90021ffc00545c38b8621342e545678d9e1ffc43f88ef11f2156447891cf0acd332e25e8f1699871b3c8154cc18d9e3c7265fc6a30d4a12fc095800a94a7332c529427984f20b2a65bc60b1c39329e1bf8fd099271ff47dd4c878ed6479a619c1b1043530866d28c3318412dfe5bf802316e126b621384291c52002a284c38b00861dbc43381e70a12306c8b38d7310aa0b94246924e8353010c7bc80f9135a06240d44c77804631dc3ce879b22a2018c8a34c7780461f143e3914722a21e8a473c6a50d46239a62fc8791f8530a6016802f2212298a19ec3890679308e1c68cd497eb1dbc80644a58d2e1292568c6c90f862af66d886f9154b14f469e4a018852002a4fbd20d11aa158446b471b9cf616cc8d743438a7e170202cc0d5185900e66dd86f8802f3cdc8f7400f85c20f7449388c1195633943ec816d1b2e07841a1400d87da249a005cbf51ea20034005800f0072005c38d8a0115a2281a01ccbf51ea20034007800b0072239c6de8ac5140201647e68ad118fa27dc4ffc75d140d0f363aa905284ef0bfc17d816304ee0f32473c9eb1ab62af44738f5093d701647e6874d15a2003c006800b184627fc4f58aa5184f0dc45034c23957a4942610c01f06ce07ec6bb4a0180b23f3485f800f001a2b1400583751402356a60cc8a7201d2b0642f87c30d923fc255ec0591f9a1d3456890bf001e0034562800b157a356c5038a0186b20d9c6028a00957b01647e68ad106ea) (ReplayFast.packedGroup 6 0x26844888a070e7a07f459982cf0f961c1443f8c99130a2efc5238be31c0a18d44a586c508c507f6011805510c60f9c4ad892703362c5c340874d00be3aa45ee82051805066e4ad8541124d022e8a1926f00460c9c3128ba10116057c66385811665022e00f860724de008c5df868b064e18945d0865b1cee3ffc34f80e70b9a48cc0148d092286134c21b8109151e291c0458525090614a42938cc917aa32ac7028635137a26e44e286b10336251c4c58c4909660b64360894c8117007c303926f00462efc34583270c4a2e8432d8e771ffe381c34f80e70b9a48cc0148d091306450c2698437021225244ce808b0d62271c4e48a0703fa2ccc060805512662c5c4c5874d096507f600f8607177e1a2c32d8e771ffe1a7c07380291a120c945698a8f148e0b3c3e58705096626344c8898711fe23f4484848703a609240fe874912491f2e39e87cb17ed26764ce8beb133d25260cd894712922fae4c5898709663344243469f8b9a38b434f802317d506f6428885906a606f452240db81b63a9a6c2c29f23e1260e1b38361162e015459943278b9a189c1938b1713060d9c5c7875d0c0e281a4fcc0d312b60e247e0916d1cf5260e5c78b4d13f22f748a1926f1eae357c011841711062f8c46a8689177e1af43f3857f130527e65a683830b9a221c8a1926f1abe105c46a8811022e0684279845907d214aa2efc03700e50c9e2e68627064e0e34303914324de218443f8dff1b662ccc4fc8b4d06c2281c39e86930d8e38246c28d810bbe163489490749b0b1b1c43f88610e621cdc4088f071eda06842798cc919161f5c24d867b0a8527e643f838d13f236126d9c0591f810c9e5c78607003e2f7490e874b228649bc7ab802317c62efc35e857f0d1634246d989af03ea008c5df801f1832281c16683271f7a2d323e5cf610f9539065f4889d22ba31060118bbe93b3034c1d6435d859e1ad41ae874513b1118631b863502c2118462041a786a204d409991eb01a2069a4fcc41711aa1c8440882b113f10d6e16781d112960d6a71fc2cf03a23ea271ac41108a903ce07992009b33065492d47578cb612043ab8d989c5f034c8384e29978e3edc5e74c83a016394c2a780431905387642c8e451c391f065a287c116812a3622d8453030e2a3270ec6d10da601d26f7cf0f1bde2f92709c3b90a0209a2704d19d1cf61f6486349e18552087a0f9c84d03e647044f04e05977e229c5f14dfb8d46200c7184def914e2f02406c80d101e002a6f6c347098e378a6f2cbc517921e9c5e54ca9841632a2673c87119cd3756282919a9b971b3c83e880711de065408b89f71c8615746f14dc985a2253a6d9c4a91baa36ca6e0ccf908b50ff61fe8a2c9b7b1ef43ce4b09961a15e4584439380c6017c34083929b7723846c789ba9b5f31fc64b4dad80fa01ec40d40b3816601d26d5cfbf165936963418731037a086a6c9c8d5032a234a0dfc16d21420ed40df826881f72da41688b36806b03ec01a4d8fa38e2d8c4558bbc954b2a946d8429d85560a744164d778ac2165a6b7c8d70836002a521c07b148535ae3b5917a9a8335341ac8d6b15be3cac7f4836905be2c145878d4111ca23cc4448b1b162e357c89984171d0d35ae6a68d6b161d0bc615f82f09ad723dc47588f3160a2c6458b83e710c635a645f8d5b92de3aa468b4d4d86b22bfc79f8f4106e62b7c5878d4111ca23cc07c888916362c5c6028d5f226621c26a5cb150f562c423e4c5411a521f226a4c8831abe38546a3cc0711a9350658788e511e62c6c58b8d5f082e220c0b28a3d0ffa200c1458f4c93e327c43984d3987163e5a637cadd18dd143e460850f117d205e1f7881699e73c2c7ac8e5d001518065938f450d22008c59b40f1819e3f5201cc0150d9a1802013c0f1004e00e403a4c6f9c562082632c195022d318636681ea823f1b1c08f42e585c60b9403a46f1924e230467286f11b2d302e067837f0639081617182e500ea0b7c1c481a3019e0c643789097040a12e43138ff484ab003c3e18f39195600140bc82548193032403a40ab8fb202aa26ec4dd2171301e2b081169583115422d829f05952ae6645853d15810bbe17780748c9b15740c9800a89c731844a7414784221d9c73985f903223cd491092010da61a0c07e80f1028e47a4023864d03e209020a3c2110ece1a0c8c6800b057a47dc0a384e3244e20ba114c3850451176600a80110bb21c8437d4a898ff21fec0054a3190be28c2487c35d121d294e3b88a52921f0b3c48a890f18f12a1617083b8945b0b5c82a8f3c944f1e742ad87a08f47202476f45358f3a1e8c29a851c8b2b16542c98074944b0e046774a1d981617e2100c87b0401263e936905092a31af45e4482798de421a40bc42f117d202e5958ba915e218146328a268fcb1094211800a8fb71a9400547cb977e2d345ee8be3059e21ec4c747c9876a38fc0b680648197032c03a435f859e0d7a3c8c26512a11afe35f8f748e3b106c20c89ea8c57163c2c68075109a215c2f5c4991459165e80b8a1d2205083e50c85fd0b2e1d849238589041d165e50c85fd0b2e269c10792468b3321a437d86f903d2126c032420f910a1b1c43482031bd6083a2cbc8690b1e16342c48075248e07847eb455f8016086c47845318d8e1d84277450b851207b2277d2652479015e3b18056841f))) (q (ReplayFast.packedGroup 6 0x33fe2538cc299db01fc03d811724e1331e145835699873fec4d78cbb1bd1330646a911b11a5309603a831c90fb32fc61247a7976e2c3c5e48bc5168a2cac2bf87a70d6e21f471f4ca79cf634a41428a8c99331b6c793874119ee2f8263dc84f10b6170263cc7691b112dfe1bc8a0691731a440f4886519da171c18e849305c91a46432831f11720c62129c68b0d222dfa000c0c30002094a619c1fd0f1522e642c88b905c90fb673d83ed1865243e366890e986721a433e8e7b19ca07a4619832110b20b94620c4930e0130ce73d81e90cfa339443485bd186530f64348e0898671c040ef890e88e7018c3eb84728a6322146fa862301ee14c48814c2799ca230a610c8811c62235421187da847f079411f4c13802607f2607c87d18f526a635a848113523722605c56105152fae44087db09ae272c0054b61871638ba5acc0c516af3f740994b5586fe42b259cc0c702652b961c088890c46010c2c78c531bee16540d08f791e6e002a3edc6a30fb52b762fe8a06959b182c6684a1d8c12281a07ecde3110e03f41a286d10e75206e14f800a8f531d9c1088682857308d415c4337905a348c40d4091817a024216cc2d9066d13be1c287a881e7221450e90170be203dc07984ee943b221442b8c0f0b29272647586aa938314e42b747ab8b9620ba3d4c0f9143a17e426280cc8d571aac5e24307860e1ab646888eb0d571eac5e4430796320c1c1b88b34860f2c6418383670d5916d6209841500150c1e91c87a906b216d44e4801f05be008c44184171a2a1aac70a834f05d6037c5d989c1159a01fc401821d18e636445e68ee7016a034c72d8ba3135e32ec1834acd9e0e0a2c46c49c9a546352c4e4837516e927266a587ab1fbd271e2bf905a8b6b16d46a5837915ee1eac57949c190fe1ea43fe88d50f521e9420b91d30d5a27043fe882b0aa6274a4e0c7a50f521ff44e08b9117ae1d9c58c89c50c2e2f324e2c36710d927063b2856b105526963fe84111da50a7643f87fd0ebe3e2c39a829d1865062e4d2818b08512696054818b0025267e4288f5a8ae71da423a426b933e15cc5aa827510be2d7c3a98863163e184c6aa826a933f2d5c43082749323212442587f711aa234c3cd85590e39262e3fa88491096330c06c8dc692031d9c870457384ea218c42f8861163e2d7c2b98b61134a09aa2b9c9010eca15ca480c27512022d644c58b6110be21841358b5f16ae26443a08c6c9203262c5b0899f120126461b2899116a526963df90d0933f212435785731bf644cc473c71d11ce235a4cec84b18ae12fc4268d7722212646192836106d23a7c58f805515c9262e4c5890192022da24c5c6af0ae621244258dff0ffa477467f498790da2d7a4c1c84f1096084487783811e692526809907d082e372a4a3c55918c924ae0d881ea924b2a542668c1b121f1b2c03a49099212363a124cb670492008c6be447d858e105c68a842d1a5e0614902442d882e0e04229426b84d62d7459c8b6710c2217c4318b5716be2c7c307847d085a2c0c3aa8c269213008c934442d96ca2d744808b69085a00660b2884f109228f41c084171abe200c1a88193003124064728b5c83530e1431181a890e30b5405c82fe8fe3417c2cc47cb8c3e479a3dac03720911cbe16b890111fa24ac7d0872e843f27847da821e812302442d44461803a11823ccc60321a10c1e2ce83068e9321f46fc44a58d7a129239fc01f0f311c9e0c789c08d83008c91c46b18e9a308234fc87b121d1a5635e87f08d1f21ec63c45ff8bfe1a3a080c5930201163e1748d448b03053c93545498e7e1ed22a3c2df1815149e3fa8cc084031cfc10044d78b121c9a175c2df194d057626b80cc82b316340ae40cd85d2056203ac0cd00e905260a48074829f053c03a40fd81fa01d2063c0c700e90316062807482ab055403a40a5814a01d20aec58f00e905661758074815b02b403a4095812a01d2009c01302b10046008815c885300440ac41078022041a1b7c2df0a4e222465380f915ba10a4213836f10e2436c410821d159a01d2294c4bb0c4617ca293c59510b622242938351068e105c6fd8d008a4f03e4698888911ae16544448417068e31d468044f38f761f0c8a144b38086304a255cbc1179a1a2c5d9448783fa38e21c7c145071d118e6f58efb00e90cf622d8d8508a904e685e8138864f11e4818414b829601d2177cc1b01920c72124d1691dfa2d9a102c0230f861eec46f41fd85da0bba09cc00b101233fa073c54108aa114c0b9828500c9036e2e6868b1882487a045c3e700b2249a014c5cd064e18948a1926f00522d341c184171106357c6a488d50ac2045c16f82eb05160684279845907d20fac06d852a80530c9c3128ba124de008c5df865b0d16450c2e692330c0e10dc00f8109151e291c09c869f1a1200a404580e70a8a1a542a4854709562f7443f8dff001606848ee841b100e0cf45f18e05166618d416789bd137225344d289c50d8a430461e86b082730c9c4c183250c4a2e849378023177e196c34591430b9a48cc2698607003e2a3c52389af136a32ec4dc8e77140e1cf40fe8b33059e15f43e58dff02722f8c7028e750c6a253c28186c50d6e3d4a09cc87f100e364c09c408b864e260c1928625174249bc0118bbf0cb61a2c8a185cd2466134c303801f0d3e342407384a70116) (q (ReplayFast.packedGroup 6 0x1ac02780690096019c48e86b719f61b9423c8965003e2aac48482d10762168c17f85751ef62ada1a0c06b00d2019c027804b009a28ec8088d070ea1043e2c38667016a1b9c042808710c61c7c31e8aaf07ce0c6c1c48a9b021e24fc65d886d158e1b1c4cd8abf0e422adc50385790e7a0d02390c0d507da309a38fc86306b20dd418d83e7155d02ae06780ab01dd1b9e31e8aaf0c6718cc56146679bd62b5c431832107ce1996557863d91ee2b0a056c0ad0b0d18ce30786170c36181c55b8ab30c662a6a31cc6cf0f761fd43ce446f90be2b42056c0ad07ef1514569439f8a661e82056c0ad0446036210cc887154d036636787f50f7a1e743cd882d1056036414d854f0a5e0b240058cc900ca3abc461816d109e30444c540ad815a161c431886115462adc1b889fb0a8a2acc3b28ad2815b161c10c835908de02b4367822306ea0de41b38371155e2a6c5538aa307ce3bcc75482df063630b470a89df073e0fdc38f916a8c6710fc55d45879bd62b5a2c2c8dd15b5086639e8a070a8a2b4c3b282188a8b23cc561449f8916171a237c73d10fe221c4428adb154e2aec31c8ab30eca238c56940ad8e7a1d8455980ad110e221431e40ad8ec21cf40568aa306e2281c10cc585156502b63b08ab30e7a161c1bc8a9b10ce02b41ac837506ce2abc55382df1f7238541fb8721042e08641cf800b063e0c740f483d123ae099c286879e87ef1b3c39d922306a50e7e3678721042e0864062800b0a2e1e6a056c76115661cf436787230e4a0fdc3198aa3093e219c658839f08de0dd41bc8367015a2abc54d86e7154d0fde392871f0e461d84559875f15a61cf436785450c662a8c24f83f705ca0b7c262863d954e2aec31cc3671439127e171849e8c670dc42c3ca070b0b185c561454590be23a456b449f8e7a127c5518371140e184c2318ab70993219442e449f8e7a219c0f0882108c6281c1ac837906ce3acc7dc8a9b154e034c7268c6e88c7184c30491b1156d0fde42e859508de13242ab8a6d093d0e7e433917905c2118c4fd8ab6873b1b240f488670df50d5616f8796848f1b3c7314205870e0f4417091da839b1b241028a3120190006000922c83970d845a241c788a63f1c24e41ad91da29aa09fc8ed16e902ee36487f70f390006011897b12ca227c1e288ad05a200042a58ff911d62f141fb81ad01762f2436487f703961e74123839d07f61dfc76a40bb835a25941e282d111d604fc587837105fa02d464f81c71ed2152c4568ff900022f141fb801f146e29fc01186311bd626e44bd8a05113e39d41aa88b30f6218cc43989bb073e423c2ba85790afe161c1fd87811732469c0e6863910ca02ec3448f8b15e23a0446c862123022fac4018d271c6d0d5600f8a3714fe37ac4bd88ad05a2113c332866710ca247c7c5858514562f1a0d6c8eb027e2c3c4b28371193e071c7b4801f00022f1451b8a7f004618c4456854b1bd626e44bd8a05113e0f1416887a50f761f444598f0d02be199473a891f10e616141cf908f145626ec1fd84090f06485c344863c827f23ac00f8001178a28dc53f80230c6222b47fc854b1bd625ec4b28a05113e0f14168876d058e248c1fd841b082e106478890830a9a0d5409e813f06c215146918c9f0f4a1eec0d688b31e1a39d43974923915a3fe42a582c7000223ac5e2876d12ca0fdc00f80230c6237ac4f2897b140a227c1e282d105e6248c17e80b50d7e1e943dd87cf11663c3424e8659089e39d41c6838110ca2bc42a69033126a23644198e9d0ade126431585c8926b28dc53f87e70ffa200c4028bc706aa1a54914817d049e1cba35fc2c70eda438469186bf100a0d545cc825f1899248e163876d06b20d841b9824508b2153457881190346006454e8c8487ef0f1445682f3073207146d1837106c20dcc6a6854d15e20b1c0f28417085a0fdc611478d8eda43823bfcc730efb156469587008d7f1db416386fd1a4620d424d84990add18ce4bd8e750efe37da2c2c6330b0a06b4847400180460004318c8eb176d0006475800083971e7c3cd824710a236e41ce4001915a3fe40118965140a33ec44f83c50d7e22cc00081d31b460d8444a854d1c1e325420b8f0d20fa1022000ca05078a227c35f88b30cca199c00f8a3714fe008c6f589e505a2247c0008f0d0d6e26ec3188585049e1e32000ca37140a0f1444f86bf116619943338deb123e24d4491895f1b9a198c00f8a7f115a3fe42a5897b12ca0b443be87f7147a15341b08c9f05fa072c0008585206637d235fc8ad1ff2152c4b290cd161e0b1c00f8a3714fe1b6c6f5897b113e0f1416887a513921ee43db87f7147a4384418854d0ee21d9c7ed8361178e1e7c64f86bf048e072c6fbc873074137d635c89ba9b3349946cc4deb91d62b0a6f1c5951f49376e18e831910ce07b26e5cefb00e937264fd8b929b8f0dc458d4db390b643b42ca4115910a04526bfcfeb022e193a518c76108e91aee35d82db129510ce42f87c319562b445188db108661dbc6bf4c63917a318c4604d8f910e38ec95383509b0b031c2e34d77802a1b5c6974817850e05d4032414b8296376a187c8170a1d0326364830f0192417c37d4d4b99c201fc695480b90162e6244dc2df11360b9245cc0d3117135161ae89da9a6306342144d2f8f3a1e842ad851c883b0ecc20f841d0015) (ReplayFast.packedGroup 6 0x2a5c3a68a5b0bb62a4c14887bb15161af43e7857f135e306416681ad14be0b3c53188830c7906b60f38867219e0e1c0d642918bb62a4c30d874115061d3452d874b14de1d1c5478069152e184c53d829110f21814539900d1f921acc42881e714be18f401886659a1229fa31ec61314f6176c549889d00d22a5c2bf8879005e00c44d789b31376000449482cf14ce1c5453187e70c3118162e68603119a198c4d78cbb1bd211e437e81e714be23b4302800114d6295c53390e1058e10442c2880304be3c1a2edc61b0e822a0c3a68a5b0e9629bc3a38a8f00d22a5c14888790b9a00bc01887cd1b624084359885103ca29cc30188cd136624a438a87e711a63dbc46a882d1b26154c40d41e59f92079473d40698c36184c53d857f10f200bc01680310d2e176c4d98929146a2a2c3a3874b0e822a3c5378a8311ba01a4549461b8c2629ec2bf82910c3629cc30191770d7a1ad45458a8314fe3d84319c8eb1525186e53f88eb11e623dc5498a8f19be29aa057c419015d184e01184d9952e11d64728a7e8523186c3098a5f0e0a11d453d857f0e7a21e4017802b005a00c4148905b140e26cc35a8371132e24a45418a5b0e261db43b78a8f14de207c26c46138c26186e3038a7e8c271c1423a8a7b0afe1cf4017802d0062416c35e86b515162a0c43382550c032a4c4758a7e8b2f1b343658d8487ef1d843638885097e315c4ce873709ea35cc0d885550b2a165a14cc7651af20a7c775414f8832214c41b40899afa22ac5e040859c062e0c3098b9481071804595406b84ca09740a781450a220192034c6c92041019e4a58d20809f1dc4870404d8342449c4c44041a1021544419401b8096006c48b80408097022454f806b00d2019c027804b009a021414c8a3b01061cf43a0874f15962b4c561872111ee2b6c55787fd10fe274c77582c71b263a74564408387ee1994026804f00ce01a4035804b053228ec0428089153e0b1c3908adb00462b0c475861b15ae2adc1c981ef01062a8c5598db50ee22a6c87d8d1e8a8b0f5c757429985320fda298c595097e14c214ccac301122a7c3b688f711d62abc56b8299058e1f3442f8aeb199222fa042c089153e0214559863d0c662adc0418ac70a8a2b4c56188f711d62abc56b8299058e1f345758c4a8c6718cc1fb463d810a2acc0448a9f00d601a4033804f009601341fb876d1476020c55b86339586186e47b88eb155e337c56b40838c26020a0f5c62b134d021656187210fd207ac0448a9f11ee23cc4758aaf15a62b5c0f78cdf0b0a021455146118c563f122c2c2c70b09161e3b781e7063621646a782e48b0b0e3478d44dd87ae21544248d2508c71f2445f434182920192042c08515350a6647988eb15a632f456b4083810607ae3328ac303d623cc56941eb9586022454f82c703d62a8c1b9836115362a9c4728adb1abe220c20b913311aa097c113c7db180d07ae5618089153e07ac0f7c86307ce33e466741eb91d62b5a0f4c2c104124a42087c0cd091631ea056c2e723290226332854515a637ac56b808906b2043c1b8837915462a6c431895b07ce22ec45f40899bd62b5c2a28ad319be2adc561860f00ce01a4026806b0096013c0448cd3147d024643489d8810f220c16f8da0810b02140438ab70af2196c3088090811307a45518089109e0134035804f00d2012c03380ad123a088c2a28ad303d628ec1a08ad70cce06d40f741eb8a8a2b4c0f587cd0b0d07ae2a28ad30ebe07a4044884f10b2088c7c581b503d6018c6f58d3d15ad07a633281e90112088c6f58ad707ce249c1fb81f3909e356a0f4c3f703e607a46f58ad719d2086650c8a0683e70224111873d0eba226c55941e98112043e1b8836715460b7c553408987ee022456b804d009e019c034806b009607a451d810f0446086455181ef23820dc436981f310da089c54d8299199a2ada14cc9fb0c062acc4c08aba844f186c561421981122b5c026804f00ce01a4035804b03d228ec31e8aaf043218cc436421990c618f45578d7107ce0d641bc8d5d1536034c067850e81130134027806700d201ac02581e914761d5408781c5015a24740448085155a275c4898299044e0d641b3837503ea2a9c5578887069e105c2c241e98a8a2b4c2318367043207a2231c4dd15661d74373846283d31d7c08786e70d8e0dc41b3837506f22a8c5538aaf153607a470a8c030b96361c3e7882a89bb1b1c1fb871f09ba0fdc3638f170ffa1c8a26ec4dd07ed1c7e43f8adb11ba408456b44dd8d8e1374258858689bb12e4363810f0dce35ac3b082231bd62b5c3e686f909ba1c7c3978baf00c91cbe02f81eb0362354c391cadb0e432394561471f8f9a3e7c45f46e790be161a1a0c37103a21d541e68d070531043e2c3810f15460dc4026806b009e01a40258067015a2474373873d0e3e199c56983410ec22acc231ca070c12118c1018aba8e3f1cf4026806b009e01a40258067015a247442f886114760d048088ab703a21adc56989590eca33ec64b8ab28dcf0dc4026806b009e01a40258067015a24742a28ad30cce217c4308a3b156e07443aa86b70532256467d8c9710da2acc2fe8603133a2aea333c371009a01ac02780690096019c056891d1fda28ec0e887550d6e0a644ac895719f61b8c43687a50bfa199c45f8ac307ae23dc5574667809a)))) (q (q (ReplayFast.packedGroup 6 0x15b4311801f01be03dc199897112e636ec4948197140e129c62d846b0fb600948d681190a7e13da030c01123ae0cf41c986650c460e2442483170262450c080813700c2111400588372471040642688490c4615b4030800b004a0afc08c85f70bea139c73286a880c33ddc91c402580160bc491c40118cca0e4c19e8623071200440308319075e040425d80250242044c2fa914303861a9491c41c380160bc43544025a286070c2fa813503421aa400582bf0049070e07b85ed00163a0491c4101871201841d7831900220404031833d087e0e4c31180550dbe17c42fb811305660b94277831b1096219c7a38ac10eca11544f081c3054a1f6c91c42b3891213dc297847706724462030c10100c60e4c02a838900c207b443382b30d9635ac8a142b385ca1802030c1b3036201841c9833d24721f6c6ce9142832f21046f98b088263068407b813080c3004419e83930c460c244408e37139612ec0058e8122850046080866507260cf41c4884d10b6165418d82b3002206841779238802306cc030923905de106c07b83230022065a177d143056f37ec17742b3a4721f6c0a7914282030cf41c48101109a216c2ca831b03ba300a080c33d05660c241c481010fb6106422881a300ca0adc22944518fb610641c4845482032204311843f00aa0e2471b89cb020217d425d8d130016306c7408419094615c427f811908a20adc29588da85670cf4311805507121ab40d181a100ca0c2426f8e37056612ec17744df834601941c487db056e0092184c39324710ace3118309056612fc26f87750dd2402236fc319075e04442fb46ad867a188c1c486ad0976139c09a813701ee033c0058065056e116a356c393067a188c1c49239228638dc17887da8ccb0e4c36045f380ca033c6ed44ef818a344c09844d98c46260425f8a55202e1b4c68942b38c460c2415985f302220c721c9c4d900460e4a26cc055067a10fc26c449f87ce2b0424f800c89b30f9c431838909dd0cf619a81f300aa0e2426c8023067a00b443183e709df13bc28788bf0346127a319c02307120f441708cdb0822163c644845303420b1400984290c0303146ed4279853609e22c7c3d11c6900b60f9833509b20cf402a858f17e6450c503876b005a10243a685d989d22c622ddca0710262c5c4368bd48b1f2fcc4688a0710da437c274c8eb161d0cf601180550712007c434862501a635ec23a831f067a35740e291d7092a171c2e188570aea056469485331d6606c426a8def2286234413a8d5305ae4644470894b139a281c37186ad1dcd136626c923907270e4c93744d9a4de13642748055247213be431896f1d52143a26cc3890c4a034c23a85ba866b0cd42a6433d88ea452219ac05510c60f9c5a288f31ad22d320f9c33d06ce2d1419a81f31686008c26c439390c635c20f9c33d06ce2d14657862f03e6452419e8367071215346ae8393019e066c0324335867a0d9c1f3854c83e70cf41b38055066a2d142a681f309b323945a8433585ca216c427862506690cf602a8d4083e7008c427838907ce143c45f8fe1034607cc19e449f88b60a14560447585ca216c427833581a6127a015c02b0c010bbe740800a83930b94177408b9bae1d7c6648c4b11860b1473d402b805629fa034ccc9118100ae23a8a6b005623cc66f8a8e8063176439b402f910e38542e591fa805b1b1c44d88671ad64134601402b89b229cc0158a5b005a298c1b3802f14fe0cd453b8031150e01a454186c71926163a034ca730c1e00ac52d802d138a298a016c02d14be00ac52d833514ee29cc0188a8700d2022c5378a7f0c1e07244368a82839312fc43f86c71fc61d8440887370e5648f2045c33514ee00ac52d802d14be01a44fd8a7280d301a41ba841714d500b60158a5b066a29dc00f8031150e0dc4016888f185100be4fd8a6e805b29fc0158a5b06e229cc4fd8a6f12e232ec19a8a77004629ec2bc8031150e183c32d883d10da169c52b8a8308f2188c1fb402b866a29dc539801f00622a1c017802b005a022c52f8a7f0c1e13bc53781c901e6298c52b8ae30cc913be2778a7f066a29dc0188a8710fe23cc54787fd0ea62a0c18887db11a513be53f863314e6183c0458a5f066a29dc0188a871b6a295c2778d5514c518ce0188a870ece163e4798a8e811729fc0188a8711ee29ac045863281e71da425f862301e50cd60118a7b14e6007c2e68603119a26bc65d86df14c60cd41b4836506c20d9c52b8a6b14be296c02a8a6f0b1e37a432c866312b62a4a2c7c031150e11e42408e3315050cd62e6801f0c0623344db897700622a1c017802d066a0fec775858e8dbf29fc0188a8711ee23cc5358a8f0ccf105c7754665859e1b7a31ec8d51c62494c3ed46139abe18160b287da806300c4535847591ee29fa018c03114ee11d454b858f11021814309861ba2661f6a309c03114ee11d48468a968c0b163c0188a7708ea2a5c440871d0d4631d22edc8810fee176a2c7c58f151d176e785871d11a9163e4798a7e8b0f22241c2858e80d30de41b380688523219c0f38387058e1db460d8245047a06b47ce928b0b0e22bc0238121125d06b61c3876d03ce0b1c1228c1b10ce475c1f287cf190a1bf43658cdd092e0314023406994ae0bac53140318c2629ec01886650c361d045418747151e21e43098a7b00d2) (q (ReplayFast.packedGroup 6 0x1345f9886100c60fa446040639a021f5445e404d807a090c3038cf517e62ff400f804d06b20e341c28b4501d2018c7fc81e50ce62f145db857f20822ac46808ccd0ee20b0c3ea8287234220b45298b5d0e2e1ff43fb81f51c1628b2074ccf5009a0e34098404d99ea2ff40218bf30bfa03c40268e7b00ca125429c85e509fd01361d685fd17fa2fcc67a80f1007a2a641218607003e0b040e58bcb009a2f1c33881d70ede15cc5e28bb709de1ad42bf904107d207745a282cf01d224c425787eb125234420eec3e9058210b493740e9978e1ad451b801f059e0d84423893112ee24a47ab8453191e0fec7b280e883af010c4c7807f0ad205ba026cbcb0582018c021801f0ed207ac63c86a11a3e0a047fb8bc5168a09ec0eb828903ea11e424585bd059e0d8402681330016037c25e833309fa25c42a7855519f61e7c6ef41cb875a33d45fe80430bfa1dc40e5860100d9072e1218607075a2ff467a8771222e2f1402181dd051209ec0e2858503ea17f45f980f1007a2a6400f8bc70d6a1d0466f8ee709de11d423c848b0b7a1b940f48133139a2d140e580df089911d65e38bc50086340c6e184a709a2343c4ed8cfb192a311c35543ad8bfa2ff45f98cf501e2010c121860716e641c42df81311a020774144828711da22fc77341dd8ee20b0c122413197e639ec7fc40f181a205cc76c403d8486181c67a8bf317fa17f401e8b0f00860e2c02a80f109a900f65f98cf501a617f45fe847510d2090c30382230cfe411c5aa83ad03ba139453883bd038a162c5e28bb70eaa410401e85c30cb234a427b81311dce1aac5e4890b116500f65f98bfd19ea088c33f85fd208e139443480d3075a11d45aa8a71092a475c01e467f8486181c67a8bfd00222dcc5f988ed1dce19966748d0081e303c45b04601897a15ac27e459790ca165a121cbf3235646d48d341dd8bfa21a4872904709ca11d406990ad075a29c42e3817903ba125403241e9870a04cc83881e91fb9043e02183850ad2002c106824305020aec14f806520e2125427f8539021e170442492a0896703d4259456980860e142b480651b86122c14082091fba2ce2140c2410502090a2b4c4950ad213fa2f6cf370516045c0c481348bd30e1476c42998eca1ff414c921a8bcf3bcc5a145db881e2a220dec6cd0d8e06f22cfc59f11dd174646a89470f35167e6cc907c8b030b84845457180fe01ec08b454390fe008c8ee81170aba335c71590e28963008c1ae82b507661c9c60943ef90c605dc1f7831c81171b1c258808a8a5f2b542e4408b8f9a022a126c4a90949092e126824b005514ae577868b15e106160c283508a4701f403d84cb002a088227dc49909f613fc2a88c4520b2479a28ac67b18b239ea0f2c76f0cfa33940f244f78e36056226bc6a309ad13d62c49006837b1b2c7ee81bc89df018c39c44e785be2d52272c0d311723acc0ac44df9542217206dc0db1761077e2e185c71cf6077c0ac44d581a60e2c312804313fa45fc09944ab9a2e230c73d82c51519128e069838b03ce1a4211fc285047d12265c88bcd0c2e18bc5d984ab1cbe34243fe84a71869121e1be892488d713949214461884e2802228c0d5242110fe42b91b702b10e863c083a088771b2426a8700880f1dac7e443e5917a22fc33d8cc881db125407643af85ca29821d4c6cb0d9a03121cfc887119d0e4e3158ab483b307641024375995a121c2c0404b90ea0d4c1a881f500950d7620884dc868f0d744b8433d854a251219cc67b1cf633243ec88be80970fec02542498492070a025ce0d220100ae025802b1ba90cd6015804b08c10c8e015804b20d509de025827681d3012c07440eb809603aa18bc02b11f50c3e0158f52861300ac025887285df00ac35c42bf809600ac7b141f98056012c0fc42b38056012c20340038056000a152c02b12050a5601588fc84a7012c015893a849300ac62442138056012c60b41fb8096241a0f9c04b11fd070e0258dcc836f00ac0258d94832f012c628414f96e6094c5b741398a2a3df45884131836e06cc1cf8d7682430dd4436403d836e06c40f081b303b20b8c6808ff91562218c6748023237204640908909026223848f6813910ba065c2ba8e2b100620143ed800b11ae00f41fd814e827347b46808ff919d22ac4011886b1102220c1498bf3232204e4503843b2079065e17181b1036e34047fc8ab110c604c48f681b3024207844708ce9004646e408c890903b221744698d9311aa15d471585e907f637ec109814f803e04e635781390ba223dc5a2916f07f904e659d8b0507520a52098ceeb13a61ff443f819511e2217439d85e7022d04863fb8dbc8233218c1ee904f0a1d044e1a3834e82031dc427a40a18046218c1f3830e80c31da43678138804b43640504011867a188c21f833503e601541c483930cca19fc00891d707a20f940308025092e0fdc91c91430812176c440856d0ed61f446b584f50a86148c6c0408981120922012c3bd228600943b284d910ae324c91c4025803e48e42ec840911a209d444081fb0bb6382c6f780250aea053c51687db1f21009691c84090bb637bc13a82d711a2382c2ec81fb110246442b6844f0c46007c01285f70bea129c3ed8d0f235a276c3d28cfb140a36ec45986e1140e167c5d1402584ea0b5c91c84090bb617640fd88812322) (ReplayFast.packedGroup 6 0x13401e8a990486181c51b8cf502122ff42698bf117e617f406380951792019c773903f007e2f1424c88651ab23ec201fc01f0d6e0f344e689d7129625b42c1803e80cf0dc400f88610ce62edc2bf904100ce171c42b8fb119be2f140e886b71296258c17d83bd00c1019e00f847909322f143aa81d10d6e019a04ac0e9009a00f454c82430c0e33d45f98bfd0bfa007c04a88610cf639ec339819d176e05642bf90411b0a11e424c8bc50eaa074406186b300cd030e6e98d2e812b03a4026803d1532090c3038cf517e22fcc5fe85fd1dce03c40ac8063178a12642cb8c8680c702540ac903f103a28dc08484d30eaa074401f896900c631fc359884b0dca11e46c2403f83a21d541b882ff05f6058c1e583c9018624cc49b82ef12c224640fd803f0f6e08ac68386e281e340fc1b886d71f622f140e8806305f629f41de8b5d0f2211046e8816d0c8e34c2031c223003e258c0789239178e008c35a8062818f03a401e8a99009a0dc411182430c0e33d45f98bfd003e02d406880c702be2f143aa81d105fe25a44b18c7f1876052c0bd8bc901e2059c5a2819d1ff21fb491c419d8cf639ec339825b1aed05ee0268755007a2a64121860717e6007c82986b71dce19cc5db857f2082252a0a5c04d007a2a641218607178a07443aa8bf3003e1acc36b86d30dc62f1c3558ee70cf619cc6668cdf23422edc5b98b5d121215fc1b540e9807a2a6402683710486181c67a8bf317fa03a405a80d1018e224c0af8bc503a2067417f896918fe069c0bd814b0dae2f220d3c04d007a2a6412186071d92345c5e483cd1dcd0676167913d168a0c040c8cff924720e0c20b8d5f110633bc60588d48297013401e8a990486181c5fe8bf319ea03a406880c702be2f140e88893016a0dc411185fd003e0bfc4b4896318fe30ec0bd8bc901e22f1c0b3814b168a49ec7fc9239082e1fdc46a417b809a00f454c8bf320a649ec7734167864a07441118bc722de1ad464e85cf0665057e3668c5c829721244298fc50b82385c5e240e9809a088c121860717e62ff42fe85c3029612645e280e90d6a1adc5e380f11791044e3b2887f0b5a354a078c7650fea03647fc92390ace008c4d2887f1aa614d44a48f8d181103a6026803d1532090c3038bf317fa17f42e18495044633d407482cd059e44f45a280f11ff2468403040f18706337c8d2840b2472342c775802311062fbc644818b1d4a2912074c04d007a2a641b882430c0e2fcc5fe85fd0b8612645e2847903a21d5437289d712da273400f82fb077a018466f8ee7247240fc0118063929615fc5db4061999a3fe2026c2430c0e33d45f98bfd0bfa2c3c03180e9092a01940688131009a21847fc404d82be17f45f982430c0e2c3c0268cf500c62ff4074849500ca03440a580610c222f145e48479026200f454c92150ee203c45db90410afe1adc00f85c502b208945e3874102262d1416790150f4a1aac45e8ee68227056442d88530ee2010c1c282090bda463c7af811282bf090c30385fd17fa2fcc67a8b0f01d21254031806501a204c4558414b9096215c2e2412f8afe41044dd40e98486181c2fe8bfd17e62c3c026806319ea010c2e180d100ca04bc5e58c310486181c2fe8bfd17e62c3c0268cf50086018c2e180d100ca04bc0749142825f1dc42b684fe81d3018c67a8bf30486181c587804d0bfa170c068806500c22f245fe8611178a010c01e8a99003e218478085c1176e15d40ac858d19be2f2c3a780e90a763bd427f84a70ed22f1c268904500fa0b3c89e842914362d12074cbf310c2090c3038b0f009a22f2030c2430c0e17f45f98b0f009a33d40308ee710c203a412186070bfa2ff45f98b0f00c633d424a806501a204bc098c38d069104be121860700c23b9c5f98b0f009a218487b921481d3170c06880e880c3018c12186070bfa2ff45f98b0f009a33d4021803d153222b403085c301a201940978131178e1da432084fe826322b402181310bca370a098c705002a22b426885e51a0504be2e180d100ca31ec81f8611178a010c00f815903e2031c2e086d50a22212423b883f094e12d45e38d7f0e821ad45db857f026204bc0fa8d0f13b626ec1678b45041a002c70a80f5034d04be0988043025d04c61c68ee4825f09043b888e91795018603182430c0e17f45fe8bf3161e013401e8cf5092a122c03280d100c204c40ac812f109e1712098c8ad008604c48b18ff8826322b409881a31ff104c62f48ed91332041c1c6817b03220e3c1f9412f81a222b4308804302b207c409781311db20e347fc41318086068c08d8b73048223d43b88bca825f04bc0b380b280c333d45f9806317fa125403280d102be122c23c82430c0e17f4587804d0c222f14021803d153204c40ac85c5109621240ce806102960e145ab414b8442282c03f85710556052c29a419d81a206748938e3c826307d4303903f146e007c0d5820b04122f1c5a287410d6a0b3c1b081310f721edc0e18317108e24c44bb89290666173c6874131803e07d41058209178e2d143a09187059e0d841e940638486181c58780631dce17f45fe8cf50262072c8a180430c0201b477241cb978e450c1618f0324720e3468f8d61050e1c7422941318bca2c3a078c58b0c2203c46bf851f1ca611b468140f18086370c79b8c830c9d03a661688bc80c7))) (q (ReplayFast.packedGroup 6 0x24ac7b88a69002a06d41998fb30fc214ba199c7610d8e00fc24c900d10ca07340688683097a14d2068c80910ba447c39484f8807f219424c89cf0ec235cc363900d10a618ac199892b2006034419d8347007e170c7d9880724710d1e432833b0b5e1d84363900d22861f5c034c0691a010cee31588650932273c3b08d73066624ac363900d0f9a08866a9923881a3214c31588650932273c3b08d73066624ac80186c7201a16c411084990fa2208c06889e8844316c431584990ec21b1c806914304421f5c0228ff68667219c24c815903c235ca02cc38700b10cae43286cd0bd50c9636387b50946472a18bc7fd1d7d0c0e5a288f70a9a23cc59d8cdf16990b0e1618ccc86031e945fa42ff8ed20bea17ec87f0e690bee367887f0b3d0bbe43f87fd0e6a288c10d8571242d0256312809485c7220c6a38d5e84a7229c4a6825285ab13c47af42d3910611842788c748587465c180427b884a108c0058803054a1ef41698c7504f6156442582c30f3d0b4e3de885110921e74161c3a3117d0ace4b590f306ad0a964408dfb1cd6002c3ed8cea84f71ef43fb85d111a5096e4e987fd1dd61ea42ae84608233218c8dc8023001e0f7417088bf0a1e22ec08c8d970716277a124c4bf18f9090e20d8ed480b3219c0f3897920922a548b886ff0a7e0b9419d848d0926436423280471c42307412280591dde0b1c3f0880711bd08ae1d48cdc844b203c3ed422199ca034401f42098ad2314c00541fb90ca40020f5c5030cc218d20f4c38d1d5906a60d485870b2907964728e288277187c82540c58da61b440628a78818304ec06082a5126d037606e87da83bf313c8928d4682c32c8c05e8ae8828302640b0814083bb21ec5bd41d78cb62dea0e5c295056623220e3cba3179a113c6f841ab8d6a351470841a78aba0d4c0ca8ac8833b0b3c1a3868e83231334522417b854630220b3c1b10439058e80e845482bf1b2c2c988810d0d052e43382e321d904c63e78bda8227036c5e540bf82d6062a05cc0b9017e092206cc8d711a6200c38e40c7915a1a242a591a71ff248e400188eb00462edc81f80c70a56274c06c4041858e1d9c020873081b31a246af854d00462edc2bf8e810006007c20480d902260d841b38b2b1a8200b414882c7170e3d5407884a90d6a002c40188d9082209d416b812f0253138c4ed832b1a1d044e3448e8101b2281a078c41b04bd0366204874d01b2176438e800b01d30b1c12f40d988121cf41fc874d1ac20b1c2ec40c78afe23ac820801f115a031c2a68883082e46a490b8ed501b209d42048bc901d22cac89e83b106e60f14669896305fa0bec2ec8cd1038a0b1c1c08bc5038e1afa074c10908fa17643a68b7e818f04241b480c705ae0b3c13a8b2b19b626941e88e8d0812333c66985d8818f03941b48e81003e031c35980d907f6106c839800b12ea200c4da85d7140e129c39e8707196a2f1a06cd2171daa254420440c781ca0da400f8c0f1376138c1fd8971242e0ccc503870b081102de5f0861d1725019e2608e8a80c70344098405987ce0164462403d8702057410880b6800717f45fe8bf319ea090c303803d178a12644328003007e034467280631f8a165c33d8701102e22fa031c03f0b6649ea01fc86503bd000e0019142807b090c3038003179600f44748ee6807b090c303800317960134111803d0db62fcc67a803f171204a201fc6db1796088c458801f139a450c680926f1eae008c5e48bb70d6e15fc820894b0f4e0b3489e840b1a91000e01e8a99009a0dc4121860717fa33d45f985fd00c6122c2c680c7012a2f140e8803f10c2171c05a800313ae25b418183bd1999000e026803d1532090c30385fd17fa2fcc67a80c7012a2f140e8875500c6117451b84d317e2019c42180030dc614b4372406797fa090c303803d1532013403185fd17e633d40638095178a1634245803f10c2171c05a8f01176e41042bf85c103a20dc4111801f05fe258c4a5817b0d6a2f245e3876501b1000e42182d305aa1b940018484807f00fc026803d1532090c30385fd17fa2fcc67a80c7012a018c11184d317e23b9c03386d50b1a122c7fc923900461fdc3ce8a3d0f36044c2888bc70d0a26442e04067a07e2f1440e8a370212019c5e4403f8486181c2fe8bfd17e633d40638095178a018c2c6848b002a2074026803d153228dc08484d317e2017c0688e550b86212c424884f10c205e40b68ee7207e03a45e48e13227a00fa074cff924723e3447c87f71e09031e5f980630b1a2ff424585fd018e3954425884910ca218482e8ff924723e343fb88d323ba3c4c00540c7903a013401e8a990486181c51b8cf502122ff42698bf10fa23b2468b8bc517923b9c81f8067818e00fa031c81d009a00f454c82430c0e28dc67a810917fa134c5f88bf30bfa03a403380c31dce03c481f80630fa23b245e2803f1791018e81f80c30a8234a43d2865906e2007c02f80d10cea05b45db857f00c62d741e288b31412259c4a682fb14fa1acc0e28bc5093221943b586fe80c7088c0fe814b178a1f8c3c8806282971264432876b0b8e215c37f8a69077103c65f980e900ce030c01e8a990486181c67a80c7859e44f40c88b44818719f468b406781d200f454c82430c0e2fcc03382cf227a2d148cc819119e9025624c8fb110ae165a033c0e9103a) (q (ReplayFast.packedGroup 6 0x2248af83b70d921e741d6879b00d6336c20885591a56450c3c68c7315010ede27983b6879f0d8459a43b7a2861b04031889d075a22ac044915f07920f2c7fc887f17be2154429884910a23b2420883d51daa0edc3ee83b502fe142c4f5814902d23c4c190847924490f2e47c8ff88793220c30c404d9766013472d43b788220f541638c5518d10eb6360808922be429479943a9900a002a1d1c62509f5009e44180230f9a217c04a88bd117e40840bc88590d9a1a0401390f11cf101be16b905500dd0e3e1f383ed1de10dd6254814282c7058c22c434f951a230a11bc237032d077e42781df189e092c1a782ab0fb50d2600089ae8497234c22487da81c715fc199894d01c6279c12543438046018a1a0cb7716d607745ba430b8616372a125c78704961e12062c859018906ce0d9893c82af2ccc5f18bb102ae2f5458b857f0d6e38fa19dc54106850cce2bf86490ba9034636b80d0839b3a5c37e408d8dae0232031c063039a2dc2175c2df10c6415c2a388b70635080e30f81fa83231b34363885107523f741bf819082bf0bac23080f90d4614a2055c8670d8e080c3b080ab1b6502a60af80a883170b84441837f0842151c685818b06a10bbe25d800a85671b2c620427b91aa322c63340d98fee1ef406c827b11aa46841f088511092322c78e40d98fee22fc13d8c7280c7018c5dd8bb711ca23cc06c8bc3177e000c159887f032e3bac3fe8b430836045c2ae8293186a0bbc5864293858e1d9c74e42379bfe1f6a0cbcdff10fe44846b7406381b22edc3188bc100c608dc199818187ae10441ae88d711aa301c0bf88a1104a410a087c3d708220d748d488d5180e063c41340eb99be21841eb8f570822349445f8e7b0cf619f413f84b080c718c45e08063172e337c11b4063976e018c30b80eb17720cec5948b5b05a210dc00f859d11e6036486888e5174e0a4c5a18bc30952357c40c86890b4103a64408f0b1f1a239a031cb8501d62ee419d8b29176e03a406c800319a20d841b8837316862c3457780630ee2043a074c0eb17720cec5948bb7172e183c47288f301b243446688bc3177e2d0c1b88373082e2c3457780e905c503ae19d8b2916b60b443188bc1176e007c519885f06822e5c30788e511e62f0c5df833f0f9a0adc32c88bf174e0a4c6648c8b0a7a14e421d8bbd12121af44a789bb12aa36fc48889b513b615f42ff80eb170a0d243b58a0721660dc458640eb803e1d2c70c84a912fe3bfc23d87f31d8e06040cb80ea86d7217c3e18cab1992322c24b843a869318c45e0885f0e7a1d1c3a68bbf161a1f341638347917e347466443418c622f0419cc85f06720cfe42f888c83db0f441708321063a0e1c0f6433b8c620cfc5e0833b17710cfe06c8003176e18c44798bc1177e0f9c4ad8ce903de066c3408b0d02ee27142f3433b976e23cc4b78bbe856f220430d8881212a0ada06cc237176e239419d8bc311021f6c06c433b976e23944798bc3177e2204899433391ca2f0a195c3e710c63aba188c01f19a21d041ac8d3b247d03664e980d917750bbe4e28bb882d705ac21442ed90ca1e2a159cbb7039a2dc420b8eeb021d09e620b8c0503260b8a11bd14f177d08be1bf8cf1014628ba05fc2e7083a02fc1dd422b855a06542b0800a80d7098c12e806b00161434727834080f3103403c4209858e0e1c229410f91e62efa031c62500c608ac1048043021e15a442b858d0b1247bc01e84d0841318943b882088457068425942218ede079c1158a950a11081e0018a06839b23dc5db41b59106235c7af846082eb108444182e71006301c145818f056505765f08023177504165dc802317b1034617683ce807f16542fd40158ec21b1c432900d093235cc01f8015065603443e1815d020a48e443f8807186631dc11b41058ec21b1c80680d10f86041491c415d8ec21b1c80680d10f7600fc24c883f0f1e05d2082c7610d8e403406887bb007e073400a832b10ca21fc6358807088e0c444d5817506ea3c62068c03f10ca04140ae80d1186649ba068c15d0ec21b1c01f91e70c4a126400a8e33201a21944e781051f660e4c7f2832b1ae612e441f9105040e05d4068822f1cfa156c1db8a0d24a905d600a876110ca12646b984b9040e08bc341415d802a1264719832b0ec21b1c8068865139e04147d9839302ea057494c41758d8e00fc432810510ba21fc93741058ec21b1c80687cd07c61d84363900d002a00fc8f384990f9a21946b9810509c205d43fe923882eb1cd41168832820b00543b08865093235cc363900d186a24344118edc81a305d46948392802b1d843638865093235cc80680150f9a03440d8822081a303443b086c7201a00543e6803f0f960bbc91c40d18ec21b1c24c886501a20b7c1748f7081a3221c363803f0991032e92f8268802b1d84363803f23ce189402288650932273c6b9900d040e00546728e7b0b92032c0da871924dd00563b086c7007e479c3128045040e1f2c4328499139e35cc80680151136078419d87f10f8a034406a85c91a5205cc0b6831d01660cfc3998333110e09e41ca8d3502090cfe19f8a2323c6115c1ca4207807e12643b086c7201a081c41f854f223d0cee3b08865093235cc0f0803f139e1b1c8068fb30fc21724907883f00e900563b086c7007e479c312804510ca12644e78d73201a) (ReplayFast.packedGroup 6 0x1b4404f42fd909a36ca174c87f19810ae62c48bea83370f9c0cd40e79a52039a159c2ab19cd0ac64258e1c854f1ffc665429b8d9e1e8a140c769135900e6433803884f7229c34a42658ede445a12cc86323710956433904c84870d747b340b1870a02c2028cd5f00a1080e2c4820284572194159422187160882035c26500d5089e3fe82fc81db19ec076420d8f8e0e720f8c4d3057106a63698ca882d302ec67b414f90c60952039c6c700e5003e431800e81bb21fc06e41238b9605a2013cf4117f644dc1b68027005a2dda058c0f90b0e1654113402d9562096c6804027a26e0db45b9801f17f6009c5b586171ff22ac468081650046018c01680510fb62de43448b6f114e1af4254857f0162376460382d107922d4a07ac65300c5009e7a080270ee23402013cf4117f644dc1b6837315ce048c106802701ea42fc1a2834b15623404094c80311a9009e89b836d1e822fec1b98ae703522dbc021870506b204a403e8ffd0c4a2db42bb8f41226e0db41b98ae70086007c5fd83591ff22ac468088950046018c016880300a2009c2b58b7911c20f242ae8b75105613e44538b530f4a11e4168901482533d045fd8123041a44dc1b6837315ce06a45b78ac51ff202c4680412386b22fec89b836d06e62b9c68081231ff2009c5584123a26e0db41b98ae706b22fec7a081230086090414081f105d20d4c4418ab0824734046298043048207140d480030e0a007c06f80f5217e15ac09489af19f6048c5ba87410d6a1b8c55887a5100620aa091c04303b63f7425a81228253053c5b78f95025218945b64227911208442fc834d10b20334262809f045617ea0c9c65700c502c67a08bfb06b20db41b98ae701622ddc10882b1156102c65fd836d06e62b9c07a807d003e0d6455880231106018c058889508c20ac42bf8b791b260d440fa88a70d7a1f9c1668cd88253010c3b8812909fa01f42538e251ff9014602881b482d72c9404a8b2282d31d9c10888870f5228e4686847110b2051a097c09509321894432862b1caa1f42096c5fb0aa2359c265409d81f2177204dcf430afe027404d894f137e18da06cc5c50b92187c84f40bb816200b421b8ff8805b00b4058c7f701b21ef409690f7117e02ec1f480b1199102ee09690f701761ef406c87f7004605e41f8828304fa0b548b586d51b064612096c7bd0fee212c42488d30c7a174205dc7bd01b21fdc74189271e72218c82b80b184f614cc8a9402d9ff200b405880bb0fee28f415b812d025e05a44758b3482d3000c204854d21a22342016c0b101761fdc0118063178a2dcc51e82b7025a10445a28bc71daa1a240978b2b059e00b2097c7f711f2214492e84111e6631cc05d8cdb03da0fb40b48ec8805b1d0435a8ba900062d14044801f020e0ccc5c380e5005902c605d8089003e1fdc01180631ff228f415b8003025a02c45e68bc7168a2ea45e28b5d0d6a1d0416b857f025e041c4d78b87018e3bb4016d0d115e200b459540b19ff209d409682b700061fdc51e80bb0112008c031816b0606469c20488eb11a215fc34586b50e92050c57d8d9f005a02c20b5c12d056e1fdc51e80bb0046018c463869b03263b541fd91a70d1605aa0c9c8c7056e1a6c09680030fee28f405d80890d12469c204854d11d6234435a87491746050c57d87991b3e004459a416b800602248d384090a9a23ac46886b505ae1d245258ba302862bec15f8d9f00220f3a096c2b70fee21fc4e9856723ba045a094c77115b1041e35a857f143a182425489bb025102160428a068177041c06c80bb1ff101360268bcc817702ec3fb87bb011a1b243cd806b004610443c68cdb1daa31cc12c877c820f1fdc0c98c1f020e05ac00186c90fee1eec3cd80bb004604b439e876d044e28f47958a06844f1b243fb87bb0f36008c05d812d0ed63f6c700412d8f761b2411341078d921fdc3dd879b0176008c083876b025a089e37d8d4b1fe504b60c987f7183d041e36487f70f761e6c05d8fdb020e20bc14d8ce10dfa1bec432866a820f1b243fb87bb0f363f6c0c9816b01761db402482271daa28f48d6824320464764469883119c2099c424844b0e02041c09a866b0b7204b2113c7f70d921eec3cd8fdb1c0202ea0c9c16b0d921fdc3dd879b0176008c2ac8571022e34ac670819518e61c020b5c6c90fee1eec440863c81771eec05d40bf82d60f2402880bf032505ae0b5842103733bac8a1416b91060b9c21083570046089c0dc816a844f02fc44182e708420d5c1db821c817f01ec03f842105ce008c1e490e7054e02fa0c9c193044d05ae0b583bb031e01421dbc883144a3fe21d6cd0b0146052a0b5c3b302d60eea044c0891bde008c44c4225844a235a044c6c122be022403187f71c8223cc82040898d82457c04483d5076e0f2c36a879d04c61f6c3cd8559022e109428883ad1ff2469463443cb8d820edc044915f07a61e6c42883cb22850f4e360915f01120f541d681fd00c622744e187db07a62f5c2ac8117084a018c44e80030112457c1e48ed3169e2f7c86883e31ff10eb6360808922be30843608089075a0edc1f6885107aa063c8af8c390f3e156408b43ed8f3a01ac3cd43e399b62cd21eac6c107aa23648af43d58d820224852915e87a71b041e98063113a022491d879287a70f4c360915f0112104446c43d38d82))))) (q (q (q (ReplayFast.packedGroup 6 0x293201dc11d0ac609945a486b5024a3cbc3a98905003e2fec79f8359058e15342398cc907d2159429b85391d7e43f45a287e70076185c38684a917a209bc790848109b626544c98cfb1936325c750870e84df21841f942659e7e2fec5a2846d058e15344728cc9062e2d42077c3eb01dd04965a2812511ca49da121c5850ee20b1c155816f0ffe01b20d8c771058e01fc2b587ab02dd04964828f3f00862fec1ac811d058e1dc42c280f11ac209147838ebf159206c4870849d0f9a489a08ec46d168902ce15c80ed057610646d3409183460d0c02182650ede217c19f826f19ca019407784630a7213fc27c824310a2215c42c86cb024a04746c08091016511ce16390b308e31f4c68b8cc903d1018e0a6806288db49bc04188f313b910c617983711a990ace3b7801500860e8a098c1790ebe3e2c09884308497357c20b824b056620ea1bacd6b04aa475c2f940359106216436586cd056e0b8c0b2821d006900fe01f8374806b00d41ab446b88d2395a147c193083a14cc14744638d9a39b221fc6c70ec647321f9c5891ee50d36209834c87cb30f41ee83d5863a0c6c051831280631b1c3b088850a623f8c25f899d006105d6028817507910ece433891a86a7219c21f40ad88160ecc0568c9108a63a94933434d87e20192189ca850a0206ca127c5fd1ef22fca118c86307ba437467880a3063a0c841be89de8237328482183d720f6063c84884dd076a104c1f8884b142a054c1f980650bc224b4162800b02aa114c22b84c1034a046c2fd41ff87ae24048ef88c30ffe27020f8c765062506e61f283d50015063e45f88bd07e233220adc7650699040e12781ff124104062da8eda8123063c0ad400d93921e940068bb3194246ca006c9c90f4a00345eb8bc51942040a006c0031392238400f87a5068604040dc81f1001a2f340488ba30cb60d0c4e48bcd0d1629345c88ff900aa0c1c668409191060b7c2738091050e3fe46af80871c2a43fc1188c0721c100363d28ce919420034119cb6d11ee2e62006c8630f4a22f445f90570a721494650805119d2046448486590d1200341bf82df19661abc1758233095a11fc66142eb96f223dc5e4423380a21a240b283430afe1e9444187af05d626bc4ed85d501be0d4c1a8831105a61f9c164823310550bae4dc89bb204a0b6c18441f18f4a2f7c65091ec83731e941a1873d0e8207c48c886dd17be2f1c5c582eb0086218c67488bd000a1a2c29c8b9d0cb233fc27c4101800606e408084278e8247b2080c0030372238408041b993921e9423e8ca1060e33445ef4101868615fc00187a51ff247b44318ce900a222f445f80050c521a2432c90570a7206e447b8ae716da29345b58c6d06f235043b881011056129c83641b995e22dcc5cc837718d903f63ac8b170eba2e3a06ec7a5010606e4231841708c2109c21084671a0100fe2308811110603742638ded01fa00fa233c25b05aa0034164446383723bac3d28083194234020dcc1b9082e3fe2062c6d30da20b7c1bf8fdd0bf203121bac88301ba40dc46d8f5d186e002a041cb2b010623dc590434d897e37846f1430f803e285a129c60500a1020e595808311e62cca04cc6c50d8632ec4dc8de71bd202e48128099061d020e1a68b1d1656007c1a188c701762cc445388eb04e62cd466f8181056e2c9434d8b1f19022c9c00180830cb6094c5918329165e1ff44e98dff0a862cb46d58b4a86531af41ba425396560d0c4758b3519be2c9432d82b70106000c593834d0302320458f88c70d3602ec59888a7163a007c51084670ed61f3468d9021077a332435986c704a615b41998b2f065242cc2314467965623ac59a82b70106000c5938181163e231c66f869b068602ec59888a7069a2c745968dab138a1d2457f8ae1058e16143b88d6101e244c478384ec82d72cac507860f0c2e05aa1a6cb2b082e44e459988eb166a337c6af82b71dd62fcc1a68b2f06b20e04231ccd315fd0dae226810f06d511761668c8107ae118a1a6c571082e220c22e8117051606241a6835108b206ec1638eeb043911764418129882e04a2227c2d11855031636380c4820f007c08343258ec60c92189cfa50625072643381c8828f017c0a343ed811a0fb205cc8a701710646365819083030adc0c0409f910a027a14dc885053511364408cf2889718bc34244498c5e1a02214c62f0851004e3178012888f18bc715443b8c5e1482212c62f0a39056e317815a80c7195403144238c9e018a20ec65100c505560aa8062882719e4031440d8c8e018a1f9c64300c505360a6806282a7054c03143f18cee018a1f2c69d00c50f8e28c806287ab1a6403143d38a36018a1e7c51300c507560ea80628797164403141078e86041a0d5c74503550eee388880a876f119c3964297852e20021cec07f0cdd0c962438324838f18bc0e342e3882e0b8a126c57f04990c4e07984d8805f1d9401740c9862603220dfc85f08e5051e0bc81be819b03340a3438590be1bc20f5c57f0949077e42481de83171db42f140238046062a05cc57903d501a60349142803b007405c43238ee22b92137c76f04dd01b63b4806c80430084191430f80420c3a1b6c41322450d7643083e48497220412542eb86fe0baa0c8c2e5032104ee2e6813a80cf1b54033434b90ce11aa1a2c6c70bbd00f63b4803c813f) (q (ReplayFast.packedGroup 6 0x48543b8838b008609040998135062a33e202dc061000a07ac1b28ab106860aa445383f5003e00fc3df82330af2183c5e286b7242a0ff40fa8248807f01840028a190462183c90a8ab100c20462006c00500c22fca002c00d029e0012016c17f022d001602d8ab1000a008e1298d00800b003402d8023005a0b7c55888831a023a0c02881650f9a001410583b30592087416a82d3198d008e16f8ab11106218c03083dd0842008c6e78d0b075a0f9411781b3039e0a8c2b880a906ad00b602d800d007e34043e6802c807f2ac416f803f10c601841ee8421004633b46e783e5036608ba02dc05b001903765e48b45178e2d7416b8c1880b7340412c8e831a361f3482b80050a72082c8f283ab04290036558809f001a042a016cab102ca3bac2338460801b2ac402d81031a02094c0068909046200b40908b78805b00b4175400d85e60374006412180c22ac41a181b50d12231c129869b04b219648d98b730d6e3a0c0b282df110604844d789db061e037c09e91ed1b3633441888b6b06b21f9c1f783511a2e1124169853905020b2209ecb731562094c1a1825b011e2c143ab8b6a824328a435786b700c22ac4463869b003e0d0c67d8cbb137227944dd8db70b4e06dc31b863505ba0b6c09e8b6a805b2ac402d80610206340412991b304b2196411888c70d3606d4344890905be007c1a188f71a660484587802d06fa47b41f78cd11a2e11241bb80050a7200346cd8af104262e1c02189af0ee213e42538ec284271abc35b80611562231c34d801f068633ec65d89b913ca26ec6db85a7036e18dc31a82dd05b62e1c09ec47f0f0e04f42828295011e084c3f991ec84630184119410385be218c558806107ba1084011823080b7042c68081cb05d62ac412c8659003e218c1a180610d6e229c35782330af20ee45148b3b138a0b5c582894b129a211c4aa82bd139a26844be89bd090611fc8f683410b521d0402d8771016a0e2c021831f038a040c37187a50f5e249c18483bd074218ea18fc241063e06ec8ad43b9956223dc5a28365138a2c3c15e8cd123d9072e12c886307ba0b840e58d171b2e05b41894391824a1074209806485872cfc3078b44828315e465d814085532e7c3078bc8853f1d345874141937216a40a0902483871eb40e1429984b23a0c1a6412587e2049213ec7c310be22f465581790d921e743cd827d19160192143c2871096318c20983f123423e22143cbf90796067420983e1029a318c20e884f0a0206e20f5cb6d0c1e2dca0e5c3dd124d012e3a087ef1146007c34b81eb095e12b466883590096037c43b833313620b6c16e8a110395070e70781c28507464450342818ee220aa11dd12d165908d63e6885f023f1d7c3638aa5023d08ae6da8afc833b30b41e740d9829a1e42061c9f301463b1204fc0bb1a0101de01d8a0680c3199443080771562020c680802700c20b0c203810b013e17342c488810c3e094c20683030fb620dc154829f07f609248f6819d01860ee43b88b0f11ee2c12061c861117a3944465409f9a02023c2138206811f3bac242828108c215ac14c40778cca2ac403b8d01004e018465e846b04561f3428a873d040d01de3328ab1004e340404f91ed046a081c12986651a0201841618e791bf615bc440858910c2023c45e8e7b0a2a0a1c1418777106220143ed800b11ae103403b86210a460e4411d408f90c2030c72880d909ea023c69f409f8cca2ac46808027013e094c12d8003032b04e4503409f9a023bac4e981950ffa21fc3328061058639e4430848513ee10ac2b78ac924c2027c0618e5101b108ae3e6822a88d71b1c3e6846a880f32f468d87cd1cf60a1c203422b9102162465e8d1b1bf639ec33d8287050615bc1158831099620143ed800b00ee235a235cdd70ebe34f21ffc8ab027a0ffa047c08f08d50af64e987fd090a1d9c68287db197e0af484044258aae1092242c87f1dd6274c4fb8c6489032904403877a88f72f143a98b8688eb1b54288879a88e32f248208bc71e622f2a236c74117b1095e36a8a891e3a45ac28b825700151116345868d176910d63a98b9281b3162406c440d9c4e435c71b43f395ee0dcc50340a5814a1b6483a43b9900a030c416423f87c6108a105c76d14a101d606a80730ec638cc24d849300ca01d4105823e847b22144fa85f0847708ec11e8771008d0e5e43482e5237601d215cc86910b21b5c36a8c24831b21a442d91bb02b104761e8811d210a01e400581531c4503d60d082c7106a312c6118539032a063407a42b5888a329421a88c31382498207bc1a101ed076e0bb82b482ab055451381da82ab216436a815507710ad6311804318860ae20edc25d072e01e420682b481a3076c10580d0823b1b3c404811c879f0f3c3cd41b180da01f40d843cf879e01921b0c243009d00ee01d836107d7020c1d4d12f166d0c5e1638470848b010c3b890fd0512091207bc0f70573188c4c442ab8c463b6201dcbfb1e7e241401d8a75169a0b1c3b6826516a203c413787cd0a9909be16390e11a460ea208ec3e30f3500ee08e803b120a3cfc5fd8359058e09945a880f103d2114c20c800b100615341a188b51a2e337c4188539089109964728b44824b0f3c211403b8ac63cfc01d8a75169a1d9c5a28b49024a3cbc5fd8a4911ca2d441a18cdf056e3c845e887c10cb6) (ReplayFast.packedGroup 6 0x2e8400e89af0ba6281c253873d13e21cdc22384de803b229c00f8cbb12ca26e416c8e751bce02e400e8f8300b502be002926f046e010c01d8003140e23cc45840a590fe0d0c0058c070abe157422390e28087001493781970d12005c19c82370d8e21fc19f865901061d8c6cc804301ce0e3405288f3169a2ec457c9069174102961dd8b448087217c55e402b900e09f200bc043000a49bc057802b1106105c46a91f31abe005c0418c07049602942188a190b7502960028883082e23548f98d5f180e092c2b08815054221841ae8589085e04046648d2901da14fc69f8ad5220a0292059cb9b1b6a2bca040cb9d1b6a2bd2015d26f0106005c21888a9000a0d0c057804301022f545a68b1717962f8c453808f17420d7401587a51102055a047c60f140d00ae1678bdd148e00141a1835d01d61e945b28a5d0d3e24541e183c107f61004201839b139a235401589e30fce130a040d26f0106005c218809d24de0014057808106ba21840218083002e22042c4821f011e17f419d840d0fbe1f6c142827f08320abc3f388f306062f1458781ab178d023e9378083002e023a021d26f0106005c21888a9008502be9378083002e10c40028237013b000c2dd4017a4de005c034c0051abe220c20b88d50ac201a405791f3102a301c04e82bb0c1a406c21640af800a0e0420b81df1abe220c46a8561089a3d644068f4f051606240738351153a11541d387a10a663322034c0050702357c11b821104f1005e034803b002e2fdc00f8bcb015e2e843078896815f01a45e5803b24de005c5fb8a070006185c2c480af171d010e937800501d2081a00bd26f010601a45a682cf17aa00ec0028343003e08dc0cb80b31796000c06d8bb117c615fc45386b71bb20ccc25380e5140e2be439e8693008600a400b406980d20464040c8f3010103a64408f0b1f1a1f6c6b7408197ee00ec937800501060d0c00f8bc5168a28dc5cc8bc720820b3c2bc86b5010210f44dd894b129a173407489db139a258c4f38de51792323c1008e490a9209ec23887ad1c361c0c22f898d12ba07cc7c98250816721fc0028197046e37fc40382fb0d9e043c6c98769001615742408e4280d323cc03440af800a3d5c1ae842f1102187c076840d0fbe1f6c0598f25015d01a693780051eae04641ae842f10c200ec5e28bc7010222042c4806909ae187c076871d081a392c3ef40698b12220466885fd1dee0cec206838d00d21f6c20c80e6823300ec9378005046e23cc040c003003e02045e240cf8712068c067813682172bc45958db5173103de2da8d8e81b300142059090812703e404980f713460bba049c5870c461654606402d800a0f5c0164033968a2bc465b8ba8805b0464049803310962134427883901b206e40bf8c07005a2fe40ce40d9847e10740a9800a80c70f2c2f885f50dd637140c9402d8066213c426800507ae017c0a6806307220f8c0164093823200cc427884d000a30b4250809300c60f8c0054033800a0f5c085803301b2075208cc00507ae104c1f88c2d00ca0974160828d02a9042e00283d7118a00cc03183d307c61e540fe80792121040e14d8078816f02dc00240dd9d72353205bc389093d02ae5ee8b33162e10c466940a99b922c6a04fcc99140d025e2bc8eca812700141eb840f11860ed40a28c2c811f10c42dd406f966e02dc57e4061871e001201fcbd9001f21b458d4005801e2ac46808d1b197a05e401f8005068601845f98449054a39e202dccbb028215f419e403f801e2ac400280830686018400f8027007e340405d8d1b197a1f341de865900de016c59d8b6d16ee2de41678579114e1af46698955108e2c1423c896d0eda073202dcd0100de23dc02d406f801e2ac468d8cbd02f202ec002834300c2094c22481751cf1016e5a28d01011e016c037800f156232f432c8d1b077a1f3405d80050106009c00f8343140e1cf45e48579114e1af44aa884708f225b45e986fc811f2ac40028083059e2d12037c03f178d016e0308b98807f003c42f86c71a02346c65e87cd0261008e0f888571925003e5588061001e00fc0118bf2807f001401380931562003c00280271a02094c3fe825b0792023c0ca400f9562027c558834300c2003c2bc8232801f2ac4002808300c200fc16182cf17e617341a182a9114e29640f5800f11c2009c00f89bb129625344b889cd12c625f454882330c1e0f1c5e288931a02070c15289390f7e0cc41df83ff012e113a01fc00f000a009c049400f800a007c55880830686018400782a914322fcc0f583f50586229c07982310af2183c5e28b0f0d6e48541ad82a5077e1efa007cab1001e21fc00280271a023bac3fe82a5057a37ec6c98ac904920652007cab1068600fc00784851a0100fe45382ea801f2ac4002802710fe003c3598d011dd6274c10a8d98801f018455888c70d360014013801f0106340477587fd13a60fec3f2855d001e0b3c4dd820712e21cf40a8400f90de2cea006c2e1072a0f52002cab100c20014007800d1432057c1fa400f9562027c00285fd003e2ac41a18061001a00fc50c83f50442016c00782330af2183c06e897106c5016e11083f70ec2125c44d9057015500fe00680050bfa007c4318ab10686018450c83f5055207ac16188a706ca016c470803f0f7e08c42bc860f00de0ff406f81f522de))) (q (ReplayFast.packedGroup 6 0x2ce2bc81d681273adc002801d00560c5c03783f500b600b41638093111203e46ba8587134624242ca80ad015f063c0dc884f0bf638547c08c2f0016154441840ad861a02b2049c30d07ea01da037c09306c100b6015805b003a02ac002806f07ea0c3401680af179e2cdc5ec8b93174a2f8432d85790d6a254c503803b05ea35d45bd88ab16d102be00e805b005600b40378005015e3ada016c06f000a0e3418b80ab058e0f2c016818f1096212405981b9024a332445a81e908b635441a681a1056a095c54480f9025a20c2057c30d07ea228c0578d75015b23945e280638af22cac5e38b87227a2d7435a89a9218624c417c8dae8057016c00e80ab143200ac59b8bd915fa02b45f0402b803a02ac02d806300de02043ea8005058e1dc468e8cc9143200ac1a688c11092213c05b809d007623946688bc6816f0f2c1c0836d08b606e4746841c8103001416387711a3a33240278337118636b4156864a80570074031806f09a6286475b88a300b623842bc8081111200ac47280b1978a2cac89e8af1189a0dcc28340818af2228c4708223007601dc11d801b178a2bcc922802880371d045e38b4900362bd2037c005058e1dc468e8cc90f7a3abc02790b3109221345448d651142359a031c05b003a02ac037862d1432016c00e806301020c3403b83cb000a22241c0802b148606e42fa85f10dd6108c0c9841321f102be18680768103018c02d80af111200ac04040638c5a016c002801d0f7a02c41e5818f1096212405981b90bea17c403180ff0dd62a2483740b38f7a00143fd92931fb6462a058c05b003a00143de82c7015e0e041a783d701033adc897857911460c3450c8081016623945ae8b87189a26a2057c30d143201da056c37319a102ae15b8004814300141eb80ac80b7001400e8cdf003a1d9c00282c700b603cc0d484bf1a3a165466480610b9620cc095856b001501866b288a10229006e05e82cf129e211c6df8911128225b4334866d0b560d7c0e981f900360384086405b800a08dc5ff8005003a0b1c3b3805b0076010c11b8061062e11cc0ff89011fb632043f385cb01ea097c1fd80a1121202742bc807d0d6e447421c844280fb23945e4406187ea0014163876700b6010c11b862d00fa0184050cb3717b22e4c21e8b5080fb010c03e800480c3018404ec8e517890186030912f114600ec1328579059e10f40b0850680fb01f44258091831e1f5468b834d1ad901f61e58767110a387c11e81b9098a04546e2828e80d300141eb807908ad01866d586b7171a1d4c1f9405b870202c40238d88808700143fa87bd120100ae002838107ae102c50d82e7205201c48488e8d23a209a2014c5790cb636fa00ec029000a49bc00b819b07ce256c1a1801d0892017c0bb817315823bcc05b83591432018402d802b00862c5c6698bdc80570014937801d002e0184050802912b6066c1a1844902e602dc0158629143201141f3805f15820d646508863059a0e146cb86f71fee03f4503405b802e49bc002895b10c632840cd8343003a112403080a100b605dc1f3814b1de6017c0148dff032e21fc16588a10abd018600b8029000a49bc4ad819b068600742248173016e28641f3805f15820d6465087c30b7500ae00b8029000a49bc4ad819b068600742248173016e05dc77983e700be2b046508863110203a405082fd00b6217401582e508ca1234316840d0bee1a946c6405b90b21bb46cb402b800a49bc0748881046e00a400b819b10c60d0c42e82e5060a1bfc3bc84b708ee0edc2ad843a803b00a400b8061003a0d6404e8017000a49bc00e837b1942256c73d8289050a13dc4fc8f5703360f9c4318237110200ac7188d81081a17ec8f985b71b1a4842015c7db0d4a10649414029800a49bc00b819b12b60d0c1c3801d08920014937801712b632841c380e70832106c005841107ce293c1f7817710b23e748f0842f1c862034469401d800a32844ad89f9194d005e9378017003a00a402d800300d200ac58b8bdd04e22d32034c005082e220c17188d523e611bc1b58778805749bc041801d005210c402d80030055016e014801d000a005c19c805b17962e8430780aa80b7001493780e9010600a4218801d002e0ce402d824b143200aa02dc00524de03a4014801d002e0cfc42f8339068601f4021c8f3168a2c3c5e3904117322f242bc859a805300749378005002e0cfc32c885f0672020c1a188c7003e01a402d80030d3601f40218b4d17962f745d88ba1022641a457c802901222f8c45386bd1bb22554253832724390246002833908de09f44068433047203c2021d26f00d2016c001804280fb0014640841108b9016e9378005002e01a401d801d067e196419c80830686007c074807d00b62d345e58be317ba2e8416788a70d7a15e44a78dbf12222be42d4838d140e02d43778091055501f6002833f067217f450c83f5071a02440ed8ed880b749bc034804380760074015ca0711e619c200ed26f000a005c19f86590672020c00f8dff046e065c0018689003a105c03482e300fa06240b18383008a18a4015894311e62be45d080bd1b6a34dc39e8c8d01f900ae458810a803b49bc00b802b000a065c3448339118e08dc34d80030d8e21fc6ff833f0cb2217c0418343003e00ec02180a502fa106c22e80af148e2d3458b8be31762) (q (ReplayFast.packedGroup 6 0x2f847d38cd28053001400e800f19be001400d8b0f086208d45e38cd314320fd41c181bd2041008675a8004801f001400e801b001e013c01083d70816286c17380d91aea00a466f8e8d142a286406e864508ae0b1413481c11d4a06bc67e8429028e41ec4148d430505008600e800f04a60ea400e800f04a6006c002843100422f3c793808f19be2e92010c01b0862010c0278909003a003c12988e5178a2c3c5e48b5d227a1d540e886b700de2e6473890c30b4600b42bc87af170e276c50c83b102b627344b18e29178e1b947c9887103ee0082027c00f003a006c00287bd009e0f5c2058a1b05ce03642a2907b088201ac131884b02da41bc2938a89043a06ba027c005003a337c00782530036010c1d4804b8862012c5ec8b1b1f4e21b2025c431114623945e28b0f227a2e640e88579005a0fd41238bc70d6a252c4e689630b4a3f3a021c005003a337c0078253003602441e5884f04e610c4021803f005b10c40164043911217f450c824f181a03e41c181a71fa5003e0018005003a006c007841701063bac2188282801f000c00d804317b22cdc6e3800e80872394595801b0862000c016c8e500572f144368b0e805302444278849000a0f5c2058a1b014205340a983831a2e069483d8457058a0d3200dc01f000a007400d87cd0eda42cc42f82c7068e01da00dc043000a0074015802d00b6006c5da8ba917562d0459383430302337c05d82cf12122e547cd8029087a2bb40288b82803700740168005005600ec001804f003601040cb8eeb05263192020c30d112d006e00e8043005a01040258005009e0604484808319be00ac001803b0afe0b1c11184d30ee234746b08cc900c201a400d8dff032e2284005401b91c2006a034cbc517362d1c6008af28037281c668801b173901860028051862e0d82027c02b000600b401d801d00860104025857f000a2f645e78b5117ce2cdc22282cf114e1adc4a789b52276281c18b83610869012e002802b19be0cac05d81690f7a2e9459b8bd9179e2f8432d8445052e29341b08b92808300b40218005003a0b1c0158343053204140488fd916a2337c01d8b37109621244278ba50d36012c02784a100d21e640208be0809f2f9c35b8b51059e007400289090a0e02f4668843915fa2f845c983170361012e1a1802b1fb2027a016c043000a0074163802b070201445da80430056007400282c7070201445ec808117c21d040258bcf088a3f64049857f009e2424470806107ce355c0168209187e2e942da8d17014e348c3b88b9280c3007404989090afe02045f08005058e03ec59b83331bb2037c2548a0713462e4c1b9877115fa0c5c19b4051800a014420b8ebb05c5013e00282c719be0cac05d804f174a2cdc5ec8a891932105412f822a809700740408093008600140158343053204140ae8fd916d2337c59b86b50e822e9434d804b17ce242405683b101162e4a025c091109a00141c082c7009e2a2420a912508a6049466440438056018400e804b013a228c02180050afe01f435b8cdf11ca02bc5cc404b803a231c02580db0172010c00282c70056024466f884b1092213c03684a1016e2eb403480418ffe0a9c0204069800a0f5c03480791d9e002a05bc005003a337c015804b0086231c06d80b9012201b405b88e50f2502de00e804b0086231c06d80b9000a337c015809100da27b42bb88e5178a2f2435b80af80962d1400e88c701b62cac1678bc5007600ac00180050a0e31345038317071a02dc23d406d9092212c00180af013a242401d922b00da1adc03e406d940e239423d8b99054e01b405840db800a0b1c43183e7070e333c1048c3f1dc2061c68b80b7056902e60158003009602e2021c0db003a010c91540db803a012c002832b0056000c05cc03b19a2027205bc005058e1dc468e836119920d3a057c8e50e21029e002886307ce029a045ca07135227347d1404b803a0204915801d0116020446381e5009502060028381058e1d9c4c180b6809700ac001808b00de0074057807d00961cf404088e5049a2ea2025c08b003a024c0028381058e00ac38280b71092213c02540b7800a02dc66487d315d622f205bcdc1000902be382802b012624244638299012209ac05680610e0a0c34470912f05a2239438886f3170d02b6048884f000a21241b6884d07020b1c3b88d1d066e332418b8d5108b616d47468e9d1ac6064a048c0910009022e00e8093000a0e0416387bd009e2a240458415031e1164424884f0309013e3de8093000a0b1c418804f1fb641bc8c2884b10a2216436b8eaf06da0fa41334093800a0e041eb840b1aa1022e451802b003a000c66a8005065601bc04584d311ca02b45cc408b914600ac00e80030f7a3354002832b00de0e0416380811a4642cc2da8453199215b40568b8081031dc44728b8680df001466f801c8097000c025806191ca2ea2025c8e100fa02744728a3700962d72015c01f000a007416380ab00b600ac3e6876d08de42cc03b806f00c2020203bc7cd189614e465e4061803a016c015876d10be1f342318595000a42cc1638d230f1a022c36385cb087e3db4077806080b707bc002402d99be0012015c005003a337c02d801d01560014163802b062e00b40378093179e2f645c98ba517c20fd41868077111203e46ba85871346242407d8595015e) (ReplayFast.packedGroup 6 0x1ac1c080e3133e0c0206bc00110ca00b420b88830ffa1b1c3af8227242e00541cf8c3524ca085c06b40ff800200b404182b7082e02ec05f8343000603ec50388eb013a024c04f874d179215fc1e28b0f0d7a113c1638381016a114c22c8393012205c400240fb8006039e50388eb07f102561c1876b012a0e8c073812681eb334c01540b391023c2c61087e50449005e00b80b28133005c04c4005800a112a079c0170651026e00b809a81df001431f40ed802e041a05fc005017d0136002804c81c7005c07140eb802e0cca074c005038d038600b81dc81bb001424440db802e1aea06cc0051b3d03360028306817b005c19a40b9802e050a05bc0051dcd02c6002849c815f001439f40ad800a31c2055c0050fc1029e00b8748814b00144f740a1800a153204fc00504e902760028408812700148d34091800a3f1a047c0052285023600b82be8117005c8124089802e2532040c017137501f600b8dd880ef00145254071800a2f92037c005169d01b60028b7c80d7001457d4069800a2e8a031c00517d101860028bde80b700145e64051800a2fb2027c0051721010e0028bb2808300145eb403f802e22ca015c005163100860028b668003000400dc00511a100060028001081200148a18005005a3fe4668800f856e000a000c00511a200140009143017648e2000c005001e00b41a1808322863fe43fe89a504ea00ac01a801b004221f42a691a7000600c44758001018e26bc0194031800a005c2bf8891179a00c457d402b800a450c0168ff9134a09d4041803f11d62f240158b0e807f001401691431ff22c6415b80051dce21b2015ca7d19720f3200ec7fd1201006e00e801a801f0014007914280370e0400d4021803a00840d8401d87020072007c0051d5600144688005002e00fc013803b06b2003c1fa801f07d610c4015801b061a00b41a180bf11d6018a00dc01b0082011a015c005002e00fc00783f50076009c1f5837308620d6400f8b910d4e2f3457d875300822f7c35a802d005602cc1a140418422048c20a8228807f003c1fa801f005a065401e8035008100f60028ff8806b1d9c43f87fd058e4204419855311a5003e0028eab000a005c007802700760d641f5843106e61dc4163801d006a00b41a180bb017e105c441857911c210b4038917d1a3e2bec47580b0806b28641918bf2803b00f436880cc801f0014755800511a200147fc800f003a2fcc011c2b7005900760028cd10811003e002800f14322fcc3078023179a23745e7400f8eca0fac016834301761ff44d28579006a0074007886d11d62c3c01f8af0803b001400e886d163200fe01090e0806b00141688274805b001491c402b908a0bd417b8cc48053005c1ef4021858e0e34122400f802e15e450f8b5f16c61adc007401d800a005c5eb889115f62d9c1b980bd05a2141a00dc2c70ece362a00bc089000b007c002400f8c2a02f4283400580de001400b83e710c6003c00d801d01220cac01089090052231c65080ab1a36345c001869b1d523cac015802d16222c3c58a8b0316162b7c35b80318d161d22016c01b001e005c431801d000a0cac010802901560f9c68d88c70d36328468b8ea91e5600ac0018909130e0b5c0258dff032e3bac1fd841b014a27143598bab181e2bca015c003160221b45a34029800a007400b896f000a003c00b8029003600ac58788e5163500ae0158bd9138a2d42015c26506ce21b401a4029943200441fa4021800a0cac0e54017800a005c66f80170052217c3e680210086003c00d802b0bfa28645f983f5058605ac15487bf015600c47d3802d161e1ac45e3402b802e00a4002885f0f9a003c01d801b067e346c66483e90a7a085437c8c610df900a60158028806b02745ec402b800a337c00b40298052000c0154029802e00a4048884d10960d0c007803b003600ac7d38a1907ea0b0c4c09191007e00d464087bf114a101413988e5178a2c3c5cc916f178e074419786b5159d00fe00d82a911ca2f145878b2b173215ec5e34035800a0a1c2ed8034805700a41a1800f0076006c01f801b001e23940154035800a0f5c048884f109a046c1da814d1a2d00ae01d802a8053005c007803b003600140148003006a012c43f8dff032e3bac3fe841b022e157410a8da48097464444b40358096003c01d801b006a2394025c0290006003c01d801b005500a601480170156003c01d801b009600d67938034809723940144035811e2e92014c01701560014007803b00362f145878b4520822cac5cc82cf00522f1c01a8bc90f7a012c3fa86cf210a0f5c821808d07da086c08183b4806b15e40e887550d6e37f45034029973215e4595800f168a0b3c5e2801b161e07443aa801701562f3c8208a370076001421b88ad0af61ad45e4894b1c7e012c4e6896307321b942418276801f007400782df000a0dec01480050532256c65083ef0a821122014c00507ce452479684aa801f00740078029009e00d40418050806b003c0028339003a003c014885f0f9a047c027800510be024400d802d082e0cfc68d8035199214f40df84470f11013e001885f0f9a006c5878b2b06e2334c08f8bc6805300741298029009e01464728b36809f00a400e8005001e337c129801b046a00b2014c0291655010e42f8005003632ac87b8ab9199100b621888e51636)))) (q (q (ReplayFast.packedGroup 6 0xb7c00c8017000a0d640b3809f24860c6c04e88eb1a82006c0498525077a00fc5cc404d802e00b400e8005006b23ac02c401d8112000200bc005002e029c0264017811e000402a801d014e00b41a1801f006a0a441fa808300420104034806100de013c02d82d7002d020e1fa802d0686027c00c809d11d6006c0508b99016e2e1a00ec001014e001400e832509460a44054401d805a020c00e808e81530214474819e8107023c05380050106013604288eb0099020e00080a7005a0d0c02a82b7015200840208061008601bc041804e8153000401682b700aa029c1a1809d11d6028404f801b0126020c5c340a7800200b4053847d011d029e016808f00020b7c2f788831c2a04a4005409b960e0d9c59e405f80020b7c433834b00be300a045c02b06ce01ba042c06f06d201aa040c02b06f201aa011c023003e32ec4dc80811c0e022c16e82db018100fe30186b5003e00fc0148a09140627444d8898501b629948c3809b0179020e16b80ec80b32c3c1b38b44809b2d141b48af080730004433876b1d2900c6587837915e100462b587f9105d0016002808e801f00041c38056800b00b40078039008600140108011009e1824026803c802300f4000801f0cce01bc008806b0c1601ac07280bb0686016c0188261044e26dc0fa89771b5100e6047802d056e00f201bc0010ebe089c433805901060a7401c81e103761f443e78450801f003c01e40338002219c2e485c50dea124c1d7400f811e00040078033000a1d7c02c8037010a00e4041809991ba2c6c3ae8b92810b00040028033001e375c8eb875f0132019406a814b010600b201bc001000a003c02c80330ebe00dc01c80a7010701643af86c710fe089c3338084809300041bd82df00b201243af86c7010603dc6a1862680b300043af86c700e601640f381ad1a721f4201bc001000a003c3af809900660d146eb804900ca00dc5034085873a086a01bc0010bfa033c107400f807a00cc00780370d2602ba01bc00f005a00cc002803502720212007c08f005a00cc002801d0272003a00ec001006e007200cc6630031029e46e80a9174900ce019854a813300043638254806700f400080b9005a02ec1a188c709a6004415b8003018a1a6c475809f0142024c0638bc917322bc401980a70cc626bc35b8098818b0004002802d056e000c05c801101760d0c00a88eb0036027c0508bc915e21adc04980c70afe029a05cc005005a199c01e402f80020b7c062802e816f15e416b80e0800b001404740b180021264069862503f6170c0ac83531a52052a048c0010712306c0ac886705be220c0c8885c8113021c68a800110d2034c6c8910e8097010c305804a800b00f40028061005a0224048804e80e3000405d80710d7a0d0c0438d150c2607d406f804301b2271a048c05b0c2e43aa044c00100c202240778091052203d2048c061011203bc66880408113000402a80110056184c3a680b7140d0116000837f06dd001601e8005008a1d3404e40458002022414884e8800b02440228005040d01160488ef7140d00160008089052201140168343000a0862042c2b7010902460008389011200b40488011015e2b7427240af87ea281a048c613040d0236213813e811300f404e88eb001e1d045e2400f805a003c503408380020dec60d88670322033c3e8834b0df212445ac407d80020dec3b58c1b05be219c0c88374807700041c4862109c9009e2368be080470bcc000c08f0002009c01680010076105c05f808306b20dcc21882c7085a0244058802315e223ac0354023858e184c6af80f109e2045a000c01f000200f200cc65d173100163b5861f0406126409d817709fe15b4002400180460064016808301760d0c00086db000602bc04b8089008601a4037807100b60b3c32d868b20d201ac03e80610ffa21fc363875f044e269461a82e90042129c05c8cc31a1211e44d78d7323fe026449584d3006901f6021868b00de01dc35e8cd300fa023401580d907f61db4163838d06c2090c75f80b08113008c001802d01060d0c00080890ffa21fc4d28c35094e024c063809f06923b0a044c023015e0064044800301ad0226000802d068602ec196808901c627b433188eb0142031c1dd40af8046000c016834300020374021805b0d1602bc0308015009b00d4026804e815f00b4041801900de0b3c1a18023008615fc05d807100021af460c8cd300fa25c40158a0701b21c2c09780ae81bb008c001802d0002037400a8035140e23ac587875d170d037601180fb0046037404e802d068602ec0418023065a006435e800311d6024c05080c715e20b3c07280ea81c7000c475809d0126027c05080c715e21af42bf8ddc81bb000400182b301af281c04ac8eb053e0272044c76d058e0e34078826f0fa2068c178816f07ea039a026c9ff0055006601684171dd600b41a180890046025c20b80bb017e020c000809500c20084052807105a21af40408cd3135e00ac16383810032114c22c804d012205c406f899f0315025620b80bf0686000c07d876b140e23ac04e809f0e9a2e645878a1f058e2bc412f8d61022e357a044c001005a020c15b80d7017e03fc01082d10686010c2bf8061017601c435e8089137a02044d780bf004201dc20b88830006016c06e8cd3140e1a2c62f830f0cbe0254015870901be) (q (ReplayFast.packedGroup 5 0x2bf45da840b03321b8c3058b5104da27544a08006801300140198031004202a403380bd00be01e400d8efb0012222c1a1808b0026060c04f4009800a008404d80310032102c68c8ca3001208b42294079800a00b403c82a51a0101e6440803301720d0c018802101520adc02f808b01821b643938012801b272400680538176023a006c00d11ba2ac402987b2801b23744e48079156200343d9407981660012033c01b010602ba029c9c9000a01fc3d2801b003200cc01880210152014c04d80af0192030405e80b7091e144423a8477111639fc68c8e8d19c500362c4800500fe006c0198031004202a402980af017a123c03380790161000600680008187030c00040c9831a0002063c3130001031608e800081830ae400040bd872e000203ac075000102e65098000816f0c2c00040b184120002057c1ed0001015e02b80008153076400040a78b020002052c355000102860a58000813f163c000409d8392000204dc2050001025e10680008127243c000409181920002045ccdb000102261588000810f1664000407380e60002029c0530001020e1ec800081034784000407fa196000203ec4eb000101de1d2800080e31dcc000406fa1a60002034c3db0001017e796800080b33a4c00040559c460002027ce330001013669680008093333c000404586f6000201fc0d5000100ee1908000806f0c640004035863a0002019c2e1000100c61e88000805f0784000402983c60002011c1e7000100861c38000803b219c000401b90d2000200cc03d011e000400280190c6600b200cc005005a005e00082c707a2336c2088c54800b00f400280170032020447580308033005c016800500360064015808b008a000c00e804f0eba023c000804511060b7c70a8d151abe01c42b88c0700c2193461a401d80fa023a00cc005002e00d40478001002e00b400d804500060d0c00e801900be06440438867003e01f40248d5f0f9e1a242b881670e0211e44758093013a2e645c384a919850076000801b002e00b41a1800506b2034c05884e500763acc2fe801d1d3e016404d830306ce2c2c2bf868b11d22c5c05d8037162a03cc589401d8002056401d80b101a63454043819100be02447ee849b006614cc23b8725043a01fc267401b8002042400b802d0686001400d8077004201040458d15003a037c07c805b00d2025c05280430cb60c3c34589af197603a42d3804f08fe023c01780230176238200dc017000a00d40478001005a345407c8003010e105c0268017068600141ac80bb1abe03340ef86890ae2006c10b910f016a0444475845517320ef4014401b800200b41a18097010e) (ReplayFast.packedGroup 4 0xc8c88bf7000a005c00988dd004e000a009c00300821d040304003807a023c002802d0822029c04580310006007400c803301760adc00980a3014200ec03e8e7d036615c446c4013805a02ec0028411014e022c00180191d1a00c400e803308ae19141628ea3036600ec01f8f22801f0014018801d0032221c0228069014a01c40128cee801b00cc00786c7003a18e43af87bb0fea05ec7f980c50f361a0c7688c150849000e047803d000600144d2800c8007000c00c806b000a0184009806d06ee2ac400d82a50085006e001804100322b340354013800600640358005003e00c400680bf08220adc04280b10095003600180510006239402d40038006023a004c031003600cc01080c901122aa2001c02d00060014003c9a50079000e003802d011e001400c80bf1e56281c00282a50005001e0038009001a006400280bf23960862006c005003200cc01880210116104405180a7010200d401b802900a639f463940099562001400389ed0062006446e926f01622bf420586151d61001e00c800500f2001c00488ed16de2b9c05f860b2392281a004cab1000f00140198031004202a404d805f00ce02f400480070686022c2088013014e01ec0d940078012238400280a900ce02d404d81c5006201e4006801911ba49bc058804917b2))) (q (q (ReplayFast.packedGroup 3 0x2ac0614009805a006c00186930012009c680801110fe0014001873d003200c4010808b0822004c0518e8d014e212c04091d10195009e17f80108013006c0168011000a00246804025803a0014011801100e6013c29f80770066015c001873d01a2024200fc01d000a008c0088073009e14fc03b8019002a011c03a401b80220014003802c8027001401880190066013401a80a3018d0046001801300c21d34008802a8027000c04a80118026001402c803c80170074001873d0032001436480970f7635ac01c805d0df60b240378065005e00440a4809d0016015420f8394802f00fc04987d1010d004e0018013011a) (ReplayFast.packedGroup 2 0x2005c00f000e00240088005001a002a007c0070022004c002800f017e2ac2009c0050066004400380030012005407e8dd700de1cf400b80a102b20bb404c40078012004400180051152001c004800311ba3c9a004c01100320014019801b005a002400e802300e6013c00f878b0a7e11a40378077004a)) (q (ReplayFast.packedGroup 1 0xac02c8d008003152c01e8001001200440018005134a0262000c011000a00044d2802c8003002c0038011003a1b1c6b5800500de003c00980090032) (ReplayFast.packedGroup 0 0x280030002006c03180ad0eb6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1311 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  intro h58 h60 h64 h112 h125 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2839,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z3868,Z916,Z916⟩,Z1545,Z2225⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z3037 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1095 70),(R Z3964 u112 112),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1707,(R Z2377 u112 112)⟩,⟨⟨Z521,Z3321,Z521,Z521⟩,⟨(R Z1294 u58 58),Z4033,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1852,Z2592⟩,⟨⟨(R u7 Z704 7),Z3602,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1406,Z4102,Z1406,Z1406⟩,(R u57 Z2078 57),Z2710⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2886,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z950,Z3907,Z950,Z950⟩,Z1573,Z2253⟩,⟨⟨(R u65 Z396 65),(R u57 Z3116 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1146 71),Z3982,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1743,Z2424⟩,⟨⟨Z564,Z3376,Z564,Z564⟩,⟨Z1320,Z4050,Z1320,Z1320⟩,(R Z1902 u69 69),Z2627⟩,⟨⟨Z771,Z3707,Z771,Z771⟩,⟨Z1453,Z4119,Z1453,Z1453⟩,Z2121,(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z164,(R u57 Z2926 57),Z164,Z164⟩,⟨Z1001,Z3928,Z1001,Z1001⟩,Z1614,Z2304⟩,⟨⟨Z442,(R (R Z3207 u125 125) u128 128),Z442,Z442⟩,⟨Z1200,Z3998,Z1200,Z1200⟩,Z1783,(R u57 Z2503 57)⟩,⟨⟨(R Z601 u5 5),Z3437,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1359,Z4067,Z1359,Z1359⟩,(R u70 Z1951 70),(R u60 Z2649 60)⟩,⟨⟨(R u65 Z837 65),Z3749,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1486,Z4138,Z1486,Z1486⟩,Z2164,Z2783⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z2978 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z3948,Z1043,Z1043⟩,(R u1 Z1647 1),Z2334⟩,⟨⟨Z477,(R u64 Z3267 64),Z477,Z477⟩,⟨(R u121 Z1249 121),Z4016,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1830,(R Z2562 u58 58)⟩,⟨⟨(R u6 Z638 6),Z3548,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u60 Z1379 60),Z4084,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u71 Z2004 71),Z2676⟩,⟨⟨Z880,Z3792,Z880,Z880⟩,⟨Z1517,Z4157,Z1517,Z1517⟩,Z2202,Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2844,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z3876,Z926,Z926⟩,Z1550,(R u60 Z2231 60)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z3041 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1102 70),Z3968,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1720,Z2382⟩,⟨⟨Z527,Z3328,Z527,Z527⟩,⟨Z1301,Z4037,Z1301,Z1301⟩,(R Z1874 u5 5),Z2600⟩,⟨⟨(R u71 Z721 71),Z3641,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1413,Z4106,Z1413,Z1413⟩,(R u121 Z2093 121),Z2723⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2898,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z975,Z3913,Z975,Z975⟩,Z1579,(R (R Z2272 u112 112) u124 124)⟩,⟨⟨(R u65 Z405 65),(R u57 Z3123 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),Z3986,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1754,(R Z2432 u112 112)⟩,⟨⟨Z569,Z3384,Z569,Z569⟩,⟨Z1328,Z4054,Z1328,Z1328⟩,(R u6 Z1918 6),Z2637⟩,⟨⟨(R Z790 u112 112),Z3713,(R Z790 u112 112),(R Z790 u112 112)⟩,⟨Z1460,(R Z4124 u112 112),Z1460,Z1460⟩,(R Z2140 u58 58),Z2755⟩⟩,⟨⟨⟨Z190,(R u121 Z2930 121),Z190,Z190⟩,⟨Z1005,Z3932,Z1005,Z1005⟩,Z1619,Z2313⟩,⟨⟨Z453,Z3237,Z453,Z453⟩,⟨Z1210,Z4002,Z1210,Z1210⟩,Z1794,(R u121 Z2519 121)⟩,⟨⟨Z612,Z3470,Z612,Z612⟩,⟨Z1367,Z4071,Z1367,Z1367⟩,(R u7 Z1971 7),Z2654⟩,⟨⟨Z849,Z3762,Z849,Z849⟩,⟨Z1494,(R Z4142 u112 112),Z1494,Z1494⟩,Z2168,Z2787⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2982 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1053 u69 69),Z3952,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1675 65),Z2340⟩,⟨⟨Z493,(R u64 (R u60 Z3275 60) 64),Z493,Z493⟩,⟨(R u121 Z1257 121),Z4020,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1836,Z2571⟩,⟨⟨(R u70 Z664 70),Z3568,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u60 Z1385 60),Z4089,(R u60 Z1385 60),(R u60 Z1385 60)⟩,Z2038,Z2683⟩,⟨⟨Z889,Z3806,Z889,Z889⟩,⟨Z1522,Z4163,Z1522,Z1522⟩,Z2209,Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2849,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,Z3883,Z933,Z933⟩,Z1564,Z2236⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u64 (R u60 Z3059 60) 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1116 7),Z3972,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1725,Z2388⟩,⟨⟨Z554,Z3337,Z554,Z554⟩,⟨Z1310,Z4041,Z1310,Z1310⟩,Z1884,Z2618⟩,⟨⟨(R u71 Z729 71),Z3651,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1424 u124 124),Z4111,(R Z1424 u124 124),(R Z1424 u124 124)⟩,(R u121 Z2102 121),Z2730⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2909 u128 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z981,Z3920,Z981,Z981⟩,Z1584,Z2281⟩,⟨⟨(R u65 Z412 65),(R u64 Z3173 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1163,Z3990,Z1163,Z1163⟩,Z1768,Z2457⟩,⟨⟨Z576,Z3403,Z576,Z576⟩,⟨Z1345,Z4058,Z1345,Z1345⟩,(R u70 Z1938 70),Z2641⟩,⟨⟨(R u65 Z821 65),Z3719,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1468,Z4128,Z1468,Z1468⟩,Z2147,Z2761⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z2936 121),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z3938,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1634,(R Z2325 u125 125)⟩,⟨⟨Z460,Z3257,Z460,Z460⟩,⟨(R u57 Z1223 57),Z4006,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1798,(R u121 Z2528 121)⟩,⟨⟨Z619,Z3495,Z619,Z619⟩,⟨Z1371,Z4076,Z1371,Z1371⟩,(R u71 Z1991 71),Z2660⟩,⟨⟨Z860,Z3778,Z860,Z860⟩,⟨Z1508,Z4147,Z1508,Z1508⟩,Z2185,Z2792⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u60 (R u57 Z3002 57) 60),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z3956,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1682 65),Z2360⟩,⟨⟨Z503,(R u64 Z3280 64),Z503,Z503⟩,⟨Z1263,(R Z4024 u112 112),Z1263,Z1263⟩,Z1841,Z2580⟩,⟨⟨(R u70 Z673 70),Z3574,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u60 Z1390 60),Z4093,(R u60 Z1390 60),(R u60 Z1390 60)⟩,(R Z2061 u112 112),Z2692⟩,⟨⟨Z896,Z3835,Z896,Z896⟩,Z1528,Z2217,Z2818⟩⟩⟩,⟨⟨⟨⟨Z35,Z2857,Z35,Z35⟩,⟨Z942,Z3901,Z942,Z942⟩,Z1569,Z2241⟩,⟨⟨(R u1 Z373 1),(R u57 Z3106 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1129 7),Z3978,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1733,Z2419⟩,⟨⟨Z558,Z3355,Z558,Z558⟩,⟨Z1316,Z4046,Z1316,Z1316⟩,Z1892,Z2623⟩,⟨⟨Z739,Z3658,Z739,Z739⟩,⟨Z1428,(R Z4115 u112 112),Z1428,Z1428⟩,(R u121 Z2109 121),Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2920 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z990,(R Z3924 u112 112),Z990,Z990⟩,Z1589,Z2300⟩,⟨⟨Z431,Z3203,Z431,Z431⟩,⟨Z1193,Z3994,Z1193,Z1193⟩,Z1775,(R u57 Z2496 57)⟩,⟨⟨Z580,Z3422,Z580,Z580⟩,⟨Z1350,Z4063,Z1350,Z1350⟩,(R u70 Z1946 70),Z2645⟩,⟨⟨(R u65 Z830 65),Z3733,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1479 u125 125),Z4133,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2158,Z2771⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u121 Z2943 121),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1035,Z3944,Z1035,Z1035⟩,(R Z1638 u128 128),Z2329⟩,⟨⟨Z469,(R (R Z3261 u125 125) u128 128),Z469,Z469⟩,⟨(R u57 Z1231 57),Z4012,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1824,Z2537⟩,⟨⟨(R Z628 u69 69),Z3509,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1375,Z4080,Z1375,Z1375⟩,(R u71 Z1999 71),(R u60 Z2664 60)⟩,⟨⟨Z873,Z3784,Z873,Z873⟩,⟨Z1512,Z4152,Z1512,Z1512⟩,Z2195,Z2797⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u57 Z3013 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1086 70),Z3960,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1693,Z2365⟩,⟨⟨Z510,Z3317,Z510,Z510⟩,⟨Z1283,Z4028,Z1283,Z1283⟩,Z1848,Z2588⟩,⟨⟨(R u70 Z679 70),Z3589,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u60 Z1395 60),Z4097,(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R u57 Z2070 57),(R Z2698 u124 124)⟩,⟨⟨Z905,Z3841,Z905,Z905⟩,Z1533,Z2221,Z2835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2840,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z919,Z3873,Z919,Z919⟩,Z1546,(R u60 Z2226 60)⟩,⟨⟨Z315,(R u121 Z3038 121),Z315,Z315⟩,⟨(R u70 Z1097 70),Z3965,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1710,(R Z2378 u112 112)⟩,⟨⟨Z522,Z3323,Z522,Z522⟩,⟨(R Z1295 u58 58),Z4034,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1860,Z2593⟩,⟨⟨(R u71 Z714 71),Z3613,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1407,Z4103,Z1407,Z1407⟩,(R u57 Z2080 57),Z2719⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2888,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z3908,Z951,Z951⟩,Z1575,Z2258⟩,⟨⟨(R u65 Z399 65),(R u57 Z3117 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1148 71),Z3983,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1744,Z2425⟩,⟨⟨Z565,Z3378,Z565,Z565⟩,⟨Z1321,Z4051,Z1321,Z1321⟩,(R Z1904 u69 69),Z2628⟩,⟨⟨Z777,Z3708,Z777,Z777⟩,⟨Z1456,Z4121,Z1456,Z1456⟩,Z2126,(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z187,(R u57 Z2927 57),Z187,Z187⟩,⟨Z1002,Z3929,Z1002,Z1002⟩,Z1615,Z2306⟩,⟨⟨Z443,(R (R Z3208 u125 125) u128 128),Z443,Z443⟩,⟨Z1202,(R Z3999 u112 112),Z1202,Z1202⟩,Z1784,(R u57 Z2505 57)⟩,⟨⟨Z607,Z3439,Z607,Z607⟩,⟨Z1360,Z4068,Z1360,Z1360⟩,Z1952,Z2650⟩,⟨⟨Z840,Z3756,Z840,Z840⟩,⟨Z1487,Z4139,Z1487,Z1487⟩,Z2165,Z2784⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z2979 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z3949,Z1045,Z1045⟩,(R u1 Z1653 1),Z2335⟩,⟨⟨Z481,(R u64 (R u60 Z3269 60) 64),Z481,Z481⟩,⟨(R u121 Z1251 121),Z4017,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1832,(R Z2563 u58 58)⟩,⟨⟨(R u6 Z650 6),Z3563,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1380,Z4085,Z1380,Z1380⟩,Z2005,Z2677⟩,⟨⟨Z882,Z3801,Z882,Z882⟩,⟨Z1518,Z4158,Z1518,Z1518⟩,Z2205,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2845,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,Z3880,Z928,Z928⟩,Z1561,(R u60 Z2233 60)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3050 u124 124),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1103 70),Z3969,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1721,Z2383⟩,⟨⟨Z550,Z3331,Z550,Z550⟩,⟨Z1303,Z4038,Z1303,Z1303⟩,Z1880,Z2604⟩,⟨⟨(R u71 Z723 71),Z3642,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1415,Z4107,Z1415,Z1415⟩,(R u121 Z2096 121),Z2724⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2906 u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z977,Z3914,Z977,Z977⟩,Z1581,(R (R Z2274 u112 112) u124 124)⟩,⟨⟨(R u65 Z408 65),(R u57 Z3124 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1155 71),Z3987,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1757,(R Z2433 u112 112)⟩,⟨⟨Z572,Z3385,Z572,Z572⟩,⟨Z1330,(R Z4055 u112 112),Z1330,Z1330⟩,(R u6 Z1920 6),Z2638⟩,⟨⟨Z792,Z3715,Z792,Z792⟩,⟨Z1462,Z4125,Z1462,Z1462⟩,(R Z2141 u58 58),Z2758⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z2932 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1013,Z3935,Z1013,Z1013⟩,Z1621,Z2315⟩,⟨⟨Z454,Z3254,Z454,Z454⟩,⟨Z1212,Z4003,Z1212,Z1212⟩,Z1795,(R u121 Z2522 121)⟩,⟨⟨Z613,Z3479,Z613,Z613⟩,⟨Z1368,Z4072,Z1368,Z1368⟩,(R u7 Z1977 7),(R u60 Z2655 60)⟩,⟨⟨Z854,Z3763,Z854,Z854⟩,⟨Z1499,(R Z4143 u112 112),Z1499,Z1499⟩,Z2169,Z2788⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2999,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1054 u69 69),Z3953,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1676 65),Z2341⟩,⟨⟨Z495,(R u64 (R u60 Z3276 60) 64),Z495,Z495⟩,⟨(R u121 Z1258 121),Z4021,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1837,Z2573⟩,⟨⟨(R u70 Z667 70),Z3569,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1386,Z4090,Z1386,Z1386⟩,Z2043,Z2685⟩,⟨⟨Z892,Z3823,Z892,Z892⟩,⟨Z1523,Z4164,Z1523,Z1523⟩,Z2211,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2850,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z3897,Z935,Z935⟩,Z1565,(R u60 Z2237 60)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u64 (R u60 Z3069 60) 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1120 7),Z3975,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1727,Z2389⟩,⟨⟨Z555,Z3339,Z555,Z555⟩,⟨Z1311,Z4042,Z1311,Z1311⟩,Z1886,Z2619⟩,⟨⟨(R u71 Z730 71),Z3652,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1425 u124 124),Z4112,(R Z1425 u124 124),(R Z1425 u124 124)⟩,(R u121 Z2104 121),Z2733⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2910 u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z984,Z3921,Z984,Z984⟩,Z1585,Z2283⟩,⟨⟨Z417,(R Z3183 u58 58),Z417,Z417⟩,⟨Z1187,Z3991,Z1187,Z1187⟩,Z1769,Z2488⟩,⟨⟨Z577,Z3412,Z577,Z577⟩,⟨Z1346,Z4059,Z1346,Z1346⟩,(R u70 Z1940 70),Z2642⟩,⟨⟨(R u65 Z824 65),Z3721,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1476 u125 125),Z4130,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2150,Z2764⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 Z2937 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),Z3940,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1635 u128 128),(R Z2326 u125 125)⟩,⟨⟨Z463,(R (R Z3258 u125 125) u128 128),Z463,Z463⟩,⟨(R u57 Z1225 57),Z4007,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1799,(R u121 Z2529 121)⟩,⟨⟨Z622,Z3496,Z622,Z622⟩,⟨Z1372,Z4077,Z1372,Z1372⟩,(R u71 Z1993 71),(R u60 Z2661 60)⟩,⟨⟨Z863,Z3780,Z863,Z863⟩,⟨Z1509,Z4148,Z1509,Z1509⟩,Z2191,Z2793⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u60 (R u57 Z3003 57) 60),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),Z3957,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1684 65),Z2361⟩,⟨⟨Z504,(R u64 (R u60 Z3281 60) 64),Z504,Z504⟩,⟨Z1269,Z4025,Z1269,Z1269⟩,Z1843,Z2581⟩,⟨⟨(R u70 Z674 70),Z3577,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u60 Z1391 60),(R Z4094 u112 112),(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R Z2063 u112 112),(R Z2694 u124 124)⟩,⟨⟨Z897,Z3837,Z897,Z897⟩,Z1529,Z2218,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2858,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z945,Z3902,Z945,Z945⟩,Z1570,(R u60 Z2242 60)⟩,⟨⟨(R u1 Z379 1),(R u57 Z3110 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1139 71),Z3979,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1736,Z2420⟩,⟨⟨Z559,Z3372,Z559,Z559⟩,⟨Z1317,Z4047,Z1317,Z1317⟩,Z1895,Z2624⟩,⟨⟨Z760,Z3670,Z760,Z760⟩,⟨Z1430,Z4116,Z1430,Z1430⟩,Z2112,(R Z2747 u125 125)⟩⟩,⟨⟨⟨Z141,(R u57 Z2921 57),Z141,Z141⟩,⟨Z998,Z3925,Z998,Z998⟩,(R u64 Z1594 64),Z2301⟩,⟨⟨Z433,Z3204,Z433,Z433⟩,⟨Z1194,Z3995,Z1194,Z1194⟩,Z1777,(R u57 Z2497 57)⟩,⟨⟨Z590,Z3427,Z590,Z590⟩,⟨Z1353,Z4064,Z1353,Z1353⟩,(R u70 Z1947 70),Z2646⟩,⟨⟨(R u65 Z832 65),Z3735,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1480 u125 125),Z4134,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2160,Z2780⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z2944 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1037,Z3945,Z1037,Z1037⟩,(R Z1639 u128 128),Z2330⟩,⟨⟨Z472,(R Z3263 u125 125),Z472,Z472⟩,⟨(R u57 Z1234 57),Z4013,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1825,Z2541⟩,⟨⟨(R Z630 u69 69),Z3515,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1376,Z4081,Z1376,Z1376⟩,(R u71 Z2000 71),(R u60 Z2665 60)⟩,⟨⟨Z875,Z3786,Z875,Z875⟩,⟨Z1513,Z4153,Z1513,Z1513⟩,Z2196,Z2800⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z3014 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1089 70),Z3961,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1695,Z2372⟩,⟨⟨Z512,Z3318,Z512,Z512⟩,⟨(R Z1291 u58 58),Z4030,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1849,Z2589⟩,⟨⟨Z682,Z3591,Z682,Z682⟩,⟨Z1402,Z4098,Z1402,Z1402⟩,(R u57 Z2072 57),(R Z2699 u124 124)⟩,⟨⟨Z907,Z3854,Z907,Z907⟩,Z1534,Z2222,Z2836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z3874,Z924,Z924⟩,Z1547,Z2227⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z3039 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1099 70),Z3966,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1715,(R Z2379 u112 112)⟩,⟨⟨Z525,Z3325,Z525,Z525⟩,⟨Z1297,Z4035,Z1297,Z1297⟩,Z1866,Z2594⟩,⟨⟨(R u71 Z717 71),Z3620,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1409,Z4104,Z1409,Z1409⟩,(R u57 Z2081 57),Z2721⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2889,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z973,Z3910,Z973,Z973⟩,Z1576,Z2264⟩,⟨⟨(R u65 Z402 65),(R u57 Z3118 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1150 71),Z3984,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1745,Z2427⟩,⟨⟨Z566,Z3380,Z566,Z566⟩,⟨Z1322,Z4052,Z1322,Z1322⟩,Z1905,Z2630⟩,⟨⟨(R Z787 u112 112),Z3710,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1457,Z4122,Z1457,Z1457⟩,Z2132,Z2753⟩⟩,⟨⟨⟨Z188,(R u57 Z2928 57),Z188,Z188⟩,⟨Z1003,Z3930,Z1003,Z1003⟩,Z1616,Z2307⟩,⟨⟨Z450,(R Z3209 u125 125),Z450,Z450⟩,⟨Z1204,(R Z4000 u112 112),Z1204,Z1204⟩,Z1786,(R u57 Z2506 57)⟩,⟨⟨Z609,Z3446,Z609,Z609⟩,⟨Z1365,(R Z4069 u112 112),Z1365,Z1365⟩,Z1958,Z2651⟩,⟨⟨Z845,Z3759,Z845,Z845⟩,⟨Z1488,(R Z4140 u112 112),Z1488,Z1488⟩,Z2166,Z2785⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z2980 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1048,Z3950,Z1048,Z1048⟩,(R u65 Z1670 65),Z2337⟩,⟨⟨Z484,(R u64 (R u60 Z3270 60) 64),Z484,Z484⟩,⟨(R u121 Z1252 121),Z4018,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1833,(R Z2565 u58 58)⟩,⟨⟨(R u6 Z651 6),Z3564,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u60 Z1382 60),Z4086,(R u60 Z1382 60),(R u60 Z1382 60)⟩,Z2011,Z2679⟩,⟨⟨Z884,Z3803,Z884,Z884⟩,⟨Z1519,Z4160,Z1519,Z1519⟩,Z2206,Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2846,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z3881,Z929,Z929⟩,Z1562,Z2234⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u64 (R u60 Z3057 60) 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1105,Z3970,Z1105,Z1105⟩,Z1722,Z2385⟩,⟨⟨Z551,Z3333,Z551,Z551⟩,⟨Z1307,Z4039,Z1307,Z1307⟩,Z1881,Z2615⟩,⟨⟨(R u71 Z726 71),Z3644,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1418,Z4108,Z1418,Z1418⟩,(R u121 Z2098 121),Z2725⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2907 u128 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z978,Z3916,Z978,Z978⟩,Z1582,(R (R Z2275 u112 112) u124 124)⟩,⟨⟨(R u65 Z409 65),Z3158,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1156 71),Z3988,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1760,(R u64 Z2438 64)⟩,⟨⟨Z574,Z3386,Z574,Z574⟩,⟨Z1336,Z4056,Z1336,Z1336⟩,(R u6 Z1924 6),Z2639⟩,⟨⟨(R u1 Z798 1),Z3716,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1465,Z4126,Z1465,Z1465⟩,(R Z2143 u58 58),Z2759⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z2933 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1019,Z3936,Z1019,Z1019⟩,Z1624,Z2317⟩,⟨⟨Z457,Z3255,Z457,Z457⟩,⟨Z1216,Z4004,Z1216,Z1216⟩,Z1796,(R u121 Z2523 121)⟩,⟨⟨Z616,Z3481,Z616,Z616⟩,⟨Z1369,Z4073,Z1369,Z1369⟩,(R u7 Z1978 7),(R u60 Z2656 60)⟩,⟨⟨Z856,Z3775,Z856,Z856⟩,⟨Z1505,(R Z4145 u112 112),Z1505,Z1505⟩,Z2170,Z2790⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u60 (R u57 Z3000 57) 60),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1056 u69 69),Z3954,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1679 65),Z2342⟩,⟨⟨Z496,(R u64 (R u60 Z3277 60) 64),Z496,Z496⟩,⟨(R u121 Z1260 121),Z4022,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1838,Z2574⟩,⟨⟨(R u70 Z668 70),Z3570,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u60 Z1388 60),Z4091,(R u60 Z1388 60),(R u60 Z1388 60)⟩,Z2049,Z2686⟩,⟨⟨Z894,Z3830,Z894,Z894⟩,⟨Z1525,Z4167,Z1525,Z1525⟩,Z2214,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2855,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,Z3898,Z937,Z937⟩,Z1566,(R u60 Z2239 60)⟩,⟨⟨Z368,(R u64 (R u60 Z3070 60) 64),Z368,Z368⟩,⟨(R u7 Z1122 7),Z3976,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1730,Z2393⟩,⟨⟨Z556,Z3341,Z556,Z556⟩,⟨Z1312,Z4043,Z1312,Z1312⟩,Z1889,Z2620⟩,⟨⟨(R u71 Z732 71),Z3653,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1426 u124 124),Z4113,(R Z1426 u124 124),(R Z1426 u124 124)⟩,(R u121 Z2106 121),Z2736⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2911 u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,Z3922,Z986,Z986⟩,Z1586,Z2297⟩,⟨⟨Z421,Z3201,Z421,Z421⟩,⟨Z1190,Z3992,Z1190,Z1190⟩,Z1773,(R u57 Z2490 57)⟩,⟨⟨Z578,Z3415,Z578,Z578⟩,⟨Z1347,Z4061,Z1347,Z1347⟩,(R u70 Z1941 70),Z2643⟩,⟨⟨(R u65 Z826 65),Z3722,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1477 u125 125),Z4131,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2154,Z2766⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z2938 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,Z3942,Z1032,Z1032⟩,(R Z1636 u128 128),(R Z2327 u125 125)⟩,⟨⟨Z466,(R (R Z3259 u125 125) u128 128),Z466,Z466⟩,⟨(R u57 Z1226 57),Z4008,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1820,(R u121 Z2531 121)⟩,⟨⟨Z625,Z3500,Z625,Z625⟩,⟨Z1373,Z4078,Z1373,Z1373⟩,(R u71 Z1994 71),(R u60 Z2662 60)⟩,⟨⟨Z866,Z3782,Z866,Z866⟩,⟨Z1510,Z4149,Z1510,Z1510⟩,Z2193,Z2794⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u57 Z3010 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),Z3958,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1685 65),Z2362⟩,⟨⟨Z506,(R u64 (R u60 Z3282 60) 64),Z506,Z506⟩,⟨Z1271,Z4026,Z1271,Z1271⟩,Z1846,Z2583⟩,⟨⟨(R u70 Z676 70),Z3578,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u60 Z1393 60),Z4095,(R u60 Z1393 60),(R u60 Z1393 60)⟩,Z2064,(R Z2695 u124 124)⟩,⟨⟨Z898,Z3839,Z898,Z898⟩,Z1530,Z2219,Z2833⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2859,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z947,Z3904,Z947,Z947⟩,Z1571,(R u60 Z2243 60)⟩,⟨⟨(R u1 Z382 1),(R u57 Z3111 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1142 71),Z3980,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1741,Z2421⟩,⟨⟨Z560,Z3373,Z560,Z560⟩,⟨Z1318,Z4048,Z1318,Z1318⟩,(R Z1900 u69 69),Z2625⟩,⟨⟨Z766,Z3689,Z766,Z766⟩,⟨Z1450,Z4117,Z1450,Z1450⟩,Z2117,(R Z2748 u125 125)⟩⟩,⟨⟨⟨Z161,(R u57 Z2922 57),Z161,Z161⟩,⟨Z999,Z3926,Z999,Z999⟩,(R u64 Z1603 64),Z2302⟩,⟨⟨Z437,(R (R Z3205 u125 125) u128 128),Z437,Z437⟩,⟨Z1196,Z3996,Z1196,Z1196⟩,Z1778,(R u57 Z2499 57)⟩,⟨⟨Z596,Z3432,Z596,Z596⟩,⟨Z1354,Z4065,Z1354,Z1354⟩,(R u70 Z1949 70),Z2647⟩,⟨⟨(R u65 Z834 65),Z3737,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1481,Z4135,Z1481,Z1481⟩,Z2161,Z2781⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R u121 Z2945 121) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1039,Z3946,Z1039,Z1039⟩,Z1640,Z2332⟩,⟨⟨Z473,(R u64 (R u60 Z3265 60) 64),Z473,Z473⟩,⟨(R u57 Z1235 57),Z4014,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1826,Z2553⟩,⟨⟨(R Z631 u69 69),Z3519,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1377,(R Z4082 u112 112),Z1377,Z1377⟩,(R u71 Z2002 71),(R u60 Z2667 60)⟩,⟨⟨Z876,Z3787,Z876,Z876⟩,⟨Z1514,Z4154,Z1514,Z1514⟩,Z2200,Z2801⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z3015 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1091 70),Z3962,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1696,Z2374⟩,⟨⟨Z516,Z3319,Z516,Z516⟩,⟨(R Z1292 u58 58),Z4031,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1850,Z2590⟩,⟨⟨Z686,Z3593,Z686,Z686⟩,⟨Z1403,Z4100,Z1403,Z1403⟩,(R u57 Z2074 57),Z2700⟩,⟨⟨Z909,Z3861,Z909,Z909⟩,Z1535,Z2223,Z2837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z2843,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z3875,Z925,Z925⟩,Z1549,(R u60 Z2229 60)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z3040 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1100 70),Z3967,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1716,(R Z2381 u112 112)⟩,⟨⟨Z526,Z3327,Z526,Z526⟩,⟨Z1300,Z4036,Z1300,Z1300⟩,Z1869,Z2597⟩,⟨⟨(R u71 Z720 71),Z3633,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1412,(R Z4105 u112 112),Z1412,Z1412⟩,(R u57 Z2083 57),Z2722⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2892,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z974,Z3912,Z974,Z974⟩,Z1578,(R (R Z2270 u112 112) u124 124)⟩,⟨⟨(R u65 Z403 65),(R u57 Z3122 57),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1152 71),Z3985,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1746,(R Z2430 u112 112)⟩,⟨⟨Z567,Z3382,Z567,Z567⟩,⟨Z1324,Z4053,Z1324,Z1324⟩,(R u6 Z1912 6),Z2636⟩,⟨⟨(R Z789 u112 112),Z3712,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1459,Z4123,Z1459,Z1459⟩,(R Z2138 u58 58),Z2754⟩⟩,⟨⟨⟨Z189,(R (R u57 Z2929 57) u58 58),Z189,Z189⟩,⟨Z1004,Z3931,Z1004,Z1004⟩,Z1618,Z2311⟩,⟨⟨Z451,Z3211,Z451,Z451⟩,⟨Z1207,Z4001,Z1207,Z1207⟩,Z1789,(R u121 Z2516 121)⟩,⟨⟨Z610,Z3469,Z610,Z610⟩,⟨Z1366,Z4070,Z1366,Z1366⟩,(R u7 Z1965 7),(R u60 Z2652 60)⟩,⟨⟨Z847,Z3760,Z847,Z847⟩,⟨Z1493,(R Z4141 u112 112),Z1493,Z1493⟩,Z2167,Z2786⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 Z2981 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1051 u69 69),Z3951,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1673 65),Z2339⟩,⟨⟨Z490,(R u64 (R u60 Z3271 60) 64),Z490,Z490⟩,⟨(R u121 Z1255 121),Z4019,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1835,Z2570⟩,⟨⟨(R u70 Z661 70),Z3566,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u60 Z1384 60),Z4088,(R u60 Z1384 60),(R u60 Z1384 60)⟩,Z2034,Z2680⟩,⟨⟨Z886,Z3805,Z886,Z886⟩,⟨Z1520,Z4161,Z1520,Z1520⟩,Z2207,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2847,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,Z3882,Z931,Z931⟩,Z1563,(R u60 Z2235 60)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u64 (R u60 Z3058 60) 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,Z3971,Z1110,Z1110⟩,Z1724,Z2387⟩,⟨⟨Z553,Z3335,Z553,Z553⟩,⟨Z1309,(R Z4040 u112 112),Z1309,Z1309⟩,Z1883,Z2616⟩,⟨⟨(R u71 Z727 71),Z3645,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1423 u124 124),Z4109,(R Z1423 u124 124),(R Z1423 u124 124)⟩,(R u121 Z2100 121),Z2729⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2908,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,Z3918,Z980,Z980⟩,Z1583,Z2276⟩,⟨⟨(R u65 Z411 65),(R u64 Z3172 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1158,Z3989,Z1158,Z1158⟩,Z1763,(R u64 Z2449 64)⟩,⟨⟨Z575,Z3390,Z575,Z575⟩,⟨Z1344,Z4057,Z1344,Z1344⟩,(R u70 Z1935 70),Z2640⟩,⟨⟨Z814,Z3718,Z814,Z814⟩,⟨Z1466,Z4127,Z1466,Z1466⟩,Z2144,Z2760⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z2934 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1022,Z3937,Z1022,Z1022⟩,Z1627,(R Z2323 u125 125)⟩,⟨⟨Z459,Z3256,Z459,Z459⟩,⟨(R u57 Z1220 57),Z4005,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1797,(R u121 Z2525 121)⟩,⟨⟨Z618,Z3486,Z618,Z618⟩,⟨Z1370,Z4075,Z1370,Z1370⟩,(R u71 Z1988 71),(R u60 Z2658 60)⟩,⟨⟨Z858,Z3776,Z858,Z858⟩,⟨Z1507,(R Z4146 u112 112),Z1507,Z1507⟩,Z2179,Z2791⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u60 (R u57 Z3001 57) 60),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1057,Z3955,Z1057,Z1057⟩,(R u65 Z1681 65),Z2353⟩,⟨⟨Z501,(R u64 Z3278 64),Z501,Z501⟩,⟨(R u121 Z1261 121),Z4023,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1839,Z2579⟩,⟨⟨(R u70 Z670 70),Z3572,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1389,Z4092,Z1389,Z1389⟩,(R Z2059 u112 112),Z2689⟩,⟨⟨Z895,Z3833,Z895,Z895⟩,Z1526,Z2216,Z2817⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2856,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,Z3900,Z939,Z939⟩,Z1567,(R u60 Z2240 60)⟩,⟨⟨(R u1 Z370 1),(R (R u60 (R Z3076 u58 58) 60) u188 188),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1124 7),Z3977,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1731,Z2394⟩,⟨⟨Z557,Z3353,Z557,Z557⟩,⟨Z1314,Z4044,Z1314,Z1314⟩,Z1890,Z2621⟩,⟨⟨Z735,Z3656,Z735,Z735⟩,⟨(R Z1427 u124 124),Z4114,(R Z1427 u124 124),(R Z1427 u124 124)⟩,(R u121 Z2107 121),Z2738⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2919 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z989,(R Z3923 u112 112),Z989,Z989⟩,Z1587,Z2299⟩,⟨⟨Z424,Z3202,Z424,Z424⟩,⟨Z1191,Z3993,Z1191,Z1191⟩,Z1774,(R u57 Z2493 57)⟩,⟨⟨Z579,Z3417,Z579,Z579⟩,⟨Z1349,Z4062,Z1349,Z1349⟩,(R u70 Z1944 70),Z2644⟩,⟨⟨(R u65 Z828 65),Z3724,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1478 u125 125),(R Z4132 u112 112),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2156,Z2770⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z2942 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1034,Z3943,Z1034,Z1034⟩,(R Z1637 u128 128),(R Z2328 u125 125)⟩,⟨⟨Z468,(R (R Z3260 u125 125) u128 128),Z468,Z468⟩,⟨(R u57 Z1229 57),Z4011,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1823,(R u121 Z2532 121)⟩,⟨⟨(R Z627 u69 69),Z3508,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1374,Z4079,Z1374,Z1374⟩,(R u71 Z1997 71),Z2663⟩,⟨⟨Z872,Z3783,Z872,Z872⟩,⟨Z1511,Z4151,Z1511,Z1511⟩,Z2194,Z2796⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u57 Z3011 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1077 6),Z3959,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1687,Z2363⟩,⟨⟨Z507,(R u64 (R u60 Z3283 60) 64),Z507,Z507⟩,⟨Z1272,Z4027,Z1272,Z1272⟩,Z1847,Z2586⟩,⟨⟨(R u70 Z677 70),Z3579,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u60 Z1394 60),Z4096,(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R u57 Z2067 57),(R Z2697 u124 124)⟩,⟨⟨Z902,Z3840,Z902,Z902⟩,Z1532,Z2220,Z2834⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u64 Z2867 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z949,Z3906,Z949,Z949⟩,Z1572,Z2251⟩,⟨⟨Z391,(R u57 Z3112 57),Z391,Z391⟩,⟨(R u71 Z1144 71),Z3981,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1742,Z2422⟩,⟨⟨Z563,Z3375,Z563,Z563⟩,⟨Z1319,Z4049,Z1319,Z1319⟩,(R Z1901 u69 69),Z2626⟩,⟨⟨Z768,Z3690,Z768,Z768⟩,⟨Z1451,Z4118,Z1451,Z1451⟩,Z2119,(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z163,(R u57 Z2923 57),Z163,Z163⟩,⟨Z1000,Z3927,Z1000,Z1000⟩,(R u64 Z1607 64),Z2303⟩,⟨⟨Z440,(R (R Z3206 u125 125) u128 128),Z440,Z440⟩,⟨Z1198,Z3997,Z1198,Z1198⟩,Z1780,(R u57 Z2502 57)⟩,⟨⟨Z599,Z3433,Z599,Z599⟩,⟨Z1356,Z4066,Z1356,Z1356⟩,(R u70 Z1950 70),Z2648⟩,⟨⟨(R u65 Z835 65),Z3739,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1482,Z4136,Z1482,Z1482⟩,Z2162,Z2782⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2977 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,Z3947,Z1041,Z1041⟩,(R u1 Z1644 1),Z2333⟩,⟨⟨Z474,(R u64 Z3266 64),Z474,Z474⟩,⟨(R u121 Z1246 121),Z4015,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1828,Z2557⟩,⟨⟨Z633,Z3524,Z633,Z633⟩,⟨Z1378,Z4083,Z1378,Z1378⟩,(R u71 Z2003 71),Z2674⟩,⟨⟨Z878,Z3789,Z878,Z878⟩,⟨Z1516,Z4156,Z1516,Z1516⟩,Z2201,Z2802⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u121 Z3036 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1093 70),(R Z3963 u112 112),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1701,(R Z2376 u112 112)⟩,⟨⟨Z519,Z3320,Z519,Z519⟩,⟨(R Z1293 u58 58),Z4032,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1851,Z2591⟩,⟨⟨(R u7 Z703 7),Z3598,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1404,Z4101,Z1404,Z1404⟩,(R u57 Z2076 57),Z2707⟩,⟨⟨Z913,Z3866,Z913,Z913⟩,Z1537,Z2224,Z2838⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
