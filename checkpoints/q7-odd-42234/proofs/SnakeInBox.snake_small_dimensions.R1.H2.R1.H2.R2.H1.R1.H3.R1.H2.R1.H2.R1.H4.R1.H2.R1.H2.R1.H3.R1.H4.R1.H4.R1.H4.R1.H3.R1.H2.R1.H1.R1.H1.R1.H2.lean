import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2464929 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132506789388489) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 3506485) (lf 11476983971) (lf 11476983971)) (node (lf 105016045559987) (lf 12080431156) (lf 105016045559987) (lf 105016045559987)) (lf 62128917192783)) (node (node (lf 1302673) (lf 1144046262788374734) (lf 1302673) (lf 1302673)) (node (lf 128104984289447) (lf 3539301) (lf 128104984289447) (lf 128104984289447)) (node (lf 69823350956063) (lf 128657491050586) (lf 69823350956063) (lf 69823350956063)) (lf 1777753)) (node (node (lf 10671562903) (lf 141304358756543) (lf 10671562903) (lf 10671562903)) (node (lf 12819226795) (lf 14630821978) (lf 12819226795) (lf 12819226795)) (lf 13624729795) (lf 53332555767837)) (node (node (lf 6241394717) (lf 3514795) (lf 6241394717) (lf 6241394717)) (node (lf 1499191) (lf 12483436602) (lf 1499191) (lf 1499191)) (lf 8560262142083443769480) (lf 106390194929471083827036192))) (node (node (node (lf 73733) (lf 7449960523) (lf 73733) (lf 73733)) (node (lf 88255274414894044026257412) (lf 3506497) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738222026805) (lf 136351656640566) (lf 35738222026805) (lf 35738222026805)) (lf 8855378520966094717072)) (node (node (lf 1319057) (lf 132507192074449) (lf 1319057) (lf 1319057)) (node (lf 1400875) (lf 3539313) (lf 1400875) (lf 1400875)) (node (lf 105015911309487) (lf 138553766936676) (lf 105015911309487) (lf 105015911309487)) (lf 16711950553)) (node (node (lf 84626873552489231146975240) (lf 70927023743041) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751783085) (lf 17046741118) (lf 106114751783085) (lf 106114751783085)) (lf 125907571876035) (lf 123709890928845)) (node (node (lf 1302559) (lf 3293455) (lf 1302559) (lf 1302559)) (node (lf 35737953558581) (lf 15704662122) (lf 35737953558581) (lf 35737953558581)) (lf 129206509461699) (lf 8302034753247350751392))) (node (node (node (lf 1630343) (lf 7584178221) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 3162443) (lf 1368103) (lf 1368103)) (node (lf 95509714830349899919622172) (lf 116561118134336) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1531274456747122756)) (node (node (lf 14161240211) (lf 991335) (lf 14161240211) (lf 14161240211)) (node (lf 1053944579064430763) (lf 3506557) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 96716463925156082222497824) (lf 139654889193596) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 52233044189259)) (node (node (lf 6789122479188201341064) (lf 141304358969585) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170915) (lf 12886007872) (lf 12148170915) (lf 12148170915)) (lf 56630151012419) (lf 53332690034719)) (node (node (lf 12819095707) (lf 3490073) (lf 12819095707) (lf 12819095707)) (node (lf 66524816023577) (lf 119856968712216) (lf 66524816023577) (lf 66524816023577)) (lf 630853) (lf 128108474425509))) (node (node (node (lf 1286289) (lf 62129856929895) (lf 1286289) (lf 1286289)) (node (lf 819750800901554310) (lf 3539291) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 139100905971885) (lf 131954818023496) (lf 139100905971885) (lf 139100905971885)) (lf 972894631594852500)) (node (node (lf 117108525670547) (lf 1153058409375531192) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685025453) (lf 10201636888) (lf 12685025453) (lf 12685025453)) (lf 141300197728433) (lf 8191345281055680184474)) (node (node (lf 120409073885339) (lf 9482770506746634698944) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447603) (lf 16107233392) (lf 103916265447603) (lf 103916265447603)) (lf 99135754527527676485861384) (lf 140202699612367)) (node (node (lf 106113677910169) (lf 3211559) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614280857) (lf 123156577386536) (lf 136901614280857) (lf 136901614280857)) (lf 6375989319) (lf 66528037642343)))) (node (node (node (node (lf 9518817198302440767492) (lf 128108474212521) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 3391803) (lf 15235113123) (lf 15235113123)) (node (lf 103916399648923) (lf 138550545711156) (lf 103916399648923) (lf 103916399648923)) (lf 101553310987325458780586000)) (node (node (lf 1433735) (lf 1144045712696787118) (lf 1433735) (lf 1433735)) (node (lf 128104984289445) (lf 3457383) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823216705583) (lf 139652607492186) (lf 69823216705583) (lf 69823216705583)) (lf 66526426865737)) (node (node (lf 12282159251) (lf 140754602934462) (lf 12282159251) (lf 12282159251)) (node (lf 16040583343) (lf 15301910628) (lf 16040583343) (lf 16040583343)) (lf 8338874188302428700867) (lf 68725718556701)) (node (node (lf 85837127663781805736280084) (lf 3211529) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101717107957911) (lf 13422960712) (lf 101717107957911) (lf 101717107957911)) (lf 50032947060803) (lf 123710025212065))) (node (node (node (lf 1122437) (lf 131407411962059) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 3490115) (lf 99517413499043) (lf 99517413499043)) (node (lf 33539064504365) (lf 109963645616186) (lf 33539064504365) (lf 33539064504365)) (lf 14698586323)) (node (node (lf 1543675923) (lf 132506789224625) (lf 1543675923) (lf 1543675923)) (node (lf 10994736874783114616866) (lf 3424633) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 140200551866527) (lf 16643981414) (lf 140200551866527) (lf 140200551866527)) (lf 16711884953)) (node (node (lf 84628054252200188107194376) (lf 70926889590849) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132504104607919) (lf 1187975) (lf 132504104607919) (lf 132504104607919)) (lf 117111747322053) (lf 139103322218653)) (node (node (lf 6375612447) (lf 3178773) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558569) (lf 16644186232) (lf 35737953558569) (lf 35737953558569)) (lf 1053955576194228418) (lf 9445746396616225063072))) (node (node (node (lf 79791760533807327459983364) (lf 8389484621) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540153895) (lf 3260753) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115557187741) (lf 12885737536) (lf 106115557187741) (lf 106115557187741)) (lf 1531274456545656852)) (node (node (lf 46730922074131) (lf 843831) (lf 46730922074131) (lf 46730922074131)) (node (lf 3020251173) (lf 3441023) (lf 3020251173) (lf 3020251173)) (lf 96718788228421268019740704) (lf 1558297154291458074)) (node (node (lf 7969822190145161576584) (lf 141304358904001) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12282388627) (lf 14228185172) (lf 12282388627) (lf 12282388627)) (lf 13893181639) (lf 15101321435)) (node (node (lf 14966841503) (lf 3244315) (lf 14966841503) (lf 14966841503)) (node (lf 101717107974297) (lf 128653061865496) (lf 101717107974297) (lf 101717107974297)) (lf 14832738507) (lf 127558718603428))) (node (node (node (lf 1417349) (lf 62129856897071) (lf 1417349) (lf 1417349)) (node (lf 57727649128485) (lf 3342687) (lf 57727649128485) (lf 57727649128485)) (node (lf 9298023808194401697948) (lf 119860995244116) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 14564352151)) (node (node (lf 117110136316053) (lf 8389369917) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 12080685108) (lf 3288719403) (lf 3288719403)) (lf 9445602264933595480224) (lf 999919527894007962)) (node (node (lf 120409073868947) (lf 3187075) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996995733) (lf 16912539772) (lf 103915996995733) (lf 103915996995733)) (lf 110514274869385) (lf 9371954918371161129118)) (node (node (lf 8264866511433774596240) (lf 3457321) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 136901614182553) (lf 131952670539816) (lf 136901614182553) (lf 136901614182553)) (lf 14966989007) (lf 57731273269289)))) (node (node (node (node (lf 1204359) (lf 136904835670185) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 3309885) (lf 55528088969251) (lf 55528088969251)) (node (lf 105015911211163) (lf 109963377180726) (lf 105015911211163) (lf 105015911211163)) (lf 132505178595533)) (node (node (lf 1695919) (lf 7584210993) (lf 1695919) (lf 1695919)) (node (lf 101716705222793) (lf 3342701) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115691405487) (lf 131956428636256) (lf 106115691405487) (lf 106115691405487)) (lf 53332287234073)) (node (node (lf 18143619768341) (lf 70927023841401) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695688745) (lf 15704563818) (lf 62125695688745) (lf 62125695688745)) (lf 55531042021443) (lf 123709890977997)) (node (node (lf 14832345243) (lf 3244301) (lf 14832345243) (lf 14832345243)) (node (lf 100617327796375) (lf 14630920282) (lf 100617327796375) (lf 100617327796375)) (lf 58829979607107) (lf 141302345490593))) (node (node (node (lf 1105927) (lf 130857656139978) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 3342661) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723570860061) (lf 125356808634426) (lf 68723570860061) (lf 68723570860061)) (lf 1728707)) (node (node (lf 10134659219) (lf 1153054011731607728) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 3539321) (lf 129204227498147) (lf 129204227498147)) (node (lf 9371810785588751548590) (lf 136355146301546) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 136903762026697)) (node (node (lf 119307280507029) (lf 70926621089889) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607913) (lf 11275395112) (lf 132504104607913) (lf 132504104607913)) (lf 7822338331541218279556) (lf 8265136760400524181660)) (node (node (lf 4228112407) (lf 3211543) (lf 4228112407) (lf 4228112407)) (node (lf 35737953542185) (lf 17046839422) (lf 35737953542185) (lf 35737953542185)) (lf 1679437) (lf 15772442819))) (node (node (node (lf 7379382255801213173892) (lf 7584129069) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811120685952352403462) (lf 3424597) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139100906021045) (lf 138551351017536) (lf 139100906021045) (lf 139100906021045)) (lf 121510330785941)) (node (node (lf 46732801155093) (lf 141303956185305) (lf 46732801155093) (lf 46732801155093)) (node (lf 401453) (lf 1105925) (lf 401453) (lf 401453)) (lf 141300197744829) (lf 122610379350219)) (node (node (lf 50031738740763) (lf 141304224751809) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 15033491552) (lf 1482805) (lf 1482805)) (lf 40136939708425) (lf 15101321423)) (node (node (lf 53328528793625) (lf 3211553) (lf 53328528793625) (lf 53328528793625)) (node (lf 136902151184567) (lf 139648178307096) (lf 136902151184567) (lf 136902151184567)) (lf 990906280989769924) (lf 61029808136231))) (node (node (node (lf 1679533) (lf 110621361574202983892762670) (lf 1679533) (lf 1679533)) (node (lf 89464347790445215167578120) (lf 3473761) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 35738356244535) (lf 128657088397396) (lf 35738356244535) (lf 35738356244535)) (lf 14967005335)) (node (node (lf 7822230218758660702340) (lf 17181941948) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228243495) (lf 12483338298) (lf 4228243495) (lf 4228243495)) (lf 4765294659) (lf 68725987057755)) (node (node (lf 981886983818403986) (lf 3252619) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101716973625493) (lf 10201735192) (lf 101716973625493) (lf 101716973625493)) (lf 119311039013061) (lf 53332689952801)) (node (node (lf 1335331) (lf 3309867) (lf 1335331) (lf 1335331)) (node (lf 9150449853405299277976) (lf 100067638165556) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 16040714443) (lf 66527500738633)))) (node (node (node (node (lf 1597587) (lf 1117020815994978472) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 3375425) (lf 55528357437477) (lf 55528357437477)) (node (lf 855787295844155546) (lf 125356540198966) (lf 855787295844155546) (lf 855787295844155546)) (lf 132505178579145)) (node (node (lf 270353) (lf 7583965233) (lf 270353) (lf 270353)) (node (lf 8560081976655523119240) (lf 3441009) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691372703) (lf 15301656676) (lf 106115691372703) (lf 106115691372703)) (lf 14564368585)) (node (node (lf 31337759301641) (lf 70927023808625) (lf 31337759301641) (lf 31337759301641)) (node (lf 62126769446957) (lf 16644087928) (lf 62126769446957) (lf 62126769446957)) (lf 97926681079912863791333380) (lf 139103053766869)) (node (node (lf 12684861589) (lf 3162383) (lf 12684861589) (lf 12684861589)) (node (lf 828762948696850582) (lf 15302008932) (lf 828762948696850582) (lf 828762948696850582)) (lf 120410282221763) (lf 141302345474257))) (node (node (node (lf 581639) (lf 1071985919098699946) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 3424585) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723839311917) (lf 136351925076026) (lf 68723839311917) (lf 68723839311917)) (lf 1744981)) (node (node (lf 10403111059) (lf 1859763) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 3391869) (lf 129205167055019) (lf 129205167055019)) (node (lf 9371806279240076607646) (lf 138554572243056) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 136904298930329)) (node (node (lf 119309428007063) (lf 141304359002361) (lf 119309428007063) (lf 119309428007063)) (node (lf 8855301943827497287824) (lf 12214919222) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8412670172896167501956) (lf 9298167940976408625308)) (node (node (lf 10805829783) (lf 3326231) (lf 10805829783) (lf 10805829783)) (node (lf 66524279119913) (lf 102264782405656) (lf 66524279119913) (lf 66524279119913)) (lf 5436448837) (lf 7047258181))) (node (node (node (lf 630801) (lf 8389435437) (lf 630801) (lf 630801)) (node (lf 100617059360931) (lf 3359067) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115557138589) (lf 123158724870216) (lf 106115557138589) (lf 106115557138589)) (lf 119311307415701)) (node (node (lf 83418980840616371454885892) (lf 140754200363224) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879686315) (lf 1187845) (lf 11879686315) (lf 11879686315)) (lf 141300197744801) (lf 121510733373595)) (node (node (lf 102815008792731) (lf 141303956250849) (lf 102815008792731) (lf 102815008792731)) (node (lf 1387141674337476628) (lf 1106022) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 99135754527527676485877828) (lf 140202833862815)) (node (node (lf 53330676293661) (lf 3195173) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288703145) (lf 105564391079976) (lf 106115288703145) (lf 106115288703145)) (lf 6376005711) (lf 62129454243941))) (node (node (node (lf 647185) (lf 140203907735759) (lf 647185) (lf 647185)) (node (lf 97318121824421) (lf 3391845) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356211759) (lf 139652204838996) (lf 35738356211759) (lf 35738356211759)) (lf 122060287918230)) (node (node (lf 10256632915856606773254) (lf 2089087) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11879702695) (lf 13422862408) (lf 11879702695) (lf 11879702695)) (lf 13356277955) (lf 51133398294557)) (node (node (lf 1946378261) (lf 3350935) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571348) (lf 12080783412) (lf 846777897163571348) (lf 846777897163571348)) (lf 8560262142083443769540) (lf 106390194929471084095537232)) (node (node (lf 11208532131) (lf 3375413) (lf 11208532131) (lf 11208532131)) (node (lf 11584834534455803985946) (lf 116560312827956) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8781650092566125297862) (lf 66528037642281))))) (node (node (node (node (node (lf 286739) (lf 132506789388457) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 3522869) (lf 12013854883) (lf 12013854883)) (node (lf 105016045559979) (lf 128654940913716) (lf 105016045559979) (lf 105016045559979)) (lf 53331750395977)) (node (node (lf 1433745) (lf 1144046262788374702) (lf 1433745) (lf 1433745)) (node (lf 128105521160359) (lf 3359079) (lf 128105521160359) (lf 128105521160359)) (node (lf 34638576148527) (lf 131956025983066) (lf 34638576148527) (lf 34638576148527)) (lf 53332287332425)) (node (node (lf 12282175639) (lf 140203773386943) (lf 12282175639) (lf 12282175639)) (node (lf 16040452267) (lf 15033171973) (lf 16040452267) (lf 16040452267)) (lf 15235342531) (lf 68725987057741)) (node (node (lf 4093878293) (lf 3547567) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835849238) (lf 12885426193) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8560262142083443753096) (lf 106390194929469984315408416))) (node (node (node (lf 172037) (lf 7449960491) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 3522881) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738222026797) (lf 138550679928886) (lf 35738222026797) (lf 35738222026797)) (lf 8855446076609906966672)) (node (node (lf 1450129) (lf 141303419363505) (lf 1450129) (lf 1450129)) (node (lf 32438747504683) (lf 3252619) (lf 32438747504683) (lf 32438747504683)) (node (lf 105015911309471) (lf 139653278580836) (lf 105015911309471) (lf 105015911309471)) (lf 15101272217)) (node (node (lf 84628054252200188107210772) (lf 70927023611969) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132503030849709) (lf 139271) (lf 132503030849709) (lf 132503030849709)) (lf 117111747289283) (lf 139103322218709)) (node (node (lf 2214846491) (lf 3326223) (lf 2214846491) (lf 2214846491)) (node (lf 31339772813353) (lf 16107044881) (lf 31339772813353) (lf 31339772813353)) (lf 129207314800843) (lf 9445746397716005191840))) (node (node (node (lf 1122313) (lf 8389484645) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 3342667) (lf 56627600613411) (lf 56627600613411)) (node (lf 95509714816837451367415836) (lf 119859653066816) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 12544200349672429617172)) (node (node (lf 7748434236364146507923) (lf 991287) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053944579064422562) (lf 3539325) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 96718788228421268288241712) (lf 52233044189211)) (node (node (lf 7969714099905612644488) (lf 141304358969569) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12148170899) (lf 13422362631) (lf 12148170899) (lf 12148170899)) (lf 12027628456416746422278) (lf 69825498701903)) (node (node (lf 14966579355) (lf 3522841) (lf 14966579355) (lf 14966579355)) (node (lf 66524279021593) (lf 123155503644696) (lf 66524279021593) (lf 66524279021593)) (lf 761933) (lf 125909316706469))) (node (node (node (lf 1417361) (lf 69826572574827) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 3277149) (lf 1384489) (lf 1384489)) (node (lf 139100905971869) (lf 136352864600136) (lf 139100905971869) (lf 139100905971869)) (lf 990909030104334484)) (node (node (lf 117110136283283) (lf 1153058409375531192) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992677) (lf 11274616837) (lf 12684992677) (lf 12684992677)) (lf 7121298999747529801888) (lf 999920078253867162)) (node (node (lf 102815008776339) (lf 9482770504547611443392) (lf 102815008776339) (lf 102815008776339)) (node (lf 101716973740197) (lf 16643981319) (lf 101716973740197) (lf 101716973740197)) (lf 114912455614661) (lf 140202699612319)) (node (node (lf 123705863954585) (lf 3375401) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288604825) (lf 125355600674856) (lf 106115288604825) (lf 106115288604825)) (lf 7449862223) (lf 62129454243913)))) (node (node (node (node (lf 1204357) (lf 136905372803273) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 3440955) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916399583387) (lf 139650057355316) (lf 103916399583387) (lf 103916399583387)) (lf 101553901283135817486237712)) (node (node (lf 1695879) (lf 1974385) (lf 1695879) (lf 1695879)) (node (lf 101716168319113) (lf 3539303) (lf 101716168319113) (lf 101716168319113)) (node (lf 69823216705567) (lf 125359358771296) (lf 69823216705567) (lf 69823216705567)) (lf 48933972287513)) (node (node (lf 12282224791) (lf 1153061708313116862) (lf 12282224791) (lf 12282224791)) (node (lf 8781505959783715651750) (lf 835589) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1613893) (lf 105180088500219139439820828)) (node (node (lf 10805813403) (lf 3227913) (lf 10805813403) (lf 10805813403)) (node (lf 105015777091735) (lf 14227767313) (lf 105015777091735) (lf 105015777091735)) (lf 58829979623499) (lf 123710025179345))) (node (node (node (lf 1220741) (lf 131407411962027) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 3178821) (lf 125905692565667) (lf 125905692565667)) (node (lf 33539064504349) (lf 116560715481146) (lf 33539064504349) (lf 33539064504349)) (lf 14295916739)) (node (node (lf 1812111379) (lf 1153054011731804368) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 3449251) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200551833775) (lf 16912449638) (lf 140200551833775) (lf 140200551833775)) (lf 123709622493385)) (node (node (lf 88520954929301) (lf 70926889525345) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751766697) (lf 10200743943) (lf 106114751766697) (lf 106114751766697)) (lf 125907840344261) (lf 139103053717709)) (node (node (lf 2080595991) (lf 3227925) (lf 2080595991) (lf 2080595991)) (node (lf 35737953558553) (lf 16912449553) (lf 35737953558553) (lf 35737953558553)) (lf 1053962173398221003) (lf 15772459235))) (node (node (node (lf 79791760605864921497911300) (lf 8389484589) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003266595) (lf 3342673) (lf 56628003266595) (lf 56628003266595)) (node (lf 139101174472891) (lf 128655746220096) (lf 139101174472891) (lf 139101174472891)) (lf 12544200349672429617172)) (node (node (lf 46732801122323) (lf 1684415537923014710) (lf 46732801122323) (lf 46732801122323)) (node (lf 368683) (lf 3506559) (lf 368683) (lf 368683)) (lf 96718788228420168508112928) (lf 12765570287955624935450)) (node (node (lf 7969822190145161560200) (lf 141304358772929) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824099) (lf 14630469639) (lf 12550824099) (lf 12550824099)) (lf 13893165251) (lf 123710025195727)) (node (node (lf 8191210140627843104918) (lf 3277083) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297269) (lf 131951596797976) (lf 136901614297269) (lf 136901614297269)) (lf 14027432133) (lf 1044961022799544484))) (node (node (node (lf 1679493) (lf 69826572574799) (lf 1679493) (lf 1679493)) (node (lf 57727649128457) (lf 3375457) (lf 57727649128457) (lf 57727649128457)) (node (lf 9298023808194401632412) (lf 123159530176596) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 14967054535)) (node (node (lf 117110136348821) (lf 1711438235534327868) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 12214255621) (lf 4228259887) (lf 4228259887)) (lf 9445602264933327044768) (lf 1810525)) (node (node (lf 837756402579759250) (lf 3195139) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 99517816152213) (lf 17046683655) (lf 99517816152213) (lf 99517816152213)) (lf 128107132035271) (lf 1843297)) (node (node (lf 8265006124671624773776) (lf 3506473) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7084382990303170461848) (lf 136350717116456) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 16040730831) (lf 66528037642341)))) (node (node (node (node (lf 1335431) (lf 1117024664621449416) (lf 1335431) (lf 1335431)) (node (lf 55528357404707) (lf 3277119) (lf 55528357404707) (lf 55528357404707)) (node (lf 102816351084699) (lf 116560447045686) (lf 102816351084699) (lf 102816351084699)) (lf 123709085573321)) (node (node (lf 927837191354318982) (lf 62129856716849) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521225897) (lf 3285391) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115691405471) (lf 136354475212896) (lf 106115691405471) (lf 106115691405471)) (lf 66526963769369)) (node (node (lf 18143619768329) (lf 70927023841393) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446959) (lf 16107044869) (lf 62126769446959) (lf 62126769446959)) (lf 46734412161093) (lf 139103322218715)) (node (node (lf 10805813397) (lf 3260685) (lf 10805813397) (lf 10805813397)) (node (lf 105015642742935) (lf 15033171985) (lf 105015642742935) (lf 105015642742935)) (lf 12175328513094859710530) (lf 123709890961617))) (node (node (node (lf 73735) (lf 130857656139946) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 3162439) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738221977645) (lf 12483084346) (lf 35738221977645) (lf 35738221977645)) (lf 1728659)) (node (node (lf 10403094675) (lf 9445818464106941382832) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 3187075) (lf 129205167038635) (lf 129205167038635)) (node (lf 9371810785588751548574) (lf 138554169589866) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 119311307448473)) (node (node (lf 101715631349911) (lf 70926621089857) (lf 101715631349911) (lf 101715631349911)) (node (lf 7084346957107568115856) (lf 12080021511) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8412634141899923931268) (lf 9298167940976811344028)) (node (node (lf 6375596055) (lf 3227927) (lf 6375596055) (lf 6375596055)) (node (lf 35737953542169) (lf 92369177608216) (lf 35737953542169) (lf 35737953542169)) (lf 5436448843) (lf 15772442787))) (node (node (node (lf 7379454313395251101828) (lf 8389533773) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218610196643) (lf 3473749) (lf 96218610196643) (lf 96218610196643)) (node (lf 139100906021037) (lf 139650862661696) (lf 139100906021037) (lf 139100906021037)) (lf 117112149942421)) (node (node (lf 46732801187861) (lf 141303956185273) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009381) (lf 1089543) (lf 4094009381) (lf 4094009381)) (lf 106115691389089) (lf 122610379350171)) (node (node (lf 50031738707987) (lf 141304224686305) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661720085) (lf 15301640199) (lf 33538661720085) (lf 33538661720085)) (lf 57729796874309) (lf 17114603743)) (node (node (lf 53330676293663) (lf 3359011) (lf 53330676293663) (lf 53330676293663)) (node (lf 101717107875993) (lf 98967321215016) (lf 101717107875993) (lf 101717107875993)) (lf 1695823) (lf 6912794663))) (node (node (node (lf 918828892453732484) (lf 140203907735787) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826474012186542088) (lf 3490145) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 35738356244527) (lf 131955623329876) (lf 35738356244527) (lf 35738356244527)) (lf 14161600663)) (node (node (lf 7822230220957683957892) (lf 140754468700348) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 12885426181) (lf 7449600047) (lf 7449600047)) (lf 5033730115) (lf 53332555816989)) (node (node (lf 981886983952621714) (lf 3260675) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103915996881045) (lf 11274616849) (lf 103915996881045) (lf 103915996881045)) (lf 128107132035269) (lf 70925010313297)) (node (node (lf 2617548835) (lf 3522863) (lf 2617548835) (lf 2617548835)) (node (lf 1531963) (lf 102266661453876) (lf 1531963) (lf 1531963)) (lf 14966972615) (lf 66527500738601)))) (node (node (node (node (lf 1597603) (lf 1117024664621220008) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 3408193) (lf 55528894308389) (lf 55528894308389)) (node (lf 846779546229620890) (lf 12214648886) (lf 846779546229620890) (lf 846779546229620890)) (lf 132506252353741)) (node (node (lf 401425) (lf 62129454063665) (lf 401425) (lf 401425)) (node (lf 8560118005452542083208) (lf 3457393) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 140200686117047) (lf 128658162139236) (lf 140200686117047) (lf 140200686117047)) (lf 16711885013)) (node (node (lf 48932092846103) (lf 70927023808609) (lf 48932092846103) (lf 48932092846103)) (node (lf 62126769446953) (lf 16912449541) (lf 62126769446953) (lf 62126769446953)) (lf 97926681115943859833552900) (lf 121510733455517)) (node (node (lf 14832345237) (lf 3211535) (lf 14832345237) (lf 14832345237)) (node (lf 855785096552431766) (lf 835601) (lf 855785096552431766) (lf 855785096552431766)) (lf 129206375243971) (lf 141302345474209))) (node (node (node (lf 1122439) (lf 7584178277) (lf 1122439) (lf 1122439)) (node (lf 8412526037914533249156) (lf 3457353) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723839311901) (lf 138550948364346) (lf 68723839311901) (lf 68723839311901)) (lf 51133264076869)) (node (node (lf 12013723795) (lf 1728691) (lf 12013723795) (lf 12013723795)) (node (lf 129205167022243) (lf 3416479) (lf 129205167022243) (lf 129205167022243)) (node (lf 1581121) (lf 139654083887216) (lf 1581121) (lf 1581121)) (lf 136903761928345)) (node (node (lf 101715631349909) (lf 141304359002353) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827363070096) (lf 12482723847) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1630279) (lf 1826911)) (node (node (lf 12819112095) (lf 3408153) (lf 12819112095) (lf 12819112095)) (node (lf 66524279119897) (lf 105563317338136) (lf 66524279119897) (lf 66524279119897)) (lf 6241787981) (lf 6778560549))) (node (node (node (lf 237573) (lf 13429734147099646853164) (lf 237573) (lf 237573)) (node (lf 783718705347707014) (lf 3391835) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 139101174472885) (lf 125357748158536) (lf 139101174472885) (lf 139101174472885)) (lf 121510330671253)) (node (node (lf 99516071190675) (lf 140754200363192) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611234469) (lf 1089553) (lf 11611234469) (lf 11611234469)) (lf 106115557171377) (lf 122610245066955)) (node (node (lf 120407194837147) (lf 141303956250817) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387139475112755220) (lf 15704342535) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 99135164195684672269221896) (lf 14967070927)) (node (node (lf 53330676293657) (lf 3227941) (lf 53330676293657) (lf 53330676293657)) (node (lf 136902151184565) (lf 109962437656616) (lf 136902151184565) (lf 136902151184565)) (lf 5302214727) (lf 66527500755045))) (node (node (node (lf 385055) (lf 140203907735727) (lf 385055) (lf 385055)) (node (lf 101716168335525) (lf 3424613) (lf 101716168335525) (lf 101716168335525)) (node (lf 35738356211743) (lf 123159932829786) (lf 35738356211743) (lf 35738356211743)) (lf 118761350283414)) (node (node (lf 100615582834835) (lf 14093889002892771967038) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819243183) (lf 14227767301) (lf 12819243183) (lf 12819243183)) (lf 13624713411) (lf 68725718605853)) (node (node (lf 4093878299) (lf 3416479) (lf 4093878299) (lf 4093878299)) (node (lf 828761849185206420) (lf 12214255633) (lf 828761849185206420) (lf 828761849185206420)) (lf 7969930299079227113608) (lf 106389051217826615441096736)) (node (node (lf 11476967587) (lf 3391797) (lf 11476967587) (lf 11476967587)) (node (lf 1414164371881812010) (lf 119858847760436) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 1712209) (lf 62129453998121))))) (node (node (node (node (node (lf 548883) (lf 136904835899593) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 3408183) (lf 15235080355) (lf 15235080355)) (node (lf 105016045559963) (lf 131953475846196) (lf 105016045559963) (lf 105016045559963)) (lf 62128917192781)) (node (node (lf 1695889) (lf 1080995317913600174) (lf 1695889) (lf 1695889)) (node (lf 128104447402121) (lf 3408231) (lf 128104447402121) (lf 128104447402121)) (node (lf 34638576148511) (lf 136354072559706) (lf 34638576148511) (lf 34638576148511)) (lf 66526963769429)) (node (node (lf 100615985488019) (lf 140754603065566) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226791) (lf 15033475168) (lf 12819226791) (lf 12819226791)) (lf 14161633475) (lf 68725987057693)) (node (node (lf 6241361941) (lf 3383707) (lf 6241361941) (lf 6241361941)) (node (lf 105015777091763) (lf 12886089792) (lf 105015777091763) (lf 105015777091763)) (lf 1663051) (lf 123710025212121))) (node (node (node (lf 303109) (lf 7181262891) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 3547567) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738222026781) (lf 139650191573046) (lf 35738222026781) (lf 35738222026781)) (lf 8855446076609906933904)) (node (node (lf 1712273) (lf 141303419314385) (lf 1712273) (lf 1712273)) (node (lf 58827831894059) (lf 3309943) (lf 58827831894059) (lf 58827831894059)) (node (lf 140200551866551) (lf 15704342630) (lf 140200551866551) (lf 140200551866551)) (lf 16711885001)) (node (node (lf 84628054252196339615170568) (lf 70926889590897) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106114751783081) (lf 1187847) (lf 106114751783081) (lf 106114751783081)) (lf 125907840311491) (lf 123709890928797)) (node (node (lf 2214846487) (lf 3358995) (lf 2214846487) (lf 2214846487)) (node (lf 31339772813337) (lf 16107315312) (lf 31339772813337) (lf 31339772813337)) (lf 129207314768067) (lf 9445746397716005126304))) (node (node (node (lf 40134926082057) (lf 7181475917) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239724216359) (lf 3178833) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115557187765) (lf 123158187999296) (lf 106115557187765) (lf 106115557187765)) (lf 1531274456747122708)) (node (node (lf 1220629) (lf 1040487) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 3359103) (lf 1417261) (lf 1417261)) (lf 96718788228421268288241696) (lf 52232909840411)) (node (node (lf 7969822190145161576596) (lf 141304358969537) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550856883) (lf 13422878792) (lf 12550856883) (lf 12550856883)) (lf 113812943986883) (lf 69825498701855)) (node (node (lf 12819095703) (lf 3162395) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719541) (lf 125354526933016) (lf 106115288719541) (lf 106115288719541)) (lf 14027432139) (lf 128108474179749))) (node (node (node (lf 1679505) (lf 69826572574823) (lf 1679505) (lf 1679505)) (node (lf 22542605918217) (lf 3342685) (lf 22542605918217) (lf 22542605918217)) (node (lf 7084401006900703232156) (lf 138551887888456) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 990910679573102740)) (node (node (lf 99516339658901) (lf 2072701) (lf 99516339658901) (lf 99516339658901)) (node (lf 846773498580123812) (lf 11275378728) (lf 846773498580123812) (lf 846773498580123812)) (lf 9445602264933595545776) (lf 999920078253801626)) (node (node (lf 120407194820755) (lf 9482761497348356702400) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973740181) (lf 16644104312) (lf 101716973740181) (lf 101716973740181)) (lf 119310502125765) (lf 17114587343)) (node (node (lf 106113677893785) (lf 3408169) (lf 106113677893785) (lf 106113677893785)) (node (lf 136902151184553) (lf 11275124776) (lf 136902151184553) (lf 136902151184553)) (lf 14027448523) (lf 62129454243881)))) (node (node (node (node (lf 1335429) (lf 136905372803241) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 3522875) (lf 1351717) (lf 1351717)) (node (lf 105015911276715) (lf 102266795671606) (lf 105015911276715) (lf 105015911276715)) (lf 101553901350691461298487312)) (node (node (lf 1433759) (lf 8657969263) (lf 1433759) (lf 1433759)) (node (lf 128105521160357) (lf 3391851) (lf 128105521160357) (lf 128105521160357)) (node (lf 96114251522628260181950494) (lf 15033221216) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 66526426865689)) (node (node (lf 6715326495144419672198) (lf 140203706269886) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1450033) (lf 1089638) (lf 1450033) (lf 1450033)) (lf 46734143692867) (lf 105181121517887267174711324)) (node (node (lf 10537361557) (lf 3178765) (lf 10537361557) (lf 10537361557)) (node (lf 101717107859607) (lf 14228267092) (lf 101717107859607) (lf 101717107859607)) (lf 50033081278531) (lf 141302345490649))) (node (node (node (lf 1351813) (lf 131407411765419) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 3195205) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570860085) (lf 119859250413626) (lf 68723570860085) (lf 68723570860085)) (lf 14295916691)) (node (node (lf 1812127763) (lf 1153054011731804336) (lf 1812127763) (lf 1812127763)) (node (lf 129204361732267) (lf 3473785) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200551833759) (lf 17046683750) (lf 140200551833759) (lf 140200551833759)) (lf 136904298930389)) (node (node (lf 84122774184073) (lf 70926889525313) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030833321) (lf 10201653272) (lf 132503030833321) (lf 132503030833321)) (lf 125908377215173) (lf 139103053717661)) (node (node (lf 4228112411) (lf 3277077) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023607) (lf 16912621692) (lf 66524816023607) (lf 66524816023607)) (lf 1053962173263995074) (lf 15369789635))) (node (node (node (lf 110512261243017) (lf 8389533797) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628540203047) (lf 3375445) (lf 56628540203047) (lf 56628540203047)) (node (lf 103916399665325) (lf 131954281152576) (lf 103916399665325) (lf 103916399665325)) (lf 119311307530437)) (node (node (lf 29139004497941) (lf 2039929) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703013) (lf 3539327) (lf 3288703013) (lf 3288703013)) (lf 106115691421881) (lf 1558296054712582170)) (node (node (lf 1269787) (lf 141304224751857) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 14630838362) (lf 12550824083) (lf 12550824083)) (lf 927851487757353094) (lf 140202833862875)) (node (node (lf 1318945) (lf 3440925) (lf 1318945) (lf 1318945)) (node (lf 106115288719529) (lf 136349643374616) (lf 106115288719529) (lf 106115288719529)) (lf 14832771277) (lf 125909249589412))) (node (node (node (lf 1417373) (lf 69826572574767) (lf 1417373) (lf 1417373)) (node (lf 89462576903014139050622984) (lf 3408225) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 9298023808193998979228) (lf 125358553464916) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 14967054487)) (node (node (lf 6641530511650192507012) (lf 141304224522429) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 12214902838) (lf 3154468903) (lf 3154468903)) (lf 9445602263833815416992) (lf 53332555817045)) (node (node (lf 981871590655615122) (lf 3219847) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447589) (lf 17046757502) (lf 103916265447589) (lf 103916265447589)) (lf 128107668906183) (lf 53332690018385)) (node (node (lf 8265006124671624741008) (lf 3522857) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9150449853405433594024) (lf 138549740404776) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 13893198023) (lf 62129454227529)))) (node (node (node (node (lf 1597575) (lf 1117024664621449384) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 3309887) (lf 55528894275619) (lf 55528894275619)) (node (lf 855787295844221098) (lf 119858981978166) (lf 855787295844221098) (lf 855787295844221098)) (lf 132505178595529)) (node (node (lf 1187857) (lf 7584161873) (lf 1187857) (lf 1187857)) (node (lf 6789194545579406164104) (lf 3342703) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 140200686117051) (lf 138553498501216) (lf 140200686117051) (lf 140200686117051)) (lf 66526426767385)) (node (node (lf 31338296188951) (lf 70927023841377) (lf 31338296188951) (lf 31338296188951)) (node (lf 35737416605737) (lf 16107217008) (lf 35737416605737) (lf 35737416605737)) (lf 55531042054213) (lf 123709890977949)) (node (node (lf 12684894365) (lf 3293453) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552530086) (lf 15033573472) (lf 855785096552530086) (lf 855785096552530086)) (lf 120410416455883) (lf 141302345474265))) (node (node (node (lf 188423) (lf 130857655943338) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 3375433) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738221977629) (lf 128655343566906) (lf 35738221977629) (lf 35738221977629)) (lf 14698569923)) (node (node (lf 12013707411) (lf 1153054011328954544) (lf 12013707411) (lf 12013707411)) (node (lf 102816082649251) (lf 3219847) (lf 102816082649251) (lf 102816082649251)) (node (lf 9371810785588751483038) (lf 139653681234026) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 136903762026649)) (node (node (lf 119307817394327) (lf 70926620958785) (lf 119307817394327) (lf 119307817394327)) (node (lf 8855234388183685070992) (lf 12080701492) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8412670170696942895236) (lf 9298167940976811278492)) (node (node (lf 6375858207) (lf 3277079) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023605) (lf 98966247473176) (lf 66524816023605) (lf 66524816023605)) (lf 5167996997) (lf 1053967672365564066))) (node (node (node (lf 237585) (lf 8389533741) (lf 237585) (lf 237585)) (node (lf 100616656707747) (lf 3490133) (lf 100616656707747) (lf 100616656707747)) (node (lf 139100906021021) (lf 116561655005256) (lf 139100906021021) (lf 139100906021021)) (lf 121510599237829)) (node (node (lf 83417800140907063963435012) (lf 141303956054201) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 368677) (lf 1106053) (lf 368677) (lf 368677)) (lf 141300197744825) (lf 121510733439179)) (node (node (lf 10404224882845128286226) (lf 141304224686273) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608667668) (lf 15301927012) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 44535120437257) (lf 15101321375)) (node (node (lf 35736342732825) (lf 3391779) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614297257) (lf 100066832859176) (lf 136901614297257) (lf 136901614297257)) (lf 5436465227) (lf 13208364209916567142438))) (node (node (node (lf 253969) (lf 132507192090831) (lf 253969) (lf 253969)) (node (lf 89464347826477860678582280) (lf 3514795) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35738356244511) (lf 136353669906516) (lf 35738356244511) (lf 35738356244511)) (lf 14966907031)) (node (node (lf 7822230220957885309060) (lf 16980345020) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 91277957943850287122169894) (lf 12885991488) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5033746499) (lf 51133398294605)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (node (lf 6936804533563976614036) (lf 11275477032) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 128107668906181) (lf 53332555735073)) (node (node (lf 2885984291) (lf 3178801) (lf 2885984291) (lf 2885984291)) (node (lf 34638710399003) (lf 105565196386356) (lf 34638710399003) (lf 34638710399003)) (lf 16040714439) (lf 57731139051561)))) (node (node (node (node (lf 873787397950718084) (lf 9150666052578913616040) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 3440961) (lf 55528894341157) (lf 55528894341157)) (node (lf 855786745484361882) (lf 128655075131446) (lf 855786745484361882) (lf 855786745484361882)) (lf 132506252353737)) (node (node (lf 663569) (lf 111225898279995991730552880) (lf 663569) (lf 663569)) (node (lf 8560118009301034123400) (lf 3482023) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 140200686117039) (lf 131956697071716) (lf 140200686117039) (lf 140200686117039)) (lf 14564368537)) (node (node (lf 31338296188937) (lf 70927023808577) (lf 31338296188937) (lf 31338296188937)) (node (lf 91882494582086001678942224) (lf 16912523388) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 112713432342723) (lf 139103053766861)) (node (node (lf 14832607389) (lf 3244303) (lf 14832607389) (lf 14832607389)) (node (lf 855784546461073558) (lf 1187942) (lf 855784546461073558) (lf 855784546461073558)) (lf 129207314784459) (lf 141302345441441))) (node (node (node (lf 1237127) (lf 8389533803) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 3490121) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723570810909) (lf 139650460008506) (lf 68723570810909) (lf 68723570810909)) (lf 51133264076821)) (node (node (lf 14161207443) (lf 15168323762) (lf 14161207443) (lf 14161207443)) (node (lf 837765199746654370) (lf 3441021) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 70922862583841) (lf 138555109113976) (lf 70922862583841) (lf 70922862583841)) (lf 9150593986187708924056)) (node (node (lf 101715094446217) (lf 141304359002337) (lf 101715094446217) (lf 101715094446217)) (node (lf 12282405043) (lf 12483354682) (lf 12282405043) (lf 12282405043)) (lf 56629748359235) (lf 53332690034767)) (node (node (lf 14966595743) (lf 3424537) (lf 14966595743) (lf 14966595743)) (node (lf 35737953443865) (lf 109961363914776) (lf 35737953443865) (lf 35737953443865)) (lf 663629) (lf 1603338648727093284))) (node (node (node (lf 368645) (lf 13429788190295175299116) (lf 368645) (lf 368645)) (node (lf 819747502366670982) (lf 3440987) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 139101174472877) (lf 13422608456) (lf 139101174472877) (lf 139101174472877)) (lf 990910679573217476)) (node (node (lf 117108257235091) (lf 140754200232120) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992683) (lf 1187973) (lf 12684992683) (lf 12684992683)) (lf 106115557171361) (lf 122610245001371)) (node (node (lf 102814874558611) (lf 141303956119745) (lf 102814874558611) (lf 102814874558611)) (node (lf 1387141674136010772) (lf 15704580202) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 99135754527523827993837576) (lf 17114587355)) (node (node (lf 87046200935750735069642768) (lf 3309861) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 101716973658265) (lf 116559507521576) (lf 101716973658265) (lf 101716973658265)) (lf 6375989323) (lf 57731273498697))) (node (node (node (lf 647199) (lf 140203773485263) (lf 647199) (lf 647199)) (node (lf 92919941079177) (lf 3457381) (lf 92919941079177) (lf 92919941079177)) (node (lf 69823350956087) (lf 125358956118106) (lf 69823350956087) (lf 69823350956087)) (lf 122060287819926)) (node (node (lf 10268893331) (lf 141304358887647) (lf 10268893331) (lf 10268893331)) (node (lf 16040468655) (lf 14228168788) (lf 16040468655) (lf 16040468655)) (lf 14161584323) (lf 53332555767885)) (node (node (lf 6241361947) (lf 3449251) (lf 6241361947) (lf 6241361947)) (node (lf 846776247694688404) (lf 12215001142) (lf 846776247694688404) (lf 846776247694688404)) (lf 8560226109437932765320) (lf 106390194929471084095537184)) (node (node (lf 12013838499) (lf 3424565) (lf 12013838499) (lf 12013838499)) (node (lf 1414164371881811994) (lf 123157382692916) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 53331750412361) (lf 66527500509225))))) (node (node (node (node (node (lf 548899) (lf 136904835899561) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 3359035) (lf 12013887651) (lf 12013887651)) (node (lf 103916399648939) (lf 136351522422836) (lf 103916399648939) (lf 103916399648939)) (lf 62128917192777)) (node (node (lf 1302663) (lf 1144046262788145326) (lf 1302663) (lf 1302663)) (node (lf 101716705222821) (lf 3424615) (lf 101716705222821) (lf 101716705222821)) (node (lf 69823216705591) (lf 138553095848026) (lf 69823216705591) (lf 69823216705591)) (lf 53332287332377)) (node (node (lf 10671546515) (lf 140754603065534) (lf 10671546515) (lf 10671546515)) (node (lf 16040452263) (lf 15301640197) (lf 16040452263) (lf 16040452263)) (lf 15235375299) (lf 68725718556749)) (node (node (lf 6241624093) (lf 3178761) (lf 6241624093) (lf 6241624093)) (node (lf 101717107957927) (lf 13422362641) (lf 101717107957927) (lf 101717107957927)) (lf 50033081294923) (lf 141302345490653))) (node (node (node (lf 565253) (lf 1630363545428901930) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 3391811) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723839311931) (lf 105565599039546) (lf 68723839311931) (lf 68723839311931)) (lf 1745107)) (node (node (lf 1204243) (lf 141303419314353) (lf 1204243) (lf 1204243)) (node (lf 58827831861283) (lf 3408249) (lf 58827831861283) (lf 58827831861283)) (node (lf 140200551866543) (lf 16107044966) (lf 140200551866543) (lf 140200551866543)) (lf 14564270233)) (node (node (lf 84628054252200188107210760) (lf 70926889590881) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132503030849705) (lf 1105937) (lf 132503030849705) (lf 132503030849705)) (lf 125908377182403) (lf 139103322218701)) (node (node (lf 4228128799) (lf 3522835) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136309) (lf 16643981329) (lf 66524279136309) (lf 66524279136309)) (lf 981897982156300482) (lf 9445746397715736690848))) (node (node (node (lf 79790579942186610048679940) (lf 7181475885) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003282983) (lf 3211601) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115557187757) (lf 125357211287616) (lf 106115557187757) (lf 106115557187757)) (lf 1531272257522401300)) (node (node (lf 29138736029715) (lf 1040439) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703019) (lf 3383707) (lf 3288703019) (lf 3288703019)) (lf 96718788228421268288176160) (lf 1558297154291458122)) (node (node (lf 7969822186296669536392) (lf 141304358904033) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12282388643) (lf 14227767303) (lf 12282388643) (lf 12282388643)) (lf 13490512067) (lf 12913288357382577569822)) (node (node (lf 14966579351) (lf 3195163) (lf 14966579351) (lf 14966579351)) (node (lf 101717107974313) (lf 10201382936) (lf 101717107974313) (lf 101717107974313)) (lf 13758980293) (lf 127558718603460))) (node (node (node (lf 1286277) (lf 62129856897103) (lf 1286277) (lf 1286277)) (node (lf 26940786647049) (lf 3318163) (lf 26940786647049) (lf 26940786647049)) (node (lf 9298023808194401697964) (lf 139651399532616) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 14967054547)) (node (node (lf 117108525703317) (lf 8658067549) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 12080021509) (lf 1433647) (lf 1433647)) (lf 9445602264933595545760) (lf 990912328639266970)) (node (node (lf 120409073901723) (lf 3162371) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996995749) (lf 16912449543) (lf 103915996995749) (lf 103915996995749)) (lf 128106595147973) (lf 17114587295)) (node (node (lf 7084274890716363292816) (lf 3424553) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136902151184537) (lf 128654135607336) (lf 136902151184537) (lf 136902151184537)) (lf 14027448519) (lf 66527500754985)))) (node (node (node (node (lf 1597573) (lf 132506789159081) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 3277117) (lf 29139809902627) (lf 29139809902627)) (node (lf 105015911276699) (lf 105565330604086) (lf 105015911276699) (lf 105015911276699)) (lf 123709085573325)) (node (node (lf 1695903) (lf 7584211025) (lf 1695903) (lf 1695903)) (node (lf 128104447385737) (lf 3309933) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115691405495) (lf 128657893703776) (lf 106115691405495) (lf 106115691405495)) (lf 66526963769417)) (node (node (lf 1253401) (lf 2105473) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 15704342533) (lf 35737416622121) (lf 35737416622121)) (lf 46734412128323) (lf 123709890978005)) (node (node (lf 12684861595) (lf 3195149) (lf 12684861595) (lf 12684861595)) (node (lf 105015642841239) (lf 14630469649) (lf 105015642841239) (lf 105015642841239)) (lf 58829979639883) (lf 141302345490641))) (node (node (node (lf 1613957) (lf 129207851638955) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 3227973) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570860077) (lf 123157785346106) (lf 68723570860077) (lf 68723570860077)) (lf 1794259)) (node (node (lf 1234000593027235859) (lf 1085498367650955440) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 102815948431523) (lf 3506553) (lf 102815948431523) (lf 102815948431523)) (node (lf 7084410014100092207262) (lf 131957099724906) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 123709622493337)) (node (node (lf 101715094462613) (lf 70926889394241) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607917) (lf 11274616839) (lf 132504104607917) (lf 132504104607917)) (lf 125908377247941) (lf 9298167940976811344076)) (node (node (lf 6375596059) (lf 3162391) (lf 6375596059) (lf 6375596059)) (node (lf 31339772715033) (lf 17046683665) (lf 31339772715033) (lf 31339772715033)) (lf 1053962173398212802) (lf 15369789603))) (node (node (node (lf 6198790635083801870468) (lf 7584129101) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811084653856798556166) (lf 3391829) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 103916399665309) (lf 136352327729216) (lf 103916399665309) (lf 103916399665309)) (lf 121510330785989)) (node (node (lf 46731190542357) (lf 13872528070709319761976) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094042157) (lf 57349) (lf 4094042157) (lf 4094042157)) (lf 106115691421873) (lf 122610379350227)) (node (node (lf 50031738724379) (lf 141304224751841) (lf 50031738724379) (lf 50031738724379)) (node (lf 6863008549520194945170) (lf 15033171975) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1646665) (lf 123710025195679)) (node (node (lf 35736342749209) (lf 3490077) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288719513) (lf 138548666662936) (lf 106115288719513) (lf 106115288719513)) (lf 14832738501) (lf 127558718357668))) (node (node (node (lf 1679517) (lf 69826438324327) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582308) (lf 3440993) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1564735) (lf 14227914836) (lf 1564735) (lf 1564735)) (lf 14564253847)) (node (node (lf 7822122132367603810436) (lf 17181941980) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243499) (lf 12482723845) (lf 4228243499) (lf 4228243499)) (lf 1597507) (lf 53332555817037)) (node (node (lf 981886983952629915) (lf 3227907) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447573) (lf 10200743953) (lf 103916265447573) (lf 103916265447573)) (lf 128106595147913) (lf 53332690018337)) (node (node (lf 8265006124671490523280) (lf 3162411) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9150449853405433495704) (lf 139649252048936) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 14966972619) (lf 62129454227497)))) (node (node (node (node (lf 1335443) (lf 1080992018976014504) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 3350935) (lf 29140078370853) (lf 29140078370853)) (node (lf 855787295844221082) (lf 123157516910646) (lf 855787295844221082) (lf 855787295844221082)) (lf 132506252353743)) (node (node (lf 139273) (lf 8657969201) (lf 139273) (lf 139273)) (node (lf 8560118009301034123428) (lf 3408241) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691372719) (lf 139653010145376) (lf 106115691372719) (lf 106115691372719)) (lf 15101272277)) (node (node (lf 48930482233367) (lf 70927023841345) (lf 48930482233367) (lf 48930482233367)) (node (lf 62125695672361) (lf 16643981317) (lf 62125695672361) (lf 62125695672361)) (lf 55531042086981) (lf 121510733455565)) (node (node (lf 14832378013) (lf 3326221) (lf 14832378013) (lf 14832378013)) (node (lf 855785096552530070) (lf 15301640209) (lf 855785096552530070) (lf 855785096552530070)) (lf 129206509478091) (lf 123709890961569))) (node (node (node (lf 319495) (lf 129207784521898) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 3408201) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723839311925) (lf 131953878499386) (lf 68723839311925) (lf 68723839311925)) (lf 14698569875)) (node (node (lf 14161191059) (lf 1859795) (lf 14161191059) (lf 14161191059)) (node (lf 129204361715875) (lf 3375485) (lf 129204361715875) (lf 129204361715875)) (node (lf 9371810785588483047582) (lf 136355548954736) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 136904298930377)) (node (node (lf 101715094462601) (lf 70926084087873) (lf 101715094462601) (lf 101715094462601)) (node (lf 8855301943827497320592) (lf 12214255623) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8412670172895966150788) (lf 9298154428528259072156)) (node (node (lf 10805829787) (lf 3293463) (lf 10805829787) (lf 10805829787)) (node (lf 31339638497305) (lf 100065759117336) (lf 31339638497305) (lf 31339638497305)) (lf 630859) (lf 1876069))) (node (node (node (lf 368657) (lf 8389435469) (lf 368657) (lf 368657)) (node (lf 100617059377319) (lf 3539285) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115557138605) (lf 119860189937736) (lf 106115557138605) (lf 106115557138605)) (lf 121510599237781)) (node (node (lf 83418980732527781374738436) (lf 136904835801273) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 499757) (lf 139269) (lf 499757) (lf 499757)) (lf 141300197744817) (lf 121510733439131)) (node (node (lf 10404368998033204142098) (lf 141304224555201) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1387141674337476644) (lf 835591) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 57729259970569) (lf 140202833862863)) (node (node (lf 53328528777241) (lf 3178789) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614297241) (lf 102265856147496) (lf 136901614297241) (lf 136901614297241)) (lf 5436465223) (lf 1908841))) (node (node (node (lf 385041) (lf 132507192090799) (lf 385041) (lf 385041)) (node (lf 89464347826477860678565896) (lf 3539297) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 69823350956091) (lf 138552693194836) (lf 69823350956091) (lf 69823350956091)) (lf 122060287918278)) (node (node (lf 1237015) (lf 140754468700348) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 13422362629) (lf 11879702699) (lf 11879702699)) (lf 1450199766641705027) (lf 68725718605909)) (node (node (lf 2214830107) (lf 3326211) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163571364) (lf 12080021521) (lf 846777897163571364) (lf 846777897163571364)) (lf 128106595131529) (lf 53332287299617)) (node (node (lf 1306066984232058915) (lf 3309873) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 34638576050203) (lf 109963242962996) (lf 34638576050203) (lf 34638576050203)) (lf 16040845519) (lf 66528037642313)))) (node (node (node (node (lf 1089541) (lf 1925227) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 3473729) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548349) (lf 131953610063926) (lf 1548349) (lf 1548349)) (lf 8265082710607389065360)) (node (node (lf 1187977) (lf 141303419363561) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034107016) (lf 3506545) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 140200686117023) (lf 136354743648356) (lf 140200686117023) (lf 140200686117023)) (lf 15101272265)) (node (node (lf 48930482233353) (lf 70927023743073) (lf 48930482233353) (lf 48930482233353)) (node (lf 97318524526761) (lf 17046683653) (lf 97318524526761) (lf 97318524526761)) (lf 117111478853827) (lf 139103053766813)) (node (node (lf 8117414157133615939732) (lf 3260687) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515577) (lf 15704342545) (lf 1515577) (lf 1515577)) (lf 120410416439491) (lf 9445746397716005191888))) (node (node (node (lf 1368199) (lf 7584178253) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 3539273) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 95507501207548606221221916) (lf 109964048269376) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 48933972254741)) (node (node (lf 12013756563) (lf 1040505) (lf 12013756563) (lf 12013756563)) (node (lf 1053937981860438178) (lf 3473789) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 35738222010401) (lf 139654620758136) (lf 35738222010401) (lf 35738222010401)) (lf 1794139)) (node (node (lf 119307280490633) (lf 141304359002305) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550840499) (lf 12885426183) (lf 12550840499) (lf 12550840499)) (lf 56630151028807) (lf 69825498701915)) (node (node (lf 10671579287) (lf 3473689) (lf 10671579287) (lf 10671579287)) (node (lf 66524816023593) (lf 116558433779736) (lf 66524816023593) (lf 66524816023593)) (lf 6241755205) (lf 128108474425541))) (node (node (node (lf 9887797121271134814212) (lf 1957999) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 819750800968704134) (lf 3490139) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 139101174472861) (lf 128656283091016) (lf 139101174472861) (lf 139101174472861)) (lf 990910679573217428)) (node (node (lf 99516339626131) (lf 136904768684216) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686309) (lf 10200743941) (lf 11879686309) (lf 11879686309)) (lf 141300197728441) (lf 999920078253867210)) (node (node (lf 120407060603027) (lf 9482770506747171569856) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608667668) (lf 16107044871) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 99135754527527676485877768) (lf 14967070879)) (node (node (lf 106113677910173) (lf 3162407) (lf 106113677910173) (lf 106113677910173)) (node (lf 136901614280873) (lf 119858042454056) (lf 136901614280873) (lf 136901614280873)) (lf 7449731147) (lf 57731273498665))) (node (node (node (lf 9961593105864873607174) (lf 140203773485231) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402149) (lf 3506533) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823350956079) (lf 14630568026) (lf 69823350956079) (lf 69823350956079)) (lf 122059885166742)) (node (node (lf 100615985504407) (lf 141304358887615) (lf 100615985504407) (lf 100615985504407)) (node (lf 11745452199) (lf 14630469637) (lf 11745452199) (lf 11745452199)) (lf 15235326147) (lf 68725987057749)) (node (node (lf 4093911069) (lf 3482023) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163456660) (lf 12482723857) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262138234951729288) (lf 106390194929471084095471648)) (node (node (lf 15235063971) (lf 3473717) (lf 15235063971) (lf 15235063971)) (node (lf 1414163272302936090) (lf 125356405981236) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 62127843434569) (lf 136905372803301))))))
set_option maxRecDepth 524288 in
private def p2464929 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7c46589f515e62374350869b16062bec376864314aa26045008e29163e126c6f3839b15ce0edc1ae88db15c6107c14084e4940f0c1404949f5873e009c01183b3077a2b9c5718e2d11b61a8434d86a5101a2c0c57d8af716261bb43218607126e26de528878312eb25f453748cb912e2b5c567890f119625744a8894512b62c0c58d8b1f16261cfc378877d14d6261456288fb10d621b403f48cb921e009c0118af307662b9c6f38e29163e24e44a1890116362c0c69384270de22bec3218a5511d626045604897804e008c0108129137626f44bd897d13f6293c50e8a6f1aa22b9c6a08de7060a225c71686a10d362c0c57d86ed0c85225e4878897093625744a88b1f16062c6c39f86f10ef9225e48783f315e613142138b1b1272253c58f84b51606072439f8d270efa1bb457d405d962e016c0d58001159e37f41c080f9136225b44e381570d7e05544db8975154a26bc4b489f51b7e03dc340811b00ba0f4446e84c187a225744a28e131c222bdc57d8d430a8e349c2f98d610ed212641cb405d8d022c5c1c0805d15ae009c0128af31c4e38b45738d51084227e44fd89ff130a25ec4bf8a07143629f41fd84c509820ba47148b1f1196225c589831d1b5e1ef458387ff11b138b61e588dc9c4f2bcc7138e2b963e38a64628b0a9c4f243c6ff8e0b1636379c2138ae7098a3544712ce1f143537be01280210fae20446f74e2387b62372710c02500460d6c46e83db15cd387e55d89fa9ab300940118d589c0b009c01087d71c0a15843038b129c3b1d2433c4e078d4a381c46c4e1b946e29e655d8a789c332abc70bca751381385644787829c231a343438e109c271a4434a8e119606257458b4e0f90162362706c97d1551271655989c49c171a044808e010cf22c5c313894315f61a1c5814e0995522aac50e4e05901a38145854e0796162044702c24915c5380e4088d709c031a343498afb1b462c0a6ffc93d12722c0c3498b169bfb36e45754dfb8c5e1d743714df9868a112c20b4df7901a2c4a6fac45b078a139a6f9c451082d37c61a283969bdf09cc5714ded93d2130c4bf8a1e9bd708cc40487c89bd314bc0394de7867a0f2c1cb4de5884e23aa6f1c9ff04e637864bf89e89bbf1c8c6eec93d11dd376e3ad8dd98b461ba26ebc44b11e1375649f88f09ba70f9446d464b8dfe192a6e8c1ab00b60004567847708fa055407c89c7156a26c26e7c3cd0735373639588ee9b972a9c6e4cabb1571371e4ae88d89b7f353458b80f71b722bac6df8b0a9b8b1a6c46f4dbf918a2c7c6d5cdab1b7d370e1e88ad1003e0cf46a08da9060a096c00b81f906ee0dec22c84d101de370634d88dc9b7f07345688dbd1606076c57983d1128a126c1cb839b09d60d1c17c825a9b7b1a844a187530f4e19e433e86310bce23642b5854c9b77009c01186469b570f540e68ad11b562c0c0ed8af3128a126c1cd84eb0502236a6dcc8c9161536de34d88d89b6b0f6c46d4db38d3636c6313867a9b5f1f5c3f287e916262bdc4a08dad8d4a23626d5c6a112861d4c3d386790cfa179c31888d9102215326d4c33d078a0e5a6d3c3cd1b4b126c1cd4da38c4e1a5c6d0c7530cf1367e3d687cc9b3b11444784d9b84661f226cbc6291b2d36664a888f09b2f1c3c3714a039306280a6cac3e506620a726c9c75d121136463b3887b0125363e22e80729b1b231458f4d8b957636264fd835a9b0f0cf41e383989b0b260452a4d8392a223726c0c6471aff29f454e8a529afb191c6bdc35b1af329546bbca75140135d651b8d739576293a6b8c3df11bd35be3de8d6d9a0e27fa6b5cac7158935a645c83769acf1d7433f4d658de223aa6b1c94f11e13586568801f1abf0d241a3801c9abb25446adc3d111b5356646d83db06b62b9a6abcd5115cd35564c28a069aa724fc4774d51804a008c1ad4d4f87a223726a6c8c11615352e2968582947b260451e4d498d6223626a3c3db1a8b256c46d4d438c4e1a6433d4d119a2227ea6a0c33d07960e6269fc95911b134f649f8d3b88b623c269cc42d06ad34de4fc8a83958e2a0a69ac5cf00e534ce28a87bc9a63067439a85c9106d34be4a18d2d8d722372695c85310aa017a694c5c911dd349e313869b0cf128ae5208ab31455348e2fa8d229a4b0aec41c4d238612024a690c9411209347e4308c8c9a3b2a0c56389e29a3722ec20486e29a330aac20c4d178952129c0494d158f5e22f2689c87912762412688cabb154d343e5e180d117f92a2654e8a889a1b12a43b3890c9a0b26346824d0b833a105a684c1690dc5341e4bf8a7c9a0b214402f4d0392f6293c3224d018f9a1f1c403823699d7002410e8cea99ff18dc31a801c99fb1c740394cfb86960d3400e499b933633e602f896d131d33de41d8c8e99eb25a40658cf392ce0022678c7b10b4a20da677c7b10f660072676c00919d7017c4b38ab3131933a62d187610dbd339e19f8445082d339628a8c588a8b15142cf850899c7002403f896b156a266a670c99b00fd337e0a680c5018533764268c9099b725f455e4cd989fe13ec4184cd78c6218cc00e4cd5820619ea669c35719a308343e64ccf8a4e1f32666c22506f5332e29687c6999303a433043ad876a303a1d3c3a7075a2fd2663ccc5193e32a43ec8cb6998b331464c87e1193933163ed87eb194d330e0b5800b00e5) (ReplayFast.packedGroup 6 0x18bc37486df0cfe02e438f816a99fb1c7c67e4e37893a21ec4854e3590f218544594e3389362422718c45b06f138be45b86609b631a746d84e2b88e21312713c5210f9538861138e1d8f5e1f2270dc2530535384e12a83989c2322ec1cb4a3b953a28ea705c7511c0f152433e4e058f220522562cac5161d380617180729bff0f8446d4df784820e626f7c6a911bd35863eb88051ac1370e20f88f09b5721cc6904d91957627924bfca7d12fe27fc1ad4d8987c223726bec31b04ed35866b08b069ab31eac4194d578f5622f26a6c7ab0f912b8e1198376800300046a68b1693d31c8c477464b804e008c32549a3867e11141bb497980fe25e44d149b7885a0ff24b6c6070f01046e45c8832822b05a4374405b8c5e3872000c05b01ee000408a811b12da1a9457b86a116060e7c013802111b61f5c4f48ae7076e26dc57149e9873e236c3eb89e915e625b43528af70d362bec3508b03021e009c01180211aae190c527897b146e15843038b13101a2b8c6e183af15d5355e37586ff13da2c6a4f4c96d0d4a2bdc3508b03073e009c01083bd15c6236c3eb89b7901a201c5898b070c0e358470d856092db0e7c46e411b82361a84581869b15f61a9457b8e2b121e009c011893912822c6c58986ff0c0e1dce4db86428ab7293c55d8a6c8237243c013802302362bcc4ae8951128a256c5818b1b163e2c4c2ad8afb0dfe190c527897b14da1df439d873f1b21156e08d8af3073e009c01086271a4e19ec39d88df0a761f5c2ad8af70c0e15743c089751471156e087881115c60ebc1db8aeb1b862b9a08dcad915a2007c1d583b3077a2bac5738ae31bce350412b825519ae19ec33c85f30392024a000c05b000203dc01380230042046c4f486a10d361a945818afb15ee156c237896d15e6076c3b981291c222c7a4b6c96d149e29544bd8981140235645758de71aad25b601380230c861bac37f88ef16351dce2378025004600840ed847d02522bac4dd8de712f63624573455b8d4a2bdc34d8afb0d422c0c7148b1f0ab62bcc01380230ee625b43218a4f14aa25ec4c08a011ab236ac5754d599ab228dc4f28027004a00843eb8e0504e6158457186071bed25b601280230dd61bfc58d88f3083e116c2258ae715de0d544fe83fd12fa282a3b9c0270046008409489bb12f6293c32186eb0dfe2c6c479841f08b625b22adc027004600840ed8e010252248c4dd89bf163e25ec4bf8a4f1476190c376877315fe156c317875d1bfd27a608d805b01ee37bc5798e2315ce009c012802313d235f457d49e993d225fc4ff8e209bdf046c02d80f7004e008c0108def15f6382c2378e29163e381c58181db025238464dd897b149e190c3768d9315fd382e6f78afb004e008c0108e29163e381c58181db1c0204a449b89bb137e2c4c4bd897f149e28ec46c86430fae202c3b9856115ed381e56c8ad10ea619f448489051a4606ec6de4e01804e008c01081db025226ec4de897b12fa293c50e8643098a1bac37f841f11e62c6a6f7c023004227a44bf89bf0252076c5818da31c5527a646c87d70c4e19ec29d8027004227a451d855d15ee13046f78e0715d5046e08d890f00b603dc0138023004238a458f894312722c0c58d81db025226ec4de897b12fa293c5378e011a4e192c57d4e018e761d743be86f115fd046e08d8af29bff14ec33f4dfd8796237a6dfc4f90a9936e60b4841c93db116c479411793da2ac202dc11700b62c5a4f6c27306bf260c4f641178d02045c579811b1a9e37f208dc9451c55045e08d80f71b722bac08b835e93cf2aac4f3435f86be2c0c3408e2d021e2b4400f84c115ee1a2c57d86271a4e19ec3a8854d003213e4330865d0e4a03b21afc6810d22130457b41179b722bac08d811701ee0094011890f1b7e11bc6f38ae71c522c7c4a18dff16062c6c343843715f60d7c69389fd0eba25f457f8abd1ac936466c886789b7f243c01280231c522c7c7058dff1bce36fc58d4df183920c1425a4dd195ae23aa6dfcae7086e1314712835e9b7719841b887ce9b5f36046994d918c5e2bfa6c6c0730a5e1f326b0c027004a1ef266dc49b1b512b5e66d89fc959f336c5284ac590862c1a4fac48f1be1271e1a284a5082d25b64fa8ae68983009c012802111ba23641ea83d10fae202c4028ae315e62c4c583831b04ee1ef40d5ca7913c900066a6800080bb10b46b2405b81ee380445f8b1e8003016c0d58001159e37f41c080f9136225b44e381551b7e03dc0138021162e017423783f51bce2b9c26089f5073e0edc1d98ae315e62c2c56288db11ba1f5c408880d0d421a6c57b8b1316062bec3038dbb1aea1582562c9451b192a966b58a6a93eb0094011802102520d54465ce1f1375130607b8dfd162e01742378de715ce000402d81ab159e0e0407c89b112da271c0aa83f5136625c44ce8ad915a22b5c012802300421a0408d835513f625ec4f284c111ba0f541e88ae315e611cc6e8807f163e174c5858daf04ee0c6c5898897920e364448444c18002016c0d58acf1bfa0e0407c89b112da271c0aa805d07ea009407b8b1708de379c573802302360d544fe897d157a055c35f890f09822bcc6e88b1f1bfe250c58d8d651605017658b805b035600045678dfd070203e44d8896d138e055c0aa89b312e226746df80f7004e0094011805d112e)) (q (ReplayFast.packedGroup 6 0x3147734eef9b860d5a776c0e306f93bae0818db09dd30fb407483ee9d6b018403287530eba1cd4771893b1d6a1d7431380a50146020c040806300c2288c45a88b112062e7446488c116fa2ea434d87ff11ba38b41e88465068a22f4554816d083a082415f4ee78a161982772caa911793b8e03280611d9a1d4c3ae87309dc320ac20e4edf8d52362276ec7ff11693b6e04180630f5620dc45e8345068e0af276cc8c717613b5e35288de9dab1a1c769c1db0ef93b46068835a9d9f1a0c30387789d9b2ec4765c8c517392a1e5558a869d93086c1ab8d6d1a653b1e08181489d8b018456e8103021203ba554c01700321ed24bac97515513b0e10d87bc9d830c6c13a49818c8a29544c08a011d7f370c1ac4ebd87c2052a75dc08100c23ae6060816c9d6f237426680830102114471684ae9d6b02940518eb390e622c2740c83b1d013ac628a86409d5b18dc0b54e819d022e92755c3d507313a064218e81129a2eb2753c41f11e93a961ef88da9d2335fc3214e7d8e2623ca592c1db12d92b662d486e8944724ec47849c1927623ba4c1c7b5117925c64c18a22812b39cc5d4820d1742028c050809f012a2e144b88b7904362dd41f2829f11a213ac5ce88c511922ec424d8b7c92e30f6c354869b12e23a9a04acba1012a39f24b4c3cb067a0dda04ac9691ce62ea404a897b146e26ec10686810d421a94354869b1d362e545c48b71171a076c4e0880d11ae2dd410d8219042201141de8b790ac22b6409449c19ce62ea43548b710d422e540ed869b171a1a945c48e9b12d202544bd8a3713760834340898d16fa27045ba821b0432084402283bd16f2158409483cb15b3180c75649c18146027c1ea829e931b23245ce49699ce62ea43528b890fba2e724b3c8c716f92116487890481b30f1427640959d222dd47528ba904362de47558095079239fa04acba11d2608347488b75043608641088ea51d5603645c68b79149e2e84340806115ba2704062836f01de029c04a8b950d3e2e2428a883b0c822e94375895311ed02564228b2515b2025475485110012259c4b4898d00be3abe38086449d5319045c0c6eb11e927067528e91170227045ca4b8197421edc34f883b174a254c40c8e8093832e847528ba91d222dd43f9820d0436086475580d9171a21145b8839f16f21a045928ad9012a3abc5548aaf12fa260450e89c11d6223d420f845b1d5211445c283ef0192033c5c081db126a0e0402f84c50996263423a826712d2049c4d780f89d631a047488b7504362de47528ba90fe63aac757820d1d6503665b88b7517521fcc5bc86810c721a6434b8b89172a3abc5548aaf12fa260450e8a6f138203641f78ba112e23ac432b8843175a20ec5d2895511ed3ac6758837c93531bac285866292e3116c74940d9808a0e7c5bc8b2515b202541c083c5067a2e140ed89350252049c06280a906fa107c26284cb03620c3c07c89af136625a44b889a9133a036403f81850bfa1e0a757c39f119e24d44618eae9d671bac5b8839f17522aa44be8a1d14de3ac41be841f08b611444768b851702076c49a84c50efa11bc23b873b12122ec2758c33d1cfd3abe5c283c516f93aae5d08e931d4a2ea452786811d562dc4353869d17122e3428a8eaf018a191a757c0a1013e05040818e7e9d573a445ba8ea517521fcc10d8b79149e08343408ba107863aac34b8b951d5e107c22d84511d522e145c080c503b624d41bd88cf067a2aa45be897d08e228742624eaf86fe195c47a4ea9883e116c7548b849d57043c10d8b79042208641068b8d1d4e107c22d8b85108a3aac756cb2915ba0314751837b09de0d041a1801c9d571fcc3408ea9172a1a7c5c485150c8d3aa61e181db126a233c5548aaf12fa260450e89c10996099c0944ea780c22b741bb837f068603ba752ca4f17421a043dd869b171a210c41d8bad174a3a8437586409d472c9456c80950192033c6764ea1929a23ba74fc93911dd3a7638c88ee9d233a445ce4e819d0239f274dc6a50d362e2428a8b8c9d330754066812292d72ad44b54e9583b6132a4cdc99b00fd0b4e16982cd09953a465d08e7d041a3a4474a88d51d1d3a5e0e9847b09913a56051809f053e23447474e9390862eb2748c0a5014622d44068e8f91822ea2746c0cd06b13a2e21084c49d130ed421083569d0f1bb43204e85931a017a741c21b1a653a0605280a3116939fe4618b7c9cfb20ec5d24e7b91d639e655e897d13fa0d6273bc0d10c8939d621b835899e725a46794e7391822e72738c0d106b1376e3178dda9cdf22f42828e590daa23ba736c92108ee23ea735c0d104360edc1ad4a4195662902234c4fb0b8e14da233c46900da119a734c6290dc5399e4aa8e6591e237346c74e63817604326c7c45f1b1d39862e587c69cbf18bc31387369cbb0f341ca4e5b9cb61c9c4774e5b91de23c43948d8e9cb334a42d34e57920a242424f8d229cab173c2984e538d42322a728c5cf0a6d38fe71f8e5117b61fbc62d4e518ff61fb45f14e4f814202945ca86a10f4d3936726887901262cc45ac86a50fd22d12726cb750d4a2e243f48b9c9c9700f4020867e9c93319c3fa8ca29c7f38fc64e4e4795f21fa45864e4591de23c422e8cfc9c870edc02281289c831a6c63c4e3f98c21fd45f44e3d9c7631743fa8be49c771f743ef8bda9c73) (ReplayFast.packedGroup 6 0x103c4168ed899f739cc5d486d70d4a2ca404285010a991b5e7398ba90daa33fc31789850106020456e8b290cf219dc766893912122374779838b095e1b5c45e840f1c9e33ea36bc0830daa39cc5d48ecd127233fc4c289090c5e19e446e838b0102021459489051de612bc33b88d91172140c2a6880b0dae221441486e8937b2aac4de4f3d9e7a357c727c5010dd11b567398ba919fe18bc4c28081165202140328bad1eaa19e436a890f1c9e24ac48a892f174a2ec45c289051e1e237443983e71e8a04327aace7317520184032869b0d421ce236ac6d51e9d3d4e4a288dc9e9f26345be4f4d92b6388a7a5c82f0dd11b567398ba919fe18bc4c286eb0daa1dac38786a11c9e2e3433c86771db625740848ec516e22e145d68add16523d2c5bc83cb067a0dec46f88bd19de140c3e081ff0f693d2e21b80d1076639e479746d5975a39cc5d48cff0c5e26140308add00ca1bac39c869b1a4e19dc76d81091e962e147a78bb10daa03b433084f91e8e14cc2b38f4d11bd1b5667f862f130a39cc5d486770102018456e8b29010a0194716833d0daa22f40b58cef0a062b627a8c7ff11bd3d3e5d688f90d363b6c5c2862f00c22b7459480851e9a237446f8961101615346df85030cc23ccc0764f4d973a018456e8b29010a0f2c1ea8b7901da2dd47978661157a142c6df8aab1a9629ec5cc8ec38fbe3b0a7a5cf0f1d9928e65558a389e931eac3e34f4795ba2ca400e8d5f1a293d1600c80b915b13d0e417841c905b26144164f418102018479fc0bf02d5357e56e8b291abd3cf60408061068a0d240b54f3b8c5e19fc0848345068e38e42d2801c9e670cf445e4cff99fe27ea75bc54d0032006c281834f117939be22884ae99ff39bc67f89851e663b2c5d8890911ba2e74031806111e2133475b8465094a3ce64648b7c9e6f3c9450f4f339e4639ba785ce0d119d39be4c280a519fe028403080650e6a1e9c5d68e6f173239cc5d489591e15372e6e588ce9cdf33fc03080651cde3ccc39a4f3588de0e52799cecd130a029405087a7128627ea798c695119d352e4028d4a9e5f10dc4754f2d83fa1f32737ce6f13f53cae1c788bc9a97029404f8d4a9cdf39bc4c28b9d1e5224147934f2992723c9e4628bb09e4b2a7454d4f2392723b3278ec6070ab13bf619f88bc9cdf33fc4c28083010a3c7477e8e7317523c8c443806300c2021449c88f111ba24242668eb708ca100c2008e6f106d3c8e041808511093bf604180851df93c861a188bc9e3b3c744398ecc9e3f0294051894d1db93c7605280a3010602145ce8889127622d43ff8e8e9e37189c33b4cff930a33fc3b587951c9e27ea78ccaa7119d3c5e0688d778c8a295652a8d7706b13bf63d588849df710841ac499d933a01fa67fc06100ca1cc4739869b17512ae646b84ea94e71ff4467497583b624d43be8975119d25f649f8e32905b20b4484497b94ea29ca36ac82d094a2df403280610daa1cd44a18f168dab2eb441688ff12f6251c5d28ebb175a2ca456e897d0daa33fc6928efc92fb26145948add117a33ec20786e90b4a3bf24bdcbad105a12945be8495170a11bc48789850dd62ca4032806115ba2e5439c86291df622f467d833f081e2de43748437074213ec4758ab9157a25ec4be8a1b13fa13141ac81db018a2dc433086b51e2d3bee41684a516fa23fc4c28efb1a423c5a77dcbad174a3aee77d8efc9cff00640b48ad8905b26140328061105a39fc49c894112862eb45d2890d0e6a1ce477e8629130a2ca456e8f191d76105278ccb2915ba20ac45e8ebb9cbe33ea73fc82d130a01940308ba91d7624ec4a387350e7218a473f8f1590e6243273fcf151cfe105278ac08300c60afc104820711793c4e2d388309d7720b44c280830102018c030890d1e2a105420b86d702da3aec00b8f1311791b5e36b81691e3222f278acba91cff0d1473f4e5f91761694374841319e120b64c2808501062ca4032806300c22b74476882d117633ec19f8409121a11b44a4894b0e6a1ba42d28884905b23b44c2808500ca018c0308e5f08da25244a587390e6a18a44164e5f91da3c544a38985121a2eb403280611cbe021404188bd110a3bec5d24f1591da2614042806500c21ce439a86291e2a2504416c90d117a3c6400c81690dd2107441685a89e3302140418b2915ba33bc4424f159e2a2df478bc8c317513c56030806511da1ce439a8629130a243445e89fb010a020c5948add1282379c442882b19de02e420e4f1390560afa788c8b910613bee3d58efa9b23364455c4f0f928a028c050849b07a213aa786c42d11d53ace7598ba09e1721345d24f0981022ca409780b102193c1e5618f0594060d5a781c88710613c0619f84169dff03a40a54efd907a2e824c2c9851d993bee4268b989df3076c21b8ef78efa23ac771cdc914d93b6e050809f02063ad61eb8148930b3b8c37580a1013e019403087530eba1cd475a898d16fa26145b8869d020605241eb89fa930b26345be898513f739cc5d44985974a1d745c88753172a189c39d8085010624e434d8e2d11ba2de41cf83d107aa2e145ba893703b60c6c77b8907110a370c2658a19143626144bd8a5913f61b1c1ab858504363b6c5cc4ef7927223741e88e2d00c60184252846511e13bd649886070d1e1de2779c4cd11e13bc60a686c89dcf))) (q (q (ReplayFast.packedGroup 6 0x10527d9c8c718253ec64218c709f5f14ac3e74fad90221a944704fab857610527d4c5470cf53e9e29087c69f4b151c33b4fa38eba24327d0c62f11793e6e285853b1f353e7e0db818b03d13e7641d8c709f3717ec2bd4f99900e236a7cbc8c518dd3e564628c789f270cc44564f91907a31c27c7c95d1f1b20444704f8b98e63e0463b4f898a9619da7c3c5a10a113e1630a88ae9f0714ac3e34ee585fe20ca060c0c11dc928ce5598a329f0321346364f7f909a31ca259c1c50392349a258c4b3011a12c20bfcabd14de1c14475817f0ef93ae61a288bd082a106c2518eb89eef1cb439580729ee71c9c394807285170a34145858289bf137c26883949ebb01bc03884649c230f5c0818e11029215bc7ae88dc9c23064c0f581bd0376384433c4f5d8cf619f445d8397073224046f84f57839212d27a3c94111b139be1bd8377033203ba6decc35084e312a6d9c02f0f95345e4978f2e99af116c737436786ce2d6401e803f1b662cd46a08f76912f203475243679ee63d5c4a0889706ce0bec43d89411eae24143a98f731eb23d7445843679eae3dcc4a08f5901261d9c24f84ad037607146de8f5d06ce18c42a6867d0d52345c66b87ff1c99335e4a08db319ae3d5c7a34cd7916e203446d83df15d22ffc66b8f79844e1f2268bcf731eae024c4a084ad1b66345c40688db07be38ee60088c917e1345e7b98f5701261d9c0e289411eb20d9c318854d0cfa1a0469381bb1b7a12b468b8e3b1d6f3df46374e3b9eae25047ac8e3b1ee6024c3b38dab13823adc71e825f117622dc511819d0e6201ac0388cd70582082c1068d7f0a2a3dbe7bd8c5c9e8f236c1f58a23116a11841994eb78dd627021b3c9410ece071469384ad1eae3dcc68b8f591d6e19e433f86810d5214ec6df854d0a0622f4511836706c23d9446d87d7101a393447786eb1ede3d1c4648bd49e8f3de47bd8f471efb23246094f7b919230427bcc8c9176d293e55d8a4f0c813dbe6378c5d178e2f947a3c515008a19046ba855c9c9b3064725c8c9193138ee7b98f5712821d743178909120a36ac725887b012607040e286e30dd219fc38e8e4c9b673dcc4a08f591eae0d446d9875d0c5e24244828e4b1a2e21ec04984ad038a3ada6d9c35112823d646d98f470026005456a8b550ffe236c46c88ef14461a6c350819d1caa38ec22987311eca173411b828711693d1e7b98f571282225c7b98f571a2e3dba503c03f140d36ce7b989411eb23d5c511841f1c76112c7ba8f4716b236cc40688db07aa3dde4648b389eeb21ec25389069ee71d946894f71864e21ec4594f6f92823d6471d8a229edb00ac01786609ec71a0c7584f598d4a383a71dcf5910f621e44398f571282270471d875d0c5e1c744848e4b012607040e286e90cfe393628085a89c7727040ce8f6312823d5c7ac887910f6107c726807100d20b8c22e8f6d002a2d646d98b550ffe3d9446c86551ca936ce71d8db29edb024c3b38909037607146de8d270e6136ce01e8041168236cc5a24e4d938206743758f631eb221ec43c83511eae119472687530ece024c0098ad516b22d145a88b31046e363c73387e90b9e2d243418f6516aa3dae10d8f698a2a35fa7b2c7ff0f9d39364a08f5710f221ec20f890912fa133424f88dd11b6024c726869b0ffe2d1459c8b3116922d541d18ec89ec725047ab8f5910f20d4440688db11b20f9435286a11eba23bc45a819d05c211927acc41f1eae250448289070ea61d943b38f591ec6236c46c86810d361aa43528f6507aa12bc7b3c2fb11593d961cf835107d612ac0498b41168a2d445988b49165a01140ed80d10252232c1ac4f6392823d5c48389050eca1d9c7ac8753083e1f5c3ff880b101a3d747b184ab012600f40208b41168a2d546d9cb3107623b246d98b489ec712bc7b0c2fb11613d7e313869b0cbd3d7630f8f5b8b9a23ba7acc49d08ba117c267809315aa01cc47785cd11613d5e04a89c09e8f024c68b8f469eab12b47a3c76712113d065b280929e7b071433f4eb79d6e19fa79dc6e30dca14142d441ab835609ca4cccab313313ce627d85a89de732143588c569dbb2434482849512c935fe3208d7f0f793b66252839c9d371f6428a85591d2335d43204e81927224121b8c3710f95393e5cc80a501463b726a5c2bb106d33fe3588d4a99f72b3c3204a5195562942677c5a5106129f64268bac94f70d1445e482d9d022e8236bc83d17591b565558a7a812b2e7467f86d50e322e347398ba90dae1aa45b8862f14fa22f45948985105a19fc0408e63067a2de40688add1e761bac67d8b99012a33ba67dcb2915ba02044c28cff0daa39cc5d4862f14fa22f4416867f0dae1aa47318d5f068a38e427d8347067a018c6804cef8d4a2e243408e9b0fba3a443de4a7d930a39cc5d48cff0c5e20b433f86d70d4a2e243548b710d021b5438c8b8d0102018456e8b29010a019437588b9173a33bc7a28cfb021a03bc3d68507173229f471c4cef930a33fc317882d0cfe2e7456e8b2919de042479c4cfb8c5e19fc5ce88b90d4a2e243548b710d022e34040806115ba2ca404280651e8a16a408680ef1c723d1c5cc8a7d9d361f7404a87bd14fa2a74529864301a22de41e5845106f120b67398ba90dae1a945948085105a140c2a6482d99fe18bc4c288bd1e7a2df467d86e91e82) (ReplayFast.packedGroup 6 0x413664b86f11911412e0de81e8a0930c0c183820aa08f210c6585045857620ca821c5ef106141063f98974a07f010401e867aa07b20f45e5503b83b61dfa81ccc8f0de2320281bc8c7118a306a81ac1c302d540ce65a88431945405680a8caf2063210c64e4db3805a36ca817ccad205b2324612502b8bee1da4814c08d110d409e016802b06f540963d99023868222f2810c62b203f1ec445e501da03a407c34786951785407e62c8693177940766498bcd0d22318a68fcd1f191d406e1a088bd03fe0dda80cc37906fe0d0411c4053813e014a80bd01717aa0eac5d95017877a0ea45db5015907a213464d5013909a327a808cc1916aa2fc2807c01b040e169c41c50038f621ecc00e4fbd9cb61cd432e4e5b8cc2066c32e4e2b868618b445e4df982120e5a5b6cf0d16d321345ff4b65869e00f401f839a96c301bc0b54b5d98422a8c1008394963b07ec58e4b59873e0f841e58bcb183e076c7154b55843634e25a8c7d917c92d3660c83d717892d261bd837905c608e25a2c3b11683086c1ab4b3d88e20ea42614b398f5618a42938b358b4a1422598c6b1165b201446f4b2983b60ef42654b1d85b608da580ccd90f5614bc789495792ae396a56dc943200d2b4e04a8ea0803b2c5400e4ad195fa2b42563caf5158d2aee5768aba956b2c7455a4ab3960a2aca551cb1915452a4e5908a9294eb2c4453a4a6795f2299a52fcae914bd296e5708a5a94b32c3452c4a4996122922514cae51451289e5788a26944b2c045124a17891e37e2049cadd0125283656e8a1694132b6c506403b805200ea018cad30061007e00f8a08964f00b47de4ad585ee400a029c02900a5013e014804e80a300a40284049812e0122023c097008d012e04b804a809300cc02440478066011a025c0330095024e56a8092802b005404940138026024a008c011012500765b0801c95a32d2400e4ac79682007255dcb3900392ad65b4801c95672d4400e4aa396ca0072549cb6d003929d65ae801c94cf2d1400e4a5f966a007252dcb2d003929665ac801c94932d5400e4a2996620072513cb3d003928965a6801c942f2ca400e4a0d964e0072044c0890039021e043801c8083010400e403f807e007201dc03b003900c6018801c94132b4400e408b8116007201ec03d0039017e50b805e8013285c00449b9942e26e203fca6700fd264e549899292ef2a4c4bb4973952625ca4f9ca93149125be551896e93b72a8c4ed49b3954626ca4d5caa31355262e551898a93b32ad44ec49ef956627ba4efcab313bd26be55989ae89ef2aec27b41f7957607da4eacabb14b5274e55d8a0893432b1c4d04997958e265a4e7cac714b10bd651282f4815f289405749cd944a28324e1ca251385269653a89a4831329d40c449a794ea297a27bca2709ed269651484f685eb27cc17a41f793aa07da4d0c9d303ed06264e78188933f27340c440af934e02ba4cbc9a5015d01fe4d0807e9327267c03f405f932e017a4c8c99100bd25de4c9805e801325dc004497392e600224b7c96f0011403629687ce9a4b1ecc6924ec98fea3b22060c0bf01813d1631b8f449cff18dc73f4e578082395a805c9551c893f9e3d58fe69d330ecc74c4df3867e37ca71bc9491c6d0c7604d831c83bb02640ee40d78046035a110c0250441087e012821e81f300d407c424f806e093a128c03704a1150e01c85428a33009c28c451b804e146a304c09d0c1101260108048808f0084023460d813a1832305c09d0c15012e010804a81ab008c06a5009900a3b5a7dec2db1f79375e4a88dd693470f6c4d150038146400a76dc6a91db536fe0208dbe9cab00bc72a4e51805e3942731c03d1cc5189605286248a9b01042a64535805e14d2029c03b00a5187e052861e8c4702943114621814a1882076c02b01d903c601580f081df00ac07740f3805603ca19ac0a306690cce05183328673028c19c433b81460cea0f3c0a103cd07b605081ec809f00ec02741ef814207ba028c03b00a107a605081e89a470104691410d807a043212fc03f04bd14c6017853081eb00ac07a433781460cda11fc02d047d07ae05081ea84bb00fc12e4261807e098212dc03f04b514de01785368a6700bc2994539805e14e211ec02d047908e60168238847700b411d4237805a08da7cfc0a11f3d3efe0158fbe9e73171c79c4469805e11a2803c6a111b94016112822f057d400e16c8336a003076c1d984c49fff067439c8ffd80e211b27fdc04d02913fe62d186de9fef168c41b4ff58b4620c27f9c8ad0bd622d27f8c5a30bf13fbe7c88c729fdb01340a54feb919231ba555c3e51f3127f655589fc951b2aec5464fe98316139a7f3c8310b8e1f1a7f2c1c3082d3f8e15984149333266403f4fe18ea624227efc1cd0f0513c62af856109e2146a7eec705087a23aa7edc0cd087a0d627ecc18506b12e065c087829faf17b4418499580be299c4ca4fd58de231a27e9c7c70a1615627e8c30d053d2a763c08a9b95362a745384fcf9efe31b27e6c80d11b53f2e40388de9f9320f463b496b92d600227e3c6eb0dbd046e08d8414945f2a8c5174fc5857210527e1c0c506b13f061068356945b291c55a8a2c9f7f02cc0c680f29f7b07ec11e4d2b809a05024c7cab5131e34aa7ddc203040210527dcc8b90f561ebc15f84149f6f15943e34fb585b6)) (q (ReplayFast.packedGroup 6 0x33ae10a8ceaa4330f2c1ca520f807233e49075217885a1bdc6bb5215928a43b2909c94b1fc148460df810ca41f17840dac1b519c1031e0638358a25b256c8964de98cbe19840ce8de8a41b004c00a803ca417200480652098cf6481e2f98dbea40b17d46df52038d5a353a900cd6d14c547fe04e80970ac22e1a8fec0b101d947ee19788b0a3f334441ac51f783ea0b2415451f592ba353a8f9c83d196127364e68ac2a3e30c4c2614e71876639c28f7cf5f0cc21c848f6c56723d713e429951e98c521c3c32f51e7883e0d5a8f2c7210a65478e35b90f4a3c31d543a890d8a3bf00cc01b8b53043609ca8eec09d013622728edd10104362e5a8e9c71311dd47463d591d2930b26148e851d9805600bc57e87230cc9261605080a5130a1ea28ebc72323ab189c32f51d3805a00bc3e651d1814202943d351cf930e01228e6c05f149533d621490dd06b633d474251cb9076327a8e4c3b90762313a8e3c42121554716355870f0c5244928e1c3bd2285470642a91bf10a63a128dfc705086223aa8a6c347229946f628d8a2f132146ee3d58ccaa3730ef40ed84c8a36f1a9c85c51b589f646ce2e38532a27711dc89d51b1909a328a8d7d12f1e1938be35888050a5a38bc3e551ad931626428d5c97114ed46a6239899aa34f1de40d48782a34b189c34c865ca3471a7432f51a18c521c6432f519f8d762cb28cec84d1915466e4268be2a3331f243e688050a61465e56b8f0ca32b0edc7385193983e2f2c88e8c82a3231a0446f518f8a5a19828c6c84d1789462e7868ee30ef1416604e9058a313422c8c3c84d18b546164268c98a2170ecc8855183828e05240c981ea9d6b040c3548eb4a3030d241a38ac6a2ff273c535517d876e3a342148cf8a2f711dc846c421211945e681a86e6a2ef107c1ac51758d6244928b9cf5f229639a28a8d1510dbd45c63e6916f963a20da8b6d11b0a1d45ae31b9169869222f28b3c60722a94596547885ca2af1bcc8ab5163907632c28b0c47722bf1084800515d868e456e3d988bca2b303b43305157829e1b228aac7fb21a5454e8a586e6a2a3070c37345bb8f0216ec3be514fa1722f1a8a6c2590729452e0c680b301d941f64e98a1a9fb300e4019907d168510ae2158fd89d1b10ac7465149808e157a8a3c6810d0a2f348a2c62f217110be21782cb07f5450e23b913ca283171430f513f8a1a190289ec4272277076c2624b7996f2004400a801314bd3f5637f8fd4a10b1a0484251398a5a44de3138660a26b065c0a54b238b26290c02f8b23001106c60d881a7024d298e3ef87bc8e171c2c4bb8a62a267004c514513180262a8a897cac1216725ec3be47038e0642ca895c69d225544b63ff8d5aa257040c1cb8db107360d1c1a4865d09f200fa894c0c51ebd0006011802100020492893c103028d4496296865ca2470d5c2149121841e33b288fc5270cb9447631786a92171446e0658644a23321345e5450f9332143c6705117819e04a288ac6eb083e23ca889c1db176925ae28a855c8a1f3a14287896aa223280470b8d8513fe28ec0688687008a14547588e430eea158237ec99919c226744b78e850dfa143a887c9e504dd443629887cca217108487251098d7643d2883cc5308e23092882c6a92101440e1a383491525440604b809b04ed43fe0a686e28a1f143c32050fd96fa43ee76d8b70a1f30f9c1e88bb6a1e323c447790f108ba1bac5008cfd1b0a002c006800f15da0f4446e86810d521a945708a6701a243de28a8642a1eb201446c50f38d522b82878c8f111de107c22e809506b233f406890ef95c243b61f390cea1d72eec3549084a1d31a942c150e78ffe236a872c0d12002438e7128358a1c31ecc1588832a1bf10840e984c4a1bb10ac86dc0d306b1436600a8011007d435e58e8832a1ab1eac3e650d3808a1582532c21b193d1c3602f8a650e1943462f78f38a19f1aa446e50cd8a16334237ec7010dfa33e2865c51514a21902864c0d11af64302863c7f51a6543167678bcaa187181c3488778a1831a1c73b50bf97362d5c4cd50bd907632ea773ca791c3e1ef4773835aa177189c34e90b9820619e285bc2470486338a85ac69d0cb942ce3018778a16309a42614fd394763f4a857c50b0f8d42b6730861ea1570c6c26150a9879e429e0818396885310a4852c21706ad094613b827503e60942851c31b1651427684e8f7711dd428661f83d11821427e657860718bd42763d588f105c60b743e68833106e149c2f88e58a1371ffc8458607194d42663d588ef11e21f1c2e79097833a1cc284ac1f90f91424e4b88acca12308343e4508f8ffe1f22846c31b0762130a845c80518b9238e1f388e28913122c244899aa11322e41cb508781ae25cc4d6508591ba0f441eb8bbaa1071ad4840c3d711b941fe0a98ceca0f71ad483d507d8c0e157a5c8cb91002a00440098a24a0f70f9c46e5079907632e20d2c1a5015a05dc0aa507787ae236a83ac34704b541ce37588eea0e31bf4837c5170c8141b63768644a0d7294452e5069a0d20efc1da8bd2a0d32f641dc8bf4a0cf10845a25065855a20d2831c66109f219ea830cc930de2321282fc7650ece005282ec5e90be6160282dd03f0a0619ea82cc6050c02266a82bc5710aea22ba82aca49108629d2829cc1d10863062828c1c302d9413e1e1804504ed) (q (ReplayFast.packedGroup 6 0x1072954c69b1ed94a9e40683eaa54b237446c880707d54a8e007800d001643dc533884d162a4a5e4059296a1ef1a2c87b4db381a236ca950c80b249d4a7e35b88d8a53b3d9458a529b92b6202c47050c78436431a928c80d24a14a660558154a52f00bc014861d0d3e160a94ac719252718a433152918f0604a4303804a941f25dc50751d98016003c0068ad10d5e47627b6c6271ed94a3e007800d00162b4435691d8899b0dec266837ca4d724fc935528d907a007221fc977141e10fa945c7630dbd4a260689216a50f0d84015802d08b60df2942c2fd06694a0e237873b1219437e23a90dea5031bac322527f927a241293bc8bb24ed49f63538678a4f71d34484527984ae125c1cd52778d4619e2920c02f005a490293acaa324e723045865271917e2c821b0c00b001e00341b0926d9546230452c5251805200b492852678c3a160a92ec7571a25495e45f8aa2a4a30cc414f523990f621e404951158d4244464ae8e2295db2bb4007800d001643ce4648a5886c32c341b08ae9067a499a5a0c10103d50d86005800d001e2d0455a836112723a0e5908e47918a29626d9c21b22220d6a52ac069005200b414d829f05f20cda1b0c36111b21a84582800f001600343548a5b11b648e457e88b91b662c2434086a5073e03445a08ab515f2145488a8e4715ca0f9457a81db1d06295400e4e8386c2236c91c8afd117236cc58488d90d021a941cf800f001600343548a5b01a22d0455a8af90a2a44547238ae507aa2bb41f28af50d422c141b38b2108fa248c6e190e494ab181c49b90730ee50d860079239117201ac016925706c22be43eb800b001a003c5a08ab524722bf428a8e8321de034452a839f074a0edc46e8abb15ca1a844068b05003a41cc303868b0c86294c6b98a3b14da158408e87830ef6247c39d897d16413b0e007800d0016203452c8ec314513a0e57a8a55073e0ecc87988dc94ab0d8457c923915fa1454005800d001e2d0455a8e83248e296c068868b11de23c4375841f14aa190a88aca7f150236145018359222a190a925c6eb11e5491e354923b87d22372741c36115f248e457e87d7001600340078b41156a28a410d8e831502280c77743618fae002c006800f16822ad435288051022202c46e8b091452296400e839f043623c420f836106ae2bb491d89ff04922bd46f09245863609ba921c24904dd2d06007800d00162d049228a67100a202c9215245a4da49145a0923915fa019c0158029001e003400592471612492c469926f160a1bfc341925d01a22b840a58147037249440f5526f801e00340058959249d492e91c8afd248e2c249228b41001e0034005924b086e2b1c87780d10d1623a492e524ba4722bf49238b09248a2d04007800d0016492c9275247a472491a936d245168248e457e88b9001e0034035800b005a1a0435286a90d422be452d8b0501a21bfc92e9256a4d7241c3b38765093a024a92ec00f001a002c28a864314ae280c1ad821b24a62b92922d245073e2d04007800d0016237492e8ae124d22bb41d083a3158e2b944ad8807248549761db925d15ca201c5845269805600a4893525d801e003400583b324a22b1a922c39f1682003c006800b11a21aa452d83b724ba2b925a0d23915fa0d4445c800f001a002c6d98b0916820e7c46f88db0d021a9435486a1121e2be452d8b050a2a0e941d980d10dfe2aec5638643068a256c5288af1003a2af45b64b41917236cc584923915fa00bc014800f001a002c5a086a50b06236446f8a59248a034457083d724cf23245765245921e48e457e88bb001e003400592451452086c1ad88c913fa2aec55e834507122bc433c8f0d0f1e49b2922c90f24722bf445d800f001a002c1f483e507aa2bd421b835913fa2af492286eb0dee1bfc5128b050e921b8c908805a968322e46d98b0924722bf457c8515168227fc5008d071b0a499c9348ae524d6237c34086a10c8649b637f8b04a4d748e457e88bb001e003400583e907aa296c34586430dd61bdc37f8a25160a1d2437186a1242219e2934c8b91b662c2491c8afd1c8f2be428a821b1c8e1ef2933caf9117236cc584923915fa003c006800b01a22b8435488df07ce0fa457a8a29086e3b225a0c8b91b662c2491c8afd001e0034005926701a22b8435488df07ce0fa457a8a29086e2d02933c8b91b662c24014800f001a002c016835906b610dc10d8ac715ca0f9414f8331249d49963d288d10f41498e4268ab4a4c31ffc9258b08a4bf0c6c59e525d9f322034921436186c201a4033834507a2119292dc14b028e06e40f54e7783b639dc92cc55b0ef9495e8cc8b08a4ab12544a28908a4a72034927525192b6493e426801ca49b204446f524b801e0034005880d101628a47648af8a493145c2888ceca48f22e4007806b005a4662922c00f001a002c6f28a27067e3cbc52f5243803a21345845241909a1f34584523f8bde1b9a91ec1c1095d48ee006800b08b6112c1a7523991761a6c7b65237a356131291ac54d0cfd48ce0de81eaa3ab1a5c8ea523187c248be0748378a45b202c2c1522b88c2118c0394d3591e223bc23084631a69380647888ef0f920674700522988de105a913c2e3031e11b2912c41705ba1072911c31b0ff22272910c43b03aa132a90fc1bd03cd48762528414a4372e5400980111565) (ReplayFast.packedGroup 6 0x13aa878caed06c2126c4be893f072a241c183930086eb2be48f38afd1ba649cc3eb800f001a002c8788aa3119e2a9c9208aed25f649a4938800f0016003452d8aed06c2019c24d8397072a042c9898b0503d20dd455a893f120e13ac140930486eb37246b9802f16120d84015800f001a002c01686ff25b243dc1ba80d114bd4c4e57692fd8936484a97dd1e7001e003400590f115464904576836125f60e5c08186bd117e484c5904ee5860e3b9297dc00f001a002c55192fd2481479e939800f001a002c8788aa324822bb497d8f6d001e002c0068aa315da0d841cb866d24e200bc4848949102543c657c92411ba6003c006800b261e409c9548ad0a04f2c140178b09001a002c007902714be14548788a2904364c4c53f8a811b0a280c32086eb0dfe2ad44a891e711e54c4e01790c7161143c60178b090c720034005800f204e297c576838115ba019c0359251003a4bcc4268ab511de43c4398530f92ba401a939d24124e62c646a2800b001a003c920801d25e6236a983d02715d147468e88aec9bef03dc6fb52d583b6048a930c53d0ab94906007800d001649b4007800d00164c3c582924125ea2ad2920d30f160a0034005800f24c2256492052619ba62bd49838afd261e2c14350800d0016003c8138a5f086e238496a926116294c3e9878e8315c14c3e7238b21001a002c007902714be2bb49838afd15ea374c1b0930f072e4ab455a893911ba19b448453118d4a2372987caed08de12948858af0a61b41cc87b4e47801e00340058e46a4df49bc55a530b81ee11bc1cb5307a5524c1a984c4a5120d4c1e007800b001a49d297fc93b12114bce0178b09001e0034005895124c53a0e9798aec9ba7003c006800b1ba63a0a979c6a924d1374e006800b001e0e7c9398b19204e297c6e98af507620ecc5728ae1260e2bb4033802b005212b4979839302824bfc0a352f380d200a4016829505362034979530795da0d848534dd3873e49cc58c8aed06c2126c1cb810315da0e7c1b0849b072a0e5c4a2800d0016003c8138a5f00ce296c1db8ae51ba60a0427581b915b607a2982c00d25c94c0e4a288daa60317dc04952ff8d7207aa6e9caed073e0d841cb800d0016003c8138a5f0206296c1d98ac7128a374a813c361204d4b6620f92d8a5fb2bb497dc49b24e14be636f85f710614bde43e876112194bce17d8336a5d3243444f8908a5cf0f3c08189f4a503040c351805a805f003c006800b005e49b28e8c4ab095a024a09acaed001e00340058933123224c45638b21160a1d4c4be402f805e243c576800f001a002c973801d026a474494083d707a22bd449b8921160a2c84350875325c72bb40338e8112120c2444284ad0bd64a760f387a6a503003c006800b25ce007409a91d1005e243c46e928115ea24dc3508b04a503003c006800b003a2bb448783610d422c1448f8b2112fa126c483839516230c1c2fb8884826b003c006800b25ce0074576802f121e2ad4496892b158e2c143508d4e805f00bc016927316324a74017802d0f9e49cc58c813508de4ba48e88b11001e002c0068a5910c24b8c52f8aed0fae201c4028a2915f24bdc1cf83d707a2234c52d8af506364bcc44e8607160a4a3c47788f101a21a2c20f9281098625c452b52f7801a49cc58c8135100e4bbc4028af9001e002c51487d725d247445888a5910c22bb41b0839925ea2c1430392f712a22bd418d92f311394bde97a886125c6237434086a9160a181c07b800f001a002c5148a5f15da296c1db804525522bf40688125137e3c9444e831b158e126c97652f5929e401a979c00d0016003c9398b1925c6297c1d8813508de29645768aa112e2471c51392f1894a4bb2977c30504b504d6017802d0f9e4ba48e88b11001e002c0068a5910c204d457a927316324b8c52f8aed06c21f5c403880514522be418d83b125de096c1ca839d11ae0f5c4698a5b008a042c007800b001a296c07b806703ce4aa457e868b01a204944dd89bf1ae63c9444e85fb25e14bbe57a800d0016003c9718a5f07620c6c57c87d710c2222c576836100ce01ac048808d0c424bbc1ca839d11ae0f5c46980f714b6079c02292a915fa1a2c0688125137626fc6b98f25113a4bc63038b0525021ea2977c30725de23144838b20a5df24e4976c8c516414bae7218e1713d504d69748aed24e62c641b08067001a0f444a88395072e3e6446e825b011a0be427581350d4207a2974c00d0016003c55a924124e62c64973c02f005a3d92972c30704b54b8e5768361005600b41e5837aa5c3372450d52df84b60e72306c9490936241a2ebc5d70c194b763c185d90c154b6e2868ceca5b31bfc47550b3a1662882920d24100394b5e228837ca5ab003c006800b248320f4426924114ea1eac58452d38d1a2b8495d92d18ea648e448252cf8dee23aa966c6f70c894b2e18d92c98c0e2272852c43321490b362198357059a130a057c0cb015d4b1e49c88f0a58b24bc37f8f0ca58721cc4b252c18572107295fc8c115454af649b8935162a0d9c58c4047a35a011a95dc6a3005600a40f1810102854ae650d8dc91e5d4ade18484b6a56b0ae4253841ca567253c8e952b1886e245c26152af857e106a890c2172241436e21a90da9d170e842388e8aa4cf00bc014880f24cd4ab621b80d10dfe1a1c6bb52ab8606))))) (q (q (q (ReplayFast.packedGroup 6 0x2c9154f73801647827b6c00b241939960058e649c03002c7004de9801637a2761c00b22553a0e00590d89b1b002c6c64e6f80164272044c00b0111021e0058086807b002c01e4b6580162d92045c00b011500fe005803e9ccf002c81f404180160102722c00b20b5363e0058f769b17002c7b94d3b801639ba680c00b1ccd33f60058e4499d7002c6c74b218016402a58cc00b19f92c560058d0080e7002c0394b0d833a064420c4b098d6603b2582caf124d92bf6359814295e3002c45d8af095f3171c2d34af585c20cda578c69b207d2bb60c7816a95d334ec49f8a9312a2495a572c2db0579295622d819711e5255e0c984e886c3065c0f44219832205b20dac5d9036904d64328a58823f0de41be83df047101a60058956805b145c2888cea805308641088cec801f202c94f400d81a20dd2005c02d121e2bb4007800d001600a45828069162a047c55a8927125e245458c8ac716420f4424d83612472241a08fc029160a00b408f8af512464af4590411f8016003c0068069162a00a4582802d15da047c551891b164225f43b3923924d5047e006800b001e4a1c52f8069162a00a408f802d121e2bb495483d115fa3d64877925115f2409c1db8a2880d300a45828aed005a003c006800b126224ac49b891f16322ad45638b2107a243c2014c00d0016003c576802d121e00a400e813516321a848828d4f00d22bd209ac02d001e00340058925026a2ad2014caed001e00340058029158e295457283cd24a249d21b0caed06c21264085839694ab003c005800d04c629545519271001a003c0058029158e00b44878aed0ea6126c939923912152956007800b001a2bb40148ac7005f0f44987402995da00b4487802f1612003c006800b00522ad44948b1925521a8494b8afd1c5a2be452f843714aa28a4570c3b11d912956016890f15da25fe1ea802b901a2382014caed005a243c0178b09001e0034005802914b600ac590891d16321a8494b928f1c5a2be446e88d914be14541cf83d501a23b0c514821b12fd00ae016890f1fc249748e8402995da00b4487802b0052003c006800b02061a8c95d814707ae2a8c48e92d11641047e016890f15da003c006800b0d02047c5708a55154649a41e78af5125224cc49a891d156a2c545828b2125a6476252ac11f15c21a04016890f21022bb208fc681005a243c576800f001a002c0878af115fa1a2c346868714ce2c64582929700d2353c5634069801e0034005801d005a243c25d892d12422ad459087531fc23a04971887d23a100b6576800f001a002c016868100d22ba408f83cb07922a8c52d868d1eda2b4208fd30700d300b408f80688c772574901411f94aa2c641cf8681001e003400592a91d062bf452d863b023e0edc1d98a67160a2b947c78ac694ab0e7c3408aed005600a41dd912715c101a6586800f001a002c95f8d8b005a1a04576800f001a002c08f8b0500d22b941ea863b14ce499c408801d14aa4bcc470411f95da1a1c57083d71d0501a6016868100d2047a31dc68115da1a2c9348ae0823f00bc584800f001a002c46e894f24dd01a60178b090436362c0168aed001e003400583d707a2296c57a868b01a2299c52c80690fbe279450d897f14c618ec1ad8a011b0a465c9518ab5129e3d6400e831b04ee047c2655197801e0034005841f086e358c55a4dd3901a34fa6c5c00b001a003c0168af115a1330e8cb8d3895e31a047b6402d805a2c3256ec93b120d28960df816c8fd71fac46743758a2a36048634093929e4a7a016c00f001a002c5768375005a0f5495f406b862a0864137402d805a4bb2034c02f1612019e10d8d8a805b28940168aed005e2c24007800d001628a43ef92a115ea374c1b08069094a1d749398909121a48e4982801d073a040c52d806b160a2b74033841f243a0c0c04992f7057d2b766e9802f1612003c006800b143a38344678b19109a24e455a406b805e2c24007800d001624f4931402d944a2bb4007800d001628a41ba802d25b22ba2033c00f001a002c51481db1652131418d846f162a49cc91c890c805b4a8457a8af1005a18bc576802f16121f7c1ba8dd315ba01a4033800f001a01ac00590671402387c6c28aa7119e2c641eb92a914b62bf40688ec914ce1a94462864516421bac3ae86e30cf206fc6614a25801e003400592a106ea374c5129241258d00b6210802d15d14b1e5788aed00d2019c007800d001623044628b1916420f2c1eb92a914be119452d8afd25124b1c55a5261808a4982016c361005600b420f837ca4832bb4978800b00ce49cc0b6800f001a28940178b0914521f7c1ba8dd315da4b7c52f92411402387c6c28aa7119e2c641eb92a914b62bf406892cd0c8a2ad437586ed11de253c58252df8016003c006837515da4b661e592bea483003c006800b14520dd46e9802f16122bb41b0821b24820f5c9548a5b15fa03441aa841f082d4a861ba8aed001e003400583d1257d49ce5768361001a023408592dea483003c006800b257d391e085839c86eb4904007800d00160dd47239273164249d4007800d001600bc58492a1260549ce723802f1612003c006800b24e6493a772cee504b549ce1ba9241001e003400592570d4a4a6a723c00f001a002c55a924121e2391c59050f195da0d8424d897d21e2071c1cb51e785f2) (ReplayFast.packedGroup 6 0x2ea47938ba1010a153c6df80a3117a357c04a808500ca1a6c7af867b1e3602d4784875d141a237447e900e9e4f2e9441e934d17593c3e04a8e9e973b2e747878f269c9f29f47274f0f93f63c3c7a750fd8c4e22f2855c73f0de21de2762c045077a09da030c06114fa2e6405187c68a0b14142d34ea3868a12941ca406180c22e9453e8b990ffe27ea5bec33d02060f241cc498d82060f3c83a4317802e03b2030c0950fae29f45cc8985172a028c041808100c602143038e731752201c9288b75173a2e3418b8a1d153226345bc934116fa01845c289370636227442f8861162a1f345d081fb106501865ce8249010a020c0408b79171a29f45cc80a30f9a08346f18b7107ce01826f1c0451bc63b425becb75010a020c0408b79268226145ca86830c0e2df487e9361008a26fc6f08a3b0abe4d7c49b831b113a1f4413a498d812a49445ce8b7514fa2e644c28b95010623245be898d067a0f2c76d9365045a096c94383951d8a11bc1bc841f26ba2e1449b90aa862f39cc5d48a7d17322e744038317119226365ce8b7516fa43f41de935e862f1f5c7398ba914fa2e64403809524a24d8c51c89e7137a26145ca8b8d0d062e745ba8607131a2df487e833d07963b6c02290d30a2614349b2820d045a09dc1399287062e090c07b8ea302494d9619e8d3b239a005c9435363937a2e345ce88c926c32dd4042808301022de44c28b950d062df487e80d11c86076c9afcb8526bb3c3c793534187464d029adc6a70b05351e3ff8d46a6b303441d28358a6af109c92f40618d5201829aac80726a14d4e07483dd06f53c1e21b8f06a6a31ad49a7c3e911bd3b2e1a28d5691c7256c4714eb3928a41ea507c1fb0471110e50784429d1f387c1ab4d678c5e359a18ec25507290bae26284cb05d60c725d8c87312922b4e24a890694fb29f45d28bb1173a2b4c7474bb194fa2e947658bb1175a27ec4a08eb294fb29f47658bb1269b02547398e9f175125e600b897893db24fc4f6497983f234ea438c97910e14d2e24d8e5ca69303149a3c41f06f11fae34989310fd54d1600c80eca687353c876810ca6830edc87e533f91aa0e5a99ec7f5008a0ef40ed831b0c0e1e0453789e7147209dc3dd90d2a6770b4416b84caa673170c2de8782a66f33e44c48048a66b189c34d8ee6a66708fc10552ad87664ab2998c33d24314cbe376877ca65b18bc53d532b83f208e2994c29f053a07e411e53278a021532992c63311794c8e4438832814310ec38488ea813f1c1c289864080c3028404f80610296052405880f2a6430f5c46f4d35862634d283ac39720ea0e6a98fcd41096d4c7631a88bca63708344f38276a63303441aa4d098c6e342298bc22d06f94c563fd8d7d808a0ef46be49859ce62ea44c289431d994c4e5648a51261f42bc32053079e5e4c1656792cca603083413952fb917618cc077837ca5e710e426152f18b4a1b7a976c31b09954b4e27e88bca45b114447a51cd86f602c469d4f2383a21df275dc5030a993a4e1ce8283072d22260b4841a905b22e41e6839681472e740518e8e8daf473430540a5948e182a051cecb1762028c5d286d717321eac5d08095107a3c8a051c6d717321eac3ff80a50146020c04288af116a250444446d79d762e9436b8ba115a63a4a36bcebb174a20b436b88d1014a028c91688b0905b3aec5d280a5014620b4457922d973a3aec5d288731e4d3ca646a829c9e473a7c5d64ebb973a29f404a8f2911dd1b5e36b8f2317491b5e45b80950dae2e3432e8ebb014a028c0418085128248b45cc87ab0f7e4b4a916c065116e025436b8b8d0cba13fc3db853310163aec4ac8941129a2eb4916865ea5c74b84262522d916e02940518081010a210c4578ba110521ecc50680b301621b9c4b3c7690cf11b5e75d88b7014a027c04280650c721b5c5cc92df1e462e944a68941245a2eb45d8884317421ecc3d88a0d0a9a19ec0848966a5bf13fc29b4f238dae2e6475d884d1e462eb236bc7ab1d7602940518083010a1b5c5d289410ffe4b4e44488ae8daf1eac5d092d30dad4b660b486e6a5a73c8c75dcecd11b2025475d8ba50ffe2e6475988ef17593ace05280a310863aca968c4ff0a653aee9688ebb17594b4604a88ee930b1a844c252c799b214ca95fc0e90cbd4af624792bd031a339a95ec3c506f14aee2138c0ca5532034951c3d511b54a86228833f082946ce66c91b2a52f231461e528f92e2130a943c39925de0e5a93ac19b1caa49ce00c80ee967b11c459e907d07f549c619f8377152b1134227807292f325e454a526f86960d3455d526b894e21fc486526987be0f8402752679172105420e818f20a149463139250a4c71ebc3e6525d909a306292bc6370ebe059437152518d361972920c33f245d48fe0c5816ca47323bc6c5845311e148ae36a87bca41b0a9441352038c3a1aac3cf41df92b6480c27381df00e5480e4ad91e1865e13928eccc1d107a307a8e8d0f1232f1d9c895c49f1211449e24e8906a1e32df40098011002a2aea877c1c702192a4638791d492232444628891d19812446488892918a5216e02f8a9110b54366314923f1cd142762ad864494b72dc400980150022296a82dc1d90e021df2078c0b701e140fe0cc80eca04f2184601500b8aea39527c7c37b016e34ea69ac3191335002e0058d349eef)) (q (ReplayFast.packedGroup 6 0x362a680c0611a0133f60308cfc80d301840344e5780c2395a675c06119d52c860308b209633018458c404f80c2013a028c06100a1348e0308d2280e70184039443f85ae10faa1bc41b082a070410c4ec787a63b1aa1ac8c9195950ce030871b0e2e01caa18c6270d3a1982a17c8bb0c5618b41bd8225007950b60748195032e48bc45d865ea85723046555429831e05b2a13c3d3214d50961d980c6a847251c7f054218f5a1ebc551513180c200548984f4180c21d843b18f40a8370184a0d87670eca0042a0fc73b121150767668cf8a83701843b387650026417c5515419920e451c1ce5417982e09246465415863609d44f38a1d1db5504e3d187a70b9a18822b5c7531fc2241418484af273206ec33e856b0f4d504603087531fc224142548d230cee19f4a07c633021950364ac8f58952b018454a540b85c650260ce846aa80f19dc33f86a7021944ce030801522655016340869f0d4631745e387f70782233aa01c2331a75500641e8ca4a7ff17c49fec62f0dd2359c36f93fb83224e429fcd3f9124a249c64853f9992624ac65b53f7924a24a462653f5a7e619e4313863301dd4fce058810ca7e3129c20a830312193f960e48fe4835706ac53153ef8a7e17f42af4da18d4236829f6c0610e421c9403953eb8692005c6a083cb01622d229f4c7170dcd4f9e41b883106060af29f2c0610026004400a8a26a7c320c49f08834a7c720c441a890727c31ecc9efc30105794f76030871d1eee23c29edc19b06f14f66613891d187100ae1f2895b00554f5e2f685010b4d4f5600d85a1057d4f4e030859d00e61c540ad86e2a7a304241ce5391837e4e429e7c19303cd4f360e481c10dc54eb62a4867693bf30149d68bfe93af277c4eb53cb895a12ac5bc53c990762ffa9e3c83d18054a6636686c7035e4a629e2c757278721e448253c1865e13b29dfc107010d4ef60e280c285230184148804ea77717948a053b9918a302a9dbc6210f3d4ed660593b3918a300272ec2571cb94ec63528b94a75f1a8433b53ad909a30229d5c2e308294ea64638bf0a74f210c5ff53a59086300a9d1c5c90b514e86626939f909a311a9cecc3104362f5a808d01117a94e6e1d083b117a94e660e284aea72f1ba436f819102d54e560368738a72730dc4268c30a72302e40b5521180c224249088904a71f2fd45f88bb517e64e361d58471201d4e2e3f685150d063c729c4c7dd0fb231829c3c84d18094e1603080111ed94e0e10d8b9ca1f731bc60090fb1919409e602902718014e067ea8c6b0dee31ea9bfca390ab14df615a8414a6f74de437486df0322173439c53798bca1714311537788d21ba436f81910b9e1ce273bc6871ced4dd612b8394a5ab03441d992d4a6e707ac0f68193009a051a9b8c19908d94dbe1ea841d0402096a9b6c30110654dae0e39146a6d312ac9ab53678eca4d8e43e8904a6af21fc48353278612221297dc061002600540088ab4a4f315fc2c085cb0a6d488e4189014a43b0bec14e5211838a348a8ebc21b2191470e46491c1940e30628b0c04d053d451e1838082a287042c33c513d981e4ab45db408380c2020a04ac095194144ee030876720be004c00890f1007e00f41ce50fb978e4ab46244db3876e36ca820c3bf208137e631392fa92eb1a4c4ba4883869237e2440c061031a01ca399c8810122220a397c72f00de1cca85fc92b238136ce3fa8db280530094014402d804a00b285bc687228d41063499040a14b00dc85b50799246470a831c9232275413e4979142a01f24bc89e4f4f9172403a793c62b20c53c7e58590be92eb0f044ba4edb925a4d5a766c3b121493b0e49992229d07189c7614e7392464582722c5f72085357e3fe904e9a9722dc72241b5813a06d267fc9171e5d2eb63d98d4a97530f3493c4ba58d2e475a5ccc34524392e562f6932695cb07ec5724b8d817248425c4cca5170b20f46534b758afe179c2c14b71909a329a53ec0610026004400a8a58940f213460f49fb96d230124c2c84d1899028e0308013002200545634095a0f232ca042c061140d020e0098e82810308dc3e6406194fa2e640308b89010220144fd4081970a021404180811abe2de47a78095076a0ecc87d8ba8812b3b347398ba91e4e2eb449c8985172a2e1453e8b991e4e2eb47398ba91e3e2e9449b8085010602046af8b7900c22e2467f8b8d1e9e3b6c5b880d1012a028c46d88f307aa107c5ba835526c30c6c9afce1f26bd028e53e8b99014642429afca1b16514d364e18a569e4f3d3c7938b8d269a2dc476d89faa6bb0f5c8cf534d970a021404180811abe2de44c292ad17292e167398ba9170a4d341e88f4ea69b39cc5d48a7d173201848048b88a6831bfc8644f2780c22e2453e8b990146332a787c52d0cc53c261e2849b0729393e08492869abf357c7a74df7867a0de41ca841f08de130a6afc9fb14fa2e640308b8919f70f2c8044ba1802e08b469d4273937a279c0938df704e52e761d0835680c339cc5d480611c9e25047664a0d89fa189c29840659006366a030c0611d99018e1a588bc80c326145ca8b9d170a2e9449b80610a16153c05180830102018c04280651e4e2e847398ba9012a3c3c5d68a0d171a14c434186ff003613f427d88bd106e0af4209833f0dce2de45c8843719f64b3a506c62714fa2e6403085271ce6) (ReplayFast.packedGroup 6 0x1d944ec803d194a18c445e87ad280552be653833d1c1a52bc46783c70ff22f92a56c1db11821a4c2eb8fa318fe44be619890d120e1cec49d8cab084e38666b286f1225d1fae4608c3321fe045c646879d178e04243f59385294a2f947048ca70bae3e8c63f94ab15ba32aa3f5d0ff1182045c646879d178e042407b833d0eca52b46538e0917ca0f1c3f54e098d261fe470494588fd7329c0ed8693295e28742629459083e2f941bc83770466031464c81231c321faaa57cca7137a383409188cf018a33143fc837b04662f92a56c5d7121943fe4608117191a1e745e3810901ee0cf423784a50956126c1c5839318663db46248765078224d4a568d131956109c80794ab143631fc6e489d30c5e37941fe86eb21fd52b66468c49126a076c1e08693194e52b41bc8377018a048c4de8e17143a2abca2c88cf17ca08cc66254ad994e31241e0841f15ea131450e89bd1c1a049c46780430fae1fe414e8be4a957109c8078a1b1b92359208bc1090ea6045c4a385d71209357e9e787a70f4a1a5c0cd80ee8baf21ec43c8f6c84a315742eb8560822f1e744608bc70212233465382510d021a7c34b8c5d1abe51b4655892529562f9440d8117041a461441e8d4d1949045e3fb83c31e622ab46f08045067a045c13b824106360e541e28c48a9572304653879d02120944340869f0d2e357ca368cab067a0f1c69d82332309500e41d8c989abf014462e8ca7178e03dc19e88cd08de12ac24d838b072631246af8be5294e500c4094d5f92661fdc1e08f31156225c45568de1008a0c6ca4c827709860314106841f06fd09464608ca70ea61e74084833d119a0944a5585490c2619dc78d86310116357c1c58d3b1742089440a804f0b0152ae4608ca70ea64e14255946d19562434a54c87f280137de9c284ab228e2432128c8c1194e1e744668c5d00a2094464c88131bee4e14255946d1f1321346554df79182329c3a98109067a52a46fb8be5078e0e5412a803d0c623e22a54c0911182329c24d838b0726529c6fb8be4a94f0a7414d82df066d09463ce805111823174653875302120cf412880911bee2f941e3823306ee473478d854b011609541ca829509362bd26fbc7f70f3a23045e3869501ee0f0c6af849b07160e4c624831b1266526479880c5156225c46fb4d5f8ea62304a368cab13c350044ecc87d121909463db88c1194e31743fb879d178e1a543a980f706a2230c9c282e7095651b46558925294a2f941e180451e622ab45578de11c2e049c0e694131296312418d8d5f04ea09440f989e113b2215411054a5867a0f1c9ba54a380e614bc32e54a1a70223aaa4fcd3b293b03bc0368238a937210c62f5499878601144678e190249045e1e18045022e233aa4bcc5f107a3182a4ac2df06691abe35793ed0cbd524e116837aa9232594482548d846a1f32539d05f0c6219fa3cec79d291e0f2419e88c1214e2df4081846f0956126c2568a7d0eca42ec637948d0c6200fc12a81f917ca0dec1bb80c501ca107c5398053027e381a539c8c118920efc3178c7f0eca29cc351867d029217d42a481cd120a317448786890ffa1314704ce09119d29ce4608c49077e32340f589350d0a1bb40a486450d4e35cc62e8aa714e55236460948f07920cf485384ad095629f43b290bb18de126c624810316fa1e74a4690b90cfe1a0435386a30a962e5462e8c8d007e24d412a81f917ca014c1df87fd119e2a9c6b99491018a0394322816b0dd61bb43708c7ea9230dfc0a0819503d51e76a4783c9067a005c07d80db19b60e641cb84ad010a4a1c3198765018619fc2fa879d04fa0dea3cec1470282062c0f5879d1209523e46088bf1959523646088bf195a0f2419e84a5214d4f4e252890c85db1d3c9e9424f83e60bb4164824ea917080c0fe8298a9130d0c1a08a92a90f0be419a42bd906a20c410482bca90b0f3c4fa54839eea241c43c9384a90303941bc547f8dee1b32453c8a705c951f622c845700e5275e4eb86e2a8f718a473489d78dbe05842ce8072849f093c4eb821ea8f318d431b8a58a8ef1a143138c6e9bff37fc6c486bb102d51d62618e2506ad51ce4ad8f58a8e30f5c1ea804ea8df1a6c78d4fe388a63f8aa36c93d1fc151ae40886b128d30f5446f54679182230c60d521f8f52487c3cf54658d62202c7a3405d925e0172a31c41f0842271c619546191e223bc3958f76a8bf078c25680ff0395516649b9458a8bb089c3e5545b92a23992a2cc31b2371515e1128376a8ab253c4f45453845a1f32a28c2b70025513e482890703921d5c24e8012a89b22ec114846106f9363612a881a8ca3194423084631b19194645d837d0ca223d2a25c8a50f45512620d81c102d9511e224844700e5193e45b87cd0a5e193ca22c8f5288711542298072a883162c4cd4d8d916e3632a1fc8b7106550f649d89c1287723c42298d8e9dd30ddc774837ca873254c91c4f1d891e0e523f9c16d00e6070422987e7855e10523edc5151e39077e0ef8be30fce32620efc7db0fe62f92030c06103bd49a60309268a4e30184938523980c248e2005c06100153dde0308f769ee701847b94f6d80c23db2732c0611cc938060308e009bd301846f44d8d80c23632737c0611cdd004e030801280230184008401580c2005282fc06120bd38460308e109b1f01846c74d8b80c2))) (q (q (ReplayFast.packedGroup 6 0x45c656481da4b219123c5d28f19751c36629868117de328c3eb873b175e2c7c5e888cd18ce207402289111e622abc55888471c2e25ec4b8878b192e1da435e81db201e25d435f8639025216ec0c2870c8f171e343c588b09223314c4878911126a325c3c288eea89b07242fb8309280b004400a8a92a68f17dc0e483090025445e0ea9116a51f1e7465a50ff821218cc33f42c186560b023cec83b1945108e24c8085067a0f1424b9385073109ae62989331975045e46081170216336c624833d022e12b40858397078e0e7c1ce824119b61d9c046879d06a22304466826b1b96108c655890912ca368c5e38b0b17362f9412d8ca718de1fe418d81f10d1a233c5538aad1b923784050885504de214c426822113b62642211c33d095a042c1cb83c7073e0e743b3946d178e108c6464dcb921e2422135c1170ece12b446092ff13da045c256833d02160e5c1e388c117ca045c256810b0ece2304a11826b0d0219e4a3b8c8c84d723046e5826b1919372e08b84ad0ece4bfc19e810b072e0f1c1cf839d011a23049e98909113e096c65582051f7607e4100841f0f92107487e81df02ce372ca50426b8f3a23045e388c1022e0234256833d02160e741cb83c721fe09ac63f50ff8c5e096c1028f32a17f210c64c426b822e12b43b392ff067a042c1cb839f118232ac46088c304d537ee0ed83c30ff20c6c7048975119e11cc6fd4fc78b4a4f9a3f5d28f15850b1e2138aa7156237244e989711bca10bc1fd84c3098a06042e182e9039e266a08bcfc70fd612ac252811719b61e7416343c1a51a29d2163cda30ea611bc4608bc716162d5c5cd8c49186629f463783c10d1a3c2c6b3867d0cfe3db463f869f0c6607c462e82c7195624f493f85eb1abe51346c587a511e640160ca81e6858f1a341e08929084e1bdc9678abd156e2b0c5288d5512e2027c966864107f6130c06780c90a1a0b1c6764f0b9182368c637875308de348c2a485e70bda317493f8cab1252109c802862f120a31fc4a392cf194e2af43fb8f0aa00b23043a9927f195624a46d18c6f0cf21d4c4608427200a286c55384c3119e501418687d7194e251c4595005884e37244e98de5259e0ff43758c7f029a1b827e3c7eb09561294237811719b61e744608bc7189232346198a7d078224d43b290051956403ca558a1b18fe37243178d671bca17b47e350058eca336c6248c8d126a2f1c1e081db0d260cf44668d13194e38245f283c71b0e09547b685490a96317452c87f70c66233c33c8ab10d7a25c4071934709893db6539867f0c6629625c0c93501452786498801c8fd7045c66d879d118227843f58c4928da27b64948caa93c30cf408b839d13da23043a9946d1956508c48689e1194d27b619e8117072e0f1c1cf839d0482336c3ce88c113da1cec5e38c4917ca32343b2875d0106451c63f82e705fe076c34988c11186241c7b68cab04d62e0420a4f6d83b61a4c5ab8b0b12764a846538c331c121fe418d8475119e25d46fdcaad155e2ac43798de112f625c4137878105a641624f6c33d022e0e5c1e3839f073a336c3ce88c1119a2f1c6248c8d084627b2135c6f10d26076c5cd8b571866109ca558d6508ea11cc55e8ac1158626f4706897b12e2233c3be84cb0e7a09ac4ce8127025226cc571c0a901f127b6484890d12ca21e48a344238d26076c5f28b5716164bfc4868ca710be0c1c70487f90636096c4678201155a2ac49508f2512e230cc76184cb08ea11cc99d842520b1045e3ce83511182233407b8109178e2c2c5cd8117191a1a4c87f87eb08460fcc4f68c490782076c57183c717ca37ec48493d30bae329c4b287f90636239446794af155e28745378e170996048c0c193392676110a6fdc73b0cda19c43ae8c7f17023c040a6816d031a06446fd86ed0cbe31ba6fdc77d22fe1b225c0c41f08a238646554ae382120cf41ca8ae30eca1d749c282ff083a50a45cc4ae3867a0e5448493d30bae451c183896513b24a84228837703f6401412d49ed82120cf41e28ce7088a0e547cf84151f76138c17f82d9007a3db415f905f13b11fae6468927126a32ac62483c50fd5108e46090ff022e1e745e3810908460e7c1e083c318922f943f594a519563db43b289d9194a2e1422cc9490bae242a211d0ff022e04243ce833d1182108c62483c5072a27b44a485d712161d949c282f909ca13ac22c81e893db23043ce811721fe108c62483c50fd632ac19e8395178e32343498ca713da2e044678cc50ff22b8c5f24b8198662e6c5858109154e2abc6e489d512f642fc5208b810e761d943ae938518fe096437886c7007a20f43bc88530baa13bc2c94b81921a27864f0914693db2304653879d022e43fc2118c49078a1fac6558bc7191a1a4c084841f08b205ac4f68be50ff2233c5538dc911d635943758dfb18fd27b64608ca721fe0424a528f6d0eca27823f5c45b13da24fc1b084e68847230461990ff0f3a2f1c08b8c8d0d262d5c585810901ee233425d81db0fd611d423994ad194e52cc63f875d12122594a5794b1143a29bc265841f0846109482c8b80a967230408b8c8d0f3a2f1c34981db021243fc61987eb08ea11cca568ca716ae2c2c07b94af143a29bca5884cb0846109482c87810f061cf43778f1ea963230465390ff02120cf418d8be5078e52941ca8f6d04aa) (ReplayFast.packedGroup 6 0x13fc33142eb91822f1c0ed89350d260eec1758a6f14ee26f44fe8e0d12e20d5c46784cb041a1f5c18682990086014409380f71a850bae460875d18fe417c39d81db126a1a4c1dd862704c616ec3be87810dd61bcc2fd82eb1136387c1ac8357018a087472b86629137286c55384cb119e0c643eb8ca712763dc2175c3bb11822e6c5858e85132a27dc7d88e1f1436132c175889b1e313ec61dd84ef0c4e23045ab8b0b06b2031c1ab80c519e6198c10a8e578a4e326270cc1db126a1a4c1dd8abd15822b0c4fe8e0d12f625c41ac8357119e16ec3c082d3099603344ca889b13ee0baa688c4bb1182523c0d08c6f105a2f1c1c380190c4e045c60088cd1956228c21b8cdf0e761d4c3ae8c8d18fe1a4c0ed8e1899bf19fc48689091e36042c34b85d712c9331612b839c9147243c4938fe119190e1e460948f034231bc2a5866b0a06189c1c388bc8cd712ac2568014870f23041a28c330a8e317427c854b003206846378627022e3004a47882d178e0eec6d3866f0cd62434484890f070e198c062914b01da064c0e58a7d175221ec6248ca708421fdc1ac8d111e610e1e00c84f9105a369c3358909121a30045e383bb0a8e01441a28c3318ba1bac1c38cdf191a228c6628ca69b4f198472d80ec99bf1a5c39291589147243c44f88a31276337c14c4387905a2f1c1dd834518660e4412b83871b46417c646890d1212243c6628ca7113e228c49d829f19bf32ac1068cc2998b243c34a83bb0fee181c7988aa7155e37244bd8f0d0f0632ac0ed893f189120b608190bb07a61ee682f868984ae0e6a2abc78d0f0e197222cc75724fd09f67d88c6c8343045c4608c0103420eec1da839f0c72523c08b88c118922f1c24d8103290a220ca13839b175220b41a38b65252229cc27c905f03c2395c4be81cb129232ac7df8ca7109a050464c827d050a1f2a0d0d48f1182068407b8103021604245e3868d0d120a0c6558557191a4ab4624849b079a11646628ca68aaf2304a4781a102062f1c34680f702161a241418cab01a2042497e8c49125210dc1ac8a011c3e361470b8aa70c8a191c9668125119e1bac28587b918fe1f5c2ab8c990c5e1b7c62e87cf0d3e089c33b85010079331649280d10d1a230437f86452192295c6b9820d13862a9c09288cf107a010c3eb8ca5121a0a6c4ec91468d1303443a987650eba323453e8c7f04ae1bb432290c914ae08344e192d5024a312402183cd05d30c9414a42839182040c5e380d10d1a042c07b948f12fa31241418c3308420d645008d851c2e191496a81230dd632340e6946d24fe24f425587a50bd64e12141c8c1291e25f462480d10d1a1294a3692ff191a372c96a89bb1c2e35cc70f8aaf0c8e3b44467850b041a1f5c3e78cc483432304a4781a118ba1a241418019069218cca6087db0a9a0ba43b285f5195624149e9897d1a26243c619890d1892329c23784210fee233c5538e1f13a6337a3edd0ff0ece52e2174c8c1291e068462e868905061f6c64686ff124e18cc1a480190c7223342a685d30eca17d433c93d30d7a30cca13842d1e1a11bc24d8abd156e2b0c6248a5113fa35544b8809f21ba0b341fd90df09860ba478f47db8c6600643a990ff0cf215345ca86a30bea2f1c93f93d3195630cc9448c7f0dbe1e5448242839182068462e86890c72523c4668da7011a12b43b38f0b14b23db4318853b0a062e5427c867925161f6c1cb942704f60f341418bc70d7a3124068946d195624a421b83591c3e1f3c5538c990fe2233a3edc8c1291e1d9c2568689068a2424619890f20da3234a548cab25fe25f46538c490fee10844678aa7155a387c51d83570fb608343e68c98a9531a2446086ff19863c341068abd14a2383432088cf0a2a1f5c3e58c98a0db51b43518795195641b45e3528b8ece19e40468f0b1eda2e5425686391c8e0e6c1a283d3121230cc5e386bd127a1e54655906da5164a2463f4f0b868e09547234da79182068462e8689291e41b43a994a914b20d1c12a8da7073a0e64624846f094a12ac1e98c3300262f1c2108f0b01a20d6433f89f9140222dc6aa8d8507f6191c1508515041652fe1138c98a9532304a478753252212aca368cab28462434a548ca6a0db230431c948f119a32348368a590c624a44255825717520e6c62483d3126a2f1c35e86790e761d7473b86ed18fd4a4600a854b14e541b61a382551b4e0e741cc8c4908de12941e989351866442c5e341a19182523ca5f81a114b20d1c12a8da71c8e0e741cc8c49094a12ac1e98c3300262f1c21087650a921a3406883590cfa359c500869f18fe36148368c8c83432304a4786332982530c3b386790d3e323425688c1291e1d9c0d08349014e098c461942711062f1c1e6868d189224d40ed92ad19564bfc65392910dd61bb492b8c7ea52303448608a571ae6270c5368123252203e44d78986a98700442a494b8a9830d24255825727a152fe460948f0c62151c33d867f14e6359c353869f0e762ea463f8bc7191a312437689351ced04162568105073952f607f839aa9770344613921718a152e687f8765002152de34686891779391e2568e46a96b10dc2624cdf86b2337c1fe544da68e5132a59c10b09320e72278c04509e152c641e8cc0a95f328ca50c84d19814a3e4bd87809223123c20b484799d623c208bc8c1117e)) (q (ReplayFast.packedGroup 6 0x1dde349877d0ef2233c0ed85fb0fae1fe46248ca710f6252419488b28bbf37244ea88eb1e1a1b2420f8c33029a271a163d48f11821d943b38a7d09560b9c3ae8c7f0ea6323439d8117180206845f283b90d1e329c3fc82c7126224fc9b48907194a451c1c38bc70d26233c5538aaf1c3e27544bd85df0dd6354a2efcb9b16ae2c2c36486c70efa05342c7858b03a2285c670917d1865117e37690c0870f040c1e7839a858f06844608be5291e1d943b38a7d09561a3c65387f90eba31fc3a98c8d022e30041dc8c49058e2f1c08188a308be1bac3768c6f0c4e1a746d883870cba1534285852d0fee32644ff821b0b6b341c3de445f9182045c600948f0eca1d9c53e84ab18920b1c5e38103114606845f2868f194e0c6c3a98c8d126a1fe4173875d18fe1cec1dc8b9b16ae2c2c45f85b508be31bc6d8854d0fe220b450d8a970986132c3fb81a70eee27e476189cf0d8e20842ef88709147107c2108c33068a105444dc2ff073920b63ae8c7f0e76387c4ea86c9029a518c3fbc359168a031464c852d28611fc649a87f90772233c5538aaf1c3e27544bd8ecd0d921df43bc81770346416222fc93507722304342845f119d1a3e43d8adc8b6b2304a478753191a312449a87650ece29f4173875d18fe1cec08b8c0103422f941dc838718de1a1422f88cf0fae1ff40ef8c5d0a420b2222fcaa7155e35cc70f89d512f6190476690db0d921b1c3be87790b6a068c2ea8f1e870f006446082c7178e040ca478753191a312449a875d022e30040d08be507721a746d88f270a8e03140738c5d20a21a3c3fe946323f2233a163c8c1291e1d4c6468c49126a1d943b38a7d09561cec0d08be5022e3004466810f07e2220c8a68a59058e410473b8975193231bc3eb82eb8a4e0b263d687c6858f523c46087650ece29f42558883229a29643a98c8d03b61a4c49a875d18fe1cec08b8c0103422f941dc8b5716161bac3768c6f0c4e0b1c1a28c3305920e6c1208307225e329c70484751bf50b265f280f70cda197432f85270a3e03140ef949918b90b1e1cb88bd0cda13fc32e41a1a91e045c46081a1180231bc31382eb058e1cec3a987670eca1d746468a7d0956095ca608a59068e509c9a58395073a2f1c624839f01ee19b434981db117a345410492671866108416486eb0cbe03141ac88cb02450b2649a88cd12ea52b466342c785d623040d08c6f0c4e045ca4790bb058e0b2462e8699076a19dc33c810b021229f46fb8a59068e22f44868da703fe0bf42b4856705310b2617588c1291e153c164808f011a042c785854d1ed90b2646081a118de42ec2a78051058e0bac313948f119a0b242a68a7d21fe095c52c834726960e1c97f88bd1a2a24340ff881305fa0a621c3c8c1034231bc31390ff058e523c4668cde85930b1c46081a118de189ca4789d9194a0b2434b946d0cee32ac2fa890b128e2e12164c2c7291e372c4608c8d291e0b1c4ec8ca50122068463782eb0c4e0b24619834527a617d443c94b9194e296468a940285932304a4782c713b2329408b8c01034231bc85d8bc704c60b246538387189225f441e8caa870f0eec3fb8f31154e387c7468ab112e223044ec8ca50ba6076c744915f21be0b4c239883f1e3d0b262e98695077623045cd8b0b10f2344c7d1890b195631fc4a4842d0de235946248cc3157a2b045618e1903b652ac4fe897b12e21d042398e8d0f060b4c3018f1e858f045c4608c01034231bc85d8bc70776189c131948f08de1294255849b095a30cc53e8c4908420ed462e8695058e1a5c646893503b6457c50e8a1b144227f470689d312f60d5c74688cf07f607d416442c79182068463790bb178e189ca4784ad095629f41da8c5d0d2a01442e9849b18921294619846f022e30041dd82eb17362d5c58582630cee19e469180f702120e2c1c98a5903e20e1c6468459195624a416388cf0fae1fc4a5f829a870f1a5421083bb126a076c8af8a1d143628844de89fd1c1a274c4bd8e9906ae233c1fd82c985920e1a1dac69927590e1e49a88c117362c2c3f8821f13ba4ce44ca42eb9182068463781171802523c1c382eb08de1294255849b1866417c5398c49084242ec78d838b07260ed45e386810d2e1a646468051126a457c50e89fd1c1a0d5c467820d0fae0a6a175d48f11820684637882d05d631241e692fd114632ac49f897d11361d9c82f845f064a07a427548a39182523c1758c4925fa32341e6811718020684637882d178e0eec00c8627114627dc3ae905f18fe095c5d483250de23a8c3368c331b4e330c28f820d00a20a524fbc8c1291e228c08b8c01034231bc1758c4913ee4bf4646882d178e0eec1c380190c4e19fc4868f1b0216175c34c8ca718ba1fdc7988aa71b9223ac41e86f1109a329463f8b39193127de97e83cd105a006c20f889b195610b461983451d462e644fa841704ae042c7cf905f002a138c486887d06560afa44dd2fd127e25f447984e70ece0d82175c11711823004a4781a118de20b45e383bb070e189c5cd8b0b1a2251b46468693126a076c175867f121a3c6c97f80f710be1a646538c5d0fee181c7988aa7155a2abc70f8f251c2e25ec44e8e990f060c6499c86eb1d0a23d420f8fb085d723040d08c6f070e006431381171802523c3b3875d20be095c1759463229605cc0b68a7b0e5a) (q (ReplayFast.packedGroup 6 0x20a42d2887f14fa495c45e8353868e021a0c0c8c1291e045c60081a117ca0ee40ef8cab124a0a0c44581a3058e2e6c58588cd097610dc18d8353143a130c265883d10aa069c0c08ca50b86276467c890d1212274443f896514fa1dac08581dd20ea043c1f84353822e230460081df195610dc49281a117ca1fe40d186eb058e0ee44fe8e0d06b2233c062863d0b0e31bc8ea8c8c850711bc25284ab093612b46198c4914fa10b4846884d143632644e9883d07f63294150887d1ab1077e0d182c7022e230460081a117ca0ee4a47897d1892077c65387f912660a0c23784a5186610848468a1d13fa38341ac88cf018a18f42c38c6f174a3232141c8c1058e523c4be8c4903422f940ef8ca7063624cc3fc81a30dd6045c60083b928da2434646885f0b0e233c5568ab11e4a25c476187751d4e132a0d1c2c7291e23043b88cab0346329c0efd2ff09561fc20d1c28311820b1ca478771195625f462481df191a0f3c2c381a318fe18bc08b8c0103422f941dc87f90636233c5578ab112f625c459484c309962f1c0d390b906a61a9c77a8c5c85072304163948f0ee232ac4be8c49034631fc3178117180206845f283b9083e518c2108c33068a4f4c9f8816714fa17d42f8867f0dbe0a0c38c8c6e8ee32304a4782c703be32341e78587034631fc08b8c0103422f941dc87711892126c7198949194e1fe44678aa71b923c34475883d1866107c6528345082e4fc44ec816714f91dc6460948f058e077c64683cf0b0e068c63f862f022e30040d08be5077210dc7978abd158627f4706897106ae233c3fe826918ba2ca48db8bc683bf523c46081a318fe0b1c08b8c0103422f941dc928125fa2f1c62481df0ee232ac21b8f2f157a27f41ac9195018a2a4463747718c5e51b4389927f279a12ac36f85f114f9077e3b889ec83470b1c460948f034632340ef8771195624a43fb4771a8da25f42558c490fe224cc65341df9182068c64682c7022e30040d08be50772523c3bb8cab28da24f44be927f08de129425584ad0ee231246918c330fe229f45e394b90842329c2f591c71abe28745d281de8eef23040d18c8d022e3004a478777154e372479787f7a5fa31223bbc8c1034632341638117180206845f283b9291e1ddc65387f9119e1a043fb8bc702061dc493b894b189210dc797831b157a2b0c4f389fd12e20d6426184cb018a11bc0e6839d0286090402182748fef30045f283b9119e1a04466810f0d1a3cc46378c5d1b463c6c2a385490216042452c8a7d1bee0d1c255839525fa0fc23bbc2c7022e230460081a117ca0ee4a47894725fa312421b8f2f157a27f45a28c990ee22f1c8ca8c6f0c4e368c34b81091b4e14b462e87fd1e611dc608186a30cfa3f8448284ad1a45077e4fe919518dd068e1638117118230040d08be50772523c2c383cf03461d0439e835303be312424d8771154e233c3fc87f7194d1dc6460948f058e0f3c0d187410e7a0d4c0ef8c490936068408b8c0117ca161c3b8898d178e35cc6e4845f1e1a31bc6198627068a38cc4a48ca7107a21346528d5719311dc61dc88c105ce38dc65387f9119e2a9c6e48fdd10aa214c78f41df9182523c16383cf0b0e045c60081a117ca0ee45cd8b57161610dc7978abd158629444fe8e0d12e23b341ab88cf041e09a42658b2903b22f1c85d81df18de0b9c8b643539182523c16383cf0b0e045c60081a117ca0ee45ab8b0b195625f4624835305ce12ac97f890d194e217c3fc831b119e2a9c5568ab11c3e3c944b88ecd1d8641643b8843509950d4e46082c7291e32ac4be8c49079e161c08b8c0103422f941dc87f1194e1fe44678ab112e20d4c48693d308de423461943538772230465387f9119e2a9c70f8ecd156225c45568de11e4a35cc18d8b9b16ae2c2c42f8ec30c0a1dc430384cb0992317421a9059132a0bc4547826f04360d4c42e8645103e31bc44285df8c4e0ed21e7c927126a32ac4be8c48834723041638587022e30040d08be50772523c1e781a3178e1ddc46787f9194e1fc465585df14da1df40ed8c4909361fde4a489088fe34bfc68984ad14f91dde5538aaf0bbe25ec655877d12fa076c62441a3879e23041638587022e30040d08be507722e6c5ab8b0b291e42ec63781df119e2a9c5578d731c3e27542ef897b0c8a446c32086c90d8e32ac3be877902f216e40a681a309e625f462494631d9a448c2c4ce85138a05520efc10317ca1f5c3fe81df18ba1a9c33e90b90a8e152445b88bb0c66296453e90951c8d161e340869328ee453a1e7c2c7022e230460081a117ca0ee4a4784ab079e29744ea8e0d14da1ddc5e390bb18de1a1446787f9194e21ec48643cf89560b9c36486c7029a0f3c619915702a2243443f887b194a329c2c7858b10823c7a1e7c4ab068a4aac9e942c7822e230460081a117ca0ee4a47873b0ea61d9c3b2875d191a29f463f82e709560b1c65589270de2177c50d8a6d154e1ddc5e38103079e312421b8f2f157a2adc4fe89cf1d9a0d641ab86c90d8e02ac0bc820f029a161c6198345113610722c3cb9b16ae2c2c86f85890b1a161c891458997362d5c585899d1e3e16244b743cf82061bc41738b9b16ae2c2c6009485079e30cc8538883229a10b47868cc316ca2af455b820f09de27f44e783590d921b1c8ab80ab02a2448c4b785871339) (ReplayFast.packedGroup 6 0x210c5244b61802a00445b08536a9e711a416094fb0dce53cc04680c115da23d2a79c469058253ec37394f31d4d16560598594a9ff32e46288937192953f68b68cbca9e70234a79880b299153ee31a8637011153e69278cc11972247c64a54e58cda5392a7bc8c518de2f9464c8c5d180232346d98bc6a9eb30ec6048c5120ce2fb2a79c5350a7200645b054f18ae6172c29c54bf80de01c423549638ace13e429a42c1a97e0b044b194e9002653be25384a129a153ae6608cb912423142a6fcc47086e2ffa80dc8d3203552fe160896329d2004c18083090c52537c3d787c5106652fc79c86df0d3653aaa76cc33293241f44db54eb810a004c18087af04160d1c3ae94e0a9d307240e08e68a9cf0c6c62354e5892e0e2c4b088dca97f18a400b94bf13ed453e8a794e3a80a23144218ca4a9c327b408b88c71841537ea6f87b326d9537e04689630c52006c00b89f702d616540378f6da98214ca4b1c2c100363db44b187af0f8a47e4a15801302ce07243728f390b3a0aec29888331002221aa15c34b060a4cce15a820aa3f3129c254801292c73db41a582c1003614dc234853500e22eb4a1581c90026021415a84a712c6204440591f9245a537c99954dd9226471a4b1c1c90026129c24882b5010a0d2ca6e922d29be082c11f880f0c5e1d243738963080a23daa6fc8b711ea101437354dd975a5322a6dccb722c6327aa6cd405118a531e92b8ca69edb006c00b8f6d116e1efc29b846900de45e436f4f6d8582531c2b3857529b21f147b68f3926da004c0e4936d0026071433e536d86124db27b6cf6d29b6072400980850602082c1a3875d29a1536e372815b00260214180820b11761b7aa6cc01b0a6e11a4a62806f002e05aca6bc62f0dcd535666094d3a996328aa68d037205d533e4638c1aa99b3304a65c84d1975532608b93c6a98f006c29a85310f5e1f1403785c71edb3db4a62c1c903821b927b6c017002602140b583010dce22ec10546e1895a12ac00942c18dc20b042ba85671ed952fe2ca865e9edb1d6c78d4595831a05aa160c08f1eda02442ca84b9068e12d437094bf0f8a14bca33875b0c523fe416051738be222c2160c08f012212e43d784b521760144a629173068e206c6c683cd04160b0414a54c58ffe530e08b8ca9118a32faa5fc08f1eda1b8400d80170a6601bc0b590d88b2b1b843148f6d011e005c3b086df21b216542f6816b031a52fca60c5750cbd52fe314801b0a661ebc32f8d6721fa1a741a38e628dc3006c37085950bda17bc298857528ed52e641e8c4a9f9331c47e48c72a95b20f465e54a9828e05240c980f2a93332346198c491802457c5e35491986e31346028c9122162f2aa47c83d191d505ea0b8be0a90b126ca4854778c5e19da370cf6d0eb61b82a33d47d28c70f141bb46e1811e006c00b862f0dc205ac037853128af15d42b38676a85718bc36f50dda1ba31b29e4c7610dc93db61a58f6d0c5234549e45405918a32629e6c7bd1086300c10d8be6a7931d6c7b686290dbe165400d83b50a654f1e6588c9f275b210c65e534b8aea19da7b6cf6d08d218bc96b52f1a0663302761c76110f23b0a96bc75b0dbd4aae1ef9456a5170f7c1bb52779956499e4648c22a07b40f45e4525d84be082a92bc83b1949493e8f98cbb122a32428f9c91323e547e680a9158a3e724ac64b51c79976245c62651b78c5222f28b6d1f3196d4566660914f918a32aa897c8c5194d448e39985f8a1bb1bfc64550b186ee0df41ee80eea0ff31b4836cc7120a720ec6395051925a24ac62250418dca101447a4fb198123dc69e38c049edb1ebc1a58fa09e3350ac65e4f0b975a3a9a77ad3f9197232f44988c949d871b7c31485370a6a172c2b385f89d4f405404a4e89980a4f246014e57993e386665b8e0d909a32f2704c45500e537ee2b885cb0a61372e08b91309abf20f497d4d59a49e29226a9c1c5037e1072688c305096d337e65586f718fd2e6e0a58fcb00a5121631a92f08907120c2428ce0967308cc1ec837e95bb22dc33d86790be63aea558c1d10efa06cc0934aaf8eaa1d44553c01328092a3e2e585cf0f51285623088f094170cfc96b49f78c52436479c86e693db045c65f498d916222ac17b82d910060cca4bad1b3106124961588836919f497461148b3917a0d041a18040914722e41bd489b8c66041c33f485d845e0dfa023c1d903b6011a416c83b183d208650a848c8ffb1ddc1fe47f981d250c23fbcc1f0fe321346114777829e41fa3bacc1d107630623b8c18f02dd045e08b94668c7b11a42be42c78ece0b1a2c3d05318450f3e07e80c2858f1d940414283895a1d6448641df8dee3cba0d1cc35034320f461b4181807e0e7208bd48f11820b1c0ef8cab022e243c4948e331891045e4608181194e077c65581a3058e0684a478117119a0a0ca11890d1212323443d887912921bfc53e8c6f021642ec1f8907485070b1c0d186eb1182523c0ef8cab0302329c1418c7f0c5e1b8c0a68117180223a436f81a117ca0ee423784a50956126c2568c33189229f41fe85ed1416274c33b89fd1c1a286c34083572162233a141c6f10dee323463789472846368c48284ad0212175a0c0c8c103be32ac0d186eb058e045c60081a117ca523c49282830302312497e8c8d0de231fc31786df1f4617c4317883d194a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x555c5b094e909a25314a778629070a0b04a2685750a3e5534733544da9d246d49ef85f72a765132aabc75d298953bea7784d0aaab231c60f54c596c218a426883850582121468486df007a01048da85750cf92d862688385058211a4a6292d9117e2d849ef89030bee005429a808b1b9653064058886a7bf20c441a88b708221b9a5b0c30919b2022245fc6df0dca22dc208883689a32d842688527058253a41c287bf26da22fc722801127be54ec54953df89a253a41c28b610f7e0b04293875d117f18a49b68e690dbe3fe40b585a300da4f7c41994c1152622fc55195218ffe221aa60cff9236700f48d944d1870a2d843df936d058253040e48e45002a134440281c92a1d53b63179520a9830e145b087bf26da0b0424284d1100a41049368ff98c6e3fe400850418382021c31b86e289a354dc268853096c353b4160838516c253a431495292aaa006400890d90bee1654a609040aaab53b4160838516c253a431495550aea5482aaad1b50dce05ac037806d2aa74b449f3554ba70a46ce0208d66a08346cc8208532aa5318a436f86e3236a1654a6054ed85820e145b0862906120eb466c91b3011215d42b3865f0162350a5b0c469298a0eb45b095070dbe39142fb92df208301c49f04b6188d22d8400a86e70a6e22dc268c07127cd0eb6184906527c10e1616083ad0f8a54a41c294ed09a223bc47a845308aa112c03985c720822404aa544d1875a0e143df84d10c5227dcaa7c40f1179134616083ad0f8a0e14a7695290f7e13443ff88052a6e4b64aa794d1068a22f431a952aaa9f4b64a84801507824bea268c2c1075a1f141c294ed0f7e1344aa7848f29c15546684870d0dbd553e3df84d12a52552eaa584b6a9db024418082fb29f63ce496c86e7011210140b0852529d9553600885ef25b1552e3df932caa930d1498e52d98c6e4b62776cf5f0d3602c433d495f86863bb21c2c95f070a5342aa3c8eb0dfe3fbaa8cd5191981551660f95439192329aaa0c67f0cee1aa45c6553faa3e33023c6d29718650e161c2895f2a520eb4160878d092e1d6ca9ecaa72a77231453e478d8f7e1e32a9cc56728ed54de2e384fb0a61546e33c951b28ed45a69c886e492bf0eb416087bf09a318bc3ae84d0870b54a41d687bf05820e1425884b5012253ec79c895f11ea1b9c0c7916902d554be1fe8c38a9db0b94039495faa5e54a41c284b501223ce416094fb075a257c3ff94eca38f471ca6e892d18a554d641e8c72a9db0c14258846f0e922584a7291051a821b9c0a694ecaa6720f465b495f870a54bca9484b505f60c24048874925ae257c4589524aa630cf48e68398aa5f54a41c284b501223ce416094fb0dbd3db6a818c528003000456f4385aa520eb43df82c108de3db4293862913ee05342ca84d112021d843a68e9d117a02fc0b58089158e2ad401d803d144e2acc0c584af084e24bc799838507fa4f2c0a089d314b6286c8004f6d8eba3db2a96cc4b107a3132a95c3c1156954a60478f392989549e21083fcaa4b045ca7e54eda9f24564a8f88c529da3002a8fccb52a3320f465d5503918a31227b6c2c11eda540c31a863729f6021c25755038dc61b7c0e08f3920c702442574f6d875a1f143df82c1095a134445d86350c6e00fc01d803d0e1a0e64372859502d601bc0c7818b0a6246641be85751012050c1f8478d8c5e134645e86e30dbe02fc38643ad85820eb431494e909a227dc0b4840511ea1c3436f878d09221d6c7b6478d875a18a426882c113ee05a438686df080a23d420794e90f1a418c25b808909fe46da831c4a72a123db23c6c4a10f193db600a95028f1b18a43c688bd09fe1a6c733478d8eb6372a386cf3909f6022a268c3ad29d218a42378f6d11ea27dc477841f029a16540c784d1234205ac9c8857511a2006405f91b50a661b7c7ae89010f1a12d4258809106120c1417d869d1b0e0e641cf870d022e30e46278c93179a0ff483e90628e1b30f465a870d197d3db67b68ea6aa2b0cf41bd539da73a2fcaa82c6972a393db67b683ad29d25464a8284b90e925452a8cd5191eda0eb4a7495050972024418482fb25ae22c44ad94e0aa0b54647b683ad29d20b04a8f84970eb65412a91c95b1a9d54863ad80150022399aa8fc6292986202c8da86deaa3b19e478d93852a3704242a58040aa333a9c1d694e91eda12d4a8a82fb061202443a492d71162257c7af859513ed545e85f8ca4aa2b024479c86e51d4e0eb4314808d0b2a197c17d830901223db4a8a84970d2e4b5c45888d129c154561d68629011a165432f82fb061202447b6869725ae22c4468895e9edb0eb416089f703823db43b0890312021d3496b950529af0bec4588ea6a0a34144626892f19214b5e2b985cb0c3d3db61d689f70382165431486df0b8e13ec7b643ada9ae11a496b9041075a531416095150eb60052a8ac4690a6a15d431795138dce05a473352d7a5ae3a9aa88c011003954366ac8ab4a5af0b04a6b83ad2a1a11a4a62880b0a6a18d496b8014aa1b11a4a62950d0eb6543e0088dcaaa1b11a468486df0c6a53ce82a8ab4875b53bca6b43a7874e30841d08c4e874f0e9c1d654d7858253cca6b4e31867a38c2a85c83b186d535e23494c529ae2d84a8392d6a9af11a4a6b55098ec21b7ca83c6350c6e022aa82c0150022540e82a92faaa03) (ReplayFast.packedGroup 6 0x86c60455398e323942a60c32911614e3e008816a9fef1b7ca94808f1e71240e4818ff18aea159cac74903a36a14cc2e7875d0dbd21be8db88eb108636f225cd38f17f9045625c81150c6a13ec27f9563298a29ecaa794d08ae715cc4328863194915ce653886f195d10067678c3e85830f6c1bc4115920612e416085cf2a92569408a87bf0f8a201c8cc862928661004a9c4115ab4a0b042e789032a9212e48f685370a6618a438c94330ae60acc7f895390f660454368946e822b20d418494c10bee04540454ff1894e12a47f88ff6ab4b0b042e789032a9212e4ad287bf0f8a201c8cc862928661004ad3ca7b29a1566e314946f2b3619ea200c4a7092a0ce420055a58582173c48195492b4214daac9c33f2b2555263ff880b0a65240e48184b90c6a558ca6284ff09f6553caa494e0ab3f0c0417d82e4aa9313fcaa4554f8c6a567caa752af89420d1495755a38dd2064439c55a18e323a9aab1c4ff09f618d441b936d19b2104437481c92ac5567e25387610029553eaa786e8ab3b0acc41b4401880222f28fdc803101e14ca7fbcff723f5566e3ad9384ab3312dca62c1c9298956563df88bc9207240ca615593869608ea481c2c112061c64387900b0972125425495932b2a200c4b295978eba563c6918904925324a464a8cbd126a3142acac4b9094a0b0480589030952564c3df852d00a61c3c24a871b03d6196c2e787c5289a0fb40a586290eba43f47318678ab270b0480585cf2b2347b4ac74ff18ec221f47f849299252313c4978c929253249c4948c44ab1f1d74a3b544d867e5132481c903298554e69b682b3106620dc2d18886aa43104437454eb838a4e12481c4d105811006206840105c913463ae953889730b042e784d10f7e1f1425c936d12063914a7591990cb650cca68862926da548445e8ff72b1b0d245784e45a36639140e48014ab071b4441885f7110d402e32a900aa9d7530c481c4b909a21efc160890329d5273696b89ccaaff251471149038da2240c418557d98723c34603556d869e3cfc6ec8010a36718d48d954ef917a40941a18086a9d712e426887bf26da0b0431788bd236654e432a94330cf2071405d8ff7007946ce00c85a529dd12e626887c50f7e0b042e794eb2ada13e429085272afa55fc3ff801b00320724367873b0dd61d6c3a488bd002a560c58c91b309721aa479984972b0a562eac5958d19222484622558d923e248c626558b992e32ec49b8c52ab132fbc605919517a15616ac388c518de2f1c64695851801561e64b8c791816314c73b8bd0ab07201c02987ff0dd654fc39c94f90336065c0ce9583069e45644628eb5092e3dc46378bc7191a561673b8c48ab073ccc1bf83db0961246648e89191899560638a8072aadb53ac16086cf09a21efcab6852d0cb61954abe957f03921d6c45e854d0cf60e3c73184b107ce43b426c8b9aaaff530cabec75d29d555e6abc81a2aadb53ac16084d10f8a1efc2e791990db512e625884b919fa33ac26b830105c9555e1a083431ccd53ae160956d003218d4aab51c7a38e53aaabdcf9718f155e67868f70aaef0df41bb83c901dd55d60cd819d06f9068661a81a1187555ce8ac951f118a2e22ab7c3c72a2955b6160956d0caa1c6c268852d0c521efca62956f28ed2ce6a3e8b38aae30c24482556f8c522e5487e8f3f0dd155b616095399caa402ca9c5467867a519aab5c20b011155a649f8cfcaacf324c65b8937189d55966398c6b126e31029fbd56527ee32dc4968c4eaacb314465e89331971558e2fb8014aab34e4c61d5521a2ba54827fbc2b100261ecc7fb5521838a070404383490185539600991faa9af10b44e6cf0d139a0fea9a5d025010d4b5e216842717e947ee97d80111ab141a68349017189d46de6188de5188d134626882c10b9e47b48db81c90da21d6c1d68015270a14dc6a18532a36f18bc16085cf23da4d2c31785cf2ab214e2268d5632a42072416094d709a21c6432a870f0c52173c8f6875b0cf64e148db94e529a146dea90875b03920b042e791ed09a218a432a95630cf64e14184870f25ae535ca19880b23f64b448db838f0961558ea6b94c29ec30c247b0556192c238b2aafc8dd2abb0f5440b555baab632544918c50aab7245c48a8c44a3f7256c8fd55598caa19daa6bc2c109a21c6438795210ec24b5c3b0890312020724a6b9055a5f60054009801120a9548626886290582548400c955789f653baa90c4d1058219542e795390a6553c61a38349011553be1c286e8a98b023c0e08f390dd1134616085cf08d2258c72892df0a72006431a8575070a134437481c90eba46cc36d53df92a2353a8d9c67b117a0e3c73184b116c3254487646db8eba530a268c2c10b9e14e472894f108d2134436d94c2917f531c64c46db90163a9a268c019070a18d437481c91202240c3b094d700290e160c881c102d50b06160838509a22d843df936d0db6149c31494e9236622fcaa6808b2a1e1ffc44394c5106546ce31488bf120620cc20688bc917f18a4734840f1aad1b6e5b086db117e2014a6148bf917e0724268838516c21efc9b686db2a6e4f7c2fb95212a1d22fe36d838516c21efc3e284d1090a22fc2ce919929851b6e5b087bf09a20e148d9890327be20cc36d94c5881a355a8d9c4d1070a0b042428d092365513654a837c96c3)) (q (ReplayFast.packedGroup 6 0x394615d841c92c7134408a833f12c639442e7865b28662a547da944c9ca3258c31484d1067e48b47768e511e1615d432c88d7236a14cc1bd88bd25b201c40ff82391492494c55a4f0b92c618a432f80e3257e13447768e51245a0cfc08a8f0b236a14ccad293e90eb61534a9c8b8d0cf53c2e07180eb1ca20cfc294880b1e153bb626889630c523bb42ba865929e61b6cad25577988e210c62554f38f8a14bca265035988e20ec6254eed92c618a432f80e324da13444b18629022a48b495f865f01d6038c77694f30b8e1b7c29480511032454481a875b2aed53ce19f8a9500e6105415782b329e540d619f9035067e14bc54a8073082a0acc157952aaaef0cfc1128013056a094c193841506de0a5281ac8130a523c2e54a8073082a0abca864eed8c52394619f959492c7134408a89630b9e394472a8a951e0205a481a496389a20cfc4b185752aee14d24b1c4d1022a3bb496c922d2b5a14d44b1880b1e1556d637f8c7092c7258ca615333802609649994963ab5a258cac74f0b9e165432ad6c4d1067e55de3df8fa0aa73379c1e596032b614cce9998012a2d320c4aef8886a06b1f1419f852b152a513420a8f0102c22204abb82af21e53bb619f85c708d22a543e284151e0251340b4888105660abc38644d1822a134481a958d1dda54e447788f511a2234c4a6895122d23d748f685370c523fdcada95ad29a149ee6199219919230328b4c4d11dda5634a9c88ef11a223d47bb85c722d218a4adb91a0a2d33bb4ac6953909a223d42318f770b8e118447788d3206a045429a881129a249ec90c932b2c313bb6268964b2b1a40d408a9651101655248da806f0b9e58cc34d86290cbe45a43ad854d0cf63bb4076965382065342b19c80b236a552403785cf24f62034314965312b60f6c46e86592c660deab29c5cf00e201bc8da94bf2ca6196446b9018aca749ec91886290cbe038c8b4875f0eb6153433d810d079656b2b28d0352b1a5922b27d5e5250d593604494e4ac97563481a84d10a6a202cb24d4d52c8f4564462963aac8b307c5ea908d181d58ae31495b713ee3ce40478594ab1b134481a87bf2c5618a4a6888bd068e5632b21cc1d2c8323246524f03abbe4be47815169a2d219e2b18c3772c5b0f2ca685035822a1344b1696311fe240d2b1fc829117940d631491b50a66569403785cf27d21d8c3b095b7206a4e3c32f80c110fe2344483563d99322f9462490671801480610d920120cd58ee8c28ca6ac732134b1bc8c9183158d619e83cb2a2a58ce45e81ff169158c6268962d022a201434d9620ac5f31242388c1aa1e743cc55d562dac5614d44b185752b1d35be6b79066ac57134440287bf1caa54dc3e2919900de49ec7d054ffa0a253faaf0d5e118dd58a64648c16ac4f32e437f8c90abc35784655562586fa0ddc1f080eea4f722ec37391511e7d402e4a1927a89a31344a614a918a9a19f2481c8eb25ae30f45f98cff184d1346548900b12060454268852d2c41588e47592d7185e2fcc68b8c26ac43563c7d185f50a9957f696b95fd17e5587e4758dbd107a30dc6f28c4cac3b18bc3a486deac37440c45e5619867a429c9b2561781064e141cd56158cf2584e2f9854cac2320f45e4560f918a30cab06c0b90079582e17f82e4a20f441c61e5609986611dc6245603838e580ab03ca3b21a5580e0df86e4a5f3168c97c55efa8a22ce26e7c03d007e373aab5c33d078e0dda59cc833228e55ac4434a91a986240c3df8115152223d44e0862f2c062ce4b02818f2bdd581637186e70ec23ce2b01c75d0c5e33a454888f50dc6063c9c894572bf157de45d839d010657dc01f48c1918232321fcc3f91aaa28d2168c2d1113958065df8bdd21463102548c62f152157fe62492ed17c957b61ff83fd05de0aa2548ca910ec61b8c48181bf011e57b429695f98a9a359a59cc763011a023caf44a91abf22ce43a68e690b2a2a420afc01102be573c03955fd886e309aafdc87312152ce6afe95f90c5257ec481852d0a5e1efc08a88bd1b2625943ae862919d239a44868595017e451c43f881b00264e1459c8dcf069d57f6afd8873022a3e8a7f4c18f1fd157eeafc81150eba18a4ae455f98c5e57b2afbc8bb04b20e72afac92725f5255e0cc8956abe732a44648c20abe33ce4ae18761121557be79f88bcabdb1d7436f94572a6d57ae6268471183d578eaf18c12abd3221448654e7a9ce2f8aaf3c7b32bcb02c401e55e388e23102a85d50b18693e767ce8c6c905b30644168c1cabc31bfc64647f78fee3062aefc831060620daaeec8c71831576e43f9064ab9b5734aecc87f2b7a0222aebcafd028e0f8c0f555b58dbe168c32f9529205256d2aeacff11025574e42695d1986e3c3460255cf90fe0ab4419435386920d4aae6d2fb2b97004c6ac55c9921a570c36f55c7845e0ddaae2c7491e3556be66e8c8a9fef3fdc4fb95af0cbd570e2f88f38ab830b741be55bf8cf602c473355bd8f66514441949258f662492ad9c15b02ca56cc03955bb918e43c2adcc67b117a04243d9803cab6f1b7cad786e6ab6b1b8ca948881016656ce8708086ab630e5c1ca803d04b24e12ad7c1c30b2956b63ad875f0cf6220c9c2914d1ccd240e48194c2ab57324c5e6868718e956a64638c22ab4b46d429985cf0dbd558e61d847718a1240e3178902aa9f) (ReplayFast.packedGroup 6 0x1d2e2038655022a14b429396208db7010401e867c86431d741904575991e24dc6254321880e173c36d8d191d4215d408a874b0f124b7c29c853710220c823c4c6db0aea101c2e78d191d421d2c08a87bf0f8a201c19091988e9753e497c958a8643006c48786d10e261e1438a874b0f1259348e3807322d21ccc1904ea18ffe202c29c4d198aea243c36d84070b9e195432d87190e1e1d743af963f29f2552400c93431e4d1b3e16e88368aeb1b6c20386d30da21b3c39d85cf0dd6045475e87490eba1d6c3af8ea11fe215d42bb8567100a19ec96f8537270a45a400c801b1a323a9c38f92f91f4248ccab3833d29a1559e1a78eb529b2561a68ccea71a322c627f8cea10eb61d743a486db1d7a101c36886cf0e76173c37585390f7e201c8b480532ae61c7c97c923329a23ccc75a95849d43101c36986cf022a1954a198ff10a3e13449128ea1069a399a7f8c4070e321b6c75e86d10b9e559c8f692d11fe25952acdcbe91972327461b8c051796086c1db8cc2aacf101ca19875b0db61b4c36781152b2a149c6df84d12caa3a841a68088a5f3254467e4ff1abbe3a9a190c3211a9e13a412e82dd06153af636d84070da61b4436785cf0dd6045428587d70ffe202c406954923da4b4429c80530032006c32a871b0cb650cc38c870f2ace1d7cacd8f27117a577c97c8ff12c6a3d3408692331d793fc61a7915925e20e2446e895b12062af446286d51fe14be653d82ab067e49dc20c9033083e5014475884325f22af45f3821b2455559e4a0963299ef322c67b8c909183559c46089352cbb24c46264d1988a63462750c34b055e1072203c407003218d427d84ff2cba3a8436f56619086323aa4dd49b1811597e35a92beacbb23d43739151117a10245764ea18eba3a82b2dd547191e587c41e8f0a9d433a8420384fb09fe258cab95659a2b22314619842d1801595e3ad875f002959563af96518d36566ab26c74b0e9e0052adacc8b12563272a4dcc6518ee2fb46508c951b662f3aa25d49b18b545e6ada8c8e9fef105417b84e49d43101c27d8ea12896202c3ff863500323fdc29c806f22f13fdea25869b1fed58ce3b08763120e21ec00a4ff7a896101c31a84fb09fe258c75087ff1fed3a86a258ea12c6558feaad8cc1192e24bc6295633880e13ec31a84ff289629ec8a8963312c61ffc81b92f0ac671d849468014ab271024ac982e4abdf316c636868b1789512e20386db09f618d436f491da8961e8248ccc47189620ec626426b84d632fc65b8921189d09ae48c826a9237246c65f8c4f1246324a48dd5ef123a246c62255ef992e24d462955d5822e536aa89cbf904362f72a80cc0318e2312c64792d5179153ce54a8414a74b095c18552f997fe4e94604525d8bd217dc4584b39918e30724b1c63522a24be4aef80148fcf23146464407967218bc26884070fce258c36f86e32aa2592c68d85c71e72102c22982e32a92024475387bf100e49724b1c7e7080e2ce431784d1022a434496c86e70812258c477893911a2234c45e8e67040a0e54a68537da80a328a85ed0bd19454a364a08f7492c7134431787e7080e4344373840912c656547534963880e13444b1862f16721f9c86886e702c24b643ff880b2a9214d4038928d08d9497653d925ca51b256c83d926b81da3d7a3f3c407167218bc268811511ea49acaa8964b06961f9a935d0d125b245449358761251a0d2c9be8012a51b29d455a928d0ffe5402935d0d129e60d2c20a8fab841222f236ed3a517fd101e59c862f09a2045436e84071a121b7c37189d72c66346c0b3840b05c63eacb1f890c9f57171caa485a31f561eccaf74fab8b8e55242d18089110e20cc3df950c880f1b7459c862f09a204547d5840708aa114c477807311a2171ca894407822a13447d595d50dba1d7408a84d11f565934935811509a23eac31785ef1e86101c45e564d822a13447d5862f0f7e4be42038d56abab1b7459c862f09a21ffc40591b50dce102c41a88732ba91b7631784d1022a3c5447a86dd1a12589e01e80410cfd1b763ae86dcab5b104c41b46ddac4e04542688f152b5a1b7493551fb906e104c45e46dd8dba47eaad6d627022a134478a862f0f7e4be453d8f030dba105c20c834d0572021cad65627822a134478a8b392baa25044398906abab2ce43ff84d1101646d4a79d2d9264753cc52c526ba5b254328fdc417069a54327d5cbad0dba39427a1c8b90dba3d0a78ac34b1f55101e1a6840701124c8a59cc6db16713b0e20588369ca30d2c7284b399d8618bc26881151a121b7c37189d72c66171c2d181670566575478a91fb167210541a5964c96730acc0b38d091a360b8c9358b392c0b1ecca86526b82ce49aca724f15abaa3b0c08a88151e2a530aaeac4d11d8618bc4eb82b31a120454aea8415069649b2aeacec309a218bc68d8d569fe332ac9e68c989d87530cb1396510c5e134408a960502ce57547f8880f236a3b0c009887b056a094c193830a9fe359447f88818a98321ec4a494c0abab5754b28c62f09a21efc0319626ac971b7c37185c702c201cab13c62f09a255448689626ac6718bc268954f13ad589e96c926cac070d3445e55adab762a9aaa7c45311e954e64648c1ca9e7231454953e9994e244c6565253a09222127dad54f17d93c2eb138c729ddb32bc62592ed17cd))) (q (q (ReplayFast.packedGroup 6 0x229e22688a6ad63168cb5d96b0ad13530cb4497299276569ab91c93b2e155a26a6196891292569ab44d4c32d12251c3a68117197a327cb859046ad13045ca618f270eba569c974889f095a12ac89896892e524f1ab44c11729863c9c3ae92e9095a12ac89895a70c5e0ed440c93c70eba42ec5e684ad095644c408a846f113e22946498c4f18725c8cb4485a31bb650cc50d88350b2a0b6c8af956f180d5ca6b5e85a32a0e4f849ca86deae4f5a048985725895644c2b91c9632d4639a4ad997218b2a4a4ab44c873187232f462784271b92274c6f286eb0eba3e8c734846f2d11520e1a284a529065062b8ec013002a2922b8bc4a525d1569e3ae971d2e2d1b4e36995a6aae74e54ab9571fa0ce2f72b8ec62f2e0615b4b4092e910f653aab8dd38f002a2b62b8cd58d0b515c5e317875d2e065a04974887b2e22598ab8ac4ab120d5c4e25692faae231d740e281c12e1e1ba28bcc86f21ba210c8bc570f8ada5992b86d04501115c2e439890492c71ec42d28962ae1334e425c4f4b916e05a47a58888ae0f3d0c974567380da59ca1b2c36520415c163be96fcae071d744824b358c6a2cd2b80c4a923f200540088ad0adff03f401e56fd988a379461751a790d2223c8d38ce08d27197cb64914b13ed1a36349868d18d55bee31786e30ada02e457656f985662222b7bd44311e15bd60b4808aade720ec61a56f18d661972b77c2e305c20a5218fcad5063e20cc41b96ed8be2221ab05d60b04c15bae311857aadd318bc19e90b916fa429c3ad875f01094f769ee88ee879f18a40b4834d079d0ba612982e8adcf0aec1054f89994e3e2464c56e5832606541bc4fa59f4a555ab71cbb9177637945e756e18b0a1742b6fc8b1228220d2b6dc75b0ebe5b6ab6ec6b3257d229e1578229114d59b6374819b2cd95b6eb5e8aa715260ae444456d98696106ab6bc7bd1ada2e72b6ac301082d3ab636f8ead0dc95b4e1558414ada3117447b56cf802a486ab66c01701dd0f661ec822f05295b2e5549602ad9318a432e56c796321b4436984530566567445c841aad8b0f3418e88831b9d5b0e04e80990f050c761a3831c87ff0a841ff56c184ae020a1e7c0dd079d5ac6b5886e8ad7f300c2168c34ad7b1eccb3096bd00253f1e00d87b11f8d5af643b95bc8447088c15882e499df1ec4677566f9866379462453bd869a59bc9de8010ad771ec42d296612cd60c82b59ca472d655486a908834ad7318bc0b4834d2cde376c20e96b78ebe0ae400850458f664112b5ac34d2cdd5ace670860b03a61dfab58cbad02d22a8aa3dd43328f559c63d885a52ce15abe0248276ad5b167430c85290e2e1742b54c09901361322899c01122653826b548fe31c115aae7bb88f4ad53105c20a81612d495a9e07b8122966b1ec459a56a5856601ca4ebcb1913ad5a8e2ce85d0a5e70c549794a0f85b6283ab50c1d90f055a7e0db818b03cd480e3879202ad3b0424a5bc54700811a56a5b8bbf0d2a3152b4dcb8919554a069408be0ad33038c9495697ad2e08d458c88f4ad2f0b8c3d5822d1eee16749f356958d663322b27c0fb007951de19e87cd06f61eb43d7964e999318a4664456d8cfe15b433c5149844e1f32668ce1f19a234e28a2c98b22911c56340862f28ee451433c8b95203a1b7c3748715272151e6a3c8f2114b159ce31480eb2ce55a4e31787ab0f9a22f458e81fd069233c455141a9836606a2b48c42d07f55a3e1dc83c3176906a60d48126ad1b0cf4317968b9e661eb43d787c12c9e228a69bcd3706b15a260a6952e92230d144885687a86639a2b42d68518c9372e25484a70022372ab41d6830eba4ba2b42cc550dfe3162ac8cf331e4d372e25384a91b955426ac89508ad07129479356818ec24f0ab3fc4a30942004a444c34d111159f69168235163159ee31a96798b4a142441896778bea45a2b3ac307110d59cea198662aae70cfc0b495731a1159c62a385088b3318d437186df02c21664039566f82d2342491284170dd250ccac0819d2cdb172439c45458a8a022a898c011226149be1a2926eacd721dc15c8832acd34db47e255818e225602b33c67f02021af29d5d3ab046d59965ca867eacc700549c29234acc3168c43a8830acab0cfc314801702d2342407195730e2e593611a944cac6743fcac255a7a44a50ca798c3c31e61568e1078243134156462cf808aab1b167c00a539580e24e52ac2cff10cfd55ce37485c9152a559e780841b06020afaaa4c3a30492378aa79c84b1335415631786e902d20abc15580410a960c827f8c7ad0f5e00f229bc3db1691134608b8e56880f1ba40b39054864318d400a81670dd1045619084d1080e173c08a85390a6e18d4a2b4789989e10dc6034115880e1e2408a958d064218d427c871f09f61ba49c8867e8f13101c2e7832109a20454ac6863509f613e43c493af2b451e2608a958d09f213ec19093fd298504563e287bf09a20c8420385cf022a1e247f888052332402c48495370c6a24e4ad152df811222127f8c7bf265a3c9e08b95f29d7b31ac3038c548f131f143df84d1080e173ca6191990c6a569a3a5ccb5180633fc62544d18642101c2e787891d7a1d2c3c48321080e173c2688ebda3da51ba268c6290f7e149cad384d09d43513419f82db29e51e26a6184070caa173c3c495909a3359846454789a986) (ReplayFast.packedGroup 6 0x3ec2878ef527ee5d347934933926624d46484f2dacba3112337c66f01f6243ca61850f2eee33f44604283920a0a0c4844e198e3a23ba695cd132261204e49a8c488cdf045ca7e850fa98603ec48795a685074ffc99340fb859a045c65b8283196203eca5642818dbe4fec37440fb850603ec08a82cd2986143c140881327fe2214993830305fa24243378b1911da08c41724813916e452496f450f822e03eca619569189e0b341419777192604546548c39196e206c5f5862f05025d3cbbc8c7527fe15b4ba394210a1e301cb8796fa8a1f0c6c21088c91842040c5e68b291c4a4652140c62f059a03ec140828381f6045408b8ca90f560a0c3e696970a1e2324b498c208a1f1eac3e69739044e2c647e38aa327ce18dc2ce976c850718bc07d82cd2986143c141881b10fe21f408a8f2c85070a0ca6181170a1e21f443f9131093e03eca6181152e76202490996668a1f03ec14194c32e6a143a141c0fb022a045ca61828310fa21fc8988813090a1b8c36f816502b61674551807304564352409d4c3022e0a0c43e887f2262045c16694c32e2224244b2879500b6042caf94283822e03ec3d582cd298657ccb98828281f7045c64f82cd196e458c40980fb022e530c43e887f2262127c70c8815927e2422409c117059a536c31780fb298621fc43e82cd1026045440a90252ed1205608b8c4f01f6530c43f887d2262386460380fb059a204c08b8c3929865cbca94856d020251b438c810b179a324c63a8c210e2b11c488540fb822e327c1668cb722c6530c70c97630c5e530c07d8ce9022e530c79397712e4903ee70c8b19022e530c07d8ff52b9e44c4bb88f2681f7386458c90e10e3e045ca61871518ea0b3440988150f622434551846f1e4e313c93f8c9318725d84bb89775180e44c40f5910b0b462f3437483d301f616546954e19822e327c1668e18aee7127424f9130850752141419725ae4a2432ba2c22b0f995c3ea468b18adf75bec47a558d8be216a2a8dc8f50f9a0b8c2325063991e076c5e44a69846655ba140c2810cdf1b8c36f970f05874e44149c18f11e90a06a6197731f4655a438e871f0502206c2b693910dd20a4c7a28a6885273e8cbba8109071e563468a803c85032414476871d16323e8cab48115101208c43e690632b3e22e43d797452c660b0ca8d8293050219bc1cc57798e325ac2bbbc93d0e2649fcba797770c6e39f44848aed2ef24c9abbbd27f0e2624f4bbb57798be21b9296fc6370c6a541c96f57778dbe17c49938908aebb32446398c4d180a4b545e5506396323e8cbb9975c9e8b023c8314a698ada29a43538f4502195dd6255890caee75c447d15771895a2432bb7c08f0032167c0b586e8aedb23d4371976b85c6063c0395243986630dc5eb8c270636490abb4c56d2ed2041c9c25769ace200f42b657678a762cd2bb2cc1718262fc48608bb6aec724fc4825761a7ba5d6c4868ce9095612b404293851b0d5d7e051847121e15d76acf84aeaeb72c644769759845e55aababcc4d0842301238ac6290e321b8c38a84850e8e1b7abaad4bf0b515d4e41e9642aea317d42f8850901155d3e047808d11095d364a58e32ae97252c8955749ab020bb436f53ff8bea4ffaba3c0b91e8a1ba42e486e2ae8b1eb475d85a927f95d0e2429741a72a3f1a796c7ab0c5e59c42b688bd270a041c796803ca4872f5c9218c0cae7f3f1c86a973d85b633c2aabc6292ce21a642b690fd0cc2396caab9385020202ec0765667acce598c9ca86df0dc606fcb875667a98618bcb3197111f8e1534b339620ae7718a4b9c94332d0e4a4c36f859d11015ce611890d4ae6f22e43e08376a08f1eac823415fab7a057c04457358f563fd2287cfa30a1e5c4424e856d2cc55216a42890c858743543e682c305c95cceb978908ae2724241849712ae6321f47fa572f861218bcb88856d1a464ffc9c2572d90660b742355729837607140a456bba36e59864759393109a109c62655cb9e16213486e55298c5e1b8c0df856c95b31c5c38d86290d3229a62b6958f2722151c56c47478b3a56ca38ad5292d611a3e00a80112b95143e24e971127090b36b3094c30eba530cb9494c32b4e045ca618f270e8e045c347938f1962174c0488715298625246278cbd187231d44a38c931002318c341880317d62e9c5b18b1725d211bc16696bb180d0b3637f8de5158625c455b8d55157a27f4528969122360ec486d90df059a0a94153850e8e2b530c38a89b992763a7238ac11729861c5479387478e8e4ba425691308e8f12ac9744715a9865a04a6188790ba602440478117197a1a3c08a880110062fac4a38949189e324c61c8c6311f21afc7d1846f1cd212bc37583810e2a42ec5e681db077a403c0228a1d144226f44bd8129024e1df455880a90e8e03e44dc8a68ad6b12a404396838c6e5ad2b30d68329854e3e3d59660831706dc0c5938eae57063c2355727837612bab90c5c90dd15c1e4399688ad77530c3179711095e598c799968d0f5e0f2435e951a9cd339a494981c10b295ac6b908e6885871ebc16156898f564db4823c83315ca1f32347d4c3022e5a2482396b11e82129c34756b19276242425384a92e4d411e08b94c32d12411c7a093c7057221ec253966b2e0e20d2823d4c325d2530c08b9689094e12a48988cbd193e411cb3088b72d61)) (q (ReplayFast.packedGroup 6 0x464c46880d111de1bac87b8a5712e239cca3c4b21861603ec12e973f1866329c6378c9917ca30044058b2118ba3124570c42115c15cfe07d973f10165dc2b9fc0fb223a0c2c12e8817129a2c84478841f25be4ee44628c6717de31e46298bd1077a3b22a3cd2f918990c2e18580fb102209744f088d127b90c2e18594d0a7d316a4037871d27221b8a185c33d01f60f2c12e84b1102e18bc7d0901b0ada0a040ff850706153ab64a78eaca3035bcc6184ad9929e3242559cc971453231c60b450f918a314a258c94d27b9097607d850f04ba329c6558ab309622b6408a880728f250045f28c0127d230cc216972f191a24ac31487ab117a334450d8a291836460492f8c4894535a4c514547995b2097455981151956143c65394792801586e40383cb0f823ccaa3cc62920465cfc3d59478896303ec5598629022a12c4b0d5711863651d29f4c3a30762306cb498c48956703ec56c850f1566201429b4ab3a7d2097407d971119322014559571184ba32ac2878b70a7d309746198cab09623004216850f27d231bc65380fb2bc23c3455e89fd109a32644038be5232a55b6a68911d178d12c6287825d1956329ca00850f09622b6612e850f1f11097628780fb15b2201429b825ca30318a44a28909120a39a424e849f10fa1c6c009956c945318a43d5973f117a0d1c1a48353230228a45138a5f2d620ec43758cc3041a4352b7dc3a3076e2edaaabc909120a4da425696fa84bb03ec08a825d0c5e555cb0dc69b2f02349aae7d11d29a1555ea68862f01f62b64402850f1566411e462953f0f565d0cb0d4ad98a1e03ecb8886290d36349ca3790470a6e515c1da85470cba198456c95e528661eccae79556af03198405894d1223a369ab88c25d0a1e03ec82397110c5e14dc408856d0d4a19dc9088943128a49dcbbdd77b2c6d14de317853701f55c46823850f2e215dfe0088a48ae2303ec31797110ada1a94084810b0cee15242a39211270a1b6c469977d89564532b88c62f01f65c444f088d112124da49b384ad2cc55dee42694ff186e2fa47858c05189a086c1d88cc2aee3231465d57698c5e1b8c36f8b952a815d86242862f0dbe22f45ca87b30cfe43fc01e57558a92151c2d48280ae930c14130568d997221946605029811e40a2ab1cc95179e31446049563221558163d89604a9f7097c1838832a08f143c6cfd159118a534a12ec0fb2d1a18a408a90472eaa411c12e811529f65a3407d850f286608d486a8d9f11a60f6cba44d9fad1a50cc12e8115046a435438b8629204659ccbb080e31b3e5d32811c7af20455d8611a88a30f9912c608a84b0aeab197473488d112115d36043808b01125c6aba4c909120a3d14993573b9192307ab75c04101165baab9ad5dd194551de2b9886119691f063e09476ae5f18a438786ad0cb95a3682380fb04ba2014287968d2e215c96b9b948cae2303ec4f088d105055a3607d825d100a2acc12e87ab29f6411c07d88050c5e2784ba188bd0d5222cca778e631acd54460099510a9f703ec12e93fb900e0f2cb465047a08e143c462953ea19720f462f4ba197424a1a823c25d022a143c2584f2186822e82258c7ab0f9a59ec11a822d27ce168c25894fb1e420222258c887208d097612e84b122b1406e1e593fa84bb12c412e92de896318bc07d850f0962204429bc9e111a2242414189052e224d9c1849662896318bc07d850f102e1a942b686771f4a0a042a48547242222f44a288d306161eccbaa901a861757945a4425d8a1e3a9c12e830b29a10cee28a8c66861703ec31790251022143c19e88bd0f62543487f8109172a15346a086e9011e09fc2ca956e84bb143c86588170c5e03ec35286770a8e15247d2856d28ae54a481288bd05025da412e95e5105220bc29b84b106160cec16f82e106f93ab635b8e2c8e2301bc038859d0e225d24756571d98d624ac639570f80225c72b7dc87d27c95a4e4a28e32aad308340629514a19721346b4c843195d143e07d880b2cce432c07d87ff0a1e36ac656880d101635a455989e10d5253da6b4c0fb10162acc28780fb101a1ffc40595691ad1432e07d880b2cce03ec4058ab301f61ffc2878dab118a328c4058c6718f2330461e880d17de325c8658c0b085a36cc7648bd10746447461250cb81f6143c6d588c518f2330464b86ff0ffe30f44058c672d26314c865963f157a3792865cc79192e1bfc34190cb19455a4e07d850f10161ffc40695689ad3278446b8d68accf1a6c4f0565d8d7242026d7c51506f20ddc062820d1b5d56c60fc803ea0330cf421195b09ad318bc812952920322e5437486df03224e5423582391ad24f9a4f0c62f13c219e2a94c3cb2a5155a631783db204a54a480c8b950dd21b7c9ca82391f8e4f9c02080b311454066317902526ee19fcaa08b3505021b8caf2859d272a1ce40ce9018aa53409419e9635117a4a1c3d895e4a9b7076c09453fba23a4d9296fc8c51945458e314870f0d5a19be08a865c8a1f03ec3ff850f01f61ffc3379149918a4bc285fc4211d913cb600c810c95671a84317805b13c319dc5ca82808cdf03ec4a095a68a1f329485f8caa81f7530c07d890f0cde143c8e98933ae4624cc65b8c93126e313cbb1881510fa5dca499d72312663cb4bb1881510fe21f424f8013002200544f08ab2926b21f4b9a450fa986) (q (ReplayFast.packedGroup 6 0x237c35495d316ca068c7b892d72cb62af4bbd89fd2f552d964fd80fb11be18bc3d5974322d622f41a38b6529e20224ab6577b9ee25dec81e92ad29715dee62692ad1795574e4fd80fb11b625049bd890f11be1aa480497690dd657e4bbd8f712ba630babbdd2d72c462af456189fd12e25dec25c57ab988a39c45e155f98c5e03ec3d59743117a1f240fe834f017e02ec6ed95f8aef74764544835901a240f29bdcc6f1f2a31dc61589fb01f6237c3548bbf18d6236c48790090c5e25049bd97692ef61bac50d8dc92c455ea6119956aaf4f08b470e57a598ba181c8c544d789ae0a72bd1c6b92f395e8635c9320af3b0fa4470579795120eac5da5787aa6e1f1abb3c7ab215d5cae1af8aa0acc31eacb1bc7c90f8e54dcae8d5df15ca20daae5c3e911b54f6e9ed86e2a98b0f848cf548b8f563cca9bdcfef0f565d0c45e834706922b42976d0590f0539869bd88b71cc2188c2f58f4512193cfe81180fb236e522cbb588b906863cfc0c892ed0dbd522e37186e9272a172439c940903360de445c834325db1c343e351b7811e5d3c48681c1298a1b8c37485c9059216a27c4c3e9233d2dc63d5974329dd27ee4fd8b711f1143761e892669f1339e48ac4b7193f639e45b8937c9cf318bc3508679275e250c9084b719f122dc44fd8f891cf2250c6cf4e799cf227ea808c3cb11b53e264fd89591cf303ec66ec6a111b12db60dc81e695130e841d28bba93f73e244fd969324ee3e244fd96932ba22a241cf83db07ca0f9c5b695b5109a55125b6cfcf2b964e4c73c8b6d157a27f48c288c920212a267c489fb128a03ec46d49fbaba227ec6558c7715122d6460483cb24cd2d6665c8c51192a30eca7f8b59179e0f5c93b4b5988420e7c0ed910b01a211c41ac8c231c3e0f5450d92ed17d92a267c495d129fe27ec62880fb11be1a0463b8ca10d522f3c5448c9503b632ac65c87d91dae5cac63286eb272a181c28a94090f061dcc53780c50daa0dfc1068d32951330ec6048421194232ac65c87d9192a31dc07d910b01a2076c1d9846f08e20d644868c2313fe280470f885f1512385c50d92d50252132c07b8043061a0c6c1cb839b17da22e445d948b0692090412b93772ea22d943ea9767110927eeae889fb19ba0f2cb1d8b592c6d3dfe561897127192d664fd8cdd079658a4ae894ff13f633741e58eb727261bfcb308ac312e22134626842716b13376ae880fb11be337435490dd29fe46dc560897b1916311c64e88df0d022f140ed87830c0e3b5c62d4cddaba23374ae8963b1efe1bfc4fd80fb11be1a04ae894ff1192598455e8a511d6219140628ed72e5630449ca833d28120de29edc6e9272a1724a0493db0e713dfeae88f7eaef73104af19787182527eeae88fcf2ef627ec5e28c4719164ab45ff49fbaef6574466e95d129fe27ecb1d8fcf0dfe588c55e8a5111925d941ea884d2b355deeae889fb2c7644741f4977aaba7309c88cd2ad177127ee07d95d11dae278435494ff2f2e56bc4fd8c4717fe4ab45e249fb8dfe27ec55e95d293f71bfc52889fb2f1a4ab488c57979f9e57467c480fb1282348669089092d0221ec7a3956d8c5e1a94b3181c1038a59943744f899f1255b46cf4f89aada3e2273ccc05183e2f2cae8842d074a034473c556daf2e55b4ae7979d2b19573e1cf95e12b9e5e2abced56d2f2e4564a6888c5223a0f2cbce556daada5e7e646958d918a325aab6d7972b1a5e7c6558c6f18923004956956caf3f5634bcb915929a2231488e979d98f25e6e629978f18155636bcb958d2e555daebca837906f652fcbb5572b81f6237c35486a50c5e5da419e86e3117a5e5445183792c6a08bcb955797af2e5e661e894d0af2f03ec6a2579581660634077558d81f61bac9ca958d121e256ca04915929a24474bc99623157a294487d88c518f2325c5e890c118155e4e1e588df0d4a0cf41bc819b01de006487f8109110615346a08305011e12d2bc8cc972f1f4ab45e8578d987e2eec06890f6ab1b1bac07d958d11b60e7c46c86a92f1623148ac94d118f2314c64b8bd107964ab49dc578bac7e30cc6558cad191a3124b048bc72cde4b8480757878756403aac6c0fb1ab65342337c5cd11690c2e3f48be284bb3ecc63c40fb81f6097418586291d3a1c64468866e861703ecac688050ffe14dc185558d81f60c2cac68811101a14daac6c25d01f60c2c74089392b1a5ccc40b5557843651d2a48cc8d126e31229e5cbf5126e2ff290dd49118e519ae48484ad061211bcaab887d279619ac370921b0022028c52d8ad1003a24dc885558d84ba03ec1b3830aa7d3006431b958d0dd10c2e12e80fb0616201c40281150c5e278446b88d111e23864477871f16320b8c86a92630f9a22e43d6974d1c9e5342590cc0b18ce2fbc6d98bd08617534407d825d256603ec9f488111642222c185825d223a278434088d111de1bac97c958b2f0e5e266238c3117fe328c6368c8b178a11dc88557879116562cbb89785918a30ccbc1cc6f2f0330046468bc71892582488557719116562c6058c6718f2314c64b8bd12e7f1454303947981a2076c3b953e99642222c07d825d102e18bc2b686a502120a0433b85010bda01041a38fa10f664fa28c9c6bb21012c8618580fb04ba2c84408880d18e6327460292b3186e32ec63080fb0702097435f8c9113c2) (ReplayFast.packedGroup 6 0x24dc99e53cb8e264f2a727c3491c9d40661e290189fef12447fb5567867e559aa8ec6272a3954163139504a9cb0054a7240478042011a5cdd19f173544ee3b2913aa4c31fa49304545aa0e1512750c0711d4158ae32d962aa08307248204e458f623912999c34726650036345800ca5ab1a1c96a50ab922a42aa9fec75d27f9426673790989f4b22ec7d2563387925ba2afcc87f2e19573e3ac974a87b30cac1ec55c58c6a59c2ac2c8b72c6555b645b9584aa9b1a5cae254ddaa9a34228d9d1b309094aae1a092aaa8bf1d64a2f544f9296513aa1ac8c728694af619e92bc94ab136452a549389765e5a73cc7491cf14f564aa96d0a5d71ebcba252b38e9a49fa93ac7192d910e9e1a883a69c630f14718523f91f25372557c753155d45861a09492a20f02449ea4dfb8cb649d25b8c1b7247d2be627d8af893f70f8c8b044698132026c26542c3863a095425594a68523074c3be422390ce33820d1c0ab2bd904de0d189fb16e203ec6fd92b3026e4bac11194d127ba18bc19e95292eb65d82111c62f0d4a19e446f828124d24de42348582826f03ec0d18dfb16e24acc31789fb25f2562c09b89e12cc21a04354978904464ec41488c2b185e309c5dc8bf31852181c0ed80d10a2a1dcc37582c28523088c07d81a31bf62dc4959813713c21aa44fd92f92b165e0c462822393f603ec0d18dfb16e24acc09b966125f2562c4f086a92f121a0463c8c3d192e32ecbb8956d0dd6441c24291032ec104de31792b325f21a9433c867711be2364140854726f21674ae7846921d251c409b83eb171a0a4414586e3163223b411182e50db620bc05d8fa0ab9f1eac8cc8fa101760e240fe834ea7635d0c61b52eb8f565a5c3e44b7196e2068c31782c38dc61b7c16191d38cf24ec433f4faf9f5e3dda5b8c0fb16e2474c91ac3e11bdd474e5b891d3034623b44a889fb01f65e4ca684b71a46a4474ae7923523a6068c58c86eb129e25444878dfb13f603ec3178b71041a08ac11895f92eaa30cc6158c2f184e2fcc61b8bb917ae1a1c0ed80d106361f94b2d8c2925d63b12b2dc6a50cf25a7433b55f998f22f446058c53192e0ecc86455cfa46a44740d1871d0dd6474c4a789511bf627ecae795f90c5e596aae7c9fb0346474c4a7890f12a25e2491a86eb1bf603ec1ea88df0d021a94ae7950b2eab2314bc15743989a11dc90d4b718c5e1f243e787ad1caa1a9433c86770a922dc2b2dc6790cee5d544f051d393f637ec0d180fb23a648d46ad901120ee236c46c83d511de1bac38e8b192bf223c41718e010f9e1eb43528e54abf31a04ac597890d4a53dcae7d771197555b65e88c0b2216314a590cb211945558e4918e769bf7068c4a691d30346253407d8f59279623ba335c94d11e219ac47787ad16320b8c1708f651bf622d29e5c71d163223c41708ff3916a3fcc30f523593f653425b2cbfd17ea248c60549fb834603ec49c88d913f62d9270cd3cb180927ee1b381a28cd7386470041a393f603ec0d186a111be18bc33c866b071204247f888bc8cd7068c73c94d08347068c33583d116b25342730cc6b122a31e25acc0fb128a236491a8b648cd7068c31789fb01f619ac1e5926916b2235433c86772ac6258473089e1050243a47d285491aae3ce2ab1c1a316b219ac1e5904f9282534280dcde525c2413a5b8d01b05012d6633580fb11b22d645b2962d03452d96482828312124d9c43f956c96b303ec33581a30796236491a94d08cd7068c5b88b6516b219ac46a89e096b331dc5ac8c088cd719ac07d88d90d524dea335c9fb01f623643548b6516e22414141866b2bf12d965b280fb11b21aa491a963f27b729649bd8c3b2ac631da9bdd5d314b148d648289092d0221ecab64b718c5e27ec07d86a50cf219dc2a4854705022dc480dd7471e723fc43e34b6592822d925b8c7ab117a1f2405d81fd0db52d960d195cf29a244744628a5996ca31e20d1ca5913f603ec46d8b7103465e9c46f86a920120144a68833d09c2406c9438e4f046a00f47f887c72a6e1494a3e807306f206340cd86e489c308ccab584e1053d3f467e887e90fc62fa27e8cc610fca2f6a79fd7a704660a7c14d832504c12dc652c915914b25e7c52c878d01f627ec46f86a92012014446d890f03462964abd86ff1e7e31246569609178e5e2cb37842703b60ef45618be512e22dc279fc8c501f6237c35488db121e068c52c957b0dfe18bc6298bd11bca2b0c4b8938d184a0cf4bb593da96e3131c1198fd094b3068c4fd80fb11be1aa446d862f128a250479f87ab29162dc4ba188bd1cc622cc6b341a381f6068c981915901f6236c0d1895b14b2243c46f86a926f6596c823d48f192129664fd80fb11b6068c4ad9303201218bc3d59743117a1f240fe9235069e411c52c52358c5e02fc05d8ddb2469596e37f8f712af22af452890c120794dee07d89fb03464c0c46d895b0c5e3fbc3d59743117a1f240fe8ad1069209720d1c0fb11b6243c46f86a926f6068c5b2965b2ac630eab2dcb652ba7231487d4b6598a6302cbc88cc083474dec4fd80fb11b6243c46f86a920120144340862f1282068c61d8cab192a31446048cb9179e3194210910b01a2076c30387e31ce211bc23889ff140224346118f251c2e217c9ff8b65113a390c8db830d17da451c14e41a381f6236c4a0937b121e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b740848e66b053323c831909f0f01609e3ad875f0cda020cbef58259a9608141ce58238afe13fc93c42ab85560c7cc10d4d90f1551de3ad875f002651da9bac34509424dd2c0fce5f29a160761d083a917a5601e47a85d128850aaec0398050f5e1eb445c82ab063e1aa4352932330361c7458c8e55288623c444488d105b61f3ac0dc1690c5e342496c875b0cda16a4061806f01e9606658c8e5504621f3ac03d8050f5e1eb445c82ab063e18bc7338169300e1d6c3af8011302a5344c0bc1690c5e397c08484a10186105c0cc80f4b02b3f2cc09c3d529a1232e46592d4b00f18bc33b86792e8e17b43744e138c5e19dc33c85011a232e34374431f8c5e0c7c19f90251aae22f498e931f2a1a5ae40b495831bb61d7cc058011256e0ae44448a950b3a20d218fc62f300e0c7c7c58c791a22231c53d8c12863f601c18f88e51c261ec43d9950d2d7205a46ed94d13017128425194e4ad8f0b8c11f56b78c5e19dc5ca86dead471a94b3ac81111b149bebc78c529c270c7cc0388e50c5e384c031926eac070bf414e526f8c5e580ca864f4b869a042425084a301060e62709c8e51e0514d60818e12863f601c18f853522b1397e1a2911d02060f5c853875b2cfe4a1a29ac62f1a2222f429a86a52d8d3446b7b862f1172397c0b48d111bb6106cb5b8f4a9cbf1ecc3d888b91cce00fc549808b007a022404388d5073256ea29ac5350c5e22f453d8ab31642397c463926e8a6b5bdc354862f2d8e3e8498e87b31cce03f40b48d110cf2376cb5b8888863f602c8ac96f73022601c317831f11721ec43d985350d4a399c0b48d1111123d2c20b82b90ebe12da688c8ed2886167496c4535b00e0c7c3d987b10c5e014429a8d1111aa399c0b48ddb0c4a3aecb51867b0cee22240e382b9270934463d987b111726044317967502d2376c31296a311123d2c20b8b2715aa1d7c6888294ad4723b4b519442aceb399c01f808911a2529a18fd8110c5e22f41a596c711a2235435280512f862c9c11e959d063e20cc2d19675053960461a2932d07aa4c743d9980d110605a408484a31bb6603e0428398b01b00f401f8398b01745641f486a90c5e237c40896c71f424c743d98e6701fa05a433d8ddb0a995b1e317834b069a399c72fc9632d8e397ac04c6a90c5e4474081932d0eb63aec33d58078f56601699694d08db31b64ace580389d613940ca81e8b0031f746d751d797de475c5e857ffa91e3252bfec3e7233d4a2e119928aaff7250444b4eed9896418c776572b894a0c72b7cc3730835560e0b488b71e96560c3745679abf2004c8fc97d6a63f0cfc228972b2df23f8c01f8089010e00f498f55a9ab523302ac1c59d15293c0e31a85a51e0659e4aef958326ed5cae58c922cad6b1d8cb5a552b8f5e1eb4a95567d8f560cfc11696e6ab335cac13753dd846a1f22938c3e1067e2a549388379046a0394039471f8c5e522a155c33f27ba1144bee97fb2ffa48b438e871f163259f4b1292710c6e05a444488d31be60aacacc87ceaffb114419f83cb2cfa0ddabfdc7ab2cfa5fe63e681150f911b6636c8418a5931f8c9644ed9810600549c290f124de3b62bfbd225057d5fd6bf69058afe758fc335958aaf1f5e3c66057f1886e428abf7c43520b15fb623c831309915fa630397e8a7974f2c47757eb868a0e52bf4cd3511395f9e3ff8f48afcb1d8cbf1c4a912115f8669a897109915a86b508cf8afbf0d1475557dd92725bda554caa922d55f6e237941eafb312a4beb55f9abf20d340b492b4afaf059c72897d4aeff129c8fc84a9002a5dfabeac08d0ec60c84b5a57d3894e12a405157d18d764d3e408934e8643169419055f990fe0ae4afc87b12f9f169441c55218ec24bdc2d1887d1a4a541ca905701894e5c02be6c94d2def23bc38e96f6af97168c43a931d1a4a022a9b7c345072e4dbc1ce531d8f624c72be4c6bb1016237abe3c8071b355e464a497c72d023d04bb99790af8f252448496812ee55f1611997a72f870a7c14d82f904c15f062f797bf95ca20d2bdec84d1875556649c9558af77232460757b987be3eb2bdbd48b2a515ed62559792adbf0bec18096deaf670c1c483468987a61a22bc3d78722d13e361f28f8caf3b2034bce57b1929e23babd7cc471ce22f12bd6c3e711b54d5e24e9356af570f9c35d929aaf2f1274bc9576180220054bb0579392825e4643d890694cf004400a801314cd5e0e44e8ecd20b15dee1d98bb6aee30fa47cc576180262b42843c3a1173a0d6410a9086aeab2184638574b988210845ee96011c4a419a951c81125455d165e1892317a15d0e2108e7120ce2eca335c94d0ffe19ac46c55cb929a2034ae5570d90161aec7a356eb978624bc5dd56e9988224bc63549db9d0a264467989db01960d641ae83b1043d5b6e23a95269d5f034c75756d181a61912b2cd661193d575e47c9658a9db0134aeb4df7821637da4e6c35113991fce00b87f2a67b1a4499e4e4f802e393a3e0c7bf0f8151de3af94ec808f0264023517b924245ea9e8c88b28ed04161a48104a57b0d249e8444f889e4af2737ce9d1cdd5b2650a8d8b11dd15ae34f856aad3b1d74b6d53bd82d24ef2aebc6b32bad52ae49794aaa1cb0ecc8724e118d763842270c3c509c159c601d96ea8fe71fcc0b85415875250526f1c3b71bc506ae3ef81aaa67b) (ReplayFast.packedGroup 6 0xf4485397eb110627d43178a7b1fe20814c06825b263a0be417f841d1f3e13ac4ad8ea68e6708241e889f50216123c44197eb0c5e574c9ba831d0106373c2cf854b0dd21b7c0b092f90e7217342e785f9166a1ccc4ad8331101a22d238fc10307ae603c853466b896a585a104c20929a112c637f96e303b65c12155ccab2cda3282104c2ab0cd612c410481370ebe1d6c6c3871f27b651dc8a48c4917ca2f1caf083bd2f1551de3549632a7b70cf41e587ff2f4e237c33692868e3f0aac10481370eb61d7c6c3862f0e3e54a26c3c80d1ae219b46c3466b8cd653429bdc80d1f4119ae10482ab0cd64f6c8ac937b28ed4f6eb1f880d27b519ae33582ab129a52747ac91052d814deec10937a8cd7082415597f30ffe19ac9ed915928ee4d749bd5477a2b2014c9bd921d8d5248729edcfa127b5082610494d0a74f18bc19f88bd22b601040b495830ebe19d400880c306de3d2a9bbc6ff274d45a63d780629e975b5420d4a5f8cf219dc07e85471fe2018c733420994be1a94155880b11be5f347a5862f068a4cb41e5947128ee45a4c1196cb0a92151c020967f04121054c128fff0cea1b7c9bb85a90b8a43a28b4c3450d4a18bc3d687af22d151de1a286a50c5e456c98e9169acb6399cc0b94769cbf22d445582fd06652b1e3d787ad2ae60104ab64a5f9e96297ca68862f067e22f472f83cb1c9e4d940ff980d0f5a58d450797952df1297e15597cd1e96297c63c8c53192e302ca688e5f2f1d297ea68966b22d20aacbe6932d1f2e3d2c3178a5f18a2312c4218c470f5a1ebc563974b2f19297e7a5862f22b25e24601884317fe1eb43d78a5f2d3a5e360b4810923a61ba2bc4c7e7255a23145e351699e960aac8b4966b29ed5e1661f8bbb17b2311c6d98bf4ae971d7c3ad83450146605c563569d8ebe1d6c1a28b79302e297ab35d81f1e973d2c9e5c6a5264653428a7c10b27093ea6733810d1f513d2e7a582ab101a18bc9e5914f25e25d2c19f8d7107be40947d098112cd64c74336805115265a74be1816906e6030aba5c2ab101a4f2c8a78cc1192e31e47d0979aa29f453ca6855418c5e5504374566d8fba34cab35c33f263a18bc81288bd2b065f2c04480872cc54e9e3a58843274e311ab2bd78d188d456e1a5915aa79725349e555d387aa4dd4ae99476a29f3d2c155949d3022453aae9c3d526ea609a9d3ccff274e1d2aa6ecbc910862f12a4ec94d25513d2e155866b1e9653429fdc0d10251384e31786770cf2384c2a4982ca6bf4d7c62a868717794d7e3418691177d47ee31786770cf22e5468851698c5e1eacbf395372cd647ec37486e72cae39527a5c62f068a0f5499693750f5a1ebcc0681690212220c06184a31e9653743ad966ca1f716042bf85cb0c450aae15594d0a1eb30bc6358c4517862ff42108e709f430fa46f74d9f98822efc1d58c129743201c1ef97c4863f60a462542ab863e25847d082ab0d4a38b48ac8ba121f643d46cf4ba18d4a18bc08183d7243a19ec2b788e085573e8418f82ab026e4d7c354866d22d23a9cbc4833d07962e828b4d35f0d523e8418f862f2f6e45a29afcfa100a60c7c4b08e2d243a45a652c95d322b13e8618f8961055604dc3af875b07aa60bca728ea704ae5e1433688dc863f0aac3179169063e1a94c10935f067a0f2c9b293fb1f42393cb1a81ff29394d7eac5974b187a31e46298c9719762fbc5e88c0b063610849af9588b0431a94317810307ae37bc90e856f0cf50c7e8b4831f055604dc3af875b30421aa4336978927634ec46a05821a2d2014c18f82ab243a5e241e593fb102e237a9fdc3cb27f6237abc4d82b2b165d2c6568c7918a6325c65d8bef17a2319c60593d1008a076c34380d125962a844e183b102515d2ea8187e71f2e562cc18521dac66040c1eb8e4f295145a68b486a5264545a61ea831f055604dc3af875b22d21aa43368051243a201cc104d879b0e4ec60428de6a43b4d8412b921d07354d8604194a6a2d30f5418f8fcb30410c7e15581370ebe1d6cac5862f063e1a94a3b932322d254a4c1a9789276230f463c8c53192e32ec5f78bd1181610849b08e6aa7631f9cac582ab063e1a94991862f026e1d6c8b495292a061d7ca3b983527625e24c1b8bf92e9630aac1bc31f0d4a0aacac581370ebe51dc99198350c5e1d6c8b49529306160d6352862f02060f5c33d97851c9e151c12c803ea2d318bc3d58fa122d645a41a385a51ccd4c8e1ea924c863f0aac317831f264654a440b96c130670f5c6f756c1a9ee2c8663c8b21192d4c8e15581370ebe1d6c1ea93230cda5b04bc2c399073622e41a38349096a0c0418497cf01114c8e1ea82ab026e1d6c39d862f28ee095c9919785204a0cf46c3931d02126032bc2d58b2f0a30f463c8c53192e32ec5e88c67181610840ed86870c0e39c43c0897b140160c64629609178e30048858c32a647040c344867b06020c245ca8ebb10710c7e09b875b0c5e522c3d596611f4245a408a83470da21f3458a82e311e90aae18f82ab1d4e4c8ca68582b9fa2329c5f287fb18b955ce31795732ed15ffebff8c90b0370afc20c5323868a60ac35482ab12c20c7c317932d0f5a1ebc99181690212030cc1792870796606c0cd80f4b05f0f547cc582d971a4e8e37493a30dc560aea68831f05562584753862f11b24cb440287ad0f5e)) (q (ReplayFast.packedGroup 6 0x50c42e385a910fe56f2b01c75d01f62d644a089390d36599c70991bb24ee5514b1c9184ab4f5d7c9f2434f8032006c1a79020a6c34d848a396029b2718a46c94cc98d6a0f84664939f822a237a6c9d5b70cbd357e626939f18a135263588e0289732af456189fd12e2352425c4b599b262d64ad395f92fca1d746af8904ab4f36dc3ae89050d365ccc4f05255a36a20d282ac6b524752d665ac8761120a023c04889091abf348cb284b5996b2415444289050ec60054008801314ea007474e8d5ea0ab569c6db500b991a24bc6244dd9ac7a30ca5accb592e05352621b835696b30c246c94ab98d6259d205fc0bf0ec249545ac40bf817e5ad44a296d50021255e4028d48817f5ad44a28629017e1d8492a8ab8817f255c05f8dd92d965ad4b7c8a7d201602243d78ea6a01702fcb6589571bb21eb47534dd9928a3a724abc0bf2d96251473287ab2c0902feb5a89450c5222f405f80170696255c0098761157324142f8939692af2514b5a80bf1bb218a445e8e9d03fa0d0400b96cb1d661274805890705fa255c55c905492af255c0764dd9a6ae004c3b09362817f18a445e96b5128a5b8c05f8dd92e0a1d8486c89050e2e4fa2b82c629128a5ad4b7188bd017e376474e80b500325b2c7598011274612743a6890705fa2ae446c8ea70f8e19544fb4ab98c520454331866106c22ae26ecd35700221d846ec56e3ad6a18a4b7187610116167c92a9396adc75b8cb7cc75d2d255bde34d8f52adc75ad44a28a7d2dab12746c956cbad6a2514b4097970026005400880412ca15ae624d83d120e95ad64a2876322555a763e487c7046e01c4298566d929e2362a4fd49f169159ae37486df03225dba79dc16709521d8c046808f2d6a560431a833f0dc63cec9ca981aac6724e47535617adca07aaaf0cc6b2c0231caae9c95b1ab5564e19988aeab1f0234043834d2b01560e31285d08fdb32ec65187ed18cd5606bfb841c8f0b1e143c388d8a0ab1f247534fff993a2f2c5f4800d18c13ff6bd78c6c9cff05a473f8d089e773ffc79d8f8380de3ff2157c2af083539feb908e7e9d873e0c0394e09802a004cb134d1b98f2319c6058bef17a20034651471daf0a311236cc71d28862c6415986d88dcb346c45d8e090b3a23d476186e49a3722f468d88f49cf3524cbbd4d2f87c234ba09bc3291cf204da80cc5f122d21ba40b495212ea13ca62f387a69b9f231462e48a992b22034bd14749930a537a399c3d526e904de19487490d4204dc39988a912ba43b48fa91fb1b9e384a454c3290e9204dc79487490c5e1a8433c93af12b2503446c88dd2d6e2e543ff880d2b021ba482a901923f604cc3d3861711523aecac988bca0331d2431793af281a2e5437489590d424cb4c048ebb2d3e185c3d34f2986521d2409b87331e523a9c317901929a155ce9ac95409e5318bc3a493af0d4245a4ab98a5f0a8e596c7098f29008155ce3178749275e1a8433c8b950dd205a47f89804aa8343c45e7552b8f5a1ebc04455218f5a1ebc0454db9869a36e271ecaf5053d0c2e71e8c5b06163262a3bd7bb18914f6ebde8c36a77b1eacace521da476205a8dbc051053d43c68c68bcaa0330d1498e915b2a1a05a4b4186e90b46602a0c0d169068a29ec3d68ff103013e7e1d08e7a9e530d346ab4f038642059cb418e51010d0c86046808f064134861f48fca8e67253cb7b43298c5e0ca43ae81370e661a94ac786790a92151c908893912822cd49c284a72bf25a0cb1391691d4d1cce194875d026e495439989412b4e3482563c49512111cce39983290eba04dcbee8ac706521d7409b97dd166a1ccc31796632bf23a9a59ac08f1a1a12a4beb974e958f5484753473386521d7409b862f2fba45a43999769272a2cd47818ac71e525f54b314ac786521d7409b97dd2ed24e5478182bf1f3e54ac5638fff11113ca63178d5725ee103c6ed4f03afba1d7425395f92d0654ac7cf4b3586521d7409b87330c5e45a4bee88071f4247ec0288b351e06024413094a711aa5c0c2f885f52a813c0e3ae862f2cc6129c7d18909228e0bf47944b35a2d2023cbea91b68e6718bc8b497dd0eba129453d96832b0a1eb4020432984122cd419494730e663a9c97c82088e67082487883298652534226bd62919190ca610484d712b643b439981370ebe1d6c1e883292a79135e59a820909ae4be475344d7a9a2082497c8b350e6604dc3af875b0e7618bc1e884d700a6393c90e8f03203245ae3d68f329e0754fca7c87e722b223149af8f71194e30ccaf097a489af0f447e58aab100e1aa433680511752585c04184d6966b1ccc09b875f0eb6082497c8b3528e643c4bcc8f0329a143c6bcc900894fb43c44648a7c966b534410492f90e6604dc3af875b0c5e0f4459a8f0312b6361c876952922d60ca61948497300545ae53396cf2ec244cc52d8b791b665c3a781d4e5092e220c8a6950d0f623c0a59ac20907a21ccc09b875f0eb618bc3d588bd22d60d1c9ed81152a7a022424b85a5166a19d49de53db8f5608248968733026e1d6cbc353bd87360bfc183883896b72c3c5ad8b9f13353f365838b53172e266a7cfc62f22d222f419f82370f92045458a4dcf8d4a18bc33b86790a92151c8ad862f0db65794b5c849127791cce39994d09b0f0f944ad8fcc8e731a9492647338412123c3998dd7068a) (q (ReplayFast.packedGroup 6 0x1d74031862919d212143718cc52ce65a6473485bf26965ac22dfc0bf02ce16fc8984e69811a57e40b54cc58eba05840824b05901251724e6c4ab1989166605a8b0480c7018c08291c52e65018e08280630a5a16642948ea70e325aaa031c59900c61d744e680fb1cd246a4a194e698c521b8c2eb96b0939b3a9c031875d0c521c6437185d72ef1166608280bf0b3214b4aea45998eba041405f96f902c115162f6850127450cb61f18ffa82c318a4b78959680c71d740b089cd2caa0cb4082852d067e50cc38b8235089a230c5848063289a5d8400a86572ce10cb63ae89cd02c20414296832d0a8a595419f86290dbe1b8c0b3859900e2113458480632e3116662cc8e0d845a498a2ccc59921e52c2625396d2939b3a9c0b0832d8e3248b20b0c75d020a02fc196852d2df205822a2c1050a5a02fc3149485068a129445e9019110a5a0ca954323802a59c2031c1050a5a18a4a9080630a89058631486e31a12058419148c38952059c912432dab421d7475381051a120cb4a2245bf91863b622dcc5bf0b721de2422cf5d11e90cb60378529064718a432e8b0925250a0e60b8bb729b6303a082c2830eba0414439832d108a0c8a196c283020a21cc3ae95c086470a0c08288730eba51ec07d83230f564e3c85688330f9222bc17b8ae4864702fc08b82830eba0414b918cbd10e651ec61c80fb0c52327c191808f0e8e569437594330e2e301cabe861f157a22ac45789fd12920cb46278711a0ce2faa191c0bf022e0a0c3ae81052e4632f4439947b187203ec38886eb28661c5c19185a31e2220d460382a12f224bdc23789cc86470c8c898471185061d74082947b01f618a46748e6882bf127443f890a820b0414387875d28f603ec08b8283017e18a40af954d1c19057e08282830eba18a4a3d87110e1e33a405f81171b2e1214898887f02be383605f8117020a5c8472b41058eba0a0c05f810512663bd2082c0bf022e51ec61c875d01f60a0c314952f011a38343d5954d0dd650cc38c8e1d0f8e32f43e48527041a08d41188aa3180e2fac12d810519860e8c610554d890a1b7c371859d02b605940398e1d1545383605f8117196e327c706952f011e1d7414186292d6d54be141952f0f565cc405f81172a9a44c2706c7191c1954be05f8117193e32dca3d875d01f60a0ca978e0ca8f7045c3ae8283017e51ecafc8ff52a9e5f6489855c1928e24120afc7ab02bd5696314808f0e8e50cc38b90e10c3e22bc16c82e105be33c44af80869e23438431480910b4659ac04588351e22038c57295c09cd30a0c3ae88731f4618a473496628e8f12143a34e698c5246cc17d95a51cd21c5cb6a4dcb9b962432bb6c1650dd13fd643e85a31a4a3fd2b5bc4850dc615340df8d66ab2f18a4371914b25251d1e36f87470dc5553e38c954eaa9b1d7414195f901f621fc04680bf2e063e8c24e89652a5f18a438c9779090a5694297976d1a994fa649f8e64a52b20d416c88ae9a230f241cb4b3583325dea141c0bf0c521d74141890f1d3a5c0c4848309166a3bd49f48928966b1c3c34b96b685071d7431482830e1e1b7c5ca954c8baf5d3c0e0890c850702fc08b8cb1252a32f414197912a650a0e05f8117252a32f46498c630eba313c59a89e101f630e414186810d3a109c5e685d70dd650cc32a82c51a224f1c8d4c2350f9d34460ed8c39084e2e9c5b18b17180e55f41d98ac1158639ec4bd8971019a1e0c8af90df0bfa180c8d445d7817e278434e8bcd0c521b7c3718b95029a19fc5c681bf017216542eb8aed1f4611bc1c5838f06f2301ca97907d20012cd605f8117252a1d7459a82cd2b2e50cc38b8d11278d565e31486df0dc63424b5b8b9502ce1a7433f8b8d0bae4f4a94ac75d0c521c6437186df172a5adc33f869d171a06fc05c92952ef246d41e7870ca52b18a438c86df0dc65dbc9e984a52542570c8a592948507259414153e9ad02127cb314d118c5245a444482eb2c4d2cd605f862912ca3b7459a8909094a4c9c69195970be219fc34e8d10911305a473f93e90dd2179445782d905c22222bbdc07311ea0b8c3e4576f881623d2bb4c87b094e2432a01d403194d449e43d91269e833d04afad5f52d9d5d861a58013056a47e420a575f89561a2270ec22b1c395d460b293a2ae97241424e8964ae673a9cb90c93d1d395c2605f9708a9eb387c6e4886f29ea3282b84c9b929915c1679b925eadf31c64a9256f586962c12b71c32d115d0c8e19196d58c3e22bab33cac313fa12e44b89709184d4e4614085a9274601bc9c844c583b21312b10c33f289a113416d841a96b3322c62d90c3178902fe3148b591272250405f875d2c42596c1e7915d1d4d58863ae946f0d3602fc3149667094a29ec2819620ad6b31445f68ca118763024b01c31b04361084a3a4e13868a1b4a52fc3b117650f3e1a38d14817f2d6449c92772c062d644a089390c521d7434d8d27166a5ad405f8e1314be3a9a05fd6030eba349c5ac893912822cd4b5a869b121e02fc31491fb2d6e33241e786eb1d4e45a46908e670a4e50c4062952d1ee210dc9cd8e7aad97307cb1c8c04ad6b18a4afc915b1fea4e12b1cc4371f3d3fd6314876110fa168c7fa86e90f625bd2b02c1eb0326065c32f56038c521d7407d96030d6a237c693946f2cce040407e812f050214041da9385007a) (ReplayFast.packedGroup 6 0xa060b393a284f31d749ff8fa3093618bc07d82cd00c615242f6854b0bce1b7c14094f1272a395445787cf06660a1c13c839899cb168c67248898c5e4f4c1a285f1111138d69ff8f451f452aa66248c5d25962f92346caa9272d1a163468bbf0d0a2f0a4f0c0630d7a2782704d7d90c5e018c0808db91ace5adcba0854c9b97578c37248298c5e53bc81288292eda589a6dcc10124f934aeb1794989a4b3aec6df87c69a2318bc0e281c10456359a677c0111c1133a60b38f3b00364e8a672cce9272a4f82662c90d258624224ebc9492bf5165643e97630b4624347a28905236653c40479731116e33a4374883511da1654572837c8dcb31ac6208bf922be2efa36cc24904e916a69ce924286431b94898832109521b642d4482b8702129497b8f031db11b9643e89d68db3059c72886d9010e20ac6dc46d98db21b924ebc5a31a4a541c4eb82b310692bb606d8a6893730f1cbad9509044a0954ab58af5052d232e9e984a511874bfc4424889917a222437448ad85b60afa455c93b2fca34aa444c1692a411c5e19e8716902b0834137471781fe3442386cc3508e2307231ec0470ac116fe289899a8afb20ec62f44e998c6145464f440798d6339464542cd80c604dc3ae8117059a101c24e9791121a21fca7e4407859a1d7420384ab1e4d101e484890d10f62592166c75d059a127440a42cd822e13a461c875d059a18bc0318c75192602340488c4f1e4e5dd4255887f228e03ec95e9397080e4de479c85011ace19dc07b8103179a1af42be804f294a301c21088cb1ce10ed600c83b489d3045c3ae82cd196e18bc04895f91cfe32c4793932d2842472a203c09127221aac04443ed985e305c2388c44876b151ca0342df8f9208c403942cd90f60b3416f4385907e5fa216fc93b1ece0b7a1b0d3790c790b7e43d893b1215062e18d96ae82c3045c6274107822e30e2082c063026d030620f8b9c817f3af46394063820a018c05f874d128e480a05fc063018221cc05f890f0316041c48240bf80c6030443980bf059a0b7ca198361129205821b0c2df2866018c060887321c233bc3ae81052d5a18a41b08385010e56cc1a180e301860714486436185be50cc03180c110e6438467786eb03161d7405f810513720d841c28087022e243423781bb095a4e642a286b301ba0fb21c2c0c1017e041403182cd0eba062c16f887328660e148708cef0c520044b1343858c2a168c94a436180c621cc05f8ff51b950b7e31480c119d2062c3ae806310e61d1c7fc84850026552a0c5c75d017e018c06088732eea3c9a0b0c32f1159041e3b1876100c626e405f8f408183018c4dc80bf018224a448781071c663c9a083c063137202fc06089290ec21d8cbc8810710f657d2083c7630ec2018c4dc80bf1252243cbc88907093a57d2060c063020a02fc31482cd0eba05840608e371292041c28f8529076a51f420386df0dd21c6ca19832f1c6a22240c5838509d1041e3ae80630182252471b8161017e041416686292ce65a5445594330e2e0cbc71a82df08ae0cfc24a88c306c213a2060c1050b7e0304a198161017e018c16691a9020d03060b0875d020a18a436f86e3115614b479c808f01223314b1595c9018212bc3868aed067a3ccc0ff837c998b02fc3148161020a1d7436f88ab1e72018c30a95c30a520b3419f95512c964f4c54a82292dc63ba2455d1a50209101e4a495c31e72185445543b580c6252471b81050a5a26e43148495121657c443c840682c304142df816085bf44acb8d416182c20ed43ae80bf020a018c1668629198a1c6ca198717020e38743e387cf0f5a0b7cba6888910f23e12444d7512e3515166498c07187232f46278bcd2afa4b848af422b8a8a1ba20b0c75d020e02fc0318105059a18a40b087cf199650cc38b822b0f5a22249364e69857e2e622d4c4a912190ed605f806313721d7408282cd0c520244046887b1c6e3314375871b286639a4bba85a900325d1c9d18595076a53243e7820d046241a478c96232cce2af21dac1eb0d660ed22d4ce69198a1c5c04680910eba02fc03182cd0c524e5c2d485070f8e041a734c0630eba5da257ec2ff08291aae2558259068e0e722dfc0630a5a5c221f6c14515fa01341f643b5a9da0fb40a2432796ee476c5b9412d864e4e92083d70900c7041c3a681051b2e1aac03180b323d1018e03181070e9a365c314870f19d2121409680bf2a1e06fc6d1412d811a5762083c75d025a018c08280bf0c5216fc1da86990cf2041c73480108b7f1d7409681050c521c6437180b30d324682149cc9d19162f145f194e71652311a0b5cc2f17723a54613412d80c61d7409686291fea3fea096c0bf020a04b428f80630c520a4c0b58105025a14b428f95cd00c50c8e43f883282d702fc082812d0a3e018c314816b0527021c8ae8f2682d718a43ae87190dc604b40828529052601ccaa7816a825b0414314812d0646038c34c8660864704b43ae8063020a18a434c95c5204a1b6a096c75d0b7e3c440318719025a0c8c07d8f490b7e1c6405f84d086473fd4bec8010825b18a40968da70d320412096c75d0b7e3c4403187190e2e041431486b306463fec311812c9ff7023c2d193968647018c0828ff52cf25f641914f1180c61c6405f8e6990fe5d2c486412d81f6041431486b30cc2160c09686788b7f)))) (q (q (ReplayFast.packedGroup 6 0x20244078d5886573cfc93c41e58c6219ea095c32b009a0f8c07e814701b603a40f2812b0a8e2ba2195c04d07c603f40a380db01d207940958ae908b61474039822f07b20caca33960a8a3b14742bd85cd11e927ee3b2867683cb0f8c07281e51fd903f607e881102063c9a268c811101e2024268432580b6530a095c2250682116c85840fd82021a9c0958ce501fa15249c240fd8d4e339419289fb044a03f42a386730cea589a095c6a707c6013407480e5025633f4af28ce90a8e15fa67ec01b044a5e9c70d80130a9249e2674d5e50a3a51f4039832b19d20a74271839304c133a6048808d064a0a7404284e299cb0f8c0268fed0b0215fc0f285cb28fa2174039430f861e11cc8dc4cc5a6ba534258cc5eb0bee1e9a53aca7515462c648174b818c5618b45494b1981d60f2c6fe951506f21f140ce8664954718e47204a7591765224293869b1cb527869aa8053137303ac1f086b5285a052a49aca531ae628ec5368561008e1e0a499c45b1b31232e5368fdf1d69230e3208c789157253cb644889921e302c6298bd118f22dac58f876b03b64ab4376845f0d0e3304ac390c914ae35cc4a68741140625c45368cbb21b65fb416992ec905731e4720939f24a11f6e3d587db0bea221c414cb952bbd1f6e3d58763972a20c23b0c69d19a91d7645d911e8e9b10dc18d892d2572130a3a3c8fd11fe072a01ec6770cf61d943b380bb007a4e1443f8f4e8dbf21f42a6468d8f561f3411a822d27ce172403945a3ae7a3f1a274c05b29860454928813686c3016ca70433b98f20cec651410589d231d2031cc3b186e24b4613405b820a018c3a68361022e016c43e92b3197a24144a38cb7126a404a02dc11700b6018c3a68361120a242443f9131095a57ca02dc36100b63c9a29bc0152a21016e031874d07fa18bc02d810b19dd0ff643f977480b7018c3a6805b1ace1a7c3ca84850a990d8608b83610a6e32dcb4083fc8a6f045c65883fd06c2222ca5680630e9a14dcbbb43fd822e0ff4031874d22620d846888fe08b3f2ee49ac8bf28b2b12944844545802a00440098a748a6f018c3a689090e264acc2f893c9080a39f21fec0630e9a0d841c7d5711fc10d860318947127a54920b2d2d717e5018e031813707fa0594487836110fe5c0a1b0c3fd02ca243c1b08ef5071e5c2a1b0c3fd02ca243c49987610ec633f41b043fd82ca243c031862f0eba241448483091a2233bc9ff9681026e1254460438f82ca1d843b18f40870721ecb8a4361a2622e04b674353985e44645f94165820a0592190d5752c490b3623883a107050a5e5e48bc510762f2a0b2c2cd0eba018c3178117192631d41908c3906c232f437f8165071e44c41a98d6727fa226c08581010b4a2a8c6108bcd07fa408c14b43fd86c20594166811706420e3c89883531ace07147d188731cad0fe61d28e7a871f18bc03192f710fa33921a9c165022e324c0318c7506c232f437f832118720b343ae9131071e042c2568cc519b6301c2168e09179a278406885471cf60d4c1cf8396871f0b3408b913102ca324c0318c7506c232f437f8321187218bc3ae8c21071e0fe4bc888730e8e313c6628e451bca15345618db912e24e345e643f9822e0d8472b438f822e0c8461c82cd22620594649806318ea0d8465e86ff0c5e1d7470487ab179a27842a388b3052f301c21683a504f3034473d4165822e324c0318c7506c232f437f832118720b343ae8cb102ca4ffc7d1846f04f2359c9fe859f01f620f465b9791189e38d46f284270fb6040c1c5839315862a8c5e6854512e2076c80784c7077a0c345f58225052d09e63ae832102ca4ffc7d1811719620d8465e862f059a17b4a7e86e92f22210c91e8279193d059608b8cb1064218bc166875d22620e3c610810b1ace19e407d83f9193e34942a3856527460d4c3e781652b62391a1fcc361022e4eb21c7c75d059a045c8988d111f46324c0318c7506c232f437f832118720e3c6b38101179a2214bc88c4f1efe37921c7c117064230e43ae82cd226234447d18c9300c631d41b08cbd0dfe18bc4429791189e37942138471156e35541fe814d04550d8608b83211872018c63a8c93059a1d741b09723196e0e3c97b887d0b46376c2ca846f2ec64ff40a68c07189e14ec2a48835084214dcb2c8c6305420fe49c5438f86c20c8408b862f059a1d7403191311e4e042c6b3867901f60e3c3d58fb72cc10e3e2568fa310be042c6b3853b195225f462797231872018c63a862f193e331c1c78db90a8e2f341a988291c8e0e5c6038241073e10840688d370fa90e3e317810b1ace14ec6548c9300c631d485b9723196e318cb5b86070dd63a6a1b0c117064230e40318c75192618bc166875d1056023c68993ff1f462414237893f189e38d407d868d1ace38e43ed838f0206167c5518bcd13c234548858361180e26e4027468d9a2632dc65893ff120a24fc654886101f638d46278fa308de023c61c862f00c615242f6854b18c61b7c374868d0fc62c6472a9819029a1f3c5f582352596301c54b89d32a4d20ae08b82cd0eba44c468888c31f450c8608b82cd0eba3c9c9e98321197a20ac658888910f254ca444c75d059a3c9c08b8321105633a4bc88e7e86430c844558cb1196e232c44491ca9cff1d7476e82cd110933a608b862f059a1d740318ce92261) (ReplayFast.packedGroup 6 0x1c7cadd4545802a1a0400880132a1e399c31786db0ea6222c9c28d4b008200ec443878f11b2201452494e51cb220ec2a2478f91a61e3c2c0468f9116005434080110026543c36d803b270a23748c1894f0f224bec0a48a5b0d161a3c8048a66a307005434080110026543c733862f0db600ec9c296cf0ed21a1c7a9918314b515164188544a3a3237446f880d12c1472e2f9854923f5471633085cf1ebd46ce0ce8736964f2c9c56a8294a35331e437f8cc0a2a73ce43205131987e2fdc31c890f0ed62ef488c805b1272315c632968508be2b3c68b511998ce2fdc61f8639177a04dc62b86ed21e71cfc73b4b418e7e3b3a0a5c69b07c226e40749019028e052c4a88b40a1c30f8419e8eb5214e06ecb0b50b7909a321a858c5cf06fa55d432d8730a15b1e7c3d39093832e079a834d00924d243a281fc723174a40fc47b4f8d87aa3f2a798c95d0d6e3e32367c19d0f621b3a715c19d0f621f34367c5cf09f61b3c0394aad971e016c5d745dd800a02aca3f86c90bba164a498c6271ebe198429787348ebb189c7159023117a3bf473385270d1a1d72423c1d902f6132a141c6f10dda308c14b8c12836330443f18bb7182e1a443038bd5202e06c483190d30dd61bb42859251182506c65db8c11008a098c60b869118361f8c5bd8aeb166e28fc51d8a3913860d7c4b88a71155a2a644988c2129a2211c607831b126e405c0ed8ec123724b2c83182832676091c0d88867267206144cd493192623cc2423ca371ae6222c60b906923b2308c4238c130dda24ccbb24847928a36dc34d88172afe386c2978846a0d325149ab936723a1418e18d87e30c0e01140ed878314de29c44f38a391e4a3b042af87d12591406631386b5137233243fc92bf2027173c39a4ffb8d5a47a27fcc06d0e693fd6660873f190d3fb68318c4a9e0311bc7804fdf808a1df453789bd04e63f1eab481289f6f41346604b49969202c4a4f4fa39386049a7c2ca3921a53dfe52582509ecf231c60a4f5798d6101c40786409e9f303c95d8c229e93309c48b8c3a9e8331f46438f3f9086320279dd2cd0c8e3ce6632851519413c46077819b11ed3c0e60a847d18853bee4ac8cdc9dd34d340944edd901a35c2754c7530f3d1d861eb90bb1d06040c3b083470be612ccc074e95a44a4dc420b4e7f982e1cfc60a4e358d36189c71a80c50cbe1bacb118e7f15853a1e4638c0e9c6b38d450e88c713fa2fc46078efb181939fe4b88e35918e38d273ece4527e538e621090e31d150a5e14b869b11be0f541c88e7c9c6b305c5f88bb7181e39cc60642979cfa253c4a889390d36189c40888d3052e0e4408190bb0ec2395c2f98e5b24ea48cc3b48eb509660a141cd439192725342157c34b055d0a5e73e881112721a6c14b92511c36363c476822f2ad6534214bce7d11a620444038e571c720a5c19e83911b1e23b4ae343918d36189c73e893912a2201c40888d31cae042408583910cee0cf44a78f5f01d638d47bb95c700e538d619e8523022a48b4c068769063a02447ab4391a3da13e46df80410e56024418e922d09690a5e4088e57100e38e4084829728de47b4037872b24d50a5e313869b100e20448da8e7f1cae38e40858e7d11a6253c4a88939121e38d439d902b0ed202441c8865f0e5614cc9688cd914f61e2c14b85732a062314743439182120144076806f00da14cc9688337003608f414a839111793a1eb048c8d180230cc47d909322bd39fe8d0871922a5395e34d86271cad39f634d8627157236dc46e9055100e0f7c1ea8e1b1c72395e9048d269c731a6c3138e391c8b023c0e38dbf28dd38e69f9810d0cbe006439585329c6b20344a68db69c37189c3308da70162006469396130cf5383e70789ec9a0b213c6824e0f8a9e0cec63c8ca314a2386c71a8e0f192e391410d8e389c8b29446518c790a9e0cec70d8e351c1e325c36a8d331c9238e65f786470c82034437f8bd12b963302707ce0f1c6b386c2a7833b194632ec71c8c971c6a528271ccc7914a204dc7438c889c6b31e470d854f067629444a790730c81386e71c94d518f21a2c5e88683192e1a0465189fd129e38d48768e1b18a538e663c8683192e383e2a7833b1946383c6564e35929e5974876923b184a314c9c18bee9c3731e408b8cbf0a9e0cec21b8421198230f470d868307c6325a70dc41f14a23aa2707cc7914a21b543ee8d3304362fbc4548bd11c13034434586469c0f040ca5444d99d6a13648534d998dd6197c32e80dd01ce14bc2938a93952638740394d67846a01ca6acc34d2de934de29686b122ea199445b80c50f9608341aa4d25900a46c2688c9fd1ce231e218ace43062a033467c4cfd8b9a22dc8ba4ce992b6383a672cc6d18fa1bb46454ae9917618c4ad8837695b34e046438c950dda31da407d35f18b21a2c5e147b992021ee228ecbff18fa322c3768e7689a315bc02943e3929e48e21ecc6eb0dda2b6447742e9a46203a44768f770a521992095c8351d4d03f645c88bb0a1100fe35380fd07c601340a3832d01b6078401f812b05d219f42a386da825700fc07e8e06807f04ac026803f09a24172195cc7d03cb2134641403f81fa0cb40f0804d07c6051c06d82e9296e01341f180fd065a078417481e5007d0ba611282e9002500fe095804d07c603f40a380db01d200fc55a8b7d0656)) (q (ReplayFast.packedGroup 6 0xf2c6a0952906ee09fc6b88739041a1a044628ca31c821fb419d8d7e944f14545de46db8cd6114419f928b009e1b6c19080ef002e36744a78633117a355c40e815d017202cc1bc8a0b245a234c46a87c30e6217342c18adc903b1144ab3806d144d162619080ef1b3a253449c8951129e243c335833f08a218cc2c486db1aae31245e38cad18de323463f857303b61a1c376873f0efa29b453589d51ad61b2447d814d1e0116261908d9d1272253c487866b0b12257c4b380c5245a2f1c6568c6f191a31fc37581db0d0e1cfc40e4a2780e21cc49164967864203bc00b8d9d129e0cfc228811f00e201b439896aa92bf0b6c07786330642367449c8951129e0cfc22880e312be1a6c14b84b32c6a283c25b841b012202e44b34a0987960de236dc0ef1b3a0cfc228862d01c6257c1bc823511aa363c32f432181de006400b8d9d1272254409b8a271a124b64b4c931f21a10b6e0778017067e11446f980b31d42047a077c0ef24590b265e38ca7191a2c9462e40ef9b3a24e4335833f08a2289ca1b80ef1b1e0b6cb1840ef864207ec16d8a0901de066c36d83790f5a234c96987c681df2824077807306f2047c2e788d30591289e38c81368db701b40cd811e8cd71144478833f08a20f841bc80db06ee490409b80e50cd607ec16d894f12721b6a504c08b0112021c00846db867e0f841bc80db01ca490409b86a91412022c04387690db5282619f8631117a352c3d8810102da559a335c33f08a219aa29bc5371d9d19aea2492a08b13254449c8f6c8afb417487d45458dda430c29bc55b1ec50f0676290cd21a50dd60ed86910f050bce91a86a921c22df4081828509a219f210cc753071d06562be8c5a826b1eac8b840a38dda4322041c0112a1d010670f8eee8063086c7734011802229f200fca6f14a2117a00ec45f14ae005650180139b864d62008c0310d425b3c0098011002a0dd400e93850106007c49b891f01462a9c01dc3d11b49007e9c280831a822de401886a12d9e1aa452d8013002a00443358ad1003e60341cd88bb068a11bc6778a272216028c24d81370ed1007e01886a914b6004c00a80110cd62b449c280831a822de406886a12d9e0dd400e86a514ce181c29b8a09003e0f441ea80a32266076c18d80450ff6390c4df89bd1e4a28ec50e8a6f2596157c59494590f024ce416b82f3086a483a018c013002a00443358ad106ea007402093850106399c33e88bb026a1d4cb678545014624dc01d8031157644ec76c8d410e3e11bc5138b792216296a01dc013002a004402093850cfa04d43a996cf06ea00742a280a3126e399c3178b910cd62b44376873b117614dc01d88dd12724bec0ca877d039a076c0a48a5a832b1bb429b8a6f14da29446e492cd259e345c062841f06f22de2018c013002a004402093850cfa04d41ba801d1cce18bc6a580311272234c47e92fb109a0f04b878fe71e2500c60098015002201049c2867d026a1d4cb678375003a151405189371cce18bc5c8866b15a21bb439d803124760f7c52d8e7716f100c61cf8381002600540088041270a19f409a87532d9e0dd400e8545014624dc733862f172219ac56886ed0e7622ec29b803b22660c6c0188ab504322de41f585890286073485981948b1303cc0cd819911e506560e681eb16e23a2c26481952452289a10cc5450146004c008801506ea007418d8041270a19f409a87532d9e24dc733862f172219ac56886ed0e7614dc76f8a5b03b61df453b897128b2132c23795a7083e37cc10c88f2806315140518013002200541ba801d0636399c46c87d700824e1433e81350ea65b3c49b862f172219ac56886ed0e7614dc504801f00622b245bc8edf14b6076c3be8a6f14da29dc5288dc913aa25c49668853014237943648e9701924cec2c44ac9863624dc3a68f2f086e11bc23d8479157a2afc73d890713fa3c94069885f2f05151609a89451a9e29f209ac0150022004c733862f00824e1433e8aa70ed204d4051895d1a9e56ea09ac0150022004c7338aa706ea007409a8041270a19f439d88bb0cd62b4429b80831242151455d8d412bee0e6438f8b7908de0e7c1ea8a5b11f644cc0688ac9159a365418d8a5112e2234c26192b10c8a107c9258ab49b2b005400880131cce18bc5c88041270a19f43b48d4b0cd62b441ba85372cda4beca8686f726252926a3083ea86eb0dd453e478f901a3652347c6b119d10dd69c2808306ea0f441cd849b2a790dd60088013002a0dd4335c69b0d1d0dd63c78a5b01464e140418d4116f20054009801115a20dd44a6895925f64ab4b674375802600540088ad1149219ac1ea9385010635045bc878f14b6034409b8f59002600540088ad122664e140418d4116f214dc0208a6706ea5c3c3ff8efb2d3a1da4ab64a49a70a020c6a08b7901461e3c52d83b30a6e0054009801100b62504a418b91144e4a241b38ab48f1f0f5c3358941220919ae00a8013002260341a2866a8a6f14dc340801500260044347c6271ccd14de0098015002214dc5684545918e2a9a29bc0150d02004400986db0a8a14dc347953b155d1a3e00a86810022004ca878e670c5e1b6cb6787690d0625047ac8a668a8b005434080110026543c73388bb0a8a5b3c3438a5b0e3e29f22a2c0150d020044009950f1cce1b6c557868f11761514533868b14b6) (q (ReplayFast.packedGroup 6 0x1a949918e871113231c73c463798a6322465d8bd10766117c4448d73184a29b41ea926b0e7244c2219c90f0e7e320c5e080d10e7e310c1d981db0d0e2d2c57f87450c6e315c35293231cfe3c0c87284350866191452b8d7312e229b4bf692ec8c6f49ac5378a512181087612e81370e5e004c49c894d121e490c375826307d25f443548def1f961f5c5598637043a1cfc925421d98a632ec633833b1ec61a0c3038d7f043a498e42789349567243c5598cbb18ce383c5378ecea497231463f4ab3921e248e4628537994e317429b8c988a3b31847b18c9c84bb04dc3978013127255ea00ec41b082a070425b4013a48604dc39780ef0dd6004c28e949d06ce09741b39247293a2acc4918bf51886303c00e8bba924739e49588b652e8a248c00e8c889cf32fc45db9563184914760099243026e1cbc07786eb1cf2482492392630a3a0f5460f8c0f17e24acc5db451da4c604dc39792471cf2492cb5192090026490c07786eb1f324ae428e92bb183e24dc60752bb8e664aea92ccc61126e30fa28ec51d24b231845fb840117794ae6ac5851d24b2446228ecbc50a3a311a92cd2b924b230142a28bfaa57716541638ea2a4b3145495c92591886151462652b98a6e2f2a92cc0d103b649643215263826e1cbc9238e7924965a8c92180ef0dd631145fe8bc324c6295c50188f1083e39c2904d2471cf2490c09b872f01de1bac9048381059e49f41c090c114ae280c6e18ab4880343046b98a6d1cee1002959c9371ced4ac64639586a53b2fec6218c7b1cee2f027bec4a9094e020a73ccc6f1cf23df460988c718f24d9cb808909120e49e643f8d4a9efb0f5446e8f7d094a3e527bec345063a0e5c4418669010e1ec453d4e7998de3df4639982f1f39004e92181370e5e03bc375873b00262d1c5fc8b8b15f631046358c690e7a1cfc3a08c79120a2424b8096a3248e0d9c9b3885f08de31545df8c732aca31bc63887e324d629c453b8f2512e20e1421a900080271cec92181370e5e03bc3758013120a1654484830908de12a40418d132d46492c923927914ae35cc4e1897114da4a54aa282cf0002135a167c743176d0006a3b8e7925aa076c9358937000200d40d98c11099240043c197ed059e5fba935c93724d54a566028bb517fa38645fa926b17ed49e6bb2927924fb23246005279a4c643043a1c8c9178d004e92181370e5e03bc3a18c89192e302c9238bd108be35cc5368a5714065a8c63386eb17a249b4a4e8013184949b664b8c532b1632ec935c60706e91d0e09b872f248603bc37587430e7e1f9a931c6450c82034420397711785492eb5186812476203a3a1d6a317f6310c63d8c5712461a0c3a192a9220a60bc6418bc12e7e18da3a1cc7b0e8a1d0c62189231cfe3c0c1d0924b1906572c5e08dc321c9492e78196a318ae1a0c621892316962e3c57f860724960fa45e080d103b643941ba8773086a29dc28997e0a497315c3418c43124623747cc86a92bba2f0428a9478a48704dc6eb872ea4831ab4899865f223e038607080869a13349ca2b86610162369a242c4851a12021a3a4c4370e9128960378f83144a105a7dfcfbf1d2948f663c8c6b18d202fc8555231867a0f2c943808d038a096c99847cbaf4e0cf4a8a9287026202c4af291cd1fe2149c3e54ec59d8a3234131962911af1aa446b869b1e420cf49b292870f8a19a4b0d5229adca07a2762d79f0a9e098c02987fb13ce55fc622831b2412305c870833d07961f045e18ec5041a43f49b2520991923232901c68b259a190404f80cf01924b6a8c8c0c506de464432251fb85765b628f4c49f093a020a8edc9472789460ea53808d26c145c6316862b010e22dc582c52d160915e628f8578a2674fb4a5150d18f921f1c11a852f00e5431e07587250cbd424ea368ea68d0b1a14ad54f8f91763e3a34ac695179a31d43458c629ffb1cfc6354f3d98b21cfc63346379946322c39f8c7c8927124c20a46358c6e18d40434db5982a1bb460b408b83923cf2044c9511b69021e043808b0112020a7f3c6270cc5056e0ad86e69fcb086c1d18ed11ada431a7b7c84d1bae3302789cc750dee3212780c9451ab53bbe68b92e12fe13b9e9f0890c9db30f248534ea99d52368c3a9872502164a72763c7770d993a5e849879e9c03273c55b4d95809a42e40818ec7037a4dca6a5c7670eca020a677c41f134e2b049674b91900e4c0a5bcc80919952dc6ae7894326ae2c96041875726c50e3e91c946d0ea60e3c0348f452e4e504a1b8c805166214b44ab92690b061e648ba8665116e0dc2568c94311b12b363d588ef0f8e173c7004aa797ce0f5460e488d911a22442654a6794ce2a9a564c8c918912a9e034894f11e2107c55a8a011b0a03445534abb8d4259b255ace7126b2303a553d30d1edd29f64648c5c94cf253c35b80692cea043c1a883eb11b9296e4648c3292cf12b4041495f86a210841ab8ffd2e86544a458cc4317be419c63e489b906a20cc45885070c2e169a36dd75518e519ae7a289070bee24220b9c17303da067a2c4c3db1b0503be36d895f01dd0b6e04884b681df1b6c16d8d9d01de24e44a8866b067e11444b39795016e02c47a588bd0b1212dc0478fe51136207633c86a51d751626228866b1b3a253c49c894d01de0c842c486db12ce02dc05880172f2a207491686eb067e) (ReplayFast.packedGroup 6 0x23bc47887930cde06747f980730ae20b8c7b24b6597fa2fd45b28ed295a725145695391a82601bc0cb93b69beb0cf41cb8df5037248a29c7cbe710862f8a9c2cd8b08ba4f023abce332b9e1d5a513ca27177d2cd60ed83ab166941361a0904c88c7118c47847578eae020a7aad36726d238767aa8082871f24e455d86a124fe20141c74b81970238729c1c93922114dce4f38a3925614dc63508ad0a26b237c46d86a112c11e463548edf07c2201c19e8eb502062df426c8ed9250e08048709729010a1e44249867881cb039489a53638afa43ec33b867d011e503a996cd9d01de4cb47404f1180161f320d8c1b11829228e1b98f10827f04fc45197c6a69724e476f5349900e3a92996c90906124cb41e5866b11094cb61848f2111b64c34ba784af264b1f04799509791de425c478531f8f5e08da98cc3410686021a989d31908c24c4a98cc93d11e14c4e6c58ddca16342c447a4d9d9b3a23bc478800b033a1a3206fc0df010d1d663ab8758a5971fec965527f92863f843508753095a237493f838b246f348c33e52098ffe4042360d26b03b61b043c051cb8dd63a7a881c9511555372e62a8c6f118a31e449c8bbf188231ac6398dcb20e649aa6e5d565182629dc4b88dcb185648244774ded92261fec1de831b084e11dc6f68d7ca1af4c3477e504d867e0d0c9f384fb010d3e161f094809c571eac84743358326139c27682fb066938763d588f111de067403982e31c5646626cccd970f5604dca2185a711ea17c400990d69b2f1eac41b95d1163a510c00988f4970323bc69485cf02692cd691b926a952720441e595151c224d924f7c8051d851d663ac808291d31cbc2e88625012217acbdf48779f0a29ba1a6c34d010d21d61e994bc8f431ab469f474f901a1c2e1ea8dc481db60543d583510f8e14bc0768cc10dc61c648d08b3511e903b63d587c9041a60545f788d9121e1c2c61e863901da2f448268c530762366466140ed987a1eac3e4820d302a2fbc46c890f0e160edc66186eb0cbe03b40368a93016a22f20dbc95912ba32ec98a8c5281db1eac3e487c706a208dc0db80ed0dc51c2e3d58b811ef218a41a886e38f561f1c3e495d1163a187657c85f1106515a665182ed0c522e041ddc2bb0f561f1c2498af917590bb63d5915b1aae1f1c1a68527010d078e46f88dd101625820bac87510ee020a076c01b002e194c32c86eb0d7e04541dd817500e201b470e853301da328c4268cbb2d7a18740f1874f0f4105d632c86530d7e04541dd86eb02ea328c4268cbb2d7a0bb48a841758cb2194c35f811507761dac2e180170dd618e45d78b1f0a5e2a4c44081751b2e1c2c3a788552d7a32ea1ddc76b0b86239431c8baf163e32d4978884b1c3a1c2c0ba9132836f23a42e186eb11ca325c7db8705022a325c3298659018a23948e587b3036e27bc0c6819901ce1b9c8818bd106b2387c50d8117197e22f48ae81fd184a1f249c68ca3236a314c4268ce9197506de47291cb022a194c32c8351073e06dc371856901ce2f441dd88df197d15a608a80170ca619645498ca3109a32ec3af96bc836f23948e58115002e194c32c818d22962a4c651884d19765af48a881bf036e070c8da81490ad219f28e5c11525e227dc2978e1d110127be08a81f1002e194c32c80c5175e2c7c40f8a931946213442c8cbb1d0a5af44f794e9239630f40b38e50a3970d644fc8d552bda05343af86e2a20730f48fd89f680cf0ec403350658482092461283d702060e6445d91030a8e33526f8c33d07ae429c5be8df105e5399e4a7965c93471adc4b042db811e0b6a40ec6a5261a19e225bc33f0835124e45b8491906617c441b401d803a0cfc04882b91e9610542508309171a12441be8379287e456c45e849304721ec434d807120ca04dc2d3449381220cfc8ad88bd0cf608e43d893a700e2169c8324491867e3d2c05997950c4e1a6c810915b1ccd007619f801d06ee0de45078415083607042498082803b124419f83cb003a283c15d837d261a22f43d880872bca02cc20b84b70106072440e808a896f023c25b876526ce235433c401d882a106c00e81c1171a020c3b2887d26ce235433c867d116e17b441c449381660634bca816d0c4e1a6c3ad952927e9124619f89a3088a0f6c5078379082a124c20d848f0922020c059818d2f2a2e340b686270d36472c33d530d8c6618c404352fb9eb2203a97bc43726314bb61e689f4a5b722dc96cca9506de197c2e78660a583128496052d781ce067432f52d386361fbc1374dcda88625346e6504d98f21ad41f388de9527197488f852f152520ae375882b20994b0e1f38d82a577222c3b58c532b164b2a959c08f012212d2958c31b0ff60f02957c6ed1911490e62e88c518cd43964a1894f22b142de4268c7c9cff29bc5368a511b923cec9a492ce9cf30d349924889a16e320a219cc61230e319210ed0b718f9004e09b872f01de004c49c93b5026e1cbc0098939043a5e7a12ec73900a1087612e81370e5e004c49c894d121e490c07786eb043a18dc219929d1112313473b8bca911304dc375872f01de490c009894d04ba087449c8637086623b44878ab321822eec73c8bbd26be3b3c95c864114da201c28589d50f8e1f3c364888911721eac3d78231029a4abc20b4e798d4a4c8c4444ab3921e35cc5368ecf2262))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5c4038abb1f420a0c3d6828700025f1c6a687c70a4a13ec6cb42878c62006c00c87390d4a151c1ea86770cf6071c7d4400185061eb414b8131026e440c4038fa115765f1c14e80011b962314c17893918f106ce0ed89370c0e49ac3b98a6f14e226f47e98551025100064038fa1052e2aec4079103026e0a0c3d697c700020a1c2ba81b317822c84c1782ce8aeb2fec376930e850f000414b880715763e8414187ad2f8e203c5e18bfd036703441434001900e2aec7d0910305061eb4be38a57140600045e18c4517fa0ecc8488ed117f900066b98a6d14ae270c5298f25100e3e8414b8abb101e440c098813705061eb4be38575053a00046418aff16962e3c6218bc118ae2fec49b886125aa076c30387e324d64b243c0883f1fa61c042f081b31a6900066b98a6d05061eb44038fa12f8e0a5c098813722062aec376929500022eec5e58bbd059e24dc767982f0e7e18da000d10302620a0c3d688071f425f1c6b98a6d15761bb494a8a5712e2270c14b880f026e2accc1794772a8a49ac49b840122325f6c000429d98922f1c63f8ca718de323462e87310dda3732141c29d0506201ca68893911b609ec3e487af04c25d24bd9429d853a0a0c14b8131026e440c4038fa1157660bc1ea8f8d04aa243c49c87390d024c3404383491106355c2378863118a39046448bd118ce1bb49368a6f14a2117c3228c0b154b03145344863989231745e38c7f194e31bc6528cad0c0e076c39f86ed10c61e0c55288fa91471cfc0ed932e853b201c55d8c8d053a60bc49c958c853b201c55d84d68507440c4038abb053a0a0c26b429d9f4204c41ea873900a20a74a5382fb229a4af40434283852e04c409b9103100e3e8412e8d01129a228c60f8c0f182a2edc5f88c110506117c6e6c55b24d535be4038e209147201c7d0910304ba2a244518d01052e04c409b8abb159249f43a181db01a235bc6418c2d126e38e26b7c1db08be295c46489712a8a52447458c329513524c5448bf484bb201c7d08ba107be0972680c8071f420a5c8818131157625346e548a3852e201c55d801311461ebc04388ef1272534408497de96430a5c09b86ed0e6223145904ab39272243c09886ed16421cfc73b8ab318992c8614b81310c6f24e431b494dad4624e49e54575826232bc6258fed191e2f246408c030aea1a1c376845f1cee35cc39f8a6d196a1e0c49c96a3213d228e4038e791ef2021a3cbcbc91902117c6014731978e31fc646845f18010d9e6168c2b1772117c5f941d198921a6c1b3893912123a043988a3713ca26ec3508c450d522eec3528c3f18821a040988c4d03a24c9cbe98b81100e59820e8c7e300b6310c5fa845f14ae280c068860717062cfc57985d328ee60bc2ca8bd9184e011486983b71c8610a42af85131d1a074474287d313320c4413a4731826231343508c450d522eec3528c3f0d0231045c18b3f15e635cc4ea81371892310c22f86ed17ea19147b180ef019e311c613850f12720d9c6ce873b0ece1d9462586c70d92020c0a882e7108208221b3c1310d5224e49a4932c850f42bc32342098b1e5102098c3671a024e944a69105248604c4104880d18de202c9d2894d06ce353c4628b2082634e941b383d1129a353c9d18209101a0a1c71893ad08b623dc4b487970e624cac6a093eb0262228a1b3d3a5248625341b38d6f1c5a1a6c7cb8e409adf25349d2910506ce490c104880b101a0a1c6e68d6f18de2f1c6248c332c7a3004656869b1c3e386c50d8e571ce6042481f8c8c9adf37344a693a5220a0d9c9218209101620343eb82871f2a1a6c70d850b25be35bca03540f97721a446175407918a2fba6b7cd6f04364ee26b7c8c518a6302c6b78c3ca7ff26f40934dcd929a4e94882836724860824405880d050e50e46e694f718f14ff65e28bb31776419c5da53d5a99e32b29e4c8c518494eb64a69460a4870d9c92194d09c132ecc28a8e08a70b32649d68c5c8f2f1e5c9c25243a486253447888ef27921c9c67553c9850e0824405894d220a0d9c406863924860f4472788a32d8103fe04180ff093241d2921c36724854e9e4788f5d212d2b866008c9918922f945708c32a4870824405924327464e9c9e2cc7f276f231464453a78c724e9c9db851501de082440687d7050e25349e294d1079638b419e93651c9e1a04350820d293e07e46a09331021612d46bf87bd0dda29fc7b08bc317c228f42fd90d2a78b4e9c4a68edea7831ae46c453b7850e4df29d3c6390412202c4068287129a53448828d1b280a2534a689105041220349d393ad98022f940068bc6a74f0a1c104880b101a18e44a694d1220a231468d4ffd9ffa31a2398c07100da1cc49ea48a39c620cf44518d3aa74b0d9ca6853a3929a4e5e74e8136a72b2fc45ea8c13176e00346084ed39da630526e6c94d1b9a23c28ebcc151fcb232463f4ed398fa315c5ef8bfb17823f946344b21850e1a841b38b208187030c043459f981a167c6154e5f920e072448247939cee2f1a337cbbb17b2003461f4571a3ae302a26dc3df06f108264a688ef11e2067446c84db00e633ac17088b50f263fcc358909700b6082226dc94d11b60674038866f0e4e1cac2e684db1cbe004c44b8464850f25343ff857111b623bc478819d05c2136c03985cf0b9a3d941438e5e8ae31ffc4a688b511b2) (ReplayFast.packedGroup 6 0x199c40b81d12c5224dcb9d410d866e189c00a862f02620a74986863303661b941a991f926ce1d9448284a9021a17d433e838d0002074446481b1183d0e36464882c86a7189c00a862f066e06cc37293a6866f4c343178627002a06cc372838d0e021b848fc87db0d021c7440688db073e0d4c19b8551178e31fc6378c01251230ca1a9c25f1a020d4c5708caa9a035ba463b4ae1a4ce0d4eb75892f06a62b8463d471d8fb61a041f588db0ffe3b4ca4d88450aa25ba4b75871d06a6405c4978ae1a5122ff2422cc6f15c231723edc8d9254e2372380c76527850e36317862715b200540d986e529fe1c042528f5502ca1e5c52889fd071a2aca3cbd4ff14de2af4b1187148e0353fc313862f0fb51b9648789391282250c47f890115b21b945378abd0e2a588c9e987968dcb250c4a0829d12722b6447f890f08de29444228701094a05945789623158625c468086e51855340640786450c8203442858a272d122f120b2cad917f62fe494a8c0902ca2c8677192ce8e03294456c870095e32f3c64a90c118ed2116528894312820a7449c8ad91f621c044a1893915b2294455984a510892ace6208c4521822eea431c7d70fc63f449c48e2118b521164a089fd12720e360d084211f9239c481e8bce83670054313862f071a06cc3b28909121e24e44a089430fb72b643cb8a510c6e5d923cbcad914de2af494a87151e5e51da38accb918a22f3c64a926b18c918de464829c8aeb18dc647455195b215420d9c38d002a189c31786330c624c3445d88b70a9a1e5c484890d121e24e44a0894315b20a740d9867d021a2e34ba78e510aa30cdcb118abd14a21c0219bcc51179e308c6048c9518ee1c5461d425f98822eec5fa94bb188506ce4a189411272243c028868111aa23440d9888504be460cad88201053e0cdc41b80710b4d097e56c825f0aa231046228bbb17ea2f6438e83b70f9208348644551b0560a7456c90170aea21143ed820d04161f2415d8550908b30145e98bb517fa418c5fb47db886e3cbc55e8a5113fa2e74bb241b391a223544a1893915b22504028808d10fe4d84c1581b318a2405c2ba41b3b0562344340829d15b2243c7b896290fb644c481e80d128ee0eccb6581b31d4d1f6e6398c4117ba2efc62a8d9f20c51e5e1c68015261a22ec45b86670ece020cbc98797120e236446e9049051a0faa3cbc7530c4e005431787670e76243c49c88fd15b21a343ed8f711fde243c3cb8c451786305c21b80d11f3d1f6e65c8bcf181232542008c768f2f243c81e8e7728ed1a369869451287d0e363198631071a1d9c3b286712bed0e3600a86270c5e22ec45b8909121a243c49c894112862b641c6839d072a391c07b839f11a60f54c1585750d1a1c9e43e887f010515d665c8c51179e302464a8c772936319434380d103650e3648489410c4e00543178943053a24e456c890f121a4c3445d82550aea21f42fa838d072e03dc3468cb918a22f3c6048c9518ee2fb463286870766418a346cf710e4e3104635935f0d191c9e407952d0d1b3cbc55e89bd2a0220f4bae438d91aa0e3433e45758c6222ec2a6914702164cfc33e45519da6588c55e8ac114a227f44bd97651eae4a54544935f06ce3f3c94493fc802b16642a889450c4e18bc98688bb116e15d400a86670ece1d9446c8f5301061f5c1cf83e5093a241c824820d0d1a2f0463f8c6918ae2fec60a954917bd1a3671d8eb70dda1a34398870191925d92346ca5714063b4416740158c4e16642ba935f0aa2251431788b7120a242424f849d010621e49b38015183e306c6098c15183a2edc5f88c110c0e20f43f180d108be308c5298a571476280c3ba800117aa0edc86990cd06b500564a28ac70c4e16642ba935f0c5e23245e38c7f18de30043988c33074a4a2452b8015195518de3cb8c708b332514319930d2b9e484c3508753289e4d0c91b4575991a58a42a8c9451a9e199cb4943c1a55e31e21b1c8b7261a189c1e0863106c6253cbd888f10e4e362c171919887833c8411688d31e210d8e313862f0c6222dc3eb813500020f0447788dd0dd639541cf87cd041a0d8c1e885511d6e15d43a190f88aeb432471d4551978631ac62c8bfd17c2505c6f143638fae04c414e958b06c632445e18c4518d631645fe8be1101e03446be850f8c8a36144f5436382624d7c1ec828306c631346208bf51886314c39f84008783189c31788b70fae04d40008131121e254414e834326be0f64141850f06c70d8c1e043d9a23231521e0c131190631cc65d8c0507b243ca1b1d3d1280e181c18d92cb1532279c51c83c08687189c317958d05390a0e4628bd0826b000409887ab05060d8c09b8343170224e44a888d1129e1544292930d0c6218cc09a953721aa2c7424988330b4e221c03785c9011a0c240b68e512a3504d6318930d026a2eb45068e55108915463d58b95026a481441845258cee19ec0e3902b20861da21a1c36305061eac0988d9d1272234c46887db1e424c346ab8f330cee19ec1a190ee86c704c434d86271cde355c49c836324a2386c72d80ef0d190d8e3d585271cae02ec5788347040e043441b8833011a5bb2141c0011576353414185250d36189c46f8d5706c607f42cc8d5923421b8a292c7ab0f8e3534b30953701de45ba141c7ab0f8e3534293852509f659840778d968003)) (q (ReplayFast.packedGroup 6 0x53e463c8c8917a2117c52b8a0301a22fbc1db8ebe815f044c3e440ad802a189c0048c79261a18bc48e83d919122f4422f8d7314da319c65d860707824d7c00f87790f061cf43a080ad015e32b2089c20d144902be0eb8c7908be294c51d8f2514ae319c65d8607175e2dac58f81f110c64b24168817717de35bc651833b1ede213c9c58d050ac230f429e8cf302261ddc0574177862216fc86940ad802a00245e8862f0c4e0f049af8c79261a24741ec8c8908be35cc5368c671976181c3c181d70ef21d0439e8baf16d62c7c65693d110d233844cc8d05194604d44c7968c8013189c7cb80090c5e492a004d30d0c5e189c00a891d07b24d7c12981f1116e1bb439f854510d60024a7c891f026a31845898b5f17462f2c5f48caf01a2117c1db8045149a295c4e789c314061b1c3648e43024a16442c58177015a25cc8908cf513960692004c73f0dda4d7c0f88a2715222cac5b78adf17962ecc767860714de29b45388a5113aa3c94757864122361b1c2868513001233cc52183431d092a4639f86ed08be35cc5368ecf225d289e376873f10d64d7c5de8bdb08be0edc6b98a6d0ef22314864909b212121ae39b8a571ae6280c5368fff123e3b3c5ac8bbd1cd62f6a2a2d30d1ade151448f912e8a8b1cfc376892287b34d7c0f88b7716662b9c6028bb517f62fe45fb8c0b0c0e1bb439f891f218615145378a6d14e22ffc52889d51e4a190432286c70a1a144c06780c9001233cc5218e85068635bc5e943438ff62104168886b0b25007e48e8253002a189c98681f10c5e22dc00f8bf5180a2ed45fd8bfd17f22fdc6058a270c0e1a1c3768a9124d60004537937317a5007e48e8253002a562c313862f06860f6400f8ab3918a0a7200fcc7919122f441e0801f24d92a46376873f2571297e39f85448687094c48e8015068527269c09306923b094c00a8627261a07c431788bb116e04c456c891d2c7e289c4e48c45178631ac63d8c951e5e03444079304939307c40988a272c7e2b649af89c918822efc63c8ffd1df231da4e4c1f10262289cb1f8ad924de27246288bcf1fea39da4e4c1f10262289c4e4873f18864ab45e049c9826258fc1ec935f03e2289c56c929d14be2acc39b845f22361904757864b1e5e1ffc71087c91656143455b8ac106a608344b789cf12f6330c4e486c90efa074c0aa4a5f826258fc56c8a4d14a2273c55e86c70d92588c4758585029a107c5d6841b26ee07ec8474a27ac7e2b645bb8b3315ce2fd45da8bfb17fa2fe45fb8c0b18121a1c39f8b6514de29b45288dc9240610e4475491d802a247489694d0944b325c63c8c8901462f4248ecd8704a6005431396c091e72f840068c8a8e9338043644737a6be43043208a271789094e350825323ea1d222a8cc8318c22f2c6028c370d164a221b1c41d28521052129c6a1002a189c31786330c624c3439b86710eaa1d441298efb1576237c8e38363123a0e321b1c3d50e91094e39b87510eaa020c338930d11760d8c1298eab0e910d8e39b87510eaa19c435080150c4e18cc318930d06c61ffc4ac8d1b0fb657dcb3f855086c71cdc3a887550d42005440b8363002a471c04186710c4e18bc3198631261a22ec45b8817071a23cc48ec3eb2cfe57da479d1c7071a0ad448e820b11e650ac7dd491dab620e64a6848f39f0646623a4c01529a11cde00a819729a117ae0d98b190bd63a5a38ec1b30376504a155ca1b22f5065e35080510c4e18bc98688bb116e065c4ac894f0e3a0f5412a8f8d164e082c7c589df041a5504068873718ca3ce43458d8105551cde4ef8f8b2a8203449d084330e920ecc34583551402361432392cd0a2a31f238ec62f002a243c313838d0e6e2f2c5e7883d0e3a2f2239bc62f002a243c1a98627071a1cdc8ac479fa22e1be468189ba8e3b18bc3198631261a22ec45b871c8e6f18bc98686270c6618c445d88b70e6e31cc41e871d18e11cde7b6862f261a4ed43198631117622dc37286f7190620f4640871d85762eb44198493172a169c4438309144a19f2372c0d11e5e2af452889fd0c8a192497b868b0a1608343e68432871b0d4c8ac957b0432079c1c68903157a27f49da860f886e39c21a9c23f1776297c5da423f847e0edc1d98bd8847f2fd41de8bd283cf0a0c5e341978d4218c446e83d5021a0d4c33e810b032e06cc09880150c4e1a8446e83d511b218c4086867d02160d4c0cb81b30ffe346c317930d116e079c036823f26661546462884483cf079c48e87a70c361cda0d9d4132722079a0cbc6a111ba0e7c46c80150c4e18bc31888bb116e065c3cf87a30c2e179430785eb2d3e401440b853111e6105c8ac81b32af60e3637b93b719bd065e35088dd073e236400a86270c5e18c445d88b71caa065c0f387a70c2e173440b83630e6d065e3758729032e06440ce87a71632105c30b85e50366205a10ccc41177630fc345825e836720c48ac87cd041a471c0d08cc31ee104362a685e7011e42b200ac6270c5e18c4986801503661b9408686a10ea60864482838d0dc217d41a9438d8ea650449cc8f45152104363178627002a06cc3728337021a12949d343538cfa0e2c46e41d1926e320c5e58c372eae06c622f8d791ce1043631380150c5e0cdc0d986e5021a4e9c00988ee821b005419b8131021a189c317829d03661b941f588dd11b6) (ReplayFast.packedGroup 6 0x3ea6b8e8c769f3f25149ab8905121221f424f80109f2b325462881db179d3de64a28d4e9edf2af44f38ec09edb039c35a8142964b4da42568b249e231c949204f0b88e252aa783d01717762f641d78c0e9dff32e46488c3717963134af594ab19053be64a18ebf0952129c5924ed3845a082a75fc9431212241c43f87589d6f31dc6348c2b177e3104a558c6a9d572f0c39f8bc09d2f06dc5e84cdf99be31ba703c4ed1c0e139a73cd1a9192d39ce37f90c09c9f503c61440ed81da302a1a6c34b0699382e34f8e0a9c6322e41cc8205250d381e17d94949b4f1aa46d38ca711922d1460f89392101369e6538da711924c8460f4da7994e369cb9d4de39e2a4c326d3cb4507ae2b6c5a28d81189a1f5c6d38137190631cc65c86f71672318464894ff0d0637447c68c9d0a3a14545288d7f157a08349678f2f083e25a46024dd182060f5c0298e4f21c252a238dc0e70e36197a6d3cda72a89052e029862702963b7a6d3cdd121060f5c35a8b390c4e040c85c8cd51b4e396c2f9854d168a3d4c3dc923300a63ad26e8cb391b97040c72b4da78c4e155c85c45258e6a172441896770a49365eace943280630e8c3ef80309b030f9c7a9499b82a2266a6bcc05b1286320c3788c909a4b0ea46924ced8d921b1c0bc84f319d935a6313810307ae0d1466a8d6909a237ba6b4c3970292051cb9480e703d5356635a88dc9a4b086c680479b927223620a5c3e10d524afc0a5879b1dfd34266e883569a071bac8944d019e0e3cba59ccb39168b44bc65d4b39822e32dc65388c9183e1a949918b4516723014abf8dfd1c5a0f2c40289391286393c75390032a5218c46809619094a2a4a680ca0f2b6233d641988ff26612d1608b8cb7194e1a944648c1f0c4e2d144a1875326e259747168d08968b329c3138117196e232460f86a526462fa402d8c8319222d146db908312ae38b46a78d09193a301462687650ece086c04184ab26d22d9465c80b92e2a30dc8a39067257a27fc6d38d07199b142c5314b658de22b5a5a2cc91194e189c08b8cb71192307c352932317d2016c6418939128a32e462686f116ca201464e8ad7180a54a46b44ad7886e345c56b8b4496cb324402d8c83022e32dc49c8cb90de22514626890f194e189c4648c1f0d4a4c8c5f48dfd11be30141cf83d7086e345c73d8abd158603144fe89710cc22d1429682929673045c65b8c73167224e44a2894319723c2c6268c91086e345c9568abd179627f408b8cb7194e2324be88c1f17d24d745a28c9c9673016c6418117196e1a9465388c911b22374b518c1f100a0e7c5f49105193a2f2c10d80a3192249fc7aa8ea6944f0a5c51341819a4a32ea058c8df0642016c3ff953f026e18a446f81150cba1bac330832100b623748b187ff12c22cc47e580531672243c5ac8b65016203ec39d8e1b1d6a07340c0957922b10606560897b0efe231484d40b18c52123c4fa80b103012d9646f87ff2ffd2d6602d94d0967304dc31488df022a1974a19832100b6237459c87ff12c2115cb924b39a2c604da440c6292866197432f89f70a522202570c0e924b52b7e35881e295231a6c76e4a8980b6243ca7c91c70d5a5cbc1f2811511c1289e34d8db711be0f944b0498f97860e9460b4973847a01c47f9491d95122edc5f883b3181d21ae1908ea690c7234450a47618e764cf2190c321026d1a4e639891f18d516fe1ef8ccc86430c8438c925085c70664171837308c90c8619087192c563d7a190c7190c52016c2df8cb506421ad432e886b16710c8619086928b7f0c842df86938d361a4a2dfc5bf0262016c65d87190c521ad432e91a101ba1d8404384ff10c51d863b095448d271c64314869290c729ecaaa45bf8d361c64314805b0cba16fc431486b87ae4e7a431c83b26f916fe29794448a8b12a404143ff88363d2c15f43d9a87623ba05cc345094a165448385f72e9e2214a0c83031732107422a80b902d90d0e49b8c5f25962f9a188c21b0d063da2168d4d5118e1fda089c2bb0925005600f8009002a4854a684015802a232408942538ffe3d1a089c113003e0024354810f04a6303c6088bf1183e4dec5ea8c170c4e304c3178c1518461bdc77d89590fae1ffc46e8b4d0a2a086c9158abd19fe30942c387531b55007e004930d11760f5c00f853500a5094e0988c911cce307a089c0091116044c1688053003e305c5ea831104a65342188cc0f17e20ec43178c150c4e304c61186f70e9a11bca6889431fc10b46354930d117648ec6b783e90a6a305c4a787f68227232400ac0090d524c3400a937b247635bc64c8c8d194e21348724015991a00540898253957604c41c7881682270024029801f27a90056646801518022f940048053003e306c0048053003e044c65388c70746189c3178c6f189232ac66f8cad0e9a1d4c4a181a588de2422089c6271df61f5c3ff8c6f189231746558c99183610dc28a821b2dad02b63a98904803f1aa4313863307ae381a00ac00921da2574646400984a60024646825300120054ac64009803e247412980150c4e4c340f8862f116e0f640048c7919122f446338b1f16d62ebc65d845f149a294c6aa8a3b015a243ca7c8cad022635bc651883b271621444278cb51ede14f44789097187a107c694877707fe20da089d30d0c4e247400a80090c5e094c1ec80ad121e))) (q (q (ReplayFast.packedGroup 6 0x30ac61890f31e461a043458bb9026230ec4a08f4711ba20341cf83e117ae2fccafe8ec89e4704dc6168c2b026230ec37b8941185214543208843149a30d44e78dab10e61cec48386c70b0a0eb479150f3826230ec61888431f3e30d2847d08f187535163ff8d44a19b30cc462921518793dceae897f8945b1ad446f46d78dae1e3449c92468daf30ec9c988071f41182e09b8c3309764a5c49c982f17020e3c9d345dd92724e9a1c7c1070bba0e3c61845dd8262542a258d30d16fa418c12b8f72887f24e4bde41838c7204dc616876b026230ec2a78c2f0de2222c5778b7f087e30cc0c18a4d1ae629444e78a6d157a05fc363877911d616dc2ea82d70dad10fe4878f58830704c461d8c2f0de21904405854f111617740c18ab71582273c4bd86c70ef216e427985d50a3228b43054183986230ec61786f10c82142c966854f06a22bbc5bf8b3b11d60b5c0c185c100be10fc3e38a3109761ebc3d68519298a029c00384b122fe33b22eec131187630bc3788641259a18e45778b7f219a41c42888c2713e6210c05088591d0a2714520807d13aa29b4258970d252d01f636486c70bba055403e859293e730ac37b888b157a2adc5608a51139e25ec96686410a2a145c61490ef0d921b1c0558179281a30bc148877902aa175430589f3139543be877940d185d43be39f8c3d21cb25047ac50cd985604dc61686f7219a2af452886410a2a51cc61450cd89761bdc1a88aef16fe23ac4218857186a10fc0c1817b0c8a29344e786c90e7636ac61e873f222a30ba791c7650ece4f92328c651045a05b23a2c7451e4536561e986a71b290d6e065835aa19324f4592936921371d644844f4989763d249ec8921211f04c461b46218c42179c3a88f1aa0c71a8c85c50439272241a811c16d11793ba67748644a03701143488abd158229444de89e712f64b343208ab1018a0324286837b214a4c027f8cc950c0e32e27e9d09b191905de345817699db008c6764385926e0e12788c9372fd10596a7f81648973247425c40b980b602e23cfc0cf0f3d00f602d803c92bf12ec4af4d2b9a5630ca0a0d82b02812cd649b8b3486c724dc1b14ed9aaca5782769c915203538f602d967a9c73038cadc4d8d82da49026bec63925f51d361d8874c9a770e8471c45d78386175a66dd0431de92d763188fd295db05b47884ae990d60c921c7c131071d2b6e1d992f6876b18c41da4535868e14d2441c1632b1d1e9649b92ca8f474c34adf471b86823b4a34ac6290e3516fe1a085be8ce74c34b2d462d868a4b021a4c33d1db105c6315911e82db18ac0b840e3868e05b2043c0e3010d05760ae808682c7058c04341098212021a06ec0dd010d036e06d808682d305a404340b5816a021a05dc0bb010d02de05b808682e318b404340b38166021a0b6c349010d02f605e8086814f029c0434019803205b200bc01702e106c600b816c82832f945e38c5d194e35f46244085867a03c40a087670eca02143394141867a03c40a081b10ce70e5c4418ff11e6518ce34a8adb101d09ce1de827288cf0ef49224363877a418a0d8c4ad010905060a08f21067a02440d8854921fe0d8c69d41b181220504790833d036247341b1c23304b50b1e5df8bc1259e2f3a105cbdf0dee2f720d8c14100a202440478f21067a03c41cb8cdb0cf219fc25285e7250e08cc5348377279e06c47cc97fb11a238f20d8c33d04660ddc20f8a69018a1a0402d86bd262652fc8d987a5121e045c6428c75197a05ce98292ce82830cf40788ed902062df425684ab2522408c12d8aed010d03c645b88bb0c4e18cc986863104160e641cb86ab04aa56c424d84a50dc20b1c0788f8f15d25e9c079805302822b6c8704141a21a363468994be81e71524353867c81e34c3445d820b07320e5c37080f1095a18cc252849b04aa189c18e80f3036207ac0b98141028a1a9c02941b18c6618c4ad8930d116e476c705867282e7016c08b8c8518ea301c6278c3919262f3421081b081e322ec1058397095a18cc02d84a507324c3435582c70dc2126c23786312b62189c45b806f08ce0ddc18e910d1c16152433e86a701e205cc3978d13022e31d460383631871119e45d820b07324c3435582c7072e1b84252849b08de18cc31895b10c4e22dc0cc837b08ce344c08b831d18ea301c61c83630ce736343e44363989e382c2a48c93118219f488586a717990c76804801e8417045c334930d0c4e040c79090c90ce619c408580f70c6218cc45d88b7179a31d4603836301a230e418e86950d0a4bf462783b308420d644fc8d550f4611bc1c986e107f6184c150820b044e013c2c087c50af51e8ea11890d28da423ca7e431d81a2016c64287a3189e25f424d8cbd063a485c1db8bea86c7016c1c084a516ba0d8a3d1c3b301a2016c642842125120d6465e8a011b0a385c22f86450246324c37581cd127a1e8a864cb2d003d431695984b506121a32857c67d0cf61d9c3b2868ca11f21fc43e950ea10308b498642918dda0a423abc94b26d21d5a82fcc89184a31e462986f707423402755ceab17a1410e4878aab29fd40fe1a68d568ad315a407650059b4e2f2a755cbbd17863aac86250039a222af27fec80523753fd660d8be51892497c619480fa6be203c6354fd3a0be19da7e8cd4b2fc600427cfc94526ae3e7c9b387670021) (ReplayFast.packedGroup 6 0x6fc00c49e990ce223cb5091a692a7254c4f441078016041a351c6a319a92cee8f48d4b12112bbe0688d7a95db03444e446d78d5a371a305c0c51a120e3e1068e2e86cf1f248688235045a2bb20c1d025010d018e2e58620801f07e411b400b801e002c6158137185a018c40281830dee1bb461d8093185d060e03186a500160e3c36b8c2f026e060c5378a5106ce30cc0078063100a37f490c41839866002c09b8c2d0306182c36b8c2f18560e3c5dc8687184e076c71a88c5187a003c031880515de2cec352877d0f06237c46c8741073e24e461d8bd714ae29444b88abd2c4602849678dfd08725fd46064bd7801604dc36b8c2f0c16309c71a838f1772076c61586870f0617ec0078063100a0d9c320850b20d11b5e0078063100a30cc35b8ad1252d182e6198da5001e4024031438f80c6003c9ae927a8307003c0318c37030606869ae970d29a1060e0058137185a30ac0988c3b0dee003c03190ef177206846178687071e44b46138e351cee060c5f9438f801e018c40286a51e8e3c8a0d0d40d00c7003c61a8c2724f606844878f491c6a30f46178c31071e018c3ff9370834349ec61a8c27001604dc6168c2b001e068437b86ed187630bc305894f0a1f0f2c80341a19a7e30dc93d8c35184e30a40058137001e30cc0d08c2f0a1e1b5c552c6a91ba1143e6158683177249ac1b18a6f17ae29441b38aa50c89068693d800b026e30b461581a1079634bc287841f259e4bd461d450fa4f6068419e83cb1a7e30dc61a8c271852002c615800f12d20de4945820d045a03145eb92870a1e040c5dc450f8d16143c98a4d2fa4f60f2c69f8c37186a309c614800b001e2af44f3960f187a250c697934917724d945eb820d2629068693d8c35184e002c615800f18662fcc3058c3b1e5e2af44fe860f17720684b2e4d3f801e1ffc69f8efb185d34fe00787ff24f630cc69f8ea9202134fe614800b18561a0c3b58137185a04c461d800f0ffe49ec61a8c2717e627240689833177130d60078c33186a30dc89692189a5b0f9c6964c35986630a461a8c2f12ba1a846a79218986b30cc4628c3d1f3e30d469f8da587a2486269fcc33001630ac41e8c3b026e30b44628c3d128a003c8668bb90d061bb45c88bd7008a24cc5f98367076e034452b8ee9138607344648125181a03dc24d8da523ce5ae2005cc3324f6002c34d8f79252d1e364028cca8343250c94b400b801606844a1878c8343003c93d800b0d5a05acb078c3d28aa0684618cb251d7d05ae3ff8d3e8017309c93d800f02d6002c3ff869b1bf9002e93d83cb001e002c314948b0d3602c2005cc37185e41c40058c3b1862014c6148bd7186630b437890191772393c1b1400ba4f6003c328960f187a24e4808800b2c3505ae6188c2720e2014c93d8bd7001e2fcc1d890f9186e0c6c313869b0f1a016c616816b187624e484183cf1c36149c879416b984e30bc71a95fd1aca2b0c4b8816b099643fe0e68eb4a1f31a6c00787ff18663d1c94b50f38212395a847c10915b941c693d8c31001e30cc9ae86b10a5a20140278dfd0b0615fc2f3862328ca4a5a311c52d0c46332c3e78071263d33f62c1857f0bce188c67e8cca9e4740dc61e48e38d6a238a754c941252d30c66199219001e185e34d8f8c887f366c53497a701831eb4043400f9862003c3c680c124f616a461b843f07aa37022d4c941255103063c680c1185e003c4a187531b46119e908946e8183185c5eb878d00b630b40078c3108ce309c0608131128230ec37885a90d6a420c6c48c0d1a4a2fca2d4c78d00b630b4060813118761bc400794651852119c613876b0c2e2f5c5dc8e4f077a076c02286270d3616a439d877d14de26f4093812901ee0314437ce570cc116a66d58d2710de03dc9ff8abc81831e3400780c1102e55646db40c188ce309c6198c3117ae1f7c00786b11d522ee479188dd210636241cf8c0d17e64e742d493db13ca23c470f80c09e4730dc618843f0f193aa661b8c310f1a10fc233800f186e1e348c08f55186e1ac446e810f18620faca3097bc88cf1e340078ea918521ac423393e918753aa6007878d21e625142a78a5b902e36da30bc00f0d36243c3c68a5b181a3de46138e35185e185c03190c9071d185e6178e2d001e420c3c68f7928ca189c3a98e1b1d5219dc30b8dbe9c6b24bc49b908e93e7142c70d459f87aa4742014c69b26f63b746c3880d123a3bec71a400f98664a5c2cf80291876003c352846799d24e4a007c0291876167c007931112824e4a007c0291876167c2338c2f1286003c9c944678052167c6188c3308ce309c61d892f0ed604dc6168c2b0dee588c9ed89412e1a35f44f9446787964862014cc31026230dcb7980291f3e119a2eec6bb2585119e09b8c331e461772014cc2b026e30b46198c310b3e3c8c61786ed026230dc3ec893915de2dfc59d89332f7237fc6138bd7177224dc0ed83bd06361a1c87c8a5113ce41c43228641019e0324288802908ce21441219248a1f3287453784c92fb61df2791c38f219248622cfcc2b186230a47918c3721f24e4c61d893921fe41cc5dc893918561454320883b14ae35cc4788c35140629b420f859f185e49ac7cf8c268b3f4324455859ea1ff1aa479192150dae205c9b88dd124f543e661486810d061a2c6178bb926e2250c90e4f239852)) (q (ReplayFast.packedGroup 6 0x40c2b5c13329a1134e7028678836704cc0cbd65d29a104ce3b589430d4215ac0b58ad111ba20140cb93c1002a368409987530cee3ca4a094197832e1d4c5b889430d4215ac46e816b120a242499384d31631065e2b586a115a220144a1816b032e3be475f8c310f563d149b687590e39065e2b586a115a220144a1816b0ea61b840cb8dc72e9e17aa0cbc7530ad61a845688805128623740b583cb032e108c9d781b30bce42b2370c6a1128635eca08422390d2088a2ccc30929d515ae6e886a112861d4c46e88a10ad6023c2a486131c162c6433b81330b3242b22b5c8a10ea64dc44a187a71b422074484859923f21b842b547a7a6e2250c3508dd10f4e38d4041830910fe424a71ad74f038a3afa450c9430d4237449b887a711ba1d4c3b5881707be00546d09211275d1e9e3a9887b10f2228404187a703763f826e8c9430159371e4858f450e3936964648c1488b3116472f97150105367641d8c809af7250c2528fe09adb1bdc4968de4970336745c04d3fadf62ed41d78bf09a332f4c5ef8bdd25122eca616cc5717ee31549448bbc958b32046388bc918062f9c1db9288916b2f040688c688dbb21e42a2c54512111966472865911ca045c9e39015128201847ac944a8c370f7457045798a8e15e229cc7510bbd108e3aa914280c3239403094c884fb173c9684193a5c623aa086c941251a1c047e84061aa2e2394211854f00c234fc0c9801f021a42e49038cd4821b30b4030854f0326545c80a88e529ba09f468c8959065e14e4086875322910cbe037861b0b9e487a086d46f09f2043213ec0611a7e1b7447288b51e8230b4abb9015125e1bc40ed8691065e345c0058ac112f61df439d873f25e25c5c7a3406191ca22d47a0854f185a55dca8b8ac5202a1a0434d86a90d4209f4a6e8d19270224bc0ed8aed0dba0cf41e58e7f0efa5b0c39d873f0e7a4bc44a097fb20224e3c030830b2e2e406c8bc41938a9e30b480a8d3f003e35b49bd90b907ae040c0298149028e06f40c981eb12b223726b6cd3f0dba239445a8f410a9e30b4abb901529ba386c1d9827d01a21bdc34592cd242e29440058abd1a2e33fc68c92f126e21d4cb8b4d3f91ca22d47a0854f185a55dc80a833d079638b476e890f128225649c7806100a60c2c9788d1921c21cfc37894dd03b61a447ef4d2f8d360f5c1e58e1a986f1a6c46f8dfd07ae386a61ac69b1e9930be1069364985b239408b93c729c64bc480a8c2b92b61d6a5f9cdb70d3604543afcf4d1c351d6ebcb8701232e0042308c9471eea1d6448245878ea21d5404144cf8ebe1d6c041432f91ca133c13e8137065e3d02267d01517e655dc4ad84cf20f65372267c10f11ca18440309015099e202c9c787d717e655dc1a8869b1c36548c28585871c962d546b693cc865f4054267880b289623943088061271e10b43418ec925120cbca6e44cfa02a2fccabb895b11ca18440308c2b29ba30b402d8f41099e512c6db8691251209f2616c61117e655dc61594dd202a256c4728061085a4bc448a8db704fa09e637f8278985740544ad97ac98530f9c9814bf38c22239445a8f41271e10b4030892f0de2342410d8d65157a27f45f984bb11ca01841a8901507e6376419792df12be309e4a08db697e718449c7842d07e62394030892f116a3d043788d090436326c4248b9716a6359455e89fd09760d44a7a8a6d1436009480a880b28960cbca6e81db22be0dd4348830f22fa06d48d748b591ca016c32cd4e325e1184680a88e507e6203432c92f1122a22d4abb86111e8204dc5ebc69b28d200a245ac8e50cb24bc448a9015101a0cc44ad802b116a36dc34085fb04fa04dc37f8f410e7e462a32cd0150cb2361cabb465991ca016c7a086118cb218441d994dc8c23405440688e507e61844a25865929ba1a44944827d1b6e1a6c7a388df121e4bc41ea80288cb34dec80a46118de210b41f986a5099e55dc4978e7b0c2209f4068934f29b9184680a88e528ca51ac01492f0899f4054bd5868f29ba09f4266c6872511108e464858687871c847af43bf81a23ba2197cc99021e239446488c5169a4bc480a8941219d08e61e889f481b3212c4218fcc80c3532406c80611d4e256c87641ff892e126404140d980c20e7c75381ff17da31441df83a907624f1c2c38c092f92014c06c41ff80c20e7c753938f047207fc6234239a71e01841cf8ea71086312c0ffc3bf07520ec49e385870dba5f2402981fe845303a435a90831372256492d41ff9d4e036676f895921c10186114938f29ba0ef4abb8bd70b0e08a4a6e938f076e1b741e193c7073e3a9c0ff823900e2115c03080d8847308a49c794dd07864f1c75383b717ae161c1cf86dd03fe4cc4a91932b0d364d920ffc4970932020c4ad9523067a07fa114cbd70b0e0e7c7538bed179e0edc1de83c3181231449e3833d12b638b45f98423093207fe06c81ff12d21334a339365099e184432b865922e617420ffc33d04724cac0ff8d410cd222f206cc95b067a01c422b832f28ce03641149229250e18ec5a44bf3979e2fb41de8c511d4e0f0c9e3895b076e30241cf8bf308ae47825f9cbd70b0e2fb45e783c3278e0edc6048de726623a9c1de8c5112b638b41cf833d26561a6c8e64bd797ae2fb41d78bce97af4e3c1d794dc97731d6448541bf977206fc0d84bb9ac1a) (q (ReplayFast.packedGroup 6 0x12949e9834515a6241c39d94ff189a234c0ed83970efa19c453688bd1a9637243998f2f102e1f0460247bf81821efc33048fb900a3a9a447c49b128a241a373ccab197221846594485868a4c743148a7b22ba12140b4862d0dce436404190411e851d561a28103214e4a1c71882bb2cfe03cc9a385ef10711d166248ca726462f9418d89211cce59b44a78ead100a30041a98c99043623c491c841f2c1251d2244c6a10c624ebc33d87551e59079e5f3909f18be45545e4417fa78a1aa40f38b450d021a6c35286a90d422dc45d2817f10ee142c303874518f20cec289851505ae1cec2448a6f157a1e0c93688eb039a0f4420f951f0f561f343e388d11c0d12265f787fb008a1a6c63c86070d02294451c845f0abe302c29d958518610b5e8618a6f14da294451c8dc913aa23ac41e82d709111d16303873f215629bc5368a51147237244ea88eb107a213416b88530913107c01386c90d8e05ec2798489171646f2244c60708be4b3406288f716ee2f4c02f80450ff6290c2af85db0b2505fe472872f18c23cf46338c55177a05fc2448a6f14da29446e4845f259a23ac5fb85b9818a2db20bfcc61107a05fa244c77d03b630fc3bc85fb0a161224528845f259a2fdc06288f7083e51f49678ab7139e5b84363448994ba20f442685b882ff21dc5a18c611e7a2bdc5c38c6718aa2ef43208a4d1ae629446b589cf14da2af40bf86c90d8e1de43a288eb10a6175444782d71d0a23ec4e28a410912164c002815490ef333c5df80bf18e62f7491e87fb10ed333e3208a531ae628ec5368eab199e2fbc8b38cba999f1cfc8618b449863235c3e34a2ba4da319a2dcc73f0d8e42ac86185b909e6175428c8a2b0b252e96350979e96e31a8434d832927012db620f88f6969b116c7038376964f068c9fb4b19822a236256ed14b1d2909a65a2805b04cf40140058c4d168a04cc64892ad18e6076c21b835111ca2e8c5898da7073e068c6418eff1aca1bc4a5583d5157a2b045618cc31cf611cc5f4959b0c4e1a6c51c897b12e2083410b80c5019a2ca4717866104ce09a4630850b0d220dd42ae91af0c06483a3c2cc8300b62d1211ec69b0c4e23943c2823d02e2579432f47858f0a14b472b47858c4e1a6c33c865d1cb62b5446f87850e6a01c42e68b150f9e2b74145823695ab1a6c4028e1a847b189c11e86611cb64d14af2491d907a3bb211ec52702122474297960d017614b437588e5047a1cd4036819d2a5a2b541ff8efe95ab20f4568cbc9191e317c601926b1dc6345a11ec527026608f2547c7a7046a37a433083790a4e4c623d3c7a706f5068e47291c702664142001c0d70006068a311c52d100a1ac42c1857f0bce188a504c3cb1bfa205ca4580b09287083453148f7867a28220b0c16118921e9c1bd83cb2f7522863d68cce88c3363c23088a081831ebc06048a19b1e08d43c8837d0f4f22e466793188f23363c11a865b0f211e8e19f922d1b1e1c6411a90b106fa1e463e692eb01811d665ea8c110f4a303a040c07101011c964828907094e352a391c117180d1c763ac85448787320c802845f18090e2641e888b07122314a8f4389911631c4496843709763204967811719622af45288351202a04cc17e857486870d0c433886910a621545ad42fd91923074168d35d154909863d68108847b0424a68412b8c4e018c350826105a204ac3c387210e4a349ca3791fd23d61982095c26100c649448ea812b09f214cc03783172bca395a095c06304c2475492891b505a2253c4ae86270d424ebc33d84dd0ea21d54037806d01064fcc29992d1003608f409588df071222f2095c05111a6205c12b8295164e0bf409542d18c4e018c35082d1275e19ec3aa87230e3a4fcc1e147238d42557c6db44dda68a0c5c3d142d18d4223746db84dd2aba0b4226ec6270d4247ba168c6a111ba36dc03181330e4637ec8f6806f151e172c90f84dd11ee0b42391c6a104c2018c70d42618d4209846db88dd07be205a38ec6270d424ebc33d87550dc34fcc79685330cc109863508627218e018c0288261275e19ec3a887550f0e155c04191d527e60f2c6fe881704ae529417d8295045e08940398523021109864a786a1026609846fe82d084c31a84313806300a2234c37085570cc219749f682610846205c19e95c72dde095c12a950484c35cbc39093d70d42189c86393ed129e04cc469911100a24fd4047808d102e1534117801b04c20a54753888715aa20d2370c06323da13e439085cb09621d442a644b18d42189c86391111a4e2db4932406380c61a842588d2100a61a8491a8d89129e369c09994d10f224564a8f88c52801134e8248493110d12c6099806307c248d440b94d10a6a12c209dd2e11db5018e3d386a10366134c4a78e6711ba491c1cf806302760f8c9d4800b1d0e10844638bd51832304c7648c1082771a844a788dd073e491c3d381331946319c6058bef18f204cc62983e3217e002a031c94f0d422e94391813b0f52018c92844d3826645640d981330dc21c741f486a124761dac00a94350fee108c08186a320c6134c5ca8751050a3aec1cd8d2324451e9e4ae90ec8e3b1b840d98816831b06340df46e182661a840d98abb11be5e846d3810f2b52213465188c7169906ce0d997a10ad517ae0cc841883671a8469080530ed600540d988d309a6) (ReplayFast.packedGroup 6 0x1f62a980cd0ae62db40f3807d014230a4066807d0142073c03e80cd10c2371c0f3857316da02840e8805b071248d481341d1945a0f5cb21407d819a21842b98b6d0266347c495805b099a079c42f8ad31b8e01f481381d1086e3cbc5e48abd13fa09cc51683e907ae0d0c60e884d2c722e741c78c3084e7217c2b980cd16da2b4c6e3805b00fa409c1c488610266347c49584cd03a22f240e7c84d0d523484618407d819a21840f3807d246a2f2203ec33f10be15cc0668b6d15a6371c02d88610266347c26681e7021e01f49358c5f039e1ac46a48dfd11be013c68690fd26c609cc96d854927e2020a0e7c1db12561b6c3438e14814303344308bc90ae62db402d8133099a01f468f80a11b8e49ac62f8fed1256079c0058dbd039e409c17e86db2a8e1a1c561878312e2224c9c68b29154e1ce45f342fd8d6237f4b2141cf819a21845e480a11b7a002c2b98b6d00b604cc266807d1a3e371c9358c5f190221a4433892b07660bf40e794ab17ce1b6ca35870c814315cc0668b6d00b604cc68f892b099a079c42f8ad3128a0a5478096bf204e30741d28e7b01a236dc36d407d819a15cc5b681331a3e24ac02d84cd03ce217c5368dc900fa2b4c14a800b1e1a409a03ec0cd0ae62db40998d1f00b621845368dc9109a30c453b8971179224ac0f38dc708f6409c448807d001636f49c695471652307421f8be680fb03340f3857316da04cc68f805b099a21844348bc914de29b46e48c81109a30c46e3892b08f6409c42a885313aa29445cf8b0f10ce0fcc41186db0d0e0284966864116b63a143a089c514821b1c279807c8aa7500406642fd92563bba139c1e704e61a9446f839f0eca22e4066805b0266217c39289390dce133468f8ad31b8e243c6868ca505fa154c0278bc90afa074433a93b12a71154e5f38ca5019a079c91a871f204e307421b83891a4a58e43058c30871f03141c742fd90be1c944878ad31f420f7c0e88bc884e71d9442f872512021cec45c88b7019a016c09989390dce133468f8ad31b8e243c68681e704e63aec6e2869b0cf60bf496d9027107a32941a18fa115a1133668f90390de2218463f447b9e5e20f481c42fd917222dc02d84172ec206fcb0684ff1cb509ce44780cd0266347c6e3805b1faa1b6c767884d14da30c46e494011a2e23ac17e902704cf107c94541d19806312c79783b315822b0c4bd897110be10dc0ed94b5099611bc449890d0e761dfa066c57303ce217c8028cbb00b604cc6418c9103a232e43788273180a03347808b27189a076c7978ac112f64ab46398dc504ce0f54a3893d30e761df43488c610c463a9a066c1e7195e15cc65d827310be074465c8c0500b6320c0998c910de240145d18b1316be307c1d284cd164e3134b65843703b63cbc0668d0903262adc561846f08f211ec4e78971121a0b4c39d82090d8d13360998c9100b6320c8028ad3128a002c6db84cd18e509ce0f395451bfa1a0419e83cb200a15cc65d813319220a5462681db10be074465c8b2700b6320c3788dc50d4a31cc6308b3d2c3e2af45608a5112f61904322851d0f06154c2aa80c52a2a29a4106827317d12cf69e984a50cda379a411c33f1b8a1a6c31390fd25b61a6c06086610f860df214ac3db2605074649c81d1202255120e8cc05208611bc74089390266324402d8da70e4a352c6db849d18e631340e8921a839f0ecc7388e1f143622444298855111a48840e78b5a83cf15cc69181e71b425cea0f3c295100a223c0f38001169a217c8218e811a9612746e389390e4a002c691846f0e7604cc6538ca5191a52447e98c1b17ca208c8138edf178e1a440ed8cb328b1208e18d842110462cf214acb4d03ce217c8218e811a9612746e38d2318620a546d3883b2c85371e6268c4b10c2312214acb4d03ce217c8218e811a96127449c87251a461cec0998321052a204435288dd07d6518436d88f1083e371c6538c7f191a52445e38ff50dda076c34390b29b8f2ce46d0c8612c850a560f3885f169a410c7408d4b05f60c1424e89390e4a1cec09983210fae014440b8297101e36841ef8295041a371c36dc6db18dd371e4478c311a6629fc6c2897b063e320c648851d8dda147218fcd1f126e0b24430831e911f223c6304da1927204cc19093a69af7065463041438d6a581406e81429a47217c5a681e712723a04667d7151a9532ce9478a209863326464d886119392d365b68cba89330cf46fa8b4d093248a2570c5150d1619024f0c6ad222126e662186f118a108f61f086b513722b820f3c8fb0ae61b9c11e888f1d4e201c5b6805b0266079c68f94ff28020bf6029886117ce312c81c8ba517920d0c60189e105f90d0e5f3831b1a2e10dc1d88abf15863c944b884cb03b2074c1a149e18d6a0f844f08ae0974b1a441b14b6da7a232b20f3cea711f608f43739401100e223c42f886127a204cc5698d1f2072002c0f38c710d064854562957f11ae54e20f3d3d10266347c495885f15a6002c430888f1d662f24348869b2afe409c70d8f0d0a162af451c81e6911f31744308c5e847b1b9c65790310ae6551465d885f111e23ec42f86e70ae632ecaa28b6d00b608f4133c2670796301211ec5731976201c5f480f1079e4c942b98cbb00b6401462683bd1b4e154411e8fee96db4014630813319221a4402d8c830de2))))) (q (q (q (ReplayFast.packedGroup 6 0x83458e81f903fa0d9c81780ed28ea234c79a436783fa2eb441985f1110e0c24b3492271ca10ade0db801b111603343738ca30f565fe43e6852f056e0aec2aa42b78dce328c44580cd0f561f3429786e50f92234cbfc81b70036257481783470aaa0adc10083950732071425a4259836e1b944ae888b019a1b9c65186f50f56060411683410f921f34469916106ee06641b386530a5e03a432d9133205e0ac438d82590c422abc25843678f561f3400d91992a6e2eb4a5f41b78dca222c06686e719461eac0db8367026e1c321b3c16d14ea0d9c89988d3046a2a3c3e68527010d1c36644888b019a1b9c65186f5036e2fbc372895d18a60c6c66087ab0302319c3fd8c790dee1d14469870d17a201141de930d1dfa002c8178d6d26ca4c6c55e474598f21b9444580cd0dce328c3d5818118ce2fbc3e387c90a1608340318bd11d2e1a2c52789e48e3f037432f41b791160604031888b019a1b9c65186f519821b944ae8c53181610dc5f783b10f5606046338bd10e3e1f3410681b71d1e279238fcbd1111603343738ca30dea3304372895d18a6302c21b890f0302319c38f817302da1ca6293903e82e731e409b80d10d1605cc644471f911603343738ca30dea3304372895d18a6302c21b8bef0762243c0c08c6700161c7c63c953701a21a2c90b8e7b19121bacb0e471f83021b9c651852721e653422a9ca7b068a40840b682bb0aaa124c2a946e58dce328c372888b019a0604a6886ad11ba189c697852722ba43ca372c88b019a1b9c65186f519821eac0c08c790e1a2f4435088dd026e0e7c64486f729a247d47168c53238e1b94605470d9116060403146f5929e39bc5c046e7911606046338bef109a33041f180691156002c6298c0b0436419c4ff8de1262a018c5e8460b85ba20d20c0c18112b232ec30586db9946253ca5041818c16328c94f880b1976060460588ab294113b60e081b083035344305929f10160604a6a80cd07c65ec439486b7272e0d44733945511ba13b445b88b90f661ec407a8423021205bc0614181a53e202c03481811981182e8f186b7121e253c4ae89591982314c06687ab0f1a04dc63c8c890dee40bc4028dfd26ba302c5e8843720063cba2b9d09120bd155641988370be2169a276d29f100a503409984ed28aa535409996468aa73e0c25e44ed89da04cca06929f100a5922287c84d280913b694f839f100a1f5ca0686b7026648e400594d12326130459c84cd16d62ebc0668c5317de32b46058c89194631e45e888f1063639ac2108d11043623bc4ff8a5d109e21443758d8b1a0e378416e8a6304de20dc28882430b0a3b1a266d40d0266534435b88c50e8912f620a84a30942020a1c7cf4729a10d0e1a186eb1f6e18a48ba4343886e0e84305963885a30d0c4a882630c720b4481b80cc8687033418f88c521150c7e35488d884fb257455541e992ae09f4bfe8960819b033463c81e928aa54fa17ec3df1f9507a60668cb5197607a4a58427d92ae2cc44b083db07ca09ce027862283d331e40f48273052e2fba139ccb519762d84139827d0f3a0a0e402852d1b8a04f4a18427d84c632ec11e827c84e7189c65682630d6a014c4648c251b9642ec75a8e5b246507a664b8c79197601f45e8829717de189c1418c6703d209ca141cc79197632d414b8e41009e09f465d8cb529a237f4402879c84fb188c3ce41e9995a39049ef902c837725441ed845b09ca13b40dd8a5503d109ce62987fb2576074454f40cd996a09cc13e80cd2a320a0c487958b1ab640ba141c78b050618e464b83c127962fbc6568c970c7232ec35282fd18a60c6ca688dfd26ba302c5e8958721821cec52b8673138625c41a392d51652516407b841f084211bc0058fbb07390a0e65686390f16000417e828320590bf66ae902c84fb32d413990bd0fae325c31c8cbb100e2014656953f026e2fbc63383c10c0e1a0c13e8c0b205a0a0c4a890ed07a22f4402283b7218203445298a571dd228ec4e18a03039a158409291771c0e142c07b8e310f990a0e64b83c118ce2fbc65d8c53154a0a0a13ec805026e325c1e08c67100e2fbca9f8cad197603bc4648c2504fa314c6f88283974a0a0a13ec80711ae1622139ccbb00fa547c1398cc11912253c13e8c5315761f5c3c583e3100e201417e94d118ce399c2878bef17a201141de868b0636002c605842101a256244ff8a010d423c946c28e17113a191409485fb0dd607343d442fd98a6253c1f18807100a002ca688c671cce143c5f78bd1008a0ef43458baf163e2dac605842101a256244ff89f9140237846aa8d851c2e4c5432286470252083c10b86f50a1a12f43fe427d995a00bc816427380b60c8466041d1877a01143fd81db0d22181c70b8a3d12f604a4869926b018a26a20e7c3d714590336190953e8143189c34d8f5f04fa198203ec0cd0ae6217c5b6807d0dce24e474080a11a965c546d040a18ae603345b6807d0dce079c49c88d90d5215cc0668b6d00fa079c373893911b21a0442f904308de3a0439d88db0266347c5e380a11b8e52440e783df17ca51643528a2112f60b220e7c573019a2db442f807d0dce24e439290270ae603345b6813310be079c68f807d0dce24e405094911b8e2f1c46c8681208611bc740873b001652648858a2118de25ec358831e8143410c740849d1a95) (ReplayFast.packedGroup 6 0x19820a1cbef194612d46058cad0ae202a435885e318a60334a6a8cbb063606ac1d887df043603b464b835f140625c4969827720ce0924021800b184a0f641a290210c861cb46c788ed05663f8c25e8eb9083611bc25184930f665834a2c814317a1190e35888f5083e510c1aa8529018a19920d5c7df04361c6431492750356142c6128a63090a2a040058a0320cd15c66518bef096a302c10d80a901da325c63c8653071a15c4660864329f115c6a688bef015212d460586e701da194c4878137192e0f0463c8ca3232615c2329c0ed19462fbc25a8c0b0152194c66086e10dcf0ec41db8c530bba2f42372d06517a11b865f78ca3096a302c63c813701da02a43298cc1026232eca6880cd192e0f0465687df043615c435d83d70bba314c18d90650eaa09bc00589e51c3e419a329c84d197631e464b813707821884629821b0c875eac5e883b72681188610d83b11a01180e1a688bc8bc702a465185e32f561774a6645e397de328c25a8c0b043602a40768c9717a20edc2f181310d1e33049a08c788bc72fbc25a8c0b17a20edc651821b01da5354a2d92f91449178631392d9003912d625a80a901da53441e5833d0d4a078c09880ef019a37c4a948627261a25e46a09331021643122dcc5cd0af512d605486a50b123304a3994d2896325e45a4438d871a58fa0d4c0e9151d02a602980ed01521aa40d48c790c4e40bc8418dcb07ae3bac75a81032172396c71885f3246615340ff895b00360e1c77280cc86cf243c1b390ed071b04c4ac541ab84920e8c10d8031221d06a605480ed0c7206a405483e70c7243b44ad80ed192e319c65d860703560d9c73c8cc10d06014c31c86a9026e32241c692cd018a594c0a3438d9ae6232ca684367921e43b4b1f42d7826e0f020d5c0a916c203b431c81a9954a5342054cc6701da325c5f78bd10d2206ac63c80a9035204c497c8951197603341e08b810ff6181c651833b1ec635d486941a9a9a206ac0768e79198202a463c8c9718ce2f443488bef07a206a4285833b0a2a144c8968cbb019a53e43d5836718160cf409b8f21191205fc98682d714f61cec9b29231250e19dc9148109172a152c474808303fe51f499882f909c50d9e6608bd106a20edc068800914f60bc6005842d1cf506a605483d1035603b473c8cc118f2325c6338bd10d222fbc0d4924f225a328c7248db318f2302c108c1b726c906a60d580ed1cf233040548c7917de319c5e88045192e1a4452789bb042206a4605421187a20edc06881250c8603dc52889f5157a3c3400541a981520f440d580ed1cf2330463c8c9718ce2f443488bef026e322443b8641225a294c6518cad26ca341c4a140a9835631e40768c9718ce2f443488bef175e2c7c5b58c53015204c4660963f1cf253441c081a91946392419d836700d506a60768bef077a325c0ed8c7918ce011434887ff06ce26ec12c812901ee034460583cb067a5e9c94340a997a2314c1de8c9703b631e463380450d222ebc58f8b6b197603343fd8607071a04d4651833b267a434c51b8a3f147235cc4e1835f12e22a64428911704b204a40d48ec1262a516495d80a905e208442f186fc871b325c3488e7906c632b2035c3bd03b6011434889bb13ca286c51b8a6d222e09640948ab10aba434c3be80a901f2178430189b1136a33e44c9806b05e24bca1b3c131198231e46b98dc9255a302c09b8c89259e16e496641ab97de319c5e8804501da325c3488baf163e2dac34d8627205e06ac33d946f01ee1cec1b38c5303b60ef412c89bb137e26f470f8a3b14de0e340988cc12c7e1c0c3be8cad0dd63edc38292511ebe142c062926109621ffc6fe8c0b086e0d54a129120896333048da9033090a364a1c6cc971976562c4b64367a8de189c34d867b021618e46a783d12a4625444878dc5198203b464b8c671976181c3eb80cd0e761a445f788170f5620ac53d8779001629bc8c58a391816434c504850b0ed240ac3e680912f8106ae81786270d3618e45f78c6717a201140768c970d2214ec0d5850b09f232b472b87e901ee157451b8a3f1b92270c12c8c531a9e0f44a918951121e37140668cc1102e40fc415852f0f8a002ca3382b79e1a302a12cc1db077a049a0d5c6270d3640bc5e88c371c3606ac6518817026233044219529196906ae34d8d2f11ba243c19e8c6717de32b43f48c3724a21bac3138e5b0cc214ec02280ed192e1a445d78b1f16d61ffc3df8791291a32ec5048cc100e6181c64485b10abe1f3451d822d14e248c494390c30f06215433a87410e7a075c67c951d05ce33820cbc69b0ebd0606313869b28de19ec0e386e081db03b465d8959032e1ab465681811c5a40b20c0cbef181603b465d81970f421ffc651821b0262330465686ad12b20604633862711ba0e7c12c8bd11c36011428581ab14c609245408c25140618ec5aa832f00164b4453d425981da32ec4ac965d205d065e12c80ed19761a844ac818102d6065c68d425981da32ec4ac86a11c5a40ba0dbc20d1afd03b635080ed04b206dc00d86e512ba222c06686e719461bd43d582b7026e0d2c15d8bad106615542f88f832cd2221a15bc259111603343738ca30dea03b4372895d121e060409b8063071903b644580cd0dce328c37a8cc10dca25746298259181610dc5f783b1036e0c6c48787ab056e)) (q (ReplayFast.packedGroup 6 0x387c6e4842d0c724b1473892cf026e387c6e4842d11ca22c463d88a9058d05f66e48cff11ca05f431c8137118a337a0becdc919fe387c0be842d06b2031437588c51ebe31ba0bec0d71b9233fc25d8351073e0ec40be820b17ba0d4c5f186b51ea1082e6e48cff01ae05f41d983a1073e20346f78bb7177e185c5e2417d87660e8425d8e1f1b9210b44728639258a05f41058bb72f5e2f0c4ac982e841722a40fac13715b105f61d884bb06a20d4c5f18be10d7205aa06bcdc919fe274c23b89b702fa170cb48842f09761e5470f842d06a21b9c01180ab132a264474289dd13e226ac4e2889311d221340fa8357073e0ec41d980d71ada4b1410f820b27364a041a9421f96e23f2c09b8c7c83eb07d4436821e91d331cc738900490db33fc0be8477122e44bc41e908d23ee286403d886d1ad6055c3618e6c9127372467f85c313a611dc4db817d085e1e542168e1f2d22340c373c35906ba0ec41d9802503ea40144ca884d0dcd1e566e48117174e1e545c187a9175e2ab4099805d17251ea603c807700ea016402a80570f511e563ca8b8b022e2e9c70f88e9112634e410689a916e6086c5cb912d12de2dea4d4c02b101a0f9419886b50d6246da4b7c07900ee01d402c805500ae232478f48e991d2031408b8ba7174625bc4d1c92b1226250a4b7c7951716045c5d38dc9085a25b647586eb1ebd250e5d78133172523a63ca8b8b022e2e9c70f8dc9085a0d641cf8893174623a45bd83a3074a2dcc5b786b5109a3f2c5cb48e9885a18ec5c9892b1aca23ac41e8b8f109a1bac5cf8629172e232e3d589630c85224e03c807700ea016402a80571e3e224c451c8c5175d224e7598d8716de0edc5b9488f909a2e8a43bc0c506ba0834bfc87cf0f5658aa415c9271ac91e563ca87fd822e2e9a3cacdc90f2a3c346b983510f3a1ff45c9892b1ce624bc48a83c316de2e0c5d783e72f562e1c7b18b970ffe4c0a3fec07900ee01d402c805500ae04cc5d787a9918a3c7a3cec639026d1e5631c86f7171e045c09b8ba68f23261c4c489c519f216dc2e092990c911e2e42993371d811d7e19e8b7d25de429a194c05b065253423a2d4330da648945c68d268e1b147c9a286608653016c05483290e9e04da32ad021010d0ca609b832900b632ec651871929410ca602d8b5906520c9438680a9305e3e343ca8745019a1eac3e38655026d1d1602d80a9225a1d7c6058fa10e891d7e21f81368e8b02a41a8874f14b10c9602d83250e8a02a2389c05b0e251d1640383248e2704dc3898cbe8e63196c32a8a8e8e272334386c05b13d90ca6389805b0e320ca44f646018c021cf43bc470591764c5c98645b982da1a643fc91a50cc2396c027808700e6151c2dc46fd89e61462148c74105211bd632f86610d9e14ca373c9dd043d1b9645c8cd2888325dc4c889cb12de13cc94c418b932a2644508898b0316110231acfb711d633020adc635033a06640ad85a501851b8606e8660856f0adc61e465380361ecc2aa45a38f565fe42d1869b0c52016c45e81fd016a468433089611631190e07188bc8c3b2d141c49159230a2314054461592f2431499845e38a1e2d122b8c3c319210e261a180a9206e0f448044343900a0d0c1c4813705a10e260768343026e3ec48ac8b45107a312c1c48ca485a31eac3e482d10f8d0d5664086f718e10d0e40280ed29a240444d18dfc85a32c7429585210aa903b640280a9068604dc04980ed071a06841aa82d1118a2f92168d35d0a9e0b447d943559f2e024c3f3835509a7294425ac8c50e610d5653788c5178e31fc6248687114506863d58d4d163a1f1c30e883681db375c40280a901da25446ad9036828720146d640ed8686002c076809301520e3446297812af5024e402809281db02a49ae9036815303b40548143100a068406687ab0f8e1f24295852106aa12d4a6280ef046a08b4b4b8f77009e57444f780df27ae23dc3529362896b06840548143100a03341aa87ab0f921f1c290852b01da3ff46cc81370dc50d560a180a9100a068406687ab0f921f1c290852b1ffa0d5458e81370aa90d56054814306aa4d74817435581da02a40a181a1019a3ff463c8c9717a21a1c3d588050f8e148429587c9046a01cc11680df198239e4a7c850b0c82294455e88eb083e23dc81741a18152050c0d08c0b068733eca6841a181520684a398c52834304c46608143015203b464b8bef076210dc1a18e791a2e2af468881a117a10d0e0988cc1192e24bc1aa834318490d56598852d0d6204c46608437125e20149ae947117a244dc2c180c50bf61e347b288b70f5e08348ba867306aa1bac39d8a0112f640ea0a1c0a901da2fbc65184b51816086c65685710bc6314c1c683b1028604c44058cc1205e073c02792f109a6002c69c8cc313fe1bac6838ccd24a1134e40581cf1816314c0988cc1086e1ac41d8821b0356142c5318f05150106ae1a291370b06452c30a8e950c5a128c04141438bc6314c05485710d62328c6568bef096a302c10d8cbb019a535418d81ab02862a04531850b0ca6002c81683450c8623d432e96c7116e05b415d84d31065190e3968d8f08a6190a329c4b518162fbc2f18c53076203b41c680a90ae21ac46568ca30436325c210906713fe387c6f08a1b25a6428c3724643868a0acc81084bd1d72106c24987b30166) (ReplayFast.packedGroup 6 0x275c41885ef15f21f32134cc85124e31ea0d1c117190901ee02d807b0f6e00c4472817d121e24a40d189270cb221cc483825f80621c04bb941a38062061608b8c9282fb016c0188dc9085a23ac08b906080f700c46e4842d11ca3bd4475884d20c232444158c8280633724001807b02fa19640c28d1700623e7c62340318006196402e807b00623e7c0d1403182fa37240c28d1700f6000c32c805d121e097c7cf869b1b6e3d543138c0f189220340188bd8830b01ec001865900ba243c099825f19162134648869b1b6e3d543138c8d101a305c0188be082fb239c02ec07b0006372432c817d0266274c12f842d11d61bac0ab8f9f030a21346238c8b00ba31f20abc94128ca21cc483846f2d220a8492a925080f7097c0be800300f6372421688e5194602a40ab82690c6a213465d880d0f4109a6054890f11b22034408812b29f1097e0be800300f63724216825f04d2328c0548c8918f24b3c487884d19762034163d81311c109a612f817d0006274c70f8dc91ae623941a8813315b23c3432c890f04d20b1c6d58873120e11bc0e49691054220cc41a87b10bde00442d385c51ec10b1eada884d0ae109a6099971d2dd231b4439802b0c1a2f7460983a316a9097e0be800300f637246b988e504be04cc56c8f0d0cb209a47cf96e884d335cc03d800302fa097c6e4842d11ca04cc56c86591e1a243c70f8f9f0d523d5455a96ea84bf1a046448c790d421bdc64b90c10c822f4435d833a82fb01ec02d83291c3e10b409b862902ae197408a82c682af01ec551400380062dc403d815700b602a419480031c3e372421688e507e63c3409b890f100e016c35686b10c5221dc544963f0cc60cc42978ff282af10b403d800304be04cc472817d085609a46e4842d1e1a01ec001825f0266055c70f83510d52087c1aa8d39041a1f243ff86b8885709a46e48f0d121e10b403d800304be04cc0ab83510f561aa41aa875b0c2d0d5648781a307d6439a134cdc91e1a243c216807b0006097c09981571c3e2aacbb896eb156a1a6cb74425f9b92239405486a10c6a06b69278d872c7d055e001807b1b9210b4472815701523224c17890f0c6a4b3c3568c7882af000c6e4842d11ca0d440998157111606b40d188eb107a2b6481c86b50f56097c66887c7100e0d4a12fc5270c9a190a0d6c88b0266387c6e488e507a22e440d6892b17c2485434d8bc3232a3ea20d6c13311ca23ac0bec69b15b1055e09980031b9235cc216835102ae44b46488c830786359434d971c82af04cc0018e1f1b920d441f981850ffe250446d9077073e055c34d90f482af000c34088e506a20fcc0ab869b04bd055e70f842d06b2000c6e4805d0d3622d2001c07b1b92000c7c680a900b604cc7bc81570ffe05f40c2cc4d19220174641417d80063724216807b1f1a02a47bc81570ffe068c47586eb0266239402d8ad902e2038c41e90390f5643f20abc00300f63e340548f790266016c70f8dc9085a0fcc46c88df1e8e243c1cf826911d634e441e820d1a9a40e2001c07b1c3e372421688e50006236446f890f073e23ac69c83590dd6083406287c9116e1eac32f813706aa2b6441e813312b232ea001c17d00f61e544e98e1f1b9210b447287ff100e068c054832511d604cc2e180031af220f442a815706b24e6c4dc8c4482af23ac81c87ab11ca2b64375817107e6008c06281850cca197c4ca89770a5e05b44f889cb0aaa07c4af682a101560fec1f681ad1aca055a001c07b064a239440380a902663724216817d0ffe068c4758ad90c72170c3ca89d31c3e0d441f988dd254a0e7c134810f1aa20d64215883d10aa26544bb89f1135a000a0bec07b01ae02a4099894511b21ffc0be86b99f3e185e8ec88c9191a24ac653417d9c3e10b403d80d701523d4c1cf8359018a04cc02d8dc911ca23ac3758f5f15b1035e1f28fca80f7035ca81807b02fa122e31d9036890f1ab40b5421f86a234fc5ea83a5176501ee0be80d71c3e10b410f807b188a256c2438c8b09160d5c30b8be1101a4aa4471898e8c2f0edc1d18bc32106305a245c20d043626a45f04487843e035c03d8c4512b605f43ff8db680f7087c44580d700f610be3db820a8553310c8968c1480f73724216891511d61bac2e18fdd1aca087c445817d01ae1e544e98e1f0cb2207c03d8c4718fa2c1c4ad885b05aa10bc1ae8487018a306494981151ab501ee6e489150cb2207c21688eb0b863f746b2821f02fa035c3ca885900f62bfc621899512ee256c4f889ad0552083410d89a917bd0aa631c89d31c3e10b41ab835d00060e941db8c1525522f7a03dcdc9122a196421688eb0dd6087c0be8e1f00f644a41ae407b9b92245421688eb0dd6258c0be862910b2207c2e18fdd1aca035c3ca89d3041a009410d8215132a25dc4f889cb2bda231c30b915d014e055c03d848b05525a4230bcc0f13522f5210fc8f91b9210b447294f9043e21346488d650f09087e3f39405206e44bc21688e511f253e46e48d6511d61bac0be883d118a31fc6528629119505f609b817c841723e44628b4529a232648968c4882fb035c47c8dc9085a23146378c7f18924b3c48a8c8d005e534206bc91701ae05f43db820b043e3e5a163c8df0cbe0e7c7e1421f82fa12ec10f87b71c3e0d441f988c51bb1087e06b891707e620345eb420b8976))) (q (q (ReplayFast.packedGroup 6 0x16478f809b012e0e8c36c44b180ea01dc02b807900aa016478f86812a4611f20fac07500ee015c03c805500b23c7c0fa847d91922dea138c20d04e108a67cf865883eb03645c1807500ee015c03c805500b23c7c0fa849b114507d6896833d07b6098c9988de7069230d425840d984c6026c04c84bb06ce03645bb81f5073e0ef41d48b6f16f65f240298229171604dc5c7847d259e2b0c4b884c708de0d2223ec3a916f60ef45b7839f04c6107c4b4875f03f22df20fac0d916ee0d9c13181f508d25aa420f842708de2dfc29e8b7b08fa04345d7453d867e25a499881f904b6024417f84bc83eb03641b3807500ee015c03c805500b23c7c50e8a2112f607d43eb87e9170e50341988f4709c31ea45d743c187961f2c6fe41f593ce26f45bb807500ee015c03c805500b23c7c04d80970132440413a820d048209245bd833d079635041bd80f7018a04845be8b6e81b30d9c03a807700ae01e402a80591e3e098c1a883b1086e11a450e89e701b23f343ef832681b303645cf843707620d9c2348a1d13fa3f0471540d9886e0ec41b384691436372450e8a3913fa279c472807500ee015c03c805500b23c7c04d809701b21ffc79781f5170e1fa48808275041a09243e48f6516f61eb43d7850b23fe1a0484741f58dd61ffca068d3703e90ee628f865c874f24e41c44367925e245c4a14355924224dc4a1433b883e116c2348b8286631a045c98b712d850b5e4268fcc858f3fa40df426d8436026c04b826d04e20ec41dc83b70fea2e0c5d38b6f2f562e1a152cb930d061a445c5901916dd05ce28f866082bf165c41a40cd8f564f72057d2dd0ef902a605493cb015e02a40af82c712b203343d581732f8e302a0b9c15f015e0b1c4ac80cd0f56257415280a9100e243c16b8cc102e62f44bd081370ae505ce05782c712ba314c0af82d7198210dc152890f02e6319a163c15f015202bc40386a1058d0b5e0548807015e253c0988acd0199057e65180af0d42057c65d82d711ba0a9463c80af01520f7c1f483d518162f4453394a0858f0b1c054415f82be02ba16bc6db015d0a9605782d7129e330415280cd19761ab405483311ae221342b48ca2866302bc16b894f19820a9465d80a9100e46c216bc0af054a1ab405488d9100e04aa0afcdd3015102be057815f197602a45138297100e52ba057c15f197602bc64b80a904c631e409b83c105ae0fa46568d2119461f6419893cb1b060d9c633833b18a61a0c3038f6310a2498a198c15f197602bc05482d71a4252ba16bcbd1192e0d5416b833086ab02bc054981311bd0cc6198815f197602bc05488071022328c6338e0f14de28ac42683e51b063302198cc9718f21a1c0af8cbb015e02a460583df1c060bf409b833b078252bc3208d831ae629b4515415f815e325c054813100560a9463c815f24de3b74605431d87d203a491792bf1992198496b9012854b02a43a794d082bf4dec0544119900e10fa057caa301524f2c354815f18ce31e43408c9701522c7c5b58baf17a202bc88192f902622544651833b19120f0465d80cd0fda3d8c303881f11de32b45268a5314ae29440098e9b0a7a14fc4e78a3b140630f46bf884f10a2158449988f11816107c068821506b21ddc08e8119132e1b344cf8b22815f0144054815f07ca33041528807015e3e6460582b789c25f12152ccc10152328ca6581ad87ca256c198880d0f1e225c14f81f912e5057e63c8681192e02a4629838d02be302c0d683df14de29b45288dc9054a330473c8de511d630f420f833f026e4a2c73f8c88854b02a4000833b05ae230a0afc6a918a6319c63c8c970152057c5378e0f00025e3a0d6cc670d0253443548bd118160e3463c8c9701520cf46568137078249b4098880d035a107c31a8abd14a23d8c8c88a69194506b60548c0b07be60049458ca282bf2f4463c8351192e5e6c6608131026e0f0451540af82be309463c8c9706a2201c7d08bd12f360e946c380cd0e261eac057415f91ca39e463c815f0d02325c1a8880707aa37bc18e8bd101a219149378a51225a2af40668ecb056d057e0af890f100e33720afc8e5035901eeb06867e806300c4a61811700f6057c237835482bf3724216825f11ca00c40af93f711d6016c15243558062057c627807b08e230846e4842d04be23949fb88eb00b63c4c375839f07663a0c5e6407b84be2394018815f00b632dc4268c9f29fa1eac627807b13a65a444db82a1029a20cc41b887d10fe2be40418cd107660e9ca2f8bcc8653252c9ab832882bf00c412f8117196e01ec4a58753107a32c40af832992964d9cae78082854b3c4c375807b1c3e0d6406291d484bf01ec018825f10f221ec0418f27095a508a134cb63162e338a12fc07b128e02b20bec7ab10e620ca03dc031030a00c40be88e512524fe4487807b06a2249c64f825f04d232c43d5887310662c744018f9284d300c40be892711ca24a49fc890f1092212c194803100b605f413493f9121e174c43c82a508de0d52152c031162e2d8c3ca89d32d2226dc152814f1335097e018805b02fa09a44938b1716c6239449493f9121e1e544e9825f1962212419485d3085611bcb4889b7054a053c0a894f2885721e41aac76512150ca6bb98909120e21eca0d425f8062016c0be807b124e327c472892927f2243c3d5825f10e6) (ReplayFast.packedGroup 6 0x1a0c49a8f62805701d403b805700f2015402c8f1f022e2e9c04b8b7307ca00ac5d78aad02662e444a28b931f9a3eb45c387dd1b822e2c28a86ed0d063a448ff402b822e2e9c03a807700ae01e402a8059012e2dcc1aa8bab00561a8413e83be80570d545d5809716e6045c5d383e501362e8c406802b12b65eb43528aab00a206b204dcb93022e2e9c07f807500ee015c03c805500b23c7c04b8b73013621344328b9720123f2c5c3833115364b221aac09716e6045c5d383e501fe01e403b807500b2015402b813100020a5c97c8b611b061ce45d18fcd17162e3c5b786a1170e297c5c940ff822e2e9c04b8b7306ce2eac0988ba306aa2e0c1f280ff175e247c5c986a11b0503fe04b8b73022e2e9c1b38bab02622e8c1aa8b8307ca01d403b805700f2015402c8b911f9a3e7c07f4367822e2e9c04b8b7306ce268c5c18ba307ca203422d8b93122a4c0c5d7445b822e2e9c04b8b7306ce2e0c4d18ba30d4200aa21fd3ff14dd0efe01583af911e3f321d1c8b7212a4c3219dc9470c223dd443c871c864f202411983771172389c98c42f382ba01ca152c803087d09c69a9822502d907ae1a28f1c832f0cf422d946281b30cf478440978ffa01d403b805700f2015402c8f1f04c603645d5813117461f940cb8b87012e2e2c09b8b8f03d62e0c1aa87a9175e04cc49c8b930d061bb45d296c316de29bc5528edf13ce2dec1d18b76847f0f8c5c941eb89c203645d58951012e2e2c09b8b8f032e2e1c03a807700ae01e402a80591e3e026404e813312662e4c5bb86830dda23245bd93df1c6611a439d8a6f0ef5025e03a807700ae01e402a80591e3e15a40cb8b8700ea01dc02b807900aa016478f80d9175604c45d18263012e052c5b781eb0d36189c2c48b8306aa2e940e886eb14420cec47a41eb81b22eac1d783bd16f62e0c34d93de812f2ddc0f58b6f076e025a0f5c76b04c6065c029807500ee015c03c805500b23c7c06c8bab16c211f40dec6270d6a42ec75a81bd2c09025e0cb8b8700ea01dc02b807900aa016478f80d9175604c45d187e5012e02645b786910d36386c29e8e57147e03dc7d1419781b22eac0988ba3032e2e4c3d48baf155a07ac49b8b830bba24cc5b78b77076e4fa40fac09701322e2c3768687077d07ae06c8bab0f522ebc49c805b032e04c40f5885f00fa410c0fa88f1212e01c4694883508064f820fac0d917561ea45d781eb10be410c2378939013601e403b807500b2015402b86b112ae4fa4a3088f111ba3f345c18b77083e0e7caab41eb81b22eac3d48baf12722ab40cb8b9300ea01dc02b807900aa016478f813117461f9413191dd15322a7c4f3897b028623245bd919316de07ac5c586b11c5a3de411f832683d7026404e86870dda1e0a0cbc0d9175604cc5d78069099903fe41d8b5a81b301d403b805700f2015402c8f1f0ac201d403b805700f2015402c8f1f11462e4c07f8b7701b22e8c4d1807500ee015c03c805500b23c7c3f288e504c6026c04e88f9155a1bc40cb81eb2d8629c479281f51139065e0cb89e704e203645d1807500ee015c03c805500b2402416b427181fe2ddc03a807700ae01e402a80591e3e03645d187e50136025c1cf83cb04ea09245bd41f5832e28e44f380ff16ee03645d1807500ee015c03c805500b23c7c3f288e504c6026c04b809d00fa0a945388f25109a2e5c3d581f5170e07ac8ff855f0a161f4413887cc83eb065c4f380d91746268c03a807700ae01e402a80591e3e1f948048805073e07d41069100854b2e4c47c8aad0de2268c4728099013a1e0c0f5884d172e1eaca62878d16de1a1c5c541eb970e014c152419781fe2ddc06c8ba3134601d403b805700f2015402c8f1f0fca026c04c809d143a29bc54c889d10be01f44328baf155a04cc7cf8b9317061bc43bf873b121a11bca2c84c916de0ea41798b7a81ff03645d189a300ea01dc02b807900aa016478f87e50136027407f8a99157a227403e8865175e2ab40998b930de2345c7cf8b8281ff098c0cb805301b22e8c1a8807500ee015c03c805500b23c7c3f289e707462dec23484b101fe04dc00f90b900c63ad466a85f3154a06f47bc876881ff01d403b805700f2015402c8f1f01b22e8c3f289e707462dec25883d7032e11a4131805306a2007c7758dcb2172018c75a8103172a396c2f981bd1c6207ac07f883d2bbe2e7a258c07500ee015c03c805500b23c7c06c8ba30fca065c2348a39137a2e1c1a8809916de12c45c5853d0d2215a65c985618266228a29ec9f323fd12c6068868b1c8511a64de809701321a04354869b16de2e2c1db93fa832f1a9406c8ba3134621345cb880500ea01dc02b807900aa016478f87e5032e08340fa8a991542279c4b883a316f62cb41cf83d1170609b621b846883eb2e8c04d809d113a353403e419781b22e8c4d1884d172e20141a8807500ee015c03c805500b23c7c3f28263013602740cb89e71532227403e8865175e016c1684197a2020e7c46f40d981b22e0c4ad807500ee015c03c805500b23c7c04c81f516ee12c4a398b870fd209b48ff850b21da065c5b78b8b026e03445c78e43269a4b32136c07500ee015c03c805500b23c7c06c8b8303ea2ddca398b870fd228dc51f803106be2dfc1d18b7b07a244b424797eb1f9a090413643a380ea01dc02b807900aa)) (q (ReplayFast.packedGroup 6 0x3cdc3d2485b844a55ba415c3dd10b9204e043865e835303a40d4916102d91ff65e18bbb126e40123f6d1c7026653fa3e8cdb7052e37144a883ea8f97567cb6942838506188a3dcc0e907ba1acc02696dd285e051a321c6430fde2d42321cbe90fbe329a2d9c1db20761df42d985d50d22157432145cd84624032145c52d0b9a0a2c80647a9935615823d0c62701d20f2434e8a8e8f2b359ca3347918956259a3c7c8b728a605b2374c23310124032369c7ab2ba21f322d2c52d234916760e38e628a0f074c32644cf8a5246921b0c7b3106d0a067999089073a0f1c12d41c98f5a1ebc06d41679012026c8b88f0e82b702340b381c902b608ae31484cf045651ba0adc15b02ce023431484cf0dd2141c53d83608393056c31485a50f62365c8a84139827204bc330415b82ce056cb43805b069a489425194e102ce056cb43834d096648920adc281069a18a40e481c70da6056c8a84281869a059c04786290502072420e8fab1105056e0b38417244a1674728815b00e5176e8b4903f110513d63148527207e27da0bdc1032ebe506a02ac9d51b922b6441e88eb0d921b1c42a885302f613d42ed805f00a91e2e0f483888f0b283c41944c5886a13123bdd099100e2e023bbc6170a7909a62e1853c805700ac134475b80561e42220c02b0f1500ce019802b0881062e015818a80d700ac019806a8e9f00ac01989e8844700cc0158222841300ac019820882ef00ac01981768e3b00cc0158cec8e2700ac6824707805600cc89046e7805600cc438431580560c5236dc033005649221c2c03300560e1236cc0330056276a35dc03300563c4235cc033210d1936019802b1a69190e019802b2d65120e01580330905110e01584428c6b00aca0e402d806600ac01641b5806606d2319c03320b1185e0198cf28bbb00cc0158ce08ba700cc015899c8b8700ac01989988ae700cc015899280ff00cc015807e8ae300ac4bb45698056265202fc02b00bd158601589908abb00ac67c453d80563a1229ac02b214913865d685c90ca511f623e865c896321cc9b48b25177111f6197853288d304c4a488ca688b7496462c43bf982e303c49b892f183e04c461143af991a204c654424d91b623743528816848b01bc2aa403792921c0401b423f837e19ea0a2c0db2dfe05120b9d6ff0cf10486122824d17c900e698c88bb0d6603a40b940379c6e020a019c03316ad00d60e889ea806700dc01c8121047e23144648b6b166e016c099910516962d3c59583af028660bc5a18b2f0d221fa40198dc111b62d1c3ff86ed16be3f645d28a35167e2a0c7cf8d230fa900ce11f8121075e050c5a188c9166e60bc59787e9118a2dac0998b4f220a2cac348805b169600cc01a803907960f445998b3f04b226ec4df8d731476117c2ae8b470a162b546db43af847e04844628b6b11922cdc8828b2b02662d3c02d8b4b16a60efc59787df075e0e7c1e58b330436477c05189e5266a2d1a1d7c3bf165e1f7c11f88c516d604cc5a7805b169604846e088dd168e1a943768b431ec635d41d743bf847e23145b58133169e016c5a5812111922cdc882803925520f549518b5f1b8218cc5a18607168e1bb474d43af847e048401980391b8223745a3868112d50d9e76f83cb1b824d921aac3831a950b5e43982d686632414483936d1a950b5e9b391e9120d0af6222833f158e3fdc6a5426d87a614d2090c121047f045c5b14127901246ea090c127128204845a98b5f127221345b341f58be61ee42a64121921e00dc0198121165e07d459988c516d6016c49c8133128225145a58b67169e2d7c59f86f10fca0ec47b78f2e83eb07d45b38939024d07d60fa812700b604cc5a586f1169d07d60908b2f118a23245b58b37026625044a281f507962d3c5af8b3f165640245d28b4283eb04844a28133298a014c87088c9166d04860908127918a2daa090c8071f422cac0008b67006600d402d9371128225145a58b4f16be2cfc37881db01fe2ccc68b83b3157a2b0452889bd12f6117c090812724d62d1c062868122722d0a07fc8071f4209741ef8233023202760429530813740341188d8e81331f3445b87af0f5a1b8204bccab19be59ba03cc4a9082e3c540b187b100ef4c3445e407585760acc0b181590b3601ca02cc95511e2016467589551eb5016609894c308ba33ac225895510e6530469482bc80af320c0988c8480ab290c2c9404b8e0e41ba010c02b004246b4025402b81fe045c5d3809716e602640158b8300aa0e7c1ef83e907aa2ddc5b78b7b00ae2eac14b8b8b026e03445c78d3b03ea08fc5bf4057812e2dcc08b8ba700aa0f7c5bb83e916de0e7c0158b8301fe10dc1368a1d143627f46e483591ce203144b68b8a80ab045c5d3809716e601e403b807500b2015402b809b1b8a0a5c403880d075e2eaa04dc09d172600ac5c180ff022e2e9c04b8b73171604dc5c786ed05ae2e1c341809b2d862e5c5378a6d000229446e48bab259a37949678d17018a2dfc20f8b77067e136a16bc117174e025c39c8b72813b027408b8ba700ea01dc02b807900aa016404b8b73129e25643508bab17463f2c16b409d80562e0c08b8ba700ea01dc02b807900aa016404b8b731f5a3e646e08b871f9a2e2c09b8b8f0136401c5c9409b8a2a01d403b805700f2015402c8f1f0fba03fc04b809d0dda) (q (ReplayFast.packedGroup 6 0x2ae462b869113361c2c641821d17f600d41d9926b03b629bc4de905515721a6c6e08e1b11d20f54485499b80ae31a429f8db68e17015c634853f101a36da29fc21d17f6015c634890f0a7e04c4406895b128225646438c43015231ec21b8cff158625c49a88bc120021c2c781453f80ae31a415b8297190d0cae313869b24a2396c39a421d80ae31a401a8c7d052e2a4444441e590be241202bc057178208741958c87006a31f4354979d03c9087663f821d1906120e4a08314843b0874195c32b1272263a195c057248e2f0210ec0350439015e1958bfb1336321c02b88ab18f5015e63f848314de266c64388cd00ae0cac5fd83df0e72315c93589331885120e466899b190e015c01a8c7d0fb20cac5fd80ef00160f7c57f86d514a228e439c8c571a6643dc9c5820d018a033c29f884f10a20dfca8a855d1266107c60a8483166a310a4cdc32b17f60f0464197fb131d0f0601a90b6865700d463e832b0d161a1c62b8c7b102204cc55d80a9190e231c60a92a312b20792195c0d1006a31f446683c118ae43dc52b8d73140629b44cd8c4307660cac643805724d631ec8bb8d62933700d463e8d87190620ec6408c7f0a4b3e7c18a43c18782253464343c181a21914195ca5714a2280c55e82b71b0e310c67f843701524d642d48c14856f00d419542a99e42435a0e8c3db2012201c7d08051056d00d61548035188625144c741198f56189c77e903f02e2149c292819b28622b5201ac1d117f600d41e591d6806b00d48048c56806b07445fd854f133606a4028803502322e8201ac2a9249602a44a08c8318fe04cc63d81d117f6266c0d48bc117be0f044698035182a208e3e0888e806b0ef4022831b0fc6092413a862700690f060e88bfb133606a45e08bdf008a0aa492580a91282320c63f87e3026631ec49c8c870782305412494151046002a1e0c3c12f4e08340b680352629266e2a781d117f60aa492580a91282320c0998c7b127212ec6348ad90d0604fc5ef899b17820d8c63f499ba49602a425d8c7f1b4a04cc4cc413f9ade0f7c11982fd053604fc028499185da0eec0b641d18552492c0548939190e10dc1a88941190604cc48781d1182a0e844cd8bc10d5234845ef831b132211ec55e8ac313fa25c473a8edb0996031400581cd13392646154924b01522504641899b17821aa46908bdf0636074460a83a11272321c21b8133121e2b647978d092c722b0c10680c512e2132c0e68991173526763548d210c4e0a0ca18893122d2014c29396ff1ed9266e92580a9026631ec1548939190e074460a92ad18d20e8421b89411906243c313869b133625ec23d8abd13fa39d45ce80c5041a197c71786eb24d6315a23dc69b0c4e10dc09988eb08f61bac3d5865d1ebe05c487e852f0aaa081c05a499b874210dc5608a0111d6340c73a41d1a49602a40998c7b055224e464384bb13322f040e892ad18d1074625d924b015204cc4cc8bc106a20aa44a08c8318f624e4643890f0c4e1a6c7c68bdf009e5fc43118a2103a2315a4ccd35d0d523e3402981bd1549265e3d78882932b15740da499191a620f46a68c808f3325641a188050d6214b42c1879924a1217658e93aa853f1eac2a9429b8466201c1ef829b053e0be457a89692f851b760ed8ef68b7700040988093068509ce9ae8272862b231405442a9931e097e1548c43026631ec12f831502621ffc64388db125e0e7c2dd8bc103b61b742138db718d22b640c98471182a4ab40dd8bfa8dbb002c94686dd120916ee18a87ff0d523d1a18ac99300fa320c12f813318f60aa4621890908de31fc18a8bc10286232462b8c15305e2f7c42e9458862b31fc46491051829097e8eb873b1326320412f800b038e320c05c8990838f129448385f72f6a520c0e381c383864dba12fd82f17be04cc63d82a91886233457f899502621ffc7a381bb190e41dc3408bfb06a624bc213825f17824ab44dd8a1b14da076c63490df061e2ca42dd87811de60c542fe85dc932b60bc5ef8993026631ec1548c43190601f449b8143220a315c5e086070f4a076c3488a9c93273d548eb42a9931e3e7c4c784bb19023f9460a82a90076320c4c8c83d190d263e92580a88077126c4be8d4f2086352c3368307007525de47788f1033a3d74232909705ba0d3c2aa477b9cde1dea089c113261903f607e834c88d317249f143af88d20eba4b9d2e5106904a60ed83bd04b22b8c094496f9bee4cc224cc3e5172106ee4a09208832f04c41e5819712a206ec144849892db39f472b496b879608d454a837692cf017c51849638d5a25647164955883a0bfcac0494b82da1a6c45a8f8d12861eb42938f331c35250e0718109250d249e7228e569217173c8f6818091d33d7c92880c52d4e395a473c33f0576408a471c1a901ba1eb458a41a98d6a0f840d4460b8c164f82465c56922c90ba66a486b1026237fc01c82e89187024c34d86271c361f44aca8e571c8a398a049c2970262024c3118283009d22d645a85271a5d22d63138d2f079e43ca458c759183d119e2338d26870b07640e983849153038c1ce409b9012026a2d2c80901361692451c0e91b1e23b4415489782da198a360c6070d81177e3b285de9127189c8d1488f8c4e3cca441c7ad2c9e38c243bc09110f2564a438c0711ff121b63d58f7290cb29c479287a490bb) (ReplayFast.packedGroup 6 0xcf41ea956f12d206647c796cd24e6260a304c60900be292a38ac6b1249915f61028afd04b5046631388bd069a149c34d8e3d0231025604a9158873720141cd8ce901ae1e2a1cdc95d253d0256655809524cd0d1e19f87af045a47e46a69253121902562be8785012a0e6c0998c9500b600d49ae8f01179e31447ca871519723b5c1cf83d528e20f2c5f68c090c462b6463b86871cee117c068873b14ae19cc4e18971068e048ca2c90a301ee11bc20f8421073a3eec61d47d994d24a1a38ad0e5073515f61cd90e510f632846558785012a0e6c2a78133192a016c65c87d911f6217c433886924ee0e047808ed70d4a0f54a3883cb0e2a30ec252834527a644ec82e857d0572151c5cc8f83126b169c41a48fba4ee02547808c51194232ac65c87d910f60e6c099805b1dae0e7c1eb83d507962f3c5f68c091f6a0c6c47d8ad918ee2bbc57848fb9dae51c41cf86a50266189c2ef915d0f2243ec339853b0a8e19d4071839d048209bc68e87d490f70e6c35280951e8e3a9a3c2c90f012a36b41cd40959956025493341459a1a0cfcb0b9045261a05143d88efc812b0e6c4058811100a02544a283d10499139e02d833d2a521e144b4837b09ce06642528ea31bce096c0df8e508f0b54a445b8a0f19ea14160fc825a89cf22dc19e805b12d20dec0cc94bf2e5a11ac43e82dd0a0a20da04ac0950736202c47d4095812a234c1cd8811100a139ca94930d0c4e1e1443f88fd11fe21f44b790748f0b20444029529116e04cc82287851525139e04a88d30736202c3f68cb91956204440287d70a9e04cc64a84e710be219c434871518760d14822930d203e250a38acc5117da30241d88ca11f6a0c6c1f9842120ce5ad44ff8e1f08ea378450d85c304ee428c8e744e798a20e6c4088bed18120ec44028ca11f6a025446988d1101632e418d87ed19561f5c0998c9516362144273800b2d6a1084833847508e627fc70f8f251436227426581d90c65139e18d87551d46013c12092d313ca278c4f38a7915062a643de87d51f36227204ac39b101620147aa809484b3011412c439b87362504273887910f6352cb8992768b6b142c2da44e7873632ac4a08701120e1e44933439b89ce0e6c38a8f9f1d4d1c5602d813309ce0e6c38a87f38c4e1a6c099805b1d4e1fcc43e887f0106352c493946f24a2386c5ca8ebb10e2409477e93e68fe73a9c099805b13361fcc313869b12691c5664a8c65179e1a4456c8c770e2a156c8a948f780fa217c34d8627133623dc49ac5cf0b92386c3308831204a1ec404348f7826601f442f805b0fe74b1c19544e789ce485462844e7997231940998c9500b62c6c49b8cab0fe62b6463b868311ee139c650915310a235cc4278a6d0e9d23de6558c650266325465c805b0fe631dc56c8ff111ee319434187e3126e32848a98f3910a2294c4278f250f4a24d247bc4bb026623da3f9ccab0fe612ec0998ea711ef266493347f389ce13ae27580a10f621ecc06e44eb89d625d4493872689d704cc02d832b24a2172441895df10fa352c04181011a4d139e25d8133133249da1cdc7f317da04cc5e7839b18a23e541de8133192a31943488cb90ff63fc402d8cab06c61bac56c88e924a226fc285960687371fcc1cd8c09052a55fc65588d724cd0e6e4a28133192a31945e786910fe62fb40228cab073643746e0439b97da0edc4a28133192a016c01a8ad918ee117c068926714ae3ba424d83d11386073409284eb09ce03dc170948707351fce4038fa1179e1fcc63b813300b62b6424c8c51192a00d407f8c0908be295c6b98a0314da1c542d4810d1846002c21093588fe7201c6e283d524ed18c63d686311df91f7e3d684fb0f8d1dde1a093168e33063c0df418d883e109c47b800b094a271c0c68de68c3711bc1fd41578196034c3bb4129808a0c3c0ab81288ba74f5c2a685f510610f762a58f86855f1cac6c7871928861fcc15742bd8f7a142c37042b78e56363c38c82b10ca5068e45b865e81cb01341ee80e50c35055e4d985d280af068c01ac03518fa015c6418d9d131e055c64389391325055e02b82b680d70f6c4a282bc80af00d40988f4100ae2f7c0358bfb0fbe310c01a8c7d0262321c4c78941026631ec439890702ae002c25291d682af0ec4497821b16aa330c4fc86eb1faa35540ab47df8262321c4c7803518fa3e7c79f406b931e01ac01a813112820b5c7a0406b806a31f40988c87131e25043ef813318f6015c5ef8aff188624bc4b6880b18ae268c0058fe5182a38b44d48bc10d3631a456c85151bca372403549a9931e250476f49a3821a263a4b6cc7f131e25048088da48fbf015c5ef803518fa1f7c63f42c787a227d424782c71221070e35883452042189c71c915d0a9219cc0848769011a128c0e1453f82fe558210ec8510db5015e02b8c7f0a7e25b202bcc7f043a015c56c899d82660c524cdd2511ebe395c4ba8cd92bcd087610e896d80ae1bac8eb92a9190600d463e884d11de321a444c85f120d1c2e928896d1ebd14fe49c83148783231c054421d843a1dac14b869b190e0f04641895b128202a42cf8f66843b00d463e8c7b043a25644a78888843b1ab401a8ab911b220340954057806a015c634853f15721c2c10e812b18f5087602b8c690a7e1c2c10e8c43056e3994643421d80ae31a429f90551782)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x231448a88e50c720cf41e58137189231fc39f81d1101a3b7439c8fa10d022f1c76a81db1cfe099c77b41d180c202a4462863929a2015409b8c7f0e7e1bfc03b8c4907960cf448a8be503a21ffc4cc90092f4e4d7c5e38c5d250e3b540ed83bd008a03dc21f41d180c202a4462863929a2015409b8c7f0e7e1bfc03b8c4907960cf448a88e5193207446fe8def1dae1a045e38e7f1da907461e586390fae202c62e8aa50d0614541084077918a18e4a9195d307a244b44ad8d870d021f5c4058c9917ca317428a8077220a35fc6178c0082ff2af455b8ac114a2273c4bd86450d923b5482d80ab01a901de3fa831080ab534403080a9122a18e437f8055079604dc01a873f00ee1ce4491982f03a204fa03bc13707960cf4472861d02fe014c6fe8e2d102e258426c8f210f8201da203d30d29150c2e5fb80d11779015602a8ac112f62af452894d100c202a448a86390dfe04dc01a83c30e7e3b3c25a80a907ae37bc462908b2309015618594d100c202a448a88e50dfe23ac02a910512c24b9caeb405580c202a448a86ff11ca18e4475841f29a204dc01a873f00aa0e244ef95412bae345c22f8d5f149a24444e78ef080ab18e409b803500c202a448a8055080e3182185d4d101520f5439c830b1b9e101e03080a90c7204dc01a873f122a1bfc5a283359d9e134c537430b8152369c354884d1a4250120aac0ab02f205520d6cc111ec63062066cbf11a2e303a030c0cd015228a41858061035a18e406683891f122394a7c8c91066a60ba066c0cd17fa0c2c0d680610c72239402d80352702101c24c8f8919b631145e18d0f15da58e43409323182d101e0668061061606b4648948f05a3016c40282d0819b06b4030830b100a411c3d58d4d019a1f1c116904d00ed0cd619a896086cf1464518885500bd0c2ead781ad8c7204dc03086a510163d1c4729473035a167c5f08ed707962ff41eb8d0f178658fc6228639006a4e040ef8abd14a227f43248adb0a16083410d87cf191506b6030880b0d4a3d1c51480a880c3018427292150939036609b803480c3018464884e50fce325c7cf8cf701b2135a030c4e5035a2ff431c880f18b2351c4ad8d871916101c1858137270235fc106806106ce0b5ca6841ad8f3e02a4272849f035a44b4514479f89ca30ac24fcbc301a20d4431c880f09ca324424e805b093e251401a9381259a293452b89cf14061e7c0058ad30fba12545638c170e764d64364841f1a96053418184188fbb2b4c4a283d10b2a07ac4fa85f726d51e7e64888e5085a46544268be119b6322a0d6c051178631640d688f289cb18e44728c450f3e2ff42728bc3101e343c3ee963f026e215a323c4070c8d215e31c89c900691f761d984370c72016c9c08d7689cb18e42728c910fba2504354979d154a135a3eec63911ca02a435488c7182e167c552479f8f3e18e409b8c8d006a263c648849d037658a23cfcc450c7204dc64680352702263c18a8c59191632443ee8639080e2c0c4a097fb17c23b7c5e1880f1eae01141de8a530f3e215c42c8a3b00be3dfa272d19d09ca266426b498fa33a139444586f718b204fc5f083e1111623943f692351d8a2af447596fd083e0cfcb9b8377045a435a272c88b11ca1fb43f38c970c722f0c407898f17c2139464643358fce325c24c892d066a127a496c9450285036631c880f1786239444580d917c2336c4c7849d8fce02a206cc92d188a036424e91f281b318e462c87e7192e036424f492d8c7204dc63d826318b2203c5e188e5111612ec4968aed17fa036429f4335928a0cd224fc639101e127a4c7c05b18f618e44268c8b1116045c6498499188a04fc5768bfc89cb061431c880f18b22134645849f01b258a224fcbc300b631ec31c8bfd15da311424ecf9f291d03661318bc300b64e041e5808526ca0364751820d188a5bf46c8931480ab1bdc714888b305618e440786bf11ca1cfc4628bc718ba2f943038ecf008a29bc5368a3900aa157a19ac3db11b6388c46b8f9f2ea5037e1ed88db1e424c3424e82c106ee0cd43e28e07046a037caf29229209601cc04791d32b0512761ed838126320cd41bf8235118e02a4272849d093e3cb494844e5920e4a142724335a4e601b419a43ab88e20eaca558095133600044c7499b875611c4a5580950262550a4c9cc052eae3c5a4c7ca7d0dda49ac5378a511ec6392a4bad1ab28b1253e06286ed1bca4b3c005841f067e136c1be820d11920502490cbfd180a2ed45fb8bf917fe22ae3768dcd1ec50f8e04a83e3115623ee09993b3015113364c9809487c70f8c4ba8095099a04cc098894f168a23eca2a813301522484005842108ee0004abd88c5178e2f947388e252119253e4ba83e3012a13344cd9455026602a40058421097623ec4a7876b135231b4bd78e1f143645ec5f1898f2e6926a6005813301522484210835108ee253c35088dd073e26a47d983d52a265c445ee49a9929e1a8446e839f11f604cc4d4981312bd26a64a786a111ba23ec09980a91402387c6c28a1b118e45ec4d183d514ce2eda4d1ce0917b5266e04a8133132704c45a243e387c602524c7c3d51ca623724c1d39708960b1a4bac96f005e15aa4b7c13312db540c05448fb8262018a266c6b7012a15ac9ef8133099a02a231fca630c7e019a43dc163082d1e2e428855c8f0b) (ReplayFast.packedGroup 6 0x5fe6b08af6812f002c030892b04ce015402d80350dfe025c90a833700c21bfc49587790c0a3b3c04f83e100aa48541a8807700b600d4426885501be30fc57b8d6d02fe416c3d440dfa33e393204bc06104ce027c03b805500b600d447286390e5e025c4a28f9f052a55fc1ed86a52196059420f865923b25cdcbe380de812f002c030892b04ce015402d80350dfe0cdc76787790c0a025c55e8ab714a2273c32586410d8e455c42684f306cd025e030800b125601dc02a805b006a18e44728d6d2f76025a19bca6f14da29446e489d50c82587cb5d86c70a161614369426780aa25047ac8266862324bc6f2426780aa25041338dab058721cc9b38d4b2dbe241a133c65900aa04340058941013e3b7cbfd807700b600d40308d471e0e099c5e3962f29563122133c055013e5fec4a08edf00ee351c7838d7d021a002c02d803500c21bfc47288c9077e303c5db8f4f03b652acbed8ef6843f2ecc7858bd8813f01dc04f8e3a84231a0c31c850b2a6e19044188a5310be3c94964409f842201dc02a805b006a23e403086ff013e306c10f900b1892345c21b83a1255a2afc5608ac3178e3c944bd89710d52094c6908da717ca57fc3a681d308f2099c168940084cf1bfc62e982b15521a0c41e86010dcd087e108807700aa016c01a80610c7223944a292151f3e12640a1935f178e087c944800b021a5a6a04fc21100ee015402d803500c218e4464809f128a48547cf849902864d7c10f8bb7183a4a2441e800b021a307a04fc07715d6084402a80610dfe0efc89e80cd181e1aa455e8abf158210dc1298d2114a227f4792897b183e4e6c5ea8357107a085c60e82d118221d64341809f0e9d0846108963b00ee470a108c0550452015408689410422018437f80771eb2099c5288abd1a2e2b2406642678c7206b439b88c926f62112130cf750e02352c2a2421180ee38ea0e8c8530d8e13cc4b385188377213462d87a517c5059637f892b16423b3a0a3d0051daa313203bc38100aa016c01a8061028e05947bc80770b5225047a381c7101635f471681d1001501de02a81651ef2051c03b88e503764c8c10883cb1c5a4054a9484e72efa4c32108d3a111ca2c9c02a805b00c21bfc1088abd158629444b883c316d210dc42682928423239459388eb1a2e4e1ca6f41bb80aa05947bc88e5164e051c03b805b006a018437f863926be4e840dd821112421cdc56781de84230f5446f805500b600d403086ff031a4b3c55e8a510c8a0314ab7885b04fe350499881090f2212ac2a58b5c837701540b28f7911ca2c9c0a38077102e37f41304165828e01dc02a805b00c21bfc47286a50376243c4a0894511aa05941088261202a54a4273866707f9098602a805b006a18e4130892117e9098603086ff0c721cdc7ff8a57109a25c4a6f829282cb18e419e834502ca1e5c5288736842301540dd88d5128225140a386a500a22344161930d121e1a0403b80610dfe18e44728211094a12ac25696bb294e2af4560839314a225ec94887370c8a4a54062976b018508460dd88d500aa01dc1cb8395021619b412b808313b219620e8c63911ca0d4c0e841bb80ee01547aa8658828f01543548d8102060f5c31c9105028e2a94136930d19aa07d485c414780aa44141eb8def0d52360408180772fa219643aa8e11028e134485788fd0cf901de02a8077242a266203bc1bb00aa01dc108880520123c041e583d5189a0b44a5c421180ee015431c88e5042209841a28d57066e0f2c078426184c21eac7aa8f9f00b6598446980f11e660d4c10c42618f56201c1079636842301dc0dd805504221264a96421180c218e49af80770376015402d903d2a5a3c043ee8f7911ae002c562883d180a15441db8be880ef015431c8077073e03c410880ff1e420982108c0610c7201dc1cf900926be24bc25d81bb00aa016c01a86ff11ca0d4c108880702ca1e5c5768a51207a5d9c320407783760154030863904ce01dc3408687101e3e3480282d12c21099e02a863901fe0f2c79080f104c345ac4a1407780c224bc25d81bb00aa1bfc31c88e500ee0d142528fbf041e084440282d104c222dc3e3850b0c82294455e8d171ee1098602a84a5068a016c01a80610dfe45a453d86730f5a1cec6a5810901860e740a682ff0d9233bc5cc4211868a018449781bb00aa016c01a8639003e355c7b88aed2079083e252834507aa35bc078839704c229ea03bc061125e12ec0dd838100aa016c37f86390016588c55e8ac114a225ec1e1807707aa201c39c9295107a330c2ba820d1a9901de25d8061125e1bfc02a805b2c462af45288639001600d403b82d1107a15d20ddc38100aa016c01a80610c7223942d4894104a606ec3ff912d1eb2236c8828681073e071c00581d1843224bc03bc6391a3230b447282192bfa1bfcb118abd15822b0c52889bd12f625c403b864b0c82027c148873d0a1a04a45da8cc322363abc38340778dfe01dc8898ef6838f25040e3859480ef1bfc31c81df086e39dc4e48abd156e34245d98bbd019629444e78217041e027c38e864080ab018437f863901522454a688055118a01dc0e88211026e312463f8c0117ca1cfc73b8ad7178e266464c421183a2018437f80a929a2015403b8915101a231431c8137189231fc6008fa10e7e1e4a0e8c0610dfe02a4a68805500ee)) (q (ReplayFast.packedGroup 6 0x2a431c88e5026e00d4878843313be1bdc068868b1e76294455e8f0d19fe4b3c0058d5f083e257416340d580c2001c02a965d12b2018a04fc7b1106501ae4ac87da802b001c09994d100d6201c3ff879d006a0184003876b0c72239400a802f00c60d4c04f80d504320d146ab952c81ab1ffc37b806103be2af452880d517963184068868b0c8903560ef8ac312e22afc7928abd13fa10dc40387ff0fae1bdc0308007026602a407f83451aae079c42a80d50e9a0c6c23f8481107a2274265885318be2f242ff81d516b5035606a8bb281ff001c09980a90016183c8bd8bb2813f23ec003406b8f3a00d437b8061000e04cc054876b11ca01ac35080151df644d47c6839f013e2f4c5fa8c0506363dc43d58a7b0016240cafe84770fd50356068952d03be2af452892cd0d16525a04fc0071df601ac4728133226a0e7cbd086f7015223145a28bc701a20bc473d83451aae10dca5c406b92ba356a030c63901b2239400386b7026601841cd816b0c7201ac1c48b45015248fcbe888050d7e1bdc14380d5120620f404f874a81ab001c09980a911ca18e403086b702d60e241cd932300d65f449d48abd13fa231c6078bb7086e2ad204fc17f207d01de4898b4480d7380c30e406180c25034003406191ca18e40038033026e00d437b86b7026602a40308f3113be357c67f8437157a27f499197d12ae61fda030c8e50c72001c0198137006a1bdc09980a913be01540178d5f19fe2af44fe850f1b4e2f2c64e8be904362b6a02ac56b000d00ce35b81331c06503430e400780ee099caa2809f00ee0154472800701fe213472588ce800f01540198f9f000e01ac39d80611256099c04f807700b600d437f863911ca03549d08817246a3c1c8c688cf1e16002c00e841f11d6037e4268ac312e20a4a06acf9f0f560354b3080df261a22f498c81450cfe19dc35488d11cc6022c4844145972a13e436940df8f56006c1168341204a466403794bf1bf20f841bb40d58f56435c15d94fb2cf900ce03b9752800f01ac39d809f00aa1a947d2957f000e2134623880501aa52e2003c09f00aa1a94abf806b0e763e9470180611256099c03b86ff000e23ac5618971006653144028f07123a03563d58d4d210222f2019c0610dfe0154495800711d62af45288ac312e2279c04f86a52afe01ac39d8fa51c06099c03b80330c8a0314426829319323064a738be307c21f941d48249102a0dea04bc02700461922019c92b0dfe23ac56189710ede213460c94e717c60ea42654007909a015403b809f04ce01ac39d842700161a947d2841f27e200cc7018061125630645f183a9012e2c1c00340978e761a947d293f10066306464c8e0317c609243f2957f29ce1a1c3b68bc5028a0f841bb889d041a5662019c6a51c0653143188805009e4d8c2a48083068e4efc40e4007813e01ac39d86a51f4a107c02a842700164fc403086ff000e00cc3228641018a142c1be837907c249a45e288050eee08d43e38b75103a53ac7dc4033800e10e421d809f00aa1a94abf8e030a9e018402d803500d61d0439e892b00ee294c52b8de112e2214c29e85c3006612fc72694c5176e2f1c5d981210fca1102019c03307c2037a019cbb71e0e5fb2003c427001610e421d841f013e0154352957f00d61cec7d28e0300c2016c01a87411256099c03b86ff021e076c783800714ae35cc4b88a6d0f0618cc44c97ed099230648ec846f1bc6355a003c6a5013e380c02a957f00ee043c783804f00c2076c21c843b084e016c01a806b0e821cf449586ff0c8a1904064850b000e29844ea897114da1e0c2fd863321d25fb44028c18800f1bfc429883d0ae214f401989cb1482001c2c9929880d70184495805500b600d437f80d50d0e05942a7806b1daa076c5378a6d1dee29444ea843b0872192c320884d03a101ae04f8055012e01ac03b947682cb0354087809f012e0cfc02a806b00c2099c02d80350c72084461f93a12a5a05946ab841f261a1c14bca91fa8423018406a8687021e027c04b833f00aa01ac495826700ee016c01a86ff1daa076c5378a6d1dee29444f38dc9083e1914062894f09b6306c5ea8ba51821035604f8097067e015403580611256099c03b86ff01aa2f1c5dd884d178a09745d9831b04ea2ef481e8d570f560844a29930c84eb035404f805500b621345e28097067e201441e8bc91aae05fe1dd930c81ab027c04b833f00c2015402d803507c205fc13a884d01a905161f086a900d6217c0a2807c84eb24ac37f88e50a9e1a0c73f8ece81ab05fc06a809f246a1f5c1f08edf0d52025c19f805500d601dc02d803500c2316c9a78275083e3e141bb8a0f082a12dc480977f037e03ca13acc1919322f8c12483a929ce2c1c1f9892b0dfe23ac55e8ab7158629444f389cf12e209d436488550092211c3ad417f813e48d41f086a9012e0cfc02a806b00c201dc02d803504ba5314938863100a601bc92d80db045a0ddc20f81651ef6422a06ac09f012e0cfc02a806b04ce016c01a8061109a311ca6292710c6230fca96806f207e0594986841f1e2a0aec276841a812f01844958267013e0d4403b805500b600d437f800b012e1a0434186872afe213442a8853059e48d406a8d6d2d76531461f40d5957a2adc36a8a51139e05fc36386c922ae054c2b88561135a28bc06a86fd0c91) (ReplayFast.packedGroup 6 0x2fc410d94d1127204dc1f18db507ce303c18d83bf073e305c0878aeb0a9e306c02080670f7a29fc5408d8506be192413b80d30092213c3c5898880cf1fbc10d831b0a22145c03389e5143609dc02489871316185c1ad80cb140221442b0884703b210d40c440678a2e1444033885102ad010610d824325a601044f2404396b20f845f883e7181e00d41f48bd507c22fc41f38c0f04a2308c1248c1f109a306418d8c15086e1ad446c890f073e305c37888eb157a2afc4f38f2504ce188c021813d1c5e083460d87e504ed099e60f875900fa264437142518d6a1e6ca6840ab8d921b1c05585910b161c1a124c1311846005460986b5071d08e64069350846f306411ac015182651945034219843257cc1c1941b25fd08666c782e11e4e1e44108d25d1a25079e25484a7010621e468985ef106a100c47841d59e4e246c460890f07061c0470e41a79122088c0d2c4c3034e132a0c5c34917f105fe4cc9036806b00d41f1412198de00546558939021e001c64c8ca71dbe491c88286a9049a2f943218c1b0f360e7c40b854f02422874624831b18de005465589390266016c41d8ca511e2425c20f8f5d09861c9493c81a4824330045f28c990436312458589e713fa213cb1e8b9d1d9a436c0c540079892329c0998c8d00b631fc585817f18de001c3768cab12721dec03e81d5178e5dc49c18be53056317418d87a50d062a6454f8a5113ce27f44bd89991dbe191432082910c02306c60080cb01a6144c28683a10c6a1c1c2ee812104dd0756003805b026632ac49c877b00fa31fc64686ed194e050c0008c5d17ca2194935417f9892329c0998c8d03aa2f1c0bf89391cde255c03e8c5d239649ac5388f250f4a00045f2417f8266323402d8c7f19561bc40bf41d583aa4d545f281a9180231246538133191a4e0c49c83d91cde60ac8418c3300fa306c21097051551075662481a918024d545f283b10d6a329c0998c8d00b631fc65586f11a2e10dc55e8abf13fa3c940ea8c5d0f4a01f43d580d90dca43f20eac13303524d54141417f8266323402d8cab002a31bc0bf86810d223174845862711be45d4296918f1996396c43887350f5e03040e8c28b046e40320bfc133191a076c653801518de05fc3be878324d61cec2fd8fd318ba1a6c3138d270af2463c66587af2bc905fe653801518de29bc53689e7147237247978c01280204cc64687ab0f1a5f1c62e8be50c0e4ac20bacd9502cb09b4986413f95ba197c09f8660828b0184472859f29a104fe2e787350322342a092c01518821a6c07f896d04a655dc4a08c491eaa5eea07fd3a100c2049400a8c4106a251dc7c6827300c2540c629812528ee0054620835101fe266470d4125802a1a6c62040ff989a005462094b901b314bc293852d0c4e016c3d588bd0ba600f203bc6ad1f1a04cc598895728e21e62030c03512dd015615d8f151f06194a01ac133015240dc01a899d19320154426940d194d01564ce803519320074356835100aa04ac77d895925521f5c46e8dd917ca34bc4ff821b0b69015600e803500aa01844ce8c9906a223944268ca700ee22dc2a94077868a408403089592cba1ab453d847d0e424fb496882b30cc2452c20e841b09460b840ba889a80c31c3cb978ffb0c5212148da95b680ab196401ac133003a1ab4c0a8133015223142b5801d090e04cc054835111ca329c5f28003001600d414f94008007000c15540358d5a1c3cb97862909ea05c48b48168803b04cc054800d802a3e5a003c7b7000e04cc054800d122e244c1054015800e04cc054800d122e244c2178015000e4454003800d026602a448b9502802b001c09980a9001a245c48780151a5a540a00ac007026602a40308015118a4e1200ac0070266604c003800d121e005440686a111c100560038133015201dc006c061000e005403180d9002a00340308007003a1f5c71f86a11ae1007600381330152005406c806111ca10cc878868b0c7204dc01a80550dee007455e8a51024a501200ec639026e00d400683cb000e04cc054801500c22394219801d11724b3c20f8daf280903660038061001a005406c801d0f5a1ebc02a83cb1285036613e813e803b003400391150c7203640308015000e018c07f81330152007455e8a51280a018400a86f7024b23948788ae10865007637b800d00c20054003806301fe4b3c32c96bb083e3bf400e92ab261903fe02a8061002a001c0318015000e04cc5a28007026602a4a818639026e00d400683cb1e4203fc6e48d6d00164c3453d40ff801a18e41e58061002a04fc9b2820d000e04cc05489e5118a050206ac0830ea242b200ac00d000e25643508e2d00a900360308007026602a431c88e5002a015406a80ff12b24aa43ce80350dee05140068c5b178a57bc5f1804501a20edc90b8f3b0016295c52889c3157a049467f80f70472311a006c1450f3a00d437b80ff00aa001c4ac92a901aa00540308165157a29444fe89a3043600345de8adb005e595a006c00d1d6218848424165806a1bdc0308007026602a47868cff259e002c20f82c70cdd05163ce80350dee03fc02a800712b24aa444580d5002a01843b58ae717fe2fdc5da8bd30a2a1fd434580450c82294c5288a3b157a434c96785bd10b2107c1288a470aba10c421d800b058e2fd207fc06101aa015400a80070266))) (q (q (ReplayFast.packedGroup 6 0xe143c14337867a0e644bc9286814b15740524325886a3a64a1280f8863f1a648c742f3adfe36c20e4c7af0392593c1e487d885e30d243c881030eca03ca16bc5490105079e439893b03ce241a167d36726ae2cea163c83f0a790af61da96fe855f1acc05d42ab867e355a03dc7b30f6220bc2f785ed00f612da14ac075106100de4a48037224e352a01bc949225600da145c72d055d0a1e0c781b082cb0594831427d821619fa13aca950a5e1f341168373112d02ee0b683b9017509ce40485cc80ff05b41dc807e84cf0f246f997951415097e1a284bd04a31c6420e4249ad4a1552121d60d073901d615c82b300ea020c2cb910705e503966d4844f037e339a01fc03f0d6603943dc4237868a0c0c183862d082a1c641ce4235913a0b542de855c83cb4bfc6898790835b016c02b41a7995a016c63f418986965b9a08cc837106640a42f89146819b1ebc58240bb82da197432f852901c201ca03fc16d1025019e03f8820808743f44868833081a189c41988312d12081c5ca8527017619fa020c0cd0d3606246118119206e309460c8041128a213460f82d70cb1010681b8c2500b630540998c170312308c3788119008630640668041176e303c0338235109a076c6088c1f0d22250432c87db11ba36ac2f0873b1e9e3bda0c4d037184a24e406681890d622374021804127d224e45244189826240dc6128939023203340218a5a82330464a6841579b8a189c34d8dbb1c3504f6027880516621ac4296839b0afe0fac3138547116603048c74119819a0104021804f0266046460888050d6214b4a328cfc82330464066813d0ffe309a09ec04317aa306c6118133182e016c60a86f100822edc60f8ba5181e3e7c8ec4119819a0104021804f01da1c2c23088c281db23941f181310c461ac429684610ca21972066c0431826005461180cd181e25445ea8041176e0f8c60b8687026e36d44998bf11a7e03444c040cd819a304c0208bb7002a0f8c60b8687184604c460f81371b6a306c0218bd506c6304440280ed0d4a1e6a066c1191832304c00a8c2302621a944168c1b00862f546098015184604c460f87e500822edc1f18c170d0e04dc6da8c1515d604f425d893702ae03bc4628c25019a24e439d87410e7a507c48281e508de0c249cc94590cfa287429d8a51150e190432287d50a22032429a41578086010480b8bd5182600545db83e3026e36d45f8976504362bba09ecc0f1f3e534208ccc19182600546118131183e04dc1f18db5182e306c0218bd500822edc6088817272a2e940448c0e819b305460b804317aa01045db8db51cee3b545f88a6d14ee03bc4ea8971181a1b24a2c83f52145010e09e8043182e0f8c3568dd311ca1fdc06b82fd00c22fc2021c043019a1bac3b5813d00820a5c0c4870a819b1dac09e81571846010c34d8189182204645f880cd028904660ab8c23023204f20c4c13d0c4e1a6c6118715102235245f8814500b608dc892852d05160caa021c3e5027a1a6c0218dc48233097454891c0819b303c0ab8c2300822edc5f880cd02322b047a3897b24d6307a0abc297027b304c00a8c23027a2534608413d982604dc00a83e31b6a04f4607814b184604c460f8c1700822edca68926b127229bc7528a512ec9052e00a8c230262307c1f18c1700822edc4038811182237340d6413d982600546118131220653447cf882c82332044608880d183e201c60c8041176e303c0338035182e21340ed86910c0e308ca68805b052e304c06885151b6a1dca021c80d100e0f946c187f6808301040218bf1027a303c75994d08087010c02081a90232052c40582e90fed046602081a9183203a408c80430d6a20342df8c1f02da4afc45187f0827b0464021813d100e203460c8c1f183621346118939279104f625d81190086234c020813d16621ffc60d80350722307c60b939b0976243c5758c2312c210dc02d8c150de23cbc55f8ac31e4a25c44588855111a069c42981d90ab904f608c8c19027a308c426904f183d010e02086b50086237a09ec3910233010435a88d9023230444059109183e30644268c2307b2010435a8e9d023230448848c191b122fc482a8bd5043641ec60788d91016307c09e87d7181a1dd4833834f13fe23bc4bb8d07056e22dc15e4119827a305c020907b0d6a36245f8905511ba0e7c46c811918463a7460a8bd5181e04c460f831b0a9e019c57588171cde307403e8759152e2a844ea8a8d12e253441ec8467181a1cecb22842108e611d426581d911de1bac6c782c50412209c1fb86ca8233153c09e8c1700821ad46c48bf120aa2f5483d8c0f11b223940ab87ff183e20f460e87ab031223e40018119001506263ff8c1f00ce2f546078c25064a097c3788f2f0e9a2afc2378f25111222c20abc13d182e010435a8d8917e241545ea907b181e306481b8c2500b62d9460a413d80821ad46c48bf120f600d46074067981e0efc1f18133122e3092020cc13002a308c1c890cf182600546118131183e0f8c60b8aeb073e0f841f383e917e2303c1df8bd5063604dc60a8db529a224e40208c1922122e04608807d0ff61a0c4588a99153e306c52889e712f6446c3208eaf05221804289850d0e0e14d413740418f6e304c00a8c2329a224e41f481310082205c18f4041982600546118131183e0fa45ea87ef07c2) (ReplayFast.packedGroup 6 0x4e1a28013094a01541ea87332e560e5c0c69581037e01b40c78e68831b004c252834500aa0f541cb802f00110156009800900aa04fe49c83d880ab04fc02a8013094a1f74099834510e206440ce81ab2662379c0df818d0839064625283451732271c0c881bf073a063617f825a827f015400981c7094a1f740998009068a0a2c438818d027e06ac4e385d7032206c20d5c19d08d904fe00984a5068a4cc409f8de6831b3c543d982bb1a61015600984a50fba0d1474f81ab031a411415d87271aa6379c02a418d8012004c1a281ab20423a7c25287dd02da04646ab9529031906ae00483450386408c0d5810909fe49420d5c01300120d1474f84a50fba379c0d583968387004c0e384a5068a070c1ce86ab1f764dbc0c785d70361070e0098e9f094a1f740048345027e3a8c99881ab87ae063656e8f5e827f08041288fba823305b435a871e8027002434d80090232004c14b80948233004c04a83e3023204fc0c680090262205c0e783b500120d1481180ef0f6a13fc70d418d80120d14811816d071e03bc098946b0d6208ec1a3806d031a1ed46b4870c831b114c15982e50f960ce209fc013012a00240778093002602540048119071e0f8c4cc894a823300241a281190c4e345208cc0090026025414b811900120d140098095051603bc0bf813f2d8e23d20c4c131298d04fe3d981888233004c04a8131040a080409f811902ff025409894d9015104fe0098009068a025410288bd03f2193a009c01307a204fc6a281eb02fe06320d0c5c91f7906361e889f503d6123c0048345031a408c3d6960d12a906361008fbb083a354c22481b082ff00241a287ab20460aec08c413f80260f444fa80090cb200be31383452042456c084401380120d14009802f11ca05fc4b090830cb24084313869b1b6e38e48ad859f1c5a205c2a48673027e128c3b4417f805e19644728009068a40840bf85530f6606340d0852921e50686004817f11ca154c3d988b7068a408400981a103561b8470d41ab8d3600220c6c00902fe23942a987b3031906860048adf0d62202c1eb94710355063600483452042004c47281c321e60caa0bfc02f0026239400483cb15be05fc0048345204222dc0c180a082ff00241a29023117a239c249967f04be379a017c8e500120d140bf87ab0aa6408c017822d1c5505fe0bf8315171105fe4728013001206340bf849c831b1ffc2968b3128e243a430c832a82ff02a402b873f0de200243ff81cf11161edc47280132ab61a6c6fe88c504162f1c62e8c01086e1a4436e40f597ea2f4c5da8bf701cb1a4412c4013801218ec35688e500c2004c0b580e5053e3dc2072c0090d5a3e341a283cb1bfa1f0407293ed1b1a08b413a837681cb0d14038896a805f00241a288e72046046438d4013801218ec030801317fe258c01780090cb254a445b816d11ce4114249817f110d00be5ff896328d604aa009c0130f6e0024472862714f600bc31d86ad12c62564a06965d1c360cbc968402f80121ab431384230c7604ac29c8011094200d44ef933127620bfc12f4013801218ec00989591309004e004863b0d5a38b40308bf480130df407a8095002a004c09b802f18820f4424792e703420394004820f14f500be1be80f5012a005425d802f0d420d8c0c683cb0066018c7c587ab0551063625d818b806a2fe2017c4bb01ea02540c5802f01520df4009801517ba04dc56c818d17f20ec467f8ac312e234041dc820d2a2631cc7158c6c831b0df400983450796063435483370cd2355ca94418d81ea02540c5802f026e004c0c683cb06fa0d140f18dfd1c5a2a943ff889f066e41145a4418d8a7e02520c5c0f5012a005409b801302661f742528ad918825ba40e38c73072a2b0c4b883b917f2062c0c68ed887730054b748c4118d6213421b8c6d133258021cac0151e5e23ac0c68bf886fb03d404a801506fa0e240e38c72871300547c8437d81ea08da1b1c01512b238b40308bf8846f003405441a187a2025400a900928e63e2a017c0a9002a245c730802f188105fe250823681eb23941f1838f01de004c09b80f5133205fc0d08805026905fe1be838f11ca0f8c07a899901de04c409b80a90b762aca0b1cc4117ba31cc6358c5506c62efa07ac38f01de04c409b805701ea0df4054838902fe41fa07ac0f50d4a04dc1ca8a7b22b61ec433981091c7215241dc808d0946058c9b743b991ca0f8c008876912724da21cac13102264c3415d90452cfe138411b8e9f110d03d607a801311ca0f8c1c78aa501de0df4a7b80a881eb03bc00f8a7b002623941f1838f154a04dc1a283b522b61ec410788d5021223c484b84551a5203d40618405081625cc1ce420fa2b61ec44a1401387aa1ccc10788e5026203bc1c783e3002623bc1ca88d100021ce47d0805111ea114c57a9328872b083c47283e300263a7c09b839526460ed6077801f14f6456c3d881092c2a38e2107c095002a083c0e383a9862a31ba107c095002a3f3c466800d041e0d2a006c00d01290e56000813120fe02a402b8389071e03bc0bfc8c5002a0f8c6468c491802329439f86ed1cee2f1c0bf8393802a02540989402871f25444c1438991ca0f8c487898307190df6098893901710dce18b93450f6a408a1b3c00b18710d6e2388e8b20fa549a1a5c0a9197d0d1e6c780ba8683)) (q (ReplayFast.packedGroup 6 0x38409983e3015200547d940e18272015405d80930012038483f8015012a03bc1f581c70499038602a8da701c20e2404a40e1827203820a2c8c9075d04e66eb809300aa3a9a05dc0bb052e025406bc093038502ee06b80ba821b04c40c640d780aa00240209641012604e41c940938012043406b8093002a068a049c0d7012605a206bc09300aa035c1f186a1002a05ac7f740d782be051406b8093001205c4086c10d29a105c609b80090082058c077863682c7203c04a8ad9002a058c637415f81260024020800102bd0516049805500121a940b8800104ba025400a8c7117f20514086953482e3402406b8093001201041f580ef02bf025400a8fea81af035c354813302d6331403140d781ae024c5b0813101c3002402088c9075e04841e040d7812a057c049c0090c4e1a6c049801b0f5a149c0b88e5b0cc2031407081a90f8e20143ff81b3038a035c1c883d8838b198403888e281af06a43758055012a1cd405881c507ce035a070c69b0126189c29386611cb61eb477e934481af002402081e31c75024e313916903d60d3434d862700aa024caf2865f01ae01b40ce83fe81af189c04995e5035601ccb268627012657940d5807301c21a6c33096ff069a002406b95950d3637143e883eb0dae24c206bc69b00aa0a5c40380d7012a24c40308efb1ee1038604996ff0c4e579418f80510d36197c33081ab03d60d3402a8009022a02c43a2822b204658846db974909aa0bec3e1829907d5024e0f5834d0d36189c02a80091a4e19ec06185f3010e038406e854d12ae2cc429688050126155c0e8805b110209cc09e41d1a24a21c40e8873483d71a6c31381eb0166583418f886e83d7189c8b441c780120e420e2c05b064253e20c0c69b0c4e06ac330853309f206020e1c0550cb1068e6eb809482d301546388c731bae20f404a406b8262025202ac06b00aa02540afc015017700247f5804080ab015449c8725017649e4484415d802602a209fcc410dda311209cc00901cf232402040bb90fa07aa05bc65f0cc2148c39a406b817602dc004862722b601ac073815d02bd039e313869b1cb601b403787b10a3e149c27d84f90302577c33d86770d2a039c3578b5d020217dc3b4406b8c4e456c05d80b700d601cc0d58139027e057e1a68ee10c0504fe313806b00e606ac05d8009008240843d885230b360cfc1ee95df268a020c0808d2724f250d209cc0b320421ec42cd95ac80d7189c8ad869b016e0acc035865d1ebe057c45c834d09f65672035c0b70c4e1a6c0978453056601c4004806b244a22e41a6959d19e21b3c28087350cf619dc24481390f0e2372035c0b70c4e1a6c097844708a61134159807122b6002420490211aae04fc035412f8566105420c88b9069a56746788501047d02ee822816d025e0acc05d88b9069a1a6c4188cd90b36396c03941198cba3ef42e488308177411409782b3001240840b481190d3602ec3854169816e05a420b904502da04bc159819d00e606ac09780b7208a0acc6c7809502d2105c0ce80730b9e4fb4375841f02da355c8108009008203140c180dd0cae3a545698e1b0d1e493c4ef83f92a8105a6097904502da4084159815d016606ac039412f816e4114097813f11725f3c1a6413fa04205a420e412f816e4114097813f02bf4084059841c827f04fc09780b7208a05b445c833f069a20e427d865d0d6a4d148a585ea827f04bc05b815f208a046c4198a952886511c45c87b101663a52097c13f025e057e2e48834825f02dc09f8b0d025e511c08d413fa08a05b432f86630d621ca492a412f906602dc0398ea1208a05b400488b90f621eac7f181a300d701ac39a40b7801202dc207841103824084097816d02d202cc8118d57038a070c0d1815f027e1cac16d893482bf02dc208812f02da103c81080b32046355c00481c1038a070c0d1815d02d2071c16d813302be1cd20d1c1a30cc61ac492a41c7838a002405b8411081e4084097816d02d202cc0e081c3106a056e2d38af90b92198a097c0b7081e4084208915b0f6618a412284ec816f02dc313915a816f02dc0ad800902da07140e390210f62103434d84b3038620e427d85010b42494472d866128de19ec26e81eb0ed21e1c09788dc83d712a42538010838f05b4301903f00aa12a42538083038e24040f595e51a4d07ae2ef80a0838f01540e3872483c758e4092406b812a05b4356806113be01aca06811923ca1b820e3c1c5001212cc0e141c58012010424a83c083571a6c8e240b7867e40840d58445058247ec05b81828357189c19f90210012456c77e82ab0306030c0e281ab038620d41598403023d070e39392b6835720bc25b8a950b92171c331415b80b6015605480090027231c0204009868a0024009862902b60154810915d02d218b46ed808280ab004c0c88009035622d402a41ab80aa0f5c1e883cb00260c841a280090c5222f4358888100da1c340d587af231e05a456e84a10455015602a801306420d140048629117a016c0e186b111be2204038916315be123c0f594470af9070e02a83450026002431488bd0d3637146e0811524a2198472d94330386071c2818ebb0be6250c574911d114e0c5a0e3c0090026056cb28946f0942384a0e1c7af1106252a0d5c01303230c840c6c65901290156009800907aa3714403880d15d1) (q (ReplayFast.packedGroup 6 0x4e6645893911b6323414b8c6b0262324449c883b11de323c3758f551192052a014c1110256043c001800907be00a404a829718d643d46878a011b0a253440786468053000c1ea8009002a31ac34d8139101a3d1c054838d005104e600195af0223098c095810f00063114004800b119a1edc0008807012a00542138c6b0d3637146db8f8d1ae20e7c487804107da2ff40188a051436231c745834b00b63d1c648847b157a2adc25c89fd1aaa0d641fd8111059a2324127412b825604e40a0813f00b603620a0c12b00062f0c9a5813f8006127209cc003178604ac4668c8d118a0d2c49c908301cd04ae09c80031786025400a8c6b26aa08e4095413980062f0c04a801518d6135c1eb81cf0272014c0de413980062f0c405919f0257467480240ef86a6000c030869b1c36232472b804101ee03bc0868c4481df03bc03088c9008200440018035025503be03088c90082004448780ee825700240058c9117d240146308c0501ca26ec0188095127203ba092c01100060e7c1a98999154a205c516403580b6015c0308053000604ac0de81251272025401a8bd317fa2fdc5da86f1174904ae02d801100062a940b180d9927201760018009274d00d6004800b012a109c34d8e1b0a160044001805d14362a5c09580d911ee06ec01a412b80062472092c01101dd043607a805b00ae0184008982b00062bcc6268bd9187e2fd43038125012a24e48828f5501de43ac1a9807d101e310409f804508be034405184011dd2294c10b873d0e82075c7928a3b02ee4b2207ac05b00ae0044001890f0fda116c70c910506a61ff434880ef2aca0344376898081df37046db88b5102d02ee030831500a6000c87083cb0022016c03b81630c4e1a6c6e288170f7e3cca03bc3cb1272370446e9011049a0cdc334932480c3004402980030012002c6248c8d17ca329ca488c5d0c0e0c6c03080bb01de30048708077178e29bc1de945903b61a441ba8b29061e11d423b933b26720b240c381a70e7a3c7a077c00329222f946468c490012002c21083b1214657fc87f8bc6817701840018011194e5244646982b0012002c50e8a1b143e27f47928aa900fa01dc6008dd90062266409a809480ef279c4de806118ba2f940018c8d1892004402990e107962f1c0a083bd03b61a440228fc680c331740018011194e52445f28c8d189260ac004800b119a58bc009834b000e205c64c8061143a287c4fe8f252c7a21345549235012a217c5e387611d01018618d8009001642348dc8c01246a2f1a008c0090262025400a80110ffe0184637869b04a602a4b0494d1002a31bc34d80032016002400589991bfa3004031d4990062286a030c01102620254019869b04a60c52019c015000600240058c4118d65ba45ee813718aa3f543f48de5157a2b0456189bd147225ec4b888c900822a945df880f077a01149f78ab1025100460988095002a014c0018009001600446208c6b2dd22f7409b8c6f18aa31b47ea8de5157a26f44fe906711922fe402090e107960cdc5df80f701c90046098809500a6000c004800b119a1a6c0089019006631246468be5178e31741de869100c20d2c0d389411e1638b4020406183b60ef4004800b20f23b4c50e86eb137a23a2019c03309063702019c03300230044098809500060024afe806117fa30049dc805b00ae23244a08d650082370455e83d71a5e26f472b80f701e901860088131012a014c0018009001604940188a1b00c237044a080a908ee231481b81bd293101860988095119a018402088c7069602d432c40618012002c0988095006226ec092800307ae34bc2858e5701ee00d4031806117ca2f1c0728c5c80c72f8c5e280e518b501861c08131012a002400588432402501c55389411ea900d66468be12402322a008c131012a000c487838d2016370446480411a5e395c493838b085600449b4865880070f8c00a8003121e02ec62086ad00c2312446e8bf500670f2c073400387c600540018033006a2fe435083e3002a23946e982fd1f1500d603083e280670f8c00a80031882062c00183e3002a2f74004800b1882109c09980a908ee2bec47283510066315401a8bbf077a01140318c73109a0c6c42a87fb1bda130c50e8a1b13ce37247608de510a607cc110813713ba015c37d856880c7000c1f186a102660d8ca68403580c625649e040038266000c01a896329a100d609980a907c601849d94003800604cc05486ad00ee3e34009400381de04340998b45000600d45e940038012002c1f1810d026602a403b8003276503be03b80ef0ad5043603b81330152004c1f180ef024a2fd2077c6270d5a0cf46fe83cb2d1501de095807707c604cc070c5e3015101de35683e306e2018403b8e3a816b04cc02d80091f3e189c34d80b5052e0384385887101de06040cd865b0e6a386c2e4902503061ec49f340ef8d36201c06c815681c30a5c9aa84ea816b0024313869b01c21eac06c90fd1cb619843e681fd0eba0d3c05a40e18d36189c07088170f363714275818107d60d940c140e1826636ac4a082c281af07ec45640bb82660f8c48b80a8812704c483f406b84e20c7202acc6f19320054035800680130154049810d001253440af8055017604e406b809501de03840048041127237041f58da71192495a0afc0930012392c02040e18012) (ReplayFast.packedGroup 6 0x1de9a5805480d701541f08003047a28b435a80e91992014c14785bf02d201ac1bf816d26324b5c05b405580aa01dc1ef80b5010e02ec04b82970fe5025e01980b5010e21ac02b80290006025c376906d19c9025e01980b5010e41fc0148077006602d4043886b00ae01549af8919012e1d0439e873b07be02ec03e8015012a24e4740941f08c63a9446e88f12e9e0c2443180730fae335c2d88785041a03b46308f69193903b66bd8f69178a2c1c9358a6f14e229447928645019e1aea04bc07700aa0f7c05a8087017600cc753893920e601dc02a83df016a021c05d803310d600a49af8ea712723a943eb805700060024005907f012e116c3fe8937075632740208515036e1e1204bc0290066015405a807d010e01dc1ef80bb10d63a9c49c8ea50fae41fc46e846310c601cc2d880570012002c6bd8097028e156c28e40978c0e3b3c5378a6d14e229444ea8f25012e3d8c36486c722ae227464d81510b1e193205dc111025502d603b81312ff62a4411b408780ee015402888072f4e0a6a03bc05500c2015405d80e680ab0154402808700ee0f2c8088b31026e02d409883a6810f015440283df1a920c9c11981371f5e02d203bc0551e0e01dc0988087027a04dc08f40878262016ca32813e80ef013c02a803300ee03b41a18939028501de78380030012025403b805b00ae3bfc09d94b880ef000c0f4834280ab015464c8033031a00cc0c44055810e015c02a8015012a04c4073813500ee0c5209ac3cb0e71021e019819080ab00cc35f80e700aa1ac47168dfd101658cc18a4055879600cc6388c6d016a04c48294033810e00cc0208feb029600cc020802900aa1a1c3a14055810e04dc09a814b0066047c020800307225ee40a28137023e015c1c8813100120104a68866b02821ceca0f890508de1664464873b026e015c01486ed18922f945858055194e2f1c40e945903e2287452886450c82033c064821c828300a437680090016039c6248be5194e2f1cb1789751da904d601980411592052c043813700ae00cc0208743026a0104004800b00520eac4648060826b021c0a58029026e00cc08f81310012002c0208003119a31045df8c7318aa578c463834b028224e46e18b34823f025409f80151b3d00ce004800b010e04dc02b814b0052000c08f935f026a04c404a8ad9002a5ba46378c41177e00cc21381db2ff63bdc0afc73f015104d608f8009010e04dc0a58029000604d409581411eaa243c49c8095002a5aec6208bbf18e6315475e8ac112f60dd20a0c6eb1d3e2b62095c13700ae00a40548141025504d608f8087026e052c00187ab2f8e04d40b141418dda3e5a095c029026e015c054873f00060e344918f96823f052c0438137079602d4098833d00121ce48048077066e54a40858615169102d600180090016025456c80152dd231042138de5158625c439c8ed710163b62043c0871a92189c7fe811f016a0504a68411f810e3ff46a49528816b052c04386b1016a4c647d285470b3a350a05ac0870d62189c812807f0296352478380032042060c33080b5023e21c402d81150255047e0049409023d02d61c89460810f052c05a8131052e189c09a9025102e54a40c08dc506ca021a05ac15f0012052c001869b1b8236dc71683df016a004405488171d0e168c09d805682bf000c0af89612c5a0444008415f82be0f2c05a415f9282000c0af869b0012237c0b88817045e08940b681870cc2197c8da85cf2aa5061e1b5865482e3016c00487ab045a1f14ae8816d034219720afc69b0012057c0b88969016905de3a3872682e303ac02d8009297e0da4235902105ba194c043415f8f4e0dec1bf88bb02e1052e001800907c2057c0a5823d145a1ad407481a91ab224e401c8053051e16fc1bf816d02e352fc37a403981d21ad41f08a2d000608f400480390aee48bc1bd940b0cc9052e0af83e102965f248cf97d11b4e37fc49c8095002a3e020a5c15f2696025400a8c6f246a1aa4019880d05fa052a0b5c1d90a0d05a607490550b7e228c0b6965e82bf002405480031be240da0abc3211f3a065402b86ed1681052e7c08da68277025401486f11e0e01043f680030012002c77f821f0276379209fc095002a000c004800b2bc63ada095c095002a00a40018009001602a44b088d91b6e2dc46208ed3177d00a6001814b192204fc0958029021e23340ab83eb191a23141a5805b02be243c3f68f55191e20ec6458143116a01720afc8cd000631140ab802917c2052c6488c8d118a0d2c09f812b021e0fac1de803502be0254426904705a2322a0afc13f005204ac087815707d6000c0a58c91188a2f841de88cd191a23141a5803512723d540a18cf682af04fc1e5800309ad052e00180290262025400a8c6b093a0506a328010827f000c24e8003028237044a08939192202548ce81411b8224e404a80031282324431380290256043c8048c8d01de2324020813f291d0506001802917c231146358015012a04c4648893911ba050409583bd021e1a9464688c9008201dc01a41418282000c6358015012a04c4487805b025600a40878c8d1192010403b805c8283243c6e0413f9b8a208ca944139909a0252014c00300521272088c003052e1a6c8e84029805204440018c45027200a400181110256043c04a801518d6371438a880d0fe5))))) (q (q (q (ReplayFast.packedGroup 6 0x58a2008c015012a0044006868300ae1bb40008951242a00ec4788041083e23243a18c0101a20e946bb401180ae1bb40008015012a25441f1800d01521cfc008891f21da0cd2008c0150999003600680111b9e02a2008c0010022003462a8015012a34f4000800d0022315400a83e30052203c5de8013012a4be402b8c590dda25445fb830b074a2602014d2150001004e0008011001a315400a80950082254401d400d801a004c02080010d4a3de2009c00d002600cc4058029000100ce00089451b59004e000892d001b004405480330026000440280a91aba0032019c011015240dc352800107a24f7c94d8095002a3e2a008c0110066000434786b1006a00041cd806181c2025201ac00101521ac49ef903680671ac40008f7900821a3c4a2895700533e7c46488be8023000434d80111ef229f4020401f8d36189c00083db151e03ac6e287bf0eba02c2008c0a9000200444a8895b012a318400f8dc5118a462200fc0010976231c85040118d3600046a78012800f24cc04a400390a218f2000c0010082232400f8007002200cc0148003026e31bc6538061053a524402b86ed0d523484090815f0a6d007e03180010082232400080410012002c238869b000e0044014801f194e018449b8d2100d5007e0198c01000e0184014801f006a24dc000804107420024005842108e2189c34d8639000e233414b80950062286c463900f098a0d2c02d80570de23594b1c8abd156e008c06289fd1aaa06ac33089b70a66054c27786b9193100d600380010082004401480090016369c8028be90302076c14b80c50fda34ea00fc00704c60182003c0330012000402080110052002c01a801f00c611c4c0e80071b82050c1f58da7126e01dc6008c992c062f9203bc00101cd001e019803500020104003801f00c60024005847100b6015c0088029000624e404a813b1c761bc46d382830e9a466a031c0011592010200fc00700b600cc00f8c41002a036404a401f806a001c02d8057003e00040208009001611c40088033005200543788c7317f21d345ee4035800201044a68095002a3fac01480090022001c4a687ed00660254afe805b00ae3594561897110220004020800326a22324695400782ba000600880330012002c0038015012a018c00086a5264600d405485bb225e23146008c4919322f94b04842107620c6caab4035800e18e409b8015003f025401980d88003018c0148033119a00040308125003e23141a580350219007e00386390052000c0008aa526be00cc092813700ae1bb40088009003e002a000c007002a025400083d50c7204dc008803301b202ea031c0070c7204dc00a80950066018a02ecccf1209007e4c99004800f007c637807700ba007c00880330052000c004800b18023124a488007084201f45e381db0766021ca3580b518b9021eaff8e251bb101f63138011039e021c03e881680ef007c0088003001202a41c6960900d6073c4cc83d7010e044440b406b8066300400880030012002ca4c8a1d143627f40188095052e013c03086231bb1017600f8011194d007e008803300d6153c00f8077062a01f402e809718e5017618a807700d600cc05a8bf900ba310205ac54f0066007c03e8011012f1a6c14b8f8d0fe50176014893700d6181c2a78033003e01dc18a807d00b6000c004800b177e017449c809515b200c4536837480bb00cc03b831500b660bc636805d027101f61ea81030d52335485c81f511b901de18a806b0a9e00cc0928011005203d408680351b4e03bc639406b802200a446688c50696025c03e8b3900d6243c49b8143016901ae00888cd118a0d2c04b807d167200cc001806b010e013c1a9862300ee2fd407f8095127202d67aa903480d7004446688c50696025c03e8b390d4a01aa03bc6a500b6015c00880330006002400586270bbe021c3c8804f0c4602d404a89391eaa1304a0f88ef0dd61cb438680e306e6198428580b717fe2f145f18c9b084201dc50e8a1b13fa27541ab83591d1a02aa05bce89107648045f340b5802200cc0148003001257f406f8d6480fb00440198003187e116c03e409780220f5439c8c5518c21a6c14b8f8d230e0252043c003039e06f42b78eea80fb3184092803480ef311c210829280d701ac3cd8939100a3d547ce406b8066004404a8fc905a23f3a031c90f00b9015612087d4807324dc85140118072015400894d107aa0442008c00300aa0e3405480390262025401980090016004446294d12c1230040e780628023202c008405580721a6c01c94651e8e203400840398262025400a80330006002400588cd17f204dc56c96e918de31046f28abd13fa23141a589410072047c5df83b300aa094c4bf895e80ab04c404a80151882000c0198bf92dd204dc56c80090016379455e89fd119a31bc462834b0072047c4a086a52552004201cc6a9128204c404a80150012002c129979d2e3e31b2019c05507c200ccbe4937b002100ce02a83e100d6467c01982e9007100ce02a806b2fa20f848cf8dff006601dc00a8095127205fa03bc05507c201ac8cf80331f3a369a035c055246a01ac0198077012a00547e4407780ee01ac02a80031dbe2a941c8407780aa201c03b890f1dbd01de02a8da7005200cc035813700ae3a9c03e80090016246403b80a90e7e39b4565897b02ad) (ReplayFast.packedGroup 6 0x40745f583bd00d6301c02187670eca1a34ac84043800221cc649803703aa313c02c8bcd03b61eac198893b197a016c830883100c201944578801172a243402195370d7a5c1c33b84a902261a32035c43703264a0c77b4065800221cc3d58331127632f401b8c4f02fa0bdc16c8d4b06662434032846f180e1e241d9819280c3016c2e285e5114a01aa02cc7ab10e620c40be80591002016c01b80610b8a1794035c7df0b4d018635388af05ee0b64199804d0b02160c2a48af880b3000464987ab10e620c402d8c632776016403086810d0631d43138119160217b44fd405982fa21cc49d8059131901860098041800257ca009c001006e313c0ea887300b6318c6498f55127632f48308013121a4f4c85d8c3918ea109c4758abd14a2190428597070209004e0008f55127632f41c08037189e21cc47c8b170e76352c480817b05ce0d245f58c070f1223ac77b83b100262af40ec81d3143629b44fe87030ef217f42e185730a7a284c214848d25e500ee00088730076324c340804118c6040c34190af18ea42ec6a587651d7620a2020c0010d0200ec439860d03aa016c7aa810302ea24ec8578beb197a15242a390610f22038c4868349073a429c6a58c0705fe0e7c4198cc30f56299201ac001180e24ec48788730c1a32f43c4805b007641844758ab7139e2af44fe801314da286c6278c93162e222c02b8bcd006a00241d981db1d1a1cec2398d0905a616cc363403b928e12c2009c00100b6372401883670676004c83088ea806b0004306805b00ae24349e9890508de30e44a38008805300049e34019800253240008035068a12941ce80191f762e6417f82bf00e201b416c9525068a12941ce825b1d260b7c45b87ad0bb6020c43c93d30bd222ba00cc345094a00d41ce801904020bfc205958080330004a928345094a107401a839d00b600ec00c825b1a96006c0fc802925d21f3c04783a30cfe19e42b2854c80330004130890f006e003401a803b031e0cec0a6841f068a12941cb839d00b6024404686ab060e0be400c930d27a602cc2d7873b00c2010440088a52b2a153433d868100d60f2454a86bd0ba21bac0b0811719261b745e6406b8002016c02b83f11dd64e043a488ea808322bc3e785cb0082187c2b1867a80c30db442e40418b96415c30f403b868a12941cb839d139a3a4c12a827b0f9e352c986867927a619fc2b288791b7d00d6252834500b600d41288414806b000401a84a5068a016c030809106060bfc17b93d326123a8c020841709be00ec30881090c6219c433a81030f5a3e0c1f885ab1006142429096d48083000402d8345094a00d4030830327a60bdc048960d037e1eb403785ab008219c433a85090a42565430f88af2a49018e3d684fd0f990186ac082bf00da06fa01ac4a5068a016c03082b5006901866a9802880a7271cbca877680830cec01dc0012a4900d60068d4b27a6042c0418879022e00ce000916c80531054143841c803f09fc1468ea2803b0d3443d4015852a20ca009c0010c222ec4494401185721284096400d80023c62005c10700ae045c004c0011926313c5e68c07197a0ecca55400788a21e8a000c0130016000400880070d36162404a8ca70012007c8c240098026002c65380010022001c34d8589012a55fc05483db1b8a189c41e8ca5001a002442694cf19321efc3e6822d080d00360008011000e1a6c2c483db1b8a189c00589e1001a153c038806d08ae21c495f870b0f2a5d6440b40098026000400880070d36162404a800b194e00341ed8dc5107a3294313854f00120054398865b102e46d405085bf27cd00560008011000e1a6c2c480950026002c6538f5f01d601cc297918480270004008800707b65bdc18a400b8002004461a80078002002c04a8015000e25141d44007800e3b7c008400b800224cc0084007800200440038015012a34f400880130002001c00a80950112065c0ae400798de0c540008011000e04c404a8d470451001e0088001119a31cc005834b1f3e31c441e80068017004c00880010016025404481971f65002e009869311f200342a780bf18e62efc6358afb101e0044004800b026e48f45378a6d109a20f442a8853147237246368c71237e1eac2b097c7145e2f743fd84f0802700741f140118022004c09b800112b641ec006854f17e5004e00880090052004c07d803310da1b4427440338022016c00092f900c100a60088137001a153c000869b00262ba4058811507ce386a009c01100b602a400081371b8a0f4481b40118022004c014800d0a9e00049af9215006900460088029000200cc01d8095045200d201dcc6f000214940494033802200a46378001006602544a880350076039a01ac011005255ea019c0010012002c18a8f9f242a1264562883d18e644b4073402980261dac02b800d0a9e0004004800b0d3600a4054873f00660f449ef8d4f2a46371404a890f0de200d46008ca70062181c53690c30efe2f1c0e681031dd642ec0a485f300a60a140ff88750ed100d60148314806701041e080298d3600342a78001128a3acc7cf8f791b6e386c020870b121623249f48253194a2e1404a401380220004466801318d6323434d87e7069623247bc8040802700440008133015226742458c6e802300541f18011191a0c5400a83e3000202544a88c8d0076)) (q (ReplayFast.packedGroup 6 0xdbc06140a5801a029408b8012814b21340ad4059819e029200bcd4b067a06b47aa80170c4e40848ae81830212030c140867f03821e4425288ff0bda02ac0368ee6802f43247aa8d4b12fa0cf40d6805910fa1c9c47f8e470e2e042c1cb83c70a0a096c133801b0f66080441b813500de07bc00b817680b343246a5833d121a4f4c3c88059116e124c986883115ca0ac42cb80732aea5aaa02cc90d0f224f4c19e915d117a1ec4084867f0cf215242f680590c163b9c09280db1055057603f806b1076004a0adc11700d505263778148813f06b42ef81070d321e441a3890d1a96576c156809f0269055e49d835503c9054e98681131efa3c520a5c78326720526379864c828f045c02141459a96042c08486770a96020a0a1c5bd113905065be8305069104ce49b8132802b411400a41198f5a046209fc6bf0e69005e35f8016827b1afc0d8413b8d7e1cba09cc6bf0b5904de35f85aa826b1afc2d340ab8d7e05ba02bc62f00ad008e01180aa804b009411a41338d221b02098c7f51ed500f645d803c825b18ac386412b82da1b82092c3c90ebd04860128706804f009c36d411f8b0e541208dc4971cb9046698c81c8822b1ec41ee41118dda3d8a086c627063d01d615d8074820f1cac2674105927a116207fc117011503ee08b809681eb040c136930d20c61a8c2c382570d1203d418083091172038c280883881eb040c1e9839881df01ac04a80352592016a076c7ad0f5e0422075c1030d11000600081d481d3000410c40e7800205ea015c00100550386000826a81bf000434240d980022302064c001290902fe0008788817700049fb40b78002246a05ac001298502ce00094fc81630004abe40af80023bd2056c001239102a6000901c814300041f8409780022faa04ac0011925022e0008b16810f0004627407f800232c203dc001184101ae0008cb680cb000465e40618002259202dc00118c5016600086bc8097000463a40438002301a01fc001179900ee000881a806b000465440138002327a008c001198d002e08b800100160194030806b097624a4021805b00ae222c65e8c9f20c200fc0498f55002230e402c8035009600ec0094011801621cc9e980111a950166000803f001630e40498f55006a05ec85d403f8002016c0308065197a41840218c9f1926002c035887300ae222c02c8c390622109c55e8ab7158629446aa8971007e318c7b18c7500f63084238938d07f62f3415092550ff101ee313902500b60f1c19e90210212060c061839706f207043b8403f800232f48308c9318720c445618971097624a40258627007e1a648128bcd00fe4e34438940918420f1c19e956b030e0de2025c0010a9e324c61c8311158225ec55e8a51156e32a458b84bb18ea3c9c0ba8685179a0a440258641259a076c76a8511019e032405787830e7a291405285c30c2e0a8c109824b13410166000887300b21cec03d4059800221cc19f826100b601840328cbd20c201ac25d892900f6016c02b8d4b00ee0ae495a841f106a053447585851c021b2a005c00100ca018403584bb125221cc02d805700b20244046868d2b7a002c486873b010e0ae408d8833106a107c45c87b10b0a4ad40a680b302b62b6436589a71582045c4758cbc810f000403081850002002c02d887300860184032806b00b2243439d8093011602541a4890701220234ade868d097624a408b8cbd18722fac5e68311084e076c5608ac31dee25ec4b886810d0a4074043903b165201fc3d885fb061a38e443888af0ace16e204ac0010e46000425d8929001a588c55e89fd022e327c3888c388117000402d805700c2019404586f11e31022e00081848017000402c809110e60234ade868d00d612ec03280610086016c23784a726da12ac17d83ad11721ec42d394bf0b8a3d844578901103215b4b7f95e507de0de4005405990e6352c486805901161e44049c0011e4d022e000806b0976010c43985490bda179c40c8835115e0b6443b4059800221cc6a5805900f74f4c793405980b221cc6a5890d00d612ec03280610086024c25793991e8a022c539943f116e4c3450782b110620ccc03d9141115d024e439890d00ca0184035805b00ae1e4404a80930cfd025603584bb10e622dc986849310620ac42f28876812711bc04a4059800221cc6a5890d08de2414032806100d612ec021805b00ae229440c805900361ecc822883310622b94103820100f6024c04ac103022e01f60008beb179a0ef403e409380b624343c8846f00ae03cc1cc839f022e01f203dcd4b121a11bc02d84af27323d1404590af0b4e1a9c03794bf1bf2002a02cc0011032352c486846f0976016c986856d0cee022c353869903da020c56c872f0bf21684084960d2bca12bc08b8001202e16842cb84bb1252324c65e8c9f17d62f3461081db1a4a064c603841f00f60162044c5490a8e1e4445440879e6600d203ec001192632f461c94ab179901de6a589011f8901ae0008117006e313a032c87303ce24ec4778a2300ca11742348cea80cb24ec477806503ce21cc02d819d08ca0b8416e821110661ec472c883480cb24ec0f38873142a23c447784691eed010e0218061928e21cc0564059833e0922021c11700021eac439883100b6324c02c8bcd006e0cc40ea8c4f1276076c65e906100c2019445788011006) (q (ReplayFast.packedGroup 6 0xb8c3314023a7d2021c003803f03b6189c39d8d4b0f0212ac53794a513fa28e402185590766142c01188bd01da2732011c3450dca10841b3400781ce42ea002c07f006a00240358861107e2104014803300ca06041a581ad00260254045804b0dda001402d87e30c0e1a0c003810f0046021c0008093020600dc6b986410c8a142c062803914de29c451c8f250f4a025c073826d14d24c34021867f1d5e14ec8a285608073218437687e30d0600dc54689d50c0e20fc420860105223b3c3c1873b03b20e140af816b0a7a2a6455089c514722a1c02286cd104a00e42af87d5048e011a01cc53b0fa6561433f82f50f8e22ec2378e93007500de3038a6d152e18041a04023812624fc4be849b00ba2c441c34007835a012c0358035012a022c01f80071baa34f4225804311920d9c22f807b149a25f44e78188800f00fc04a8607035a012c3768035010e00041ba8ba514de025c528845f013a024a002c02903020d2c0d6807f006a00240358841107e025402586ed10c200cc032808b0a9e024c4648007004600fc06f803912fa021c000803703b61d0439e805300ce19145268a5314ae35cc5418de11386280c4b88a6d000a1e0a033c1ad0e7a1d0401f804b0dda022c06781190a7a158450d89c50b8628bc54680450a3216443664053835a012c3768a5d14c229444b881190c8900e602581ad012a01fc045873b006e24fc69e80b900860d9c22f906b031100de04a804b0dda022c0438001007205b453689d5006d008e04a81ad0dda01fc01a806b10c21a9c08180e50e76352c07381410d5612ac04b8043261a1f9433d853b0a8e022405380e3048242a40b487d5010e2a14545831b1c3e27541af90db0d8e09bc2c88120800f024c0c0834b035a01fc01a800900d6210404a804b0dda00cc032800700a6039408186a7035a21846a580e702821aac255809700864c343f2867b0a76151c04480e3048242a40b487d5010e2a14545831b1ae6387c4ea835f0c92436c011826e80a702540d6804b0dda022c01f80df0c8229346b989cf14da1b240a6803912fa285c0c483668073025404380011da9001e01a88c90126153c0148181069606b403f800900d6210441f809500961bb4019806501161cec3a0873d12fa021c00080e5007e037c0ed8641149a294c52b8d731bc2270c501897114da1e0c08c8a83000b226444a800502f6001c21a8e70800f00fc0ed80351192024c1a580130086027419e8097077a00e4a2c8123083e1094237806701ee0d9c1ce82e700a6096a002c0df007e0004043806500fe21840098095135e170c00283250086027419e8097061e0ef4a2c824706ce09bc2378007041a099a002c5c3146626bc08c803f03b606b402586ed01e64b541d98ed101f23ba4002802104ca150c3ea40f3807e022c04e80f3012d046601f804b01160344067809d0a7a025c2e180f3861e110c01c40e58d4e040c0be80f30d5622143c8890c808b1b149068154806f1b1c36485910a3205e44b3400983020d2c01b8181069600a402c80db00ca01fc424884b0126189c0d680950026036c03286f10002021c045801906ce0c4455e8ac113fa25ec0228803054a0bac710804301c604244e68d4b217619e401f80090d02076c1d98fdb08e646bc4ca8782808b025403286f1010e0d9c1888abd137a109c0008035012e011402180ad1a12083490588a100b6038c03e803f0012028498580e480fb3bacb0990ba808b025c04a80650de20d9c1888ac312e22af451c89bd07021e84038803f00fa02a402d804508ea1fa49f7812881b724ec06d4059806a06041a5805900ca055c0b84059805206041a5807f109621240b780431116004c0c5804300fe212442588e5012a06041a581ad00961bb400080870052004c045809300320d9c1888abd158229444bd8119030e049401f80df03b63b5432287830e7a0162092d7a70249046602180131b36046404e418b812a000404388031002016c049818780961a0c04b88e5035a1bb41c0801906ce0c4455e8ac1158629444de897b12e21904148850b1c1a049401f812906ea176476a416f91ca02540d6804b0dda021c03f801301160d4468b8ab7139e024c00c8367031205bc4018801012e061c02d4189835a1bb439d8d4b0d921b1c8ab82e702a208220b7c0950096021c956803f020610dc1a88001002605bc04b80ad030e342402d820d0d4e1f2445b867882df02540258087255a00fc0818d17157a27f452884370002004c0458e2107a605d4986805b02de1904757850b0a1a1b643e382a7211211bca6b4187812a1a0c0438001017e02b468b8d771a122af406980cb14a244fc090418583b6457c59a835b14421b0c9474183883e1084bd48042830323e405a417f8c4e42d20b8c8c900f5001e003845106f20ddcbca8170813b004c0218233078e027209fc627003229ec9e985a52b0a17d475d40718c4e1a6429691a51c1a396c23085b900e204fa0bed30d217219e46dc82bc82f721041634171896e3d2c06b416f8d0242e2014c029016905b6376909d1da905a61cf83b7214e00fa0b1c3b7007d0586462803482bf07640e9826881d3053c13440db91e203a44e040298f6e00a40ae808d82ae024a037c4ab294a0234048833d035a21fcade868d117a1ec40848943073a0bfc9508835026a01bc2e480ab11ea) (ReplayFast.packedGroup 6 0x12c341805b01be1a040098087028e01ac008800313ca024c0ba8103012e02b410d831b04de00141208089001742bc93c867c800700d404a804b0d06016c06f8087028e29e40498175005e025a000c06f022e001c05a800100160162000c117002602d40d6806f012a001c02586ed0002021c00b814700d60044049884f004202b41d980fb007e009c51b8a6d02ea016c30380030f05009e08b80b5002e051c0438021076600fc05680fb000e06b4009806f012a024c0258d73022205d402d4021800e02d40d68017028e045c043801300de0254008809300961bb401389e5143629b454b8071012a01ac0d686ed000218040438291006a213c045864d10a200842b0855d007e262c11186bb01de01240ba8097043609da010c6ed03b6034405188ab1dd20b4c10d8020804f02d400381ad002e051c08b8087002601bc04a806b0126012c3768d731c3e214401e911b0c8200b4013800506ae07c420f842106ce0d1425289c7173201e403a82a10e4e20c40fb87b10482090a038c0d3086a35da001c5150262181c001406f816a045c0498055a1920012023ca51133d01061e38233010a2df4a98403d8df25b4201bc7ab288611542958081027a3942017c21b0c7d00a60a186091139001e00380090052002c6ef80d88053001c0708953016d001e05a8117000e0014023807100f5001e08b8007016a036c00487ab21fa00dc00380090f5602d487e8627002e00a408b808701b601ac01781ad06ce010c03d834f00821a7402a872b056e00f4b7f961480ab00a408b8087002e010c05a81ad000e036c0358009005e0d9c03d80410d3a0d3c3d590fd0c4e23d44498f5d01ba015401e8b95124900be3d586270c06149c175811500761894017980711ea166ca21404188e2108404a805b0c0e00fc0548184806f038c29382eb006e00ea017c7ab035a363c39582b3277a5ce424885270269001e05a811700da024c08b8017016a051c043802f07620ecc04b8007007d00be08b806b0126005c05a8147010e00bc1b38421005202540d6800900de286c53690df00e2010485d8eeb00fa49e4281876280e3189c8ae8699013e49e48a187268083025401f81db0116016c054804103b649ac0a484ca80df024c05a80090052005c0d68147022e021c009802f06ce01ac313915d006a108470f89d320ce0d5c04b8007007e031c746806f143e2884792808f00e20b9c43483131a9603bc34c81450cf1023e0a896da80e3004c10a806b01161eec38985c30c2e15042c689a480df387c01f8e8d0842031c04a81db00260d5c10a806b0116437c265884f0f761c4c32686170a82163427b406d80160012033c47323e100e6150861a805f189c05a802f020e1a642ef803928863df48ad834700da04ba017c0b50012456c017869d00ce01bc6df84f90eca05ca037c69d05e619dc93c8cd880cf1a741ec915b02fe04ac72d8d8f11da04547be812e805f02d40048017005e024a01cc1072886177c34c943d035a015409b8067069a147c2a380fc805f129453d834522b600bc8109089073a028412b80391a961b7c9e940698b8e510a020c5fd0e7a1e0200bc1170082001405a806f002d019e2ef8b091efa352caf4405580e6363c32f819911e901360f0804c80a7049c00440518f5606b441b85d1082643f409d404f85720c8a026c1010d4e0cb2022c04d10124d6a011c7e50fc2025a004c117000b0014011803300ca002402580299bbe02d2004c63900460574019806501260014014875100a256140048045009e19fc05a8f2b28d9013e3a8930d0036089c3e695371caa014c50640458d3e0112004c0050126008c0ae803300ca00a402887510122023c00486130d3e382c33b8103261a015c0278069003615ec06a852b127a04e48914009800a008c019806500aa51b4004405d80761f1a02ac02302ba00140148751012600cc03280512b0a015400d930d1e5619fa02ac02302ba00140148751012600cc03280512b0a18e401d87c72a6e14c472a80538b96377489140518bea041405a402980460014049803300520192022c8091c424c3433d80ed1f4e0422014c0090f2251b2011c005012602d44a391db07061e4484d400982c20d2a002c029002606041a5800900660194002802300b601140204047919200d2022c52d27d2011440486e904e6033404d816716f20bac3e788f5055e452c45c95e505c6273425280d7083901169f4852d035a189c34c8071079e396c02280a1025a250a022c6991dd6151c0954023801200cc0328029002606041a5800527d20004043807f006a01ac43081ad0a9e008c54b8a9f15422a344bd89710126011403e800700760baa022c0950c0e153c41f8841011600fc05481db06ea04cc3c086eb0de6209c3a0873d11ea14f40a5841f0b860bbc2634023a7d2021c04a807f006a01ac43087a5012e024c31383cf004614ec01c87ad0a4e00da01cc0e3021227346a5867e8047153c9f48087012a01fc01a806b10c21e9404b8093000e01440548627000203bc18686070fc6008c01c850b0a4e15640718a35117a565454187c300aa0a6201cc093000e00fc31383cf27d2000404381ad012a00dc45c87ad01da561409f8ebb06ce023c2fa8183121a11bc01c8fe701861cb40554039818a030402183b321c6457a01bc6270f9a29ec1188d8f11ea)))) (q (q (ReplayFast.packedGroup 5 0x83401740378936000c1c390a904063b92017c7ab005e43f2000c117000e01ac0088021022e010c05a8627035a004404a86f1000e004c01a806b207e149c000803705da00ec0868699234a066c09640378c4e40fc293811509de1eac24a8639035a004404a86f10f6e022c029805b0c0e1f8c05480370e4e49e4429885511421f1c1068289051a342420f843d09c6017c0e681b914621e0c33f851b14de14ec9bf40379a1a013c04140018c4e40fc29380132862031473d841f000100be45080e2804320f403f40199d96006200ec3cd26ea006424d80211a962762000c7ab009e125478a81531a9624344ec872703c204046dc801d039629cc5ca86251b7e00040ac93bd00e5000e24d80070006040c97380eb2d8a4a446a58a7309f207840e585d700122e54369402dad1e058c021402b80220d9c021803f2512012a013cf55012500861a292ed0236453a000c00100a100660008018803f00040644017800202ea006c0010019005600080b280270004057401180020192005c00100c1002600080a5000f045c03680b4800b10f438480d31cf5000608b8001016a24fc16780048007040c001804d17520b5a001c26d0d4e4c3466a400180061a0400080b5035a001c0498117009601bc04a80df0d06040c02d817500121eac005854701121524772820103f20d8486a800f8b8e04d2001c0030022024a001c007022e012c04380010f6e02d400b814711ca01ac049801301b200243d58003001e279450d8a6d002a0b1416a82cb003e0e7c05683b301f6009c01f401f810e0c641628095035a1bb430083670042108401a8d7700ce130c0518357019611bc01f89f9003e568c04b83d3004f1eac08180f104da05d4073966527cd007e18c802b09de038c0819427073a025c0118241042e09ba00ac1ad028e021c025809506ce0054210881f0dda0364035808b119618142e085b726721de432081cd03b61cec526803f1eaa040c6aa89cf0d9a05340bb88330072243200ac4210dda076401e80d3029e011a007c0b5002e051c08b80870126004c04a800900060d9c21081ad0002001c02586ed1ae6387c4ea864108be142c01f86d321aa16149bc820d0d8e0d5c39d839f015a03ec081804501e25992001c0010f5602d40038345094a355c7f1801508aa000c3e38ec32a6e2eb49864003816a00043d58015094a0d147f18003002e06b400f803b006e003c7234015868a271c03c872700290086148808f1aaa29aa009c0b5022e0152008c1570169000e0008d4d21aa1eac05a8345094a22f403180031e2a01a45d64003817a0e747498ee4800302d400b800700de045c000808d012a) (ReplayFast.packedGroup 4 0x594738803e800b001c08b8011006602d400187530ed6001c0008017022e00440a38087035a004c02581df158625c455f8f25157a27f437b806b017e00147388d09007e03d404b831b0e9a132c0d2846f03ba24344e8885f0049004e08b8007002202d400180330ea61a5c78d8da302160ff4393811f01061ecc7eb4003822e001c0358011000202d40058f55004100060008093000e045c00880b50eae00ca000c0090002024c05a839f022e001c00c804b0026000c4cb80370029004e08b8095002206b43788007002600040498043007e00b422f809714a2007455e80b0803300040498009016a0e7c0788117012a00440d686f1006a001c009806b008600641b38031146e29b4013805b0c0e1f8c41e807f0f56355c07185270056000c01f80a921861e0c39d811d003e157c393853b04f900ae003805c804f045c00880070026025405a81ad0de200040498009073e03c400c80b1157a27f40218367085a0434296869900a6031404b835d005a083404c4001816a045c008800700020ca40194001822e001c00880330012045c04a8007002602d4049849b035a010c00880270f5600dc01f80010096037c13c802b083e00741a28f1500ee4fc44ec825b2966020a000c0b5035a045c00880950de2002400380130126010c00083671986)) (q (ReplayFast.packedGroup 3 0x130c2ae8029036a1754363401d801e003407f86f710be219c43488310b0a51fc36381af01d1002e0038117001a00cc05a800300163d5200dc009003214b408b8007001a00cc0128d568007001c00681170066024c05a801d00121eac0788002801f001c0ad40058f56001453d930d0226006c013800f175900060208000804f383400040258f1e000200fd7a7000100761e2800080330cf40004015911e0002009cdeb000100461788000800b015c3d580039e6600060498117006a001c0358011000202fc04380b5028e06b400b80130012012c0ef8abd13fa000c3a98015000a0e7c1d980f120c600fa00ac7530046) (q (ReplayFast.packedGroup 2 0xcc00487ab0029000e003800d022e00240198003000a0d9a001c007001a003c08b800b0ed6000c043800900661eac0098097063600d40118019016a355c4298855035a006c02586f71ada2afc55b8ac31e4a273c4b8801d000e045c00680ff001e005c44e8087084e06b42a780f100220e7c01f922100ce) (ReplayFast.packedGroup 1 0x126003400781170042001400480191aae001c05a800300120004986803b003d0016003800d022e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464929 : (runProg 6 (evenMask 217) (s2464929,get4 s2464929 0) p2464929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h54 h59 h107 h115 h122 h125
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464929 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2685,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z3569,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1455,(R Z4057 u115 115),Z1455,Z1455⟩,Z2019⟩,⟨⟨(R u71 Z301 71),(R Z2853 u115 115),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z984,Z3783,Z984,Z984⟩,⟨Z1544,Z4135,Z1544,Z1544⟩,Z2223⟩,⟨⟨(R u107 Z507 107),Z3247,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1150 71),Z3922,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1679 65),Z2342⟩,⟨⟨(R u6 Z648 6),Z3337,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1322,Z3988,Z1322,Z1322⟩,Z1850,Z2460⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u54 Z2703 54),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z870,Z3618,Z870,Z870⟩,⟨Z1482,Z4074,Z1482,Z1482⟩,Z2060⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2891,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1004,Z3832,Z1004,Z1004⟩,⟨Z1571,Z4151,Z1571,Z1571⟩,(R u107 Z2255 107)⟩,⟨⟨Z548,Z3273,Z548,Z548⟩,⟨Z1191,Z3938,Z1191,Z1191⟩,Z1722,Z2366⟩,⟨⟨Z686,Z3388,Z686,Z686⟩,⟨Z1376,Z4006,Z1376,Z1376⟩,Z1890,Z2483⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u54 Z2757 54),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z3661,Z898,Z898⟩,⟨Z1505,Z4091,Z1505,Z1505⟩,(R (R Z2138 u41 41) u58 58)⟩,⟨⟨(R u65 Z412 65),(R u59 (R u57 Z3001 57) 59),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1054 u69 69),Z3878,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1608,Z4167,Z1608,Z1608⟩,Z2278⟩,⟨⟨Z574,Z3295,Z574,Z574⟩,⟨(R u121 Z1251 121),Z3954,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1758,Z2386⟩,⟨⟨(R u71 Z726 71),Z3437,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1394,Z4023,Z1394,Z1394⟩,(R u54 (R u6 Z1924 6) 54),Z2571⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2807,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z950 u115 115),Z3741,(R Z950 u115 115),(R Z950 u115 115)⟩,⟨Z1525,Z4109,Z1525,Z1525⟩,(R Z2167 u122 122)⟩,⟨⟨Z454,(R Z3103 u123 123),Z454,Z454⟩,⟨(R u70 Z1097 70),Z3904,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1628,Z2324⟩,⟨⟨Z616,Z3314,Z616,Z616⟩,⟨Z1296,Z3972,Z1296,Z1296⟩,Z1825,Z2422⟩,⟨⟨Z771,Z3500,Z771,Z771⟩,⟨Z1417,Z4040,Z1417,Z1417⟩,(R u7 Z1976 7),Z2652⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2689,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z837 65),Z3591,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1460,Z4061,Z1460,Z1460⟩,Z2033⟩,⟨⟨(R u71 Z309 71),(R Z2858 u115 115),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z990,Z3789,Z990,Z990⟩,⟨Z1549,Z4139,Z1549,Z1549⟩,Z2237⟩,⟨⟨(R u107 Z516 107),(R (R Z3260 u123 123) u125 125),(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u71 Z1156 71),Z3926,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1687,Z2348⟩,⟨⟨Z656,Z3352,Z656,Z656⟩,⟨Z1351,Z3992,Z1351,Z1351⟩,Z1857,Z2465⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2738,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3629,Z876,Z876⟩,⟨Z1486,Z4078,Z1486,Z1486⟩,(R u121 Z2096 121)⟩,⟨⟨(R u1 Z370 1),Z2904,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1027 u5 5),Z3860,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1576,(R Z4155 u115 115),Z1576,Z1576⟩,(R u107 Z2259 107)⟩,⟨⟨Z553,Z3277,Z553,Z553⟩,⟨Z1198,Z3942,Z1198,Z1198⟩,Z1730,Z2371⟩,⟨⟨(R u7 Z695 7),Z3412,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1380,Z4010,Z1380,Z1380⟩,(R Z1901 u69 69),Z2487⟩⟩,⟨⟨⟨Z163,(R u54 Z2761 54),Z163,Z163⟩,⟨Z907,Z3692,Z907,Z907⟩,⟨Z1510,(R Z4096 u115 115),Z1510,Z1510⟩,(R (R Z2142 u41 41) u58 58)⟩,⟨⟨Z425,(R u59 (R u57 Z3014 57) 59),Z425,Z425⟩,⟨(R u6 Z1063 6),Z3883,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1612,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z578,Z3299,Z578,Z578⟩,⟨(R u121 Z1258 121),Z3958,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u107 Z1777 107),(R u107 Z2409 107)⟩,⟨⟨(R u71 Z732 71),Z3445,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1404,Z4027,Z1404,Z1404⟩,(R u70 Z1940 70),(R (R Z2589 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2813,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z964,Z3757,Z964,Z964⟩,⟨Z1530,Z4114,Z1530,Z1530⟩,(R u107 Z2200 107)⟩,⟨⟨Z463,(R u54 Z3178 54),Z463,Z463⟩,⟨(R u7 Z1113 7),Z3908,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1637,(R Z2328 u125 125)⟩,⟨⟨Z625,Z3318,Z625,Z625⟩,⟨Z1301,Z3976,Z1301,Z1301⟩,Z1829,Z2432⟩,⟨⟨Z787,Z3512,Z787,Z787⟩,⟨Z1421,Z4044,Z1421,Z1421⟩,(R u71 Z1993 71),Z2657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2693,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3603,Z849,Z849⟩,⟨Z1468,Z4065,Z1468,Z1468⟩,Z2040⟩,⟨⟨(R u71 Z313 71),(R u54 Z2863 54),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z994,Z3817,Z994,Z994⟩,⟨Z1562,Z4143,Z1562,Z1562⟩,Z2241⟩,⟨⟨Z528,Z3265,Z528,Z528⟩,⟨Z1170,Z3930,Z1170,Z1170⟩,Z1701,Z2357⟩,⟨⟨(R u70 Z668 70),Z3375,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1362,Z3998,Z1362,Z1362⟩,Z1869,Z2471⟩⟩,⟨⟨⟨Z88,(R (R Z2747 u118 118) u125 125),Z88,Z88⟩,⟨Z884,Z3641,Z884,Z884⟩,⟨Z1491,Z4083,Z1491,Z1491⟩,(R u121 (R u107 Z2104 107) 121)⟩,⟨⟨(R u65 Z396 65),(R Z2909 u118 118),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z3864,Z1037,Z1037⟩,⟨Z1582,Z4159,Z1582,Z1582⟩,Z2263⟩,⟨⟨Z557,Z3281,Z557,Z557⟩,⟨Z1207,Z3946,Z1207,Z1207⟩,Z1741,Z2377⟩,⟨⟨(R u7 Z703 7),Z3424,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1386,Z4014,Z1386,Z1386⟩,Z1905,(R u121 Z2531 121)⟩⟩,⟨⟨⟨Z189,(R u54 Z2766 54),Z189,Z189⟩,⟨Z924,Z3710,Z924,Z924⟩,⟨Z1514,Z4100,Z1514,Z1514⟩,Z2150⟩,⟨⟨Z437,Z3095,Z437,Z437⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3896,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1617,Z2304⟩,⟨⟨Z596,Z3303,Z596,Z596⟩,⟨Z1269,Z3964,Z1269,Z1269⟩,Z1803,(R u107 Z2413 107)⟩,⟨⟨Z746,Z3470,Z746,Z746⟩,⟨Z1408,Z4031,Z1408,Z1408⟩,(R Z1952 u118 118),Z2613⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2832,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z974,Z3761,Z974,Z974⟩,⟨Z1535,Z4118,Z1535,Z1535⟩,(R u107 Z2209 107)⟩,⟨⟨Z471,(R (R (R Z3206 u118 118) u122 122) u125 125),Z471,Z471⟩,⟨(R u7 Z1127 7),Z3912,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u1 Z1644 1),Z2332⟩,⟨⟨(R Z631 u69 69),Z3322,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1309,Z3980,Z1309,Z1309⟩,Z1836,Z2444⟩,⟨⟨Z792,Z3524,Z792,Z792⟩,⟨Z1427,Z4048,Z1427,Z1427⟩,(R u71 Z2000 71),Z2661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2697 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z858,Z3614,Z858,Z858⟩,⟨(R Z1478 u125 125),Z4070,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2049⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u54 Z2875 54),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1000,Z3828,Z1000,Z1000⟩,⟨Z1566,(R Z4147 u115 115),Z1566,Z1566⟩,(R u107 Z2251 107)⟩,⟨⟨Z535,Z3269,Z535,Z535⟩,⟨Z1178,Z3934,Z1178,Z1178⟩,Z1716,Z2361⟩,⟨⟨(R u70 Z676 70),Z3382,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1372 u123 123),Z4002,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1883,Z2475⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2752 u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3654,Z894,Z894⟩,⟨Z1496,Z4087,Z1496,Z1496⟩,Z2117⟩,⟨⟨(R u65 Z405 65),(R u121 Z2943 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1045,Z3874,Z1045,Z1045⟩,⟨Z1586,Z4163,Z1586,Z1586⟩,Z2268⟩,⟨⟨Z563,Z3291,Z563,Z563⟩,⟨Z1214,Z3950,Z1214,Z1214⟩,Z1745,Z2381⟩,⟨⟨(R u71 Z717 71),Z3430,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1390,Z4018,Z1390,Z1390⟩,(R u6 Z1918 6),(R u54 Z2553 54)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u54 Z2771 54),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z935,Z3733,Z935,Z935⟩,⟨Z1519,Z4105,Z1519,Z1519⟩,Z2158⟩,⟨⟨Z446,(R (R Z3099 u122 122) u123 123),Z446,Z446⟩,⟨(R u70 Z1086 70),Z3900,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1623,Z2311⟩,⟨⟨Z609,Z3307,Z609,Z609⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z3968 u115 115),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1820,Z2418⟩,⟨⟨Z755,Z3489,Z755,Z755⟩,⟨Z1412,Z4035,Z1412,Z1412⟩,(R u7 Z1967 7),Z2648⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2840,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z978,Z3776,Z978,Z978⟩,⟨Z1539,Z4122,Z1539,Z1539⟩,(R (R u107 Z2219 107) u123 123)⟩,⟨⟨(R Z500 u43 43),Z3211,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u71 Z1142 71),Z3916,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1670 65),Z2336⟩,⟨⟨(R u6 Z638 6),Z3328,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1318 u122 122),Z3984,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1846,Z2456⟩,⟨⟨(R u65 Z821 65),Z3563,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1449 u25 25),Z4052,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2005,Z2665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2686,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z832 65),Z3570,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1456,Z4058,Z1456,Z1456⟩,Z2022⟩,⟨⟨(R u71 Z302 71),(R Z2854 u115 115),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z986,Z3784,Z986,Z986⟩,⟨Z1545,Z4136,Z1545,Z1545⟩,Z2234⟩,⟨⟨(R u107 Z510 107),Z3257,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u71 Z1152 71),Z3923,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u65 Z1682 65),Z2343⟩,⟨⟨(R u6 Z650 6),Z3339,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1343 u25 25),Z3989,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1851,Z2461⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u54 Z2704 54),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3619,Z872,Z872⟩,⟨Z1483,Z4075,Z1483,Z1483⟩,Z2061⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2894,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1006,Z3854,Z1006,Z1006⟩,⟨Z1572,Z4152,Z1572,Z1572⟩,(R u107 Z2256 107)⟩,⟨⟨Z550,Z3274,Z550,Z550⟩,⟨Z1193,Z3939,Z1193,Z1193⟩,Z1724,Z2367⟩,⟨⟨(R u7 Z688 7),Z3390,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1377,Z4007,Z1377,Z1377⟩,Z1892,Z2484⟩⟩,⟨⟨⟨Z141,(R u54 Z2758 54),Z141,Z141⟩,⟨Z902,Z3670,Z902,Z902⟩,⟨Z1506,Z4093,Z1506,Z1506⟩,(R Z2139 u41 41)⟩,⟨⟨Z417,(R u59 (R u57 Z3003 57) 59),Z417,Z417⟩,⟨(R Z1056 u69 69),Z3879,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1609,Z2280⟩,⟨⟨Z575,Z3296,Z575,Z575⟩,⟨(R u121 Z1252 121),Z3955,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1768 u43 43),Z2390⟩,⟨⟨(R u71 Z727 71),Z3439,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1395,Z4024,Z1395,Z1395⟩,(R u54 (R u6 Z1925 6) 54),Z2577⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2808,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3746,Z951,Z951⟩,⟨Z1526,Z4110,Z1526,Z1526⟩,(R Z2168 u122 122)⟩,⟨⟨Z457,(R Z3104 u122 122),Z457,Z457⟩,⟨(R u70 Z1100 70),Z3905,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1634,(R Z2325 u125 125)⟩,⟨⟨Z618,Z3315,Z618,Z618⟩,⟨Z1297,Z3973,Z1297,Z1297⟩,Z1826,Z2424⟩,⟨⟨Z772,Z3508,Z772,Z772⟩,⟨Z1418,Z4041,Z1418,Z1418⟩,(R u7 Z1978 7),Z2653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z840,Z3593,Z840,Z840⟩,⟨Z1462,Z4062,Z1462,Z1462⟩,Z2034⟩,⟨⟨(R u71 Z310 71),Z2859,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z991,Z3792,Z991,Z991⟩,⟨Z1550,Z4140,Z1550,Z1550⟩,Z2238⟩,⟨⟨(R u107 Z519 107),(R Z3262 u123 123),(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1158,(R Z3927 u115 115),Z1158,Z1158⟩,Z1693,Z2351⟩,⟨⟨(R u70 Z661 70),Z3353,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1354,Z3993,Z1354,Z1354⟩,Z1860,Z2466⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2739,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3632,Z878,Z878⟩,⟨Z1487,Z4079,Z1487,Z1487⟩,(R u121 Z2098 121)⟩,⟨⟨(R u1 Z373 1),(R Z2906 u118 118),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1032,Z3861,Z1032,Z1032⟩,⟨Z1578,(R Z4156 u115 115),Z1578,Z1578⟩,Z2260⟩,⟨⟨Z554,Z3278,Z554,Z554⟩,⟨Z1200,Z3943,Z1200,Z1200⟩,Z1731,Z2372⟩,⟨⟨(R u7 Z697 7),Z3415,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1381,Z4011,Z1381,Z1381⟩,(R Z1902 u69 69),(R u121 Z2519 121)⟩⟩,⟨⟨⟨Z164,(R u54 Z2762 54),Z164,Z164⟩,⟨Z911,Z3696,Z911,Z911⟩,⟨Z1511,Z4097,Z1511,Z1511⟩,(R Z2143 u58 58)⟩,⟨⟨Z431,(R u59 (R Z3024 u43 43) 59),Z431,Z431⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3885,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1613,(R Z2300 u61 61)⟩,⟨⟨Z579,Z3300,Z579,Z579⟩,⟨(R u121 Z1260 121),Z3961,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u107 Z1783 107),Z2410⟩,⟨⟨Z735,Z3446,Z735,Z735⟩,⟨Z1405,Z4028,Z1405,Z1405⟩,(R u70 Z1944 70),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2814,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z970,Z3758,Z970,Z970⟩,⟨Z1531,Z4115,Z1531,Z1531⟩,(R u107 Z2201 107)⟩,⟨⟨Z466,(R (R Z3181 u58 58) u61 61),Z466,Z466⟩,⟨(R u7 Z1118 7),Z3909,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1638,Z2329⟩,⟨⟨(R Z627 u69 69),Z3319,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1303,Z3977,Z1303,Z1303⟩,Z1831,Z2435⟩,⟨⟨Z789,Z3514,Z789,Z789⟩,⟨Z1422,Z4045,Z1422,Z1422⟩,(R u71 Z1994 71),Z2658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2694 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z852,Z3610,Z852,Z852⟩,⟨Z1471,Z4066,Z1471,Z1471⟩,Z2042⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2869,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z995,Z3823,Z995,Z995⟩,⟨Z1563,Z4144,Z1563,Z1563⟩,Z2242⟩,⟨⟨Z532,Z3266,Z532,Z532⟩,⟨Z1172,Z3931,Z1172,Z1172⟩,Z1704,Z2358⟩,⟨⟨(R u70 Z670 70),Z3376,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1365,Z3999,Z1365,Z1365⟩,(R Z1875 u5 5),Z2472⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2748 u118 118) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3642,Z886,Z886⟩,⟨Z1492,(R Z4084 u115 115),Z1492,Z1492⟩,(R u121 (R u107 Z2106 107) 121)⟩,⟨⟨(R u65 Z399 65),Z2910,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,Z3866,Z1039,Z1039⟩,⟨Z1583,Z4160,Z1583,Z1583⟩,Z2264⟩,⟨⟨Z559,Z3282,Z559,Z559⟩,⟨Z1210,Z3947,Z1210,Z1210⟩,Z1742,Z2378⟩,⟨⟨(R u7 Z704 7),Z3425,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1387,Z4015,Z1387,Z1387⟩,(R u6 Z1909 6),(R u121 Z2532 121)⟩⟩,⟨⟨⟨Z190,(R u54 Z2767 54),Z190,Z190⟩,⟨Z925,Z3712,Z925,Z925⟩,⟨Z1516,Z4101,Z1516,Z1516⟩,Z2152⟩,⟨⟨Z440,Z3096,Z440,Z440⟩,⟨(R u6 Z1074 6),Z3897,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1619,Z2306⟩,⟨⟨Z599,Z3304,Z599,Z599⟩,⟨Z1286,Z3965,Z1286,Z1286⟩,Z1811,(R u107 Z2414 107)⟩,⟨⟨Z749,Z3477,Z749,Z749⟩,⟨Z1409,Z4032,Z1409,Z1409⟩,Z1958,(R u59 Z2614 59)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2834,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z975,Z3762,Z975,Z975⟩,⟨Z1536,Z4119,Z1536,Z1536⟩,(R u107 Z2211 107)⟩,⟨⟨Z472,(R (R Z3207 u122 122) u125 125),Z472,Z472⟩,⟨(R u7 Z1130 7),Z3913,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u1 Z1647 1),Z2333⟩,⟨⟨(R Z632 u69 69),Z3323,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1312,Z3981,Z1312,Z1312⟩,Z1837,Z2449⟩,⟨⟨(R u1 Z795 1),Z3543,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1428,Z4049,Z1428,Z1428⟩,(R u71 Z2002 71),Z2662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2698 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z860,Z3615,Z860,Z860⟩,⟨(R Z1479 u125 125),(R Z4071 u115 115),(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2051⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2878,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1001,Z3829,Z1001,Z1001⟩,⟨Z1567,Z4148,Z1567,Z1567⟩,(R u107 Z2252 107)⟩,⟨⟨Z537,Z3270,Z537,Z537⟩,⟨Z1181,Z3935,Z1181,Z1181⟩,Z1718,Z2362⟩,⟨⟨(R u70 Z677 70),Z3384,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1373 u123 123),(R Z4003 u115 115),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1884,Z2477⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u54 Z2754 54),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z3656,Z895,Z895⟩,⟨Z1497,Z4088,Z1497,Z1497⟩,Z2128⟩,⟨⟨(R u65 Z408 65),(R u121 Z2944 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1048,Z3875,Z1048,Z1048⟩,⟨Z1587,Z4164,Z1587,Z1587⟩,Z2269⟩,⟨⟨Z565,Z3292,Z565,Z565⟩,⟨Z1215,Z3951,Z1215,Z1215⟩,Z1746,Z2382⟩,⟨⟨(R u71 Z720 71),Z3433,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1391,Z4019,Z1391,Z1391⟩,(R u6 Z1920 6),(R u54 Z2560 54)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u54 Z2776 54),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z947 u115 115),Z3735,(R Z947 u115 115),(R Z947 u115 115)⟩,⟨Z1520,Z4106,Z1520,Z1520⟩,Z2161⟩,⟨⟨Z450,(R (R Z3100 u122 122) u123 123),Z450,Z450⟩,⟨(R u70 Z1089 70),Z3901,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1624,Z2313⟩,⟨⟨Z610,Z3308,Z610,Z610⟩,⟨(R (R Z1293 u25 25) u58 58),Z3969,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1821,(R u107 Z2419 107)⟩,⟨⟨Z758,Z3491,Z758,Z758⟩,⟨Z1414,Z4036,Z1414,Z1414⟩,(R u7 Z1971 7),Z2649⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2841,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z979,Z3778,Z979,Z979⟩,⟨Z1540,Z4132,Z1540,Z1540⟩,(R (R u107 Z2220 107) u123 123)⟩,⟨⟨Z503,(R Z3235 u61 61),Z503,Z503⟩,⟨(R u71 Z1144 71),Z3917,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u65 Z1673 65),Z2339⟩,⟨⟨(R u6 Z641 6),Z3331,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1319 u122 122),Z3985,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1847,Z2457⟩,⟨⟨(R u65 Z824 65),Z3564,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4054,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2011,Z2666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2687,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z834 65),Z3574,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1457,Z4059,Z1457,Z1457⟩,Z2025⟩,⟨⟨(R u71 Z303 71),(R Z2855 u115 115),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z987,Z3786,Z987,Z987⟩,⟨Z1546,Z4137,Z1546,Z1546⟩,Z2235⟩,⟨⟨Z512,(R (R Z3258 u123 123) u125 125),Z512,Z512⟩,⟨(R u71 Z1153 71),Z3924,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u65 Z1684 65),Z2345⟩,⟨⟨(R u6 Z651 6),Z3341,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1349,Z3990,Z1349,Z1349⟩,Z1852,Z2462⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u54 Z2710 54),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3620,Z873,Z873⟩,⟨Z1484,Z4076,Z1484,Z1484⟩,Z2062⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2902,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1019,Z3856,Z1019,Z1019⟩,⟨Z1573,(R Z4153 u115 115),Z1573,Z1573⟩,(R u107 Z2257 107)⟩,⟨⟨Z551,Z3275,Z551,Z551⟩,⟨Z1194,Z3940,Z1194,Z1194⟩,Z1725,Z2368⟩,⟨⟨(R u7 Z691 7),Z3401,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1378,Z4008,Z1378,Z1378⟩,Z1895,Z2485⟩⟩,⟨⟨⟨Z161,(R u54 Z2759 54),Z161,Z161⟩,⟨Z903,Z3689,Z903,Z903⟩,⟨Z1508,Z4094,Z1508,Z1508⟩,(R (R Z2140 u41 41) u58 58)⟩,⟨⟨Z421,(R u59 (R u57 Z3010 57) 59),Z421,Z421⟩,⟨Z1057,Z3880,Z1057,Z1057⟩,Z1610,Z2291⟩,⟨⟨Z576,Z3297,Z576,Z576⟩,⟨(R u121 Z1255 121),Z3956,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1773,Z2392⟩,⟨⟨(R u71 Z729 71),Z3441,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1402,Z4025,Z1402,Z1402⟩,(R u70 Z1935 70),Z2583⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2811,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z954,Z3749,Z954,Z954⟩,⟨Z1528,Z4111,Z1528,Z1528⟩,(R Z2169 u122 122)⟩,⟨⟨Z459,Z3158,Z459,Z459⟩,⟨(R Z1105 u118 118),Z3906,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1635,(R Z2326 u125 125)⟩,⟨⟨Z619,Z3316,Z619,Z619⟩,⟨Z1298,Z3974,Z1298,Z1298⟩,Z1827,(R u107 Z2425 107)⟩,⟨⟨Z777,Z3509,Z777,Z777⟩,⟨Z1419,(R Z4042 u115 115),Z1419,Z1419⟩,(R u71 Z1988 71),Z2654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3596,Z845,Z845⟩,⟨Z1465,Z4063,Z1465,Z1465⟩,Z2035⟩,⟨⟨(R u71 Z311 71),(R u54 Z2861 54),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z992,Z3803,Z992,Z992⟩,⟨Z1560,(R Z4141 u115 115),Z1560,Z1560⟩,Z2239⟩,⟨⟨Z521,(R (R Z3263 u123 123) u125 125),Z521,Z521⟩,⟨Z1163,(R Z3928 u115 115),Z1163,Z1163⟩,Z1695,Z2354⟩,⟨⟨(R u70 Z664 70),Z3372,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1356,Z3994,Z1356,Z1356⟩,Z1863,Z2467⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2742,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3633,Z880,Z880⟩,⟨Z1488,Z4081,Z1488,Z1488⟩,(R u121 Z2100 121)⟩,⟨⟨(R u1 Z379 1),(R Z2907 u118 118),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1034,Z3862,Z1034,Z1034⟩,⟨Z1579,(R Z4157 u115 115),Z1579,Z1579⟩,Z2261⟩,⟨⟨Z555,Z3279,Z555,Z555⟩,⟨Z1202,Z3944,Z1202,Z1202⟩,Z1733,Z2374⟩,⟨⟨(R u7 Z700 7),Z3417,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1382,Z4012,Z1382,Z1382⟩,(R Z1903 u69 69),(R u121 Z2522 121)⟩⟩,⟨⟨⟨Z187,(R u54 Z2764 54),Z187,Z187⟩,⟨Z916,Z3707,Z916,Z916⟩,⟨Z1512,Z4098,Z1512,Z1512⟩,Z2145⟩,⟨⟨Z433,Z3052,Z433,Z433⟩,⟨(R u6 Z1069 6),Z3886,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1614,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z580,Z3301,Z580,Z580⟩,⟨(R u121 Z1261 121),Z3962,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1795 u115 115),Z2411⟩,⟨⟨Z739,Z3454,Z739,Z739⟩,⟨Z1406,Z4029,Z1406,Z1406⟩,(R u70 Z1946 70),(R (R Z2592 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2815,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z972,Z3759,Z972,Z972⟩,⟨Z1533,Z4116,Z1533,Z1533⟩,(R u107 Z2203 107)⟩,⟨⟨Z468,Z3200,Z468,Z468⟩,⟨(R u7 Z1122 7),Z3910,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1639,Z2330⟩,⟨⟨(R Z628 u69 69),Z3320,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1306,Z3978,Z1306,Z1306⟩,Z1833,Z2440⟩,⟨⟨Z790,Z3515,Z790,Z790⟩,⟨Z1423,Z4046,Z1423,Z1423⟩,(R u71 Z1997 71),Z2659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2695 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z854,Z3611,Z854,Z854⟩,⟨(R Z1476 u125 125),Z4068,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2043⟩,⟨⟨Z315,(R u54 Z2871 54),Z315,Z315⟩,⟨Z998,Z3825,Z998,Z998⟩,⟨Z1564,Z4145,Z1564,Z1564⟩,Z2243⟩,⟨⟨Z533,Z3267,Z533,Z533⟩,⟨Z1174,Z3932,Z1174,Z1174⟩,Z1707,Z2359⟩,⟨⟨(R u70 Z673 70),Z3378,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1370 u123 123),Z4000,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1880,Z2473⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2750 u118 118) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3652,Z889,Z889⟩,⟨Z1493,Z4085,Z1493,Z1493⟩,(R u121 Z2107 121)⟩,⟨⟨(R u65 Z402 65),(R Z2911 u118 118),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1041,Z3868,Z1041,Z1041⟩,⟨Z1584,Z4161,Z1584,Z1584⟩,Z2265⟩,⟨⟨Z560,Z3283,Z560,Z560⟩,⟨Z1212,Z3948,Z1212,Z1212⟩,Z1743,Z2379⟩,⟨⟨(R u7 Z706 7),Z3427,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1388,Z4016,Z1388,Z1388⟩,(R u6 Z1912 6),(R Z2537 u115 115)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u54 Z2768 54),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z926,Z3713,Z926,Z926⟩,⟨Z1517,Z4102,Z1517,Z1517⟩,Z2154⟩,⟨⟨Z442,Z3097,Z442,Z442⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3898,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1620,Z2307⟩,⟨⟨(R Z601 u5 5),Z3305,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1290 u25 25),Z3966,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1812,(R u107 Z2415 107)⟩,⟨⟨Z751,Z3479,Z751,Z751⟩,⟨Z1410,Z4033,Z1410,Z1410⟩,(R u7 Z1962 7),(R Z2617 u49 49)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2835,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z976,Z3763,Z976,Z976⟩,⟨Z1537,Z4120,Z1537,Z1537⟩,(R u107 Z2214 107)⟩,⟨⟨Z473,(R (R (R Z3209 u118 118) u122 122) u125 125),Z473,Z473⟩,⟨Z1132,Z3914,Z1132,Z1132⟩,(R u1 Z1653 1),Z2334⟩,⟨⟨Z633,Z3326,Z633,Z633⟩,⟨Z1316,Z3982,Z1316,Z1316⟩,Z1839,Z2450⟩,⟨⟨(R u1 Z798 1),Z3545,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1431,Z4050,Z1431,Z1431⟩,(R u71 Z2003 71),Z2663⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2699,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z863,Z3616,Z863,Z863⟩,⟨(R Z1480 u125 125),Z4072,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2054⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2884,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1002,Z3830,Z1002,Z1002⟩,⟨Z1569,Z4149,Z1569,Z1569⟩,(R u107 Z2253 107)⟩,⟨⟨Z544,Z3271,Z544,Z544⟩,⟨Z1186,Z3936,Z1186,Z1186⟩,Z1720,Z2363⟩,⟨⟨(R u70 Z679 70),Z3385,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1374 u123 123),(R Z4004 u115 115),(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z1886,Z2480⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u54 Z2755 54),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z896,Z3658,Z896,Z896⟩,⟨Z1500,Z4089,Z1500,Z1500⟩,Z2130⟩,⟨⟨(R u65 Z409 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1051 u69 69),Z3876,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1597,Z4165,Z1597,Z1597⟩,Z2275⟩,⟨⟨Z567,Z3293,Z567,Z567⟩,⟨(R u121 Z1246 121),Z3952,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1749,Z2384⟩,⟨⟨(R u71 Z721 71),Z3434,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1392,Z4020,Z1392,Z1392⟩,(R u54 (R u6 Z1921 6) 54),(R (R Z2565 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u54 Z2778 54),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z948 u115 115),Z3737,(R Z948 u115 115),(R Z948 u115 115)⟩,⟨Z1522,(R Z4107 u115 115),Z1522,Z1522⟩,(R Z2164 u122 122)⟩,⟨⟨Z451,(R (R Z3101 u122 122) u123 123),Z451,Z451⟩,⟨(R u70 Z1091 70),Z3902,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1625,Z2317⟩,⟨⟨Z612,Z3309,Z612,Z612⟩,⟨(R (R Z1294 u25 25) u58 58),Z3970,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1823,(R u107 Z2420 107)⟩,⟨⟨Z761,Z3495,Z761,Z761⟩,⟨Z1415,Z4037,Z1415,Z1415⟩,(R u7 Z1973 7),Z2650⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2846,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z980,Z3780,Z980,Z980⟩,⟨Z1541,Z4133,Z1541,Z1541⟩,(R (R u107 Z2221 107) u123 123)⟩,⟨⟨(R u107 Z504 107),Z3245,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1146 71),Z3918,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u65 Z1675 65),Z2340⟩,⟨⟨(R u6 Z642 6),Z3333,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1320 u122 122),Z3986,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1848,Z2458⟩,⟨⟨(R u65 Z826 65),Z3566,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4055,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2016,Z2667⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2688,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z835 65),Z3589,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1459,Z4060,Z1459,Z1459⟩,Z2028⟩,⟨⟨(R u71 Z308 71),(R Z2857 u115 115),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z988,Z3787,Z988,Z988⟩,⟨Z1547,Z4138,Z1547,Z1547⟩,Z2236⟩,⟨⟨(R u107 Z513 107),(R (R Z3259 u123 123) u125 125),(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u71 Z1155 71),Z3925,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u65 Z1685 65),Z2346⟩,⟨⟨(R u6 Z653 6),Z3351,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1350,Z3991,Z1350,Z1350⟩,Z1854,Z2464⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2726 u49 49) u61 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3623,Z875,Z875⟩,⟨Z1485,Z4077,Z1485,Z1485⟩,(R u121 (R u107 Z2093 107) 121)⟩,⟨⟨Z368,Z2903,Z368,Z368⟩,⟨Z1022,Z3859,Z1022,Z1022⟩,⟨Z1575,(R Z4154 u115 115),Z1575,Z1575⟩,(R u107 Z2258 107)⟩,⟨⟨Z552,Z3276,Z552,Z552⟩,⟨Z1196,Z3941,Z1196,Z1196⟩,Z1727,Z2369⟩,⟨⟨(R u7 Z694 7),Z3410,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1379,Z4009,Z1379,Z1379⟩,(R Z1900 u69 69),Z2486⟩⟩,⟨⟨⟨Z162,(R u54 Z2760 54),Z162,Z162⟩,⟨Z905,Z3690,Z905,Z905⟩,⟨Z1509,Z4095,Z1509,Z1509⟩,(R (R Z2141 u41 41) u58 58)⟩,⟨⟨Z424,(R u59 (R u57 Z3012 57) 59),Z424,Z424⟩,⟨(R u6 Z1060 6),Z3881,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1611,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z577,Z3298,Z577,Z577⟩,⟨(R u121 Z1257 121),Z3957,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u107 Z1774 107),(R Z2408 u43 43)⟩,⟨⟨(R u71 Z730 71),Z3443,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1403,(R Z4026 u115 115),Z1403,Z1403⟩,(R u70 Z1938 70),(R (R Z2588 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2812,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z963,Z3756,Z963,Z963⟩,⟨Z1529,Z4112,Z1529,Z1529⟩,(R u107 Z2197 107)⟩,⟨⟨Z460,(R u54 Z3172 54),Z460,Z460⟩,⟨Z1110,Z3907,Z1110,Z1110⟩,Z1636,(R Z2327 u125 125)⟩,⟨⟨Z622,Z3317,Z622,Z622⟩,⟨Z1300,Z3975,Z1300,Z1300⟩,Z1828,(R u107 Z2427 107)⟩,⟨⟨Z786,Z3510,Z786,Z786⟩,⟨Z1420,Z4043,Z1420,Z1420⟩,(R u71 Z1991 71),Z2656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3602,Z847,Z847⟩,⟨Z1466,Z4064,Z1466,Z1466⟩,Z2039⟩,⟨⟨(R u71 Z312 71),(R u54 Z2862 54),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z993,Z3816,Z993,Z993⟩,⟨Z1561,Z4142,Z1561,Z1561⟩,Z2240⟩,⟨⟨Z527,Z3264,Z527,Z527⟩,⟨Z1168,Z3929,Z1168,Z1168⟩,Z1698,Z2356⟩,⟨⟨(R u70 Z667 70),Z3373,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1360,Z3997,Z1360,Z1360⟩,Z1866,Z2469⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2745,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3635,Z882,Z882⟩,⟨Z1490,Z4082,Z1490,Z1490⟩,(R u121 (R u107 Z2102 107) 121)⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z2908 u118 118),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1035,Z3863,Z1035,Z1035⟩,⟨Z1581,Z4158,Z1581,Z1581⟩,Z2262⟩,⟨⟨Z556,Z3280,Z556,Z556⟩,⟨Z1204,Z3945,Z1204,Z1204⟩,Z1736,Z2376⟩,⟨⟨(R u7 Z701 7),Z3422,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1383,Z4013,Z1383,Z1383⟩,(R Z1904 u69 69),(R u121 Z2523 121)⟩⟩,⟨⟨⟨Z188,(R u54 Z2765 54),Z188,Z188⟩,⟨Z921,Z3708,Z921,Z921⟩,⟨Z1513,Z4099,Z1513,Z1513⟩,Z2148⟩,⟨⟨Z434,(R Z3078 u58 58),Z434,Z434⟩,⟨(R u6 Z1071 6),Z3895,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1615,Z2303⟩,⟨⟨Z590,Z3302,Z590,Z590⟩,⟨Z1263,Z3963,Z1263,Z1263⟩,Z1799,Z2412⟩,⟨⟨Z745,Z3456,Z745,Z745⟩,⟨Z1407,Z4030,Z1407,Z1407⟩,(R u70 Z1949 70),(R (R Z2593 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2817,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z973,Z3760,Z973,Z973⟩,⟨Z1534,(R Z4117 u115 115),Z1534,Z1534⟩,(R u107 Z2205 107)⟩,⟨⟨Z469,(R (R (R Z3205 u118 118) u122 122) u125 125),Z469,Z469⟩,⟨(R u7 Z1124 7),Z3911,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1640,Z2331⟩,⟨⟨(R Z630 u69 69),Z3321,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1307,Z3979,Z1307,Z1307⟩,Z1835,Z2442⟩,⟨⟨Z791,Z3517,Z791,Z791⟩,⟨Z1426,Z4047,Z1426,Z1426⟩,(R u71 Z1999 71),Z2660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2696 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z856,Z3613,Z856,Z856⟩,⟨(R Z1477 u125 125),Z4069,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2045⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u54 Z2874 54),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z999,Z3827,Z999,Z999⟩,⟨Z1565,Z4146,Z1565,Z1565⟩,(R u107 Z2250 107)⟩,⟨⟨Z534,Z3268,Z534,Z534⟩,⟨Z1176,Z3933,Z1176,Z1176⟩,Z1710,Z2360⟩,⟨⟨(R u70 Z674 70),Z3380,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1371 u123 123),Z4001,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1881,Z2474⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2751 u118 118) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3653,Z892,Z892⟩,⟨Z1494,Z4086,Z1494,Z1494⟩,(R u121 Z2109 121)⟩,⟨⟨(R u65 Z403 65),(R u121 Z2942 121),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1043,Z3873,Z1043,Z1043⟩,⟨Z1585,Z4162,Z1585,Z1585⟩,Z2266⟩,⟨⟨Z561,Z3284,Z561,Z561⟩,⟨Z1213,Z3949,Z1213,Z1213⟩,Z1744,Z2380⟩,⟨⟨(R u71 Z714 71),Z3428,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1389,Z4017,Z1389,Z1389⟩,(R u54 (R u6 Z1915 6) 54),Z2541⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u54 Z2770 54),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z929,Z3715,Z929,Z929⟩,⟨Z1518,Z4104,Z1518,Z1518⟩,Z2156⟩,⟨⟨Z443,Z3098,Z443,Z443⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3899,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1622,Z2309⟩,⟨⟨(R Z602 u5 5),Z3306,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z3967 u115 115),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1815,Z2416⟩,⟨⟨Z752,Z3488,Z752,Z752⟩,⟨Z1411,Z4034,Z1411,Z1411⟩,(R u7 Z1965 7),Z2647⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2836,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z977,Z3764,Z977,Z977⟩,⟨Z1538,Z4121,Z1538,Z1538⟩,(R (R u107 Z2217 107) u123 123)⟩,⟨⟨Z474,(R (R Z3210 u118 118) u122 122),Z474,Z474⟩,⟨(R u71 Z1139 71),Z3915,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1661 u41 41) u49 49),Z2335⟩,⟨⟨(R u6 Z635 6),Z3327,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1317 u122 122),Z3983,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1841,Z2453⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3550,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1442,Z4051,Z1442,Z1442⟩,(R u71 Z2004 71),Z2664⟩⟩⟩,⟨⟨⟨⟨Z35,Z2700,Z35,Z35⟩,⟨Z868,Z3617,Z868,Z868⟩,⟨Z1481,Z4073,Z1481,Z1481⟩,Z2059⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2890,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1003,Z3831,Z1003,Z1003⟩,⟨Z1570,Z4150,Z1570,Z1570⟩,(R u107 Z2254 107)⟩,⟨⟨Z545,Z3272,Z545,Z545⟩,⟨Z1190,Z3937,Z1190,Z1190⟩,Z1721,Z2365⟩,⟨⟨Z682,Z3386,Z682,Z682⟩,⟨Z1375,Z4005,Z1375,Z1375⟩,Z1889,Z2482⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u54 Z2756 54),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z3660,Z897,Z897⟩,⟨Z1502,Z4090,Z1502,Z1502⟩,Z2132⟩,⟨⟨(R u65 Z411 65),(R u59 (R u57 Z3000 57) 59),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1053 u69 69),Z3877,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1599,Z4166,Z1599,Z1599⟩,Z2276⟩,⟨⟨Z568,Z3294,Z568,Z568⟩,⟨(R u121 Z1249 121),Z3953,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1752,Z2385⟩,⟨⟨(R u71 Z723 71),Z3436,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1393,Z4021,Z1393,Z1393⟩,(R u6 Z1923 6),Z2570⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2806,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z949 u115 115),Z3739,(R Z949 u115 115),(R Z949 u115 115)⟩,⟨Z1523,Z4108,Z1523,Z1523⟩,(R Z2166 u122 122)⟩,⟨⟨Z453,(R (R Z3102 u122 122) u123 123),Z453,Z453⟩,⟨(R u70 Z1095 70),Z3903,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1626,(R Z2323 u125 125)⟩,⟨⟨Z613,Z3313,Z613,Z613⟩,⟨(R Z1295 u58 58),Z3971,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1824,(R u107 Z2421 107)⟩,⟨⟨Z768,Z3498,Z768,Z768⟩,⟨Z1416,Z4039,Z1416,Z1416⟩,(R u7 Z1974 7),Z2651⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2847,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z981,Z3782,Z981,Z981⟩,⟨Z1543,(R Z4134 u115 115),Z1543,Z1543⟩,(R (R u107 Z2222 107) u123 123)⟩,⟨⟨Z506,Z3246,Z506,Z506⟩,⟨(R u71 Z1148 71),Z3921,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u65 Z1676 65),Z2341⟩,⟨⟨(R u6 Z647 6),Z3335,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1321 u122 122),Z3987,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1849,Z2459⟩,⟨⟨(R u65 Z828 65),Z3568,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4056,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2017,Z2684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464929 ok2464929)
