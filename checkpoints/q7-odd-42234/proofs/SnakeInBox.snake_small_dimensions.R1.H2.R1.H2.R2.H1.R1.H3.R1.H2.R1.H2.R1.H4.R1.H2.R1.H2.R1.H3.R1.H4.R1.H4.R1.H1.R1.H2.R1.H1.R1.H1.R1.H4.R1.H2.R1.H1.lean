import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2454279 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3326211) (lf 286725) (lf 286725)) (node (lf 8486285992611741450374) (lf 12885426193) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691372703) (lf 14967070927)) (node (node (lf 1695903) (lf 3211569) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 105565330604086) (lf 1433647) (lf 1433647)) (lf 1026937276495052932) (lf 131407143297191)) (node (node (lf 120407060603027) (lf 3490145) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499191) (lf 136354743648356) (lf 1499191) (lf 1499191)) (lf 6375989319) (lf 1957999)) (node (node (lf 864779649745649808) (lf 12080685108) (lf 864779649745649808) (lf 864779649745649808)) (lf 11584825526706189451290) (lf 51133398278171) (lf 1925307))) (node (node (node (lf 873787397950718084) (lf 3260687) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6789194545579406164104) (lf 16644186232) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738221944865) (lf 141302345490593)) (node (node (lf 3422773267) (lf 3359035) (lf 3422773267) (lf 3422773267)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (lf 99135754491495030974873608) (lf 66527500509225)) (node (node (lf 6241624093) (lf 3441003) (lf 6241624093) (lf 6241624093)) (lf 1515577) (lf 53331750412365) (lf 16040911023)) (node (node (lf 29139809902627) (lf 15435874309) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311917) (lf 53332555816989) (lf 1153060608667254972))) (node (node (node (lf 1630343) (lf 3195163) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 15704342552) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728417) (lf 7181459523)) (node (node (lf 99516339626131) (lf 3490115) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460911) (lf 14227767368) (lf 12953460911) (lf 12953460911)) (lf 981897982156300482) (lf 59930565173323)) (node (node (lf 6375612447) (lf 3375481) (lf 6375612447) (lf 6375612447)) (lf 66524279119897) (lf 46734814781461) (lf 17248919761)) (node (node (lf 125906229436579) (lf 12080701492) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472885) (lf 123709890977949) (lf 70927023808609))) (node (node (node (lf 1679533) (lf 3211559) (lf 1679533) (lf 1679533)) (node (lf 7315267629) (lf 138549740404776) (lf 7315267629) (lf 7315267629)) (lf 111063963566275) (lf 130307497435301)) (node (node (lf 18143619768341) (lf 3277139) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 139652204838996) (lf 1482805) (lf 1482805)) (lf 14832738507) (lf 68726792429645)) (node (node (lf 14966579351) (lf 3359103) (lf 14966579351) (lf 14966579351)) (lf 136902151184553) (lf 6510256201) (lf 70926621024313)) (node (node (lf 56628540137507) (lf 16643981319) (lf 56628540137507) (lf 56628540137507)) (lf 35738356211743) (lf 9298167940976408625308) (lf 141304224751809)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 14227767313) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309487) (lf 17114587295)) (node (node (lf 270353) (lf 3277107) (lf 270353) (lf 270353)) (node (lf 7449485359) (lf 123157516910646) (lf 7449485359) (lf 7449485359)) (lf 56629748359235) (lf 127558852591782)) (node (node (lf 981871590655615122) (lf 3391845) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437233557518980268054) (lf 136354877866086) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027448523) (lf 69826438324303)) (node (node (lf 2885984291) (lf 12885426181) (lf 2885984291) (lf 2885984291)) (lf 35738222026805) (lf 12765570287955625001034) (lf 70926889492573))) (node (node (node (lf 565253) (lf 3178773) (lf 565253) (lf 565253)) (node (lf 8560118009301034123400) (lf 17046839422) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 96718788228421268288241696) (lf 1013431976714698912)) (node (node (lf 10403094675) (lf 3522875) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 138550948364346) (lf 16040583343) (lf 16040583343)) (lf 50033081278531) (lf 16712016103)) (node (node (lf 12684861595) (lf 3342701) (lf 12684861595) (lf 12684861595)) (lf 66524279136309) (lf 15101206735) (lf 140203773452495)) (node (node (lf 29140078370853) (lf 16644087928) (lf 29140078370853) (lf 29140078370853)) (lf 95507501207548606221221916) (lf 68725718605901) (lf 69826438225983))) (node (node (node (lf 368657) (lf 3522845) (lf 368657) (lf 368657)) (node (lf 837765199746654370) (lf 98967321215016) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595480224) (lf 59930430972003)) (node (node (lf 810733704834072708) (lf 3375433) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953460905) (lf 15435874376) (lf 12953460905) (lf 12953460905)) (lf 1679437) (lf 58830516477995)) (node (node (lf 4228112407) (lf 3473785) (lf 4228112407) (lf 4228112407)) (lf 66524279021593) (lf 14765695172) (lf 15638077617)) (node (node (lf 125906229502117) (lf 12885426183) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971869) (lf 139103053766861) (lf 70926889590849))) (node (node (node (lf 647185) (lf 3408169) (lf 647185) (lf 647185)) (node (lf 90673421238059478307651620) (lf 105565196386356) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55531042021443) (lf 129757741613220)) (node (node (lf 3825410069) (lf 3424597) (lf 3825410069) (lf 3825410069)) (node (lf 11363446580124630417428) (lf 128657491050586) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906513101) (lf 15906726117)) (node (node (lf 35736342749209) (lf 3473791) (lf 35736342749209) (lf 35736342749209)) (lf 1116998273120780456) (lf 5704851481) (lf 140754200363192)) (node (node (lf 88859811120685952352403462) (lf 17046683655) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 34638576148527) (lf 53332690034719) (lf 17249018081)))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 1335429) (lf 1335429)) (node (lf 89464347790445215167578120) (lf 15033573472) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 7084410014100092207262) (lf 6510338081)) (node (node (lf 1450129) (lf 3473717) (lf 1450129) (lf 1450129)) (node (lf 4228243495) (lf 136351656640566) (lf 4228243495) (lf 4228243495)) (lf 13893165251) (lf 57731273498697)) (node (node (lf 1946378261) (lf 3539301) (lf 1946378261) (lf 1946378261)) (node (lf 105015777091735) (lf 138554169589866) (lf 105015777091735) (lf 105015777091735)) (lf 13893198023) (lf 13503516619794991923246)) (node (node (lf 3422904355) (lf 14227767301) (lf 3422904355) (lf 3422904355)) (lf 33539064504365) (lf 12765570287405265141786) (lf 1711438235534458940))) (node (node (node (lf 1613957) (lf 3293461) (lf 1613957) (lf 1613957)) (node (lf 58827831894059) (lf 12482723864) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421857) (lf 1153045214430625952)) (node (node (lf 29138736029715) (lf 3277119) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416622121) (lf 119859653066816) (lf 35737416622121) (lf 35737416622121)) (lf 12175256455500821782594) (lf 15638241449)) (node (node (lf 14832378013) (lf 3342703) (lf 14832378013) (lf 14832378013)) (lf 31339772715033) (lf 5704933443) (lf 16040960209)) (node (node (lf 88253503491431971867082756) (lf 17046741118) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557187741) (lf 68725987057693) (lf 14093889002892771967038))) (node (node (node (lf 368669) (lf 3277089) (lf 368669) (lf 368669)) (node (lf 1053944579064422562) (lf 11274879016) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5033730115) (lf 13134568226422340206660)) (node (node (lf 30238247673875) (lf 3342667) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187619) (lf 17046683720) (lf 3557187619) (lf 3557187619)) (lf 7315497035) (lf 13355938164155175485482)) (node (node (lf 10805829787) (lf 3219847) (lf 10805829787) (lf 10805829787)) (lf 101717107974313) (lf 120960574849172) (lf 1153052362329948336)) (node (node (lf 8412526040113556504708) (lf 14228185172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808194401632412) (lf 123709890928797) (lf 17249067257))) (node (node (node (lf 647199) (lf 3162411) (lf 647199) (lf 647199)) (node (lf 15906218155) (lf 123157382692916) (lf 15906218155) (lf 15906218155)) (lf 97926090784102505085681668) (lf 61029808365607)) (node (node (lf 32437673615379) (lf 3391835) (lf 32437673615379) (lf 32437673615379)) (node (lf 103916265447573) (lf 125359358771296) (lf 103916265447573) (lf 103916265447573)) (lf 8707854109071898132676) (lf 16980484325)) (node (node (lf 53328528777241) (lf 3244417) (lf 53328528777241) (lf 53328528777241)) (lf 34638710399003) (lf 8120967193) (lf 2089213)) (node (node (lf 100617059377319) (lf 11274616849) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705567) (lf 69825364451359) (lf 9482770506747171569856)))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 15436226662) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588483047582) (lf 141302345490653)) (node (node (lf 3422724115) (lf 3424567) (lf 3422724115) (lf 3422724115)) (node (lf 11879702695) (lf 12482838586) (lf 11879702695) (lf 11879702695)) (lf 4899528773) (lf 57731273269289)) (node (node (lf 4093911069) (lf 3457383) (lf 4093911069) (lf 4093911069)) (node (lf 104465954168982) (lf 139654889193596) (lf 104465954168982) (lf 104465954168982)) (lf 16040714439) (lf 16040943823)) (node (node (lf 11476967587) (lf 15033171973) (lf 11476967587) (lf 11476967587)) (lf 68723570860061) (lf 1810525) (lf 16980484317))) (node (node (node (lf 581639) (lf 3408153) (lf 581639) (lf 581639)) (node (lf 10994736881380318609451) (lf 14630469656) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197744825) (lf 6778806307)) (node (node (lf 46731190542357) (lf 3440961) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783085) (lf 128655746220096) (lf 106114751783085) (lf 106114751783085)) (lf 129206509478091) (lf 1925227)) (node (node (lf 8117414157133615939732) (lf 3424627) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953542169) (lf 12470404363979179180050) (lf 17248936113)) (node (node (lf 99517145063587) (lf 196615) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021037) (lf 105181121531399715324264476) (lf 2105473))) (node (node (node (lf 1286289) (lf 3178789) (lf 1286289) (lf 1286289)) (node (lf 4094009387) (lf 125355600674856) (lf 4094009387) (lf 4094009387)) (lf 97322144410151951708749891) (lf 13134568226422339960868)) (node (node (lf 10671546515) (lf 3178833) (lf 10671546515) (lf 10671546515)) (node (lf 3691405331) (lf 126458065109076) (lf 3691405331) (lf 3691405331)) (lf 7315628109) (lf 59930565189709)) (node (node (lf 10671579287) (lf 3441021) (lf 10671579287) (lf 10671579287)) (lf 136901614297257) (lf 1818774) (lf 811059)) (node (node (lf 56627600613411) (lf 15301640199) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244535) (lf 139103053717661) (lf 17249067201))) (node (node (node (lf 1695889) (lf 3309867) (lf 1695889) (lf 1695889)) (node (lf 12684992677) (lf 136351522422836) (lf 12684992677) (lf 12684992677)) (lf 125908377182403) (lf 13208337187768711561254)) (node (node (lf 10404368998033204142098) (lf 3277149) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103366442524820) (lf 138553498501216) (lf 103366442524820) (lf 103366442524820)) (lf 7449747535) (lf 16980484269)) (node (node (lf 87046200935750735069642768) (lf 196613) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 34638576050203) (lf 52233044189267) (lf 2089195)) (node (node (lf 127005338427555) (lf 12214255633) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405495) (lf 17114603743) (lf 3219847))))) (node (node (node (node (node (lf 286727) (lf 3350935) (lf 286727) (lf 286727)) (node (lf 8486322021408760414342) (lf 12886089792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200686117047) (lf 17114587355)) (node (node (lf 1695919) (lf 3244337) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 12214403126) (lf 3288719403) (lf 3288719403)) (lf 8412670172895966150788) (lf 130857454854342)) (node (node (lf 102815008776339) (lf 3514795) (lf 102815008776339) (lf 102815008776339)) (node (lf 30239992635415) (lf 138553766936676) (lf 30239992635415) (lf 30239992635415)) (lf 7449731143) (lf 69826438324327)) (node (node (lf 1008894837821505680) (lf 12214255621) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 11584834533905444192282) (lf 52232909905995) (lf 1794235))) (node (node (node (lf 73733) (lf 3293455) (lf 73733) (lf 73733)) (node (lf 8560118009301034123428) (lf 16912449553) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 70922862567473) (lf 141302345474257)) (node (node (lf 5570256915) (lf 3391803) (lf 5570256915) (lf 5570256915)) (node (lf 16040452267) (lf 126456320278586) (lf 16040452267) (lf 16040452267)) (lf 50033081294923) (lf 15638257893)) (node (node (lf 85837127663781805736280084) (lf 3457387) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35737953558581) (lf 12396576851988690042896) (lf 17114718415)) (node (node (lf 55528088969251) (lf 15704342533) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311901) (lf 51133398294605) (lf 2089087))) (node (node (node (lf 40134926082057) (lf 3244315) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204227498147) (lf 16643981336) (lf 129204227498147) (lf 129204227498147)) (lf 7121298999747529801888) (lf 7181459491)) (node (node (lf 117108525670547) (lf 3178821) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751766697) (lf 14630469704) (lf 106114751766697) (lf 106114751766697)) (lf 1053955576194228418) (lf 59930565173291)) (node (node (lf 2080595991) (lf 3408249) (lf 2080595991) (lf 2080595991)) (lf 35737953443865) (lf 6241820693) (lf 15906513073)) (node (node (lf 99517413531813) (lf 12214255623) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472877) (lf 121510733455565) (lf 70927023808577))) (node (node (node (lf 918828892453732484) (lf 3227943) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009381) (lf 139649252048936) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 129757943210180)) (node (node (lf 13745439023113) (lf 3342675) (lf 13745439023113) (lf 13745439023113)) (node (lf 33538661834789) (lf 123159932829786) (lf 33538661834789) (lf 33538661834789)) (lf 15906480331) (lf 68726792429613)) (node (node (lf 14966841503) (lf 3383707) (lf 14966841503) (lf 14966841503)) (lf 864792845495992488) (lf 8120967253) (lf 1693423836756508728)) (node (node (lf 56628540203047) (lf 16644104312) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956087) (lf 1826911) (lf 17249050849)))) (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 57727649128485) (lf 14228267092) (lf 57727649128485) (lf 57727649128485)) (lf 105015911309471) (lf 9371954918371161129118)) (node (node (lf 401425) (lf 3375413) (lf 401425) (lf 401425)) (node (lf 3154468903) (lf 125356540198966) (lf 3154468903) (lf 3154468903)) (lf 56630151028807) (lf 130857387475110)) (node (node (lf 981886983952629915) (lf 3424613) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11437260579666835849238) (lf 138553901154406) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027448519) (lf 69826438324271)) (node (node (lf 6644080675) (lf 12885991488) (lf 6644080675) (lf 6644080675)) (lf 35738222026797) (lf 12765570287955625000986) (lf 70926889492541))) (node (node (node (lf 1122437) (lf 3195157) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034107016) (lf 11274616856) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 96718788228421268019740704) (lf 1153045214564941984)) (node (node (lf 10403111059) (lf 3277117) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 139650460008506) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829174300739) (lf 15638257833)) (node (node (lf 14832345243) (lf 3211631) (lf 14832345243) (lf 14832345243)) (lf 35737953558569) (lf 15101206733) (lf 140203773452463)) (node (node (lf 55528357437477) (lf 16912449541) (lf 55528357437477) (lf 55528357437477)) (lf 95509714830349899919622172) (lf 68725718605853) (lf 1720445434923434078))) (node (node (node (lf 630801) (lf 3440927) (lf 630801) (lf 630801)) (node (lf 1053937981860438178) (lf 100066832859176) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933327044768) (lf 57731139264549)) (node (node (lf 954848892909928580) (lf 3162443) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7084346957107568115856) (lf 15704342600) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5436448843) (lf 13355938164705535475786)) (node (node (lf 6375596055) (lf 3506553) (lf 6375596055) (lf 6375596055)) (lf 94300641436780481776779288) (lf 120960574849172) (lf 1153052362330144976)) (node (node (lf 6641602578041397330052) (lf 589831) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7084401006900703232156) (lf 139103053766813) (lf 70926889394241))) (node (node (node (lf 253959) (lf 3424553) (lf 253959) (lf 253959)) (node (lf 11879686315) (lf 12080185396) (lf 11879686315) (lf 11879686315)) (lf 55530505183301) (lf 1062977070777794724)) (node (node (lf 84626873552489231146975240) (lf 3178841) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11363464594523139899412) (lf 136354072559706) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832738501) (lf 15906726093)) (node (node (lf 53328528793625) (lf 3506559) (lf 53328528793625) (lf 53328528793625)) (lf 1116998273120764072) (lf 8120868889) (lf 17181909176)) (node (node (lf 96218610196643) (lf 17046757502) (lf 96218610196643) (lf 96218610196643)) (lf 34638576148511) (lf 69825498701903) (lf 17249018049)))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 1597573) (lf 1597573)) (node (lf 89464347826474012186542088) (lf 15301640209) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371810785588751548590) (lf 6510321697)) (node (node (lf 1712273) (lf 3522869) (lf 1712273) (lf 1712273)) (node (lf 7449468967) (lf 138550679928886) (lf 7449468967) (lf 7449468967)) (lf 15503777987) (lf 57731273498665)) (node (node (lf 4093878299) (lf 3359079) (lf 4093878299) (lf 4093878299)) (node (lf 101717107859607) (lf 139653681234026) (lf 101717107859607) (lf 101717107859607)) (lf 14966972619) (lf 13503584176538449985582)) (node (node (lf 6644129827) (lf 14228168788) (lf 6644129827) (lf 6644129827)) (lf 33539064504349) (lf 14967087323) (lf 1711438235534327868))) (node (node (node (lf 73735) (lf 3211543) (lf 73735) (lf 73735)) (node (lf 58827831861283) (lf 12885426200) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744829) (lf 6913040483)) (node (node (lf 46730922074131) (lf 3350935) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737416605737) (lf 123158187999296) (lf 35737416605737) (lf 35737416605737)) (lf 12175328513094859710530) (lf 136904835899561)) (node (node (lf 12684861589) (lf 3482023) (lf 12684861589) (lf 12684861589)) (lf 66524279136297) (lf 5704933395) (lf 16040960177)) (node (node (lf 88255274378863047984037892) (lf 139271) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472891) (lf 68725718556749) (lf 1720444884026638398))) (node (node (node (lf 630813) (lf 3359011) (lf 630813) (lf 630813)) (node (lf 1417261) (lf 116559507521576) (lf 1417261) (lf 1417261)) (lf 5570601027) (lf 13134568226422340206628)) (node (node (lf 30238650343447) (lf 3490125) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187603) (lf 119860995244116) (lf 3557187603) (lf 3557187603)) (lf 7315529805) (lf 1071986469458493610)) (node (node (lf 10805829783) (lf 3375485) (lf 10805829783) (lf 10805829783)) (lf 136901614297269) (lf 120960574849172) (lf 1153052362061512880)) (node (node (lf 8412526040113757855876) (lf 14630469639) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298010295745849426076) (lf 139103322218701) (lf 141304358969569))) (node (node (node (lf 9961593105864873607174) (lf 3195179) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686309) (lf 125356405981236) (lf 11879686309) (lf 11879686309)) (lf 97926681079912863791333380) (lf 61029808136231)) (node (node (lf 50031738740763) (lf 3440987) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716973625493) (lf 126458870415456) (lf 101716973625493) (lf 101716973625493)) (lf 1695823) (lf 15906676941)) (node (node (lf 53330676293661) (lf 1089543) (lf 53330676293661) (lf 53330676293661)) (lf 33539064487963) (lf 8120770585) (lf 2072811)) (node (node (lf 127005338443943) (lf 11275477032) (lf 127005338443943) (lf 127005338443943)) (lf 69823216672815) (lf 12913153249393756454942) (lf 3162371)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 101716705222823) (lf 15704342545) (lf 101716705222823) (lf 101716705222823)) (lf 9371806279240076607646) (lf 123710025212065)) (node (node (lf 5570207763) (lf 3473719) (lf 5570207763) (lf 5570207763)) (node (lf 12819243183) (lf 116560715481146) (lf 12819243183) (lf 12819243183)) (lf 5436416069) (lf 66527500738633)) (node (node (lf 6241394717) (lf 3539303) (lf 6241394717) (lf 6241394717)) (lf 101167352037526) (lf 16040845519) (lf 16040943791)) (node (node (lf 11476983971) (lf 15033475168) (lf 11476983971) (lf 11476983971)) (lf 35738221977645) (lf 53332555817045) (lf 16980484285))) (node (node (node (lf 1122439) (lf 3424537) (lf 1122439) (lf 1122439)) (node (lf 96218878664867) (lf 15033171992) (lf 96218878664867) (lf 96218878664867)) (lf 106115691323553) (lf 7181492323)) (node (node (lf 46732801155093) (lf 3522881) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702701) (lf 136352327729216) (lf 11879702701) (lf 11879702701)) (lf 120410282221763) (lf 61030211084387)) (node (node (lf 1302559) (lf 3473779) (lf 1302559) (lf 1302559)) (lf 66524816023605) (lf 1744981) (lf 16040730801)) (node (node (lf 125905424130211) (lf 1105944) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021021) (lf 123709890978005) (lf 70927023841401))) (node (node (node (lf 1679505) (lf 3227941) (lf 1679505) (lf 1679505)) (node (lf 7315234859) (lf 126455112319016) (lf 7315234859) (lf 7315234859)) (lf 13356277955) (lf 130307766132933)) (node (node (lf 12282159251) (lf 3211601) (lf 12282159251) (lf 12282159251)) (node (lf 3959840803) (lf 128657088397396) (lf 3959840803) (lf 3959840803)) (lf 100344827939109294114947140) (lf 59930565189677)) (node (node (lf 12819095707) (lf 3473789) (lf 12819095707) (lf 12819095707)) (lf 106115288703145) (lf 1622166) (lf 679987)) (node (node (lf 30239724216359) (lf 15435874311) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244511) (lf 8265136760400524181660) (lf 141304358772929))) (node (node (node (lf 1302663) (lf 3457325) (lf 1302663) (lf 1302663)) (node (lf 15906218149) (lf 138550545711156) (lf 15906218149) (lf 15906218149)) (lf 125908377247941) (lf 13208364209916567142438)) (node (node (lf 87421711769747) (lf 3342685) (lf 87421711769747) (lf 87421711769747)) (node (lf 101167217803412) (lf 139653010145376) (lf 101167217803412) (lf 101167217803412)) (lf 5302214727) (lf 139104127590605)) (node (node (lf 123705863954589) (lf 1089560) (lf 123705863954589) (lf 123705863954589)) (lf 11584834534455804051498) (lf 52233044189259) (lf 2089179)) (node (node (lf 127005875298467) (lf 12215001142) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405487) (lf 15101321375) (lf 3227907))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 8486322024707295297670) (lf 589841) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200686117039) (lf 14967070879)) (node (node (lf 927837191354318982) (lf 3260721) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 116560447045686) (lf 3288719399) (lf 3288719399)) (lf 1026937276964839556) (lf 130857454854310)) (node (node (lf 120409073901723) (lf 3260771) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437260579666835947558) (lf 139653278580836) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7449862223) (lf 61030076833871)) (node (node (lf 1335331) (lf 12482723845) (lf 1335331) (lf 1335331)) (lf 855787295844155546) (lf 52232909905947) (lf 1144052859522465978))) (node (node (node (lf 172037) (lf 3326223) (lf 172037) (lf 172037)) (node (lf 8560081976655523119240) (lf 16912621692) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 70922862469153) (lf 123709890896033)) (node (node (lf 82814444134824463330082835) (lf 3440955) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226791) (lf 128655343566906) (lf 12819226791) (lf 12819226791)) (lf 50032947060803) (lf 136904835916005)) (node (node (lf 10805813403) (lf 3178861) (lf 10805813403) (lf 10805813403)) (lf 31339772813353) (lf 123709085573325) (lf 17114718383)) (node (node (lf 29140078338083) (lf 15704563818) (lf 29140078338083) (lf 29140078338083)) (lf 68723570810925) (lf 68725718605909) (lf 70927023726655))) (node (node (node (lf 79174032212100) (lf 3277083) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816082649251) (lf 16912449560) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545776) (lf 106993846205060452603936802)) (node (node (lf 117110136283283) (lf 3227973) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686313) (lf 15033172040) (lf 11879686313) (lf 11879686313)) (lf 1053962173398221003) (lf 59930564976683)) (node (node (lf 4228112411) (lf 3424633) (lf 4228112411) (lf 4228112411)) (lf 66524816023593) (lf 12544200348022960848916) (lf 17248886993)) (node (node (lf 125905692598437) (lf 12482723847) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472861) (lf 139103053766869) (lf 70927023611969))) (node (node (node (lf 253969) (lf 3309863) (lf 253969) (lf 253969)) (node (lf 7315234853) (lf 100067638165556) (lf 7315234853) (lf 7315234853)) (lf 55530236715075) (lf 129757943210148)) (node (node (lf 3825410071) (lf 3375445) (lf 3825410071) (lf 3825410071)) (node (lf 11363464596172608782372) (lf 125358956118106) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027432133) (lf 13429720636300764741676)) (node (node (lf 8191210140627843104918) (lf 3408255) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116998273120780468) (lf 6510256153) (lf 141303956185273)) (node (node (lf 88858040197222780681601030) (lf 16912449543) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823350956079) (lf 53332690034767) (lf 17249050817)))) (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89462576903014139050622984) (lf 14630469649) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551833775) (lf 1843297)) (node (node (lf 663569) (lf 3391797) (lf 663569) (lf 663569)) (node (lf 4228243499) (lf 126456051843126) (lf 4228243499) (lf 4228243499)) (lf 56630151012419) (lf 1908841)) (node (node (lf 1286173) (lf 3457381) (lf 1286173) (lf 1286173)) (node (lf 11437260579116744491030) (lf 139653412798566) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966989007) (lf 69826438291535)) (node (node (lf 2886000675) (lf 589829) (lf 2886000675) (lf 2886000675)) (lf 35738222026781) (lf 12765570287955624935450) (lf 68726792364093))) (node (node (node (lf 1220741) (lf 3227925) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 12080021528) (lf 1400875) (lf 1400875)) (lf 96718788228420168508112928) (lf 9445746397716005126304)) (node (node (lf 84672462880915) (lf 3309885) (lf 84672462880915) (lf 84672462880915)) (node (lf 1450033) (lf 12885491776) (lf 1450033) (lf 1450033)) (lf 58829979639883) (lf 136904835915945)) (node (node (lf 10805813397) (lf 3285391) (lf 10805813397) (lf 10805813397)) (lf 35737953558553) (lf 1008921229322190992) (lf 9372022478413690945710)) (node (node (lf 55528894308389) (lf 16912523388) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187765) (lf 68725987057749) (lf 1720445434923434046))) (node (node (node (lf 368645) (lf 3178785) (lf 368645) (lf 368645)) (node (lf 1053944579064430763) (lf 102265856147496) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602263833815416992) (lf 59930162520101)) (node (node (lf 954862087049461892) (lf 3195211) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3691421747) (lf 16643981384) (lf 3691421747) (lf 3691421747)) (lf 5167996997) (lf 13355938164705535475754)) (node (node (lf 6375858207) (lf 3539321) (lf 6375858207) (lf 6375858207)) (lf 94300641436780481642561560) (lf 14765695124) (lf 1153052362330144944)) (node (node (lf 8412490009117514285188) (lf 1105992) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401697964) (lf 123709890928845) (lf 70926620958785))) (node (node (node (lf 647175) (lf 3457321) (lf 647175) (lf 647175)) (node (lf 11611234469) (lf 116560312827956) (lf 11611234469) (lf 11611234469)) (lf 55531042054213) (lf 1892455)) (node (node (lf 1269787) (lf 3342681) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608667668) (lf 138553095848026) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906480325) (lf 15906726061)) (node (node (lf 53330676293663) (lf 3539327) (lf 53330676293663) (lf 53330676293663)) (lf 1531963) (lf 8120967241) (lf 16712007864)) (node (node (lf 100616656707747) (lf 196625) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705591) (lf 69825498701855) (lf 141303956119745)))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 15302008932) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9371810785588751548574) (lf 106390194929471084095471648)) (node (node (lf 1543675923) (lf 3359031) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 139650191573046) (lf 7449600047) (lf 7449600047)) (lf 15503843527) (lf 66527500755017)) (node (node (lf 6241361947) (lf 3408231) (lf 6241361947) (lf 6241361947)) (node (lf 105015642742935) (lf 138555109113976) (lf 105015642742935) (lf 105015642742935)) (lf 16040714443) (lf 16040943847)) (node (node (lf 87650737709102135901454371) (lf 14630469637) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860085) (lf 14967070875) (lf 14020102025498287898684))) (node (node (node (lf 188423) (lf 3227927) (lf 188423) (lf 188423)) (node (lf 10994520702001000833058) (lf 589848) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691389105) (lf 7181475939)) (node (node (lf 46732801122323) (lf 3375425) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215841098488869093392) (lf 125357211287616) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 113813212455107) (lf 16712016041)) (node (node (lf 14832345237) (lf 3359091) (lf 14832345237) (lf 14832345237)) (lf 66524279136281) (lf 6107586627) (lf 17248936169)) (node (node (lf 88255274414894044026257412) (lf 1187847) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 103916399665325) (lf 68725718556701) (lf 17114718399))) (node (node (node (lf 630829) (lf 3457315) (lf 630829) (lf 630829)) (node (lf 3288703019) (lf 119858042454056) (lf 3288703019) (lf 3288703019)) (lf 5570617411) (lf 13134550210374361710628)) (node (node (lf 10256524826167014998022) (lf 3359055) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3959873587) (lf 123159530176596) (lf 3959873587) (lf 3959873587)) (lf 6241755205) (lf 1941613)) (node (node (lf 12819112095) (lf 3391869) (lf 12819112095) (lf 12819112095)) (lf 106115288719529) (lf 14966907031) (lf 1153051262549885104)) (node (node (lf 1368103) (lf 15033171975) (lf 1368103) (lf 1368103)) (lf 9298023808193998979228) (lf 139103322218653) (lf 141304358969537))) (node (node (node (lf 1302673) (lf 3244331) (lf 1302673) (lf 1302673)) (node (lf 12685025453) (lf 126455917625396) (lf 12685025453) (lf 12685025453)) (lf 117111747289283) (lf 13208364209916567371846)) (node (node (lf 50031738707987) (lf 3490139) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996881045) (lf 128657893703776) (lf 103915996881045) (lf 103915996881045)) (lf 5436465227) (lf 15906676909)) (node (node (lf 53330676293657) (lf 139269) (lf 53330676293657) (lf 53330676293657)) (lf 34638576115755) (lf 1549291054011318296) (lf 2072795)) (node (node (lf 127005875314855) (lf 12080021521) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672799) (lf 15101321435) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 15704662122) (lf 128104984289447) (lf 128104984289447)) (lf 1581121) (lf 141302345490641)) (node (node (lf 1812127763) (lf 3522871) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 119859250413626) (lf 16040468655) (lf 16040468655)) (lf 7047028805) (lf 66527500738601)) (node (node (lf 4093878293) (lf 3359083) (lf 4093878293) (lf 4093878293)) (lf 855785096552431766) (lf 8781650092566125297862) (lf 17114718439)) (node (node (lf 93469629776035) (lf 15301640197) (lf 93469629776035) (lf 93469629776035)) (lf 35738221977629) (lf 53332555817037) (lf 16980353213))) (node (node (node (lf 1237127) (lf 3490073) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 15301640216) (lf 102816082665643) (lf 102816082665643)) (lf 106115557171361) (lf 6913024067)) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783081) (lf 138551351017536) (lf 106114751783081) (lf 106114751783081)) (lf 129206375243971) (lf 61030211084363)) (node (node (lf 2214846491) (lf 3539315) (lf 2214846491) (lf 2214846491)) (lf 31339638497305) (lf 5704933397) (lf 17248919785)) (node (node (lf 99517413499043) (lf 11274616839) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138605) (lf 123709890977997) (lf 70927023841377))) (node (node (node (lf 1417373) (lf 3309861) (lf 1417373) (lf 1417373)) (node (lf 3288703013) (lf 128654135607336) (lf 3288703013) (lf 3288703013)) (lf 13624713411) (lf 130307766132901)) (node (node (lf 12282224791) (lf 3162451) (lf 12282224791) (lf 12282224791)) (node (lf 3959840787) (lf 136353669906516) (lf 3959840787) (lf 3959840787)) (lf 14027432139) (lf 68726792478797)) (node (node (lf 14966579355) (lf 3506557) (lf 14966579355) (lf 14966579355)) (lf 136902151184565) (lf 14899789974) (lf 203416228479026)) (node (node (lf 56628003282983) (lf 15704342535) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956091) (lf 9298167940976811278492) (lf 17249050873))) (node (node (node (lf 1433735) (lf 3522861) (lf 1433735) (lf 1433735)) (node (lf 15906349229) (lf 139650057355316) (lf 15906349229) (lf 15906349229)) (lf 954875284410613892) (lf 13208364209366475784230)) (node (node (lf 102815008792731) (lf 3318163) (lf 102815008792731) (lf 102815008792731)) (node (lf 103366241058964) (lf 126459138850916) (lf 103366241058964) (lf 103366241058964)) (lf 6375989323) (lf 139104127590573)) (node (node (lf 123708011454623) (lf 11274616837) (lf 123708011454623) (lf 123708011454623)) (lf 11584834534455804051482) (lf 52233044189211) (lf 2089147)) (node (node (lf 127005875364007) (lf 12482723857) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405471) (lf 140202833862863) (lf 3260675))))) (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 1187912) (lf 1384489) (lf 1384489)) (lf 140200686117023) (lf 17114587343)) (node (node (lf 139273) (lf 3309873) (lf 139273) (lf 139273)) (node (lf 4228259887) (lf 119858981978166) (lf 4228259887) (lf 4228259887)) (lf 1630279) (lf 1071984270166769830)) (node (node (lf 837756402579759250) (lf 3375461) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579666835947542) (lf 128658296356966) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 100949364644900102929465414) (lf 61030076833839)) (node (node (lf 2617548835) (lf 12483338298) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 50033349713947) (lf 2072701))) (node (node (node (lf 303109) (lf 3522835) (lf 303109) (lf 303109)) (node (lf 8560118005452542083208) (lf 17046683665) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 96718788228421268288241712) (lf 1153045214564942032)) (node (node (lf 10134659219) (lf 3506491) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 136351925076026) (lf 16040452263) (lf 16040452263)) (lf 58829979623499) (lf 128108608659625)) (node (node (lf 10537361557) (lf 3309933) (lf 10537361557) (lf 10537361557)) (lf 31339772813337) (lf 14027448525) (lf 131407411994799)) (node (node (lf 55528894275619) (lf 16643981317) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810909) (lf 51133398294557) (lf 70927023595583))) (node (node (node (lf 237585) (lf 3440925) (lf 237585) (lf 237585)) (node (lf 129204361715875) (lf 17046683672) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545760) (lf 1876069)) (node (node (lf 117110136348821) (lf 3227975) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460909) (lf 15301640264) (lf 12953460909) (lf 12953460909)) (lf 1053962173263995074) (lf 61030076801067)) (node (node (lf 6375596059) (lf 3449251) (lf 6375596059) (lf 6375596059)) (lf 66524816023577) (lf 121510330671253) (lf 17248886961)) (node (node (lf 125906229469349) (lf 12483354682) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971885) (lf 121510733455517) (lf 70926889590881))) (node (node (node (lf 385041) (lf 3375401) (lf 385041) (lf 385041)) (node (lf 7315365933) (lf 102266661453876) (lf 7315365933) (lf 7315365933)) (lf 55530505150531) (lf 127558718357668)) (node (node (lf 2214797333) (lf 3391829) (lf 2214797333) (lf 2214797333)) (node (lf 11363464596172608782356) (lf 126458467762266) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832771277) (lf 13429788191944845393964)) (node (node (lf 1318945) (lf 3441023) (lf 1318945) (lf 1318945)) (lf 1116994424628740264) (lf 8120868937) (lf 17181909224)) (node (node (lf 88859811084653856798556166) (lf 16912539772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823350956063) (lf 69825498701915) (lf 141304224555201)))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678582308) (lf 15033171985) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551833759) (lf 6510338141)) (node (node (lf 1319057) (lf 3424565) (lf 1319057) (lf 1319057)) (node (lf 7449468971) (lf 128655075131446) (lf 7449468971) (lf 7449468971)) (lf 12027628456416746422278) (lf 66527500755045)) (node (node (lf 2214830107) (lf 3506533) (lf 2214830107) (lf 2214830107)) (node (lf 105015777091751) (lf 136355146301546) (lf 105015777091751) (lf 105015777091751)) (lf 16040730831) (lf 69826438291503)) (node (node (lf 3422871587) (lf 1089608) (lf 3422871587) (lf 3422871587)) (lf 68723839311931) (lf 12765561280206010400794) (lf 1711438235534458972))) (node (node (node (lf 1351813) (lf 3277077) (lf 1351813) (lf 1351813)) (node (lf 58827831877675) (lf 12214255640) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421881) (lf 1153045214564843680)) (node (node (lf 1220629) (lf 3162431) (lf 1220629) (lf 1220629)) (node (lf 26941189365801) (lf 116561118134336) (lf 26941189365801) (lf 26941189365801)) (lf 58829979607107) (lf 16712016101)) (node (node (lf 12684894365) (lf 3309935) (lf 12684894365) (lf 12684894365)) (lf 66524816023607) (lf 6107603027) (lf 17248936173)) (node (node (lf 55528894341157) (lf 17046683653) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187757) (lf 68725987057741) (lf 1720445434923302974))) (node (node (node (lf 630789) (lf 3211553) (lf 630789) (lf 630789)) (node (lf 1053944578930204834) (lf 105564391079976) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1597507) (lf 59930430971941)) (node (node (lf 1237015) (lf 3293515) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 16912449608) (lf 3959857203) (lf 3959857203)) (lf 6241755211) (lf 13355929156955920744490)) (node (node (lf 86441664369572614550798358) (lf 3187075) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115288719541) (lf 14295793812) (lf 1071986469257216176)) (node (node (lf 8412526037914533249156) (lf 14227767303) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401697948) (lf 139103322218709) (lf 14167680482238152835136))) (node (node (node (lf 385055) (lf 3522857) (lf 385055) (lf 385055)) (node (lf 12684992683) (lf 119858847760436) (lf 12684992683) (lf 12684992683)) (lf 55531042086981) (lf 61029942616103)) (node (node (lf 50031738724379) (lf 3359067) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916265447589) (lf 139652607492186) (lf 103916265447589) (lf 103916265447589)) (lf 15906611405) (lf 130307900350637)) (node (node (lf 35736342732825) (lf 3178881) (lf 35736342732825) (lf 35736342732825)) (lf 34638710399019) (lf 6510157849) (lf 140754200363192)) (node (node (lf 127004935774371) (lf 1187864) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705583) (lf 69825364451407) (lf 17248821441)))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678565896) (lf 15435874321) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9371810785588751483038) (lf 123710025212113)) (node (node (lf 1812111379) (lf 3408183) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 105565599039546) (lf 11879702699) (lf 11879702699)) (lf 1035941177349128326) (lf 66527500754985)) (node (node (lf 2214830101) (lf 3424615) (lf 2214830101) (lf 2214830101)) (node (lf 104465954168998) (lf 139654620758136) (lf 104465954168998) (lf 104465954168998)) (lf 14966972615) (lf 17114718443)) (node (node (lf 11208532131) (lf 14630821978) (lf 11208532131) (lf 11208532131)) (lf 68723570860077) (lf 999920078253801626) (lf 1711436585126035516))) (node (node (node (lf 319495) (lf 3375385) (lf 319495) (lf 319495)) (node (lf 10994736874783114616866) (lf 14227767320) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691389089) (lf 6778806339)) (node (node (lf 29139004497941) (lf 3408193) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 126456722931776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 120410416455883) (lf 1117020816129425576)) (node (node (lf 14832607389) (lf 3391859) (lf 14832607389) (lf 14832607389)) (lf 35737953542185) (lf 6107586579) (lf 16040927441)) (node (node (lf 95119098552483) (lf 1187975) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 105180088500219139439820828) (lf 1153061708313116862))) (node (node (node (lf 9887797121271134814212) (lf 3522851) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3020251173) (lf 123156577386536) (lf 3020251173) (lf 3020251173)) (lf 6644392003) (lf 13134568224772871192612)) (node (node (lf 100615985488019) (lf 3408207) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691405347) (lf 125358553464916) (lf 3691405347) (lf 3691405347)) (lf 7315497029) (lf 68726792478821)) (node (node (lf 14966595743) (lf 3416479) (lf 14966595743) (lf 14966595743)) (lf 136902151184567) (lf 1818822) (lf 811091)) (node (node (lf 30239321546787) (lf 15033491552) (lf 30239321546787) (lf 30239321546787)) (lf 1564735) (lf 139103053717709) (lf 17249067233))) (node (node (node (lf 1433745) (lf 3260715) (lf 1433745) (lf 1433745)) (node (lf 15906250925) (lf 128654940913716) (lf 15906250925) (lf 15906250925)) (lf 125907840311491) (lf 13208364209916567371814)) (node (node (lf 10404224882845128286226) (lf 3178845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103366442524836) (lf 136354475212896) (lf 103366442524836) (lf 103366442524836)) (lf 6376005711) (lf 16980484301)) (node (node (lf 87045020344130017658339344) (lf 1187973) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 34638576115739) (lf 1794139) (lf 2072763)) (node (node (lf 100617059360931) (lf 12080783412) (lf 100617059360931) (lf 100617059360931)) (lf 96111964126363120197550110) (lf 15101321423) (lf 3195139)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 128105521225897) (lf 16643981329) (lf 128105521225897) (lf 128105521225897)) (lf 70922862583857) (lf 123710025113761)) (node (node (lf 5570224147) (lf 3211577) (lf 5570224147) (lf 5570224147)) (node (lf 11745452199) (lf 123157785346106) (lf 11745452199) (lf 11745452199)) (lf 4899512329) (lf 57731139051561)) (node (node (lf 6241361941) (lf 3391851) (lf 6241361941) (lf 6241361941)) (lf 104465886920854) (lf 1712209) (lf 16040911055)) (node (node (lf 1351717) (lf 15301910628) (lf 1351717) (lf 1351717)) (lf 68723839311925) (lf 68725987057755) (lf 141304224522429))) (node (node (node (lf 1368199) (lf 3162395) (lf 1368199) (lf 1368199)) (node (lf 129204361732267) (lf 15435874328) (lf 129204361732267) (lf 129204361732267)) (lf 106115557105825) (lf 6913024035)) (node (node (lf 83418980732527781374738436) (lf 3424579) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702697) (lf 139650862661696) (lf 11879702697) (lf 11879702697)) (lf 129206509461699) (lf 61030211084331)) (node (node (lf 4228128799) (lf 3252619) (lf 4228128799) (lf 4228128799)) (lf 66524279119913) (lf 51132995624981) (lf 15906709713)) (node (node (lf 125905692565667) (lf 12080021511) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138589) (lf 139103322218715) (lf 70927023841345))) (node (node (node (lf 1679517) (lf 3162407) (lf 1679517) (lf 1679517)) (node (lf 4094042157) (lf 136350717116456) (lf 4094042157) (lf 4094042157)) (lf 13624729795) (lf 128108474179749)) (node (node (lf 819742003734659206) (lf 3227987) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 92484965266054652776169490) (lf 138552693194836) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 13758980293) (lf 68726792478765)) (node (node (lf 12819095703) (lf 3539325) (lf 12819095703) (lf 12819095703)) (lf 136901614280873) (lf 14899789974) (lf 2039929)) (node (node (lf 56628540153895) (lf 15704580202) (lf 56628540153895) (lf 56628540153895)) (lf 35738356211759) (lf 9298154428528259072156) (lf 141304224751841))) (node (node (node (lf 1433759) (lf 3178801) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 102266795671606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1026932878448541828) (lf 131407277777063)) (node (node (lf 120407194837147) (lf 3342687) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163456660) (lf 128658162139236) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731147) (lf 9298226494919463764140)) (node (node (lf 123708011454621) (lf 12080021509) (lf 123708011454621) (lf 123708011454621)) (lf 11584834534455803985946) (lf 51133398278219) (lf 1925339)) (node (node (lf 6715398561535624495238) (lf 12483436602) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691372719) (lf 140202833862815) (lf 3293443))))))
set_option maxRecDepth 524288 in
private def p2454279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15bc5034cc7997228a46618a250bc6166403c807506ae0d4c1ac8a0313ee27cc3df839f0f26254c4ac880d100e258448587ab0e02331c3f48cc98b26182a663c09301221d9c34686a90ea21abc50c86d5186a2852662c86f042d330e652807900ea17142e7860a998301d44db805b12ee037c00e80a708fe153a65fc2cd05c932662438c98997b02bc65b4cbb868e27ba65cc05900b617e430187710bb932de231854e986b06b45b54895986a225265ac56d140d32ce190876a99631b543284caf81760ba2656c1df0ced32966528a0a976f077c3ae8677176e24da655c3051953259c44cc9471131329665289ee994f1abc50a4ca58ad2281a651c9671943251c48b4c9f835a0b945cc8b6c993b1bc43324c9b835a0bb264cc7010ce9325e1af876896972d2c3294c9583f61a2a5d9c3dd176522ee4b684291017202c45d4c938e0619d2648c2d5060d2c86590890a991f0d4c17b4c8d8e0619da645c46b0ca132262578590990f1b5c3cb4c8587b20c1a641c7c918fd3206231855098ff1b5c3c84c7d83be19e23fbc9510fed2cf60ba842c8ff31fe42348b3c96772cec0394c7b84c609742164c79859a0c1a61fc703187d31de05b82e698eb0e242144c7386760b3c1c482e498e31cb43a8480f901e015a637c5e30f6531b634d8b3788da19423fac7f5166d31ae201844a98d30e7c3e4879298cf02ec1734c6580e61c4441188fd125d318e11782330b16162407780f5095e129c59a48cb9732194a241c94f11950f3e22e84df09050f361e7805d07993186319863516121c545874c5f8f26254c40689611651303e2958c0e974b0f145d24c5d89d213943314c5b8e4207e43424c5986aa0c5a62bc17f0baa18aa622c495188903fe07f859698ab13ac23e4c5389263144341855f0e421c7c06e808498a3007c24986830d121c840ff4c4f8e421d4a626c08f012618bc508499f8d1a00bc018898f0d3e199c4cf4c4b859a0b3c53f877d152931266248ac90d3e296a624c6910d2629422e5c15302be11222e4c5cb0b9130de28a85090ea524763cb8953101a247449a86cb0b061d72446cc371119311e2fb8626985325243b14893912630a43b14c458e3e1a0a621c6ab0d0931064d186d7133930fe1f187ac987b0c843b74c3b8f1e30e65ca8952986f255c4344c3592c6241a619c3e30f5d008e013802303be1a641094c318fd61daa617c913120d30b64d08b8d133922c603983f7104224b44584c2b838e1ac433244f9838e1ac4374866489ef13dc27c4bcf86b62f3a5d5c35b175530a6405894c97a30eb417b482586b62f42401c07310062092613c39506f9309660c87aa9847116c24b4c218e1a1eaa60fc2cd05d130761a9876c98371bcc031486f901621ba435c94710d530665ca8906982f0d6460ac6b50ed9304e6058792969f2d3c33c4b8d8052009c5c64c118dee1be40968062981f1bcc3aa4b2d8dee2cb2606c4031761302e590888e981318cc33a4c078c6619e2602c3f90631300e0fa8684980324244344bff854a02125fec5ef0e121eca5fdc3530ed52fe65fa88b689f313e43d54bf786ba1daa5fac95711192fce2fa855897e31ad43b4490992ae24225f7cb2f10cd20f6481883c97db1c0c33e4beb912a258c45a4be9900e251241fc94f107d2f9e3d785050f59207603980f9103a21064a8884097cb12d42304be3972e1eba5f0c9190cf12f7e357876697bb0d4c18c486d871e1e4a404c80910d92f6e3ae888b12c624d25ecc4750a911bf637e806297af1ab45eac3610ed12f4e0cc824a97a30b242214bcf8592112a5e6c7931797250c5e4c95712a92f1e3f68766978b2e544454bc38fd21daa5e0c5fb0ab12efe3548766977b0d743b44bbb965e222a5dcc6b517392ede4028914976b1f045d9c5e70f5d2ec61a78318975f17e42ac4b8b971621b25d6c6050abd2eae164844c97530e241bd4ba79016224a5d2c3c300c52e8e4a18957111a0ba25d0c35106352e7e3f0876a91cf255c4734b9d86be1db25cdc655173324344484b9792822e564b1896084470b241114b93922625025c8c59f0f252e3e2458674971b18cc32a4b8b92662522431c93f10c52e261ab8768970f0dec450c80d11412e16013802505d12e0e1ab876a97030d743f58768918f24fc4634b7f8c761d725bec6f10f412d265a4888c96f714bc4c84b7986a60c6a5bbc7e90ecd2dd64228877925a21da5b9c2cf072a0b925b8c7bb0ec52dbe445891392c6244a5b6c46d0ca92dae319865296d31f4c3b54b67877a018a5b2c2cd12c2259c4068807111622d444c82e7085203841834b63850608d2461c8cb129e230a5b0c6670cca13b437a806296bf199c33284ed08f92d4e28c8b5296bb1eec3d64b5b8c6a1b5c3654b598c6a1b5c5a886cb16af254c5aac96312392d4e154808496a30e7c3df8790969f244c5a6c96310cd2d2e4848b4992ae250a5a3ca3b017629c25a2c3050cee2d0e44d8919926624625a0c1e103c62c96592800c921b20244864b3f83be0c1259ec7f7001917262e480629677207459cc05710231fe44084b378fe6003259ac00d00ae1fcc4a7880e96670c14598c941165f258c44a4b2d8df2018a595c8cb129e2362594c3ed0f592c9e1cf8790964b01cc3fb895110392c8e40e80729643201c4ac4b1f83ea1a2258ec33b15012c6e194832f14d1) (ReplayFast.packedGroup 6 0xb406440cd805a0332065c02d0195024604882ca808b023c0c0403b807601125b1c25516c5060e047818296a701045a940df807a037a0ffc03f03fd11f6018847c83a700bc0e94203807e080a102c03f0409080601f820088ff00c423f4485806212120e8c02f03a1073601781cc839f00bc0e741cb805e072a690c08f1a4130be26f8c2e99fb33fc67e43cf80620f3a6b4c6b30ed91fce319863d0c7e00340d987f3129e21626b3c175067210a21eac06107a92dfe2948d66926f255c49b8b7e9acf17dc3174945928a251c6b2c9670f59358e5428335146d358628d850d0ea5357e3a6850f0ea935766a58adc9ab7054c2ac4d5986c21fac68f49239266248a6abc60f0f553556172888f928e223a48fc957123d354e2b98ac09aa32f5456e8d4d9a9a2b026a7c6eb0dda018a40dc81b00e535362b98a369a9715b45604d498ada2b526a3c5b11a8b0e9c3c94d43852a0a4c1824d4187ea34fe2f687ae9a7b02dc1d382e69a77047c173481780ae23f440b4d398b3e2b4a5eac7eb0d6a2f52274c74d09d21d4a69bc17f089134d63198ad69a6717d42ab47f78fee0032408c05710222202462c93f118934c61438285060934be05782e69a5b06640e84d2b8b3e1e3a694c1e10c7e19da693c7030f5534960e38bd09a47178c2ab4d2182a204940c14d1f8d661da268ec4910aad346e25f846098371bd460d4d198ca6196431b84709a2f07d418b4d1585aa0fb41be4d1396521eb4688c3dd1501343e0fd831e882b057c0b185588827105403f84129a1b102c5a94d0b96920b92684c5d90bae018a683c5d30baa018a682c05f00c20f2a681c68f0ec62e4c33c4d0185f60bdc09980ca99ff1dec3c18aaa99fb2bbc3be8a9c99f72a941c78ab896bf2d7c67cc0310ccd33de274852c99eb1f2c6614cf3865633c616a83d9060933be3e88766992f1ad464b4ced926e1d725a2c63b168933ae0dd866499d3057c2ac4cd583be27fc33a4ccf8fa22efa5ffc03f17fd331e01680310a9d32ee16782cd14fd31360d68c4d186932d63198635160d300660082129037253c40d4c4d97320b92617c45d09852d3633a8c2f0ca128a616782e493ff2d0c18249fb8dae1e3a4fbc093011e18ba485c7150d0523a64a388e89077251c485405980b21dd42ed4079928e20ea03accb512d101662ed8805144a01643dc8c4d0f7a01e202cc07513f628946748a210bb620142cc8559019e01644ff89f6943b1f543b54a1987c625524ffc77f0f0628744ff8079072a317c1f6870312aa286450189b78fd62efa02dc3630ed901662ed80590b7628446748a21100a01d44f7807913f6331c2ac80cf144a016c4bbc7eb17ed016e4fd8a0302ea0cb43c189ff071e0b542148beb060d01664028ce91442024c047805900b6333c2f04955859a330c1918cba80eb33a4510880519aa33a451085db100a016402d85990bc215642ab80db186201d403cc77b145101de357876c80eb28943d189ef1422280c0ba807700ea26dc03c895512ee1db435a8497003e080418b8783082d25de02c8977136e01e41a980c91846153a4aac7a3140601dc03a8977136e124c01081fb0f0627fc20b886d071e0f7418b89550642255c5a64c3186ae30c2674c5db13de15c42b58a110b76282a663c3ed198d336e31d87031959331e3c189fe9977256444c8306913b22f444e4cb5923219d23ccc957198d176e4028093011e016402d87990bb632ec2ef47998f32288466d85cf1969339e5cb87aa99cb33043d74917928e245c671c67518e3121c2ab479999b61e643b88a288f33338c66d87a30ee61e64049809100ee01e45df8c7099c71f7466d4ce199461eaa66fc1ef0d0933765e5876299b7016402d85dd100a33545108a0719b315cc4f74cd58126023c667c7e90c5d33361eb831699931a943424cc792aa1e3a661c39f0f2533065cb876299771f8c3174cb987ba1eb2653c6350ca5207e40f8072994b1a8c3314b578e021d42480c90312012d3e057854e969b22dc2144a1596ae1b324f9c6d50cc925861ca8792901b1ad43b348078eba084c5a68934900b329465c8a291986289465d89fb100a1ee43dd87bf1442280c3b386b50d522fdc3b5868d0d5e27cc50c8a0713ee0c8450a81df0c6606b44f78cc10086156c1098487169d20166648807100a1dac5104805999232ec4fd8cb91986289451485e30b32331c4024807999232ec65c8cc3144a28a465285e30b320c844038a21100b024c0488ca70d1a1d8c4a08943101a20144b089550f561e3c38086d50ea1329e049809119a9201e4fd8767199e156c2438ca7100e30cc6668a0306ba27da403c68d12ce201c48b86b50d5227cc50c8c7d8c6631f2667c7670d5e3302666c2cd0642024404787af18660f5c501844906c20e1c4f98793035a257c5d382e4999332e403c80751991331e19a89ee997732e45148cc3144a178c2cc8cc714421eec66683211976280c6678091011e112c22683d7070e1ebc66bcc390f2533366668cb9198628946638a2114521eec2f18599012602445b8868d199e33563aa87530daa1c04669c78f19a330e43d54ccf998e288430c8cb5996a2842666ccb9198628946638a2114521eec2f185990126024403c80751282250c406880512c225543d5878f0e021b543a88cc98c323322663c9ef198e1dac30c8a111997)) (q (ReplayFast.packedGroup 6 0x25464a8869d1be31a845634951867e0b3c29d8763128625044848bf5172a1ebc3d583f107de1c244a88ae513a628345618635035a205443d865505d2026c232853892a30cfc3b1894317ea22fc4848951067e0b3c31a81ad0ca60b9436a86bd070e0dc43d085990b1937be568856f148d32f64848bf50caa32f41744cb7996e19526f6c56d1585378e5ef8de2832b250c0ca89489bd719046f4c5351181065648c82cf0c76230429b85351bce19dc383881f0ff608cc0d081949bcf07740ec8b249bc3378457d4de587120b9a6f1cb171bc315b45684ddf8e06339e67387629bbb1a845624ddb97be26026eccb150ada2b3a6ebc56d14d537563b98ab89ba7067c3324dd18ada2b2262ecc5d0301373e2a487a108f62e926e6c39103520b926e5c5370a6a03cc5924dc9955a0d5c54144838906203a6e3c6af1711371645288f318c60dea6e1c7af13360f745328b8914d136563d78d9507ba2ac26e0cdbd152536fe405896c9b7b266c1f6832503be32a46bb4dbb8d5e19926dcc6a50ecd36de1f68b3e9b6b0b9c1be8d670852043c04b813d1b6703e405f882d108536c61f683069b5f18ec38188c11b5b25943d54dab8ee62b2a6d4c773160d369e352868288c311e42304da58d461a0a6d1c50b030136863298b230db22ce26cfc7af0f561c2436c86db072636761f883ef1675366e3b98b0e9b3302fc3fe882e9b2f2e0c5584d9593361eac543870306ae36245734d938ed60d5c5194827977e2bca1c5c1ab07160acc11788269b231eac3818d8f8d5229d26c6c0f51669362e41688129b131aa43b44d8787da1dcc5474d85925e1c426c1c6a915e5360644e83049aff0b3c46048278db6209a41ac835103d35f64cd88c112c92f161ee8905178a1eba6bdcd7b068a0cec5244d7b949e0cfc5344d799af20ccc19f8a649af329241948a4a920b0e244824d7785aa0c126bac54f08b6156a6b9caf70b3e2baa59eca57149e2cf45154d71818e0efc17c4c7d98fa291a6b7cd6f14960d245174d6f866a0ccc5154d6d951e1b5c5454d6b94ae34b62b68a509a4b0d2402182169a232bec2cf8aee9a1b2c1434e8a6299f3306c031847b0cd133b615182a703393236020803d0ab531f6518899b145d31360ba861493d718ec64649e795ea167c57449df81be156a4ddc9df1375278e1ee83ed1501277e3d7899b1a2127464e889d796261b5c58249d1962626c458249cd996a271e36b865093832c4c5828abf071e31fa4ddca97186629fa4d8c6350ca100be0178cf893370fb43d74987960a298c5868c7d152926064c089870ada15cc51d4987958a15c451a498195ee290c2b78acc92c7258c525832d1455258e1a1832b145d255e57889518ae228f24a7caf10b3e2b9249dca8b1266299247ac8f512761e3a4a3c93f0bba152249fc54f026a152249ec0db063124ee3c8839514e2167c537493980be041a49ac041007e1a2a47ec19911f924ce0d68b72925b0bec17c8279039923d647a878e920b0b3c19b81ad05c9240e1ec832b084d23f613681ca91eb2a7c2cf8a9c91e306ac5b548ef8d263132010c9930041238e4d688ee91c3266c47148df9352238246ec9b111bd235e4d288dc91ab263c46b48d393022352459c97b11a502164c388b2807700bc692402b805600ea00cc0190109005e00b8084802b0054042402193a20082477c9e70041238e4eb802091c3278c01048df93d6008246ec9df0041235e4e6802091ab270401048d393760082459c9c7004101f603e802080f701ec01040418082008201fc03f004100f601e802080af22cc02b400d91660032039c8fd00e51ffe47e87fe919f23f4467483191fa20c2322c92d0c8920564968814900324b440047fd925a1ff2442c92d1109212e49f884a8ff724fc3fd485b927e216a41ac93f106920b649f882c919b2544466487392a221ca415c951105521564a78854915f253c4574871929e21c242fc94f10bd21f64a3887c88b3251c22c48c192ae33b245fc95711e1228e4ab88a290f7258c43d450792c6141a410c963104122f64b188ee84d322f41344823917a208a091c8bd0245029645e80a4915322f445444db9206136a423c903108d222648188f4904f24cc4134195926606523aec93d0eb921f649c875c90f724d43ae485792761d72322c9050c8914e6470853890ab237429c485391c614e2425c8df0a71141e46a85069093235c28344db91a6136a22cc8bf08b1211e460845885bf222416f426990fa09a2413c87b04d1065642a81949047215c0ca482190a606520a7c84b029d048e42481229033211c09140a5904e0292039c82300e52056410807280af206402b48139026015a400c81500ad0036400800c8fff1ffc00647fd8ffa00323fdc7fb00192d961938b64993f1a7c64f4b4d8c662d32629c01918a5314600c8c50968300dc5a047f3804e1fca681c6331a052fb631d8bec98af01046864c358d2630d2291c7e718ad035601a80d4856f022c15b42b581160ad20bbc08902ed05e60448178817f009405f41b5804e06d20d8c027036106ce01381b283cf00dc0f341e5806e07920f4c03703d1123e01c848e88e700a42394471805211c2046c08d0a4534961368d2c99ef0d745e84c5586b63492611c09319ed14b60208c22892f00c462a44818082125a165c03109010606049852c8193) (q (ReplayFast.packedGroup 6 0x2c2c06186a30d0a199c0fd8479007d1bbe3778668944b28944d687031616382660d8e078d461992702c77f1621380e31a86d90d9937d60d68633186a1c3c6fa4da18c6a1c2c6d04893835a1a744498a289c0306b432c4ddb92ce36ce4478d2d85ce2156057854c855f01643ba8adf14c22c6415785e30ece156406788550d5e2c0a42ac68d0ed634b416781ad10aa2af41ab8a9307da0c1c44b8cbd0c6636ca42ac3dd120a0e245fa88b71ace2912157c855055d34b619283371a5936d64b6880b12ca228c4b3888f059e0f741c48db49a5b0cf46c98a9290ab298456f875f0ece21543468d2d1b671aa458548d9851e20720bbc0971b65016602c817714e229b42b08a6a904f2364046417780b205dc4138dcd95ee2b546e0c56b1475209e02c817715aa2b8c29788271b3f2f7c578482794ae0b3c6cf888b10f618cc4134d9f835a32cc16782e9017628ea0bbc05902ee366e6a58ae09b0f2f7c5824d4b8aca291a0bbc0591b3e2f140bb4c7d867e318e1678dcc978b158c6a5454185d209a63ab85410ca905de1348adf15da2c542f381770f5e266c427c3dd1b0d05de2f3859b0a5e26ac4f282cf12ce25944b5887d117e24042b285890b1603bc07a80f302ee0abe5ef8b0284d309a46ed82af15ba115e2b28a42855f1ebc1ee836d055e15946c98c7c855f1ebc1ee899b155e2e0c542426992ca22fc4b382cf1b822b744d389e1143e2bac297859b0bce21f42c5858901de03d40798d9b08ae259445f896d18c6190c25384ad0d821fdc3fa880f16460e440d482af04d105de22b8bc50c6a18e43fb800d109e23440bb8615099613d42594dc19b82376e2f38dda9b8337046edcddb15a537ee5ef8ae49bf314c429987f49bb7159451c4dc19b8237e46fd8ddb0aca36f63b38d93147a28bc3528dbd147d37ee4b6880b12ca22fc4518967111e0b3c1ee8389066e359c1be8a2905ce10a41bd8427170a03bc07a81a103520224158823710f221d44188817017e1674297858910fa115c3fd877313b937e66fc82cf0ece1dac6fd852f1b5e159451e86a5147d37ee56b8aaf0d4a0d5c56c8dbd150937e64b6880b07ba0e246b387670d5e28f26e0cdc1196606b41678dfb1bf137fe34687669bf718cc4b3888f059e0ba46fd80bb1bfb158451a4dfb977e2b626fcc965118214bc6edc77315b537064b282cf0c6a23042978bc5155e1d9c3b58357150a36f43548ad89b53158c52f4d9f94a615945154b3d817628aa02ccddb00b22be452b8af114e206b41678b3d15ee0cfc34e876312861dcc57a863519792cf63b58767167a1dcc57a4b3d8d1a0c841678a57035a2bec31a8cbd112e259459e8ab306ae2a244cd83ed1b230c1c6c1c5e31913033c2ac4b3d95f60f743d687031b0501666ed8def00b229cc53d8a6f167a1dcc53b4b3d8bce292459e8a790d3a32243b18ce5869228b2644c69d19ca18d44fa89bf12fe14ec4a18949128224244048b950f5e1eac1f883ef0e12207c03988c5110e322400581a30ca6195436c86db08e20adc6928a2c991322fc6c8875b05ba0ddc64487fa9b2337ac4608d098a6e1fea672c3dd068a339259ec5e70ed61d9c6c8832112ce20ec44c8ca11a122cf45348d8f86ae29941f68d7703be2efc53a4d098ece1a3431a86550d5229d4535849919252cf62f38d9107ba25b4405896719421a341908a2d02ea10ac10489eb1b1d01666f78ddb00b22cf46848dc11b5206b419f82cf0d3a1d8c4a18bf505ca25045ca87af06e2367c6ea8aec9beb195459184d7167137565fa82e9015e22fc2a68cbd0b321d5c2c54d9f835a0cfc34e8bf505d202bc45f854d197a16643ab858b1b3d1b9e3738057125134266848dc1960636563b98afe9a1336a46ca868d0d3e36ac6844da98bce2bb46cfc77315d136566968d95162a2efc5854d959b362efc6d44d2d978a36f46968b151b0f2af45c18a929a5b366c3198bc5035a0b3c3b58321197a25943d78d8706ae375259ec05914c21dcc52e40599bde376c02c8a5914aa2cf4346876714be1a6c5284b3d8bce34b452f876b167a2efc52d4b3d864218d44de897d059e1c0c6d787ab0a6e14d44b3896512da22646508cbd101627ac33a81a7090e1fdc2ad8861019e36c41908a4b03ca0d5c1428a4f07122cf202ccdef1bb601645768b030bce215642a868d0d3a34263b38b1490ab2f1455e89ab1446279442a8b15177e1dac58583571b8121560d68635067e1d8c4a1894112122fd45ca86531b3e28a202cc2cf10aa01642f185e715ca2bac31a81ad0ece155c3b5868d090e0c8465e891519262efc573405990aa0164346876716021a7c566405990aa25446fa886912ca2f143d587031bf21c243d783ef07e206b431a80591122222c48688bd0ca6195436c86db0d7a00a42318dfb0a9216646ca858d177e03bc2ecca1713b62cea02ccdf90f561c043d783ef07e20b3c51482e9072202bc6fd854d198e153c2ec85d700b2342423f845b1aea155c0b0860b0a1a2efc5968751058e2ada6fdc9e1143e2b3452180730086221c15b82169beb21544a88df51bf30c846fbc33d0ed6290a6fac1ad0c6a0b3c65e4d979b2e2a1a4a8cac70ade28f242ac2cf0a760cfc4a885e715ca26545068635035a1a743b1894312122fd446086530caa0b94174809b0db21b6c229839310aa203a6f9c1ad1979) (ReplayFast.packedGroup 6 0x2bc45718a0f133227541b688f512c21b5426c85ab102e21e44938dbd055e38fc6f586e49b7b250c5b8868d0cc90abe45182ae9b2f001402c8d971c1639ac4ca89d3141a37b45758dbd11162e9c5ca895f1cae1eba6dece6b126637ea6cbc3ed07ba26046de8ba712be25842cf8d969b7b26041ee83ed1cda179c72689331b7939b61ee83ed1b2d39ae2cf85e712c230e43d741438286027407c4e69872a0b3c733c2e7015e258472fc5990a9900160028def9bde2bea6dcc56f15a12e1e31986930ca923de1678d2c855f025c04d838111820a347254005855e15dc02c800514ae36e4721881d941e26644ea82cf072a23dc57b8b8712b2254c44788a1172a0b9c1be87ad0f5e2f9c08880971c8a051c40e4b87859e0e544b0879109b22e1c6d48115023e0df46fbc2e71bbb223c45248f795aa283c4cc82cf072a23dc6ee895311422e541be81470f5d3776167839512c21e442cc84d9170e36cc6d488a5022a0df26dcce4307ba2acc1f68a8907e223dc5c18af69b5316dc40088f8911b06a46318261111a085a47bc8f70c8b25645f4864491ef2b541ca8893141e266416789610f2216646d988a50012047c173884b974e2534322cddd16e1002626c82cf072a16dc47b88fb11f220fc02b8c6304b61b7c4458ba70702253407c8b71000e002405186970c8a21ea002c2af0aee01646d4800510960c8443bc8771abb0d0451548778ed6297a425c97d13e20b3c1ca8e0b10961ebc4b38965111e2f244518a2905ce25841be837b04ae062404b85af1026205c400885b10f221140d980f918fe01bc11b484b9c1626f44f882cf072a17b42f58e5f12b2254c44788a1172a0b9c1be837b0f5a025c46c4005800a0c8419f8df68d8f005c46f40059aba15dc16783951c1626046ed895912a6223c4508b95170a28a463182e712660df41bd87ad0f5e068404b828f0bda03e44218845105a21dc05f82370e061b1c43e884b000a396c5098db9142d376e167839512c2166472f8ddb0f5d399644b88a306f9382e16783951c15397e30789609abb357472f8e63867a28da72fc2cf072a397c5428e631c17351c4ac8953111e22847054e63941226442bb82cf072a398c3d7896712ca223c44c8bc911460c1c4b0837d028616bc29c4e63939e28244c88577059e395c730cbc91c49397e4e78a09132215dc1678e5f0f5e28dc72e8e5a9cbf36d45c18aae9cbb351c6058d3c9cb717ac2f682cf072a395c4ac8953111e22845ca82e706fa0dec3d68e598162236272bc5eb0bda0b3c1ca89610f2216bc5c38b39102e2c8c4938e570f5a259c4b2888f114614e41be4e57859e0e54385828f06f61b94452888f12652e1e1678b869b17362c05f4e559706297a729c6e31b8e2b5a728c33f1485393e3818b089b5326041ee83ed1b5239362b78e4c9b530f741f68da89c9b37243b54e4b8d8608da724c54d15b9391e2b68a049c7f28a46318e3983422cd26fec4790a9114e61678c6305ce200404b884501f1115e003800b0a710abe02c82af15f6298c22b8d87867a291a22bc5ad12c2256444785631266361c58b42af80b20abc22b8a571c7237f472182cf072a38fc3d7896712ca223c5e482e70a86258271fc2cf072a051c1be88a5111e367e4998d9e9bfb38e452b85771c7e390c5078999059e0e547228dfd0f59391616783950e1e0a3c579837b0d522294454888f12be28a44998791033e27cc5784e3f94ae283c4cc89d50aee38fc721c33d14753906167895912a6223c43e88a106fa0dec0c986c7046e01440d480f9016a0baa71fc2cf072a14f45f38dfd92ce25944478bc911463764631896106fa16cc6fe883f101d14f61678395102a206c422853d12c21e442d985b5101e2e1e631825b170e222a29ec2cf12b2254c44788a11bfa0df222bc2cf072a16b44b0895311422e541be837b0f5a1ebc2f684570ac2159452889590aee0e5429e8325066e36a229ec28f111e0b3c5148c6305ce37f40d0853d108a21f443b8e3d8d8e08da71dc0bd05d5115e2b184569bfb0b3c6ec82e7016a03e2157c05907da0f741578dfd15122e0c5594e158c66327a6fec3dd07da37f470a8a4a9bfb38ec19e8dfc9c7716b44b08959111e0f741f682cf072a0b9c05d8da99b2628ba157c2af1b52295a157c2af1c73370457b4e37867e0b3c1ca894312822f245fa88a312c21e4463e8a291bb20b9c26c81a1016a14fc40788130ff621ec41f88710c8203e411b8380855f0abc71ac33f1c670cf452142af8b5a25844ac888f059e0e5417380bb0ac6290a02cc059055e1dd453d47f99c6221ec32a82db0ff138c631c86370fed0abe02c82af0eea2be2717c70315e938b61c483dd059e222c4508b9506fa0dec3d687af028e0a3c2828e23900623fc2f942af855e388c715c565148914c629885330fed38a66d3849316bd389e0cd82489c4b225c4b283071b061eba711c77500b138461c48e109c432afc1ec8a949c3f07ec24a8e0c9c3b021c04582169c370a24149820e906b0c1c6a1883501a9184630884289c3315945194e178d5e2ad270ac5651b25384e6c98a809c2302ec6b38bf997f20b9a442c09701f2211444282b49bb30b3c1c980bd05cd0abe02c82af0eea3762707c1570891383600c8015007d382e173811106f91b4636684d10da128963748e06935b1c044d68703144a)))) (q (q (ReplayFast.packedGroup 6 0xe643c94e6d99ca2dc2733c2650f21397615b82611cb70e5c3c84e4b842a084c12e82b69c8b34e40028a7b0fba367a71ac34302ea10aa716c1df1aed382e31f81d90ced37de2a48dc388ba137c23f4d9f9b3e34e60bb8dee903b240430a453d82ea02fa29cc6410ff505de1678005130205dc4ea8999141e295c3ee8af9072a1fac55983dd066e207456a85390f5e2f9c3d68e450a7a34e44ac895312be223c450880b1bb20df421481471b6b38d40bc4d39941e0cdc1ca89d512c21e442d286d51c5a24145b98af1033e36ea29cc337072a0b3c4b3896512da223c5e488a3101637644b0837d085216942d9813d0a71207619b83dd072a0b3c29d8db5103a34e44b0895912be223c40582e70852039c51d4db5866e0f741ca82cf1cce1eba29ec395059e0cf46ed888b174e22844af837d12c2051c2d2853c8327064c7254d39859e16642be854d06fa02bc6fb498b911e0b9a0bbc981000a05dc69c8a5313161fac5278059145534e60bb8dc3130200147058e6b14aa1fac5278db50f5e178c51585570672361c74088b70b3234e26dac7eb149e295429d839512ca36d45e483210eda1abc52c8c7f0efe2972720cbc9112d382e4c08177000a262e1ee87eb149d05de6e1839513020b3c00281771c1639ac3f5898b1cb616b44b0895311422e541be87af17ce1eb40a389b913da390272dca3713170e541678e5b067a39ac557898b1b6a1eba720c2cf12a622841bd828f06fa25644478e8300e620545918879108a3904299853101f2068471d4e5b8b5a376c70bcc0b12c1262e19e898b059e39747358991139e396a705c395059e0f743f58aaf0b5a25844ac888f1466376e19e8c669407302c173498b8aca28220bbcdc3072a2604167853b1d0a385c2f185e70bda262c5018e6d1c16376c4ac8953111e2284173817706f939b619b8a3294070cf46ed82cf067a39742f3839512b2257c447880b1d06361c50089c91cb5262e1ee898b14062ac42ab8a331d020cf42cc85c712c22564447893316e62ad40cf86af16c1385e29d8395059e3a2c7468e6b0f5e259c4b28e6d111e2f244b085991bb6153419080af05d606b470b876c9d1b0f7451940758e1a122c03a8c209d170cf474587af12ca2f246ed4e8b87ba3a262b78aac9ccf259c4b2888f1792399a743c52d0a9d3a0e012802705d53a062ac854d014e3a0273dc59f12c1016619c80589b87370c00289810fba29826e1c981000a370c3ee8adf0fd62af41ee833700b229126e1c2cf0a76370c74189e513562bb42f38e85157a0f741c483370f5e259c4b2896d111e228c4058a2905ce318c1bd837d1ce2109c0d080ef01ea0ac473d4e8593021fac0024e7d8c6621f273dc0bf105221c43fa8deb046d39661ee87ae9b87260429d80050aee39ec7418dc31cda39f26e1ca450f5e17b45f387ad144627942bb82cf067a1fac55e83891ce2370c45c88b7111e228c15782e71cb20dea741c9810fba001273dc00513020f7473d4e818a9a15246eb80c908b6165c02f877f1cff14442614e7d8fd62af273dc7eb0fba2af273cc6e90cc539de1a0833f145539d65e58960993b1a8c64e4e73961e18d45804e7187ba39be1c48d66906320c44434e6d866e36d272bcba70d4225343b14e559bae1532726c58b099e164271fc15d0159363e3848d8e935b02bc174819f035a26b45814e35902a2142708c1fd0d1537ee0fb83169baf049c05480c89b870b3c1c48d6706fa36f645188b69b431a5c0ef8763166235da69dc2cf1a75363e0d6869d1b41236616782e706fa0dec05a814711b134ee1c98d3a98ef136459c44ab83420ba2157c2cf072631da02cc2cf1c21001602c800514fa292453882af14de167c6cf84ab12ce259444c8d8e895729c453785e71bad0abe002805914fa27d44df897f14e229242bb8dbd055e259c4b2896d11322f24451891f1b1e16bc2d88dc314ca0b541f68ded1672203c41f8871145a0cc41838d7701a603440a181d703b60df41c187f516461e3411b86410e1212ac3654ded872e1e4412d837a9b87202c5168dc30ed5378e1f883ef1645370e1908357109629a26c7cbc910da29a43b583211b1d0abe002805914fa36f453882af0c1e375a157ca71145a0abc4ac895f1132202c6e18dd793361ebc53283dd170629a26e6c6e311e1370e2f185590ed6033c190884b14d20d5c5328db185aa36c2425c3dd1b0d0abe4fa89bf12fe1e4c3c7886d072e0e64534884b13361ebc6e18a6507e20fbc1578b3916461aa46108a74909721b4534884b16522e0c5324dbd800a367e53c8dd714e1365e1bd837f05ba03e2425c7930f1e0e5c1cc884a9b0f0e3c0ba842890ef0b54712484b94e217ac2f689f5137e25fc43b8b2316721b7442548778e16212e3bf8a76855f1b846e38a72800b016400282af14c6361c5318d1112c225644478afb1266378c58242af855e0c8442588769a732f244b0484b855e0c843b58e35055d19162d68d38855f001402c82af14ae295473583ed07ba292c5278d6b1ca90abe00282cf00b20e546cb8ae3055e19144458ba711422e544af837d0f5e15f44b04645855e367c57182cf072a2bdc6e6864512c239a444588a1109523d64a189411146212e5ca837d0afa1eba157c3ed07ba2a245598b8315ee212c57b8645072a28a40d0819f059e0b9c6318af71126) (q (ReplayFast.packedGroup 6 0x318c6ec8b390b46129c36883790b1d23b63f488051d223a9c74785cf0f422cb43b3812d0ff31cfc31845db88f632922dfc5ef0f5506562e785d30b7e176c4c98ba5155d00be0028195005e023e5668569148500be047856b148a0cfc1c3856b112600bc51e443f8a5618c2017c79d059e0cfc2b583dd14661f8c40287f90ec61a340178ba50a56303c21f86308ff31f8c3788805070e250c4a08bf5172a0b940cf866900622e9429586270c62178c21f8b570f55023e19f808f112615ac5228a3d059e0cfc2b583dd07ae1fe451948619c0e2ada3fcc7e30de21e84402853b14161a343b1894317ea0b940cf86690062125c722845b1a45023e04784ab8ad629121b8c7ef0956306a047c3ed07de0f741c88371011d12ae0bf88ec86e30cfc1678647035a1a743b18943129225044848bf510122e1417486fd016a09a43fc88c110c2220431c86331d69023e3f188050956023c2b58a3c811f0cfc1ee83d7011e250c3b1856b0d1a282c519408f8fc61bc43d085990ee60dc41c8839307ba0b3c5fa88bf170a15ac4cb852f0bde163c460808f140227246ca8ab8811f17bc1678b850fc60e441c983ef07e20f5c50586a3011e129c31d85d894171f8c37887a1005e341c16384490c4a1d524cbc5bf147112ae19f84ab0ec615ac3468a3d07ba0f5c378802f1c8a28ca255c7e306e20e441c983dd07ae0b3c4a1894117ea22fc5ca8b850f5612ac2cc85bf135a2b943788996935b14bc2c549979562265c72244ab8f421dd43b986f115ca2bfc4ec8a130a5e1c247268d9c832b0f741f683d7000a06544d48a21162a2b745488abb0fc6173c2a684ab174a0f142958631087a0c643d4c0a7019112ae3f187a1135a2cb20cac3dd000a0cfc25585e316fa2b7c5058993155e1f8c2918b2d0f52224c56b81950f3a2e9429586268f532b7c19f838707260e441b7819515ae1a743b18943123e26444e78a090f521dd43b98ad315b617bc7018d9c832b1f8c1ee8aaf1326282c4c889cf14120cfc1f883d70ee61dd456d8ad30f4217bc68382c7089218943aa868d0d461d8c0ca8ad896fb178c1ee82cf18222df44da833f0fc6173c74888050c4e14ac2a68ba5015e2ab472b82e698230e1c5bec5e3136a1f8c2e78e911d1e20143158c110f4112ae19f82cf000a12ac5118a090fc6173c3ba8a0d1baa224c5098dab16f9375619f82cf070e0dc43d086f1142606b434e8dd51b1f250c3b144ab867e0f741f683d7000a12ac4498d8f15be282c4c98a85155e2b5c3f186f10ee639141e18ba51a0e14ac3188627087a10fc18b8c0f0ea219fc153851b0e5939163f187a11a0e0b1c22486250ea21d54380868d19cd363e19f82cf000a363c6d589b5936a29126d5c7e30b9e3a44402879b1b6615344b380af02661eac1738701174e25343b1868d0e9a1d2c13a852b00c5363e19f88931b1e29142e78daa9b1f0cfc44985731b1d26d62b98ace92e70b1c3a844ab867e0f741eb82cf070e25cc4da84ab17d21d8c350869d1b1e2b026d5c7e30f421bc451e4d95894e36726c7cacf0fc6173c3d086f1158d26d619f89ab13222e143f185cf174e1e844a686f10ec61a744ce497392e626d44f289cf13921f8c2e787a1165a15344d6c12d11db11243a186308957259c3d5833f07de0fc43068eb709561d8c3508dab100623b42ba44ab870e3adc51b89670f5623cc1b8839107260cfc167894317ea26b46c78de31b3a20ac72685370a6a02fc25587f69b1f0cfc38484ff0b1a16647228a450fc61e843788d94935b250c5fa890907da0e1c75b8a3712ce1eac1c88393067e0fc41678eb11d26363c7598eb9135a2a4a749ce9314893ade4b387ab124223cc1b7837107220e4c1c3833f07de0fc475e87630ae61a5c34e8eb71b5636744018e4d12621d5c7604dab8e1236aa75bceb71d623aea75ec9670f562484479836f06e20e441c983ef07e20b3c4a08ebd1d7e378c6ce8803126239343ab85370a6a1fdc0d088211bce3b0638884a70d9e13642c64ebf92ce1eac38485731b5736ac5674ebd9d6e3af40578eb29d7b3adc758894317ea0e1c19f82cf05d206b42b98ebb959e3ae63f187a10eea1bc45724eb795be1dd45694eb583d20adc1074eb38a9a3ac62e785bb15d92d265a482e69d5f062412b82369d5b062c0d94eab833e27ca754cab11d462a1a753caaf1d462a12752cda90bde3672750c8a512ce3a82751c7ed17053a861bd86bf0f5938de4a18bc912c20e543c884d917ea0cfc69d88a311260fc41f78d9d0bde38dc0044e9f8b5216ac6ce4e9d9152257a74dc0f501de02fa633c33918cd3a662a6854f0b9a3a5e22d847e9d2b16ec2a64e938ee61dd457449f78bf617dc70649a5921a215a37ec033006e27640d68212811f178c047877301272b2c2b38ada811f173c37e808f012618b237ec773134a27dc29186fb0df9373e70e81ad142527de2e78dce900b20144fb4e91805a00c44c985cf0aa520160478093100a18c2747c5cf0a993a3610b8213050a0ada71dc2cf072638ea722c1ad10aa0ba26cfc33f066e2aea69cc18d046d00160028d3914fa29245388e451b3e1fac5348e8f0bc6179c5378e9110da3a344af4e918b3216b45368e819d02155a747c7eb14d20f745388a490f5e25b4746c80b1d0a28b2745c6a90ed9184e30984289d0b0d0c4254e838b62) (ReplayFast.packedGroup 6 0x732787cb6b11e23c3a788c1ab1e1f068c59a4f0d834e0b44174431d86aa0c72785c0dd06313c261ac8bf09e0f1ad45bb4e179c2e2dca782c7310c59300e3558c029e070e6c0d782ec824716ec2a840b982de02e40914f01859e23ba77fc5f10f5d3bf606e831e9df70e9c05b82ec9df305f42254ef78e061eb277ac4650c6e1952779c5290e953bc609f81410f5d3bbe022862e9ddb0a941004eeb854e0802774c7911dcf2f2445b4ee58b321e3a771c17d0c510a1614882849dc3063c0c382e4850b0a142134edf85b214cc4604edd812a2cd276dc5a50f253b663ee8bbe9daf1fa45df497b87360b9412ec25d084d003e007897a9dab140433a4ed38eba36060ef8d809da316643154ecf873e1efc2134e39835238e263ac32307b231d2766c87f0569331e356876c93271ebc5f38e2291ab033c5d740138f7200463b587670d6a0d8a007ccc71326004c008800f0ad22352765c8cb05d13b2650187909d8f092c762c721053e1a12761c70910353b0627f859082970fd4183814b0f5d3afe3708e011d7b13543c74ebb812e03da75cc3f501a60c1a455c3ab100222aa6c8c3ed05aa2e545978d911335236646c8da8885f0bec21782fc9d6f11442584eb5913a0c221d4c80111560ea2759c3f11a7d3ac62158119084d3aa60f982bd05553a9e0d7839b05c93a961f98d430f593a7e1f183049d271c7c3424b4b8d3a06b45a587629d2321640d84e698d121c840ff4e5d8c6e18e43fa4e5786421db2728c7ed17ed393605e846f08d22cd2722c87b12a5329e0d78ca69c6f017c02e86fe9c130f1c1e480629c0722743ae428b8516063411a4dd5838e19926e3c39f066e06b46d9c83b111e36be3298d958eb20b920abc1570089354e2668470934b269432848e19422005c00a88e09a731eb4666c1d5199930461d286e30f212df631c82d111812d9e1a98316933f00e459c899e9353056406f499f8a02053459148ed860e0a44184488d81620b4c1734861873e0ce4447883b05da0b9405b80b10eb20b4432986550dc21b8c2328b34894b1fac6e344599ae22d9a1bcc69d0ec5065600b8019007900260048195072a0de2004c00914860024449833f0012065451b845912b22fa42524459867e11645d3894d094b00c451a445992c20e542cc833f11ed0026430800506da06543c38009079a1fbc402833d072a0b3c47689a71352278450f8add159a22344ac8953111e2e541578b7318c60b9c0cf81a1015e02c474a8aeb0a9a153c2e884631836381c584898f1bc636743fb8535094a122431e8458931f17bc610488d911a2b72476c33d000a0db40ca878700120f343f78805072a0b3c2b9898f158222344ac888f17d236cc5b988ed0ba2067c704488d872a1e1c1b689610f22166436a854d0a9204cc06483d3014e09e42ac855b1c0e17dc29640098012223452188938ace28d2446c00910c315ac2b48acc909f0cfc449402d8e2a1a12004c195072a0f741f880050c1a00b46cf8a0113922aec4c48893156a2ab401886a1128625045e48bf511462e544b0879116e6318c69d80091d3e1b546d7819f1c6e01d443045538ae62ab2016c195072a00b41bcc379147a39444498a4286f306541ee83ef06f20cf41ca82cf1122222c5d388091142257c4a689610f2213642a989a7143e2b345808043035a31fc34f86e30426085c72e887f110221c459c81151a720e022a9c395112600c45634379867a24cc5808573158d00b60ca802d146e28d47288a430062250c1b8cbc917ea39a2018c6a116e100b60ca833d06e200b401889a91326154c2cc899f109e25821b8c379000a1fbc0ca8371174e257c4b08599072a1e4436a894d11162e5419e8647059e18341b68d9510f6354c021854d0a92375c23c847b16fa30443468b71111a269c4f08a1f15d616ac6d74c1180860e545d3895f0f221b544b0888b172a0cf4323866511fa15cc4d389e1143e2bac2d58daf0dbe22345878c110d322c22608cc45098230426d7c4d9102e3a9449387ab0d761b926a9c8ed0bb6381c35188fd0cc611e42a68dd71aa536560ca8ba712be25842cc83950f2225344458b95067a00142a685491bae11e423d8d950d1a1a8c5b888ed1612269c4f08a1f008622345be8aeb0af2308474f4b7d8bea2df46d5c5290c4d36566eb8195072a2e9c4af87910daa25842cc894d11162e54450833d059e00141b6866511fa354c2b98d95188f14a46234d958daa16645be84c115d615e42c087ab07021c0435f86d3161d354e3c388ed188a2df4260878518231c543694b7d8bea2d5e3bf8c2f0b2d265e2ad85170a5923b65668ac90d2e2dc21b8c0050fde201419e8195072a0f5c1678b7305ce067c057837906e2381c2a6854f0ba2173403182c70892186c31287510aae1464296484f97962dc21b8c7ef100a306c2e8837086f3354c56e4195800a00bc0ca87e907da213a0cac37911da0f740ca83870fd20fb47488bbf1d4e265c4f18ab71b261d9c19e86af156a06b45148891121a2e1c505c4630a91265e3f48805174a14ac318843d0ed523b61ee83ed11da0de63f483dd059e2efc1bc89e3156e364c3b3833d01761abc55a8aad035a11b417485a397322e1a1bcc7e9177e0f741f682cf1706270c4c189f9151a1dd43b98ea9151e14bc31d87031b5e21ec43e85ef111623cc4908de31966))) (q (ReplayFast.packedGroup 6 0x40c6347869d14b53cc6581869d14c120164028f309e6720147994f39900a3ce279ac8051e69003e402800e9c13201470449f7900a27da70fc8051c3d33e64028cf8802f201400b4015900a005200cc8050031306e4028c1a98af201462b4d07900a341a6a7c8051a9d314e4028c52965b20145964ba5900a2e922e4c8050b912d864028b60805720140154b53900a2d4a031c80500c540be13383a896671a5c0ef8b330ec540b634781af16d6099c172502b8c661a3c3285029900a171c2e18062a04f1dc43ba8aee9ea318d47a8502586722232811c27b05f91b1e40280190d8d408640281c71baa199c2768f32a03f244c597900b0eb20c2280eca8903be2bca79bc8051e6d406e4258ee71eb540662d689fa9e0b1cbc78250178f7a27ba7e2c80506361a247e286849fe73fcc6c350158ab2404e05380de980330045c35011900a17342e88062a01f328c7bb4085900a005c00a801901093c967928b14a01b2a5c3e18aa6a017077c34c8678a013144422f84c0a00f036c18f4ced837633b27e7c1591f9d1d0631587410c51147624a85290a3940160968044a00716943c750018e0629da7ffc33514c93ff63f78f3e90bf217c42c4ffb90e2203a75dc58f0b12051c75d4ff98ace29b27fbc56714d53fd606c807a9fe73b9c4364ff192ca2ca27f7c3ed05aa0c327f6c00514cd3fae402861f02fe353c3a84c5983e231627ebc7031fad3fa665c8c391eb5089e0f782269faf31c42368fd69fcf15a45164fe583fa1a127f1c8c11fc325943d94cd199a227ea7efc51717fd3f7661c8e589fb71c0c7b74fd9972a22f43d787ab0b120a5427f8c64938f18d44e34fd78d222d327eaca6705aa2992642c32319093f4e722878e9fa32a840d68a4c927724ec5254fcf8156041a7e6ca6914ca28b45338fcb865a0f646c34195900a00540ca4fc995b22bcc2b28a3e8c8b191456a85a515c53f1e0f883169f8b057c5a94e0d854e38327e1c0dd0ab138364028e0c805f0b8401743f7873e0fda004c2e1001139ae3de8e6a82ef0b840bb4e298d4a38a24e6c6b91399329e36d8ca6805f1e8c01743f7874e0fda004c20700113c460138f1082ef1e8c0bb4de7806e379a5a5c33f16953a163e28e8490971f2c4254d878f96361a2ecc9a10bb1176e37985da9ce31f1473848f18d2623c2692c6a11a49324e31d8c929b9b1a4c6e64f2b8e423caa7e0c7bf1985354e2288d528327096c0c94e27853e389a503c511140d09260cc8248935302ac4d44935900a005400c801712693efe52f81f516112ffe4028bfe9c1b005c7064fbd839619a27ddc34f08060c5a7dcc3ed1aed3ede00d81c11a013ed61cf8cbf864632fa7d9c2e505da0b4c05f4fb180860d0c10b4faf803603227abcd011eae006c7764fad8f7a1e3a7d5c6af19dd3ea61ca8ec89f4f02ec19382e69f4b0f8c5b28c329f4717ac6104fa1872a1e427cfc3e31e353e7635186849d6b3ad448d4f9b8d4a1db27ccc325035a38045cc8a289f2f06640e64f95873e371c7c9c9590f2130a64868c289f2307b418b4f8f87b232426d7c90917ea36ba7c6c175073e3e2e214842d050e0ad27c4c01b032e34027c3c2cd06113e1631c81870ca53e0e2018c589efb1aac11443b387663df27c0c70f16ba0a447bb4f7f921219427bec7e50f412fbe1848bef04253dee5fb80c89ef300740644ccb9706037a508ccd70f5927be2d6878e900b20145088ccb13dd097e12f82b49eef18cc33b4f7586a63a2a7b9c6d70c6a31fc3298387033e0bda7b8c59f13f53dbe1f186330d26077c7a586769edb1f142cf8c3b1ed71f142f38c32940f117c2404805900a281a7b4c11b085133661cf8a21859a0b9a402c8050fd233645104f6787463d962da87929ec70cbc1854f618d4a1da27afc0bb05d93d761aa8d169eb70e3c3c84f598742109a5f1c3dd17c52c7e3538b1e9eaf0bec0538d009eab09842134f5382d210a27a8c6d70ca53d3e46d808c9e9b3b9c2144f4b99461eb27a4c32511dd3d1e3fe82de9e8b19543ac82e897a70fe41a7805d1e86049c096838508861e0414b8bd305ed3d0e1a782f89e830e3c53f4f3f85921d32465c69f035a232c4824f3d94fe2aac66d8aa49ddb0c6c77683189e7704d424b8dbd803a032a481c3d905aa240c6de837a9e670bec17b81331e653ce617b8f37876a0edc0314f3585f60bdc3328667026613b4799c27d00c53cc6277813700c5342629a8d089e5f165c3c18151024a041a28ec71f0bee1472796c83b111e365432a4f2b8d56322e0f98684915f1b8464543f7872a0e941fb88af101d3ca63f282c90ea91846308860f0f2518464af880b0c213c9e3d68be71de20a245914f259e462af43e18b189e471eec3e48abe9e4300a401386589e3f015c49486e49e3b19346ca48b393de005c00c801511653c6e16683230609116609980c8801f003c22c4e09801e38224fbc00f13ed065600781949c3f003c70f4e0d801e383267cc00f19f101f6007807c80f7003c03d403d801e00f201fc00f007d32360078c8c8083003c0204935801e24d260dc00f1835341e0078d069a9f003c6a74d01801e3402596c00f16592e960078ba48b93003c2e44b61801e2d82031c00f00c53c66276847e9e2f137c26041298252041a124c26d04913c5609684489a170ca41668d0b0ec53c4e17c82fd06be) (q (ReplayFast.packedGroup 6 0x41c1ff90e313be0ffc87dc5590aae065406d8491008143e64ef877b082e435c14d82a901060f5c2fa90f0a1ef2ad43df8b04a1eb2ae43818ab6a1e733fc55f8a7d15a2275c4658a62a1e3178c231868d0b2a1d443dc87f10d6a1aa44e090e4a1df15bc56749c1a1de27044e68acb15ea15bc52050ef95422ad45828a5915e228f4873d0e71cb1277e04089dea1af020c6178597039a01fc854cc270a992c760028aa515422aa45538a4d14ce1b5c8544b1b96221c0c585459589ca06020e6c78303990f3e1e78a9106462aea1e7cb1b1639073686b81cd0b2a155a0e6c1cd079e165c083816321c7180485ec019002a323284dc7e50ea1309e05490bc9153309c454875c839b426c3ba82a90ef60a6c87181070d6a1d4424287b90fd61fa43b2806121b2073417b90ed800a2a6c54f90eb8aca28c2870cae121bf2b44859c56115f5426e3ba90d7054a0aa4345877b053601fc87183d708c61a343a887b9216643ac86990df0bc6426c3d78967107643b48708092a1db2b7c2b18af8a1c32734870509b8ef6426a875c77b0eea0f3c3f889390bea165a49cc2cb090a007449c50e389ca1212870cad70ac62bc286fd0d70aad10ce14d82a91dba10cc2728750a1b3017c03083d0a1af116c16541078f06041a86ac83b0ca1433e55a839f14e542e60de827e820f42e44ef801705422ffc083865f03392d5e86b87af172e43624efc16302b62d5a083c77f21c642e4617877b05360aa403f801f0036118c23f848100be13940838597219e435486f829b05520f5c34689df0bc617d435a819f0eea1a343a887eb21ca43845508afd156a2bfc5788a59147a43a677b90e79b7e3a12872cacf15f215bc52250e1996a270432a49df833e1dd403f801b19fe2c145898b191ea21b5c486895b1eb62afc1ff89dea1bf067c2f18775196a0a6c15483d70d1a1adc3a881b90f7242cc2fa87f107fe43843d78967107619545508a8b1606437c53950e3a17230bc03f801f003611fc02f81070b2e17d43548980a1c31dd467f8b17152a2c6453e90df872a342a86ec2450339436e52c8afd15fe2a2c77b8ca319b5436600290b5154d435e5318b1714fa0cfc5318b0d162e2ccc54a50d58f721d42869c7ef0ea1426684c8ae0a16742cc58b49c18eea241c4868b9512b61ebc67f89c11631433e86790d182c6056c2cb50cf802e2ffc150819ca19b103c2068016a17b049c08350b981021e0c041877b0836105c85e90b90cbe11ec86186011caa165c865c5110aad42ee8578b1721762c62864cb951ded42e60408783003e006c23f805f09be42e2863c2cf184d3e661ca8f98a17b007c85e84b708f9431631d8676a03b407452b50c39dba43061a782f6a17f007c00d8597020e017c23e50bd8f06007c23e80810036017c85cc107217142ee3e38afaa14f429c56b50b98c02165a85bccb50caa273453b81ad14b942d66bc8762886b10e421a8750a15f42d48578b14a16b1eec3e08af89e4b3c8c79250b3961e2c045848b151dee30644e64e4f9c9e2c3a858caff0e062bf284dd09b15c142be3de8af6a15b1fc43a850ab83be338265accb515fe18ec57e50a98c6a2d2a853c5ad15e142961668b32a147171c2a650a196161694573509f80be01841e9509d835a0cdc1094b938d1e3ddc5c98762a137158c57d50998ac617d457d509787d20fac591509583ba424e383867691bb005c46e443f8fde10fa15ec2bd07fe112a7bec2c91ef942463a8874b052e09ac35880909e473c8c55d87bf162d423e3589020a11b03642af508b8d4e1a126c6c0ef1b1942260218470a10f0e547d090859d3a0df2840c72f0cc941fe2a7893f01912f2e5e58f5a8f6b41fc840840d0f6a41b43454c438e3a310a841c49300811ca606e8728a10341fc18f90070e5241ec01e48938ad6224a83fc40f1df941f61cf8428a0f7124c3454f5d83ea0d543558fc51eb941e614d875091bb005400c88dca0ef09741598216a0eb10045ff834f07fe065418d507390b6204a838cc1b0e9d1cae38e872aa0df0d4468b506d8926125400a8040a0d704bc022505186a24142834c55f092a24d2833c7c9161541963eb87b6a0c71c8c7065043871e361c82188b6a0c304d4065505f80c6417623d85489a033404065805d0399416e5e48d2aa0b3100c3955057a0221532395c7d90f6d1ca6394872b03293cce0e48f330cd13b0e3858ec2a0ab1aac79450538f8205da828c1f50635413e3a3873d04fd3b761df83bd00c53b462a68549026613b4031485f873e0a1421382e512f608240f3885f036531de3df83e30ce218f476e4261873e1efc45c895912ce3b3c2148b5119860984793811b18ed059e1cf88b912b210a466181671da141361ac876ca097412c519832f145d412e1a383351501412652083471571055e31881570c4d39ee3e58e7a9dbb0e7c19182cd0f5a259c4b2896d111e22645e4880b060a0c1c6618b2712f60b9c770811f09b23b72823c35d16d133863818ce113d541163f48bfaa0872f245c8504183720bda81fc9050c662f6a81ec5ab1675091e12380168e8b18a43a2862aa07714a431443bb87620ebc03143b987760ee40315039894e2cea81bc36905ed285631a8c7f0dae285281ac3f9062d31963d68be718c93d561338f5484bb098c12e503386560b5c0eb8e9ea06340c452c869715f9) (ReplayFast.packedGroup 6 0x299c7e08a9699e7077c67950998f26445454f8a6719ea2a5a5e2d11522c2299a065c7750efe45d486c80ca88fb10cc65191308197032c89186b10d461dfc3bd868d221a11f402f9127217642645e2901d954e2c3c52f8b0915221c0c716ccdb19462ca25e2d099221a11f402f912721762f142f19116978b2f145518a8d14b645441f683331c592f165998ce1178a4072599caa514ba2ccc547509988fa017c58b909922ed449e2fa85971f9e2fca065c77b0efe448c35186b1001e197c8ba80cb21b3277c4c050bf95e62a7c8938ab29bbf2a945888af5157229747428a4081971a3423e90bf0bc617d430090bb0902032c002807d154e2a945268aa314ce0cfc6ef40cb80be3d5c1a790d90ab6036c06550bf88fa017c88690bf0b2e3f3c2af831f0902020c10051818e06324c4f587ab00720a44280814d1c4545fe54c83dd155945f63d7917ba24a1c0c8b851798ab2432e28b848093bf17d44ef90cb185d45de8869116815702ac01e51758efe448c0408c2f22da1a8c2408bac9c433884555517395522a7c2d68a9aa2e32a8c1ee8ab6a2db05848b6516f87c62a5a8b6c1590b2d45ae30f8448a2d30e545948a6496670b541998b32863b00f401f831ca2cf29f419d8abea2cb0d4417b516387020df41468236a2c30e7c54b515f8e2e1eda78ac1331e29457683981b0a2b34564542515b85aa2a425a4cb490ec545661ec8aaea2af16b4579515586520d04517515395422ca454551519546266c54641eb83d606728a7c1b7033945360e182f6a2973e845385149952e0f8c53f4e2d9c5a259a8a3d0bb000945161ca8380a287156c8a0c0a719192cce1f68b329fab309c17e4cbb99763f5289fc3ed1509448e891913d8bea260289dcca30f6544e630086050ab624f40ca8dfb191944de0028aa7226b2a642b68a9ea2672aa41f68a92a2632aa45858b11152644be3818b28a25b2a2c5478d6d136144ae55083dd156944a655483dd1579449e3818cb8a24b2a941ee8ab8a247370c23f805f09d6445e2cb8fcf0ab1442e0d68a7aa15b0b043a84da195522c545308a93157a0ccc1ec8da08f3f0f6455a4603a2261e4c4fd8cfa8bc32aa457c8abd14f639bc52245c99f9a29c22e2c6af08fd1656545832914e510d677b86dd0e161762007c783001d10be2178af9162a1f3455e442f885e2aec3e58af6885f1f1c3e48ab285ff057c0ca400f8efe003a150caa712c229e209ac3331665003e88586af001d01f60028aaa801f442c217800f02c601f432f86010bea00642ca82a1053604d42e4827f0f3e41e209ac00f0bea180c891910b07ae171403e910b085e11e4275800f0bea178409b813502c6180400c829b05521654301865f05fe10d48564b978b82018a217d10b0d5e10ba2e2c6b1172d10be301912300fa445c2dd85c50a8e442c007865f0c0216542175111959e15b457c442f82c60f5c3589111085e2e5a891c6a32215180e301800ea2372b6c88d8ae0a2431c0434540cb81960bf2007d0fd001d447e532900116514476218862ea2373bdc56c5119826a04dc17e441b8102106a209c35105f5003e3bd807d222e17142a3910b0b76197c1eb86b10d461abc5cb800f085e104a007c3d70b7617145cb84eb001e44625cbd0bb000a2a945548aa3154e29345558a6715321c0c19f87ad172e00c288cc5bb0b8a155c24080810a16444288bc49700f9056e21b84390c5d01ee0af815b015a01ea88ac395071e29a26d0caa915262c2c58a8da114c1444e550886d156938b644c8be90ec62a9c52f8b091c5a2a42885d10b0b2601f2888c4170fe241e61549078a21f443c57c87c51579443e3df87bd156543ce58290f31631442e03e84eb21f33a5c2ab441b8106106a03ec77f00f93cde79b82fca1a300f4020855ca10f0cbc3b1433595160cd451e407d8f0601f2770cca31ded217e770885e80fb1dd403e4f3d8a9a029c2ad4b57962e43e43b1400f869e003c17b48dd9dee2a8c16783951d423e820e6c6bf06f501f60e686af00f910ce5888a931616336c5304085859e421a03ec77b010a07341eb88dd00fa178c34686b10d4617d485d8b57000a32ec533407d839a1dec04288dd0ef64344042841b01060aa403e81cd0cbe10cc17b84350bea165246ed0d10836020c35188d38a5a155a083caa31e7a2932042c1cd0d5e073403e877b2216041c86883ff0bea180446e8019002a0214363907511c2234c3589052a2170734351910aa21b137c22e847ca2170734868807d020e0ffc358910b130214a43f7862d087605fc21b90d31dda14547e78596a2170654296855ea2133b7417e407d8eea01f2883cd7b0ec544165538a79059e0df203ec1cd0d5e1dec03e90d1082e0a6c15480832159440e06080aca15b17d42ca90ac80fb434403e50ff9946324a868c081185e434203ec77b039a041c20b8083185e165c03e801d015643fa880c2cf07120df287fc55f0d46120203ec41700fa43f622d8556a1c72ae477b8ab6839b1e0c0e650d78e061eca0e6c775039942a67e88a6693bf42a42cb41cd8ef6277c0e690e3083617d486b5001a00229d287cca95065229f258ec34f1259073687c877b039a277c08390e30836020c154829b0b2a1d443dc87eb13be106c15282a9163a1534041852d2026156a58ec6ab0a9a1a2c22d8041018a2c72871d0f913be))))) (q (q (q (ReplayFast.packedGroup 6 0x336c0ef83ed1236227418283311485285e0b78b3a86df0e5c1cc836f0da23672466c8cd1bc523fe80e85f38be635bc5b845f385c215dc4a1894912822fa45e488a312322e54597810718be17cc50b89db15922c1c54682d506660fb40a58b29060a37b476181d710b206d447f8ea10f2123fe5838941172a2a3459489db142e0b5462f8333165e052c761887f0e16250c4518bc907da37b44a48809071e0adc6928a3e8be72ccc66d87030c76324c77b89c313f22a0c3d5909509160fc440188ff0ada17ca32dc65b001d317e52d8a5d225e292a5abc573148d0fde1fb89b516290fde2a483f691b32c445308a7b138e0cfc30688d90ec512ae2bb84ab13ea299c53b8a751492451c3068e6d11b325244a08919172a45b2255c4ab1cee2dc2255c577128625244a08be917922fd44518919172a2d5c8a389611f42183426c84ab11b227c48b68a5c91b30e54167800918fa0cfc77b8b5d0f5e2f9c5c28d3b1436277446c4b57929224645518a4d154a0cfc38188dd9926339c3ccc4871a4512ae52d88dd160d00be01790bb0b7635e425583f78f76297c53c8aa715ba0e5416783f7122a164c2438d3287ef2fd46ed8a42805f16640178b1715562c645318a7d12c20cfc66e402f87ee2c2c58a8aa91622298453d802f067e330477b43f78b320fdc5848b0f0542297c53c8aa712a6002486443f796ae0c042cc857718be250c1fb879898bf2dc462f833f14a235ac2b385bb14a5317e5338a6b228e159c2dd8a6c87ef250c4a4894117d22f2448c8b950f260fdc52d8b0714ea2a8c46ec00911b90fde1fb89f514ce29dc8a3860d22d90fde1ca898513fa2934552833f0e0645b431d86dd212a3bdc67385ed07ed2d5e2cc8b57217616ec62f8d79a3322c5a62fccbb13fe35e421987bb12362c2c5308a93226636024ffccbb16122c3c52f8a7915222a9c1928cdb03be0fb44ff4b5798be2aac58c8a7d1cea2d5a62fc47d22d242d45848b0f14f22a445538703072a317a8b4c943129225045e48919172a1e4c0839169072a40028e0c91f0d9546a68d48b16a37f2b3c56085ad158946f63918750a377102c2048016a373077c66d82cd16863a7a61dcc3b0f5946de8148550a36b40a42a444418c4e110431446c7802a1b1a8d9d0290ac62e5e2de8b96a363072479b51af903621fc15b519d801e466e2dd8548a31b12ec46f482183420b440ec8820a317295c57a8cdb151146066bd910712822fa45ca915688671eec219516da3023bda049cef70125455e87187ad2002455c77b8a1713b626841308b0aa2af286c4ee89a304c22c42852cb0b14c22c5455e8a9314f60d1485244359de210d2255cadf09562c522c9cb0919262c3a165c2cb1609032e8d58ad6801f032c00784eb0b26121289ecabb073e29e287ec9e31c41164e3c191570b2643f289bc4ab15bd44963db90f18e6e18ba855c62508913f5652981df1509032e007859309d6032c87c4e2b8dae2ad2065c4790195332e16383bb04fd306654c8a5115922a0c6798aac938329e458a8aa7072a466a2c9c593001f032c00790fc8e8f2b7c7158af88e6b463457a4129825226c453b41299362380452e407d847a018a007c7750bea04a4065845b003a003c3bd8f010f721814665400f8252003c065801f0efe17d43c1807d0d521ad435785e308c61a343bd919d1faa30645fd8b670e6a1d1c100808321e227048944c199382271e0028aa8938346744e0917d224a30644e34fd5a33a462c4dd407d8d521ad43f58fd50ef61dac1ae807c9fab178c34687a30ed62e0c1ae877f000a2a945518a4d215629fa780d10f16322bec3e58abe9997332c2ad4d498f7e2ad455c8a97156e293c53486d7222a3c025d6cac715ae15a451e49398f561c0c8d141298196117489e87750ef6007479781290f7218ac85d4129819644f46a4845d0f06116c0948597175a309c2a68938825311743bd87830b2e116c00e865f0d6244dc0948bada2da2eb2094c1291fa93526065801d08ba44f47978744938f44ac4e391288ac7158c6a48ac0a35b24344d8479f8f3e2a828cecaab163246741c78abea2fb45f43d547c18f822c5c55d87c515ed1f068d687c30f822aca8d6cafb0f9a2afa8d5ca6d035a294a8d4ca9107c62aea6e0cab518662a2a2b1c5631b81469e563856115e146960d68a5e8a1b143428d8750a3472ae46198a8e81971e0c06551a181221d428cfca5b0e0629728cecb05162644e458c50ad8e4a1f64856519b961e2c5489c8b00a3332b842b58a46a32f2a3c1f18ab8a32b3cf40fc8016a217442c5305193956e0f8c5465191923e1b3286dca8b156a0f8c86d518f956a1b5c55c518d8b5a2b6a89cc9cd164231fa86ecad914a62abc56d8fdb15093cf686e8016859744ac86d40cb81961aa406582cb22ae003c2e28dc300be13ac89c854d222e18042408f3d019144e62e284eb00be370c2a680c5222e181430084810ab6037c1a99138a31711f44b3896d1076328440581071bbe27348c1518983fa0c5a8c3c7b3230b32f44b2518395160fb486d45098b2e189c2848c2ea2ef2bf452d8ab7120a29d22d1c1ad0b4624128bacb210ca145866798e4110d90b2e16591578d5e032a893cad9092f455c58540cb8196449c24b4fdd9fba21b2893c5bb1301448e2ab8487192544364368c39197143663c991151556) (ReplayFast.packedGroup 6 0xd0451851c5853e066c10251c384f209d41104dd19ba22bca8dbc32918f146d6096812f05f146ce5188a3310da29128cdc09b017d00be0178c5ea2d315cc568504f848206f4827402f8eea00ba707c1631c1d44de1668633035a0c9466d85411229277e167887a805f00bc85d85f513bd3fae160871b1fd5277e01790bb226e1dfc3c189dea26f44dc047c08f15b93b4e16a8ed2a26f1dd401787bb1369277e2dd85590e8a054c2dd89df0a9143fe0bf863087871be41e187a091c30064470502987760fec224454192122fd42a088c09a470d6c0e18220805f1dd4017431d86aa3e4449e831c99470e2419d842689072a7c1678a7087ef283c711402f805e1a342bb83f70efe120c5808ca31629120e3bf83f7005e1a342418afd21622b1c57f87ab12ce328464984870ada34cc5784483805e0fdc3bf8cb509062c6c89b91110f5616ec4b3883b0cba1522241c4831383348c56444838aee1a341fb877f090615cc4e089671076328480e89cd1963126464949c18f561c0c520411b82363e2a241c98d140a2b2c38187ab090643fa466c1a722c5164e72d8cb089630b241ad87ef1dba11121fbc02f07ee1a342bb902913c2287c5848b01159a2c54319877f161e1b5c381916914f21e0c55389c11f4211ac232895912b6254c6508923172a164c36587ad0a022334258518d994e2c84608516996121c0c58a86d70f062a9c7f48abb06b612ac48a896513d61eb459481d507ae43e618b8a90a19316bc370878e85233ddc14887aca1732b1c2b98a3ca05310d43bf802f217240a42a4800f09da1bfa85cc02f0bc6018487c919b130142d61da914c9cb71b8c72d50758682290280ecacb0ae629027cbcc11101d3dce3f78baa9e672a8c4368ab69e1f2a644368aac91b7236c7994ca396122c3c3818a1f134e120c3d58ca30b25333648a896513d6333477b4edf8dae18cc66d891512122f2476f89cd08de27ec23485b51e1d3da61a783169ecb075418b4f59881610243634f33964602340b686149e5f37345908b328487090c85c4ebd818e15326c0cd81156537d62b88a309b0315c45194d4d8112022c2154cb19d0636725cbc71b05820fec7f5844896af386c5ae82870522083a599c6e307421e424ffc1dd0e1e3dda4f7c4d90ca123fe4a6880b12862f241d18f690f25238e5e489090dc23af481548df807200dc33c42b385663d6246cc3a71ec9197634684631962003a2f9c26d1f2d11be23786e10ca1158e27e8eb689071eac4b2891f1792259c41d8cd11ea2273463f8b5b09aa098c09084fb09063ada255c90917923dca219c39d085105463f187a0824b0544092804487ef00bc35b436f8e0624544b28c930f321eaa091c70d1be903c60d68f50805f00bc62f409396ae2b42017c7750f061dfc32d868d012642ec79286b1005e03c459985f3069e36045cb81231ae2407460d806319f213c40e0918c82471ee447f40f18d62196c34687bb08660d3c2f98d81172e048c6b8901d1836018c67c84f1038203c2091cb97069e1ee432d85f50c5a3d5c7db817f0cba3bb403184f101b603c625d88e2805f42ec01783f6814b1c0c4ac895319422e5469c90c481271e0c0498aa70eea1dfc32d86470d1a1ac452f8563024623641a78d81014a35c4814901d00c633e40e08eed11be3f3c25d84610aaa165a052c68d0cb61dfc3ba80930f062a9c35886470ac6048c52f88d9069e2b345848b0f0e0618ec58a8a1f13c2269c56e89ff15ee16b41b7896712ca25b46508bc91c1642542c990c50f2627bc7418489091607541c383970dba204c18d82f91672203c3fd80cf015e2c8c6fc82dd01e202921b7c7030c761eac3d685eb07ae12ac48a8bc9123e0dbc3c949ff81261dd432d868d0efe1e0c55386b10c8e158c0918a5f11b20d3c6c087ef0be623fe5cb834f0bea3edc3168eed02fe036c03188df09763cba46ccacd16121dfc58787030c761e0c5538775162a287c4f089a715760e3c1ee8cb912ce25944b6886b19422f2440590950b26122c5218043068641dc214816902de2c8c59c86dd0f21048e52f8b09161e1c0c58a8a79228e0e5416780090f5a259c44781228ac72c5447f89fe886b224c6a640938efe1e0c346865b01261ac42b184348be71fbc1a7852b0e9214a476e90750889158e32387750be60d3c6c08562863341d418c4563a36615242b185f511b136060308f3291b31fbc8d9862b0c4e05fc295806289570c5c0ea85e318e219ea21ac7750f061dfc34685770956288c46c8b0a812742d432d868d0d6210d433486f5183636040494435839246d4049c77f219243d43ba87830efe45a48b6917b128625044a68bc9172a202c88d8be701262c2c52d8b07071e3d6c7b383450dbe10d4214516d95461c0c55250c9a19245b48c0caaf0acf159c556516d9972259c5f491698ec644be1a28347145543263ba87830efe2aa45518aa5152e293454c83450062339c4a485e31232448a2f9c5f308f942d635887750f061dfc3469181095644a280ec0c50aa139d654d8cb9155d39b649189688fe71fcc4604d81818e46da091ca43067a376c1738add015e048a6bcc395059e0dea691c573147d339619f8ce4998315cc5164c7d8ae628c262fcad116ae2c5a219ca6115522c2c2198a932266246c19981df113a35da599caa714be2c3c5848a9105aa)) (q (ReplayFast.packedGroup 6 0x1a4c67981df1136246463886788a6743cc8758f011c323fa46a58f010b5a42644af880b06421564067853314d2299c4258a2c9c330c841a9835f1d0a38645558aa1152e29fc5268f6f0efe45b270cc5ad1c322afc54a916114c538662d68e1910da25644af88991016212c5178cf314553a167428a9aa26f21f4130512384c2226464250f7867202ec4c5c98b04c13fa63bf8fe8a1e73dec3b650eb9ef63e663f5876692ab1a4c7a845338aee43cc87590f306423c0400283591f3218cc2998b19157e2a547108954a1e73c048798a9a9bb32ab42b48a3296eb3c045518b0b161a2bcc55b9171147e3ccc7738d868a673c044f18533148a2af402c8a7a8a67278c65d90d9222a25644a9895f111e21f45ca88a1101614cc77b8eb30f5a0dec1be8fcd237e1c3c7578dd916e943ce56f8ae1146e2abc53690d91dce39c2742cadf15c245645298a37155e476c5f58e849fb72bc457d8a5715662bd47ed8a88a16f2bc456a8afb14e2295c57a8a890d2644da859cf7b0ecd406634c8a589faf1f1470c4f99956a2a845398b0515ae2bc451e83dd00b13dee3ba81669e932a7c3e28a969dbf2a845398b05156a2bc43e281769b932b8456a87c5155d3526192833d145d34e65548adf16322be45228abd14f644a402c4c9f86ba287239ed153160914265f58cf2859732a418541678efe00bc35a86af0ef6059c3dc87eb0fd20b2c5518a5b15fa2bcc5868b0716162adc36b8f5b12be202c7428a3e859700bc0b387eb0f721dec34682cb15522c645888b1b157a32e44b3847d9942448a165c1670e7a003c01787e90fd61ee43bd86af0d6a1a3428485490b3237bc2ab84870c0625644af8ca11016324c6ef41678ef600bc35786b50d1a059c1658aa314b62bf45798b0d160e2c2c36b87bd0ed60c8423e8a75072a06b47d08db312b111f619087bd06ba2adc80d8a3e8597059c3bd802f0d6a1a341658aa916222c642ac85570ed6033c24383211926246c44e8db115260d5c5fd8f0100090b2e0b3877b005e1abc35a868d08fa0b2c5558ad114c632d42ab8487193e275c53190f314fa2e0c7a48a94993f25dc5fd8abf23ba2a52165c68d005e1abc35a877b02ce0b2c23e8cb50ab2155c2438c9f154a2bd43de800517f625dc8ff8aca993f1b5c3818c93169a24542318bc90a9224fc2a78599014e3eb43c78f7b0f7e2aca23ecb0515422bc43de918317f60012165c1670ef600bc357868d05962bf45798b0d160e2b645648b0b0f7a1b5c2369019164226c2165c02f0d5e059c3bd8cb50d6a1a341658f0121c23fa42848b11159e2c0c894847d138e3bdc1a9896710762db40cf8f568a1300bc357877b1e0243847f4917312a62e542848c9f159645fc77b450995fe44ac77b42cb82ce1d1c01786af02ce1dec35a868d0596469c346802f0d5e1ad43bd8167059610742848a51131a272c5028acb15a22b1454c86d70f7a405c76f800512b22a0c6e4883b1eae067c7a845098d1a00bc35786b50ef6059c1658509193f327c2b08af4993f1b5c7eb45098ef642ca165cad515362b6c56b8a5315c247c43de800506ba12ac48a896519b627ac69c8a8482cf059c2dd86270a921cfc00741678a121dec01786af0d1a059c5518afd161a2c1c56c8ac916162adc23687bf071e44e20b3c02f0d5e14243bd8cb50d6a1a34165855717f6121c879876b06423fa40b38aa9159e2c0c5308abd14f60b3c1c48c9e82cf32d46a490f702ce42dc5658aad153247d47cc416795fe2ad4539912b192632840b350f7920e20ec5ca891322ae45ec33a4fe995be2abc54d8adb15ae2b848f892009f331b5c7f442cb805e1abc3bd8cb50d6a1a342ab84871f320b2c5548acf14c22af48ee8a9285970b2c87b8acb15a22ab454c91f524031b5c8fec7bf1fd143de1658cb523fa47fa165d0f7059547f623691fca3ff2a9452e8a8f23ba2ae28fec6d7139a2d3448387031226261a7cccaaf15362b0454291dd14a5142601786b50d5e1a3428491fd1546296c57e8b0715b22b2458586d71ca211b45c18a751f322a328fec02f170600bc35785090ef61ad43468e510aae2fcc3b58cbb090e033c190920123fa2c645888adf14c22a4c89b8a7aa3fb32ec90091fd23fe42dc5288acb15a22a0c89b8a6aa40332d45828a8b154229648f983ed19a942de23690b6a3ff241c4888913165e2e9c08389871b6224ea8feca9b15b62a1456b8a5314da1b5c7a451fb8902057c8fcc01d01bd14262dd854d1ca215246eb8508a27f44fc54d51f7a00229f28facacb0e062b428f9d0b1160947c656d870315c147be1398279089147b654987c7151147ae55487c7153d47a657987c71615479e452837c8d8f101420386c6a10b0b541c78f5b07b242128f2c1c90cd1478e5838ab9151e33cc52e4b7596ea03e24f7c4d513dd4786539863314e9475e8eb8b08a3bf1c9420287b6a3bb33cc5a1900a892f2b6424b8f32a3b72a6c7ea8d77150947662768548a09f0ed48274f4985aa0e547a451d799e62a428eac7250329474e19f893291e31b6c47843038cf20c0c43d47358e6a2c428e8c08101061c8c20887b6a2e7180c8b990a70e6a1b5c7ad8aaf20322aca8e7ca59156a33cc54551cd82fe18b28e5cb0316da2b7a8dfcb730b913c3e56791bf1e1d4726559886d153d00be3bd802e917722ec77b51c794ce) (q (ReplayFast.packedGroup 6 0x226463c521198b6005a814c61f2051335e66b87aaa40f2af41f18a92a3eb29ec7cf8abc853b0a7414c868487ab017c1ea51cb8a2a2ffc5a9868480831b2c73687ac807f00fc0208688a34f3e9c51d50d18032005c868517ba2f62b8228ac6891c1a1a0a288c5150a221a0a8bdcad10ad2291a02cd1f51591008601085f50f0601628b9c5290c5d448e31d86cca0333124563901915f943de55a87bf21b538ae6b6919707c638aa876caad0f7e48aa86fcadf159e15a45224fc984f6074250cc7bf14310ae615c90289f4f0b347d34f999de210a26a5c2cd0646280a24bc1c905f900863bd877f0f06125c3ba8bd51f9200844bb87471f32352c8764021892e1e0c02c86050c020d5c3f5802111670b041ff92108043238445980209faf47c456c4d4b8a661ef46a54fc9892e3b7e3f58bde9a73268c4ee8a1b167532a64ce89d914262cea4e3c327195d08a615f81f10451125e3c180590bc61dd469c89c7092d158658c8edf195226ea24bcf0121c226ec4b3896511322f2460c8561092e2c2a2b0c9bb12ce22647878561227e2abc5298a850656476a787ca9f22f62aca76fcaa9234e2af24e3cbb9138d34e64e387751e021e0c02c85e306a62ee43bf8d39196a3d5c0cf876d0d1a3b7c8be90e09dbf259c4b2883b179245cc8e58f0e9a730d4c03b49c78f0601642f189c70eea3c048708d3921ee26ec4b2896d1792202c86c85ad242d38563e28004938f1e0c02c85e31f921dfc70a8f01182e271c8b9923121c138567e48783244243b46e490df1ef6372476f8fd7153e2bcc5598a3b14ae2b142418389068638527e4c783240e1dd43bf8d69138e43848918fc8a463254c5ca8fc91a4e2b6c57a8565148148be3aa874b053a0242915d22b158d48b65798a570d32462a770cb0b157a29845678b1b16222a4c34c8cad07c63b82915cac923ea29447b78a82a4531b5c53b50a781ba065239ac7930f221cd436b90a6a44b2c2c57c8a45157a2a4c5888175065a4892913c3e3059a0c8c730522587c622ea911d21d147615a456252218fba3c2290fc93923261eba90ed21b1582159451a521b8ac248662b78a36a1ef2b544cc89d5141e2acc57c8a89147629c41f182cd21ed45be1838db122dd485e89f8aaf146e29b47378a9a9a3f0d6468f4fc788123f1a90acee11925484e5838f6f14b931e61918c78a423112c222812f030532ae65587ac9407280c3c951b98fd646e2907c7d1192d483616c87faa41701740e48b60a24f1acc89352098cd2003c33246d1846a1b42903c7751e0135a61ac8d68a40b1abc73c5183859a0c8c8c19137859a0f8c1919136a403353c86951df86563a7a6bec2d51af946fe44b8308a3731abc3b751af83aa2d9a8c1cc771d3d458655a8c671479308e3a98c230e9922ce2b288b29b33259472c4021802a006400b8020997f0c8c65f82e7034e36628a2c389059e319c4828a2aa2632abc3e58ad4a22b0f6c88041238d26048a87bc39f21ed3e363e58f8c91c71eec47150538c1a414a599c7bf16653b464028ed097a70edc5e945938f7a164a7c6c3391f1931de01b8c76a0871f2c82146118f8e1842793c08b1e4d34667908d18a1cf1ef48734c018d26300280dc7bd203500263d1800887ef27541fb510d811646ba87ec33723713cbe3df8f2ea12b124c2ab501f8f7e44327eec7bf1fb93fae0ef901e9f031a3c7c046218c423faa4ffc69313fd332e0308cca9f5318ec84a4d23859e3ea2642c2cd19090b0e1618d22904318fc41050f3859e4512768c27d1da10af61aa82bc9c3f07f470f50bf86da43f279dc41d22290f0e3f283c298b31f648ef456387fe3162266c4cd0ac50f3e17083ce9d6f133475b4f178a8e3cea22ec45d1e2d201613e8804a16f0224045842ca1671c1c0f190c49fd3025c8b140598eea01627ccd0b715e53dee5388a690f8a29f202ccf7b16ee3dec7cc80589d0b2d0c33d49e39686336a299cad50f7a2b8202cd0f321661ee47f4835300b23dec3e8877f0a662aa455e8b19226232a48df45339ef6016487990b30efe1f442ac80cf0f723fa41af83530642278c29990f293c73a144f18a9715562a9453f8a4d07c6077c1658ef693c748044f1916115ea460c65490bea2c316b4773916093c7278c54090e3240732a46d84ee790da3b9c4254e859d0a2b52900cabf15f6291c7108a9514c614246c351ff82ea22ea7f4cf7b0ece1ee43e8877f1a7243cc2998559019e3dec3b387b91fd20d6487091239fda05dc54d91ff153d3fa665d90e1224647fc54f8fe9147547fe2d6856522c228c2891ca9b132228244e78aaf14da2a1489f9122a37f2c2c89391a7952633cc530518395e6449c8bdca8919e6295a8b0ca3314821c0c88651598fda1dba79ac1c11e69455e3ea8768a2a71c0c49b89650f59449e0e3835f1e6943ae1ee90eaa22b3f6c1968a2c9fd344544cc89d5141e2acc5388fe915f5448e16a8323224543ae1c782cf21ed016602c87e921653fa61ee90f69fb70c8c1938a3280b301647bd8cee9c330b545408d87145d2dd656b8b5b15b501668758f0121e614cc02c8af9133227545078ad5153e2bec55983dd071e2dd4538848321ee28ea5bac35306be1dfc7ed45338642449c5ba4059a1e643ac780853315522b7c5818b19157a44a470c8a7b00b2291270cc63315520d4c1af8a9314c2) (ReplayFast.packedGroup 6 0x2b9452a8ac30e5e279c34f89b110762bbc06c8d649e271e0c30291169d7b1aa45c08ed71db23c0400a8ab314ae2a245788afb15f20f8c628854d0a9203142318c8d18b62b1478c847f0d3e018427280910e9e1c0438a87ad15ea259c31a86d721a91be63ee87a10df22cb437b80c70aa23c4c00f847e9c7f487471f47358efe1cd21fbca8905aa2acc1968e211fba407c4ac850511323ae46a183f69c7f3b5c714d22315a938868e489fb1bab1e0457a4d6d95023d045494bc19c4242fc8a449d7952e1efc55447959ada2a4a3a3c9d716311cbe5728aed0dae2ba20ffc52b245d036654383e3156100565df80150382381c3548b6122321cbc75e8e28802b1aa460e801509261aa46d28dd501b1040655e85a5155d03fe85f8d7681b339a46d240158d5200fc6228e3f01b2145400a91cb1c1a0a7476281ff0daa1bc460d86e90de64a1c5bb8c230f721f443548b770182383470f81d517023a2c1908101019e26a42aa8bc10f0a428c07f85991f1a3fcc3a38abd15662a5c5578db11c82405a3a3c3e30616225c5e48747153e2a6c80b8aa88e8f1d1c1c787949fe72c6455f8cff15f6291c7108ff29f1b2a245408a95152628bc7738a7e97830edc1c24101815a1564080860a83ff1d3c3a687e918b903663548c45224e482c5c0807f01b202440ff8bc11f1a31748384e3f8d5200fc34286890e4241b406c8bc11f1a306c71f4f8d81f6440a71fc6a91c7e3a2a0ffc0d90d0207fc846816317b9375664b872f1ba938fe7038c4503820bcc01f8e3f002a1c8414e924c9c7f036471f85589f0717e43134de5932e14b4040901297f30b341c48bf89b8307c47c14c758f1e1e4c2688113205d178661983e3242e259a2e4ccbb0bc2178c2ac80cf18ea43642cc854d1d0202bc2e4929d17772a242f38a868b934a645dd85c898eb256463a895e8bc31784057854d0b3249fa6bacb1915f229145498a7b157a2aa494e8e7081930324408c54d0a9e13ac23f801d08b635d406f81610aad032640885e30aae1564053907f0192116c02f847e90231d9c3dc876d06c20c8494992a310222c6457c8a45152629ec55e817507c637942144811a556223c4ac888b172a4a4c3b6832106c21d9c3dc92a31bde1d9c3dc876d06c2081c9568dc1254230446198b511986260c4fc8a2f15121b842d888111f194aae3b68361255628cc559876d06c23a22955d2930eda0c8405792ad1bca4aac17352ad94d628b42b78a70a54702bc45c88b5111e2e5466c92a314d230cc53252a3a5464aae16692a995064a9e51792a58ade2a22951c0af1172223c1738de5254328cc94fcaad0ade2aca6f2c39f21c9336655f8a7d152a336458c45e19976178445c929d111e29945408de514fd17864dd8967111e172489485e08b9332ec2e482e7073e0e5454b529d916a2e5445c88991376360c8b74c759132202c94c45d78ab6155c0b085d697f32fe463a529999764a6294dc1612025344e68991490f594a6694c916f14ca28bc5408e7114fd4a5e9479297132d4a665388ab315120f8c63c514da29a018a4cbc9970ab14a5e2eb92958102058446945d7a026037c2a6801d0bae11fa949c6b525231f743b3528f8a9e41fc053801d21971564865855a95bf072403146458912122c59240e3859a241c4888b2f10de2e9c7c3821301c60ba22cdc64515da2be42cd8adea51b2df416886e52517190c46052899a12207a4c5c39f131503fe2cb80ff020224d40fc803ea50f14442615285884e10a41588a1685870b0c031528386820b4c05882e885c724247a881a7194e2f2431a89fb18fe27bc17183a71182204c6848da8966b026408e8b34a50315bc57d50e18a5e2bba6cdcbf3198e00825f9c35906c2366c1af8bf29b37366c5774bf394fa2a541668abf148e2b843c18aab0712319c4458b2f190a033c5f990e09b372e741ac8a9506c20c843b38a7d059a2b8452380bb157e1ee46cd8afb0fbe2c641cf85a5140549fe4dd8c3921b149f644c8260a10f2a9c6918a78928b0f8c4a29086a4f7121c0ea867ca4f308d43675265a4ca2b7213ec32d148509de13b827d089136d60e48664821f04f40878db4a4ef1a5455648d78dba1b7c40940198032005400b88d6a4eb293c1a48a32a4e7070433252718dea1d3a621c1ef188549be7878af2a1a30054868526d81f206241c0515f8fb2457a0cdc19b03fd49ae07c8380a4bf2ae431d925e84db09b4125526983ea422a933caa507b22a3a3cfc79f15154996566846d1601498e5b081c500c54986222844b07763b7413e812f07a542662d69098a4bf2a5c4ef8a68a4bb4914564925b8d362bf292cc389109d495e57887c7160549568188762a04727d46e789f09fff2ffc74b868a900b20148114eb7a2aa3ffc5164d53838219a2461cd5311863ada929cb110c6a2c0a928c2970491493e36a86d2a49b31743a7524ba48a1a5434b86e91baa2942833d067156d492691f8a7a9d573aac5b95247837e1992922c68f0d2a2b1a921c4950aad49065818a7b169629828a5d14b153d48fe5549101157948f65878b010dae2c5291dc69b0d3a294291cc3371455352e1cf8d4a97d70c1c5f5907ca46f1f2c5788a57153e232c538523595e61f2c55b5233a2ee2a8a645c727191548c60fa83591a2f3f1468b4d019a0224b2915c7eb1711488676b8020a42f)))) (q (q (ReplayFast.packedGroup 6 0x320e22d8da698af1f4c3b348498dd236ea344c5ff002d161e44488a6849b1aac0fa824d063e1a1406e9160849b4b0c7e28d1706aa2afc1ac8b1706422c1453e91bf162618d40fa86ab07ae1a243428e931e56472c3808c5715560b3c1c4900719da161c63982e7033e02bc03d819d049a00ac0db4587890e2c4c31a8a2713d226bc448888b111e248c450895906fa0dec6418233045e08c458c90271b9614d42c285871092363426986ca99db0e2416783d710fa21ec452888b06f631cc173822d033e33b2803c321200d345e0fa86ab1a2d3f160fa86ab06a23f1483752c38d5607d42498688a5831aac82652518e961d34294845d24a21b4a38dc7190e36005a95fc15502a60c7a44ac3251129119e3fb8467167122561668c35112a2cfa95ec39511dd380e16a8e031aed4aee57187bd15dd3d7e1cf8f5ea5730d5460252b78102020c20b4cd38f7a179c66940c3818632324e3c2cd138d4ad65868abf152a298c6798aaaa36b0d4c776807f02be08045b34183a36a060a959c70f07de1eb28e6c7ef23994ac63bf90090da537a631e8de8a29f101c202801684d710c483541b7836e09ac8a74727962a2c5c55d901f154d07e600b81f9048e1c9c1554ee38bf63b8a957c4930aae17dc28ac55b0a2a155a955c08f0bb61a8c90580632532260282fd01120bd4a8e3328663039211ec0315299818e17442a644358d4e4082047c435011d49fe2f38ad4a49b2c1457885e715c948be790899ca44b0ff400b422383de06e43558222a42f4534276c4ed09de15228a6c35b1ae23b748a651f58e2a0184375874f09ba47d2720c0ff1c823d6a8fac78123ea1b4a902c3bb07fa11228face27005946fe0fa86ab005946be56e85a515d54586390871f002d452621787710f813bbe7c18baf0bf2174406e8eeea28b18ac0a99012a2331f5c2fc87b699331f5c2fc855719321eda83fc4810a5a007483f51178ab218bc0a980168aa7154c5195103819e46fa6c5c52f1fa52d4e2b98a32963f069c0038f0d05ca04746c5403fa4d200fc0fa8b1f16a6057c18d46098c12181c00b50ef806a00dc7c389c2852b1eac14a87ae8fbf03d48b142ef8fbe0bbc86c8a850b9e3a3c3b586f985e21be286cca830ed315a451742ef8fbe1abc378920b0cca1da468382ef0f4142f652e8359151d40fe20780169dc30b841c482e51dc245148d54f71956229544828ae49dc3458456b4e0588da28d26bac35305f122ae34e80f08cf70ba4172811d04ce22aa199c33303be3ee2280cc210e1a140433d46778eb20b4416987fb1bce207c38786769acb0fe418f4c7986760982135c26b04492d9638086d292731f1c7b846d18f5a36fc7674561859e40fa251c3e306460b344c54017802e42f21cdc39b214615821cdcbb909462be455e8a4502ea2a4c1968b1907c63c0451189ab14f635d4166836d0d5e1db41b1820721462c2c5b2889923ea31e40f081e3019e15642f18d6516222c6c91289390c7638941cd839d12da247c405842b056a21fc44088710da22ce26b2c99724092d965858a9307c6259c77b85e18f022c42251c4a321462c2a251cb030c662a4c53d8abd06463c0457c8a451aea0db470281e103c61e0c166832316320f8c51189e513562bb46b28f6b1c4a23042f08b65117e027c68480d307360e74421881f102603dc2ce84a30b19381655e8a9315f23c0458c83e323ea22644b38f6b1dee3814576456196163c042b08b0b16322c4431d8ee08ac33c0457c87810ac21dfc6b250d58a9e13ac2a650bf89d611fa846ca4516ee42326bacf01152629ec1668d74a147291476b908da1de2be283bcb2d018e3a3a28ac55502c21452734c3d7235d369e7348da6a05f1d6c1a082e6a00f0c3c4518bf507ae31cc1c482cf033e0dec173822d19db02bc0ce807a807f2c7c24981f50d4e3a4c9349007007e343c67690a69fe7189c3178131008911662e78e8f08b21e827c9c4ad0e0a1b2a5e6cbcd0ec538861ad90b49c3328343bd8a269b7315342a7847b0bb9361e6d98f9281b33b5c35480d91b0e33bc57d4d8781b2361c6678db89b0f03646678a4687ef01742ee40d99d160d7c1a9832101b23b5c00a86a917020fdc3c18d87133227545078ab315e22a2452b8a3b158a2b8c1f18e2100861a7c4ac895312be2f2441d886b11322e54405907718662f9c2f185f10ab2033c712830b0eb2076c4578b23250a0e8c59c4d878d522e0400a80d91d160d4c1fb87830f02254470c8a33147228bc6c38a409c3338647c6c56f150538664a88e191db315bc5614e199c323dac7444e1992ca2f244fd856f1595361e36b8f6c87ef3a2c1a9832101b23b5c00a86a917023b642bb83f71c32361c7a0ca310ade2a6270cc0d9002a1aa45c0877f0c05361e3d18bc112be2f244058e191b0e38945174d878f462f046c38e2515010fde5788a9f07ee28ea76cc7a31d160d4c3548b8117820c8406c8ed71db2472454f8a89179221da76cced9146628e45188f138bce3f7276cc56f155a3b9c54c4ebd84620dea6b2cb190bce2bb206cc6a9183a0362688cd111631340649680a71a0103663548b9d0d5233bc2cc8e3f1db23af406c8c51a1de291206cc5991c7e3af42cf86a917023b5c76c8f01002a31442a68549018a031c2318c8d18b63c646e1847f188a0184272921101221d3c38087151e26) (q (ReplayFast.packedGroup 6 0x3552609cc1305c93556130839f1aa93f6e24985149e93166442a4f3b927a420c2aa8d0e9c5f2bcc7178afa9e1f349c740c79919252e762dd85f5173a3a02735ca3b064e2a22714d1610d0d1f763ee8a2f14ca0ce45404e1594d20f8c53e4d9b8ef6366a6dfc4930d050f2e099827905ea0f2a663c361198d36ae90e8e28984b0fb47354bc39e0e0d8c5e14b9f973e28cc91c8a2c973f2e7c19e8339149d2e7e5348343149104c66d58131008a45ca098c13122e52e6e240850b01023fca3fcd0cd092a32523eecf3b1fb629a237cc5e71a4d1a260af855c8ac32af45578ab31e02426222cc4ad20710bbe3ee82ef17060bbc3ee8bfb0fba0bbc3b887f925221aa435a90610eee158456c8a3f156e2a8c8bb8a75161a2fd494788b7132e39c406d80dd08b22bca2b0c7770fba0bbc3b887f90d121dd494886a90d6a1a3483092c90ed64a3c1908463132e036c06e87732342155c22c8b9b0bc6201c2b08cb50df115865588a6f0ac22a725cdcaff14e62a8451e8ab515e22c141c483dd0f8a47fa37cc6f9100d278e518856f153d201e5268a4f14c6385452b46f98df242a40d68a2d14d23dec53e8a7714e233841048dbe8df31be455f8a7d15562e6c48246f98df245b47a48c250ca91be637c8a710ac22aca37cc655000a241c3e2925e85df0bbc94886a90fba201c3fc8ad9147e2b243b586f90ade2bca177c8070eee4a443469061173e1dc43b9909b1782278c54082ef152a2a3c54487c5242a121c2eb49e3900e426c94886a90ee21dcc3bb86b50d1a3c3c60c8a5115a2278c5654f0fa5221aa483087dd100e2e7c3b98cb50ee21ddc3ba86b50d1a4b3c3b585d717820c8437c848723164ad478792d303be402c6bb8919152e2a744b48f6a973f1ddc3fc868925221ad48308ad714a62a1451b8a9b1faa18cc1988e030ee244fa403c7770ff24a443549061100e4a5c56c480799762e7c3fc868925221ad434686331fce2b045298a3714da46ac7ea833d0086201a7f3d2910d52418494b4b9f8ff24a443549061252e2b5a3fcc68925221aa435a868d20c214ec3fc87711fce43843bb877319764b3444b8915020e45ec7708b9f064214ec86c83ed167e33b66768a50a1c31fe484dc7dd17ed3f9e96a87f89dc33b845644ed38582426a3fcc77125221ad43fc8a51155a28d41a18ad10d522b248308ac70c661a243ee8777153245fc9658bfb1da62a0a3fcc7f90fba2fec3fc8fe70eee1a2494886a90d6a1f745e090e1230a0bbc3b583210ad228fc5158ed31461461629d9222a1c318cc7704fe78eee1a2494886a90d6a41847f387dd17f53f9e57e8aa11516473c16a88970ee64b323fcc53b20c22eb494886a90ff23b862b48a3e8ff34a4435a87f919db15a451547f98d1214ec9618fe70ad215843bb8a308d131a2429787750ff24b1a344cee125221aa43ba87f925a241848c287710d6a1a343448aaf230e067c8d5835d07820bda344ca851fa243843ad875719da226c48c8688a30f1fe494886b50d521dd49688ee11faa2a148c38fd10ee21d5c3468cd50662010c109886712261a263448cac9dc31dd43fc87dd1dc22fec9624ee18eea1fe466a9291230e41848c286b51fa21d6c3ab868d067a06b47708b6d173232ba770d2910d6a1dd43fc8fd119aa0cf496a86a925a2461c83091850ee243843ad87570d1a264450489cf15a62abc29a877715363b841ee88cb0ee622444458adb23e2243448c88a111e21b647058d8d22014b563ee8b82a4ff49fc56952d195ce14bc56c5187958614bc560518595ca14bc56b4fd194aa14bc5294cd5946e14bc51c47f98fba33545c187dd19aa4a443548bfb251e265c06d80dd1fa211662e78e8f08b240143fc4fd199aa1f7483092910d6a1aa45fd928f0eee1dac8d085570bc61dcc19087710d1a4b447e88f7b1e92461494f8d92a30b1d6c3ab87c507ba295c5788af315ea06b438191869fa31d6c3ab800522fa299c5508fd123094b463b88deea34341fc74b80830a32142c03086f7234133563ee92910d52418434686b50eee4b3c3ba92970ee61dc45e0876b0642175c24386f919aa2a245408a8d152a4b445474cd599aa49be5648af30ade28fa66acbc10eb61d5c9378a5100b2335237cd0610b9e1be4747526f97821d6c3ab918b256a2cfc93792d3949e2974968c7c52429462e44d88991232259c8058987231629547b58a4e8baf155c2ad85d702c2404c2a752cfa5221aa48308977252d44fe89f8ae0a59b32d446052cb958e29ac54c8a51155a158456452c995ae2a6c5298ad914da158455750d9a1b22a12963cac3147215a456952c594de14bc53652c3946615a455751df95620f7454e40ad815a32328bcc4070891035e55582cf14f900f606b803ca1c3438457050d787da435a830c7dd17bd233e15382990e99133627e823510f2233c03985f1099922ce03f88b289df13bc13d8d4f18361bfa813c403062e409c2fe87b70e561c8c706820102fa065c22590c31eae1cec2e6862ca04f17e462c5007858210142254fc5979222fc3c9858b070e03b41c24e3594ba1b5c52c4d5d9aba2922702ce05146d05462e781509b7f0f745d98dbf1c693a4e1e08da78fce1e82053d061003a029c8bc91429a2f174c68381c922123c5c33446898ee647c2060c0c1191917f62fe868899db294c5428fd523bd) (ReplayFast.packedGroup 6 0x37cc28052ff92ee4a3a4cfc6df1a4e3bdc4cf8c929a8b16ac6a252e1a5be4b8297ec59917994bee83f8556a37b14a48de52f986b60b24201856318d6483c18b817d20c5409e1a7902697c32f8444d52f78d260b340d682e51122222c48c8b2f195a1e9459f52f3a52e4bcc96352f5859a2f6c7d352f38ad24b1296fd2df0f0e4b6c76b923ca5e323547c752efa486005a2ffc5ff25b14bb637086dd15fd4bae94b856f25914b9e9739296a5d317dc2fd8016a5cf15cc91e52dfa5be4b22972c0db07093df60158f7ca4b7491492d51bd8fb246f25f2d14d0ac60d545d88f9101ba033400b849108ea2f92971c74d1abe1cb2970cafd0dae2c1a826d04d0b914b7e962856f252d4b763e88004a5ab0b1c8084ef38fde458477992d4a5b74b142b99296a5b3101c39552d78fde17dc2fd92d5a2c2005c160874c922f125448b52d38ad24b1a945c2d725154b269648af0a59f4b2c57f86e31a714b2e36f86d719514b2636b8af4a58f2b6c36b8ad6a58b2b2c36b8ac6a5870ffc2008016a53b4b0c71a92970686463c94e879525864a5c71a8349186248f2914d22914e54b0e94e879514c2291419e8343069229ec55e923d0fd62fea94ed29d14c20cc4522529d9c6a0cc494bca410dae28f2942c7ef1dba111c222817f058e018a907c5fd0f6d056690781592315483e0558159003931ae3ed8c6aa2f305f48bc4ed5813614f2610cc210e1a3b528acc329059a052a854c70d171d40f61f18c78a01b17c41f387ae9fd70e7c76d4fad8bc618ba7a0c35722b1038e0718ed713c533163dc8bbe97ef1a946774b9d9c3e0c7a5a6ccc51221245e06680dd2421180e59f87591959038e07189e3084b1abc5bb40e3922e038c21287d11e1110960718917084a1f449078010884b2f54071c91715422a8c52686931e822a7c51882ef1552109454b8ea31ca229fc53390a903be038c3bc80f1154910965509291122e3d0454f82ef15522da419087d3084a2a8c5268693083a1de455286d71f2a299c54c835314fe17e45d7855723a2033c243852d1fd615244a985990c052a762cc8a0a906f265c2a744258f72245c2128a7f21422a5c41b8a9f17f64a4448b90a113af17e49478eef0aae14a429648378f964a12212c7b925221dac1908a4d15422a8c0ef8425153e0bbc5548a990f962a5c5fb8a312152010c6008463251d109648b929115322a8c52681df06021ee43b5832115421a4c5188043084a394465d90a911aa2fba212ca9900862a8c0ef83010f722a5c2fc8baf0aae474406784870a5a3fac2a78867106e02bc10a842501d5245e1778aa915462aac550898513fa271448b8a9d169a275c6188a9713c61fa45fd8f091532406453390a914622e7c52688611f2a3cbc4ac896704c21b84661898f07ce0f9481e49d78f722e0c4eb4b4da5222a841778aa3155618cc53f8b4d0f72275c5ea8bf720324a3c5268a3114ce42a423181df01c619525a6caa105de2aa45559291154617245268693169917261778bb917aa1ad43ee8b770b912d3653f8917153a4a445518aab1542077c5a685e30bce155c2ac8a9f090e033c3f48c070ed6245448d83211be62274533830b1ca22f025a6caa314fe077c9488aab15422d34067855b090e301c48a89191be625a4533897713752d365518a7f03be2a641038b4d0fd62fdc3b58a31197642a4190804317dd2d365518a7f03be2aac54b8bc113760cac1654917a5222a841778aa915562a8c48b8a7f169a293434981df173a059c2f185f5153e1ef4670877f15492e763b6876706421ee43f58bc1173a301c24385570ab6178c06782cb13752e7648d8919113a25a41858d8313752d361778aa915562ee45ea86b50fba40345ce85c8922f305c9488aa105de2aa45518aab0c662934349877f154a45b436b89170a92118c3288b4d120e2e542438d330aae2a7c2f187bd1a4d245e36b86330b3216ec54f87bd1f5a33444ac85e3122d4a465188a9b0ad22a62942c2ef155149f62fc8556a4bf1414144881a9c1f47340bf851b1c1e11241548016a473303c3788ba51c0e1e840e28d06a4471c3c90e4b3b91c63e0459d521d87ca1eb2890c5e30aaa44843d5500d952e403455582ef15521f2c62b8a9ea01b10744eb82ef2019079e43281e6a40f38c43298651034e119a8ffc147029a441274ece9d1af147c60be862c9d7b0b543fd87f7103e425c75e4fdb81023f6c7fa51a1807a03ee07d80ac8573173480886190c360ae2876c34325093e4e180929c9e370c8c78d40e38662038a5f5c2cd17d53d7e3d190ec966b009459a4ee78f7a3b9a5fcc32317f132363af800881ff0c0407f4bb386723d7a084c63b1f25040e3e28bb2818b031464640fb81f6323206dc1031919033606d8c8c815302a4646401d803a042200dc01b0199462e00d810881bf006c06f5187946e28e476d8a44a2ef04045585173837644fe0158220a1c3481c58c4e159c2a2992866cab10a5e2aba850c7d51705426e1ec9042a133258c5198a4f06622a020cec1c103393cd68508ad893c7278c54c493d927a3e4464640c19e6a030417c41eb837607aa841c0cf1f0d334e2cf8cd29be70b3431983250d2637ca280c69303be21a444b891512ca083c0a589ff0a024432830c0f316753c6e93e8f1a9fcf0cac1668fe69c9b3934176503980de01c43884fe7835a))) (q (ReplayFast.packedGroup 6 0x29f40ba839f0f062f047a652818ef63054211527d8ef6305c2115279871e2f32017c6a3005d499e355802ea4530e4c8b151fb8c720b6c43d518f9a221e4c58c499f8dba267a7e1c2790266018a7a5c9ff0e1e0f947a5446f8dc23f0c2374c399872400a796cae90b4a2b6a07dcff501f539360d68337073e330c7ca8c1312b21b8c16982d1111e3934796517b9e0203628abc2ef1e01108e5688a4708464a02715c9b725fd37ce2ab855b02c238aa600cdf31229108e5318ad105de1fa458c917b1dae2c3434c8c0117f62a540ef8a4700860cc44bb8425157e4a645828633208e38d42438db3130e47742cc89151236038c3c08bc910de004410a82af08461e5a823c52b208d30065318a7d22f62ddc3578b05035a0bbc58c8ed7161a1fa4568876b0642291c947804308c630045c381df1222243454a8ba712b63a8c4998abf01c60e7c3c082ed002244960578e5f0f2d445e0be9204a08f17340ab50138a5e24da7f4c35d22ad0386070907c9f872c843c7428786a61a4c1434fbd872a3e9a733c58107011b461d28e671b290ac619b82b107ca1c2c36845bfa01a206c76185be9f3302fc0038fe89d3b11e433446fb80c21bec7de4e69945a15cc5354e65945a15a45354e619ef23ebc8a14e358aae156c2fd8e2ba02647e423f854e9b6715246f2854c9ab70b341f18e61164d315e2d588128fa7018c808862709ca152217fc2a905fd0c463e9831118ae17e439287230e6e445a6a4cd5b0c5d0c463e9877d062239445fd85f90f6e155c8e885591dae47ea50ed1f909010c461888a1d22310c4662b86b50fa61dac1b187d30ed60c442069118862317f490783110ab134fe0be801698831e5c2bf86ca943b101420380170bfa14a40ad8a1c97df103420785fd0262005a5c1c7250596005a5b4cd49145a0cc45324a9d9fca483a50bca3901762b4a3cfce9d12c11e6661881dc850f12ac48a896513d639a477b41dd80222a2c54782870f321e7c54a81dd15051e7e5ea8a4b1dae2a34823877d0f3e2da20eeca2f0f322f5452580431dae2a3434987eb083a1c0c4bb876b14ca4a3c19081ad01e2118c483891118022d544378ba703ba448c10b893304aa0a2c15b883990e622023ccc7eb177e2a343cc869115051e663cc8bd514951e665468a890f3220e454a87bd06dd20e63f5877d12ee1dac3cfc0e31976299419092bc8f332a344848c3512ee29921c5c90901e10a1e5458a8f145e00443cc879f050e0e2c9528a82882b0abc1b7438b94962a041c587bf152a33bc76b87e90efa2ebc2fc91d10aae12048fc841502a644921c5ced7151a1fa41908a810c6a28bc4e1898313f21e1c5418043153a0abc41c891512ca3c3c54a877b0efa2ebc2fc8a8701c647446b680cf0aae4bac7ad84812272153c4ad91f908d602bc491838b027603ac0848a16953b2a040ee82b1042a21a4157c9091792194454e878e850f1e7c1908799150228bc4e1898313f22a3c5458011040e1ad41af8a65050e2ddc5444287873e18d43e58175231a2c9c4ac895b12be20ec4478db31246202c3289025034e359c7c5842d10fe220414388710fea481c22882af24f11e7e5178a830ed61fa49524799951628bc5418691151a3b5c952401180224b123cac3e71a7d12161d185b117990b2e2fd8fc280d719e4149867480270f9c7cc40118f0e4b9c5c1918f0f0e2fbc397806b0f2a4a5c19682cb24520e7c16680130a5e4b1c93380110f321f443a340138f0e1e5491482cd1706463c1cf929725be32d497a887d258e2564933801319850b2e3c3806b0f2a2e0c8c79297065a2fbc39792e1177238d4242926705961d6c62083a30f321d1c3be80e319e60f640778e648f331e1c3ca8b83231e1efc7158e610f250b2e3c3806b090a499c3ca92e11c6a077c5c1918f252e0cb496f8cb505961e641d1816f0f3e1df43a387bf1c563d367a68792a4cf4b7c701c5991b8b15342a48de5132e4a6c2ab4c41a52e38d402192df20321e1c03587951706463c1968bef0e5e4b8465a875b0a6a14dc62087470efa038c1ec91dd2086121c93e92c898831e1c3ca92e11c6a077c5c1918f25be4bb487b8e9f0dae226c4ee8a1b10123c4410942cb8f0e01ac3ca92e11c6a077c5c1918f252e0cb45f7872f25be32d4976879915fe1b8c3cf877d0e8e1efc7b78e2b0e1e1c3469c85f101a60b2c619479f81c6499c7014799a5be406471a878700d61e545f7872f1706463c9708cb518821b5c4ec8a1321ee1d1c3be80e30f3e33cc1c782d523ba22643cc8dc4890b4b4c94b406b9706463c94e9229073e4b6c5f792e125be32d462092ed0f0e4a5c19c856f25921fa4979847f090a265c3b392eb0ed63c2406780dd06221a342f185f90bee0c4c71a8747002e010c3c287bf00ea0a04981810d0ba24b3c2a6806500d60f9c0b480af04c201e4075530380c63de415d823d0a9a0aac2cc870119ad4bce02f852b09d6055a975c55708b62e6a96dd29d25be4a5c94792d2a53b2fec3f492eaa33b0d4c9474bef8daa4b7c01092eb233a2dda064c6b5177203225c1d2c5260648a43c392db247a4bcc3f592e125be32d462092ed0daa2f545c18e35253a40643ca81df059a1d9c94b928f0086003c4cb872f019e3e1c5f78897035a2fd44608de913b2284c69e85371c714c0e3c392db12ee48f2980c2cd035a) (q (ReplayFast.packedGroup 6 0xc9c515400f85322fd41ca800f15661fac47d8af1167a28a47218a571e1239aa59ec1ad16bd23ee14c800f1dbe2aca007cbc90f7a3e8436a800f0d5e374c00786af072a2fd472b8a28801f2f241ca87bd0f2616647d084d90daa351c5c88269053206544518bf5059e004435c88fb156a2b944ce87eb1e3e09946f682eb07da02bc5458551001e2e2247dcbc90f7a3e8400886b9072a1e4c26c8d47172209a414c8195182223ec4ca8ab1102e20043f58879105e2cf40d68bd514a92cf629d88a317ea0e541678a2905d63e64193833d150e3c2452a48fb97921ef439acfa10ac31dfc00844dd864e480c4cd44a580de03e2134cbf517920e5426e856111f609a425285ad0f7a2582252caf1094a469c544426989ba1fac134802117921aa4323856109ba1cd43de8b3d16bf2f5452b4b3d97ea30f44994735872a1e1c39a48fb8ac2137413487a317920e543c3853311f6191c39a48fb97920e547d086d500422fd456b86a50cca067c51483210fd63d822b0c4dd04d200842b088fb15ae1a945e348fb8ac213745fa8bd50acb28dc59e833d14a5158626e826900422fd470c8395059e0c841b0835716e60b9c59e819f01762d7c51e44dd84d20a643d18bc90f0e0b841b692210ac109a614c8bc9072a1e1c13490cd22ee2ac4557879711f60a644c489c909b909a614c87a317920e543c382690b3615943cb89610f7a14cc4ea89990a5e137447d426984d22fd41ca82cf1c760c841b0835716e6067c59e8d1f16bf1a943338b5f003e320a59ec395059e0b9c5b982e112662cf48d54e3b84d238663f68d889a3f386456b426985321e8c5fa8bc9072a0b3c1348e3b15a62b9455885650fda28e47de8ddb150e347c52a45658f0e166c2b24e3b84d20a6471d8aaf15ae1abc2528a85184a2f1c56a4e3b853223ee1ca8bc91db61ee42d282cf11f62ad470ccbf517aa29646ed8a3c91f72f241ca87970daa2fd43578665033e30f4514426997920e543c3826913422b644ed8ae71e6a4b443cb84dd8dae1b84371819511462fd41ca82cf1afe2df431b864d1b1a458c71d8ffa84d30a641ca82cf0c66230486684dd15a609a45ea8fd08acb4aec4b0426997ea24240d6869304d20baa26ecbf5072a0b842978bd52356294c7318a288533228c5e482cf0f7e2d441ee8fc10daa35e4863822d0aca191c00888fb0532137456c80210c66397c56944dd859e2f247e08b5111460f742b2864700221efc47d8bf5120a431c08a84d91bda10743d1819505c20db426e85771c3225f46d4860d100d38665e482cf1f8216645fa83950d6a34be3b6854d198f0c8469744dd97923f045a886d511460f746bc822d0aca191c0088299218e107426e864717ea0b3c170836d1ee23e6c91944dd8f7e0db435a87a320990a663df841d0f461e1c1b686a90e2a00b448586d30efe4ac403091f509ba0a643a580910fd246fc2e4859a91f72fd41ca82cf0a76319c3bf8bc9072a1e1c8c3456597923f0445183dd218e04545a884d90daa0b3c3df8ded032a2fd41ca87870aca2e145b982e7102e067c49386e50d72004470388fb0a7614fc01091531e6923ee5e48b51059e228c1ee87bf1bda3f0426c8195218e04545fa8565170a205c49386e516e635e4361885d031206cc103805711f616de5e48fc111460f74863811516a213643df82cf02ee230430685810b6d159619083370aca01dc52c4565864230520cacbc9032a287c6638a010aca289c70c83111cf6283a2b2ccc7140215945048195143e02245fa8bc90f7e2d447e086d50b324a6c4f8854d015e2fe460b89f8a5370f743df806900ce01940258089008e01241ca8905066e284c5b9819f1092381c69c88bb0bb1331e0ca8a1f17ea1fac6638b7317aa27c40d68bdf14254a5e5138311141d331e5ea89ed067a27c20cacbf5072a0b3c0ca80af198e0b9a904c87522c53e6e3198e5f8b0223020cac395179206542b28a090a9a16643cb8961002226ce3dd8779144d25d63558f3e924b397c3c941958aca28245fa8bc9072a0b3c0ca8a0d1c321eec7d087930daa16642a680af05d6067c90448f78b322fd447b419597920e543ef8195141d1f7e3e38b90832b15945048bf517920e54167819514020cec6348f4905cd06563ef856514122fd45e48395124a25d4057854d0a9e16648088961058e1eec5138baf0bf246f462c8557032a4b642964975a05e27b2492c6d50dea306c7d0901102fe1eec3a085f9144d1f7e2b28a0917ea2f241ca82cf0fbe1e5c2cc8cc71a591f7e36a82cf1182191c4d9806900ce01940258975008e01244518bf5072a331c5b9819f0316381c2ec8de9126e1b9449288710fbe1fd2663c34113d915962b29297143d15966638a0f0aca27b2663cf9b141a14bc5e4929b00d2019c032804b008e01241678311144e3f045008cc70bb223043198a130d5e2f1a663cbc925360c445138fc114022fd41ca82cf13da376c66389f09f372f2494d896117ea15dc70c87bd1f36283a94dcbf50b5a16945078a0d252e287c7cdcf9b017627b27cdc53b004201a403380650096011c0248395059e0b9c17583211f3632a40d68f0713e14a5e2b589ec9d5b193475644d589ae13543cb52818b562f3266eccdd0f1d49f63bd84230d6a366c3bd85bb15f60bbc58c927d084616645ea8abf1e024a04190835f148e) (ReplayFast.packedGroup 6 0xb246ae459b8e4a17f4391859b002d2386561857314711fe60088796819704bc0659119025e1f5c2018bee882327844d38b24881f2bac3e48ab0862b065445183d7080610342078d79218e005c118822f01e613cc59c8e1316461f244e441818bf24464206840f0ff241a418a87b481971b1435c812f0fae1dec5e4839506da17e488c818113ce1a8c355801111c21e5c2cc85a5168e032c3a890790c5a10ec20840cb825e44645a385f905322fd41ca82cf05c214a429589351ffe31641e78b7305ce02bc2a880ca968f04bc59ec15f175d279e09785f922321f5c3a68c45053a33a400b41818d8a228c097911907ae35e41178233218e1dec14c8195072a0b3c0c0893b923e228c4f089a715d62a445848deb01e603d46c68ebd0dba04220c0c12f223217e43eb87c90aa63164203818121a1238614c8bf515d629548e98ae48e571f5c36485fd215a185c30f854d198e401a364c7d70f6e453c8de8529058e10ec808862c8d8b0a6400c87790c0f2c3c3e48ab8803304bc3bd8299032a228c5fa8bc9072a0b3c00c8779161e004457489dd13462bfc30391d30f2e2dcc52e85a90b5606bc4098761259a1aac32ec5ff1de5006614c8bf5072a00640cf8a290ef2181e83a8b0e803304bc3eb8019080e101400b85fd030346f4294843b0c5d006609787d7030231648af87b70e4600642cdc6650fae05f487841818bf204be09781810ef22bd20c0c6c517ea0e541678299025e2bdc0c08a57067e0b9c5b981a118c6166c32e8af10c0e26644ea877b127606545e48deb0d921e5c36e876f118214dc71c80b714751b264cc89d5032a228c16785a90b56204c7038761126e2bca362c12f0302295c5fa829915ee0cfc5b981a118c61974578899913aa1dec2cd893b0f0e10bc0ca88bf11462f241ca82cf0daa1ba460d879713ce04342d48deb102636343b0837d21e624dc46083d723d21b2439585e30b21060614c812f15ee1974578899913aa1dec2cd893b0f0e10bc3dc819511462fd45e48395059e1ac4164818107ae101c20184051af2431c8f688e101e603d419484f31abe2dcc36a86e903121e5c4f38deb1d7906063c382990b3610bc164865d025e2bc43588bf515ee181c3bd893b0f72065448f88a317920e5416782e1167a0b9c36286d50dd21bcc3cb89e724c237ac1aa8a3b23da22345a387b70ea635840c04b4793322754380871d0e461c9457988e10212448c09d82331d791b166418b4715a9181e1ca819f167a28a2097c2990b361f1c0978c3c87a71ac479f412f9b361b141908bc9072a0a643bd859b1276167c3cb87c70f0e10bc3dc82e106da1b7436f86070d8e38642258445025e09e41e94e1986420b8416482c714be072c192819721f1181e14c877b0b3624ec3dc84f30e46384c1eb86069c270a644d389e1032a228c6bc90c7046203bc8304d9b8d8a2f241ca82990ef6166c49d859f0f2e1b5432e87c71b362c026ddc7230c0f181c3db4d9b8cca1ac468fce3314bd1b1614c859b0f8e1b1461ec779161d1b165e4839505321dec2cd893b0b3e1e5c5fa8b7304ca067c36a865d0f8e2c044d389e10f0e10bc3dc8195117e228c36e8c3d0a5e14d429b8add1906297c0d08d8d0fee43cc362858d046217a42f28b2299071ac4164866b1abe1d5423d8180987b2fd45b9819f072a0b3c5e482990ef6166c49d859f0f2e1b5432e87c71602381c5c4c93716112d7e35882c906aa08aa49dcaeb0f8e2b8a2cdc77b05322fd45e483950f0e0b3c3c985990b3635cc49d8d2d0ef60d0451c493b8ef60a645e483950f2635cc3c3859b172224ec59ec341147524ee1ca8bc9172226644ea87930b5614ec7d084d9032a228c5fa82cf16e60b9c1328817102621e441687611182062c562876f0ae63e623b7c8a31bd61b0c3b747618b0234240c490f28cbb1dec3238bc9053219745758ae30f8e2d7a32ec64717920e5432e859f1679197614c865d0ef62fd45e48909072a2bdc49d8797171206bc5148761194e1de44f34b8997920e5449d87970b5216ac4cc89d50ef6065448f82cf10261de44f38635118215fc68482330d9d24ee323893a8edf36341c0465d8c8e2e2214cc65d05322f241ca8b3d059e0e545fa876f187a1ee42cc854d198e1daa61ec65d05322e265e48b5f92763e82406c26520e63ab232ec65d001e2f241ca878708462034783918e901b108c3dc880c8edf19740078bc9072a2d7c2118aef15c23b6c3dc86b517e61dba5afc65d05322f241ca87870622166c59ec79712771de4008465d801e1dec211865d0d5a366c007877b08461974356927d17ea0e541678d2e8cbb0a64007877b160a49f45fa8909072a0b3c58680210c66152432e8d2e85332fd45e486af0ece1db43dc83211d563e82134cb3f03be3a12007c00f053209a449d8425156924ee007829904d21fa45fa8f07149e24cc19e83251c2509a600782691dae06544518bf5072a0b3c1708ea317aa23ec5b982e7033e02bc74a8b3d126610945728b8913b224ec5af8d14971337a46f58afd10922c1a5afcbf51d462f5447d82e7012e0444057819f170a2f2471c84c90b521e5c36a8dbb1d463a646f94b3d97ea0e5416788fb05ce2dcc5c2819511462f245258a2b137a296c52a8d1507da02c46f48d7904ae06246c687f50b5221643cb86e1036523ee1708b691496)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc840ca88a317922424170836d0592290c05d80b715ba062c11485291abe1d4c36a83150e3231843cb865707ae2c3c46084d51af2431c117825b8b0236a2114c2c92586112c0be8017032700ac114418b92121a343558b090c6632da01fc3410f76291a01ecbf5059e0e541758025145206544518bc91f421e4c26c811f0316191c0c9803d10023c7c422882f007e0d0446086c306f60e040a28097080e03e201fc19517920e543c98fa109b22fd416782eb004a062c323811f007a3c7c0c980030532228c58b803f152223041f6825a807f0b3c14c8193032a2f241ca87931f4213645fa82eb004a062c323811f007a3c7c5c4866d14520c8401f8abb14860cf452f8fbf1ef900fe0018299162e06545e483950f263e8426c8bf5059e0bac012818b0c8e047c01e8f1f032628a419083dd066e454c52f803f16110d2e5e48fa10532228c16788c10012096e3618d78807b2fd4167839505d62f243c9854317ea0b3c1ca82eb11462f247d0825b0702025c0768ded028a1b7c0c58793023e1b540578a2905c20d2c19f8c730682357405f8829107e03e42bb8b9122aa28dc358836d0cca198c0dd8479015a00f451d8a4114661c6c3f7925086972fd4167839505d6228c5e48fa104b60e0404b8ded0f26047c514800305322c5c56e83ed07ba129405f882b113e00241a544a597923e8436a818b05321b7c58782cf114637b40018b1707ba2aec1f68a9107de2fd41ca82eb04b60e0404b80ed028a064c0578a290642065419e802b14be2d7c35891bf0376198c1148b0908f2230431f863d082202b4279803d002d064e5fa82cf072a0bac5e48793023e16647d080af14520a640ca88a30a7e026c252825b1bda0e040a2858101f2210c4168192894b026c29f811f0b3213640578025100220bc0c9c0bf068239220c5cbf5059e0e541758bc90f26047c0128a29031614fc04d819301d202fa0c9cbc9072a1e4c7d084d90006065445182cf105220bc41f88011822096c6f68b0507020fc42c080f883172fd4167839505d62f243c9811f1f4213640128a2905320654460818b068202c44f08b011cba3e5a0c5c2cf11822f247d080110d722fd41ca82eb0f26047c26c80251452000c14c819511460b840c58b0113b22c1478f833f0b2a096c6f68d5d237e0e0457e80970c7e18f43fe87ff108a20bc43c8193080f3b6c05f418b97920e543c9811f1f421364012819511460b3c6088b7d1002205c422882f10f23e648b185a5179223641ca87931f42228c167853f016a230407c81450315064e1f783f1032649aa0c5cd79218e12940c940cb97920e543c985ab1f4213640ca88a3059e1d84065417b9d5e35e2065c80d118100660ca8bc9072a3e843c985ab098e235a001c12f0ef606545fa8bc9072a0b3c0658fa10f261b5426c817b00321ae436f80110316101c5c28b7305ce34ec46b805712521474001853913a63b6c4e74539859e131c569853f016a14e446040038dbe1364001928d098e14fc569451d825e2f240658fa10daa05ec00c86b90022062c1b884078fae0b84190833f1aba0b2435891bd0e9a1c9400b84071df1131e26c819511460e5416784c70ec223020c5cbc901963e8436a817b072a1e4c2cc812f0ef60a645fa82cf235e34b4190818b09c72a441938a428317100c18b8bf50e560b2c831417b8532138c0bd818b17920e5406587930ef60a640bd88f7235d062e19c8a4282f7138c0bd8bc9072a032c3c98fa109b204bc3eb819511462fd4167833b18e623045c282e71a761b4478e818b10263c7c35c89370c821b0c008837b07020f5c1ec80970ff6276c4e1871d0d462a72271c17b17920e5406587931f4213643bd8195059e26244e48ab11182131c3bc8ab8898f190c36f876e82f72f241ca80cb0f26166409787d70ef6228c167817b156216041be85f9175e0f5c7c1862b223214a40a991d482f72f241ca80cb0f263e8426c812f0c1a1dec14c819511462fd4167817b235e0cec6398b8505ce34ec132853f1b52204c4e7876082f72f241ca80cb0f26166409787d70bf22ebc3158153200a1532065c12f17920e5406586d50f2e16640bd840f8fae18b43988f82862b111484f926082f72f241ca80cb0daa1e5c2cc812f0ef60a643c391af0bf21f248bb8c5902f61c8c69f8f0482f71dec5e4839501961b543cb8299235e1f24097817b11462fd488c877907ae0c548638581150e2b4c7d38cd482f72f241ca80cb0daa1e5c2cc812f0ef61e1c167817b0d8a1f2446085f9223218b43bc9177081e31642038f35126a147484a84e3098d103e31d86331e5a1ba456b85a515c90c5645183d7218e04543bd82990806103c4c486070b520c52362c2cf053204bc5e483950daa1e5c0bd85990ef646bc316c7d70bf244645d78f830aae15240af85290e7e472c296417b8b321f5c38b871d0e461c9439885fd002e18b40bd8c1b2599032e0978299059e0b8436280cb0e3a279c58489370ef62bac39187250bfa1c7429792fb15b9279e0658723025e279c17f8bae93cf1f2406586c50d72279c2a9812f0e4a17f4391871d0e021dec48f8bf517920e5417092fb19aa0d048178b73142e02ec0cf859b00222dd42bf879693cf032c3918725002e1c7436286b9025e1f5c5fa83950f0e0b3c1708937259a419c0be859b033e28a4190833f0896) (ReplayFast.packedGroup 6 0x2a5201fc887056900662e88b608007000c00c8a470532000c00c9169162d00be1a08a46803300bc01f8bc9072a0a6400180191e461e4c5fa82e120a635ec0bb806d034100be01f8bc9072a0a6400180191e461e4c5fa8207005e34ec01ec341067628ca017cbc90532000c00c8f231f420e543c984d9007a0994013819511460b3c400880d108a230403783f107ba2724065802f000e49b2037cbc9072a1e4c01e88a31af2431c0c48581005d00fe5e48299000600647918fa1072a1e4c26c803d04ca009c0ca88a3059e278455d83dd1af2431c0c48115102e2004407892711f200fc46085811bf200bc10385b6807f099432686c30dc900be01e8bc91f4209941ca879309b20654013881710f2204c42d8801108a228c16781b318fe458c05180f900de05140bd401985322f241ca8787003242bc0178177040e00fc05d8b9113aa032a05dca390ae22b8a01fc01905321e1c857817717923e8436a803d033e499c3328bc905321e1c00c90af0e6900be5e482990f0e00648578fa1072a1e4c26c803d004e067c0018195059e290c6b98af70aee00bc6a3803f14be203416488c10176062c54840bb807a009c5e48fa1072a1e4c26c8265032a2004422829911460b841b68d15014603e40a191ff09b900fe1708207228d006614c803f0352290c00c8299072a2f2401e819f035a2c045fa82cf1bb60cf417380af111a34f40ca80bb04522bac2d489f30f2d08a656e85bb1c9102ee56e81ad16022784013819f1c7202ec74a8aea817737a46f58b09144a2c3a00cc2990352290c01f801914be08a45488327017508a63f78355045102ee5e48395059e065414c803d003200fc0d48bf5148634f444682e701762b744518a911a2a0fb46bc818904ae449452f82c913c21fbc0cf86d51e7e00ac1128e0d0276096c37086651601096e01388011026203442287fb118214d407c41a9807e00643068bf517920e543dd879300da06a40d0cd3b034106a63f782e1064245541148d5c83430b3c0ca803d004e2f241ca87931f42136440688c104ca18345fa82e70a7e36a40658371139d01b601e8bc90f763e8413283950f261364013819511462fd416791d3191a0cfc86382e71a763c7c1a5853f04b500fe306803d004e06545fa8bc9072a0b3c346803f0f763e843c984d904ca01b48e98c8d067e34ec5b88f1f17d23a82036c7bb053201b44dc8a2b0196499c51c40cb807a2f247d08265072a1e4c26c8027032a032c62b406d807a2f243dd8fa104ca0e543c984d9004e06545fa82cf068215ac69e84071b52204c03680ca807f1a3400c803d004e0a640ca88a3179224241ca82cf13c2290c0178aeb007e297c35886ab16022b3458481af034e37a431988c1115e34246c688751026458c2d58c86807f0a6401e802f15d61a340ca8bf517920e5416781ad067a2c0469e888d0d460c545668b0909aa16a4021879709a6134401f848b0bde1c3428388c9094100fe14c803d005e2fd41678395035a2c045e48aeb032a0cf469e888d062a16a43cb86d5033e1b74587866908ba06a401389e103421a8c5848de90ff621d4451916301e61fdc56680430d1a1fbc6f18de7082235e414082830e1e08b400b82150da605f44338737172a3eb43d940198c1a00f414c8bc9072a13cc01f801905d61e5c2528aeb005f00bc93391a51601129614c89e1007a009c0ca88a3072a0b3c2d585a9094a0df487982571b3912962d485ab0532278401e8195059e160407a831514be1ac43558b01161206bc3f9431593c2009c0d68e3916021a8c6f48b0885d71fbc294803f0c1a0064252829914862784279808117ea0e5416786d50f120bac57584c701de0c5436e86e1161e2c0438d86b112e6297c19e8ddb05ce2b740579056898f00f40138195117e228c1ca82cf06fa43cc3d383f107de0624944858a862b00f413286d50532278401381950629129614c89e109e6020401e8027032a2f241ca8fa10f261b5426c826505d62bac2d583159b3a384c5878f1f0e3606b43a882c914bd006634684f3007a009c14c819517920e543dd8fa10f26136413282eb062a14ec20389b9147200642d58f1f102606b40654407807a2f243dd8fa104ca0e543c984d90d1a009c14c819517ea0b3c1a08d3d16e236a44a488f512320fc40048d9d07de203446f89bd0d56176218ac03d17921eec7d08265072a1e4c26c8027032a2fd43c382cf230e0d042b58d3d16e2273c5698d9d11e90bae0178560807f14a43f78bc9072a00fc3dd8fa10f261b542cc874b01db146c313403f807a067c14c8bf5072a0b3c52180ed15ba02ec6ed82e714be0c84164803e81db0a64521852901021fbc01e819f032a228c5fa8bc9072a0b3c1758a911a2a0fb419380ed1af2062412b85f7062a2c044998a5f059230dc3aa87530daa1c648b08797161e16642cb893a85d7067c1758a5f035a2c042fb83158a521fbc18a8d5f0cd60b1c23d9011239a018a175c2c903170d5401fc02b045500f6001829917ea0e543c382cf14520bac190803d0f723c8c85d803f0316290c19380bb067a2a4456e8a5f05921ac41148d5f1ac214a418ac6f5183640448e6418b80060a641ca8bf5145200f401f84e30532000c1ca8bf5145200f401f8b011a3e000c14c82cf072a2fd451482eb015e00f401f87872176183479187b9004a)) (q (ReplayFast.packedGroup 6 0xf8c0bd41678fa227a403b89d90f7200dc01c89bf0fd61fa44e489d503421c0c4ee8167180e1a444e5416785de27a43368037006a246c48c889d12d21e044e28e5902063fbc2f189d31386059c60e41a18c6600dc01c867d123225a465c87ab01c6179c12d4077845201dc0d087b905de1fac3d1803700721abc5bb800501c609ec5f6878113b909ee3578b7713aa26fc4e489e5122a2f2467a859f04b71e0c4e9407780ee0bbc4f2407780ee08a63e889e880ef01dc106c7e913a901de4dc820d0eca01da106c037006a00e43b68c1d06420d744e189c907c60c2c44d8899123222e45f6884b13ba074e3c080e28343068489389be83430bbc4f287d113d219b40d089cf0042274c2d281d30fd627220e9c2ef13ca00d450c8d691385068617789e50d6600d43b68d691ab20c844e190ef13920b3450c8897073e16645fa8d2e832f26f437e833d1371065616b920c82872c2c79a8f3281170bbc57540479846142c3a9400f8286287c175800f13e2050c50f819706be27d41ac89f9059a27b419081951402022c1cf8047117222dc4478bc905ce319c05789251411065e0a18a1f001e30544f84195801e27c40a18bd5143d022e0a18a1f05d6050c50f800f13e20d2c045417b86462faa045cbd5140102263f784490ea605f403c40878de22e940a840798a52005a034c5cd087d019e0e382f680cb07c44fb90fa80971ac460740498d2e1d8a007c27b001e0baa023c39f216d003e03c8a0101120194033804900d2011c025800f0bb230c44fc81df13ea0b3419287eb0116021c5028699042a219c4898b2f0612033c2ad8767090e1abc6038ca8811301e45008a051ca205ea03cc079068627b203cc19513ea0d2c007820700f242dc6a68387071e0f5c4fe808913f20f8c0e94089991e35d45b38bdd032e08048da9141053e0e143c18127003901e60ca89f506960194033804900d2011c025800f0bb2022c04388b9116a21ac5ca80790d1a1a4c5098cef144e022460e819f13f2077c106408980ca019c0248069008e012c00785d9109234e460e8c3f13f101e6435807913ea0194033804900d2011c025800f0bb2022c04380891c3a08540cf81d503be27e41a98b7905f6033c05780eb13d906561a5806500ce012403480470096003c2ec820705c20cdc1cf90b7117221ac0ca8ca90d26408a0cac19514360e7c19b834b216e22e4435806500ce012403480470096003c2ec8849033e387434c8a04832b0e7c19b834b216e22e4435806500ce012403480470096003c2ec83150daa4b2c3578a050d32374c70e418b8fd63622007c3e114460124025806500ce01a4023800f19520f7c50f869d04b6067c0c5819513ea0cfc1b88dce832b0f845118049009601940338069008e003c65483df143e1a740c58d390c6a096c0cf82290f72065450083c10342387443489090ca61b5472387a1141e173c04742298092012c032806700d2011c654869d04510f86024804b00ca019c0348047001e32a41ef8a1f0d3a096c0cf818b1a723d44488886f034238721efc18b0092012c032806700d2011c0078d3905de288c9658bbf05de288c3dc87eb01b2280418a89f4801f050c50f86a516ee050c50f83e104b6067c5fb801513ea003c1ef43e1802a27d419083371ec21fac50043df941e2fdc5138cc50116021c10681d519921c0400a89f505de288c4db8a01073e42dc45b88b517922e546ab8fc0801f283c51382ef144621a45e4800f13fa1e0c4db8a0d1402167c7e04229834208a212dc25b04f50dc64348777009201a40258067008e019469c8635121219542318bf513fa0b3c2a082e9169e282212dc25b05d70bbc511425b8316096c4fa804900d2012c033804700ca34e41758315136e280218ac39f066e0c541a5c7cb0f7e4a5a18acee9216d0bae034806700ca012c02386d525961a94332425b8286287c12d82ef0d523b5c5c08a23141e1f2c500425b8286287c177825a832b1f240ca8a22839f17fc2fc8c5925dd06563e18771144d062e3b98a23031606540e780d904f7050c50f422984521d8a12dc0d91445073e51181cf14021f243e58a1f1dae283a0e7c7b9177a26cc50f4195839e06545128a1283a71df4513419593ea1dcc51181d303aa096c43481950f0227f212dc1ad0116021c106833d13d9074e0c5802c839f062c10388fd04b6073c0e9819700c209ec38a92b10d0d099637482571cf1096e10388fd031639e40c5866104af1c543bf86d309be40244854229971638720d4c1d5005906861a489ec8317050c3548a1e82f7283c2b789ec828728142b989ec822b000c19f8d8e819703142a640bb82fa189438d90d281470d6c5e8406f80de16ac2d4881680df1e4c3c783a30dc2205a036c06d1e0e108a036c06d08461ad45f9876c80db01bc57d842317aa2afc523817522ae29f4051927d0a9a02bc0368cfe8147108c5238c17152a0b341778b1917aa2afc1cf833915f605d40658b1322ae081c4d789e9144e2bbc68880bb0146463c7a68c13016e25744af83df07c2202c2168c7b0a9e0ad422c846310fe220440d8b390a421b7426d40cb88462f548ab8abf05de2c6457d877f1a22291c037817514fa0ce460b839f1e9a1e045e040bb815e028e1778d1108462f548ab8abf163201bc53e8c171a962a52037cbb9084501b62118c1717f2) (q (ReplayFast.packedGroup 6 0x2654071828715ce0bbc576808b06222b8c4f08a550a1228e24cac08b06da2762284c5091f950a1e1778aed01160c4457186a91fd203643e58ab081170a1c071806d13c229544ed8ae50ebe26540458aed13aa2ac48ef89e714de06b416783371001279e4f38ae313c227545618ab1050e038c52a89db15ca3b5c573863313da2b4c8228a8723ba371424385cd1c6927b651c85691585275620e875f01162bb414380e313ce2b8c03689e114aa276c5728ed71ca23a8c5738a6f150e0e54280c633035a0b3419282e511de4bdc5fa86e30a011cbe86985290a56445c00b42878f02279c571872f14de0a1c7288ab0850f1cbc5378ae913aa2bb44f38ae300da1efc1438ed715cd1cbe4ea89db0e5e2ba4576806d13c2295457289e901e224344ad89ed16a22ac24f6c9db15ca275457689e114aa279c57189e901e2241c489806d1dae2b9c66d89eb150e07541ab903493d3278452a89db15ca1a7c56149e79db228e24f2c7bd21910a1e4f08a5513b62b9438182871ede2a1a4f0ca391db23c1c57149dda01e1eb24edcbdf0fd2276a00ac6af002a381c47e82650f0a27740fd8c45124e46ec77e49dd802a381c47e81cb04f2277420592e493bb1abc49349db94723b6457149d98f4633f24eac75f0115274e26f886303c909963518264939f0cc459f467f9c4e1b4c33f8eea8df7017c23d86fb1f5e15424e5cba51b4d272683b8150938b145c80a4205810201fc240801f0409270e00b84091bae270c0618133048a0e124e1ce610f522e7424041638ab22de45ee855b02c63f7a4dfc0cd1dd926f694a8996920713ac74b8df28b8b11e42e248d3871e240a305c60b11a5209e26e882687ef01841fb44138372104a3f0c76725261db43f0836293731254714471784661982335c49308c113d623d866a8997313426584f50ade128438b403f80e600fa4d9cac50d322bca4d1c7670fd233bc1cd427380ba49c41398b60933f20b4252499395be430a206c40d207d262e1a8908e9277031c8f28062926b156c0678db0924f31148b08fe5002d1bce5358fa1153119ae379866a924b26bc4d08703134523de0dc80a291eb048429f48f380221e3a46fcb17160a2e4c58648db962a31fc58048d7862a21ea464d1a11c3d22c636f86dd091522362c8858d0c0e168425242f18a0e137a115c2f505e208aa435cd3515b1180e4898b2f0c051fce479895912ce162c2c4899b0fe52186271848a909713742454195a2763dda037cb1b0f7e43d2019c0330329003e007806e8823003c2084849801e3c7a422c033001e40f241ac00f133d20a6019800f132516fe019800f0b7d207e00780331c99206e019930088b3003c0198458902f003c0199206902b003c019925e8a0300cc28048138066003c458480f801e00cc59d480d801e00cc7f348038066003c78d4801801e00cc6aa44cd8066003c2664467801e00cc23347ff801e2c7a322c033001e19123fec033001e2cd233bc00f006619da3fdc00f006631e2251c033001e128a3fbc033001e262a3fac033001e43b23f9c00f18e90b8e007803305c519ee007867a821f00cc007810e8f4f003c8ae476f801e235a3b2c033197d1b9e00786e68ec3003c01991368e6b00cc00791828e5700cc00790ea8b27003c01985928753003c1d447298066443238bc033001e236a37ec00f0066388a368c00f18ed1b16007803318c91a1e0078033212d1986019800f1b190986007803304c119360198e5c8c7b00cc0078ec28c5b00cc0078fd88c0f00cc68445d980663c9a2dbc033001e3c422cac033001e2182298c0330a6115860198e308247003c01981228a8700cc0078de28a83003c0198d9c8a7f003c6d445398066003c41a452180661ffa006c0330019147601987fc8a3700cc3fb450b8066003c6e5450780661fea271c0330fe91386019800f1645137e019800f103d137600780331035136e019800f10051356019800f102901ce019800f00e5134e0078800898f003c40b4057801e015a252c00f102512860078b388917003c407445d801e379a211c00f1681101e3578c1b25450f860198f4687bf48ec6f88a5887831b4c27092b0877f1c9488c43718ea241e4048435f8a924bcc23f435d95122a043e5834b85de2a4a18ad15b154d0bae55b8ab5149e255455c427ba2a22c32106cb17154e2c245808a910c6635f20cbcdbd22810606007803311460b54594899b07da36c4752814b0a0a20d4039809f013a21e44608d150706096471e417b8bee490a03bc0c320ad00ce4e5803300ee27820b3ca0b136100e65d78729030100de16486ab247100d61ae818a806700cc4ed8bbf041a26e42b789ca8067059c01c8dff02ce00e4019863317be2762019c8df123621bc13d8033032e00cc46f891b113a059c01c8bf106420d64877403382ce00e44df8c9702ce26fc46f891b007226f40198bfb138500ce0b389b9113a21bc01b8033006a0cc4184830b04260b540cf80e319ee27241f1817a84f7059c01c8bde84b736ec5c191188453173c83b8e9280cf0d6c03386b1038e0efc5b041a19d6a19e20bdc77d13d100e601c816793c2272c03bc573137100e60b387d100ee27643dc82ef0fd61fa44ea89c913ca27a401b8033007205ec603891b10de227484e8f9f137a305c4e1417b806a1a3434989bd0eda0d644dc89c302ea) (ReplayFast.packedGroup 6 0xc4403682e1027e03ac3d287031b0e2ae43c08bc4827f1fa47848aad149e364c021876b0642109455a81ad0c660c4403680110dc61e04071829907de0fc44348915042e42a439440eb8fd23c245568a4f1b26010c3b58321084a2ad40d6863306020c440368989186a241c487891112262d5441e886f174e42a4705867513fe085c4998efb090e122440980e31a66052409f8781011603ac55c80b116b6448c27184a704aa122a070c31100da11b455b80e115020dcc5278325084a2ad480c8501074a206c3c588950f4a27c2236c7e901c20c44036846d084a1efc170928f25e63a5c3c0855701c6178c14c8d9888db3c1c236831100da10940088b5112a62e544ac8ca110761efc80c8595186a3c3c52e45959e1e2bfa236c31100da10940088b5112b22bf41b98a5b2032371a1b9c2e10fd23c245e1416982d20f9c45d4337873e1efc4ac89671f821e440a185ab11610c8e42a84a281c3109407041d387c6200a070cf07016a0c4456b802115a603842d485ab00da2b64557839f0f7e26441708a532356312419b8f4b1e5e2b04269848b105e050c4b3888f0b2a3eca0a1d00d131e1372070c31100da02d456c802115a62abc1cf87bf13220b847e0895912a620ec6508b95201a263c0a187e915821a440708f0914a646ac19b8c131dea19da070c31100da3f044af880b12b222643df80b513222a1439a8a191a960f8c19180e119a9050e05a842515ad048e1f18a84816b074c29d80b5136e008205ad1851ca2399404585a50a5e46140a18a010022048c3dc853b06e62f5c3548f41141a283c86c82cd10f6241c472888b19da271c05a437397aa32d4045853b1dc20dcc1668ea321b10dce297853b10f6241c5d68c3519d9050e5008143230a39440e9d18502460c4403687bf1bb1050e732814306e614ec7708bad0a760084045852f0c6611b451a8a51067a06b40e98bdb195d11b6319853b0042022c297846d0ad228ac0d68b87120e21ec0e9c2cf03a50dce76b918482874614188806d02461efc0a183611bb1050e09187b917e1025604a830682474614212812312ee050a0ffc06103fd050e1b98123230a1fa464b8ed720320c440368bfb11b214a400b813b028620ec38887690f0232d487b8b371ebd1da68c2831100da14ec0918ed70042022c3f48bfb11b20dcc29480170276050c3889003179222643b58321192e038c5e08c1910ee1da2388c1431132048c8c28ed70a76008404585a50fd2325c3c380110f0230643888965179215a48d94711a30a0c445e0806d17ce344c0718123230a1fa464b8ed7062201b4388870f05120a3c52d8ab711a62a32388c0110d72050c8c281230fd2325c76b84db12621c4444c853b0042022c29780e31832473c319856910fa0b545174143a30a3b5c188853b0042022c2d2878700da25644b390031db623cc133878101c62f040a191131a260e3c1cc8be70dc21c3c4c4884a91b30dcc8c287e9103e17ec6a4481f802e17dc7f94373824625dc03f80830246461476b87e917f60dcc2f18557143a15621b9d185062201b41b9921f0f0226ea1b9c53b0042022c2d2852f12ca2f2445f88f30b161e041b980e2816b06b44fe853b146a381434f8e010a8a2db477a86e30dc218e405a41238a7628045d68e6513ee022c2d2852f024646143f48f09140223644ac88e9111e33b40d6881f146a2ecc7518dd8903f27f434f8569103e364a46cc08b0b4a23cc4b081d2824728145ea812310af2da447d8a48824727dc0458a010a7646140918959141214bc29d887d21b20b347324123940228148c28bd513ee022c297831100da400c76d8267141a3b5c732853b11b2283c86c82cd10fa21ec42b875d12ce241c48c889d029633b480c8ee1171a048c6564a0f8a762eb2506d1850a762804504ced71dc218cc5d64a0597864612500c4252309271e0d689c693fb00a40128544926f28ac84d8a4e90cf0b544348867126e2cbc8f143e18cc20f824fcc7ab0f0240024fbc53b1c7e00824fac5e7172a22f43d782951f46162c0a2881293d3025c08880f681f303e442084e086e725945e4879312ce0db41b98f331cfa444a4d1c4f70c2921463c088f2904f2acc7808e58883f0bbc0ca422f895e129c11788608737403414a84e0853f21440bc4195a1be107c851829f1b8a27cc4d186b5053e2b3c4f4841f214637144f9839b0b9a38d424390e116162c0c3488a930c66291458c8a610662077c41382d515521e048058b1b1236065444e85e319120c2a4f9c9031c55209e20f8a9321462c2c0ef8a4506622b3c6e2829f160618cc4f48b19157a0e6c74f85cd113638d448c84872015107e6288af90fd23c24530829f1606428c6248acf1d462af4822910b14f627a458c8b0b148a4a3c23192f3170e3a5c48389110aae2e544378ba70bc63ec44828aa90f022c4458d8d27083e1eca27bc4f7104d214626a885093e318cc6008cac93db1e04554429f8d5e42320cdc29f033527a618890e493cf0d5c0c549e190e6138205ac0b5017a21824edcf5b210a25642c2887c83cf14840f3404785921aac023868293b3124468d49d5955a1f0c568433f867e06b45d18378850f131c443408b850e29bc4f08a5514720cf41778aed011627a43d189db15ca1de467e8ae9132b24cc5cc80f0850f25dc04587d115620a1c5fd8a86850f)))) (q (q (ReplayFast.packedGroup 6 0x2ddc6dc40c3806a432a05fc035017e02a40558836817f02fc3c18159231605742ac405b8f06022a01ac9b7002a00d435480c300b500d676b8035019103ee2f3905b1b5903263bb81950efa45ea061c2ef0efa3b5c71f86ad0ece005406485db188a1e0c7958947002e11e493180c303de06ec840908a8187030c07d412b81b23b5c898412791063a3202cc46709c100563c1877d083e00541ab91b900b102fe093812b0a99016600a818b06021e043cc4015817e1e1c500806d221e0054045818b0f02305c15885e7011601b43c3910f0022416c4b287ab23e60f54520856f00b10f56045859f0f0e01b488789fb12a62e54693830f947e15bc56442b1996a00445788af515e6295c06dc693082902fe3c08a01002a022c35780bf1c5e2bd4579863b00da28ec5628ab313321e1c8878c1d182e2e7c5388a57073e0ac44d98169066e223c65090251c16225205fc06d0116167c35787871402443c00a8c1d017e25945e480db1986052206dca2d0ade29aa05fc6af183a01b404585e70b3e1e1c500910f002a02fc4fc40158f0e0f540c586a50f02176c3539231061e249c3358efd002a07ec37a8ed101b61c421eac9e70f0228047ba878707a91456695879114e20e7c55943d58d520c3c1ea91610e3e3bf43408514861f1aa43b6840b08120c3c4dc801687ab1aa46df89270d0a07ec06d8a0508fe01841ea4a05831615244a383f707ab0f543884a019dae109475180e1140241145394a019e0e191c3c0818b1dae32d475180e1002201b48228a6914ea29dc62487bf0829062e3c0877d05de06540c5841d1b5627de05a87e91dae2fec0708a6c83170bbc0ca89f700da02d456d8783155e3a8c1ab903524fe0754915818b0d1a338456c49f780da02d43df85331d462aba4f8c0b5083d271e16780f310fa479a4b0c025004e0bb2498c0e3154d23ee0368b1691db12bc253886086770cec7534841858a09fa3e6c31b1f123bb2307c4a11e9d1086103869706d63d944f54095813202520c0c3dd0bb2108442084a104aa365a003cbe705aa0604003853888db0f743e6846d0c1e3962472c00d10a52386169850691b317b481c87aa888706b45ab4183869e2ec422180dd030522ce459860891a73a9436248958c8a19d242fc0111eb5200e730854c8117022c4708aea8c3b1d3430e874e8e672f8c3b146f7873e200c166885e8bab1cc439987ef0dee2cb45d285d51c1d012e164804a910b36c475c80d10845204e1668ea4829b1a5c7d4863b0f76308466d8ef71a4e0534409487781560c7a1fdc3fb244910163f785290a56005c76e8c59080a0b048b5483d85920d6c222482b8dc212823c5d2e9239910c68a685cd034a1fbc21f86270f1610c47c8881b97b2032a402c2f50a991e2e8a682c9088a4b0c8ec850c8ed318cc610880e828f3e1416b830481f30e2416788b9116e223c45182e706f644041478147012e044407c413d87120b3c19d896712ca25b44478be91146202c63982e70ec60dec880842912f6109c1058117050604f4442463f8c7e141a39acae50ef62c12388cec707091a9e28884c48cef0ffc224466786b64082113c1bb0d4e089a1aec7150e9d0d2e16491f522990bce164844517563cfc0aa9160828305043b48a9482830d2c39a867705e6380c0a042f38e6a0bcc33b81dd93e637120a0d2a90e6a2a3417987870fd22a0c33b876b0642077454587a30e22292c3498633145e260c540835d1e5e1e0453f8bc11fba407c6b6886d1e9a1c344ac895f028220ec40588af0fe90bce35787110ece1db417987eb06c50bce33b873505e6371478b8667100a36d2333c677150628bc80892a485e71db4947854f05e6199a3b4ca8306224a9a39ac9b706ba1c4417786a91526036402d47118e223c1c54447119f1a28ba1aeca8106ba107c18887bf152919de54280b50695184e8098adc8b2b1e443cb8f230ef646ba28fd12f24e9132e5bd8606858714a429587ef09623b745d5815502fe2ffc161449b868a1a5c0ef876316623d8a236c96d1016184a1f7c46d083d0e6e97c902686e70b344764299974e2dca0d2c34f0a5614a4961928481ef25045978b9512863ee40eb8180817f052403680e10f0e3c043d582e101d600140718b9f01161e04717806d1f82257c405895d1202256441d87ab0e021ebc1f38295073e02d4492837309ba21fc05f805100a604340b98f8b0c2a10b428f84f709360ab407b86af20e103de8f98011196a06b432b40bf873620ac4208fc112ba24044a988bd12b2223c3d783e7052a0e7c14c800705a203dc17382e50b1a02fc0d284ca86e73e8c3848b0685333f044a988bd0f5e0f9c14a839f0736137c42086070b1627a450182d301ed03ae03680e10f0e3c040a4839f016a305c14c83730bc615646e280cf0b3228640758bba86e702d40708149073e01b43c38f0105320dcc4b28bc91c063f021b9c0e1029201b43c38f0118664aa214cc021146e2a1493f8fa482932ab40708ab3027f15bc51940eb80da1e0c2e440e181c20c44036846d156e262421287e91e122ad46c98a4f155a40640d6804301d604fc55c82eb0e06241c5ca89131d021eca09fc7e90ed60c840d68633062201b43bf87810116038c14c82cf126621a448a888b042642a44ff88a110f6076428590c681d71fa43b583211e12293c2128ab5035a) (q (ReplayFast.packedGroup 6 0x122c231860b0caa13cc75784dd01e60dfa0a7cab515e2296451e924d21cd052600a80e300b20ac40088cb5055e2ad452c8a3d21d22bfa09bc12b0ed61f4402c80db81b60502095c0fb00b20d4c0a080c301b503ee02c92ad01c2016400a80e301f64b743b540fb86c6005407182ef032a0524070901900b2467423180fb12a20c3c18082ef032a00545e2805901c644e42d188070ef242f207dcaf314ae168c57840e185de065402c80150f72455c91a876b018605041a98779002232d407081490f9648dc56240e194d21f2c5384059802a038c188841f016a03ec3dc8059155e3b5c2128f0701c22adc55a8a4f155a1dac534863306420d4c0a08bc105aa2cfc44d8dc51232173480584871c6903ee783841f016a03ec557812b14da3b5c1f7412b81f6107c05a8a53155e28dc1a1801501c60e3c188806d07ba2644095842513ee008456c8ad70282022c8ed8f6f03be3cbc44c870d1c8222e44b386e1201a1fd207dc7e90ed60c8409b904501f6050209bc7e90ed60c8420f8ed701c20c44036801501c629a40a791fd026e40020a7c41f0fd210943b58321002204de00a80e3083e0c440368ed716ee10943f48f0701c21a343b580fb02821dfc8ce8bfb01164bcc74b8a2d14ea47845398bc5149225fc5358a690aae3cbc1ee85e30f5e3f7403a896d0b52202c7a987f481f72ddc3468f07084a3b5c00a80e3083e0c44036830105aa0fb47128dc5179216642e68e35090e3ccc00a80e305aa1e1c43691132366293c31981df17c2273a06dc3012132455c03682ef002a038c16a83ed1c4a2f241808dc50b3246cc94f82ef032a005443680e28187030c00a80e30ef6022c188830105de1f447d58cef032a1dac0ee86b5064224dc52b40c38ef2030c2f185590aae033c24381df040e005407182d50fa23eac6598cb520320682061c779083e030c00a80e3060237142cc80db19e60e3c44b8fab17921fe206dc31106022acc7d581dc8187077c00a80e301b60cc428480c30d3203ea06dc30101b63eac0ee8a3281b70054071877b011633cc3e5889720b63eac00840c383be1dec045801501c60cc428480c301f6010c06d8ab9193e29dc9478003132e225c84140fb802a038c16a8aad193e4a3c53589970006440a06dc0db060237140ef82070ef6022c00a80e301f61c147d584dd09be27cc43f8989156a392c43488671212181c0d182ea81f70c443c3877b060237141fb81df040e005407182d5218a246c437889d042a0c2459f82ad019e0f5c2ac90cb0c12007c101824f0e4a0aaa06dc01501c60b54140870707d21824638826881870b540b580d307d603cc1848899029d02fe0218e4a80df066413640598622107c3df806c806b278411a4015806a1e0400a8141017e030c177877d032a01b4008806f01f6016455a91f321b60f8c3468c3b16ee1e0c4a7405981f604dc0378781017e0bbc0ca80110efa01b40618035002a05040ac8ab700b21a345bb82b11eda016a02cc0c30f021df4036803501b6467c00a814101f6056455b832b160e1c24385919305de02fc4928195026e01bc0088cb5055e225c45b89651c4a40cc159921f05b2178c2ac8557019e0c2c02c890d12b61e3c2cc8db280b3194c328820908563ac4778805882b3030c3c0877d00da00d406d919f01f604dc03780bf05de06540088015196a050438181df0d262ae48cb82af0656225c4b2830b1b06468a06dc0fb026e01bc3c080bf05de0654008877d00da030c01a8cb502b2058455c80db149d05860ac82ef032a04dc0378781017e004401a80150efa01b40618cb502820f8c7b7921318761eb4020897d0b32259c4b284cf0a920c8c41d8bc9123e118c3c88b330d9a195c09081890f4d0566177819501f604dc0378781017e004401a80150efa01b48c98e03187503ee07d813780de1e0405f82ef032a004405a8035002a1df403680c3196a05043c18fd715a6264456d8ad914a62b5c6698693195a437456a89151ca20b8c536406f85de065405a80c3017e00d4037815915b2294c56b8693026d056603782ef032a1df403687bf0f7202fc3b380fb0d1a04dc55a406f85de065405a877d00da00d43c0806f01f63f5a09bc2ef032a1df403687bf016a030c01a8781002a050409b8adb15b2294c557853319b6394448a838b14d904de17781950efa01b43df87b90f0202fc00880c3006a32d400a814106da1dac19080fb15722adc5278f5f19b6077c48a891b1466242448f886f0086194c47886cd042a068c14182b710722d8a07dc0bf006a00540ee40c381f602fc783878125260654008801517aa2ee43be87dd1ef6030c02d40fba526065401a8bd501f502fe05f813702b227c46a84159817e1e0c01a8781002a1094177877d032a01b48c2853302b104de2128137017e1e0c01a8781002a1df403691851b92056693f8adb15b2294c5608fd50d32338209bc0bf006a0bbc8938195016a29b407dc77d01d502fe05f84790a9e24fc2038f78817f00d400a80bf2196037c0408161019312042ab40c3806a005403687810282030c6ad8148818747dc07d8a70817f02fc01a8781002a030c8a08ff50a9e1534064805d0b8e04dc2e8877d0c16020c125838508321abc3b384390ed90326061914121aa018c8d880c322821e0c00a80c90d5e1db43f08363178e36e2064d2930d66) (ReplayFast.packedGroup 6 0x165466c45778aee17723b3c5770f09177e2bb85de8b8715dc8c5401d8aee0072262c577098913062bb84c0821715dc085408b8b86022a082c105011512ee25d808a8c0b181404545f58bea022a2e0c5c1011516f62de808a8b7716ec04546018c02022a25bc4b701151d963ba808a8ebf1dfc045400180021ffa181c91306050ca6194881285e70d6c17947279e42205a2c9c9e50b251c4e2cf8f12865b0cb484d443186b610c2368c05f208d1b1e4da81dc8d6f1f0c4a246b5a4820772359c6d103a51abe28a89868d5b1ac493146a98f8a1e52353c7c324451a9601387a68d034ba487d439b8fae0e6a335c7db22f10c661a783188cb70d4481046138d1a492a305c71d1f3917264ea81d889df2cb427743ef8ef20fba2e3d2570315171683381948b3b471c4984597a3d624c22cad16711f5159682482568a673cc40ee45159a1a23ea284c957031514066b5828284d7154c134415582aa09aa267cd5d050510862cb808a807b00f4534834714590016002842088cf00142ca4439800a393a217c0050c2510960029148883f001446f4419800a236a20ac00511ad0c56002831488230014208420d800a0832203c0051ce50fde002872687df001462f408f800a023a1f4c00525550f86002908687ab001493243cf800a48f21c5c0051eb10dfe00291d686df0014363436b800a42921b4c00523510d9e002913c86cb00143e04363800a0f3a1b0c00521750d66002910486af00146d04353800a451a150c00505410cae002903686230014217430f800a42ba177c0051f7d0bae0028f24856700146cf4009800a0022158c00506d10abe002836a8507001452f427d800a2bda136c005134d09a60028aba84af0014587424f800a0d92109c00506cd080e0028a9083f700143f841dd800a2c520ecc005159906ee0028adc8343001453c4199800a290a0cac0051611062e0028b0082ef001435b4175805608920b1c0c5019642fc2a7416183c234a468185030e25056629b852f059a342c0d3860711063e2c0b981750ec9053e81891068293001458a8aa916064964530412f97ea10740978aa9160629844828a7a825f2f243bd808b178a1f7c54f812f14e1036606c87628283001457b8b15154e410c521413f918237a459f853709c63a4209bc7c924f104ae002904b152209f455d4127800a2602075c0110a29038e0028b15161e2c0489e913881c3001458a8b0f142a2c0206dc95701b31a3c6e840c388c63dfa05ac347148d028688c8dbb0e4a005a036c5f906aa0b242018c6b18b236ec69f40598e3a300a010c0a1095e129c1f040159bee1b4a002c00512ee00544db8004802b005401080050fd638ac3b38c310cb6240c6e24015816a005490d8058802b00146188015016a1834061806d0282022c00280e3251e37144cb89bd09d647e423f8d5905de065461287bd1fd9030e00290a1251e37147d58902816b27c4002875f016a2b5457980d911f6030c850814081b30014618801501c605041f6848314e201640028a3b251e371419389970a8e033c40883071ab2225c44d8003123206543b9922c816b27c406c80b515b1036600280b5084a2f5480c89f1146e0054071841f14da000c4348395059e0c4403680050fda022c02c841d084a2f544358ad714a615948d58043067a1404445821311de050443d81d91ca6132c09340b5800a1fb43b38ea31b8a4a3c2e685c51205016602c89f115810166002805921421f540a08bbf01862b2202cc00500da25dc00287eb002a038c5358059158a00143b58361083e1ef40bb4059800a0054071841f1d4639443f68141197629ac3b58a3507da000c1b0889714a2273c76b8ac8800b036c3548cef002a038c06c805922ae001403682ef032a02d400a80e301b203840758a6d155e000c45b8e71146d03ae06d92c100b2455c036801505de17240ca40db802a0bbc0ca80d901c20164095806d22ae036c60b814119761f747c980eb1f9904ae67786b501b503665dc80d882071dec04540d981b60bbc06c40fb911a16742c640d9832a0164667915701b1038607d80db002a038c02c8ab301f60bbc0ca812b00da0f748ab810301c2295c1a186a9026e120c53883630006259409f87b10bc6314c2ab89170ab104fe35482ef032a0054071838f0e0236fc09f888f120a0b9c5b98af1015e067c7ce8da516c207ec464413f8d52005407183dd05de065405a8ad5071e22944ac837b16a23f0411686bf0daa166457a82570a9104de17780d9032904ae66780da82073a2c06d80fb982a107c02c8359002a02d456a86b519de01b48ab85c881c3016451d40db81f60384357801501c63eac3b387b90eda0164002835301b503ee02c8daa81c30bbc0ca80b500b2038456a92191581038602c926f05de016407d80e120320054071819502561dac3e8806d026e052445b896506de377c3bf808b029e263c081899914ae2acc51d88271e5e0e3c1ee900d0bc61fd42ab84c91d2e251a081c06d002a038c081813f155905260369019002a038c0ca805912122f240a4912b07ba45fc3198b8d156622bc2c985eb00e905265e4806d00b2406400a80e3032a052435c877f02c6022c06e814f02b2167c4368e892365056600a80e30c660abc370806d1792396c4848b8d0116228c02c8a57156647247a5838f001e16642d588790a92))) (q (ReplayFast.packedGroup 6 0x17442e689930ab2155c16587a9003a3a1a120c127046206ec0ae901100361fbc36a852912e6080628c855682bb049c0ae817f0fde08c40dd801b04020f0c3e94201824e05740be87ef046206ec00d86d5079e00742ab86271bfa14a4240415d8036049c3f7862a827316f42e0806281fb3c2c00b40a98a76023a00dc12701821b5400d87ef25d20ffc16080fd13961e8429580ed01520c5a07ec61b0f3a112200dc1270fde030407e807f07fe028409380fd0bea023c09c801b0ecd04e62fa82b90ecd03f697481268037006c02d404b8fde012a00dc6d50182049c00d83bb0a561fbc05580ed25d2189a076c2c1054e1d42055c3bb206a02a621e843e803b1a8c779401b824e030436a83b3079e0fe43f7801b089205fc0be801d0b860e141208245049500761fc87ef088a11240be817f01520074869852b00c608f415583130c3e156200ec0831c1a0a8c18f8385003a02aa054c7ef0e5e005c28780ec8037049c06086d507660f3c05482c9058e0b040ae801b039619943a4878a803705740bf82c101520fe4100801701fa0e1409c806f0036190433242018a521e2a0aec0a905920b0416383f90fde018c295820104960e142e1815d23e1092e0378cf9011d08060e5824b1c0e19a41c2820108ee21da054c3f90fde0d3c1d68bd317a2111c22282f9039207040be82c104960e1402d801d01510856021833104290e061f984dc86df06ec118c1d90ad206620e6c45f1cfd06ce452896706fa0dec07980ef0d7e08c424587b30bde13720c3c5f50ab1030604781270daa145c0c380c10d46381c3de920b0382031482b40c1830e030428b81270daa06cc18a81cd039207048088dfd01950736615832b076a0edc67c41b384ae061c36a81270406145c060832703ba09a40ec81b312620e3c615820307b20654141896306fe1a640ef8897168a228c0e641b3832a09a40ec820318560a0c4b1869903be1df40ca820304ae23ec1b484391689061e12b86d5024e080c28b80c1064e077436e86df04d2191c13681a106ce1f74166818711f6040c3eb877d12620f341ec8003112e0dbc7da819f1c0e06541bf8cf1050607843588251036613d4031885d021a131a1b7c93104da222c450837d06f603bc36182330ede181c20a418784060b3436f864704da1b541f181d30f7e128c4008261033e061c44c8e07032a22ec59f81170366216c3b7432784d21dc42e781510eee23ec2a48e8f08f60f2c0998e090d5a32745b081a10506065434690fc8183145c09380c100be018482f40c18daa145c060812704060664652819504ae153c49f80af12761ea40d08baf059a0c9c47d86690cc61ab40cf868d05060ba45b78cda8183145c23d81270fde1b541c080c111f614348de866b06de005c32f87250e9914363f782c70582404403185fd02fe18aa1b7c7ef237a19ac1b780170b3611243db861f2159030623d8587032a1fbc0ec820304ae1e8c21c80c108f20a0c34c81df19b6246c48c889d12d21994320865d00c609fc28685472212068442b82cd167e0f5c10984448a1b1fbc321817d03320cc47dc8931047a1cbc00b87370a1a189a32ec17f0ba2190e224862b07ae31ba320c7ef058e1d2480890ff19f111e63f786b105920f4c01592e3054e0892060c7a308f61fbc32f80c105920f4c35692e3055234da060c65f033e1e8c0ca847b08f21fbc101825705061a640ef8cdb123621bc060874d25c60aa4224844502fe4a8c10940c1855a0b1c10780630642030442b458788f61fbc3518ef302fa161c2e890110d5a4a8c16382130899161e779817d0fde4b5c315438184ae049c28b847b010e077436e86df040609b436a838707763b7449883150342000c4b287210b0e1d5c31d86410c861aec36186c1032a198432e838111f6229c59488890f12163a390c47b010e077476e81a1077624c4001896504ae040c2dd88fb0a9a3f0c703819521ae178c22085291bae30bc21045878daa161c47d85f90cba1c842ab465d8d461972390c52d0e461b222c3c47b010e077476e81a1077624c40018965112e0c541c3820304da161c2f18c890342080c6d88717864e06622c3c3ed0dba1b7c38b899b0f12161a28bc1270daa0f3c2e781510f8a272c29585d70a92110428b92e90a5a1c8476947c58ee223ec0a885cf0a921ddc2e787e30a9a02bc3e287cb8da238223e2c931070e080c3ee8d0506c611fc445845b165e24d20bac2c902e91f061988198806b0a3401a47bd88f2198a3d8c2cf08671df449842b3869e35c482e899282db09a40d0826d0f5a2f9c3d887010e1605b424582b308651ec635487a78c7a1eb23ccc6350466069c0f088228d7b0cf40cc45878e121afc35e858707020dec07785408e2f1ecc7f189650a6a228c1be871706f50d8e0d082030fba28820b6c17302da212a159c1a106c60acc60182828d7b1c2438586bd0b1a03cc077884a8f2b22fc3ca84af0b111e5645f88c1135a0b6c33047878b4a04da3c2d059069e1f641cd88b28a27144c260413f860a078412e813e8f0718ec14290928e0b18ec3828b8e84a31ac416292470e9a09440e2884084a30a8c128477f8806316482c80170e02037477e927b0abd1dee5358cc103411dd617083410b3a000c522476d8a5e391476d476b8d5607d44dc4325864a4bda000c2d100010bce35582f28bbb) (q (ReplayFast.packedGroup 6 0x4a41b287770b9e17243dc808304d206840c5801b1262101c4658283049a05440f587c4849b1aac098cb2d0b9e3a3c2a4812d1e3218c422d87310d05020e0948365049a1ee40a880830b9e04c40ab424d84d604a436a80ad06ca1ddc2e487c314fa2c145898aab0c6a232c531824d02ad10fe1678393022e0b9a21dc2d111c110be0799114882f123425488468827232c0ec42bf857e308a1ecc2cf0c0e198443a922909490d7e0d386070a3a220c4178f8b02e63b520f3c28503cd0cee0398d8486730ce40cc41298252049a0a7c03d029e0d7c65d8bc11376259c4b2896d111e22645f488a310164a842b8876313c615b41ef8a6b158e2a0c103833b0712440465182e71d3634c441882b4829f00f42f3899909062acc5788a9f14e2053c17783890ec6250c4a0894d11462e54405837d194610a407a85850bb215846bf435f95662a7c39982ef95e21a6c562414f87b22aca094c77102ae173c3f18e8f059604a480286f1048207fc31541298b9e15240ab82cb1d1e1ddc3f18773015a0d7c802802b0252007c22d8f790c6218ac13481d911f6006c0d0818b1262095c20382a700ba178c465815103a20a0c177873f0e860892094c0ad0b9e1524231815705963a3c3bb87e30ee60d7c802802b003e116c7bc86310c561a04153805d0a52178c0a881d104961b5439f874303e20f7c0a78943128224245ca812922fa2c120f8c1f10449055e3f185cf015a3a3c36884130de21e840998fc302ae398464e84158a5241fa209c5cf0a921f8c1af845b0bad0f6657d83dd153d02b609380ad07b2382214dcc290cb1042e3ad858e815b2724093407b83720a6a02fc05f0826154423a80cd127a02b403d810a87b31f8c36843d59036018a177c1d505de1a44670429b83da3e4418d822102be0a6c20b43cf8e8e2c9c58c43c9a03a006a1e3c5e909c10efe04089c4877309b426f841108ba231c705867d0d32123a1bbc75b06ee162a117c6b9003609b4365822f0d990ede26988f887670eb41c285c300b50dc60bf843b24010dbe82080c486bb228c6f585a90a6e1604252850704660e0a18bc5a51b150c4e23a82c90d561d3c2738548857714dc07a88a885470fcc38781e313b90a5e4f28b21115d08ee48591f51b460d7210fc0031fe106763c0893081fb03f475b8717034103f675b820281830ebc1d8905e81531df455440a7818a4a640ce823b20bd00868c480fc8037030409382570daa006c05380a9012206cc0ee86df00420dbc0fbc54d059637f42ab9005207612020c7c05b126100860d981dd032a09a4180825704da178c2fc92e90bea23ec17584391a4e259c4b28ca1179222fc0e081bb085e14bc2d28feb07ee26b42c4840900423f140c7829705464314346861c838317d42fb92e90bf617e42a685491bfa14b48a181f70ece3cf40e089c283671f8c12b87a10ee223ec21c81b3043b0b2c835862a83671dc447d82690eee24c41ee81950bc61ecc4b281b303ff17dc15d41b38fc61d943bb89310f4210bc16781a11c120f2429581568123029c09383cf012217dc29487e30c4d024636a80a7079e049c3f187a101821dc4054801b03fe005c39681b31c120f1c29587510e96024410f821d1742057c18b41b381521b54093801b079e029c15d8127079e1dc447d86d5014e1f8c12b818b0db61b643d0801b04d206cc3bb8d0483670e1c1dc81b283ff02a40608127079e1b5405387e30f42062c00d825706260f540ff837103e21f8c70483510a5641e418b43718daa1f8c3b888fb0f420e1c36d86d904d21ddc0d9c199034224c416783dd037609b4633888f03661d920ffc7e303160654134828302ee07fc1dc8e091262168c0d04313824e0f3c05480a700361b5415dc7e30f42152429682a79d1e04cc3f1855b0f961ea2054c0a9079e0304093827585960902139c5db1c0e09e47e190568497005c8b08e108153049c36a80a90376030400d80a70fc61e840f5c08302630b2c00b9161048207f483d835e8107020c294871f0ea21d2c13a86ab0121029e09380a70b9e023a053c127014e14a400d80c10daa0f3c0f585f7026107ae041871f0d4649a43a78273012104c60f5801b05d607741e788fb014e020c04082690182049c12b826d0daa0654098836f0b7640442ab8681090e491c3468767242a324c82783e519420cdc0d04131810204c20f5c127014e14a4041801b01821b5408187d70ee21c8c1e7920f0e961ac41b88eef0765029e2cc801b0182049c36a824b0c32185c05385bb0b9e173480883cf098a07742f1826904ae17e497485fb11f60bac15d82410ea21d540ca843905460a9c346863b1a4e259c4b28ca1179219d47e08487034211842ad819d0199029e093824b0c2e18642f18599003609a4060825704da1b540dd85f50bf24ba42fd852f11f641e41df8d070ba6094c15d87510eaa1c048b082a3054e065431d8317014e062c36c83b6814f1ac40f582af014e0c4a1dfc6d520f223ec00d80c104ae0f3c0ee82eb0482065421c8d2707ee25947e282a321210ede3bb893107ba1e547f043b380c201742ef424b8496023a189ce09092d07ae0ce81eb055d092e06081270daa173c2e89011079e155c165823104831a8c4934231890214b474e854f03923de20aec40d077d006e06081270daa006c11881bb02ba173c1e78241003b) (ReplayFast.packedGroup 6 0x2314263888710ca122c2508b2712822cbc5ca8949101222fc5fa81ad1696002c5ab87570c9a456460f84e1012e17bc7608ce68217007c04c8e690a66298488586b50ec60a6c3ac92530c6a18e431b8943067e36bc098810b157a1e040a4410b803e14cc3b18941172a250c4518a61083a04740854131803e11ac567411d803e0e444f6410b803e04744d584c7091621e445684e30756025c64683830f5a0a3c11b40999cd2023c29d813101320f7c37086e30cda1d8c4a1894117d224245e48bf5117e000c5ca8d45004a1284245883f02160e7c130900d108a0f5c1f284e109e617bc67384ff03d2292c157802083d306b464d82e513d21d6c2c8410b8dc61b843b189431792351425288c5098e221c4328941165e2e544a4880917ea2424527800b0652083a04cc01f026239a4047853b135614cc530910b157a1d8c0a489431282252c1b6890917ea22fc5ca8901201a07a40858267013205cc08f85e7092d07a602984d709b2134432a8f450eae18e431b8ebb0b1e210c04b85068217007c36d85e08133007c3b18941172a40344a6880b128622fc5fa8909135607a4133839d1e3a326c17286550132044408b875b05a2042c214858b08a20f942f782f084cf007c80689ab0dce122c31e921d0b7d07a600f89ab023e0eda098ce690cda023c29d841d07be1d8c0f48943129225044848bf510122e54597802504ce004400181310996083e371876312862f246a286e1098e221c15b84a5118a219425086d712822cbc5ca894910122fd448481ad0016083c685915903ae1e3427086070bde18b2133c01f0ec6250c4848bf5004a442c00f8a930ec6250c5fa8c1f1a1604741338941172a2cbc8ac832914c22524404841d0cda116c36c8b110d8a1e0489941e986021074734866d011e14ec3b18943129225044848bc917ea20245ca8025098a351400886e30dc2000c26384a510ca221c46284cb001706b45ab82b7041e07a400580010c723494238865489971e0452644c5803e26d222dc01f17ea242429d86e7098e129431a88871d1a2b3c77a8043087619ec22d887a823f047c09082ec876f0edc2dc408782fe021a261c75f002112a61f6814b11a5125e14a856d134512363c08a7688ef34ac02d446f8242194c4f782630a7d119e160801688c30a0c023c71d0fb2011a22fc01f03ba195c590846688870b9c6058796887b24c41e4c78100350f162d9846e817b0e9c2da80bd14050f0e1d281af1b0d0a46387829086fb1e045504155803e080c47d81dd04da0da4406826882630ca42218a4a810f0ec41be4037803e2ad45818011164d007e00f8037024e04c43788d171d2500de00f81270262023c04381270262023c2e780370df504c609381550262023a0aac08f0ee605540d0818b080e049c2e7877712620b3c01b8283035a1dcc00d8199067a15340d580af1d95055685c8037011e049c13985cf0eee39a42a68155015e152465d8463078628ac2b98a5087871dcc34e81ad05d222444868e010caa18d41e44155803e173c3f38155165a1e6c0bf85230c624ba43a1867682ab173c00f85490a9a0f0c3f387a113960f1403487d31cc210f40aa85f71e7614b222ec0bb0891116e0d6863512122fd4013865514520ba42358393133e466a225cff714d90f4e06885b687971c242568bfd1cda1b2a1b9c1a3041d06ae34f81d881f714d429b851b0a1623b40d580fa8453131c02188871d1904c6114801e806f007c164877102621bc43588f29006e007c3f286f11abe317201bc01f0fca1ac43b986f107a600dc1e542a78d1e250c4848ca7129a0dcc3cc86d910c104c60938131003e1f9404785cf1d1e0f0c2a4844b054e148c3e9444b9bca175a215d07514ed0f2e00f82c90fca17549718f29055214ac5d290ab13950f1e0be8401089504c609386ab003e1f9404785cf0262415429589ca86fb0fec22443738c660b344a18949129a24245fa88a3117e247c4608deb12321e6481681090a6e42cc28d850b0d0e06ac07d837d072623b21b2cdbd137d0d169618020865f137c30386fc864f2a8454d8c6d15310a9e00f856325d109ce67284ce84bf146c41984e101aa0dca126cde90c7e23020d5c5e5078d02365a6865280532cac04640278c6a1b6c0d58652804b00a401280271e8a25fa10ec3690f5901261a2804883ff1f0c5ca8b2f03fe344c5f3900d0d4e45bc18284df03c219cc338866f09960c0a0ffc7c3172a2cbc80688d2803f007c04741f195b215ac51f41eb898610820d9c33904d1055e2f784fb0b1105462fa8556825310ac12f842881af00d477b40ad865e33c2041c60d1051007e3b9877102520d942e7801f0de205440418257064e080c13981b2810709ac056812906ca1ddc37881511a0a0e1c2e787c314fa165406b80831d1e02bc09982e70d5a222c59792b503fe07da041c12906ca1ddc3788151193a0f2c747401f82520d943bb85cf0b921ee40568083196a07ac13481a10316006c49888cb0506007c0a8821d0f89007e2e780ad02521ee45968e8f0a9204b478c86310c56055c015801f0e7e1d0c9748fc903e108760ff821c83d707ac0948b530b9107ae09485c90106496c05683650eee173c3e18a7d0b2a2c4c55580d7071207ac0a88d050a9211fc22d82a683d72c142e786d51d1e02bc2a482e708c646b44484083815a))))) (q (q (q (ReplayFast.packedGroup 6 0x73e0058b0714ea268404784c50a76073c4a1925d0ec5073e306925d05c50606164835502ca44fc503819f0076493c5b541658aae4ba431082bc82b305dc09e41498f022a5a09ec7ef0e361d2c3a6852908cd04be5b88941172a1eec0a1848b024b0e8c94040478c0e220a005d0b9008e002c3bc8124808f007c005812f02920c44023801f00160524097877d0b2e1dec0ac87c715ea04f452b4159803e44440a4c12f00161ee426287c9029209ac0a7c6ab0e3a17fc16487531e5601e20a4c00b098a1f24097877b0efa073c55c8a97149e04f64998b99115504c60ea8174825f002c092c4c5020b1eec049400b801642e2073c2cf1751009600f81308017049c047800b01ce009434d81050ef61c743bc877d0fae004454c868d1a4602bc2a6854f20220b143a68dbf1e31009630680250ef504161ef810501ce002c3b189431792040c3bc80111a561df48a5410587be1834073800b0ef6023c012c53b0ec6250c4848bf50006009417187790efa2a92073c01f00161dec3bc925301ce310c3558105025e0492098c94113be02a2092c01f024a1de45888763128625044a6890917ea202c3288653194e069c054801f040e26ac08189df0c0e220c0238acf157a11ac1c484a5087e3e2a092c01f15f20494097c69b159d049600f81250151000630385710001049600f8763129a202c4a18bf512821b540878abd0ef22c4436d8c43040e26ac08182cf13be0e246f58159152607d43da410f8e3a1f644ba41058e3a44640bd8baf1fb6472a073c01f00161de4929877b011e442c07386b481d71df400f89ab0ef22c4492986b50db21b6c25288c509a620bc26388870a661dec8858a6106f2250c4848655129220244a08103011e14ec0978aa91d1a0b3c4ef833f1bd642248cd40e7803e29841bc8949101225044a1877916221b6c36c853313561df45548149109e0e4c22d4085a5d2155a028c1d5013e3e1a005c01f00a22c1458c800b1cd22b4434d80538ec6250c001805b1555014685c80eb00a6002c0288085024d015635581f500aa45843b582bf002d021602d860d1cd22f1414d80110f2225644a9895f17d22e5440587630d362a64556917f1596348c0428cb920fa2f9c38580e7021d03e62dd8629024a10843af8511185e152202ac10501ba181420592bf02c90146734800b00a603ac103805b003e2af44d58aa922520b3c1c4813d197239645f380f91946004c2148289102a21fc15a805100aa25ec6ee818081d7007c029800b1cd203ac5818a59156a04c4593895912be223c5f4880b0ec6016c0a7417987c61bda0a7cab5154244ac651820b18e504c600f84c3160503ae029808f001639a409880eb0016014c0858131811e39a429d860d07be016c0a784c30261053e00f8149157904c63b18cdd128624245e48f2116a230443c88a4f1d7e23d208ac01f0d8d014e029800b024e023c2dd86ab1eba1fbc2fa817b05364abc0c38627135214ac0f54053801639a4029801f14b22c0c1ef811500b62a82029c053011e002c734810b01d7130c075869d1ad503ae29d876319ba250c4848bc91e4230443c880eb074e140429f84a5035a15b44628d1881d7279475f8a5680a7023c00585bb0fde00d62fa85570ab2189c31584930a5605fc23f87a90a95002e85c800b1bc2007c73483ef162626bc58c808f0a761834568869b0ec60b8c4a1400b824e18340a780eb0ec61a6c262800b040e39a4047853b05362ab40088acb073e2c9c01a89591076223c0f44035964e254c5ca900d073e2564447896112be202c4ad89230c6a0474426887f02623e2c02984a702f22d6c36780e70e161c246918f0d056a00d4767414f81d613140058e69024e1d8c34d868d003e0b243f7820f02f60a6c0a789530f221bcc1c383fb089205f48b08ef3002e13a4754823d0dfd053e14d8acb0c6a3d7454182cd131a083c5ca8b55165e21ec1949159029e25645e4888f1c4a0f5c1f68a99146a34f4044857f08b20e940d78c12811318d43f782c916b61b3c380822d09d23aa41dd8088829f2cbc5ca8c1104cd03ae262800b1cd2023c29d8943179207cc15b80eb237e1e040a742b78c1a2f24047853b053600445a88989155a2ae434d82e285371aac95787151216322c66f906d25d23fd42ac428f955a211454141f3898a39a400581f312862f2435582c9051e0bbc1408d2a851f0b2435581f312862f245fa8909011e14ec01282811a56452c1718dd485031b5411d801083e7250c5e48c1112822cbc5ca81f30d1a1a6c133cd451eba0b243f7820f0f1e1e442d48387131a1bcc54184a109160ca48ac84e109e617bc1fd87ab08921c0431e817f1ffa353c56541f392862f246088d4512822fd44848025172a0b243f7820f0f1e1e442d48387094205ec0f985e30bde17c42ac84e10b960a0400b41f385921aac67387af0e020f5c7fe8cdf01123f240f98174841f1aac36a80110e2a3ff2085c01f21c9002e85c8e690016145400f8b1914c60de44a1890901e22c4c08a80998f022aaa005ce69011e026408583df001507a612981af1e0640446ca80af1902195a098c87f11d6122c7c5816f0ae9047680685bf0c7a0f945ae400b8cda14ec3b18cdd1286167c48480031e420b8c0058a4d0f02297204bc7ef172e4ba2005ccdd0b561d8c4a189091e4216a45e48c11094a) (q (ReplayFast.packedGroup 6 0x18cc1678003072a087c477891512ca361c61089eb05223acc0d389d28153007c47d836104fa14ec35c8781006f007c31981a103ba09b449882cf00060e5448a896518420a4475984df00e613844168879006e02a43c883e11b0e25644a98eaf10fa22848798111233502a61ca82cf0dc600946a385b112a6280c60988a10222233201bc01f03ba0684498839504da002c012879107c2361c4ac80b1035e20ec39340258dc620aa005c395059e16c405b8a028003007c005800115fa29cc58180250ef2004401b8ab50f922c9c4ac8be9248a1d8a04cc01f16062bc42e38d2a806f007c0058025000229cc581808f0efa2a84001889712ae17e45d78557019e00dc391907e806f419482c83d7236e2a2a012c01f00022c0c04c90cf156a00943068b050f76002c57e8a73133a02a48f98cb515fe004401b895b12a6257c4918b9510161b2c3538d27002613f426f86fd095e160c21d887a8133007c04c800116062c140058afd015247cc65a8aff00224914075410d870a26a42ac40eb8f762dc46738cdd128615ec8e040a98016000457e9245003e00045818b0514e62dc44a1800306f90266012800b011e015e2dd87ef03d100962848001801604a46e8801f0252439400f8025025200043bd877d0b2e1de4347808f0f8e004457a8483072a011c23189b1122224345d3895b224a0b9a023c5490a9e16640578442804b007c00087790c661a3c3bd81030252002c047853b0ec6250c4a4894d12122fd448c880b185a015c57c8b11004a329c3ad8099157a02a41ce81730f060b9421681ad034e011c15a40a9803e040c34787630c661de4012894312122c44653894d1016252448c891f117e2fd4054868f071231cc3c181a701f6181c08486d90949026600f808f0a7604a400081030ef61a3c3bc87631286002c4848c2d00ae2be45fa8be90efa2aa404c810d0b420e4c21f80ef103202bc2a7854d09d615da04cc01f011e14ec094800102061dec34787790ec6250c0058909185a015c31980250efa2aa43ec85350a6e1d6c5888af91292246407582a71526100c6e08dbb0c121dfa02bcbc9002234ac1718af4800304a40058dd1003e0004094836100161a3c3b1894312122f24616805701322c6202bc01f06c21a3c3b18941172a252448c894317922424319805714f629c4534820f0d5212143b44057803e0d8402b9110821715c406cc01f1489015e02b868f0ec6250c5fa8bc91a8e0e9c5598bcd023606b408f40578d1e1d8c4a18bc90c6624241078941172a252448c8be90ed2015c55983e70ff5015e347876312862f243198909041e25045ca894912321da400185ed0d52349c0a48ab88003007c09483610216000406c80571bc1073e6a181e3083d051637085af19b9015e34787631286000c31989091792083c0058c2d12822e544a48919117e2fd4094808f0a76238c6108f8104ce351c3b484a5098e015c269848b0bda35044168863118e21e446887af1a4e08e40a282d1039e0c0422b81e51a0611542b6848e860314d42cf84b30b19073e3ad833f039e466a168c08f02521a3c3b1800b1286242461686331792083c0018941172a252448c82671a8e1da46a0841d05a2016c6fa42d18b3e27d2133c68f0ec6250c001853b05c6375454f41cf835a20845c3928308a6138a014c5b10bce14d42c68615096615b401440d9803e04a453880010d1e002c1b08763128624246168bc90216036474185b110a2299a06cc01f14e229f4347863306c21d8c4a189091792083c4a08b95129224643b485ed1d66339c533878123ed000600f810b02520d840058b0d01b2023c29d800b025229d45e48c1113422bcc4f28d47039e2fd425280010006016c55141cf811e002c0948a7515e6073c06cc94301b1073e0e7903113422f245fa800313ca351c6088aa3094a099c46086490c961e3c7a482e8839f26845b8894312822f2400189e51a8e304455184a11256073c02d426793420b3421d8a8d089e0d541fc893c839f2e542f389390b3e2364316410b821604a600581cf0ef62704347877902521314008877d178a099c4a182bf8ec60af63e4826a850f10342948eee84cf2f2400187910f922a5a094c01f039e1f5c3bc808f00161dec4e0868f02061e8c262801102520b242fc877d00da155c625848704ce24546038c0903aa1c0483286c9229e38dc207852909de056c89f42678c661a3c4848bc917ea000c65e8de9118230b4815902d1532069c29b8463115e138c2a4848b0b320e9c3cb41298ef200443eb89c10d1e04a448a85f90aae121c604870120ca1b248a784ed0a5214340bb8752825324240018c350efa293204cca7d157e000c04c83ce82371a3c3b18941172a252448c82911286238c31989091792083c4a6880b02363bc41f388ff050e04a208dc68f0c663084148876900e60e8c443811b1799073e0e7809283d714d41ec41cf83d61a3c0e784c500162dc44a18909185a099c3af42b786aa4b0c8e1844484cf082c3c0826398fa2a62107c6e30f22098c329420b8d1e2dc44a08b95129224644a187bb03e60e6494041f397921eec72d868f0c663084471880f0a823bfa0f5c00b1381025e6a785d102fe0ec404b874083d317d40a884150c4d073e2628105039d02162b18084839f1314008808f039e1a3c66e87630b32250c4848a0b2055) (ReplayFast.packedGroup 6 0x664058c003112e3ee40f18633122a42a41678eb9110a138429a846510f626944458d3d0049022600081dd0342000c48a800b0592062c0ca863302ca0d5416584870e3619e40ea913f0302067c14c891080ab002c01ac08f006a015a023c7ef20220b1c1d7845c8013000447d8009011e14ec00081a104da002c306818b03ba095c171886900360f0c203841d001a00d40238283035a03c40ec8d87121a0e9c4ad89fb033216a41144047811e002c0bd8001008e24c41fd80350a760684136860d031607741718965112e0f0c7ae819903b2080c1668e2502960fcc02a83a7016e3b2202ac6ab08b20f3c4908088808f00040d0818b03ba0e547d08d8712a606b46c880b1050500d63f7808f0b7600d2006c53b034209b430681dd04ae0b8c4b289151e1e0652004c00111f60024005800103421d7c0c5819d0d7207741368395001a361c0ca81ad05360a0a006c633059e000c1ca8fa1122a25946c3895912a6308414881af034e20ec43e88a100aa27bc0f54009801600040d0818b03ba09b43af800d05360a0c0ce81ad0006385c004886912ca16ac3d787ad17ce00942f88e1b09c1003600081dd03161d7c37086e30d7206840ca8633001a1e040d081dd04da24c415082cf1c2e25644a981a710fa22840f5400d831606540ee86e10dc609b42d58025033a18cc001891512ca308414885411dfe1382005c0010342023c006800b0ef2101c212818b008e1de43d88257003609f40ee81030b3e09b43be80fb126206541ca879712b2256c4a9888f10fa248c45e819916e614dc0848d3d01c5011e3bc840704fa0774081859f03161de43d8801b03ba1df449883950f2e256441d865108c6011a01bc1a10ca2118c01b81dc80ab0b3c7e986070a164822005c00104fa077400681030b3e06840c5826d011e14ec3bc801b080e1ec44798fd312b2256c4a9895f0a6e14d449188bd1016002c02a80fb04d20d9c7648c13035a06bc1af40fb83561182005c10304fa07742cf8779003606843d88fd3111e1de400d810304ae0654084853704fa0774136877d126206645b9800b01c706bc0d380fb0e0e08ba02ac83b0ef2006c328846303ba06843d880378efa24c41ca8046801b003400081dd06ce0d840d0803712ca2f24001843d0f2100de0478001031623ec1b0800d006e04c413488fb04fa1aa40fd81dd06ce0d840d080e312620f24593895912be223c44c880b02da179c2f581d90d3e0a0c02a820306d20d8c10e82cd012a359c29c416d838205aa098c1dd06ce09a413e81a104da14ec0ca869302da259c4b2896d111e2f244058c1113ca351c3c8813109a6193c440882f05ca0bb47c582d30a7905b6134827d0d5206547d186910c6607741b381a10a76038c0b68b2712b220ec10f825708721be477b8b59142a0f9446184e10cae21cc0d781a70469087e0d0827d04d2038c0ce416d81c610f201bc00d000207741b38361034205b44b2803682db07745e48003076224c43c08256806f000413e8361001a07ec01b826911f606840c581dd01c624c43c0801b04ae101c7ca8b27231a0a0c4af880b0382179c0ec8055052e0da40b641c198661eac10187011805038e0ee800307ba22dc7378198806f00040ee836704d223ec0d0818b011e14ec0ca803706da1e0400d82570872038c5938d87231a2d6450a895912a6069c6508b95052213346934131982227946a384a081633d7410140378342077449880370dae1c0c058400d8002062c006813102d706ac14141318002062c00680a9032a09f447d83610d1a05ac09889310f02101c12b81a103ba3d7410182cd03b2016c2cf8d2b19a63f4c82d89590e161c2429b8535112e259441d814b0822069c24e8656826300040d0818b03ba000c44b8fa112b2223c5b98933033e0a0c7ae820302623ee20b5c18b03ba06ac0e0828281531a440ec409b8006225c10f866f1f7101c695c8563214d0146038816b0c1e1852006c361000223ec13e818b011e02a40ca82810036095c203800d000206840c581dd04da023c04d895912a620ec44c8b9501e23d444d88283033e069c7ae8203059a052c43d845300a2179c6698537052a1c2420840518d5614ec472805102e9026e000847703b900361b0800111f609f40d0818b03ba09b4047853b12620f8416783951f42361c4ac81a7107621f41a989b10136114c7ae800d10a6309410142818f020a021e7c83b115e194c32884a5034e1194303843b10f90a06000808f031602a40ca88fb034207744988003112e0d4c3558f5d005a080c0ea8fb883830b243558280803f007c0e043cd803e1d9a1dbc01f0ee9050600f814081c7007c07140e1803e03821d8c01f08310eae00f90e0874b007c1fb4101803e04021d1c01f0bb90e7600f8d6c8727007c9304391803e17121c4c01f247d0e0e00f924886d7007c1b5437d803e2c6a1b0c01f06c10d5e00f835686a7007c1a94379803e44ca19fc01f22510c3e00f830e85d7007c1754329803e26aa188c01f162107ee00f81fa8603007c54941dd803e0772168c01f15790a9e00f8a7a84cf007c5854239803e2be20f4c01f1631079600f8ace831f007c1e64173803e0f420a4c01f160504a600f8a60823f007c55440a9803e0d8447d827d0342077433680a90036095c21c8cd30162063a088cd2719c2259414591908163))) (q (ReplayFast.packedGroup 6 0x432380a905d602c44bf8a7d054e29d4533809594d629a434a83dd16e204dc4a18941129a23fc2d48bc9172a202c04a8f5a816302a417580b1161a07a405ecaab15a2000c34a8d8e816302a4175805301620ca413382d1023e0cfc0f282cf0d2a1d8c4a1894111462e541c1842f131e4acc72c858501ea093426f40b18152023c5e282eb00a6049c000854d015e02ac65d8bc105ce280c4458ba7172a22844dd857d0af2431c3ae8aa3130a2a5c3598a7e8157152423d8dfd0a9a07dc2fb801f0a5a130404e40a980a6049c00087ef015229f41538a7514ce29ac3dd86950ec625045ca8ff90a9a15246fe8c470a5a11ec260809d223e007c2ab40a981261314093808f0f761fbc2a68549188e02bc29680170582098c1678003072a348c4b28b490daa1a343a6870105521eac78a85e30f52157204ec6e90e361b4c123914280a7049c02980010d4617d413a808f255e061c2ed85bb135210843af9286813707740018965116e0e54167826d05d609a405e872b07ba32e4009842917ce1c3c14f40959eaa3bdc424405380a6023a042ca97154601245264057928625244a0800312322e545518a4d029a2a92029c12700ae014c47d805b03ba09a40d0826d0b7624c416783dd10aa1fda029c05705d6021458681e914fa2b4434a8052810b016c042408d8d2e1a54528408580ae0bac09385bb000215342fa80af03ee32ec5e08085011a025404d8a75149204d4532409b86ae2f1465d82e711162fd45978943183200c42b98a2a812b1ac4675408d983604b43a040858b7637f42fa854d2282156202bc057024d01e6458848b0b521e3a036c26511fa289202cc3ab06d500de2a08ef680171d7c552400981362a0a000c001031606840ee800b00121de42038091006e09a4036877d1262000c44b805908260a0a02cc77d126209a402c92f1040501b60008009086600040ee803704d200240d0800b0006225c036820311aa3212036c009001600dc04780478fae275a01bc00100121de412b800b0fae062c0d081dd006e06543be814f12620a0c0b58994806f107400080090ef20244203825703421ec400581030f46062c13681dd0c1a011c1418021006e076410187cf0d2225bc4b88433072a000c44b89150e0a42cc26e83eb138e0c140f08606808f1ec40ee88ef072a10ca01bc00100121de4048818b034207740ec8691006e25647d08432806f000400487790316068404884070f62023c41d803680431f5c03640098012000447d800b031601e401087b9010a0baa010c07900121a3400088fb001606840c581dd04da02341348367008e24c401081dd11f609a4101809d0036489c593408d801600040c587ef010b05ac0558085126101e60048001031602a40ca400980120bac00081dd06ce09a447d800b0c1a06840c5826d011e14ec03c866d011a080c1b48155059a074c25182610506200441d88990d56069c04a809d0036095c203865105c61d8445b845303cd027613681dd0352074a046c0010016002413681dd0316068447d826906ce0bac023893100f200860bd82cb0716008400b8f2b055d01e600081dd034223ec004826906ce0bac005808f04da07740c580471262016c0ca860d0a7606643c0801b04ae10e41e18d8705c605a45ac80e1034e259425680d680ab01e440f4047859e000c1ee88b712ca1ebc76787ad1002004c40a8289035a06bc7664009800223ec00487b900aa011c00580010342062c0ee817b013a24c41fd8085050606b40ec80b104060b343c0801b04ae101c0788911174e0b941c381990426010c22282ad011902c61fd82cb22c2005c1608e1103fa0aac2498d65048a0332042c08f02f60fec3558f5d255e02c404285590b9a174423f87a90a9d02c635582c925d2038c627409d801605ec00081a10316077413682cf00060e54434889701560a0c0d6893303b22244445890d11423d4477a82570162080c1f68db11f7234541bd809d03ae076c079851b0a4220cc43c80d5046e010c12a821681630b2c961824b002e124c70f82c1063e07e406640ab800207740d08003112e002c3558f5d040636c47dc80cf03aa15640ba92e925ae316c7e44047800223ec00581a1031607740478195008e006c12b843901620a0c0d680f1120e24444898b55174e27ac6498cdb22462dcc0ea8487040608b449883f90aae4ba415c80ab016d02c600088fb008e10e412b801b03160654319800900aa1ee400581a103ba09b404780b1126206640388203059a03ec2cc901104a60764098892112b2042489186cb0f2e129c1d3848b10e20a2c5a283f5070104c64478d3d079d043613883af04ee186c08640fb8016311c1fd800b011e311c03882c9010a4ba4071863102fe41fc40140e38a5640a2042cc470c56189c0bf817d0a56005c1dd8063047a0432038c08507f201c4248831c816f39541c240b1800207740d08003122a324c24389eb03aa259444b82cf031618cc005826d03b21c14244808904060fb40588d2921ae0aec2f8825e81130b241aa802b0aae44fc97485f707fe37ec15b81d0808f000447d80090016068404780890f7202dc498809702ee04f40be85fb07fa011c31540b78506062c0ca863303ba0b3c1ca832511de080c36a82cb02b102263c08001001207640ca88fb00aa1ee40d0818b03ba09b449880890406) (q (ReplayFast.packedGroup 6 0x44e2018c001064203f401e802b04e601c41db89150b3a0d0451f8a3d0d1e036400cc7ef05920f1c38d8165090e281c60381d503020884486803b12b61b4c36a8fa0801307b48b9400597923a0c759876880030014093800100121c74351860b188a446459e8bfe8013001409387d70efa17e4004801923a2023c00285f925f500660478047000900260478127000200143ec85f90012155c83f8723188e174460d86c8800b00040028053024e00c404786a30bb64abc02c807f0bf60b2c2ac802b049e057c0a98ff5044e01b400c806f037e404482b8063079a04cc05b40198d46381c00c874080b31a8c9578c4522c2005c8e592111e5601b41e6805918361bd403b40598d463b1414e8f2b0d0a233c703874f039609e431180b6806300040028127011e00263f786a3188a176c0049161002e09048e5868505823cac4678213072500263f786a302fa17ec3158559202200640af91ee800b014c004800503ba068447d803105d609a41b38781032a09b40ee8257003610e431d8b2712b6254c4918b9522460424365900d1a4e3bdc14684af0af6137c21d891c809730e43d54031811e0004093805300121fbc002819511f6068413681dd01821e0412b801b087218ec01885990ba240440588c1b00960b1c346809b0c36016448a8ce280b3094c31d8bc917ea247c3cb91230d960e9c11684a7095e09fc252843b033e197c5a782e88063030402b87ef188e152400b83fb08f60b04043807d016d007631d894312822f2448f8b950f1e1b2c2bd8d26800b00741758053024e000400285fb00b22c340f48a7d157e0e7c56886950ec62f344a185990b4a2fd457081f7006101660478005003a0bac0048127059601641538a7514d6385434a8b7112822e5477b848c80b3049c00282cb0002007402c89a104ce2adc8c98a8d04c20b342518be9100202bc5b8819f0a9a1a3400c4059824e0014165801d05d602742624005803a0bac02981270002001458681e914fa2afc1cf8ad10d2a1d8c5e689430b3216945fa8ae1015600c62a680af0745001600e8009000a29d45358695054e2dc44a4891914ea0bac3c091f711ba29da002c01d05d6014c0938001012a00144d08267156e2b2452d839f00621a845e68be90b3216941308ad90156464a002c095003a0bac0048053024e000404680a9220e04a402c8949128224645ca82eb0f020df418887ad07ae0012054c08f011a2dc44a08b9512862fd45e48be90f02154c1cf8c690d4e25842cc833704c202ac8cb4095938200741758053024e13140478001012a02762a9809d0ae6263454183e3073e0a3c5f4832303a62dc42cc866f142102761cf8a3512f228bc34a92fd0645025605585cd0ba21ab200ec01d0125012e0258c1b00c6071423c401d8012049c00e808f00af17ec0be87ef00d218ac96a9204803b1314004808f024e1fbc00080c100ae02542e890110162306c163868d16e225045ca809b0c361894869870116ba0f5c22282130402007204dc44d08920fe410940958fde311c6fe854d002e120416080871cc1015e3f786b1059202c46238dfd0a9a021c2408e608013014c09380570012077413681a111f6065449882cf00060e5444b88b712ca0254175826919720f74400870f084e09740a1887f056a0b2c1bf4095801224c40d08057024e00040ee8003112e0b3c04785fb02fa1fbc0ca88fb059601a431582030ba236dc35682828013026c1758009161a07a405e8a7c8013026c17580570276014c04e800906520a9c13382d1067e0b3c0f286950ec6250c4a08bf5114637a45ca8c7301ce0e24959898f031203d41784009813a026c17580530002191c004897f012a29d2004c09d0136015c09380010c8e0b2c00188b705d62f0400489a1156e2a34130888f02f10026001894300122dc204ec09b00ae049c08f8a67130a2a5c06a8b7117d20b2c5e082608137024c02b81270136299c22582a714ea05f43f7800114d61a545b889410bf60b2c59780690c5629942e883330d5a292204dc057024e000404d808f098a1eec001894316e21a340be87ef0bf618ac2cc8e17033e006204dd291023e1eec0be87ef0102000406a8b710bf6250c3158bc90b321744808879318360b1c1c385cb0462157202bc053024e1834000805703ba09b40d088fb032a24c41678003072a22dc4b2809d05d6063c134809b07ba39648068cb903761fdc400907d084e097421c80af033e045c156881509161ba482b827f0b5208b43cf409d811e049c3f7800100a606840ec81dd0006259448a8395059e065447d809d0b3202c434686b1050602a412b801b087218ec7d48705192624743cb84890f6625641f8887d0a6e0ee2054c5d1183640443f7871b12e614a430b8017047e02a204ec1dd072a0b3c0ca854d0a9237f462380af08f6120426082e7013a2244445888f04ae006c21c892312b218ec62089de80af015c26240b1a0220b1c2e88c1b0f7a1d546af8617019102a61e0855680af39a404987bb01521664093800100ae2f145e6868d01aa385c0cf80b081ab2a8c34a8a9880af1eec2cc800100ae0e5470b8bcd033e1a34058c019011d002634a800880af1fbc20e87bb0b3200045518a9925221a542e685d120222dc45e68c1b058e0e1c02b871b01761ab4869844d089214a4961821280af094402b40a980a6) (ReplayFast.packedGroup 6 0xbc218803a80270524319868f023e0ca43068763128625244a08919172a2cbc9598c2100260c0416a899b1f72052c46081e1065d004e00081490d1e1d8c4a489190c6625045ca8c21023e4acc4a6880b253200dc1039165070e00c4168833f02e6004c2138253007d00c62188000801700040029299006e00c400587b905d60d6c164802f0077106c89f82a517fe4ba41028688806f00040e181b920220f52017c00105920d6c258883d179e14ac2e684ed100a05f462390d31c1a44fa005d25d001500664c48ab704162ad2005c00d00620014017800b0ec6250c4a0894d12122f244518b2f101630b401b8b0d152a2c1416a86331bd2083c00c8bc101fe2afc09f81e1071e21b47a88008803300043b1894317920b2400c40378ec6250c4848c2d12822cbc5ca8031000a00bc0058037000f000c105898f15161cf416a83ed1f72001c6f48884806f36445464031800a00bc005803705d6497400682070ec6250c4a089091792228c6168031161a2c14319820f157e0e3c43685990b5616a42a484630caa1a9416d91fb0312399a01bc00106a20b2c2b1914d25d2005c2e6805f0aae1494248844106dd00c64a6880b12822e544a18bc900620e3c43680359eb60f7421384290b5616a47aa84a10bb100c60008031041610c455a4031800210c455b402f8002081c551898515562a843dd811b0d1e2a5c3b182c90862250c5e48019803215242cc901119ba23cc1de86d501763dca00cc0010d1e1d8c4a1890905920d6c31984632056195436a8011033e44fc6e181d5238a2d945c9400b840e00142dd854d0a920064010800b24ba00ba005c5bb0a921ee4005402f8b7615242318763128625044848b95005e1d7c4e8402f8b76152423180298ebe004465a912d0ca242c459440218bea0b2c0a88c2708421d7c61784b70399006600285bb0a922aac3dd8019152e1fbc005cc470a5a0542002c00d06c2002c018802924aa40c44a189491282252c5f48909179222fc48c8b95120230b4002802f154629fc5558a4d153e2a844c788e319b637346a087df1ed6167c2f3880f0232044c0104005a0620d8492a8943121230b44a08b2f129224645e49135000a2c3454a8afb0e6a298c357863305aa05147418dcd195a2cfc25085030d0d0016818836124aa250c4848c2d12822cbc5ca89491232001457e8a5906662a2a002cbc906c2396c0028af3151a09ec0a28e831d660b5475285eb109500165e48e5b000a295c1998a8880630d84133811f03d2052411c830106f21a3c3b1894312822e5459787ad1d6615c40034029840e0d8401480190062255c3478b0d071e2bcc51f846d1dcd00c61c7800b083a2f041b08763026e250c4a0894d11fe24245e48b95101630b47ad842708523d5426c84a10bb237ba014c00b0052360401880db005f0d843b18941172a00bc5828af115160fb45da402f86c21d8c4a18909185a25045978b95129224645e4802f072e0e6401a8b0d152a2bec31982d5028a24e40e788c1094a131c303892f02c100d61b0820b15e6179c13d4031a4ba00041ad83610ec6250c4a4894112321d7c4848c2d196a14245ca8034805300341b08aa3130a29fc5558a9f154218cc3478763028a250c4a4894112962fa44848bc9117e24645ca8901041e30846a0880f0b622f3447989fb0232044c3af85e7004300a43f9400b8016042c11c400b806240c40059135071e00bc005803120620d840109134801700c4818836124aa250c4848c2d12822e544a489191b02002c89a85091bc2082c6e8400b801600048188909185a2f241b0834f0ebe004465a88f3006a1e4457e8b0515e22bfc1cc8397184216bc01b400b95462aac526814d001500c61b0820724ba1d8c4a18bc9006200647ad838f002200bc3af4031800249741b08763128624246168941172a252448c8bc906a200c44f1802f070e0be46c0836f0076004465a8035013100ee000914d08ea27649618be480630d840188d81000224246168bc906a20d848a684c90ebe004465a80350f222bf45828aff07320e5c6108036806b00045e4890906c212ac5838b1315ea083c002403180020d4455084ab001500be1b08763179a250c4a489410b3e16ac48c8b9515e6266457d81f315e100863b189431792130c7ad401995462614555811b154100361708000801316a42d5848b0cc221c48b1400387e23bfa000c001000600f413483390341000e00080fd00063d7426780090d7a0682004c001000603f47ae8272800700043bd8009024e000c3bd800101fa00842678e770d79002601e81b280070004093802f034223ec0d981a1000203f419087ef03320cf414182c9078e00240d0800101fa066419e82830fde06540ee818b00e216740ec80030d2224540068257192627ac24381d501110036006800101fa0c840d08199067a0a0c0ec819503161a4431981dd00e21674001891521520e5416780350fde0b241e3826d0e360594243806b1812301c3d281d50302241c450887b06b235e40c6850a801b06540c580010342066419e8283011e076434881dd001a000419080fd00e21674001891500560062017ce6900020c84093803d0fde03f413982c9078e00bc004c0090d62064c340402f8002049c01e80fd005e0d0406c87bb147e09cc51e80710d1e16741db8395122a28d4018842b1962)))) (q (q (ReplayFast.packedGroup 6 0x92c2498163048e0f0400a407f80021aac1a5407d811e000403e8d4f0dda031c82b812680fb00143bc807d07be01fc4ac8be90ec60d84003808480ff00143bc807f01060d84042c001010a021c2e68edc8107001403f80830f260e1c093808780021c543f7808520220b1c4b982430c2e42540b14083800a01f41ef87790ebe1ae42cc859f010a2bec1b0876312822e545978082810b000403e871502f615342a48dc30da6066c345907b1d2e03142728ee3048d020e002866d151201dc54f407f800e049a03ec6ab05920a6c11d407785aa12a2035c0ef0b4e0e3405c4005800a1312014c2d51aee0c1c0698422800b00040358029000a049c3eb85f9011e155c036929923a2306c118905e80db1f5c143825a80d7049c014804d807e023a014d25d005200143bc8011009a0e445518ab717961d8a031ccdd1eb60402026c029057e00143bc8cb5005201344a48919009d01560008aa1152e2a943e484aa809f1f5c2fc8baf0aae32645cd815f092247e40ae8054809b001408180db084a00443b18cdd1286167c5e48ab310be2a7a014c08f000a00a4024c127008f000494c839b0fb217e45d787d3077a0b1c33584050142405406f815b125900ee00087d908063eec606878501ba36ec7064029800a008e000835b0fb2049c94c802b006e00bc2fc82c3223a0bda010c00d1542083c1d44005800a131200cc6b1009d001604989c1008e01345e0803b05d60014011802900d60e3c010801916e201b44a988b51db63d6c4368991150a2b6c88d8f550b560b544b2835d22a500860008029071e191c35c84f9004201245258a5305aa3b6c0ff89528053000454b8a81155e0b54297813522a6293c27c8ab880470004023804d178200ec175800500c601ac011801916e21a3403689531eb621b436a85990f7a49cc06540238002191c27c805916e200a44a48983131a25f4404802280d7018c0268a7f00d645b406a86b680d700040268a7f130a018c0238bc100760bac00284f9010a293402c8a99128204d424d8603172a1d643ad82d705b20c0c387900d0c89018e0008047009a2f041758005152e2a0416a8135149e13e4871896717d249dc5b8404d8076011c002804d1546018c0f88001156e262c02c81370b320b2c055404f8cb60002026c001009a00ec02382eb000a262c03b804f003202345b8401987ba250c4a0894d00322f245ca880b1eb621b44c78ef700064acc7aa84d91a71013e01d804705d626148b68aa5010a29344a4801d0d2e246436f86dd1f5204ba010c3dd071e250c4a680191792202c76d8f5b10da2644010404d8002001435c803b008e0bac323861316e2250c4a08bc9172a263c03b900d0d4e136c494826300d63d6c026804f0dc901de023855280df0f6c7a9406d972a2cbc6898ef721c619bc8b680ad151d00ee01d808e80d70f74014406395462adc8b88af3071e11b43088fdc80bf00043f7834f034a35c460d899308f617346a9855109e2031425a866925860bd4223844502fa119a01ac001069e00d202cc08d15921a8452d4047808e023a029c00100ce17d41a781a50f9a3d5c7db89bf039204e48e689931f9e12ec2104047800a010e093803f80024a6482f806113260ef40e487ef18360b1c74e827f238a4424053893b25d22d842a38c471a7e1d1201ec00100ce0d3c6b889931836018423d8d53137e1ef41e684bd13b219fc9618f688077001409385f5002616ec6fe854d0aae0efc24040359ae2264c04582b280630b74271402996e204dc4a18941129a00645e48b9510163d6c77b80219eaa1364424401987ba23fa005c3ed05aa2e54597899b1d4a2f9c0054005800a023a005c14b0df9001600284c4800f1fbc0034005820a0012003c00125320b2c00392c307fe17dc62390fb0fa617340de90c2800f00040d2834f25323da4942806109da1f4c07692e8800b002c8188763128625244a08909101224645978c2d0042001458692b5152a2aac5828a630d5e107416a863303be373459f81cf061232b446083eb0a06115404f872909be0dcc28340058042002c8188763128624246168941165e2e544a4891911462f240028031178226ec014803b000e00645468f33071e15f468a4029a06216ec2a4846300522a8c5268aa1152e29fc5188f810936034c04140318042002c8188763128624246168941165e2e5400280350062000c0038a5b151a09ec07b82d516523ee46d885ef1d4a0cec0eb80d109c237ac28d4031806a10744a08b95129224644048943121240c45518a4d154200c453f8f81131e077c6e6813b14621ca410a8a98806b25045ca8943121240c42dd854908c600a44a4891920621d7c083402181260014009800b20621d8c4a18909185a25344058941172a2f24010803b00320e3c01a8136807740c44a18909185a25045ca894912322a8c5268aa1152e238c7c08dcd025d0086000800500260b2c00590310ec6250c94c834f006200ec57e84ab00422c1a01dc00120621d8c4a08b950006250c4848c2d1292202410592b3131e296451e84dd0fde069443f803b07ae4b0c5ae85f70e0242c41b8862e8077000420e8f6903aa392c0218ac68063000420e8941172a252448c9299154629340a68aa50043353c0ac40138b7615340108548801700040029299006e002c13381e900261ee4175835b0592) (q (ReplayFast.packedGroup 6 0x5ec00182cb0496249c00b80450926387c3a284090212448468740278226004401880890a3e3374009859f0ec6250c5e48791024224249178941172a026452b8af515662bec013803a8113018c093807b805601c635592af01e6042401b81ef19be316c0db822525d2404439c873b0c4d00c60478113024e018c0388011000e35bc3b18cdd128616644848031203901c600180af0d5603e405480ef059203c404480ff07f61fbc065871080c701e40478013022632d4008807100c6147c17580c30139018e0828113196a00440388063160a025406140638026044c65a801100e2018c0038d6f01862bfc85880ea80c7044c65a801100e2028c1908d6f00f6018c6958a3f014a2902051c3610186142204fc02509c1025e04b805702b101c60478079000601c417583610137022c05180d3006d01c608b8071022632d4009809d013604ac061409b80fe026a04eccb5160a2bfc858809f01d5026e061809d0aca026c0768ccc818733743b185991286030c2a44071822e000c16480f90152028c0cf8113196a01c407e83350ca62434080895b1dc903f666e8599020101c605783f900e203f2065cd210195045e00881138f02000a000c3b30001043e6158000821724ec000410982c60002083c4f90001040640d800081ff0bcc00040fd8306000207dc435000103e647b800081ef3d0c000406780ce0002051c0a3000103d68608000818b031400040f3a5320002078d217000103be710800081db12ac00040e7a16a0002071cb1d0001038679b800081bb0cac00040dba186000206ccfb70001035e5e9800081ab3ce4000400d801a0b7a069cd710001033662a80008197209400040c9869e0002063c0c70001030617b8000817b00341a640bb801a06d205cc00d036102de17e8000816b0be400040b1876a0002057c3ad000102b60e48000814f06f400040a1838e0002045c35b000101fe1a8800080f31df4001406982462aba01dc11d00f1008e29586288027016c001c08f0006004c095851f0642019409340138006008c009803b1add008e0478023002701a400980a0801f0004007807f02c60044053870119a602a4045881a8153453400040a78002485c189914c81131c7c293874e8103088c000401380260224001851f00930004837905100924adc17f40138112000c19081270002001c7ae834501021c7c24a85f7048232546808012811301a404480a18256000a044c0690006147c044808e813f28f41a38ab4811301a404480030642019204ec0b5157d026e51f8347156d019600082cb253200dc17b8173058a44fc0f68064811301a4044851f00050226034800301120b441a380d88113022403480031b020d1c5238a310e2628ea044c00100d2262c001875f002236042b28347147e291c518870323f901a60018069011235ba04aca630692291a034c12700060c84044802f1126358a017c00105921fbc94c8037005e44fc20d8bff02fa01a48a64093824e023c046c7ef0b760544623852d0a91022602a8126810f389c89f407d8c02347203dca57069228ea03bc001214e0c62031c3490ae2295a02ac007011d0126000835103ea414483d802b00f60332001c0030229001624585410f4d000e000800307d20012007c0010d46199a005c3e90001000e024800b07be000c00787c92301000e024800b057a0f7c024800300221d8c66e89430b3224245e4879119f601547ad816715690156001804900220f7c3b1894317921e4467d890919ba16640b38aa08017002c047400f8092000c3b1800f1285002e00080050016310c355871d1b7e058a024c08f000a002c016c02d009100c61ef854908c626c485c402d8002485c087401380020d3c18d8bb10abe100470f400b8016023a007c01112122f243c88cfb001e0e3c5568ab5155e18d4636400f954218d4193400b80060f3429d800f05d6000c01683df0ec6250c09380130562002c02a402d801e00143558127255e16ec2fa854901f214ac23f400b801e0bac00180110ec6250c5e4879119ba3d6c0058abe801f023c00780030799003e00787b906c2001c010c5f50b7615348a28186801f0004010895917d21d8c34683df059200ac0078127045616ec2a640218a761074001801111e61e441c3800f07be1d8c4a18909004200b4049800b872e000c0088763128624249178941165e2e5409080050cda00c40318a8b0e7a002c6a087090e1616bc65440638ec6250c484863508de1834093403180ee2a3a016c00107be43040cf901d1ea242e2010c011245e23cc3c88121154a2a8431a89ef0041003e0008005242e0bcc3f78126801316ac2d4848b00620022001c07d0ef21d7c007802d07be4a440018abf0f0e2b82001c75f00fa1de4175802d07be1d8c4a18bc9001e4a44031894d101625045ca86b9000a19b4001886d2301000e00185a502021e3473a83dd1cb2109c2828289067500b60078005053636aa007c00500fa1de4175875f0d7219b40438bc1005a0f7c3b18943128225345e488a3172a2cbc405826b011226bc5558b0514c62a547ad838f0dc6003c16a8d7710f20dec14281d7046d022668989bb17ce40342f1833b0ab20a4c14480cf06160e74213402d80021de438a86ab053631140168cdf1b7e07ec61180c50436086417d4087800a049c041c0010e2a05ec94c82cb1a9e) (ReplayFast.packedGroup 6 0x76434c80091262014c101831503be0fb43af801c8047016c0018009000e019c14188fb032a24c43af8257003610e4011827d00a6076410186991c59008e0018011022a18ec0dd85ad202e30ec4ad895312462e543668fa304660dd42a185311fa50026001808d04fa0d8400481988027000c003806705060cc40ca81df083a23ec1f68d771956226c44c870d0e1e20244b38eb300e607644438699017d0026003803500b60454001800700ce0a0c1018331032a077c20e88fb12620c541f68d771956225c44d88990e1a1c3c5e488a31012259c6f68eb30e52076434c8214800f0454001818b11f6001c13482eb032a008c1418f4b1e5e1a4c009800900060454008836d032a062c31988fb0f02095c00d8439005e16ac2d48029091617c44388110805f000c08a8257031623ec0ca88f3006225642f1847c8053045400885ab0b52128424584e110e217bc08840238006045400880130052002400382eb04d206540c5863311f6023c011820306d21e0412b801b08723bdc61d804112ce25942d5857f10fa2f2494582d9166623b2011c0f3006e01fc16580e71f8e0354022901125d2008a014c1150006002400382eb031623ec13e80130b3e179c3c080308027016c004c003022a00440cc818b11f60654003826900260a0c7978693126200641ee838f05d618cc00481bb078a00bc2d28edb074a3f744af870d0be2202c3fa4025822a45d47ad400980060454008826903320d0c0c588fb05d63d2c34986b912620f741c786330ebe00241d28fdd10da3d3438685e30be225644af816f0aae138441d8ca11016009424384270ca6082433c4009802204541a18f4b1e5e0f741c786330b3216ac2d4854909161294231814312ce25944b5896d1076228c4058b8700de068c3fa8607082e0022009c003032a062c00382070026066401581150022000c0dd88fb04d224c41ee838f05d618cc3b685a50a5e3b6c16e82db074a3f744ac895f0e1a1c3c2f888e9101601ac26f84e10822216c012846908be151405c80e904b9004e0018011022a00bc00382691262004c0cc88fb07ba0e3c1758195031618cc0218203062a04ac0ec8691054600a44ed85f10bde138401285ab02de3d32014c003002206540c58691040623ec134893107ba0bac31989bb041a01d44b385370a6a2264014404380fe0192017c003000e00ae13489310ebe0062009c003000e09a449880130033000c08a88fb003610e48fe401380060454498826911f609f4389875e800f023c0018013003200ac47d8003022a06540c582830d2602bc3f78633012e001c12b801b0872080c66d89151212247c4aa89cd0d9a067c231822d018215248088ccb021a0fec21b8b7e8057026c0474019811e000c009819912621fbc0ca818b0c6623ec0038203062a03cc1f6801905061a4c0ef89cf1136202448c8cdb195a095c3808d4f03b205dc10a82ad0e990066003808b005d004e08a80030126062c47d827d06c2167c2f380310f0236ac001893111f6024c13e8361032a00ac141801304060c5400c401380060a0c47d827d06c206540cc8003022a00440c586931262179c2cf86330026334c3d58cd70dc61b844b38965070e0e6441d8ca1117e03d425289ff1c1619d40cf860702ae2e1c24c80428027000c08a89310bce167c386870f002615bc021401380060454008870f0e1a062c34985e70b3e18cc695905b12b2254c4b2883b117a3acc3d78b6b06ee004c26f404380060454008818b0dc61b84021896512d62f244808e8300a2027a021c11500221b843718eb30f5e13dc2c9854112ba05c440e402b822a0044001893103160d84049827d0b3e23ec2f38031083a0654103802b04060c5410683ed133614dc29a896712ca22645e4905b13ca3a0c72d80250916227c27181e11aee0c3407280bc8063000c08a88fb04ae10e4668402b81521bac030808b0592158c03b871909721b4c1248086803b095c21c87c1168900660cc8003022a00440c586930546077c1f68331139e32ac44b88990e1a24245e489671b9a27947418eb31095004613680038006002c00c83df0021006600c800b000500660478003002200ac00e8571003100760088a3d0d3628d200cc07105dd000e04780190022000c01d805880334974008c0030efa13140828011003a0c84021801901f635bc018851e8033010c00e801100be004428f80190255017e19080d9000602bc06680b51ade035c1b24043803a0044001803b1ade147c02f81268063000c05780c901ae03dc06c819718090076008800b0039009e07b80d906c90076018853b004e044c8cc800300b61d8c4a18bc911ce169429789fd0ace3d9c2b58a3f14821c0c00e40318226009c3b18941172a00440018031008600ec1588063024e01a6079905e80c7018405680d480872b84034911a80770284358810f09ea306c06380e08063044c0138763000600c456c8ae113222abc7eb8adb00b6049400e4031804e00c4008401d92822e544a489190d4e20d400e40318006016c09382cb01e602ac60d905f0b9a02b40708f170215009e0088043011d004e0d1860710f500462628079020a023c0138113002200c4044851f19ba004c2d4876312862f243c88121070e24249178941172a1664031854908c6274401d80dd04d6067c1d086590916047457f403b81e6))) (q (ReplayFast.packedGroup 5 0x9a41ee838f000e38945e488a31eb6217c436837b0daa1c542cc822d00290016001818b001a0a0c0038005001e076434f82eb04d224c4041801b080e00942318549079a16ea007c00f000a1fbc01083cd01e6001c6a78084801f0154002400d800a002603d8006800b000c08a893111f6066413e80090506001413483dd0686406c0a084c2800b000c004828306c209f449888fb0332062c0078203062a001408a801106620fb42f3899b12ce259444c8bc9060a32444f28e5b1d06075c068848b094a181c3268d7c800b000c08a801103320a0c101833112620fb418a818b0a7600343af8257080e076434f8297000a256441d889910fa26c4648814708a603444724005822a0cc41f68e5b1d0600144b3883b113221f47a889b11922114c1e9400580220fb45f38d410009003e00480070192034c1a2871f092a325407180c500fa0f346a789d9097e11d436985f301b5002608a800304fa24c447d8199001e09a4009820302560cb4004901a80270124003400f80060454003827d11f6022c040800e801b000c004c75f0121001e047800d000e049c3eb877d0bf20024034806d00ba1bd42ab91d104610036001818b011e000c00381270efa24c40048269032a1de412b863b175e033c0ec806d0d22080c095804f16863e3a004c127009a023c00387d9024e011c2fc80a901e601843e940078006045400f82eb04d2002400e81bb0b4a14bc009836d000e191c47d81950032095c00d84390c76012c8018c3b062e17c42f7895912b60f8c1f288e91246137c26a86cd0d9606644628191094e12bc00680b30a8a15a4239401f8006004408a88fb0012006400d8439032a095c31d800700ce0a0c00e81bb0b4a14bc009836d0c8e076434c801f0406077c5db8cdb05ae0b6448a891b11ce2f2448f886f0f2e1b343658259094e12bc3fe803309c6151443a8859093e2d8c05d8210803f02bc06480d7004d007608a8003000e23ec0048019003610e4669827d003a004c01d806900c202c437a80ad01c203740858f17003e07da00ec1150006001c00488fb0032006c21c8cd3007e09f200cc7810027023c001893111f6008c009826905d632e44b388990032000c1348009000e23ec083828306fe007401482cb0e35008e00188fb0872004c1348007020e0a0c37487011262002400e806900c202b474e802901ba09bc36992b1004500a600386e900d202b474e86ef00c2002416580ab0a8e02dc13783c10da6008e2898556803b0454001827d0bce439c0cc4013800624c40048007007a00fc101831504fa0d8400981988013016c001802b00b6000c0ca800700ce0a0c47d8023061e) (q (ReplayFast.packedGroup 3 0x36002800c801309f41968432800b00040038039024d000608a800300260614000801106d204ac101800f05d609a4093800511f6062c004878103b20a0c15882570036101c34f83cb01da2594712821d186640343ad82d90e16178c2088557095e119424389b1108e243a009c011001b049c0038109092600342fd85568023000c0038001024e00140bd82cb071603cc8b08017008a07f47088fe520f60c7c2aa81090e8a46540539010801f016c0024001824e001c002805502f6015c1fd801701e6003408482450001003624991f90ab5001600188fb033224c40068283001e09a41758343000a0c5400181150406) (ReplayFast.packedGroup 1 0x4780070016000c003819900021c740028203001a003c0048baf2232057c06f4009822a000c13480090205003e003802d0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454279 : (runProg 6 (evenMask 217) (s2454279,get4 s2454279 0) p2454279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h58 h59 h76 h100 h107 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454279 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3327,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z947,Z3989,Z947,Z947⟩,Z1566,(R u107 Z2419 107)⟩,⟨⟨(R u71 Z312 71),Z3546,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z4064,Z1110,Z1110⟩,(R Z1743 u100 100),Z2639⟩,⟨⟨Z613,Z3762,Z613,Z613⟩,⟨Z1322,Z4150,Z1322,Z1322⟩,(R u7 Z1976 7),Z2806⟩,⟨⟨(R Z786 u76 76),Z3908,(R Z786 u76 76),(R Z786 u76 76)⟩,(R Z1453 u61 61),Z2283,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3386,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z998,Z4010,Z998,Z998⟩,Z1601,Z2471⟩,⟨⟨(R u1 Z385 1),Z3589,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1150 71),Z4083,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1822,Z2667⟩,⟨⟨(R u6 Z653 6),Z3805,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1375,Z2013,(R u120 Z2839 120)⟩,⟨⟨Z847,Z3927,Z847,Z847⟩,Z1496,Z2333,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3443,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1035,(R Z4027 u76 76),Z1035,Z1035⟩,Z1629,(R u57 Z2505 57)⟩,⟨⟨Z453,Z3629,Z453,Z453⟩,⟨(R u120 Z1198 120),(R Z4102 u100 100),(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R Z1900 u69 69),Z2706⟩,⟨⟨(R u7 Z695 7),Z3858,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1391,Z2126,(R u120 Z2899 120)⟩,⟨⟨Z880,Z3948,Z880,Z880⟩,Z1520,Z2359,Z3270⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3500,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1073 6),Z4046,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1687 u105 105) u113 113),Z2586⟩,⟨⟨Z528,Z3703,Z528,Z528⟩,⟨Z1269,Z4122,Z1269,Z1269⟩,(R u70 Z1940 70),Z2770⟩,⟨⟨(R u71 Z730 71),Z3880,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1419,(R u44 Z2234 44),Z3070⟩,⟨⟨Z913,Z3973,Z913,Z913⟩,Z1540,Z2381,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3335,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z952,Z3993,Z952,Z952⟩,Z1571,(R u107 Z2427 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3559,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1120 7),Z4069,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1749,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z628 u69 69),Z3776,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1346 u59 59),Z4155,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1988 71),Z2820⟩,⟨⟨(R u1 Z798 1),Z3913,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1482,(R Z2297 u61 61),Z3172⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3412,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1002,Z4014,Z1002,Z1002⟩,Z1610,(R Z2483 u108 108)⟩,⟨⟨(R u65 Z399 65),Z3596,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1156 71),Z4088,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1863,(R u120 Z2678 120)⟩,⟨⟨(R u70 Z667 70),Z3817,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1379,(R u120 Z2045 120),Z2849⟩,⟨⟨Z856,Z3934,Z856,Z856⟩,Z1502,Z2337,Z3231⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3458,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1051 u69 69),Z4032,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1637,Z2542⟩,⟨⟨(R Z468 u76 76),Z3652,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u120 Z1207 120),(R Z4107 u100 100),(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1905,Z2719⟩,⟨⟨(R u7 Z703 7),Z3862,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1395,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u120 Z2904 120)⟩,⟨⟨Z889,Z3953,Z889,Z889⟩,Z1526,Z2363,Z3277⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3509,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1079,Z4050,Z1079,Z1079⟩,Z1701,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u44 Z543 44),Z3710,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R Z1293 u58 58),Z4135,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1947 70),(R u120 Z2780 120)⟩,⟨⟨Z745,Z3884,Z745,Z745⟩,(R Z1426 u76 76),(R u44 Z2238 44),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z924,Z3977,Z924,Z924⟩,Z1545,Z2386,(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z974,Z4000,Z974,Z974⟩,Z1581,(R u44 Z2442 44)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3568,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1127 7),Z4074,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u107 Z1783 107),Z2650⟩,⟨⟨(R u6 Z638 6),Z3783,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1354,Z4160,Z1354,Z1354⟩,(R u71 Z1997 71),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z809 1),Z3917,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1486,(R Z2302 u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3418,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1019,(R Z4018 u76 76),Z1019,Z1019⟩,Z1616,(R Z2487 u108 108)⟩,⟨⟨Z424,Z3610,Z424,Z424⟩,⟨Z1168,Z4093,Z1168,Z1168⟩,(R Z1874 u5 5),(R u120 Z2686 120)⟩,⟨⟨(R u70 Z674 70),Z3825,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1383,(R u57 Z2072 57),(R u120 Z2888 120)⟩,⟨⟨Z866,Z3938,Z866,Z866⟩,Z1510,Z2345,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3472,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1056 u69 69),(R Z4036 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1647 1),(R Z2562 u58 58)⟩,⟨⟨Z477,Z3670,Z477,Z477⟩,⟨(R u57 Z1225 57),(R Z4112 u100 100),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1915 6),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3868,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1403,(R (R Z2168 u105 105) u122 122),(R u120 Z2909 120)⟩,⟨⟨Z896,Z3958,Z896,Z896⟩,Z1531,Z2368,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3517,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1093 70),Z4055,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1715,Z2607⟩,⟨⟨Z592,Z3735,Z592,Z592⟩,⟨Z1307,Z4140,Z1307,Z1307⟩,Z1952,(R u120 Z2790 120)⟩,⟨⟨Z752,Z3889,Z752,Z752⟩,Z1431,(R u44 Z2242 44),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z929,Z3981,Z929,Z929⟩,Z1550,Z2398,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,Z4004,Z978,Z978⟩,Z1585,Z2464⟩,⟨⟨(R u1 Z376 1),Z3575,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1142 71),(R Z4078 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u44 Z1801 44),Z2657⟩,⟨⟨(R u6 Z647 6),Z3789,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4167,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z2003 71),(R u120 Z2835 120)⟩,⟨⟨(R u65 Z824 65),Z3923,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1491,Z2329,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3433,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1028 u5 5),(R Z4023 u76 76),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1620,(R u57 Z2497 57)⟩,⟨⟨Z434,Z3616,Z434,Z434⟩,⟨Z1191,Z4097,Z1191,Z1191⟩,Z1881,Z2700⟩,⟨⟨Z682,Z3837,Z682,Z682⟩,Z1387,(R Z2086 u43 43),(R u120 Z2894 120)⟩,⟨⟨Z873,(R Z3943 u76 76),Z873,Z873⟩,Z1516,Z2355,Z3264⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3488,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1065 6),Z4041,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1661,(R Z2567 u58 58)⟩,⟨⟨(R u107 Z513 107),Z3689,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u57 Z1232 57),Z4117,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1925 6),Z2759⟩,⟨⟨(R u71 Z723 71),Z3876,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1410,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u57 Z2927 57)⟩,⟨⟨Z902,Z3965,Z902,Z902⟩,Z1535,Z2374,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3524,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1100 70),Z4060,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1727,(R Z2618 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3746,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4145,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1968 7),(R u120 Z2794 120)⟩,⟨⟨Z761,(R Z3903 u76 76),Z761,Z761⟩,Z1442,Z2277,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z937,Z3985,Z937,Z937⟩,Z1561,(R u107 Z2414 107),Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3328,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z948,Z3990,Z948,Z948⟩,Z1567,(R u107 Z2420 107)⟩,⟨⟨(R u71 Z313 71),Z3547,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1113 7),(R Z4065 u100 100),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1744,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z618,Z3763,Z618,Z618⟩,⟨Z1336,Z4151,Z1336,Z1336⟩,(R u7 Z1977 7),Z2817⟩,⟨⟨(R Z787 u76 76),Z3909,(R Z787 u76 76),(R Z787 u76 76)⟩,(R Z1454 u61 61),Z2287,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3388,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z999,Z4011,Z999,Z999⟩,Z1602,Z2475⟩,⟨⟨(R u1 Z386 1),Z3591,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1152 71),Z4084,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1854,(R u120 Z2674 120)⟩,⟨⟨Z656,Z3806,Z656,Z656⟩,Z1376,(R Z2034 u56 56),(R u120 Z2840 120)⟩,⟨⟨Z849,Z3929,Z849,Z849⟩,Z1497,Z2334,Z3211⟩⟩,⟨⟨⟨Z161,Z3445,Z161,Z161⟩,⟨Z1037,(R Z4029 u76 76),Z1037,Z1037⟩,Z1634,(R u57 Z2506 57)⟩,⟨⟨Z454,Z3632,Z454,Z454⟩,⟨Z1200,(R Z4104 u100 100),Z1200,Z1200⟩,(R Z1901 u69 69),Z2707⟩,⟨⟨(R u7 Z697 7),Z3859,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1392,(R u44 Z2130 44),(R u120 Z2901 120)⟩,⟨⟨Z882,Z3949,Z882,Z882⟩,Z1522,Z2360,Z3271⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3501,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1074 6),Z4047,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1693,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z529,Z3706,Z529,Z529⟩,⟨Z1274,Z4132,Z1274,Z1274⟩,(R u70 Z1941 70),Z2771⟩,⟨⟨(R u71 Z732 71),Z3881,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1422 u76 76),(R u44 Z2235 44),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z916,Z3974,Z916,Z916⟩,Z1541,Z2382,(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3339,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z964,Z3994,Z964,Z964⟩,Z1572,Z2432⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3563,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1122 7),Z4070,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1752,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z630 u69 69),Z3778,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1347 u59 59),Z4156,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1991 71),Z2821⟩,⟨⟨(R u1 Z802 1),Z3914,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1483,(R Z2299 u61 61),Z3173⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3413,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1003,(R Z4015 u76 76),Z1003,Z1003⟩,Z1612,(R Z2484 u108 108)⟩,⟨⟨(R u65 Z405 65),Z3602,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1158,Z4089,Z1158,Z1158⟩,Z1864,(R u120 Z2680 120)⟩,⟨⟨(R u70 Z668 70),Z3820,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1380,(R u120 Z2051 120),Z2850⟩,⟨⟨Z858,Z3935,Z858,Z858⟩,Z1505,Z2339,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3463,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1053 u69 69),Z4033,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1638,Z2545⟩,⟨⟨(R Z469 u76 76),Z3661,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1210,(R Z4108 u100 100),Z1210,Z1210⟩,(R u6 Z1909 6),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3863,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1400,(R (R Z2165 u105 105) u108 108),(R u120 Z2906 120)⟩,⟨⟨Z892,(R Z3955 u100 100),Z892,Z892⟩,Z1528,Z2365,Z3280⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3510,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1086 70),(R Z4051 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1705,(R Z2593 u122 122)⟩,⟨⟨Z548,Z3725,Z548,Z548⟩,⟨(R Z1294 u58 58),Z4137,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1949 70),(R u120 Z2782 120)⟩,⟨⟨Z746,Z3885,Z746,Z746⟩,(R Z1427 u76 76),(R u44 Z2239 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z925,Z3978,Z925,Z925⟩,Z1546,Z2390,(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z975,Z4001,Z975,Z975⟩,Z1582,(R u44 Z2448 44)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3570,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1129 7),Z4075,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u107 Z1786 107),Z2651⟩,⟨⟨(R u6 Z641 6),Z3784,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1356,Z4161,Z1356,Z1356⟩,(R u71 Z1999 71),(R Z2830 u56 56)⟩,⟨⟨(R u1 Z811 1),Z3918,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1487,(R u125 Z2305 125),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3424,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1022,(R Z4019 u76 76),Z1022,Z1022⟩,Z1617,(R u57 Z2490 57)⟩,⟨⟨Z425,Z3613,Z425,Z425⟩,⟨Z1174,Z4094,Z1174,Z1174⟩,(R Z1875 u5 5),Z2688⟩,⟨⟨(R u70 Z676 70),Z3830,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1384,(R u57 Z2074 57),(R u120 Z2889 120)⟩,⟨⟨Z868,Z3939,Z868,Z868⟩,Z1511,Z2346,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3477,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1057,Z4037,Z1057,Z1057⟩,(R u1 Z1649 1),(R Z2563 u58 58)⟩,⟨⟨Z480,Z3677,Z480,Z480⟩,⟨(R u57 Z1226 57),Z4114,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1921 6),(R Z2749 u113 113)⟩,⟨⟨(R u71 Z717 71),Z3873,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1405,(R (R Z2169 u108 108) u122 122),(R u120 Z2910 120)⟩,⟨⟨Z897,Z3961,Z897,Z897⟩,Z1532,Z2369,Z3296⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3519,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1095 70),Z4056,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1716,Z2613⟩,⟨⟨Z596,Z3737,Z596,Z596⟩,⟨Z1309,Z4141,Z1309,Z1309⟩,Z1958,(R u120 Z2791 120)⟩,⟨⟨Z755,Z3897,Z755,Z755⟩,Z1434,(R u44 Z2243 44),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z931,Z3982,Z931,Z931⟩,Z1552,(R Z2404 u43 43),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,Z4005,Z982,Z982⟩,Z1586,Z2465⟩,⟨⟨(R u1 Z377 1),Z3577,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1144 71),Z4079,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u44 Z1810 44),Z2661⟩,⟨⟨(R u6 Z648 6),Z3792,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2004 71),(R u120 Z2836 120)⟩,⟨⟨(R u65 Z830 65),Z3924,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1492,Z2330,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3434,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1031,(R Z4024 u76 76),Z1031,Z1031⟩,Z1621,(R u57 Z2499 57)⟩,⟨⟨Z437,Z3619,Z437,Z437⟩,⟨(R u120 Z1193 120),Z4099,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1883,Z2701⟩,⟨⟨Z686,Z3839,Z686,Z686⟩,Z1388,Z2117,(R u120 Z2895 120)⟩,⟨⟨Z875,(R Z3944 u76 76),Z875,Z875⟩,Z1517,Z2356,Z3265⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3491,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1067 6),Z4042,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1670 65),Z2579⟩,⟨⟨(R u107 Z516 107),Z3690,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u57 Z1234 57),Z4118,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1926,Z2760⟩,⟨⟨(R u71 Z726 71),Z3877,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1412,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u57 Z2928 57)⟩,⟨⟨Z903,Z3967,Z903,Z903⟩,Z1537,Z2377,Z3300⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3531,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1102 70),Z4061,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1736,(R Z2619 u59 59)⟩,⟨⟨Z607,Z3749,Z607,Z607⟩,⟨(R (R Z1319 u89 89) u122 122),Z4146,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1971 7),Z2796⟩,⟨⟨Z769,(R Z3904 u76 76),Z769,Z769⟩,(R Z1450 u61 61),Z2278,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z939,Z3986,Z939,Z939⟩,Z1562,(R u107 Z2415 107),Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3331,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z950,(R Z3991 u100 100),Z950,Z950⟩,Z1569,(R u107 Z2421 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3548,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1116 7),Z4066,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1745 u100 100),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z622,Z3771,Z622,Z622⟩,⟨(R Z1344 u59 59),Z4152,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1978 7),Z2818⟩,⟨⟨Z792,Z3911,Z792,Z792⟩,(R Z1475 u89 89),Z2289,(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3390,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1000,Z4012,Z1000,Z1000⟩,Z1607,Z2476⟩,⟨⟨Z391,Z3593,Z391,Z391⟩,⟨(R u71 Z1153 71),Z4085,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1857,Z2675⟩,⟨⟨(R u70 Z661 70),Z3810,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1377,Z2039,(R u120 Z2841 120)⟩,⟨⟨Z850,Z3930,Z850,Z850⟩,Z1499,Z2335,Z3220⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3446,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1041,(R Z4030 u76 76),Z1041,Z1041⟩,Z1635,Z2511⟩,⟨⟨Z457,Z3635,Z457,Z457⟩,⟨(R u120 Z1202 120),(R Z4105 u100 100),(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1902 u69 69),Z2710⟩,⟨⟨(R u7 Z700 7),Z3860,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1393,(R Z2142 u58 58),(R u120 Z2902 120)⟩,⟨⟨Z884,Z3951,Z884,Z884⟩,Z1523,Z2361,Z3274⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3505,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1076 6),Z4048,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1696,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u44 Z537 44),Z3707,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R Z1291 u58 58),Z4133,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1944 70),(R Z2776 u56 56)⟩,⟨⟨Z735,Z3882,Z735,Z735⟩,(R Z1424 u76 76),(R u44 Z2236 44),Z3096⟩,⟨⟨Z919,Z3975,Z919,Z919⟩,Z1543,Z2384,(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3341,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z972,Z3997,Z972,Z972⟩,Z1578,Z2435⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3564,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1124 7),Z4071,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1758,Z2647⟩,⟨⟨Z633,Z3780,Z633,Z633⟩,⟨(R Z1348 u59 59),Z4157,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1993 71),Z2823⟩,⟨⟨(R u1 Z804 1),(R Z3915 u100 100),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1484,(R Z2300 u61 61),Z3178⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3415,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1004,(R Z4016 u76 76),Z1004,Z1004⟩,Z1613,Z2485⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3603,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1163,(R Z4090 u100 100),Z1163,Z1163⟩,Z1866,Z2682⟩,⟨⟨(R u70 Z670 70),Z3823,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1381,(R Z2059 u100 100),Z2858⟩,⟨⟨Z860,Z3936,Z860,Z860⟩,Z1508,Z2341,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3469,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1054 u69 69),Z4034,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1639,Z2548⟩,⟨⟨(R Z471 u76 76),Z3663,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u57 Z1220 57),(R Z4110 u100 100),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1912 6),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3864,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1401,(R (R (R Z2166 u105 105) u108 108) u122 122),(R u120 Z2907 120)⟩,⟨⟨Z894,(R Z3956 u100 100),Z894,Z894⟩,Z1529,Z2366,Z3283⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3512,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1089 70),Z4052,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1707,Z2594⟩,⟨⟨Z580,Z3732,Z580,Z580⟩,⟨(R Z1295 u58 58),Z4138,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1950 70),(R u120 Z2783 120)⟩,⟨⟨Z749,Z3886,Z749,Z749⟩,Z1428,(R u44 Z2240 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z926,(R Z3979 u76 76),Z926,Z926⟩,Z1547,Z2392,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,Z4002,Z976,Z976⟩,Z1583,Z2459⟩,⟨⟨(R u1 Z370 1),Z3572,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1130 7),Z4076,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u107 Z1789 107),Z2655⟩,⟨⟨(R u6 Z642 6),Z3786,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1365,Z4165,Z1365,Z1365⟩,(R u71 Z2000 71),(R u120 Z2833 120)⟩,⟨⟨Z814,Z3921,Z814,Z814⟩,Z1488,(R u125 Z2318 125),(R Z3182 u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3425,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1025 u5 5),(R (R Z4020 u76 76) u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1618,(R u57 Z2493 57)⟩,⟨⟨Z431,Z3614,Z431,Z431⟩,⟨(R Z1186 u56 56),Z4095,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1879,(R u120 Z2691 120)⟩,⟨⟨(R u70 Z677 70),Z3833,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1385,(R u57 Z2081 57),(R u120 Z2890 120)⟩,⟨⟨Z870,Z3940,Z870,Z870⟩,Z1512,Z2348,(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3483,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1060 6),Z4039,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1655 1),(R Z2565 u58 58)⟩,⟨⟨(R Z496 u43 43),Z3680,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u57 Z1229 57),Z4115,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1923 6),Z2753⟩,⟨⟨(R u71 Z720 71),Z3874,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1406,(R u107 Z2214 107),(R u120 Z2911 120)⟩,⟨⟨Z898,Z3963,Z898,Z898⟩,Z1533,Z2371,Z3297⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3521,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1097 70),Z4057,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1724,(R Z2615 u59 59)⟩,⟨⟨Z599,Z3739,Z599,Z599⟩,⟨Z1312,Z4142,Z1312,Z1312⟩,(R u7 Z1962 7),(R u120 Z2792 120)⟩,⟨⟨Z758,Z3899,Z758,Z758⟩,Z1439,(R u44 (R Z2245 u43 43) 44),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z933,Z3983,Z933,Z933⟩,Z1553,(R u107 Z2409 107),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,Z4006,Z984,Z984⟩,Z1587,Z2469⟩,⟨⟨(R u1 Z379 1),Z3579,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1146 71),Z4081,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u44 Z1813 44),Z2662⟩,⟨⟨(R u6 Z650 6),Z3801,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1373 u123 123),Z2005,(R u120 Z2837 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3925,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1493,Z2331,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3437,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z4025 u76 76),Z1032,Z1032⟩,Z1625,(R u57 Z2502 57)⟩,⟨⟨Z440,Z3620,Z440,Z440⟩,⟨Z1194,Z4100,Z1194,Z1194⟩,Z1884,Z2703⟩,⟨⟨(R u7 Z688 7),Z3841,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1389,(R u44 Z2121 44),(R u120 Z2896 120)⟩,⟨⟨Z876,Z3945,Z876,Z876⟩,Z1518,Z2357,Z3267⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3495,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1069 6),Z4043,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1673 65),Z2580⟩,⟨⟨(R u107 Z519 107),Z3697,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u57 Z1235 57),Z4120,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1935 70),Z2761⟩,⟨⟨(R u71 Z727 71),Z3878,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1414,(R (R (R u107 Z2221 107) u108 108) u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z905,Z3969,Z905,Z905⟩,Z1538,Z2379,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3534,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1103 70),Z4062,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1741 u100 100),(R Z2620 u59 59)⟩,⟨⟨Z609,Z3756,Z609,Z609⟩,⟨(R (R Z1320 u89 89) u122 122),Z4147,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1973 7),Z2797⟩,⟨⟨Z775,Z3905,Z775,Z775⟩,(R Z1451 u61 61),Z2280,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z942,Z3987,Z942,Z942⟩,Z1563,Z2416,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3333,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z951,(R Z3992 u100 100),Z951,Z951⟩,Z1570,(R u107 Z2425 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3550,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1118 7),Z4068,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1746,(R Z2643 u113 113)⟩,⟨⟨(R Z627 u69 69),Z3775,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1345 u59 59),Z4153,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1979,Z2819⟩,⟨⟨(R u1 Z795 1),Z3912,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,Z2294,Z3158⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3410,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1001,Z4013,Z1001,Z1001⟩,Z1609,(R Z2482 u108 108)⟩,⟨⟨(R u65 Z396 65),Z3595,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1155 71),Z4087,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1860,Z2677⟩,⟨⟨(R u70 Z664 70),Z3816,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1378,(R u120 Z2040 120),Z2845⟩,⟨⟨Z854,Z3933,Z854,Z854⟩,Z1500,Z2336,Z3221⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3454,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1043,(R Z4031 u76 76),Z1043,Z1043⟩,Z1636,Z2541⟩,⟨⟨Z466,Z3645,Z466,Z466⟩,⟨(R u120 Z1204 120),(R Z4106 u100 100),(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R Z1903 u69 69),Z2713⟩,⟨⟨(R u7 Z701 7),Z3861,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1394,Z2161,(R u120 Z2903 120)⟩,⟨⟨Z886,Z3952,Z886,Z886⟩,Z1525,Z2362,Z3276⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3508,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1077 6),Z4049,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1699,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u44 Z540 44),Z3708,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R Z1292 u58 58),Z4134,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1946 70),(R Z2777 u56 56)⟩,⟨⟨Z739,Z3883,Z739,Z739⟩,(R Z1425 u76 76),(R u44 Z2237 44),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z921,Z3976,Z921,Z921⟩,Z1544,Z2385,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,Z3999,Z973,Z973⟩,Z1579,(R u44 Z2436 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3566,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1126 7),Z4072,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1768 u43 43),Z2649⟩,⟨⟨(R u6 Z635 6),Z3782,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1353,Z4159,Z1353,Z1353⟩,(R u71 Z1994 71),Z2824⟩,⟨⟨(R u1 Z806 1),(R Z3916 u100 100),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1485,(R Z2301 u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3417,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1013,(R Z4017 u76 76),Z1013,Z1013⟩,Z1614,(R Z2486 u108 108)⟩,⟨⟨Z421,Z3606,Z421,Z421⟩,⟨Z1164,Z4091,Z1164,Z1164⟩,Z1869,(R u120 Z2684 120)⟩,⟨⟨(R u70 Z673 70),Z3824,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1382,(R u57 Z2070 57),(R u120 Z2887 120)⟩,⟨⟨Z863,Z3937,Z863,Z863⟩,Z1509,Z2343,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3470,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1055 u69 69),Z4035,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1640,Z2554⟩,⟨⟨Z474,Z3668,Z474,Z474⟩,⟨(R u57 Z1223 57),(R Z4111 u100 100),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1914 6),(R Z2725 u61 61)⟩,⟨⟨Z709,Z3866,Z709,Z709⟩,Z1402,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u120 Z2908 120)⟩,⟨⟨Z895,Z3957,Z895,Z895⟩,Z1530,Z2367,(R Z3289 u56 56)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3515,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1091 70),Z4054,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1710,Z2601⟩,⟨⟨Z590,Z3733,Z590,Z590⟩,⟨Z1306,Z4139,Z1306,Z1306⟩,(R u70 Z1951 70),Z2786⟩,⟨⟨Z751,Z3887,Z751,Z751⟩,Z1430,(R u44 Z2241 44),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z928,(R Z3980 u76 76),Z928,Z928⟩,Z1549,Z2396,(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,Z4003,Z977,Z977⟩,Z1584,Z2463⟩,⟨⟨(R u1 Z373 1),Z3574,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1139 71),Z4077,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1795 u100 100),Z2656⟩,⟨⟨(R u6 Z644 6),Z3787,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4166,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z2002 71),(R u120 Z2834 120)⟩,⟨⟨(R u65 Z821 65),Z3922,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1490,(R Z2324 u105 105),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3432,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1027 u5 5),(R Z4021 u76 76),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1619,(R u57 Z2496 57)⟩,⟨⟨Z433,Z3615,Z433,Z433⟩,⟨(R Z1187 u56 56),Z4096,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1880,(R Z2697 u100 100)⟩,⟨⟨(R u70 Z679 70),Z3835,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1386,(R u57 Z2083 57),(R u120 Z2891 120)⟩,⟨⟨Z872,Z3942,Z872,Z872⟩,Z1513,Z2351,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3486,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1063 6),Z4040,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1659 1),(R Z2566 u58 58)⟩,⟨⟨Z512,Z3682,Z512,Z512⟩,⟨(R u57 Z1231 57),Z4116,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1924 6),Z2758⟩,⟨⟨(R u71 Z721 71),Z3875,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1408,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u57 Z2926 57)⟩,⟨⟨Z900,Z3964,Z900,Z900⟩,Z1534,Z2372,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3522,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1099 70),Z4058,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1725,(R Z2616 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3742,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4144,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1967 7),(R u120 Z2793 120)⟩,⟨⟨Z760,Z3902,Z760,Z760⟩,Z1440,Z2276,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z935,Z3984,Z935,Z935⟩,Z1555,(R u107 Z2413 107),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z995,Z4009,Z995,Z995⟩,Z1596,Z2470⟩,⟨⟨(R u1 Z383 1),Z3582,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1148 71),Z4082,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u44 Z1814 44),Z2663⟩,⟨⟨(R u6 Z651 6),Z3803,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1374 u89 89) u123 123),Z2011,(R u120 Z2838 120)⟩,⟨⟨Z845,Z3926,Z845,Z845⟩,Z1494,Z2332,Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3441,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1034,(R Z4026 u76 76),Z1034,Z1034⟩,Z1627,(R u57 Z2503 57)⟩,⟨⟨Z443,Z3625,Z443,Z443⟩,⟨(R u120 Z1196 120),Z4101,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1890,Z2704⟩,⟨⟨(R u7 Z694 7),Z3854,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1390,Z2124,(R u120 Z2897 120)⟩,⟨⟨Z878,Z3947,Z878,Z878⟩,Z1519,Z2358,Z3268⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3498,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1071 6),Z4045,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1679 65),Z2583⟩,⟨⟨(R Z521 u76 76),Z3701,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1237,Z4121,Z1237,Z1237⟩,(R u70 Z1938 70),Z2762⟩,⟨⟨(R u71 Z729 71),Z3879,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1416,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3052⟩,⟨⟨Z907,Z3970,Z907,Z907⟩,Z1539,Z2380,Z3302⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3545,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,Z4063,Z1105,Z1105⟩,(R Z1742 u100 100),Z2627⟩,⟨⟨Z610,Z3757,Z610,Z610⟩,⟨(R Z1321 u122 122),Z4148,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1974 7),Z2804⟩,⟨⟨Z781,Z3907,Z781,Z781⟩,(R Z1452 u61 61),Z2281,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z945,Z3988,Z945,Z945⟩,Z1565,Z2418,Z3325⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454279 ok2454279)
