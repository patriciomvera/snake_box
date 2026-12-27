import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2476684 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 974899) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875298467) (lf 17046683655) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705583) (lf 9224371956933029675162)) (node (node (lf 1187857) (lf 17114833147) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 16643981352) (lf 16040452263) (lf 16040452263)) (lf 1026930679425286276) (lf 7181492323)) (node (node (lf 3246879176145877762056) (lf 3162371) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 4353710855362368126998) (lf 14630469716) (lf 4353710855362368126998) (lf 4353710855362368126998)) (lf 1679437) (lf 66527500509225)) (node (node (lf 12819112095) (lf 327685) (lf 12819112095) (lf 12819112095)) (lf 105016045559979) (lf 1761367) (lf 9298240007368015970476))) (node (node (node (lf 1122437) (lf 8523817079) (lf 1122437) (lf 1122437)) (node (lf 3837174995301750308872) (lf 688145) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 140200551866551) (lf 139103053766861)) (node (node (lf 14161191059) (lf 68726725247036) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328720) (lf 139650057355316) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 118211393151171) (lf 130307497435301)) (node (node (lf 1269787) (lf 3211535) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 125358956118106) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1695823) (lf 1117024664621449416)) (node (node (lf 106113677910169) (lf 14630821978) (lf 106113677910169) (lf 106113677910169)) (lf 1548349) (lf 9076798002144061571270) (lf 69826438291503))) (node (node (node (lf 900799099506311300) (lf 17114783927) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1053944578930204834) (lf 16912449553) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 292766964886405152) (lf 14967038159)) (node (node (lf 99516339626131) (lf 17114816703) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550856883) (lf 12482936890) (lf 12550856883) (lf 12550856883)) (lf 114912455614661) (lf 131407277777095)) (node (node (lf 981886983952629915) (lf 3227943) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279136281) (lf 138553901154406) (lf 66524279136281) (lf 66524279136281)) (lf 12396576851988690042896) (lf 62129722712141)) (node (node (lf 12013887651) (lf 1187975) (lf 12013887651) (lf 12013887651)) (lf 95507501207548606221221916) (lf 66526426767385) (lf 140203773452495))) (node (node (node (lf 918828892453732484) (lf 16712016089) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906349229) (lf 131951596797976) (lf 15906349229) (lf 15906349229)) (lf 14161600707) (lf 14966988961)) (node (node (lf 118208171548823) (lf 2089209) (lf 118208171548823) (lf 118208171548823)) (node (lf 270245118056103956) (lf 128655746220096) (lf 270245118056103956) (lf 270245118056103956)) (lf 8560262142083443769480) (lf 57731273498665)) (node (node (lf 12684894365) (lf 3309923) (lf 12684894365) (lf 12684894365)) (lf 136902151184567) (lf 6107619411) (lf 139104396091627)) (node (node (lf 810742502000967812) (lf 1106004) (lf 810742502000967812) (lf 810742502000967812)) (lf 139100905971869) (lf 4501428942933745811482) (lf 16175194349)))) (node (node (node (node (lf 1204359) (lf 811091) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 327697) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 96111964126363120197550110) (lf 1810525)) (node (node (lf 663569) (lf 17114816747) (lf 663569) (lf 663569)) (node (lf 35737416622121) (lf 102266661453876) (lf 35737416622121) (lf 35737416622121)) (lf 56629748359235) (lf 7181459491)) (node (node (lf 119307280507029) (lf 3227907) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107957927) (lf 16107044948) (lf 101717107957927) (lf 101717107957927)) (lf 7315497029) (lf 136905372803303)) (node (node (lf 12819095703) (lf 12214255621) (lf 12819095703) (lf 12819095703)) (lf 103916399648923) (lf 4353854988144777773078) (lf 69826572574827))) (node (node (node (lf 73735) (lf 8523800679) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 14630469649) (lf 102816082665643) (lf 102816082665643)) (lf 140200551833759) (lf 1135028616763637916)) (node (node (lf 12013756563) (lf 16980484285) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 12214501430) (lf 3691421747) (lf 3691421747)) (lf 7896134315035445444742) (lf 129757741613220)) (node (node (lf 87421711769747) (lf 3326223) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653869361651826838) (lf 136354072559706) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7449862223) (lf 131407546245323)) (node (node (lf 10805813401) (lf 15436128358) (lf 10805813401) (lf 10805813401)) (lf 33539064504365) (lf 9076798002144061472918) (lf 132507192090831))) (node (node (node (lf 630813) (lf 9372063017957162926262) (lf 630813) (lf 630813)) (node (lf 7315267629) (lf 10200875032) (lf 7315267629) (lf 7315267629)) (lf 12953575585) (lf 17114587295)) (node (node (lf 810733704834072708) (lf 17114718431) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550824083) (lf 126456320278586) (lf 12550824083) (lf 12550824083)) (lf 128107132035271) (lf 135805726941351)) (node (node (lf 6241361947) (lf 3211569) (lf 6241361947) (lf 6241361947)) (node (lf 31339638497305) (lf 138554169589866) (lf 31339638497305) (lf 31339638497305)) (lf 14027448521) (lf 59930565189677)) (node (node (lf 55528088969251) (lf 1105960) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472891) (lf 136903762043081) (lf 8855513644349823500462))) (node (node (node (lf 647215) (lf 1121531562716496056) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 12080021544) (lf 4228259887) (lf 4228259887)) (lf 46734143692867) (lf 14832836769)) (node (node (lf 118209782145171) (lf 2089153) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996995733) (lf 139650862661696) (lf 103915996995733) (lf 103915996995733)) (lf 120410416455883) (lf 66527500755017)) (node (node (lf 8117414157133615939732) (lf 3309935) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 14698569923) (lf 130307900350669)) (node (node (lf 1368103) (lf 15301640199) (lf 1368103) (lf 1368103)) (lf 9298023808194401632412) (lf 122610379350171) (lf 132507192074417)))) (node (node (node (node (lf 1597587) (lf 2056439) (lf 1597587) (lf 1597587)) (node (lf 31339370061863) (lf 12214255633) (lf 31339370061863) (lf 31339370061863)) (lf 140200686117051) (lf 68725718605901)) (node (node (lf 1712273) (lf 16846250171) (lf 1712273) (lf 1712273)) (node (lf 62126769446957) (lf 117659824472116) (lf 62126769446957) (lf 62126769446957)) (lf 56630687883331) (lf 59930162274341)) (node (node (lf 119307280490633) (lf 3211529) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802505339063) (lf 119861129461846) (lf 135802505339063) (lf 135802505339063)) (lf 14832738507) (lf 132506789388489)) (node (node (lf 1318945) (lf 12885426181) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 119311441748119) (lf 69826572574799))) (node (node (node (lf 1122439) (lf 7986798647) (lf 1122439) (lf 1122439)) (node (lf 129205167038635) (lf 15435874321) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751483038) (lf 69825364451359)) (node (node (lf 46730922074131) (lf 572024230805094494) (lf 46730922074131) (lf 46730922074131)) (node (lf 3959873587) (lf 126456051843126) (lf 3959873587) (lf 3959873587)) (lf 8486466157489704943750) (lf 61029808365607)) (node (node (lf 120407060603027) (lf 3277083) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772813353) (lf 128658162139236) (lf 31339772813353) (lf 31339772813353)) (lf 13893198023) (lf 1126030764565946570)) (node (node (lf 1335331) (lf 16107217008) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 66526426882133) (lf 132507192058031))) (node (node (node (lf 1417361) (lf 66528373047352) (lf 1417361) (lf 1417361)) (node (lf 11611234469) (lf 105563317338136) (lf 11611234469) (lf 11611234469)) (lf 12953559201) (lf 140202699612367)) (node (node (lf 47832446984211) (lf 140204310257855) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339638579221) (lf 138550948364346) (lf 31339638579221) (lf 31339638579221)) (lf 119311039013061) (lf 1071984270166769830)) (node (node (lf 4093878293) (lf 3277119) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023593) (lf 139654083887216) (lf 66524816023593) (lf 66524816023593)) (lf 16174948557) (lf 62129722662989)) (node (node (lf 55528894308389) (lf 12214919222) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021037) (lf 14564270233) (lf 62129856946281))) (node (node (node (lf 1695889) (lf 8389615707) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 13422362664) (lf 11879702699) (lf 11879702699)) (lf 55531042054213) (lf 1777873)) (node (node (lf 7896026202252887867526) (lf 2072817) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103915996881045) (lf 125357748158536) (lf 103915996881045) (lf 103915996881045)) (lf 129207314784459) (lf 62129454227529)) (node (node (lf 6375612447) (lf 3219847) (lf 6375612447) (lf 6375612447)) (lf 1116994424628740248) (lf 51133264076821) (lf 139104396091621)) (node (node (lf 56628540153895) (lf 15704342535) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244535) (lf 121510733373595) (lf 16175177905)))) (node (node (node (node (lf 73733) (lf 2056371) (lf 73733) (lf 73733)) (node (lf 3837174995301750325284) (lf 12885426193) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200686117039) (lf 12839352759550854397980)) (node (node (lf 3422724115) (lf 68727664902236) (lf 3422724115) (lf 3422724115)) (node (lf 132503030849709) (lf 128654940913716) (lf 132503030849709) (lf 132503030849709)) (lf 127007083520195) (lf 486445941139210276)) (node (node (lf 7969822190145161576596) (lf 3260685) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015642841239) (lf 131955757547606) (lf 105015642841239) (lf 105015642841239)) (lf 14832738501) (lf 1117024664621465828)) (node (node (lf 10625612834976808796176) (lf 1089620) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 9224227824150620029082) (lf 122609976631495) (lf 61030076833839))) (node (node (node (lf 1122313) (lf 16712130775) (lf 1122313) (lf 1122313)) (node (lf 129205167022243) (lf 16107044881) (lf 129205167022243) (lf 129205167022243)) (lf 35738356260921) (lf 14967070935)) (node (node (lf 46732801155093) (lf 572022031244836926) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 138550679928886) (lf 12282405043) (lf 12282405043)) (lf 48933703852103) (lf 4353900032388126785574)) (node (node (lf 120409073901723) (lf 3178789) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953558553) (lf 139653278580836) (lf 35737953558553) (lf 35737953558553)) (lf 16040714439) (lf 1126030764498567338)) (node (node (lf 11476967587) (lf 16912523388) (lf 11476967587) (lf 11476967587)) (lf 68723839311917) (lf 66526426882073) (lf 131407411994831))) (node (node (node (lf 1679493) (lf 16712130777) (lf 1679493) (lf 1679493)) (node (lf 12685025453) (lf 119856968712216) (lf 12685025453) (lf 12685025453)) (lf 13356277955) (lf 9371950412022486253726)) (node (node (lf 87421443301523) (lf 17114833137) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339638464533) (lf 117660629778496) (lf 31339638464533) (lf 31339638464533)) (lf 8560262142083443769540) (lf 1908841)) (node (node (lf 10537361557) (lf 3277149) (lf 10537361557) (lf 10537361557)) (lf 106115288719541) (lf 5839167571) (lf 68726792429645)) (node (node (lf 99517413499043) (lf 12886007872) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472885) (lf 1794139) (lf 4169459615997977296944))) (node (node (node (lf 1433759) (lf 8523833403) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 15301640232) (lf 11745452199) (lf 11745452199)) (lf 125907840311491) (lf 6913040483)) (node (node (lf 48930482233367) (lf 16712081601) (lf 48930482233367) (lf 48930482233367)) (node (lf 846776247694688404) (lf 136352864600136) (lf 846776247694688404) (lf 846776247694688404)) (lf 129207314768067) (lf 57731139051561)) (node (node (lf 6375596055) (lf 1089553) (lf 6375596055) (lf 6375596055)) (lf 4501284810151336230954) (lf 414379549934632980) (lf 139104127590573)) (node (node (lf 88859811084653856798556166) (lf 16643981319) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823350956087) (lf 138003676356763) (lf 8892402629997261095088))))) (node (node (node (node (node (lf 1204357) (lf 1007715) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 17046757502) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705567) (lf 9224371956933029609626)) (node (node (lf 139273) (lf 16980599019) (lf 139273) (lf 139273)) (node (lf 16040583343) (lf 16912449576) (lf 16040583343) (lf 16040583343)) (lf 1026932878448541828) (lf 6913024067)) (node (node (lf 88520954929301) (lf 3187075) (lf 88520954929301) (lf 88520954929301)) (node (lf 4353683833214512447510) (lf 15301640276) (lf 4353683833214512447510) (lf 4353683833214512447510)) (lf 5436448837) (lf 132506789404901)) (node (node (lf 10671579287) (lf 1089576) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 52232775721031) (lf 9298240007367613317292))) (node (node (node (lf 1220741) (lf 8121147495) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 1187924) (lf 1400875) (lf 1400875)) (lf 140200551866543) (lf 139103053766813)) (node (node (lf 10403111059) (lf 16980599021) (lf 10403111059) (lf 10403111059)) (node (lf 1080969475564880016) (lf 102266795671606) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 127007486173379) (lf 129757943210180)) (node (node (lf 50031738724379) (lf 3244303) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925158) (lf 126458467762266) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6376005711) (lf 1925227)) (node (node (lf 10805829785) (lf 15301640197) (lf 10805829785) (lf 10805829785)) (lf 35738222026805) (lf 8191327264458147414166) (lf 110620845065368920025317422))) (node (node (node (lf 237585) (lf 16577781975) (lf 237585) (lf 237585)) (node (lf 1053944579064422562) (lf 16912621692) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691421881) (lf 17114587351)) (node (node (lf 99516339658901) (lf 17114783983) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388643) (lf 117660227125306) (lf 12282388643) (lf 12282388643)) (lf 119310502125765) (lf 131407277777063)) (node (node (lf 981886983818403986) (lf 3309863) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35737953542185) (lf 139653412798566) (lf 35737953542185) (lf 35737953542185)) (lf 12396716465226540220432) (lf 62129722712109)) (node (node (lf 801734203301724323) (lf 10200743943) (lf 801734203301724323) (lf 801734203301724323)) (lf 106115557187765) (lf 14564384969) (lf 140203773452463))) (node (node (node (lf 253969) (lf 16712016057) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 136349643374616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14161633475) (lf 1826977)) (node (node (lf 118209782161559) (lf 17114800321) (lf 118209782161559) (lf 118209782161559)) (node (lf 270246767524872212) (lf 131954281152576) (lf 270246767524872212) (lf 270246767524872212)) (lf 8560262142083443753096) (lf 66528037642343)) (node (node (lf 12684861589) (lf 3309933) (lf 12684861589) (lf 12684861589)) (lf 136901614297241) (lf 14698602707) (lf 132507057873101)) (node (node (lf 1026915284114751620) (lf 14362001415) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 7084401006900703232156) (lf 4501419935184131276826) (lf 132507192107217)))) (node (node (node (node (lf 1335431) (lf 811059) (lf 1335431) (lf 1335431)) (node (lf 1035927981531652230) (lf 1187880) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 106115691405495) (lf 51133398294605)) (node (node (lf 1187977) (lf 17114816731) (lf 1187977) (lf 1187977)) (node (lf 62126769446959) (lf 105565196386356) (lf 62126769446959) (lf 62126769446959)) (lf 47834058006599) (lf 106993846205060452603936802)) (node (node (lf 101715631349911) (lf 3293443) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107957911) (lf 16643981396) (lf 101717107957911) (lf 101717107957911)) (lf 7315628109) (lf 132506789404873)) (node (node (lf 14966579351) (lf 12214902838) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 4353827965996922093590) (lf 69826572574823))) (node (node (node (lf 188423) (lf 8523800663) (lf 188423) (lf 188423)) (node (lf 129204361732267) (lf 14630920282) (lf 129204361732267) (lf 129204361732267)) (lf 7084410014100092207262) (lf 1826911)) (node (node (lf 14161240211) (lf 16980353213) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 117659958689846) (lf 3959857203) (lf 3959857203)) (lf 8486430125394151096454) (lf 1062977070777794724)) (node (node (lf 102815008792731) (lf 3211543) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653868811560468630) (lf 138553095848026) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14027448523) (lf 131407546245291)) (node (node (lf 12953329821) (lf 15704342533) (lf 12953329821) (lf 12953329821)) (lf 33539064504349) (lf 9076798001593970114710) (lf 132507192090799))) (node (node (node (lf 630829) (lf 2039929) (lf 630829) (lf 630829)) (node (lf 7315234853) (lf 98966247473176) (lf 7315234853) (lf 7315234853)) (lf 106115557171377) (lf 122610245099727)) (node (node (lf 810733705035423876) (lf 17114718399) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 6863008549520194945170) (lf 128655343566906) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 114912455614601) (lf 131407143297191)) (node (node (lf 2214830101) (lf 3211577) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119913) (lf 139653681234026) (lf 66524279119913) (lf 66524279119913)) (lf 16174948559) (lf 68726792478797)) (node (node (lf 55528894275619) (lf 12080021511) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665325) (lf 119311441666201) (lf 9372026984762365821102))) (node (node (node (lf 9961593105864873607174) (lf 2056315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7449485359) (lf 12214255656) (lf 7449485359) (lf 7449485359)) (lf 55530236715075) (lf 1810641)) (node (node (lf 118209782210711) (lf 16980582641) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916265447589) (lf 13422461000) (lf 103916265447589) (lf 103916265447589)) (lf 129206509478091) (lf 66527500754985)) (node (node (lf 1302559) (lf 3342703) (lf 1302559) (lf 1302559)) (lf 136902151184537) (lf 14698569875) (lf 130307900350637)) (node (node (lf 30239321546787) (lf 15301927012) (lf 30239321546787) (lf 30239321546787)) (lf 9298010295745849426076) (lf 121510733439179) (lf 16175194321)))) (node (node (node (node (lf 1597603) (lf 2023635) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 12215001142) (lf 26940786663433) (lf 26940786663433)) (lf 106115691372719) (lf 68725718605853)) (node (node (lf 1204243) (lf 16846119099) (lf 1204243) (lf 1204243)) (node (lf 62126769446953) (lf 119858847760436) (lf 62126769446953) (lf 62126769446953)) (lf 56630687948871) (lf 486445941139456068)) (node (node (lf 119309428007061) (lf 3178765) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107859607) (lf 125358687682646) (lf 101717107859607) (lf 101717107859607)) (lf 15906480331) (lf 136904835899593)) (node (node (lf 35736342749209) (lf 12885991488) (lf 35736342749209) (lf 35736342749209)) (lf 102816351084699) (lf 122610110881991) (lf 69826572574767))) (node (node (node (lf 1237127) (lf 7986667575) (lf 1237127) (lf 1237127)) (node (lf 102816082649251) (lf 15436226662) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588483047582) (lf 69825364418639)) (node (node (lf 46732801122323) (lf 572024230805094462) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691405347) (lf 128655075131446) (lf 3691405347) (lf 3691405347)) (lf 1646665) (lf 56631493189671)) (node (node (lf 120409073885339) (lf 3178785) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772813337) (lf 131956697071716) (lf 31339772813337) (lf 31339772813337)) (lf 14966972619) (lf 1126030764565946538)) (node (node (lf 2617548835) (lf 16643981317) (lf 2617548835) (lf 2617548835)) (lf 35738221977645) (lf 48934106603545) (lf 140203907735759))) (node (node (node (lf 1679505) (lf 545000433077911608) (lf 1679505) (lf 1679505)) (node (lf 12684992683) (lf 109961363914776) (lf 12684992683) (lf 12684992683)) (lf 12953526433) (lf 140202699612319)) (node (node (lf 47832447049751) (lf 140203773386943) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538661834789) (lf 139650460008506) (lf 33538661834789) (lf 33538661834789)) (lf 128107132035269) (lf 1108013067185733798)) (node (node (lf 6241361941) (lf 3350935) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023577) (lf 138555109113976) (lf 66524816023577) (lf 66524816023577)) (lf 16174948553) (lf 62129722662957)) (node (node (lf 55528894341157) (lf 12482723847) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021021) (lf 16711884953) (lf 62129856913457))) (node (node (node (lf 1302663) (lf 8389615675) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 688168) (lf 11879702695) (lf 11879702695)) (lf 55531042086981) (lf 1777825)) (node (node (lf 7896026205551489900678) (lf 16980517057) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 846777897163571364) (lf 126457259802696) (lf 846777897163571364) (lf 846777897163571364)) (lf 120410416439491) (lf 62129454227497)) (node (node (lf 4228112411) (lf 1089543) (lf 4228112411) (lf 4228112411)) (lf 1116998273120780440) (lf 48933972254741) (lf 132507057823949)) (node (node (lf 56628540137507) (lf 15704580202) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956091) (lf 122610245066955) (lf 16175145169)))) (node (node (node (node (lf 172037) (lf 1728691) (lf 172037) (lf 172037)) (node (lf 3837138962656239321096) (lf 12886089792) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 140200686117023) (lf 14832853197)) (node (node (lf 10134659219) (lf 68727664902204) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 131953475846196) (lf 132504104607919) (lf 132504104607919)) (lf 118211393167559) (lf 130307766132933)) (node (node (lf 7969822186296669536392) (lf 3293453) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015642742935) (lf 136353804124246) (lf 105015642742935) (lf 105015642742935)) (lf 15906480325) (lf 1080992019110461640)) (node (node (lf 88521357631641) (lf 14362001413) (lf 88521357631641) (lf 88521357631641)) (lf 9224227824150619963546) (lf 122609976631447) (lf 69826438324303))) (node (node (node (lf 40134926082057) (lf 16712130743) (lf 40134926082057) (lf 40134926082057)) (node (lf 837765199746654370) (lf 16107315312) (lf 837765199746654370) (lf 837765199746654370)) (lf 292768064666533936) (lf 14967070927)) (node (node (lf 46732801187861) (lf 4686022498755334094910) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 139650191573046) (lf 12550840499) (lf 12550840499)) (lf 3837319128084159971396) (lf 4353927054535982366758)) (node (node (lf 120409073868947) (lf 3195173) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524816023607) (lf 128658296356966) (lf 66524816023607) (lf 66524816023607)) (lf 16040845519) (lf 1941613)) (node (node (lf 12013838499) (lf 17046683653) (lf 12013838499) (lf 12013838499)) (lf 68723839311901) (lf 66526426865737) (lf 131407411994799))) (node (node (node (lf 1417373) (lf 16712130745) (lf 1417373) (lf 1417373)) (node (lf 15906250925) (lf 125354526933016) (lf 15906250925) (lf 15906250925)) (lf 13624713411) (lf 1827037)) (node (node (lf 100615582834835) (lf 2089213) (lf 100615582834835) (lf 100615582834835)) (node (lf 270246767524986916) (lf 119859653066816) (lf 270246767524986916) (lf 270246767524986916)) (lf 7969930299079227113608) (lf 62129454243941)) (node (node (lf 12684861595) (lf 3211615) (lf 12684861595) (lf 12684861595)) (lf 101717107974297) (lf 6107603027) (lf 68726792429613)) (node (node (lf 125905692565667) (lf 13422362631) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472877) (lf 52233044189211) (lf 508967238280806448))) (node (node (node (lf 1695903) (lf 8255266907) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 15435874344) (lf 12819226795) (lf 12819226795)) (lf 125907840344261) (lf 7181475939)) (node (node (lf 18143619751945) (lf 2040001) (lf 18143619751945) (lf 18143619751945)) (node (lf 846777897163456660) (lf 138551887888456) (lf 846777897163456660) (lf 846777897163456660)) (lf 981897982156300482) (lf 66528037642313)) (node (node (lf 6375858207) (lf 1187973) (lf 6375858207) (lf 6375858207)) (lf 4501284810151336230938) (lf 396363501956268052) (lf 9298240007368016167116)) (node (node (lf 88859811120685952352403462) (lf 16644104312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823350956079) (lf 120410684874907) (lf 1007735))))) (node (node (node (node (node (lf 1335429) (lf 1007699) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 10200743953) (lf 819750800901554310) (lf 819750800901554310)) (lf 69823216672815) (lf 9224362949183415074970)) (node (node (lf 270353) (lf 16980599003) (lf 270353) (lf 270353)) (node (lf 8781505959783715651750) (lf 17046683688) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1026932878649892996) (lf 6913024035)) (node (node (lf 84122774184073) (lf 3195139) (lf 84122774184073) (lf 84122774184073)) (node (lf 4353710855362368028694) (lf 15435874388) (lf 4353710855362368028694) (lf 4353710855362368028694)) (lf 6241787981) (lf 136904835916005)) (node (node (lf 12819095707) (lf 12080021509) (lf 12819095707) (lf 12819095707)) (lf 138001528627387) (lf 52232775720983) (lf 1957999))) (node (node (node (lf 1351813) (lf 8121147479) (lf 1351813) (lf 1351813)) (node (lf 10994736874783114616866) (lf 14362001425) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551866527) (lf 16980353229)) (node (node (lf 12013723795) (lf 16980599005) (lf 12013723795) (lf 12013723795)) (node (lf 1080969475564863632) (lf 105565330604086) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 127008023044291) (lf 129757943210148)) (node (node (lf 50031738740763) (lf 3260687) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925142) (lf 128657491050586) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7449747535) (lf 61030211084363)) (node (node (lf 12953329823) (lf 15301910628) (lf 12953329823) (lf 12953329823)) (lf 35738222026797) (lf 9076798002144061571222) (lf 132507192090855))) (node (node (node (lf 368657) (lf 16577781943) (lf 368657) (lf 368657)) (node (lf 3288703013) (lf 17046683665) (lf 3288703013) (lf 3288703013)) (lf 12953575613) (lf 14967038111)) (node (node (lf 702645114753925252) (lf 17114783967) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12282388627) (lf 119859250413626) (lf 12282388627) (lf 12282388627)) (lf 128106595147973) (lf 135805324288167)) (node (node (lf 981886983952621714) (lf 3195179) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35737953542169) (lf 131957099724906) (lf 35737953542169) (lf 35737953542169)) (lf 114912858317001) (lf 68726792478821)) (node (node (lf 1351717) (lf 10201653272) (lf 1351717) (lf 1351717)) (lf 106115557187757) (lf 16711885015) (lf 9372026984762366017742))) (node (node (node (lf 385041) (lf 16711884985) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 138548666662936) (lf 1433647) (lf 1433647)) (lf 945866985711370435) (lf 14832836817)) (node (node (lf 100615985488019) (lf 2089201) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973740197) (lf 136352327729216) (lf 101716973740197) (lf 101716973740197)) (lf 1663051) (lf 62129454243913)) (node (node (lf 14832345237) (lf 3342701) (lf 14832345237) (lf 14832345237)) (lf 106115288703129) (lf 14430134467) (lf 132507057873069)) (node (node (lf 1026919682161262724) (lf 14362402902) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 9298023808194401697964) (lf 122610379350227) (lf 16175194345)))) (node (node (node (node (lf 1597575) (lf 679987) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 12080021521) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405487) (lf 68725718605909)) (node (node (lf 1319057) (lf 17114816699) (lf 1319057) (lf 1319057)) (node (lf 35737416605737) (lf 109963242962996) (lf 35737416605737) (lf 35737416605737)) (lf 56630151028807) (lf 1876069)) (node (node (lf 101715094462601) (lf 3350935) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091751) (lf 16912449620) (lf 105015777091751) (lf 105015777091751)) (lf 14027432139) (lf 136904835915977)) (node (node (lf 14966841503) (lf 12482723845) (lf 14966841503) (lf 14966841503)) (lf 105015911276715) (lf 4353854987594686316566) (lf 62129856897103))) (node (node (node (lf 319495) (lf 8523800631) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 15301640209) (lf 102815948431523) (lf 102815948431523)) (lf 9371810785588751548590) (lf 69825364451415)) (node (node (lf 7748434236364146507923) (lf 1139548160517701820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 119858981978166) (lf 3557187619) (lf 3557187619)) (lf 8486466154191170060422) (lf 1892455)) (node (node (lf 120407194837147) (lf 3277079) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515577) (lf 139652607492186) (lf 1515577) (lf 1515577)) (lf 14027448519) (lf 130307900137643)) (node (node (lf 12953329817) (lf 15704563818) (lf 12953329817) (lf 12953329817)) (lf 68723570860085) (lf 1777753) (lf 140203907735783))) (node (node (node (lf 9887797121271134814212) (lf 66528373178456) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315365933) (lf 100065759117336) (lf 7315365933) (lf 7315365933)) (lf 12953559225) (lf 140202699612375)) (node (node (lf 1237015) (lf 17114587327) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 131953878499386) (lf 1482805) (lf 1482805)) (lf 128107668906183) (lf 1108016365787996358)) (node (node (lf 4093911069) (lf 3277117) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119897) (lf 136355548954736) (lf 66524279119897) (lf 66524279119897)) (lf 14027432137) (lf 68726792478765)) (node (node (lf 29140078370853) (lf 12080701492) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 136903762043033) (lf 9372026984762097385646))) (node (node (node (lf 1302673) (lf 8523849851) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 12482723880) (lf 4228243495) (lf 4228243495)) (lf 55531042021443) (lf 14832771233)) (node (node (lf 6715326495144419672198) (lf 2072825) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103916265447573) (lf 117661166649416) (lf 103916265447573) (lf 103916265447573)) (lf 120410282221763) (lf 57731273269289)) (node (node (lf 2214846487) (lf 3252619) (lf 2214846487) (lf 2214846487)) (lf 864792845495992472) (lf 981902380672499858) (lf 139104127639757)) (node (node (lf 56627600613411) (lf 15435874311) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808193998979228) (lf 121510733439131) (lf 16175177961)))) (node (node (node (node (lf 873787397950718084) (lf 2023603) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727649128487) (lf 12482723857) (lf 57727649128487) (lf 57727649128487)) (lf 106115691372703) (lf 68725718556749)) (node (node (lf 1543675923) (lf 9372081034554964132026) (lf 1543675923) (lf 1543675923)) (node (lf 91882494649641645491191824) (lf 125356405981236) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 113812943986883) (lf 486445941139456036)) (node (node (lf 6789122479188201341064) (lf 3195149) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135802102669479) (lf 126458199326806) (lf 135802102669479) (lf 135802102669479)) (lf 14027432133) (lf 136905372803273)) (node (node (lf 35736342732825) (lf 13422862408) (lf 35736342732825) (lf 35736342732825)) (lf 7010609527555859234970) (lf 122610110881943) (lf 69826438324327))) (node (node (node (lf 1368199) (lf 17114800375) (lf 1368199) (lf 1368199)) (node (lf 129204361715875) (lf 15704342545) (lf 129204361715875) (lf 129204361715875)) (lf 9371806279240076607646) (lf 69825364418591)) (node (node (lf 29139004497941) (lf 572024230804963390) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691405331) (lf 131953610063926) (lf 3691405331) (lf 3691405331)) (lf 44535120453701) (lf 4353927054535982596166)) (node (node (lf 102815008776339) (lf 3211553) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136309) (lf 136354743648356) (lf 66524279136309) (lf 66524279136309)) (lf 16040714443) (lf 1071986469458493610)) (node (node (lf 3422871587) (lf 16644087928) (lf 3422871587) (lf 3422871587)) (lf 35738221977629) (lf 66526426882121) (lf 140203907735727))) (node (node (node (lf 1286277) (lf 66527433523256) (lf 1286277) (lf 1286277)) (node (lf 15906218155) (lf 10201235480) (lf 15906218155) (lf 15906218155)) (lf 12953460897) (lf 140202699579599)) (node (node (lf 84022336846697872777953286) (lf 9408965512754617893054) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538661834773) (lf 109964048269376) (lf 33538661834773) (lf 33538661834773)) (lf 128107668906181) (lf 9076870068535266164902)) (node (node (lf 6241624093) (lf 3178833) (lf 6241624093) (lf 6241624093)) (node (lf 66524279021593) (lf 139654620758136) (lf 66524279021593) (lf 66524279021593)) (lf 8855378520966094717072) (lf 68727060930637)) (node (node (lf 88253503491431971867082756) (lf 12483354682) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557138605) (lf 136903761928345) (lf 508967238281003088))) (node (node (node (lf 1433735) (lf 8523833451) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 14362001448) (lf 12819243183) (lf 12819243183)) (lf 112713432342723) (lf 1712289)) (node (node (lf 7896026205551422750854) (lf 2072769) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 846777897163571348) (lf 128656283091016) (lf 846777897163571348) (lf 846777897163571348)) (lf 129206509461699) (lf 66527500738633)) (node (node (lf 6375596059) (lf 1106053) (lf 6375596059) (lf 6375596059)) (lf 1116998273120764056) (lf 51132995510293) (lf 132507057823917)) (node (node (lf 56628540203047) (lf 16107044871) (lf 56628540203047) (lf 56628540203047)) (lf 35738356211759) (lf 122610245066907) (lf 16175145137)))) (node (node (node (node (lf 303109) (lf 137455463973042) (lf 303109) (lf 303109)) (node (lf 3837174991453258285064) (lf 13422362641) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 105015911309487) (lf 16980353243)) (node (node (lf 10403094675) (lf 68727664771132) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 136351522422836) (lf 132504104607917) (lf 132504104607917)) (lf 127007486189767) (lf 130307766132901)) (node (node (lf 7969822190145161576584) (lf 3326221) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 135802505322647) (lf 138552827412566) (lf 135802505322647) (lf 135802505322647)) (lf 15906611405) (lf 1117020816129425608)) (node (node (lf 106113677910173) (lf 14362386518) (lf 106113677910173) (lf 106113677910173)) (lf 9224218816401005428890) (lf 118211661586583) (lf 69826438324271))) (node (node (node (lf 79791760533807327459983364) (lf 17114783975) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053937981860438178) (lf 16643981329) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 292768064666533920) (lf 17114587355)) (node (node (lf 86321931657363) (lf 17114816751) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170915) (lf 105565599039546) (lf 12148170915) (lf 12148170915)) (lf 3837319124235667931144) (lf 4353927053985891008550)) (node (node (lf 837756402579759250) (lf 3227941) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772715033) (lf 131956831289446) (lf 31339772715033) (lf 31339772715033)) (lf 8781650092566125297862) (lf 62129722712165)) (node (node (lf 11476983971) (lf 17046741118) (lf 11476983971) (lf 11476983971)) (lf 68723570810925) (lf 48933972287513) (lf 140203773485263))) (node (node (node (lf 1679517) (lf 136905775456473) (lf 1679517) (lf 1679517)) (node (lf 12684992677) (lf 126454038577176) (lf 12684992677) (lf 12684992677)) (lf 14161584323) (lf 1827033)) (node (node (lf 118207768879251) (lf 17114833089) (lf 118207768879251) (lf 118207768879251)) (node (lf 270246767524986900) (lf 125357211287616) (lf 270246767524986900) (lf 270246767524986900)) (lf 8560226109437932765320) (lf 66527500755045)) (node (node (lf 14832345243) (lf 3318163) (lf 14832345243) (lf 14832345243)) (lf 136901614297269) (lf 5704933443) (lf 110016382146554406048989228)) (node (node (lf 125906229436579) (lf 13422878792) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472861) (lf 4501428942933745877066) (lf 508967238012370992))) (node (node (node (lf 1695919) (lf 8255266875) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 15704342568) (lf 16040452267) (lf 16040452267)) (lf 918844288368394372) (lf 6778806339)) (node (node (lf 3246879172297385738248) (lf 1974465) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 1499191) (lf 139651399532616) (lf 1499191) (lf 1499191)) (lf 1053955576194228418) (lf 66528037642281)) (node (node (lf 10805829787) (lf 10200743941) (lf 10805829787) (lf 10805829787)) (lf 4501275802401721630746) (lf 414377900465750036) (lf 9298240007368016167084)) (node (node (lf 100617059360931) (lf 16912449543) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956063) (lf 9224371956933029675210) (lf 974947))))) (node (node (node (node (node (lf 1597573) (lf 1007667) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 10201735192) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 69823216672799) (lf 9224371956382669815962)) (node (node (lf 401425) (lf 16980598971) (lf 401425) (lf 401425)) (node (lf 1450033) (lf 100067638165556) (lf 1450033) (lf 1450033)) (lf 1630279) (lf 7181459523)) (node (node (lf 101715094462613) (lf 3219847) (lf 101715094462613) (lf 101715094462613)) (node (lf 4353710854812276670486) (lf 15704342612) (lf 4353710854812276670486) (lf 4353710854812276670486)) (lf 7315529805) (lf 128108608659657)) (node (node (lf 14966579355) (lf 12080685108) (lf 14966579355) (lf 14966579355)) (lf 103916399648939) (lf 4353854988144777773126) (lf 62129856929895))) (node (node (node (lf 1613957) (lf 8121147447) (lf 1613957) (lf 1613957)) (node (lf 96218878664867) (lf 14362484822) (lf 96218878664867) (lf 96218878664867)) (lf 140200551833775) (lf 16980353181)) (node (node (lf 14161207443) (lf 16980484317) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (lf 127008023109831) (lf 127558718357668)) (node (node (lf 10404368998033204142098) (lf 3293455) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9076626847213796245654) (lf 131956025983066) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6375989319) (lf 138004750246123)) (node (node (lf 106113677893785) (lf 15435874309) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311931) (lf 9076770979996205891734) (lf 140203907735787))) (node (node (node (lf 630801) (lf 16577650871) (lf 630801) (lf 630801)) (node (lf 4094042157) (lf 17046839422) (lf 4094042157) (lf 4094042157)) (lf 12953575609) (lf 17114587343)) (node (node (lf 810731505810817156) (lf 17114783935) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824099) (lf 125356808634426) (lf 12550824099) (lf 12550824099)) (lf 110514274869385) (lf 128108608413863)) (node (node (lf 1286173) (lf 3309867) (lf 1286173) (lf 1286173)) (node (lf 66524816023605) (lf 136355146301546) (lf 66524816023605) (lf 66524816023605)) (lf 14027448525) (lf 59930565189709)) (node (node (lf 29139809902627) (lf 327687) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187741) (lf 14564384921) (lf 9372026984762366017710))) (node (node (node (lf 647185) (lf 136904835801273) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 139648178307096) (lf 3288719399) (lf 3288719399)) (lf 1613893) (lf 1810649)) (node (node (lf 118208171532435) (lf 17114734785) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996995749) (lf 138551351017536) (lf 103915996995749) (lf 103915996995749)) (lf 113813212455107) (lf 62129454243881)) (node (node (lf 14832607389) (lf 3285391) (lf 14832607389) (lf 14832607389)) (lf 136902151184565) (lf 14430134419) (lf 139104127639781)) (node (node (lf 1026919682631049348) (lf 14630838362) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 9298023808194401697948) (lf 122610379350219) (lf 132507192074449)))) (node (node (node (node (lf 1335443) (lf 549504032302579762) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 12080783412) (lf 31338833174565) (lf 31338833174565)) (lf 106115691405471) (lf 51133398294557)) (node (node (lf 1450129) (lf 16846250203) (lf 1450129) (lf 1450129)) (node (lf 62125695672361) (lf 12080283700) (lf 62125695672361) (lf 62125695672361)) (lf 56630687899719) (lf 57731139018789)) (node (node (lf 119309428007063) (lf 3178761) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015777091735) (lf 17046683732) (lf 105015777091735) (lf 105015777091735)) (lf 13758980293) (lf 136905372803301)) (node (node (lf 8191210140627843104918) (lf 12483338298) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276699) (lf 119311441748167) (lf 62129856897071))) (node (node (node (lf 581639) (lf 7986798679) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 15302008932) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588751548574) (lf 69825364451407)) (node (node (lf 1220629) (lf 2089087) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 125356540198966) (lf 3557187603) (lf 3557187603)) (lf 8486466157489772093574) (lf 61029942616103)) (node (node (lf 102814874558611) (lf 3195163) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953558581) (lf 126459138850916) (lf 35737953558581) (lf 35737953558581)) (lf 16040730831) (lf 131407411765419)) (node (node (lf 7084274890716363292816) (lf 16107044869) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570860077) (lf 48934106603593) (lf 132507192058063))) (node (node (node (lf 1286289) (lf 66528373178424) (lf 1286289) (lf 1286289)) (node (lf 11879686315) (lf 102264782405656) (lf 11879686315) (lf 11879686315)) (lf 12953559217) (lf 122610245099679)) (node (node (lf 47832447000599) (lf 140204310388927) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339638579237) (lf 136351925076026) (lf 31339638579237) (lf 31339638579237)) (lf 128106595147913) (lf 1108016365787996326)) (node (node (lf 6241394717) (lf 3211583) (lf 6241394717) (lf 6241394717)) (node (lf 35737953443865) (lf 138554572243056) (lf 35737953443865) (lf 35737953443865)) (lf 132505178579145) (lf 68727060930661)) (node (node (lf 55528357437477) (lf 12214255623) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021045) (lf 16711885001) (lf 1974385))) (node (node (node (lf 1433745) (lf 8389615723) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 12885426216) (lf 7449600047) (lf 7449600047)) (lf 46734412161093) (lf 1810593)) (node (node (lf 7895918115861830975622) (lf 16980582593) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 119860189937736) (lf 101716973625493) (lf 101716973625493)) (lf 129206375243971) (lf 66528037642341)) (node (node (lf 4228128799) (lf 3187075) (lf 4228128799) (lf 4228128799)) (lf 1116998273120780468) (lf 51133264076869) (lf 139104127639725)) (node (node (lf 56628003282983) (lf 15436144742) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 138003542139083) (lf 132507057856689)))) (node (node (node (node (lf 1089541) (lf 2056403) (lf 1089541) (lf 1089541)) (node (lf 2066251531580122365960) (lf 12483436602) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 140200686117047) (lf 68725718556701)) (node (node (lf 1812111379) (lf 2072701) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 126455917625396) (lf 106114751783085) (lf 106114751783085)) (lf 118210990497987) (lf 468429893160960036)) (node (node (lf 7969714099905612644488) (lf 3244301) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 135802102669463) (lf 128657222615126) (lf 135802102669463) (lf 135802102669463)) (lf 15906513101) (lf 9150666052579048063176)) (node (node (lf 10625473221738958618640) (lf 688133) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9224227824150620029098) (lf 119311441649815) (lf 61030076833871))) (node (node (node (lf 1630343) (lf 16712130791) (lf 1630343) (lf 1630343)) (node (lf 129205167055019) (lf 15704662122) (lf 129205167055019) (lf 129205167055019)) (lf 1581121) (lf 12913148743045081579550)) (node (node (lf 46731190542357) (lf 572024230268092478) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840787) (lf 136351656640566) (lf 3959840787) (lf 3959840787)) (lf 57729259987013) (lf 4353927054535982596134)) (node (node (lf 120407194820755) (lf 3277089) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953558569) (lf 138553766936676) (lf 35737953558569) (lf 35737953558569)) (lf 14966972615) (lf 1126029664986939562)) (node (node (lf 11208532131) (lf 16912449541) (lf 11208532131) (lf 11208532131)) (lf 68723839311925) (lf 48934106505241) (lf 140203773485287))) (node (node (node (lf 1417349) (lf 16712130793) (lf 1417349) (lf 1417349)) (node (lf 11879686309) (lf 117657945423896) (lf 11879686309) (lf 11879686309)) (lf 7121298999747529801888) (lf 140202699579551)) (node (node (lf 84023517438318590189256710) (lf 17114833145) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 29140480991253) (lf 12885590080) (lf 29140480991253) (lf 29140480991253)) (lf 128106595131529) (lf 1108016365720617126)) (node (node (lf 10805813403) (lf 3342673) (lf 10805813403) (lf 10805813403)) (node (lf 94300641436780481776779288) (lf 139654889193596) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 1728595) (lf 68727060930605)) (node (node (lf 88255274378863047984037892) (lf 12885426183) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138589) (lf 1117012018962432152) (lf 508967238281003056))) (node (node (node (lf 1695879) (lf 8523833435) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 14630469672) (lf 16040468655) (lf 16040468655)) (lf 125907571876035) (lf 999920078052524192)) (node (node (lf 1253401) (lf 2040049) (lf 1253401) (lf 1253401)) (node (lf 828761849185206420) (lf 131954818023496) (lf 828761849185206420) (lf 828761849185206420)) (lf 129207314800843) (lf 66527500738601)) (node (node (lf 4228112407) (lf 1187845) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 414379549934633028) (lf 139104127590605)) (node (node (lf 88858040197222780681601030) (lf 16107233392) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356211743) (lf 122610245001371) (lf 132506789224625)))) (node (node (node (node (lf 565253) (lf 2023543) (lf 565253) (lf 565253)) (node (lf 3837174995301750325256) (lf 13422960712) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 105015911309471) (lf 14832853149)) (node (node (lf 12013707411) (lf 563017030879117372) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 138550545711156) (lf 864788446912544912) (lf 864788446912544912)) (lf 127008023060679) (lf 128108474179749)) (node (node (lf 7969822190145161560200) (lf 3162383) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 135801968320663) (lf 139652339056726) (lf 135801968320663) (lf 135801968320663)) (lf 8707854109071898132676) (lf 1117024664621465800)) (node (node (lf 10805829789) (lf 14630469637) (lf 10805829789) (lf 10805829789)) (lf 9224227823600260169882) (lf 122609976533143) (lf 69826438291535))) (node (node (node (lf 684626317392527492) (lf 17114783959) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053944579064430763) (lf 16644186232) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 292768064398032928) (lf 14967070879)) (node (node (lf 99516071190675) (lf 17114816735) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 109963645616186) (lf 12148170899) (lf 12148170899)) (lf 3837319128084159971336) (lf 135805726957799)) (node (node (lf 981871590655615122) (lf 3162407) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136297) (lf 136354877866086) (lf 66524279136297) (lf 66524279136297)) (lf 1712209) (lf 68727060930667)) (node (node (lf 12013854883) (lf 1187847) (lf 12013854883) (lf 12013854883)) (lf 68723570810909) (lf 66526426865689) (lf 140203773485231))) (node (node (node (lf 1679533) (lf 136905775456441) (lf 1679533) (lf 1679533)) (node (lf 15906218149) (lf 128653061865496) (lf 15906218149) (lf 15906218149)) (lf 13624729795) (lf 1827025)) (node (node (lf 100615985504407) (lf 17114800369) (lf 100615985504407) (lf 100615985504407)) (node (lf 252230719546621972) (lf 126456722931776) (lf 252230719546621972) (lf 252230719546621972)) (lf 8560262138234951729288) (lf 57731273498697)) (node (node (lf 10805813397) (lf 3342687) (lf 10805813397) (lf 10805813397)) (lf 106115288719513) (lf 5704933395) (lf 132507057873125)) (node (node (lf 125906229502117) (lf 688135) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971885) (lf 4501428942933745877018) (lf 508966138500743216))) (node (node (node (lf 927837191354318982) (lf 8255135803) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226791) (lf 16107044904) (lf 12819226791) (lf 12819226791)) (lf 8412634141899923931268) (lf 6778806307)) (node (node (lf 3246879176145877778440) (lf 1144052860462170304) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 4353710855362368127014) (lf 14362001492) (lf 4353710855362368127014) (lf 4353710855362368127014)) (lf 1053962173263995074) (lf 62129453998121)) (node (node (lf 10805829783) (lf 10201636888) (lf 10805829783) (lf 10805829783)) (lf 105016045559987) (lf 414379549934518292) (lf 8855504637150434525356)) (node (node (lf 127005338427555) (lf 16912539772) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705591) (lf 8191345281055680184474) (lf 974931))))))
set_option maxRecDepth 524288 in
private def p2476684 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x16fc4294d49815e15f2481c5bf1205351e027897b01c603a40624cdd905e33726a2c82f0ab233726a1c08d01160cb41a9811d140d35062d78d1e9a7f07441714bbf90662efa69ec1f11a770a4c10f4ce58b66339269cc06d009e34de055813e9a6b01b44e080a701dd34ce14987d69a6311c42bb4d2f8f0a1fe2696c7450d2934ae2ac85769a531e244584d278ad604f2692c67b1a471cf434a4d2188ce15ea68fc5590af1347637788549a3715644074d199022345e10086d69a2b08043694d1389fa181a5fdc83f17f534462478d0f8f2a1ad2686c2b10601342e1ae82b905e534262e28a269a0f208c36e884c9a0b1e5435b4d0386aa215267fc86f19fd34061f8830099ff1d1444d4cfd857a0afc00a4cfb8cf61cf43778692920b25c44824915922a01aa67cc4870b1533de154830099eb21d43ca8cf387f22f7a60bc0b9182d33c61d1843c99df208c4294ced83d21ada675c34705560e8c16d491392260132674c3a11139339e1d6889c99cb1564671c0b90af1338642a88210df6291c66fc8e51475240e1a988509203240c4804cdd891e161a66dc3b71139336605c82dc99af21bc39f889899ab11c43494c11911e158c608496980d61e8c493895d12d1334e1f988b699a302e40e8834905bd333e3a2869287cf116c287848287cb0f9c02d83e487bb029407643db87ba0f6a666c5170a2a1a8a665c1ff0da533262b18628998f1ec40ff86ce9943129c6504cc58a3211f2661c8430aca129466186cd0b561ec43d780eb00fd330e00984a50d9a1b4c3d882049983173c2e28aec997f14642414cb9997232fc53886f315e132fe37f86f114f132ce65989c914fe29c403f86e50f8229ea659ccbf0dfe1bb44fb8cb3167932fe4ee8af700fe1b9c3e08af2997332e45994cbd8db2009401389950df21a9c4d24cbb869200ec0804cb995ee1be453f46218c46188265bc3d905e932d624e86cc99671f0403f4cb186a22152657c351109d32b638586ce9957265c2d88c189953206c1924ca78dd22132652c8791169328e320849b0b5132863d786cc993f1cec3514c9d8db2213a64dc785116132662d68854992f08041934c958cc60472649c827109d3246412884e991f1c0442a4c8d83d20bfa645c6f7109d32261fc88b2990f07a43674c858dfa213a641c78b18dd32062e6886898ff0fe417f4c7d905a31ee1fc88b498f3064408e495180d61024492896712a131de2a3851e98eb18b4639c3f3116931c641286810dc631be24786b498db0d344284c6b90422142292c5230a4931a624f84e092bf0aec1e182f29253257c486c06b121a24a2633c2ab17f931961f788b49867158c6194c6388b212aa628c82918a13186447881c98bf0d744344c5d879e22b262dc2c11039316609d839e98af1dcc0304c558dd6213a629c821116931463cf88b0989f20844274c4d91f62642625c82918931e2c4584c47876e10f2622c293087d310e4208417180531063c58c3f8cf21ad260fc40b183d30f61608421184930ee14982209873127c3664c3784fe01fa292c525116130d631588b0986718e42d24c318f1622ca35ec7950d7930be15882fe985b18ac45a4c2b904e2142614c18d0865309e45a8529116530964468398925f25c44974c238f2222c2610c3cf0731307e1608324983b20944284c1b8c5a22d260cc01f0036305e2ac857a982b20ec15c835d0649304e1d3889c9823192c27b8606981f1de40304c0d837208f2605c4a50b55302644684111735301e4428600980b18ac2d24c0385720d641924c018c9e16aa5ffc4f90c0d0f6e1ed806097fb007400d82de97f719342d54bf9891a1ad24a0c96d12812fde243858697eb156c2bd4bf3857220ec1ae832697e3210c24f870d0da52fbe15583ad05b52fb6238869697d719e434a4be990f6156c4074be78d4e1a9428d877500c12f9635386a50a3611f25eec53917b92f8e11c873897c320dc40e4bdf904222ca5eec28300fd2f6e119839e97b3144c3024bd783e21ada5eac81b071218025e9c73d0d252f460f981f517132e240004bcf814a20725e6c83f084a195c46a4bcb815e0b7a5e4c399031a18025e3c13b0c012f1620783989787033c1804bc183e20bfa5dfc0cf0b112ef619d8b78977720f440e4bb988e216bc2bb4bb783c21aa25d3c00103a62e9a5dac56b0ad20052310c62100c12ece1e98b9e97631ccc39c82610a260182490c27f038524564908907809a241c48a4baf8f0e1ada480c90100012eb627c8736975702ec5d4c001174f0134480896f12252e96377869497470cec5ba4ba18b5a21325cfc76f0eda01825cec4f70ca217f25cdc2bb07860e625ccc82d172f0ffc4594b958e9e2e4e1db889a9723127c2d04b8f905e1ad25c6c495171713cc2324b8980d624144b88920970f24840354b8382422e0a5c2c33b109d2e0e05780ac97030ac44074b7f88b61cc25bec827109a2144371833b15c52dee07185a696f31b8c5bbc823109d2dd6377884e96e72dcc56f8b7115c52dce5b98ab5067621425b9c85106762ac45b8c6e310992dbe54b86e315352db61a38aa496d72d945528b6986a229aa5b3cb050dc62c225b2c33f067629ba5b1caa70b6a2aaa5b0c32d05e62d7e5ae8aa5068e2a1a5aec33506762a2a5adcb59166a2cfc36d8b4c96b32d6459786e316652d6636e86ef1679) (ReplayFast.packedGroup 6 0x168a73bc1c505b5358e41c8d629ceb20e44344e7388ee1a8a738c4970b4139be19a8b749cdb193446a4e6b866a213a734c5631039329e2da8ca69ccf16d44264e658e9e226a731c74f0fad398632085a09cbf13d42324e5d8ac22c0272dc47b0d45315e1cf839702b62ec23bec77518ad1dee3bd805f0ef93966055881c9caf223c3994e558cf220a43c586b69ca71bcc6994e5185620ffc1bd4e4f973222cc726c3f31549392e725882d10662c7a725caab10562aea724c825104e2aaa723cb4310562c52217c201065510b602e805b0efd0ca6217807908590c861948815064139162038e438c6a22d268ac8451a29390606785b70b1538fe40388b29a6f0b0440e8397073a107c69b4e3d895214b429c87f89c77107c5ee4e3987320e544488e3784fa08f271ac7fb10a138ce312862700c138c602e805f07c538be0c684309c5b0bdc1798163018938ae20a80df064938a6445889315a5389e596888d158938964188681101d388e56583a715c12f965f28e21804e1a9a70fc67919a9387634086b69c370fc417f4e19838a087270bc8311781385601d84bc9c2720c435a4c37806a30da708c831101d383e38786aa9c1b0aac1548aa29c1706242d54e098c02180c23184fc9c0f19e433d8b3a9c0b074434a491f92de247a701c45b09f938064128dff944624b62d8884c81ab01ac06a892512ce24b26fec2ab05b537ee066858a9bf310841954df7905e161a6f8c1f10d750b96452861d05c937a61548bc29b1721bc6f44cdf90da2262620c2930fbd2ee636d869285cb290c5118c2b05ca1604048808b138201c4304866711c223ec47b8a47143628ec4368bb9143e337c38984e309c211dc2584bb985ca28cc5238a3b10da30ac2ac882f114a182424785af0dca3104517857719ae226466d8c1308ce28dc39d8a0f142e223c3518d8b0576215c2f5881c85cb2ee46f888a5111e20dc048808b12f6014c304861d14862384523886d1bee287c2e784e109c6126417284829bef30ac32d8df1114a223c4708a470c3a290c4368bb9106e16040378051138201c430484b31bee1e9451d8d8d145e199c172c8fb10d2286c4bd89c11132336c39d8a0f05ca1a926fbc88f106e1b3425480130ad213e439c8607047637d61c9881c977330ac30487050e1a28bc50f8a230ab22ee26f8c8f71be137ce4498c5a9be328dc6e08a43147637be39f886f176b182444c42e585ca07745da881c9bdb20a44594d0990f22e6267ec6d90d6930ae452861d19fa30ac6848a3e9bd31d1444c4cfd8cb6289c6158a3f107222942b185a11bd2284c521860911ee238447d8a47143621b441683f919b6283c4598a3b0ac61e2c3c48a33146e12944478cfc9bd3289c6158a3f107222942b1865b0c1217142d288e111f6351c5238a1b148601440278de7141e0d7415c82f507d2224c40e4de790da336a69cc6790dc235ba66fcd8d145d30ae5138c2b114a288c4238cdf148e208469c8a3b0ac6196c33388fd0b4a286c0718de69857284c45285630cb637b46f488431446199c2d0849f143e16ec6154ded9a7228ec19d88fd143537a66f48a329bd70aec40e4de99a7228ec47e8a1314360cec66f8a471042213c3758a0a9bcf240c5034cdf9a72337a689c0110146344a6f2ca0701c6284a6f1c87511653786054813c9b3f22143b38d9e9a73199c69c4ddf9086004425280ed0b55377615c881c9bb719e46e3c74f19a934e645285630cb634e46e388470b4a038c5038ddb1466208c51185bf1099376e6e3865b114a158c42385a501c6281c2d08d39093e287c2e08da510a937662dd8a2299fb25ec4e08cfd1039371e69c8a13104e213c19f8a0a9b8318744524d398df6359c50f48a58cb6013c0298a2b0cce288c31488f111b623b447a88ab114a229c51d8a47147e286c43b88211b8e289c69c88b300e2014c3c58d4d146613ec23188431b81375e14984409bab1b6c4148c409a9b1e146a64dd38f0a22ca6e8c2bb1b9f224440e4dcd8e0a1b3a6e5c5c110a93726412882b147e23845234d6d87de0fe41f98d6c9acf024404586d90dc6359c2704dc78b6237164268dc38dfa282a69cc3ef1a71370625285a09a7301b402783f907e6284c50b884705820e6409f8d391b7f028c2d24dbd8df636ee2dd884c9b7320fc2d04db7857e20726dac3f3116515b600780130ad936ce50386fb0ba2287a491c92300d536c6247858a9b5f1bec4264dad994e28ca6d5c7030d4536a63ca88b09b4f0ffc45a4da586aa282a6d1c0110276344a6d0c32d08ae2daa6cfc81b09f22eb41c986069b3b1a8c36084649b3721bc44e4d99838a1a526cbc871113922863a788a09b2b21cc6734d93867630aa609c873182536462dc8c1c9b1f00ec10e4d8d8e9e22626c5ca3b00e201bc39d874f0e7e28bc51b87051b131f343984d8785760e626c2cc491465360e046808b01c636061b1811c9aff1e1c6bec6810d6935ee1f782fe9af30aa416d4d7783e208626bac2c1072d35ce0e88bea9ae3119c26d4d6f83a21a5a6b6ca1714260b041cc4d2990ea34a26b5c7050f9935a639d86929acf127c5194d65893e1c342e484e09ac717244344d6181720b7a6afc2a9101d35760e882da9ab70a4c21d4d5998fa284a6abc4710d3135560e886989aa719e44074d5181c6353e1af811c9a9b1e243988a369a97)) (q (ReplayFast.packedGroup 6 0x280e1d18a029eab21e443b8ac49e3721e4726ce4d1e353d4e32a865700193d461f883a708753d3e11c8c569e9b3d34535835514993d361a0833f14913d2e5598745155d3d264268821104e2aea7a3cb391e8b1bdc5424f4384fa0a040e14f4183fe1b5a79fcb3519fe2d1a79ec2391d661cca79dceb30e613ce603e85330e7227bc11d4f378e161b3279ac87310de2b2a799ce4910993cc601b80330b4d3cbe0c580f29e5b14dc2584f2b90e221bc5924d058d0220a46824f299e3639346d3882915613c9e1f983ff1549393645a8da71c993c7e78f8f2596961d1459c4f239b4e2ad46948ab29e43061c09e4f1f96963c5c59c4f1d9c0e333a78dcabd18fa2a8a78cc97112ba3c5e33d86929dff3bfc5a28745166538860128e209b4f20b46d34f15804a008c17b4f13857a2072788c7e50fda1cc2787c87310da2b4a786c18b01dd3c2e0c580f49e131bcc37e8b349e0f0bd417d82bd03c53c1604580409e073c04535833914913c061a7833714993bfe39f874f16613bf652c80cf15593bee07483249df321c44398ac49def1b3c36b84cd0e413bd602e813c9de7009401182fa9de300dc01a86d69ddf1cc44f787829ddb2adc4d081bd06453bae35489e78372279a648c6fd1921377e5258363150d368e0e88bee994f2abc1b18a5a98430bdc17a825d03c52f06386886894070aac4ffc3431ab927ee1f88337087527de27c846493e71c4c43449ef8e62095439c49eb906227924f3c25103c1279615883f1066e2f024f0c1cf17d527764118ca693b31b8c42a49d58aca377a4e8c8931b4527362d78d448d7b20a435e4015936200524e4c99d13b127164cc89d49383264c4e849b9931627324d6c9b9139126864da89c492f726f44e04971935a25c24b7c99512dd25b64c3896c92cf25fc4b34961935225824aec9a512b9254e4c18952928b263c4a2493f934224fa217c845085d25d64438c2080ff25ec03f493d92f624f2018c021006101060108040807f008401f4019810600a400c407f92ea01fa006c00d00fd002e005807e8013002403f401593ee00524ecc9e5002927564f0801493a3276400a49cd93a200524e4c9ff002927164fd80149383280c00a497193e600524b7c9dd002925b64e6801492cf271400a496193de00524aec9eb0029254e4e48014928b275400a493f93ce005249ec9c1002901d603a801480e701cc00a4037806e005201ac035002900c6018801480ef01dc00a403380660052026c953009901ae4ae806a80032574000491992ce2462485c967121524264b68908927725b449e492792e22512492c971127524764b7893e8d172584345406b924e01aa48cc92500d5013648e804c922f245c026490b92320132000c90b00012426484800097c722445f14ee990621aea62bc89118ad3b9e36f8e1e998700346614bd1805a2f4271ec0371c7938fe4008e3e9cb302a472c4d138ad6344a6edc6e51bb5352e1a68d4a9bbf00346ef4da38ad6368a745c8910e6539164168e449c8320cc7204cd390f2334a638c78718e11af634086bc9cab1b6c72a4e3b806e38ea217c2c3085d38ae1af8e2a98430aec6104d73908a37725cec6e11ae5035e01580d6852b021c14a4199810a06620cbc085032d075600e81d483af00740eb41f9805a07e20fbc02d03ed07ee01681fa8a8302242a0403d911e2e7200cc0190079150e044854297ab20645ea4bbb91122eea714c86d1725358e3898d629b070d9c4af4cc58b9a360a631c03718c532fe0138cc4979b009c65f43dd80660f72258c037096112a601b84a8895b00dc25644af806e12ba255c037095512060138480808300c40204555911a2f32150c0910aa9031e01180c6818b008c06240c980460322047c08f05410a7e047829e8547023c15142a5811e0a920d7c08d035d00fe018803e97bb00dc5ee40ed806603b2077c03301dd03ce01980f281e300cc078420b806a082a102c035040903d601980f488fb009c23e40cb8046032a0f3c02503cd082601a8208840f00d41034bad911e2eb2241c027090511fe013847e890b009c24241e3804a078a0f2c02503c9078601281e09c4f008c7454e038a1e380a67cce291c4d0f9e01383e68dab0c1418081e9101a33e436a4ee580be0fb2771cb7916093b8627b85fc9dbf1bbc4264edd89ee1cda76dc3ef11653b6625386d69bef123c31685611bed3b5e27b87309dab0fbc7654ed389ee1ee43984ed189ee14f2767c86d17bd3b363c58ecb90da22ca764c4590da53b1e31586769d8b1cac3524ca190863282761c62d116130e64218c389d831cb43024ebf9086207275ec62d16013aee11482849d7311dc2324eb78ed21cc428786a29d6b061c1cc4eb38ec61d940304eb184620e5a757c4a70a79247e48f806a9d5b13ac3984eab84aa08f2754c5190d5135f62478d7c9d4f143c35440b5816a3a961df82dc9d47101448a415382a60b7248dc04d12ba246a750c62d1d3f15842c34e9d90360e6274dc86f1d331cfc44d4e87855220cc0678e869d2f121c2d04e958e9e1f52749c3a11cc93a46436889a920b24140004e8f865a213a746c237072d3a2e04e815901913a260df81bd072d3a1e19983029d0b224411e4e838742226a649c33519253a063c286cc9cff20c40f986850d6d39f640b88110b4939ee28987809cf308e41cb45a39026) (q (ReplayFast.packedGroup 6 0x249e594862f124d186680783a907fe2adc51e89f9136618ac1d688790556365444d81530eaa242c7b589590c5e18cc30c8b29163640f48024c73969a2c246ca834b05560eb416e85711eb1071e7c0887918e63e3c2d681c7212d426681e8b1b0b8e298a84bcf5916993e3e7c08f8f10f2071e45a81c7069628f44fc89b3161641ce43c88b10f22400643c8d9520b63eb630b86151ed5249e30886131ed5071e43c88b5038e32147fc8b0a838f249c83981c6924f32144fc41c790f222c43c88d290802100c5f781c707520aac1d682dd200232145858fad124d41ce6428a3c9f1f2d348398b1916120d2c1d6887905560b7481e80af14c206b47c78da715693e3e1af8f8ea12b0d2c845c701189d3e067c0908b11da2a0a849c34519b14246530903d1611423e262845908fd41ee43c907a925324a431b4e138d021e54709508b9f02422c4768b4f205a2b9a846c45f0a6212a2845c8fb1f0142260e88d24a10b22c4694878b16753e0643c82ab1f022a0c5408a7f210a29bc7ae83f3074622cc3c2878914fa220c5ba8a790ece421e399822306f142167c088f51505420e3228641125d4206233907f815e15ea83ecd2914f941ee5c3900120b941e604480870fb941de43c840120b9303e3bb8c0ea0eb3f040e88a2c83330d241988a631aa22ada0b6c16d033135460d685c71aa141ce58485b11eb141860268956a09f19ec5e94f81a09e41847c0506b8ac63efc5524f858c1615da7c0cf8520d2321457283f31f013e168348b4d1f0a2bda639d06918e641ac838c3f320d931ce43c8c7315c541be27882a0a09f418447f904f20d30d2c1a18ae4a09f41a4837887911661e143c4878b190a2b945a38b3f1406413c59a506f87e6403c572506d8746356a835cc8515c941a65a6834b109e2d3457183f310f21b643758b3d1eb2419458c90679ba630e2832c5b11611418e05c857a9723170c5c84f8195ca0e8c7c0506191ea2d4c8078b4ea0bf20dc3848868a0bb1e4c459500d8586403282dc3af20b31d5c44d5057a06a2a2a82ac5cb1f7d414e0f88c2ea0a31a140f686b6a09f220c3b3870720461cca826c45b0a1e11fa825cf5d109d412624784ba9d533aa435486a50fca1c445bf847ca08f156c2bb43ab91060eaa822cd950bb70aac2ed837aa08715043ed5041875a0aac81e49478baa27ca0b9c91b128e0eb41558172a07f1a94354871308f940f61a48cd8844b308c7b5417397de05cc112503b8036007417050398db21b9c81b8868844b0df40e38224a06f20dc41d8ab0a06b0fcc65250338e1a30e2818c0e506492f062ea8bc09b03038c2e68d80a05f17245c84c79819a31e2816c3f31ee70e8c7b9502b8a6213f280ad0150bf940a63af86a2a04f1aa4812c9e70e6d408e4f386a4a04302ec68f501f8ad60b1440e501d8e061dc4352501b968e19ec59a5019819a0c0280bc2c3103940560c38604a0270b1416184f91381404610186d6a01f0d2c642500d83fa0c8a0a9c2ab02a5402e3838c389953211c0718ca91f7d0eae3b388ac82a70eac0a9500987460dea803c7670d51401653190038ac63efa800c40308022e1a4f0c75b13c13ffe1588f709ffb158c7e44ffb941e0024006800b12d93fe63068d949fef0d7c7fac0e3108e0c92285c6790dc21a5a0b9c173012d052615583ad1b2a226c28583a91fe605241bd40b585560eb46ca889b0a160ea405a8ff38c32242c4ac4ff18016254a7f7c00b13413fb63a78bea9bfb1e5459f493181c6046a093cdfd0752071c5d4409785560ea416e890b012e24c40934feb82ea0dea7f4cc27123e365430a86170752244a7c3c83b0ac617347c34fe78eae0a3e14787d69fcb18cc6284fe3906e1b5a7f0ca9b0f162a5a7efca990f122a6a080c0b702013f7623884bc9fb71c2c61c49058cfe19f44824fd98aba157c4824fd788ce1a9a7eacf6d094a2f927e9c1bd0475301618088b5019a30127e8c47d0d513f3e2ac8b1e9f9b2ba41f88aba9f970b0c162897a9f9321140718fc49f8f211c2b18fc3040216ac325892e9f8b172c24f85a69f870804253892e9f83020c04382209f7f211c7c34fbd9426281c6628a269f771e2c56f4fb995ba3e44387878b15c53ede599878916613ed6570878915c53ece0f48d0487530ea40e68dfc9f631574343880e9f5f08bc72b4fad85560eac7d5c0bb05b924be00680090069249e4978927044a0df404b81269f531d7c7d24fa78ed61aa27d2c7030d493e8e6948b4c9f4331cc56b4f9f8a66380a7cec4670af93e6e3d286cc9f331e246844f978f1634227cac2ab069235827c9c6f917d93e4656e870515bd3e3e07181189f1b3d6c4274b7b908e2dea518ca3113da24527c5c70115e13e261a5884e9f0f038c2d24f858e02213a675c1c519d53e0e35386a304be07827c0ca811ee62d327bfc0e3064907ee110821f036607ea7bec1f11a093dee55d89eb15d13de61028013036e2f927bbc5590b0d3dd65a78c4916813dce149834308753dc61ff83009edf14e42544f6d8e0a20dc3664f6b8806100448a4a2b8a42247a49fca2b001a0024005893e9ed32c3c4158afe9ecf2ce44158b129ecb07a410f4f638586081a7b0c4730aed3d7e58b87b716293d767ae8351068e29a27aeca6f06962a2a7adcf5b067e0d2c5434f5b94d20cd45354f59869621427abcf551c99) (ReplayFast.packedGroup 6 0x174c0028003000e3dc44b6899d00460084470811f023623dc4de81a3105603d41608097131d3dc6476802300423dc44bf85d3216e0da44b14f71933a0ae44c588330576263c86882a7019e23847b889bca1af0a4c4fd50d191da015c02a832d21a2261c15d8ef311f60fa2868c32d00460084868897f0ba6047c0d690d593260d0c4c150d3896a2582868c003000a001c867c345219b23ec4e050ab891e1a0485550cb8ab243262d98bbea18f0744379900ea18b21dc63e50c393720ae44c350c18d9e1b5c38684a8a17f238c4e050bd8dbe42ee33c8b8f891e2e3a85cc74f002942de02b805505760da41f48ef2a16b11cc2368ba8a1671cec3a786a9134942c619c90af90662f0a856c355183942ae3c38b8ea1531dac3b48060a14f07c4341830301a22422852c48f1c81428e230852d0961428624884931711427e1ef83e100c11ae637686b8a13b0e7c1cb909184ba424284dc5590b66418a84cc55309c1425e22c84b0a12b0edc16d509182b60fb283dcb9d167141ce1cc8253073d41c60be8676a0d7361c1ce827b1d5541161db834320830744807503b8de63c5a811c3bb032a1102809c30117fa0fdc48f500f8d2a401640582daa003223421083969ffb19fc156880e974f072c5d34ff9877a1d6c44d44b58cf21b6c414878b096a1ad27f5c35d06453e3e0178fea896b21b43c588291162149c25a802f11663e3c0bd86db0cf21d3c83c87d5123e255434985270a0615027f5c907189912d63c586db0cf21d3c3ea84b50d253e3e1368e549f030eb416e4e6786ca257a65dc83f0caa31ce3e088d498cf060c0764c4d8a4e05ec5c34bfd860209b41814baf8d022eba4c0c69d0d3e147a4bec00b001a00ca4b1c1ad023d249e3178c508753170457540b5924e0fcc04b8963016a23f457240b587e6025c05a909511fa2b5205ac0b507e60ea47938a511ff20d2c56d8c4f10a21bac2d88adf1ffa2b624b1c927208202d24acc7a50d9d249e1f98ad7075323f404b41c78b7a32ea0b9c62f1161054e3168b12816b025c1f988f1016905262ad85de816b23f4573409790f23e040208a091302271c53f80b502a629cc04b8a810b8a22d4613814914e9025e2d68c6d10a229247ae80971eb5054e43c8153150222d445987850f121e2c53e8a7b075a21e444d8f8f0e761d3c53b8a791cae1c14811415394e6329431589c7130228241d688790556365482d8f8f0c2a185c53b890702a63d6c1a68a492006071c53a415385ba15c442840b587e629bc47d83f314de0ffc5358a7f150202d40b9862b07fe29ac1f78a7f138e26045048153065a0d345248ca914ea18cc8008a72844b1bbc53c415382a618ac1ff8a6b138e26045048d95200218343198a7714ea400c52481998b7e31b20a9c9c7130228240a941738b5a21441a68a49012f174404b4127869a292205aca7f14e6271c504898120e5025e7828a711aa21bec7338a7480833e04155804102e6049c0cc80970ba6171405a897d06922ff205ac2ab075a089405a83491386295452b83a9029318d44ac40b585560eb411280b5075a0aac81e89c314ae18d44934097875a0aac04b834320763eb404b8343066218641a48fe90c5621e46ca905b1f1e185430b89070292071e31a863320f505260e388fb15b641ac56c409792c605246ca861710f2319c30a83ad0c1a0aac626809706f5313643c8fea8293319c0a4896391f641c450c45db8dce1e2c83c43a98c6640f452b40b585560eb4112887914aa2bfc31680b4833305cc093819907e63eb430c8c4d0c560eb443c8d9511364004304860d0e7e18cc47d83f31e4e2b8456d8ad91076223c2b1881d202617f20ccc3f31fd1054e1d688791b2a226c82d875502a606620e3c8fb14a106667f9862f1ed5049e51c89af13ea2c2409383430331049e1d688791b2a226c30a86170752246c4b181271b461d72093c87905563ec416e80b3024d05261d688791b2a176c0a4417390f2071c2e98c73116a0aac1d6822502e60d244e1897d20e629520b9c2ab075a08945fe81729fd323ec56b4225940a40f4510417390f20eb444d875520b636540a982251b2a18340b9422590f2277c4cb822498e70eb41559090838f21e445a81c707fe21e41d6889b0e9e31cc8168879189240dc196886911f63e42639d02d18e63eb647d8a1898e721e41d6889b0eaa365482d902d189a18640a982248c3323ec4eb4173875a365443c889b20b61cfc0a98755080205ca0e3c879116a0fcc0ccc8fb15c501067c081c718e6403c4d989f9147a01040cc86190692298c2e38b1b161618d4319895990f2365482d86170c2a25620ccd00f03323e3a30cd00f033228f44fc89b3075a21e41558149207a249c53186350b8e2c6a0ccca3d13f226cc1d682ab161640043199098808331cc8078a3f0c5618641968349066241a45318ab71f5a18b458d81991952211c7df80e30082105420985670aca16a44d0849b00153eb6639900f06622adc1a48a630c562ca48018b1b0c6a18cc51e89f913660eb443c8d951136416c3aa8b0b0c2e2566483907a8c3318644ac8f8f875a21e4822495998e6403c51e89f913660eb443c82ab02923fac493c87920ee3fa230ccc73201e18641a48a63147a27e44d988791b2a416c49383ff156e28f44fc89b30c562c2c7d6863320062c6a30cc61918e5)))) (q (q (ReplayFast.packedGroup 6 0x32741f69139137a000c00380051332272441f8643223e25fc896807f13164064413894c80ff05444c9898b1de6015c003800500060fbc1f88945111a0e5c03f88d4a25b171c01180210346038408b501993160aa40a88993065e000c0028007193a26b488f897f1332272480c83b70b8e008c010912ca27305444c98003000a001c64e89ad076e447c4bf89991392171c4c582a9065e008c010882d07f20c04066912c993b05444c9898b11b626f44168003000e001419788ed11e232744d051378b76214289ac2790e6544ce11b8738a2630aa41979018984b0a0c219499993323094897c8e1137944a611b8423073d309600380050006447c4bf89990ba60544166805700aa44a44d683ed223e25fc4c5815113260fe41db832f00460084612912d9ee2045a895c60d1bcd44a64768998a24f0edc21d43b5876a3eaa10ac2151305122e319848b0b0d449644388ac9333001c002800313322682678c32f07e233c203fc27d00fe1ef411e51238f12378a612c98b10661604154815113260cbc7798007000a000c06680f503060c040c483f107f2251461289bc933326642d8898b02a2264c1978c1ca24322d46138928a23f000c002800702a2264c4c5911f1342209c481899899b30edc66c511f933205444c98003000a001c47689ad076e262c154832f19b1434e38690d29d0f07c4743510b8ba6442a0a8c151121723ec4da415182a23bcc01180251216261c1e182f8a1f308143674cbd840a1b5a485c98b121626f400380050006254c65e90f9134944763cd891ea20f14942a050f9866a313c82cc027004a1b643534cbd8dee0cd4416884e82f320b4203830102f222d2636c3bd20b11a3e2bd82df0d1e214a0a8c98b1216263c87c911d18da25fc4de8007000a000c4d089ad035a00140018007220e25b419a83ff056220b40118021060203340a881170b5a254c65e885298db001c0028003138a000c0028007135a441c0038005000626844b689bd0b7e20b4636511d8006001400390f911de26b288cc3ff056242ba885c36b12c5440600380050006271287cc98f1216262c88c8987220243e44da51019316242c88c8987137a4404416910b10a1446e30a8898a2173bcc0118007000a000c01282f706ca442c4cc5119937a0ac4003800500060eb488c88fb1342446c16e8d95000e001400185711389446e416885092c7008c0108962a233008c010832d06660cd44bf89b5222f174c4b1444385ee110c17c4c9d993a005288ac96721962712485c90b1315444e4458600929b23844da490b800a000c00388e311ce268400a8827220232721e0c90b129a0f02888c6530bf9443e2d889c4a1131bcc844510d81723e0287ccef30046009487c510b8b7e259a884c831067e3212883cef3004600941ec82f8a20b16ec4cc51019de60cb419a90ff9e2a261a87cc36705ed12e63ea884d09721ad286cc3c3072d430e13b808e9de7000c0038005218626e486c8999000e00140018ef31342008c01085ad220a16c44bf89c901c643ec87c50d9800e00140018ef31342430c4dc90d922022152861c007000a000c77989a1104e430c87f4151804600840d685d1022d053621f814d0875053e28185051a55052e0a8843d029e052c68f415182aa054468f50f9902a206c87c4c238c66308a861c005000e000c86189c1065a3bcc4d090d9004600844138341109a25fc2d68962a20b001c00280031de62684881c5bf138944060028003000e0ae44b68ef3134243de1a58982a1b3001c002800321ee005477989a10db21bbc86c50ff800e001400190f7002a3bcc4d08c9d804e00945ba89a5193a1a9a87dc663022d43e62e385a4a167009c01290b2a1ef23f44c990c311ca26f487d8007000a000c77989a110a2313c36c90f91332154c87b50c3800e00140018ef313420d1c19d90c2a1fb08dc39950fb800e00140018ef31342208447289bc81f306440668023004216b407c811712fd36d643c8db4a1f3001c00280031de6268401380210b5a138c4cc90f78b76265287ac7a51fb5436671089a4a19b06340c3839a9ee3064421e4ef3a1b2261c15d8f711de6433402b805511d623e41f450cd800e001400190cd000e00140018015130643644c382b913163dc477982bb131e0fc41d090ef866e356a7b8cf710b8a43ba879c6cd0da61ec410250f185263d42877d0d9130e0ae44c582bb131e0d9c4c983f1065a3dc440a82a71036001c002800311c223b44de89ad10da30164168c04a1b3001c002800321b243b647689aca1d719f433f8900a1d3074416f50e783e220c435b50e58526086286cd0d921c22692871c86d1b1943860038005000623ec47088f7132626f400a886d1729436686c86d9000e001402c8003004a40fc382870f0e7625844a9801511f623844c989bd21bf0a4c86ec78b0fad24c601180211261434e8698014a1b33dc440a90d9065a171443450db876e0b7286cce21134a3dc44cc8815054e001c002800321b202e44bf85cd10d20dac4c989531abb0edc6ae50d9854e001c002800321b20b72868c8f7136142de43086769ee3001400180071ee225b44cc90b712ce02e486882a705ba000c003800511da26b47b8896d21b30edc86650b7800a000c0038f7112da23b44d690b706d6264c1db895321a223dc43180151c4226943a790c6a16f) (ReplayFast.packedGroup 6 0x427e05080c6a1071e1c54c4fc789aa32fa7e1c2f701422f9a7a7c2911229000e001909e9e7b000c841497d800625f2607c003181d3cee00190a89e63000c7e1492f800624ba779c0031f8d3bc60018f3c9d87000c7a74075800601d2759c0031e7501ce00180728067000c0194077800601da01ac003006938ce0018f30806f000c01b4e2d80063bc23bec0030ef9365e0018e3298af000c62b4d0780063aca5f3c0031c590f6e00183da8c43000c3104bb780062f9a5d9c003176d018600180609763000c5d84b9f80062e7a5d4c00317652e9e0b3815d07352dde2478dd4936b1b9485549a990ee3b0a4d2c50f09f526760ad813c930f090c131497f84a208ea330c0030cc125ce06282f892c70cb46274931908a1b5a485c83d0dad19863c2878b1de225820e4c8430dad01fe31a83fd1171009e239846d174d00962a9870b09b9008e2c585270b1100860e781c91751005e05c8978800f03ac1924005a21e2682001c07f000e001400180170042261c011835d06b6365c4d040239de6008600b85ad00420cb4011897f12c64352011c023133a001c00280030b662712011d0f7136a0cb40038005000624c486789668043005c2d6807f004e008c0108007000a000c880890b134216ec2df85b112de25fc4e480e3108e045c01289a9093e16a433084da804b00944d28007000a000c48589a112a61bdc5bb490b804a26940038005000623b48704017804a269403f8007000a000c683890b002e25fc1b18972a2b322443dd90fc802f01fc4858d07004a269400380050006005c4c3835d12e531d6412887f18e9005e0018007000a005c4e25157830603ba8aac183027d43a63168d2893071bcc8224017804a26944858d0700fe001c0028003002e27041b089739342254c37b8854802f02e401289a51a0e455468380b9130625cc00b857a92f31be48744973804a26940e8880d05bd005e68380b9004a26944c181d1086e242c16680f706ea11cc23682df12f2001c0028017000620344b985791226185c87651558766074c17142138c9e169207dc0fb087d03fe07f8213087d454e8a286b6937b00ec4de4f1581d60caa4c9c4b50029242e4c9890b000e00140018953004a269478a80150de6454a89ad135040d3bce77989869e2b264c78a88f91369454e6838854a26b0a0489a51518ac24542874c1d121d2202c5f6497392e6005c15782ad1201264e0028003000e264c78a89a0a2a318b42c4514f8a4a150a8a6c6d910a926f624484bc9327001c002800321da001400180071de625b44c988e1137a23dc00a886d004a2e544d250e1a1c226b2885c3fd1229306e43b8c1aa2071bd442a4f159a0e00944d288550dee260a498c93100fd341e1968007000a000c779896d1a0e259c1a489829a0f341c78a89b4926317344984f15800a000c003832d1de625b488590d49de73bcc78a4d079306341c01289a500fe001c00280030dee0d4442689c11042440a683c07f004a269468389a9108a0cb47798007000a000c19289530dee0d54426897f104a038c4e4514b8ab2162a8a4c5fd228714ec39841718f7a194446a416f82de05c445a50b3863616aa82cc3ad113538863f288d49c1f0d7c0718c1e9363038c2e38c32932b16c460e498f86be03ba012c995136a23b4012405984fe081a02bc2930dce1f5a02ac5c501dd00960028003000e26544da914312da01fc41d8ef300ae009c02c8025135a01544de898f002a388485986d90e0a254c4b088290f160104699894513820d842058323040e01f414082790d521e0482c8dcf0e720e7c2fd84fa931f01544de8003000a001c4d68995136a450c4b68027004a23e470789930e7638a202ac995136a015446f89b080ab01544ca89b50f9e009c012898f0d5142fe3c38d33217d451e1408206a28701fc7798023004a0d7417b498f9c421c1403f883b1de6015c02c8781111220744c790ff90c60c8a4c7c889000e001402c820700fa0a0413c88d521fe1ce202ac003000a001c4d690b300fe3bcc02b80550046009420b842113260fa44c782f910e62e4c4b650ff8be613ea82cc05700b222444438780932b450c4d48025004e1a9c3838995000e0014001895320b243fa882c35f035a115a87fd0ff220a21528a2c1e90655450e00380050006254c87f905916ed4506439889aa1ff3bcc196834b21fd44fe0bd8950a25f069433b5103882e26f26cbd10312cd099e1368266931706d40d982da84cf099c21d46d588d22ea207cc8330da901fe03f898b104e26d4416912e80ff000c002800700fe261c4c580f90562251489f89ad100e3bcc011802505f20e846cb80152166226a6cbcd9711ee26d2868c62b18f9365e8688d96a27f3bcc011802502a30f3c17c40f981f2000c003800521a205446cb89a082a3262c0a8899307f244ba07cc0f921a301fc4c38ef3065a3c526cbc84f13061bdc82c89a4842b18346cb40f981f243444da40f993160c0417f807f130e05444c98ef30046009417c83a1087a10ec07c821510a944f62ad860d0af1434603f898702a2264c7798023000e0014001802505f20e844a9843b05264342646c2a9065e323289dc48f03e21e2c77451398766073416d512d88460e5a88fc3b305b6091421d501985520cbc6804c9d846e0e7a4ccc87b101d253629386b480ff015c02a82cd02a2)) (q (ReplayFast.packedGroup 6 0xe9c50b889305760e641cb813b018a0be417a81b910b624f4040c5691039008e1fc8339019e0c1421d8bbf0b16008c459826705221e2c040497786720aa48dd405381fe28fc47b88fb143623845238bf700da01bc0388db314862294306893f0c12312c6e4883b12ee28cc4df8ffb012e285c1608e291b66290c4708a4711ee01c4037806d1ff6025c50b889311f6286c1db804f00a20fb451d8091011a1cec3a78a2f0e0a014c39f86a510ca28dc4f3916d0ced26fe07f8a3f11ee28ec47d8a1b12ee28cc6d98a4311c2291c41d8bf700da01bc03888a50c1a24fc3048c4b1b920d7469a80531cca28ba029cdb314861c1443485cf00a6226a4bbcdb3148603fc51f88e1148e23ec50d88f7147620ec036806f00e22294306893f189637242c086ad0f161f3450586e7052625dc1ae89bf0fad34d61d083a7237a224c50b49bf8572290c028804f0e761cfc51b888f0e6646f440e83e9070234d41924977941628ec523806f00da01c47fd80971a66285c39d873f11260b0451b881d0e6615ac2b491b281ff312c6e48a070b6603fc1a98a1b11fa246e6e28a3a81ff312c50385b31839020604089bf12ee244c80982b31236250c4838f8f170e0c140c980ff03f1361605c82e299c315ac09d88930c0131ae0ee82f897ef36cc5218c4b1b922fdc50348a5989637245038db3148622945fbc86d1b4922966258dc9140e229451d88f711fa3382452cc4b1b92281c6d28c4b1b92281c2d988a5143e2fdc36c884d147e1c4c38691a1145d2fde6258559140e16cc048808b18d628fc17285cf1d8e2fdc27048a580da01bc03888a5127e312c6e48a070b6636cc52184b31b5e363451f8a2f05ca361402988989a9b1bfc61dc03b069e30ea029c0530e761cfc51b888f0d4611f42b484f90bfa353461a4d8585ca21843828ec71b0922966258dc9140e22946d2ca4711d22384670cda5143522966258a070b66229447d8a3f18d742b450548a5989636cc52188711b92281c50d88a5145e240c6708a3e914b36cc5218a071896286c8958a0f011a176445280910b0201c403688af0cb219dc31688711b9231ac6d2c903147d31ae6258dc90b0201c42e788f7147631245198c7d116222d46948a130f0a0fcc51b82b91eda285c4488be108c212a2625cdb314860244046806f00da01c45138c2b18d628fc2e288390cee238447d88f70c5618e45238a1b147624fc3068da5145e21b48958a0f238e1c146258a32a38f21b4434835d1ab1327e2338c9e9b4b36cc52188e1148e21b4670c8f71b1a28ea635ca071b4a16fc6158a270122023467085c318d619da670ca1f140e36942df8ce10b7e2142635c64318d6291a8e2c873074e226a8e1c81b0ace25ca6d2cda5140d47061dc843a8a47148c29487d4a37f1e246da4db391da28fc46d88f11b6546f602782b905ea20742b580c4a3770fe45e151b789f217f26d7c8211b5d376611d87389b831c843664db3811a37040488dd90c5619dc2d688f51436291c4108a3b236e36cc4264de59266065a6ecc8f51436291c4108dc1147601bc03680711bca28bc8dd83f3142e34a451b83ab079e3fec1a38dd8a373024404691b90ced37664108dd9236e281a8ddca471bca28bc51d882100de01b40388d29116a22e451b886b10f221dc3c28767142e24fc3988e570c3a13e411c83ab127a0e2c2b586010cba46e631c8dff144d37666ec8a271bfe16b42e888550df6287a6ecc5c71bb2287c6b38c4e9bb31bec6ec8854a36f240c51151b58df6372a6f2c82114761bbc5d08de4a36708e449e4de591ea286c3778dff144e313c6a1c33b1a860d4c6f251b18dea21328d7c2f701362f9a124c249087546b61d0843aa35704ec1ce518fa31e30aa8d4c5b519b9469e3068898a343468451951a5905236d28d1c74f0d25468647688e1148612d452351618de245828cfc3f91171467609d8604a3371ba44294bcf814e2f3a8ccc08d011601b48ca4dffa31e37fc50f8825232f21343808a0aa32b047c08e809b01e9464e39d87f89c03211440e4dff904a380436c8dfe9c033804048808b00a61384271845909053b1e048808d1d8d38067008a330122022c38384e109c6288c24384670ab22094048808d0b0e18ac33b91918c1215da700c5811c021ab4048808b00e21b643749097143d463e2d88a22a12f138484b84e2981b1da423c87310a7211925cdc40b06b2016c8c6815902be2e6c1ca8457112209c460682f2a31b0d6417a518b85760ae45529189874e2a8a8c3c3cf05760e5a8c2caa315a63df45655183864e016419251819052378a8bfc165197e45f600880c4a2f7224411c8736a2e70bdc179816322e545e615d82f322ef0f2c1e68060a2eb0af417b82f30d4a1a9c0b1851b22e7098403049218e52097c4908c56a2e30b1c16489b8a2df08dc3df8732a2db0e742fb873684d309a482e516b913222743aa83b1122545a6408881507320e7c0b3825300c1459e1b4803ea2cb0a0c21a807b0f95458e2db8cdca2c31cf466a515f8ad615a44dc515d8a3a059c030515b82ae04fa880c5fd0bfe224c0be8157027943de8028696a1c3284c0058009001a26e24b2c8450d9e1b3424c8201006d1d7602689650eb93c360538f0ca1ab281c005800d0012259a867c2a9065e0bfa854c81b10260c8c193818901dd428e27190a309bd) (q (ReplayFast.packedGroup 6 0x4906074832aa47f01e403e84a9247b0044077523b8f8623528f6c18323d948e639f8a98a46f1c0c36752358e0e1b3a919c133073948c61188732a45f16fc547522d8f2a2a62915c5530ced48a639d91c49273247449c5227904e2e12148c3b9052210ea912c9951521488e0738072a4430624056521f8c12337a90ec5b30b150c1e1ff82b1060d036606c8072a4370fbc45b5219905a22c290bc86d18f9485625a8a9aa42720a44585211849e0a7a907c5c50b41483610186cea41709741cb5209891e1e5461f5207804613e42788133027601844908074a40b21b463252038f2a286a900c60d19bd47fe43688b0a3fb337454b51fb8dbe30fa8fcccd7153147de54482b1150d47d628884fca3e72b1c0e88a6ca3e3181c2fe815d027947be566874f158d47b6051813ca3d71b7c36d8af6a3d3008c004897ca3cf19e48f34bb98cf22ee2841ca9b21062a5a8f3c6b50dc21b6c53f51e584660e5a8f1c0e10b4947860b183eca3bf0e7c0de8206a3bb2efc53251db83d22f0a8eccb9d1505475e011800b001a00244d651d589be138428a8482a3a706245ee51d188ce137a8e7c281125d473607585a4925f008c49751cb806a00cc19551bb8e9e2e7205ac2cd016940ee39e903a812f22bc04b4da9905236a289bc3392375431e41091369fab1c147ea4f1d8e463c726f4c3331bd13fb636d8fec9a1f20a46874efb858a3bea3e3c02302b201823e2c7c500fa1f1a6e3c343218d0106457804080431bc46e3401d803a0082013c01d004d428601790a09f030aac7c04097859a025a754c75f1d5136a643a8da89e4721e47914c0d89ce30328d8c5bb236146ee41591baa21b0aac88651c98696322a7ead00b1fa928c64d38a309e370ddc78d4e4f90f2393a8e3c821116131fe4168c7e9bd320cc6f44cd9868a3362245c82b091544e61a19138a0b721cc82d50ad8b7242b279cc53b1e71343e3408d0e93c31b844f051618cf645828c0c795230105c64478170a25322448944c1b9056306a8a8c82b22a1249e43b8926989b00bc6264fc590863f125e0c8371781369e43c8da69df7211c77d4e5190f239428c3c887230d3b4e4478ed292171edc48549b1908e26c2800c2c120013f4e13c8fd2940f14c4503497f837225fa633c0a318cd46f626f852d09c546e6011800b001200344b051b38e9e47128d0c0230016002400689c0996b32d48cc51578146455a8ccc023001200340058e2c986f008c61b492f801624ba734c8471cd1465e41d8363128d36161db83451b09463e3e68732a2db0d6420b8322a0b30ffc6174fbd83d230ba734c8851cd13e3e00781dd17cd35e61978d789ec70fe47a7c1f1219d3b1e22e847c9d0b0b1c40e4dff876e0852110c03b069e08826e4c841058210841914dc58572211c071835b064d370e15c8be7235e003c8c14db390e641626d7c3a721ad36b641e888d103936961fc90ce9ae30b046e74d6d904e359e19f884e9ab306fc1024d478e0a20dc4344d438372078a69ac2390e652fee2b18bfa9a1b003c0644cc581461802656c3f11a1931a600781b717cd316e154830298970d4c6e54c2b907a1eb46564bf7922200625e1c6790d6d291e0f381c294870d8c0774a3f85723faa51dc88700dd28be2b1806e944f06dc0f14a2386a2322a50fc7531225286e41686790dc22f5a50bc7891ca5284e4168dd2940f117c255493d8ace2072452c82d1785008e0118a2281231bfc046c73f1a6501c61db82a905b901be4238c5a80db1f3472b404f801e04f2011c04f00460244046806f00da01c42ac855b144e30ac49f85c70c7219da027c93d114a291c011804f0ba6174451f8a1f1042465a045c8b502ee1622027c93d009e286c4528a47004636cc521808d011601bc036807111f623f451f8a3b1bfe30ac8dc893f0c1a15e4057811f1b86258a49ec04f143636cc52188a5148e008c048808d00de01b403885ad11f623f451f8a3b1bfe463c2dd8a270cee46e450f893f1ace18342ad896301220234045811f023a02bc2cf8d710af911be1dd82e58c2e2272027c023009e174450f85ad114a291c1728a3f1042281c6d640518c2a11bc2bb404f914a291c1728a3f104236cc521843710da008c048808d011601bc028804f1bfe289c61586770c5624f463e88b514260fbc1f980e306b6285c08b83ed0582389c0648d6d072a003c742493d8c5637fc513808d0116047c08e8d471ab10b964528a47004636cc5218091011a022c036807105ca174c33b862b145e0da408f80bf18962fdc1f783f907e6284c50b8cc505720c8c32c8893103a17d42b4839f037a24f2625c839107646625fbc8a5148e008c07b8bf7105a37247de4bf7811a008c2e98db31486229452382e5012219dc51bc62b146721b445a4a2f90da28bc1b18d58945f0234045804f023e047404d80c8941f0d8c4344a0b9122361a503ca07144e16c460e83511415281e4528a471042008c048808b0b8e350c89b884f143e1b6463449bf85163d3a48dc3251ec60c82452c023114a37244df88e1147e239448d48a5944e171c45249bf91c228fc2d685b1114b02440468a271856190c33b40ff8866014e0de839e8047312c2ac8a070b6636cc521806f00da013c0388dc9114a185c3068615127e2fdc07f8a3f11c223ec47b8a47143628ec0298a13086625dc50780230742) (ReplayFast.packedGroup 6 0x4bc67b8803901c6037c973814106b60ae440f86d70636080c978897ca5ef0bdc17a8c21130224e2978c82515fe191c412881f0ff62354440888b05ea2c7458883a11a43183444e40399ee24b9c0a0835b0572209440f8c43064e0c940f48203040210a401a8c3709461f047a98d2114ea2b6497283510d9a1b6479b85d11632046c1498039043d34860a0881f1ee20d6c15c832725ce080401a8325085230dc25187c11a42118c323853d0cea15243388f7f9e0a0472690c81f02820d6c15c8327064a10a461b8647104a207c0a08f7106b60ae4193820325ce080401a8325085230dc2518f53018602bc6218ad914ea0d443e086cd1efe16b46908f3725662c6468e8b129a4316b44128aff10964bc469052f591ca1c82690c7ff1a413dfe0a08f7105720d6c40f832703d2080c192842925ce080401a8c3709463d4c4128c4315b23dfc57f80c3015e1f04366884b25e71ffc9758aed0b764bc4690cd2108c94bc622d84e700c2239439092ef83be45cc35452eba566152429e83e709b53dfe4128a7506a2207c3e084a30d9a1b6401c8f051e6e34ec58c4f539ea615942d54f71a5ce05041ad82b91046209440f8b151efe371407183ef084e105c21491b90caa4bac2b28035036e29ec17b82f307423dc4782811125db126c2d14f7190462b7c1a88825162a171c7b8811ca5d7208c4128b1502820d6c15c881f1efe10a421391b90caa4ba62e38fbea5cf0d6c15c881f001e036c8c192e702814b9678292e4a5cf207c1ad82b901b60c9c1928429186e02fc97292e7093a3c12973c0bf01b60ae440f835b064e0c942148c370f82003c9728f050d9a1c1c61052e5823619cc08a4141a5ca0d6c15c88231042209440f8b1f16863dfc6e280e30406080497380350ace02fc7e480ad1e0a061408a8ef30862069c0a052e79042208c5a18825163e038c40f84a525cd4b961ad82b910462084412881f25ca2c7c5a18f7f1b8a038c1018201083e3cc4974897b25cf159497352e99b8a0d6c15c8f7f083e080c79880e30ace4b9e2e385a6a5cb0d6c15c84211b920c947bf80df162a080c49787c10c8e4b8e210888d11a9490e31f9242a5c30afc15e897aa5bf09cc04752dd8e02214a88ec79d22394b6e1af8c1e8b53030c17a45a38b4616a2651c5d10572211c6e280e31efe38ac6518c368bc718342f152d98fea1fb4131493987ae0f54030420d8c0217f409984f100c107e61db826708760b6c88f820d03f224e40eb46b190da0fe441686b111654b5e40b873913de3f4a96ac5690ad62582758c89107a23ac2969c823104e2ac21a0c34114a20cec526434186a60d0455252d190fa21ec56252cf910e2072966c253047d4b2619692c710824b24191841715b2238458d92cb86a229d2964c2c50586466436b84a313914b1e4228427040648ec40c8322a58b068c21480df031d4b0e37e87d49edf1b3c7b786d2a5832de458a52bf846a002a95ec1bd047e01f47a192bb8dae1b3c95cc70709514ade100871ea56b0f1c1e28060a5671c1c65a52b1915a4abe1e992ad87a20182955c81717c61ccc5d482610a261e0a954c87711654a9e53a86f716254a9640b88130f82235429b86d698e7205c409864718e54a8e1db8e98a543102c191529f94ea0d4456c529d891e18b4577496990422f7c613896884930934124529b845a0e5a94cc39124914a5e19682f71eb54a5644792830e6e09f43d48ff0a5274a4c53c86eb165d4a4e36e86f714f5248659b86f71505008e0118920a2bb008c8ae51678046459a8b4c02322d145ce0119172a2f3008c8bc5175804645d2001c02300053cf60118f3c92fb008c4be4c0f8046303a79dc0231e753cc60118f309de7008c7794ef180463bc2761c0231d853ace0118eb28017008c005400980460022006c02300193d4e0118f528efb008c3be4e3b804638ea6cbc0231b2d315e0118c569a0f008c6834cc38046330a659c02319650f6e01183da8c43008c3104bb780462eda01fc023007d2f760118bdc80c3008c0304bb180462ec25cfc023173d2ea60118ba898ab208c62a52918e161ebc24e86d0a51f2cac60d8b56a51b008c4978009001a002c01b86d0a51719e436e8692a5130d4c2dc88549b6316d46d85287868e2de2696c67b1a594a160ad813e9fdf008c0068fee9a3314dc29d8d18a507223c398528196a20fe4571527f906235fa8bbc02322ed49f6130825f05f549ee4418eb6a4f3030c1b28f06a4ef347442a8a790df6402c538527580462e7c39952738b4216ac2e580ec9fe3008c0068ff0a4e3008c00187711cb5474e0118845064e1b4c8e986cea4df16b45b88adf24de2c5460e882506a6213452e86fb0ba22bca937c5ad16e22b7c936c5ad0b86171c5798a5d0df60d4c42a526b8e7e4712934ccd71675499e29a92658ac6181c5fd85fd02ba47b25b8c82316e1498e4468423072e09f446a4eb5831a3ad2930c3f907fe2b9c6c18ad0a4bf1b6438086fd0dd62bec5a78b410f5a30e292ec81524b71b4c36692598502081292bc1c504314956929856b0ad226b4436897aa4a7494c5ab88711659494e4368877165549465a7886d16a1493e594887716a9493639b873104fa08ea925c023001600240068944a49309ec11d46b983e21ae2923c53108be13ea922c01309ea08f2921c02309e2018430f812d0c01))))) (q (q (q (ReplayFast.packedGroup 6 0x49dc5748353189625ec2b285ab0b420c6c2d6932da29a1b4a625c821007230ac533927715d20d4c4118b43104a2c7c68a86d9189632642d14c4b903e20844118c2b1686080436b87851a2a00e4533927715d224f40c48f7126662d445a58c4b16721cf47298a8498971c1c6258afca4ef30ac410881f0572209458f8823168624f41ac841524ee2d4499b86fd0072299c1aa932d161d4ce607485670b554cde615882115094cd620a8c3705720d6420991e9064d49de7b885ab064e159c2b2820112f53dc618d93310dad24f6410882318562d0c4128b1f0072299c15c881f1ee224f493b881d01d22a141aa8565161e25ec2df914d1a2949de21785ab24db159c2b2897a927b0ae4252926d085e24f44bd526d8572167440e4f71904200e46158a6710462d0c5428355104a2c7c40f881724ee3dc499a849f24da2bf299aca67150a0d542d585a1266216b497a8b50a6671eec3dc91e8a6631ebc3d891e89ee3207c4108c2b0072299c4128b1f10462d0c5428f710dae1b3c24f8afd0b821b646814f7194ce49dc40b8a8504063cc436685a10db23dc293bc817150a03ac73e85ab093e2bf43808f718b5a340a615c0390572208c40f8c2b08523dc4075865718860cac93b8a5115be29bc99588d5102e39f42d585ad093e2b543808d02a4ef0ae440f8c2b08523dc40758325065a0cac32b80391046239446d927711aa4cac52e8a7b167a2c14997c6fd265b16fc42a531b9276245a93bc81f10464cb498d80eb0cae39f42d6881f102e16ac445888d10464cb4995849f24ee293c52c931f14a949de93b8a7f24da2bda93bd2f524ed4cb6214865701d62d3c5a08a830dfa4cac46a8c991cf94cae32b80eb085201e421786cb1ea616ac2b38072a6531df43fc526d8e02372a92fd25f10a93dc64128f7111b62c727b8c82524da3dc2984c4f9249949b64128c2b14ea4c24324926ca61320944118b150f0a1eb47af8b190dfa0232936c825185610a440f88d525c6222458b882515860e9c9368cb38ff63a62615c039104a30ac621930907de10846598a5715b22b0c1a98a7511b62c741d3843b052649b64728b1899674c2421384211856310c01c881f0c8649b499293271ea6168c2d585c30ace259c4e093270b4616b41a98cb2a64f12942538009006d32ce7a985ab0ace38b43d68cb310a94c96100800b0f823b62936c82315be49b4564532391b62d02990c161035d4c7e1d38214a4db208c58288db16820e9c9368563042a2c8a936c81f0c861694411926d11ca2cf298ac00d0012002c4e453098572207c6158325065a0cac6218039104a4c54101892f0f82191c63992e326124c6456188db11ca2c5c56c8b1d263b49ac58c53159046297453d8b050b7e239498a531b90462c143fd888d11162b2459183a71a414c661018f310b554c5659e92f58dfa2152978c6fd14f539b64458e6c9857239461552638f6a1ecc4be4c2b8072208c9788a5d18562cf493185ad0b864bd4579530d8e761a92625c6fb1895498e41192f1167a30ac321803901d20ae4425930d24c6126c2a48db90aca01dc98a830f1f1e1c6498bc03f09c14c564118643103e126c5828db90ac62c8c46d930916822cec989c60d19ad498e41192f1167a30ac32182b923d2109c46d8b4111d22b7c98987bf16761cfc93153139046207c3fd92e311aa2b2444483a726233a6459d530fa3d2109c07491cf03fa235401988171ce1498e40f87fb113647141d0926315914c3641192f1167a00e452e8af30b824bd637d92f4a6171704681530991121ef446a52f59a0629ea978cc2b01d200e415c881f25f24bc436786d70b2e1294253849f0b3e00cc8f492e3258e109c91d835911024bd40ee87030386089c98282f9260f4c1c0b280c4a60f0314981c05d02be4c0a982c3e900ba05840b39303854219da978d2f9185603a401c82b90626080c100897d1e6200cc978930198422f9c06292ff80b6078a97ac84b25e94bc632a85651b7216b440f86cd0db21c0c47492f114de292453f835324ed4bc62d688e91a0632c452852e78d9e080c65a4c2b807220949738ad9185603bc0538823162a236c58e92f11ae620944468c1315854bc631e8b110c1a2bfa973cc2b104a208c58a82b9103e0d6497d864723d138f612b808e985700e4077809b001e20944118b15103e38f46158f7191d22b6271ed2f90db238f4576920d1ee212748f44e3d8e0229d2615c03901de004471e92e70a6230ac25452e7903e20944118b150072295c1a980ef0136003c7b88dcb15d93dc697c901105721b5c9598313184138f64128823162a4be440f8e3d15da3dc4615853d202247a2615c81f104a208c58a92f925c62b0c3fd849d23d2080c213923b110222246158b1d162e2c64964c3a71d313dc64128e3d15da208c58a92f9103e3dc424e84c9241a47a27b8c8251c7a2bb440f8823162a4be4808854923d138f641280391896295a0a0c29f1c7900e615c8825103e0d6c0a092e71ee200e406f80e325f24bec4be92f100ee080436786d70db2127429b8aed25922bfc97ec5bb10a94bce0ee82f6a5e300e406f92e7103e0ae41ad81411ee24bec4be92f901c6128c97886d7015e030c08481050636191c4128aff103e128c366884b11aa205c97952fb8406109c19152f19ee2050401c80df25e24be63e087c323d1) (ReplayFast.packedGroup 6 0xe2411c0db06e9049e3fe8e048073208c412812714ea2c6440f8195264622fc01c8a910ff633e47af8647262a080c46d88e9163a2b645c9873b0e7e1d3c58b8b1312161cc4367845f25713d7e40f88d525c623a41f78ac31ee62b6267cc4290c922352411c825024e29d458c86fd032a208c3c28f5f11b623a458e808d15b132ce06f83749933061c160839f1d6a094c11e48bf824e065441288e51632209401c8127152206544468ac311022c741d6888919662c5a093c195103e00e49918f531032212c46088bf1932049c10192c70656038c47483749933065440f93231ea622fc4608881103203ac73e83250b5a0cb464c925f1505326601c81952646207c7a9888d1112230445f80eb1cfa16b440c8325065a205c2d5849f193220843fd934b19f22b2c9a68cdb19ae2af44738acca69b1834560534b80720654991881f1ea6222446088bf01d639f42d68819064a0cb440b85ab093e32641bd86c710020eb46d9873b11ca3bfc73b86a4993329a46478a8c824f207c01c819526463d4c45e88bf102e4c9499385ab0b421b3407185ad0db2049c5348d031495049e64c834b024d326636c8c98a693195c32a934904064d2c1618dcb0dad4d2e101832b1706167c7a05349858a002410192409ea7190c7a9800f26724d242138429264d4d2699c82c511aa1b2c9204f53a692235491d8ceb085e372c2d58f53103600d41955349884e10a44659325264e466403b926d268f0c6c36b532390464c8c59e88e503294c8e4118195264623a456f532d858601ca991c03910462a5c9968b41076e29ec37e93230696200416e88550ae22c12991c823032a4c8c01c8823152e06543fd88e919b62b7a997c42708520032996c8db032949b600684a11ea545363fd92a29e2b1cfc6d94e6181722af47c08ae69b97129401b4ceb81d64be25c1c37b0656490497c932f006524f62df85bb14a50dee2148f14832b20845428821104a2c7c4118b43032a49b4100881b103e0dec5c1849f064e0cb449e8b0f25fa2bf25c1c82510422c7c1bd88231686065493682011036207c19586d7266e168c2d686d30db20c9c196885486f7208440f88231686209458f819524da08042ce86d30db22c3c0718a670b7e340c54241959042208c5a18825163e207c6e5837b01d606541018f311cc224ba0cac37b1042208c5a18825163e038c533819515fa127c67585bf161d06561bd882110462d0c4128b1f01c6299c01c8aa1032a2ba4425881f0b822e0c67584a51f960dd41914ceb903e20844118b4300722a840ca8ae9068e4cb25c1c34706320c3c8a691d286f7207c4128821163e372c2d288231686169c2528fcb268e0cac0c684a700722a840ca8ae9068e2e0c1bd897a9707002c20e827b15a633ac0e1437b87de20043fd8009083a2b4c1d182dd17060dea9a3c82110462d0c4128b1f1b96207c2d293438406080479e533f894e38ec20e841f2331372e01c8821154206545748a850b5a0d1c4108dcb104220942e18b1ea66f312c99b533b86ea0c9a6e5cc8f15f9348e8e786d2832b20844118b43104a2c7c40f8d231b96065410182012676328449780eb267b3cf42d5533b9042208c5a18a851a46372c4128b1f103e1b643858afd267616b42e085a701c6299a99dc03910424cec55041959a46372c01c88211542208c5a18825163e207c0ca82c30da61b5c36c87af0f622a1493b834b01d632642d341959b9620844118b43104a2c7c40f933f2686065493b87b10dad065640f882110462d0c6e58825163e06541af8a67065a1ebc948933d0da14d0e36b87af0f62002a99fc0eb082a0caa6e5c82100722a844118b43104a2c7c40f84a5093e3f2c57e8a8506961c0499f819506be372a99fc82110462d0c4128b1f093e2bf4380803915420d2c2528fcb103e080c7988e2b1b97372c533533d95fa1b646e5533b86962152997c4a50dad348e4108b5110462d0c4128b1f00722c3c5508d2314ce2a141a6932e9ee3102c1cc4d239f9230ae7828d50832b0c9c19180eb08263dc425391e882db05b407e40399046208441280391856299c58f8b43032a127c9a14195904230ac4128b1f1a4606544118b430572207c99d933f12f64cf4920533f9856208401c8a67267e4d0e9a18afca68b1a7c8d75343950a4c2e380930aa67f065499f818b1042208c6158b43104a2c7c99d8a850572207c320800d04060c8c36b86d306b21e1499893330e0e2ba45a88b4b16724d0639e8e52a67f20844118c2b1686209458f8d232676065415c881f06564cf61018f3ca67720846158825163e06540c6933b0c8230da99dc82118560654691933710462d0c40f86d6a66f063429d828324ef0024006897a9a4720844118c2b168608040ca8825163e0ae4425881f150a24f46918afd24ee129c2cf832b031a002c13d81c3038a077459c87fd17da2c3a93bc2010572345436b853b189610bc0c591e926623d0c0ee87209a4720846158825163e208c5a1893d0402065415c87fd103e127c68a86d70e0e1c2c29d8b3916a2312c217818b23d24ccc7a18b4b038a348a625c53b031a0a0c005493d8db21c0468a849f15f9065641080391856299c40f893d104a2c7c4118b431896129c99a8ae906a6127c57e85c1191e2a12080c1950201312e49e8821104630ac5a18825163e00e4533881f2672)) (q (ReplayFast.packedGroup 6 0x4f1e9e3807b0026003c9e6d3cd2786180a9e6c07b0026003c40b888f0bfe1f1409e805d08fa1314269853ca797004c0078563108e17fc09e805d08fa4f2626a84c50b414f1e161869f00fa004c7698707040211f49dac1c300be08fa9d9c07b188a4edc009800f0e2211f402e813d276a01ec007805d027a4eca9e2cc4500f6004c007865127724f0e09e805d02ae4f0623e93bf89aa134c33b53bd807220bc59f53b7988a01ec1f3800f0026120c02e813d276d4eee22288aca773222c3288602a76f4ecc9dac63b0c054ece40b863b0bfd4ec65a58b571e3a2ce29d7d3a1272a4ec470393aea7632cc45898b2f15e2123c68753af8d2e3c7454c81d114f94e5678f8b56a7234e449ca8b1ea75b4e5445a53ab90da21d45a45389968e460459f5371916621346fecdfd168d4da65988795165d311631d8c4526d21c449c487e526e14ea64268b3ea6d318ec9b453a79a0a2cfa9b4c013188a0f9c3f29368a74b00e442653a380fa01ec17982f9018a399c1ad8432a73b2bec9ce8b4ea7432cdc5a08a831a722a7a9c5ca8516722d0c9b2d1bb154131169b28c450e2618ec9c5539fa2c62c7a9cecb1d169226d45a0539b9a8a2d0a9cccb3d1a0a2d129cbcb3d091e2bda8b1cafd1686458c5334c45a6ca3114009848307ce120428a84c50e1a18ec9c753959052391a703ce0716621a04597539396ae2d246828b40a6eb21b44378b4aa6cb18ec9ba8c452716135426284d30e0e4d949c75391905e391a9c7d17b271b1f1429e538ba7121a7c62282c71126004c23e93710a1e45ec30187c507221b0c0e153898d3e0b1c449807d0ac601bc40e860110860e449c3c20b03854d9633b844926c94e1659b8a9f1506472601c91c8a7072d4453f8b3316322d3454d882b23914dd631d8c450026120424184d50a2a4dd433b844911fd4e0631d85fca6ff212440e537d8d8a20729bdcb4f16a62d2467d8b36a6f32c0c5838b0919f62c2a9aecb1b16262c6467d8b16988b0b1c449807d002610843289375188a4d74389869f0e0a082c0e1847d0722143c301535d802619449ba8c4509060f9c240851526d21354386935ca6ef4ddc419883116294dde555882f15614dd6449936b09d24ac29b5c8930c060e0c4564c45988a4daa9b9c48f1afd311634f865108221084163889300fa0fbc36c88cb118e20742ab856326e2135426284d30e0e11ec33b853d0416064427b81c3070208b4030815f05f231149b98ae716a62d04541834718a94dce9b6904b156e2cfc5a382a910de3892622ca8715162a7454d8a69067e31129b8c69f058e224c009847d0a1e1454301853d072212b49b7c6c703854db601c8ab710662c6a9b5c6510026232c1f393698906120428a84c50a794d9e3c38e62a6cb13a400993639126120c38992b111fd4d861e98060a6bf18fc0c08676a6bb0a0c62586770302232c00587c509ee45ea268c4d126b7145423e5359865a0cd419390e0a6af210c2d353558266058c1ce4bd197a20bfa4c9c99312b94d4e28e9282a6a301842788eb2a46745dc919534f8312060c1cf534d84fe10ca991c183014603d2183c82d060d4b4e5a0860d16450fae02e805f07d54b26782811e9de32244778527780721b745e1525f8b6218e458f51b7911e15a48db4bc78ad62f1a8dac03923371e1c34086e30d69444e01c834d23351e660f787990d6d39263228641104f002c93b41518e9e1a52073c2bb02a100e601c882701cd34763d487ab23d1208669585770ab62c4220cc061127216a2082c5150541039e20c8e4910422aec08280e7155120963db9322820b195432b90e081cf208455d8e4925a6106408284a721c23474212841b15462a940738563155a236c98f8ab881cf106472492d3020a129c87088211576347420d8825156a039c24f8aa70b761bec40f85a50b8e497a822c81d057a0afc01b4d1d90422aec4748825156a347455c80e725a63924082849f154e1bec4108abb103e2a9482285c71cfa23543c287b715661cfc6998a6aa08b209455a92d31c92041424f8aa70b761bec92f4d1d9042236c55d40e790422aec96484191c924b4c08284a721c2038407384a50b2e207c2ce8e330306127c55385bb104a2ad44108abb0ffe1fec4258d1d1b1a2abc2bc8a4d015e02e454382bd03ba4bcc17c844d06e53476304860d22262ab2658cf5b10a904164108abb11d2209455a8e49020a170c2e391b4820b4b4c9a78825156a2a944108abb1c92106440f85a10b46206c2b2856300662ab4658934d155e1bbc68e80e112fa4be497588db0dae04140868ab9036e0bdc535874f208a2a1a68ec825156a29341a085bf1a394d369698825156a208455d8e490e0e4d3455988db26262ae2658c825156a2a9c37d8aa50b7632c29a7c0391c9220844138abb0c86209455a881f0ace16ac2d080dd0b8646d65268341236a2a9a9a6c7b7187132c66588a6aa6970afc15e8dcaa4bf0d0442a4419904e00e44128ab50832208455d92d30f86392440f87fb0c86236c46a8ab911d222344448aa524be2a8a991c88911a91066410882700722aec1f7841908462a945518a6b2592209c01c8825156a0e9c7b952c991b62ae295cd1b31549497e9648ab29ee70d446ad4f5f8b8e03b2702c27f040922fe32b8655125d209601c8821104e239455d41958e762e4a01cc19511ca) (q (ReplayFast.packedGroup 6 0x120aa2cc811111610c421a88190e1601649f987e50a79513e72c83e7289e17faa2bc63b0019008659c8b0f16962bf45ab8b510cf60082a27c88b031a10c421a8811103218ec61b93f3a3d24eb622383269cb34eb49f993bb275a0f9c52394010c0a17f49f988cd00f20ca4a27883b1cb2514e4ce88aca89f4eb41f38a4728024fcc2fe88cd10fa18ac13f828307de119c4789453288e513aa2ac15b23d9514e233887d283e0724a28487d90fa21e443a8aca90fb2b4c43e8b4aa8a35114a27c8b528932ce45a58b5119f62d52a22c039288a2d52a23c039167e20a45aa53f380f20f9c9d68a4728021814a1285fd0c560fbc23386d927e618f4a23841328924fde38693f6a89b2cdca25cb49169e2a0c8448a9ea893104c31586391c96111c38c80790826510c9ef827f0506507c1f786d7102a308445a8e6f96aa39bc55053df813a4f7aa23c3e7280218142fe863d00f2509431583ef08ce1b6447f870d272a18e49c89443116951164158b1aa8873cd4568887d16915106158940b8ab238929f9c079284a1c2c38a88fd07de23349fa803927e6502aa1fc0a301de4f7c08f54018ad215ac03a53ada80223ec9d6543d961e50e657e8b43139a2c7aa1bc3a128754eb64458329283e09fc14188110dae206440b886b280a0f9c1f784670db250d4a1b84d5275a50e2a1dceff113550e62ff867710c644040518326a86f1b6423394351116507c13f828310221b5c435807907ce0fbca1285ff275b18ac9d65435910a222c9ca5401a83e09fc14188110dae500438c5433896a2d32a00d41f04fe0a0c40886d707de500447e86d9111650aaa18cb0d125a2c72a17caf5285b16ec583542ba7ea50a601c904aa84b120424280111de95006445942528020ca2a02c4d30a2a1212a00c4451116507c13f828310221b5c40c8e0707de119c36c844705e60714a009404a84b507c13f828310221b5c442807907ce291c1f784132852017402f9421285650942ff542b903204f404e81e305f150a6a0f88110dae205c1f38483090a004426a84d3284a509e8808676a84b222c9fa9409007221ac6165423925a2c1aa10c05d00be0fa2a0fc4c508b21202a0ec8b51e3d506e56e83b7152950669fc8abb10622d0aa0bc1d904c53a1e59e8a7f156a29847438b188b27164c25453ad8c724eb2a08c29315b939be01c8b3916a239bc55d535f9dfe504459b4c45807220b455b4a47988a004c9af8893148e1a7ca019415001604e40c685ff1c0613c411c847d0e661c1c38887cca82b0b1c13f94078466070aa01c423084a002a523d35f058e224c622801307de119c36c848307ce120402f917b098a500c0c68c4b001630dc1198423083a501c523862b27ef504c9d593f6a8274eac45a9394a8232d2439e8b4e948f3174523540f956e432c531540d8682213a5d1cb5500722ce45748b5117462aeaa05c62b116a502601c93e71671501e119862b058e224c36c8f41103e070c0f381c518ba4eac45a940596722d2c33d8696a80745ec163889307de1b649b585ff0bfa04e41c88813001630dc141842303863d040e293951c0e500634b93ff965e460459853ef967a40ec59d53aba6ea4eaa9f6ca7514462b629f3ca8514462ba29afcc4527da134c26a93ef0d3e1c1c38993e71c06223c9f8935f00154ff6787887915a14fc6141827b0e654f9e1f793e727e218ac0c68c4b001630dc941827b0386206c40c82bd0c0a056c456863d27e618e49c888b527f72a145aa8aa106962a145a18c5516a94fc62ff812d001630dc13d81c3103620642fe53ef988a4fb4262801308ce120c1f393eb00ba4f9c00786d9001604f414185ff250618ac9f793f10c0a204c2b18f4127224fec38a88fb065223b49f983ef082622d49b3ca8516ae2ce45a18b4b15d22d441499366a7f74fec4788718a7f707141f786d926e24fce78793aba7562d5a9f8c00b05060fbc435881127e60ca447d93f0a7ef4fdc9fcc829105a2ac29fbc8010ffe2d0c5a58e2515754fc60058f41038a4fc29b8ce0726e1497e92f8b0ea7e70a0c4088f4107de104c9f953f5a7122d529f9ce07110a21ac0e286d927e21c5434b8ac716622cdc56e926b16654fc670386d90c724dc634b939116062c4c59c93710b624e229f7c00f027a18f42ff4bd3966e2d3c5e98b48a7db004c240847d0d3e017428793e7a7ce4fae0c681850bff17fc40b8602a7cf002c61b93e704f64fa640c81c2a7cf003c0058c37027a09ec302881b03854f96214842700154f7e0ac813ca76f4edc54d4d19858601f403d800f1da62114100881d0386346411f805b027a17fc29885351a2d4ede54b8a91153226d454653b3903a070c420820a988b311403e807b00261b649db869f276613a429884f70a5614cc81f847d09aa1c1c38893df08624f8e2248676a7c3158c42385a0a7bf4f1446d88e9183b30745838b09160a29cc58693dd15ad30769de8c1d27be21342d88a75163a2c5458b93dd15b14f7e59f8a8115ca2d1c5a993dd85261e1c9edc73f0fad30765a68a7f15c62c642d8835118394f6608d811d02be03229dec039277a2c6a9ebcb090ab22c629e3cb53169e2a0c55c910916814f162b18db8a76731149db807b00fa4f1421a93b30c764f1a9eac88507b622b29e9c93927a30d6417953cf9586156456053b58586004c23e92b72769) (ReplayFast.packedGroup 6 0x4fcc40c82c50c0a04f402e945708f94fce209863b27e552ee7ba8e69278217e434f8a472976206c2b485630ad652f4a2289a1138a00d4019896d064e06641af8966a97739a47ba93c10bf21a7c5239489103252f4a5d8f1527c723f49f154cb9dea2bac2da8afea7c71c7c26a84d327c55326701852b298e13549f14f15a88a1b643818707267652cc78a94bfa97e2b4278acf15296253162da85b115d552cea598b0ea6774ceca61cad116ae52fe04b8a9e9fbf3f7c55054bb8bf21a7c9e08e69148e522440c94bd08263dd4a5d94c3297e135426293e0a97f1b64a5f94790b5a5312a63c50f08b611f2a62c9b1298a2d045a98b4f153e29941a689d8a98b511c4268f14a8f31694a3c93e09e2b2b3c5a38b4d1e2a2a72a61c8fd1cd153068f685fea97f47a463185aaa97b4f4c1ac850f290a4f7c2ff54bba7821a7c36c8703264e16ac9f0831b061e038c2d694a729734ceca5bcad116ae2d4c5418a9f0072010299dd33b295f2134a2ecacf16aa025c54e533b807251745a3873f16993dd652393c12676231c7ba548d92720be299dc5690ad6521c31e93c30bfd3dd6445863d291139a69e085f90d3e291c1f7948d10fa0ca4218807d2802380c99d862b1eea2214456860502b64f7c09e82c51cd2207472c9445062252baa5ac26300c13dd699d862b27825234218807d1c06291ca00832910fa17e434f83ef1eea204440f883b108e0c4430293df295f5214a5754a99dea2b5a7bad33b0c5652342fc83ef29521c3c38287130c723dd2a58cac3012e2a427bad39110fa49ac7ba8b56a4d74e4443e926b296222d4a59cafd0b5e2c7a935cb0715822b5c9358b08a9634e4445a939aa95b1cfc58b539b95fa4e6c58f54a9a67618aca46887d07de52a4a569445295f22d4a4f54ad8c724ceaa55c039109d52a6a46933b148e4f04218827f050601f4194887d0bf21a7c1f786d90c7251dca2286d729520d6ca4280bf00ea11dc9fa8fa18c56213492f8ef51f422b02a54d3c108620a0c13f807d28ee1b5c194869f07de1b64a53832d28a35114a2854a7857246bc193533ba7825234218807d1c06291ca0085fd110a4ceaa52cb4b0e7e2d42a46c63d2919528e8528a4ea9372b6456a8adf136a2b8a9e0c07b1c064faa99dc8111032523419485f9148e0fbc218807d050609fc70185ff27be4cec00880a302620c9ca4d94770dae218c196869f0db2528417c835b284206bc9e054a1a722527c4279388a0130aac804549b9022206434f85ab0b4a1314433847d28420be44d88374a67710c403e8e030bfe4f7c13f82831022206434f8075220204f422c847708f2056c36b82f929364cec38782a1216d4cee1f7949f26764e22a34cb0d132a2c7299dd3df086209fc19486d91e0a4ceca4a85ad28d1527e5878ae9163e2a845aa949d868e2652a34c117061e047a99dc811103251a499d549b8dae0ca41f793e10b5616b407185c5292d52665ab88291681525e36c944729224e24a4ad4471099524e570918115bd52465878aa114ce06645aa548d948e222ca4694910ad215aca0080730855524630085fd030a380ca47c07d0855523644585f90d3e291c21488412912206c2b4856b006a00c40199487064e17fc9ef813d00ba056c0ab847d207e0be426a811706e9522e445883f0ac6522640e86010bfa02a4a43ce0308b601daa42c2b905ed47ce8f98a88a45b48b454b5483966a2d1c57c8b1b24122cfaa40cabb066a2a82a3fc3491b4551f601c8850a8f7192c423800d001238caa3cc0e9094200daa0ed41d17a551de262946ea8eb36cc54d547395c21e5456f547190221c2c36b946f88b212a2a34c0a301dd519e4269465a38a2b92a2ec039287f2b3c6d98a9ca8272d249fbc7951681434e4da8b128bf3434c47685f907ce434ca1f8a4708ce4fdc9b593eb0c7651929fbc8f121a750fc2fc83e727d6291c1f7945d2826519c869946928ae4fdaa36c83719794fde31584670db24fdc240546b80120052a34d45d2826224c160883b010212043868df30ad64b544d6899312f537ce41d8df2a1a7224c1f38bc70bfa15a424089ad12f6434c4ae5467948e17e4a1f941311260f9c38a84810ad218141c78e58a8c7518c4d05413a8ba0f9c9f583ef2825519600680091fde518e4b8895d19f60052a09c4670db2518c315863b00123fbc01c9412a8c7224c1f386d9178e17f42b48563289e51864e289a1262a517ea22892ca8bb224c1f393eb08ce1b64a2c800d0012475c4b8895d0e8a3c62a2dc1f1175d50fe2fc889307ce291c1f78423083a500430285fd070622b4a1f5451909e4fd25b6cb6d156e0cbc5724b6d96ba2db2a1fc467275b18ac36c86391c96504a77ac92d0b762bb272cc857103917e61f393eb148e119c72c85f9287e516c21a8431275a3bd4a2785fd0c56192c47988ef10fa0fbca284cb7857232daa2dc3e727d6516477a88cd0bfd50fe1f393eb283e1b64a1f843508624eb477a944f27014eb61f386051026206c2b4856b006600d49d6543f87ce51642338ef5287d516632885fd289f15a42b58076a87f4ee430285ff001a002461b91d71026234c4b8895d0dae3c722fcce59280a507c1f38a47289e06142fc942509aa135c77a853d102e17e440885a1111606142188435103251643e286c3088e0c9c0519101287d3bd600680091dea)))) (q (q (ReplayFast.packedGroup 6 0x536c36c870b0fca004c29e800d03020624a2183ef27ea22647928963082a111c9ff811d0e8a3d34a79cb0729e3265458b49639e4a204440c832912c6460a9ddc445179a15a428c8485283e0f9c00888d10c0e204423394430c121b64141827f0dae381c9dd871517a7536c5e953bb888a2f342b48519090a1354a0f83e70022234430388110b42291c141827f0dae4e4436c93bb29cf2c3458e892d16a5536e9af8898a7770f9c2228bcd0ad20044468860710221464141941f04fe1b5c13a827b090a13542d08467148e0fbc36c94430c124dc40e2861f00c235ae6748262948f00444688569111618f430348d182ba061409e4445888a223c9dd94e711a228de1d583d107a60e04030850f0e6d2346222888f29ce4fc49dd8a4707de2344a6d818d29ba35ac383871308ee511c51b897a9ad7536c0c68445111e539c9f888d1148e0fbca6392830a764cdc00691d710da35ac9ea54db91a2111444794e727e21a7c9dd8a470db246dc5e3943329b2271403b8033006e13c4a63903f09aa1c1c7f785a3288e536a468d3bb088a53c446988d12506395c2f9838d1b9d53c69dd842508221084222888f29ce4fc434f8a47236e2f1ca198077006a00dc4e089b909e2242c81f91b91fde254c19d8c54a9df45dc17c4a37946e26b2a76d38b16a1539e9dd8445111e291c1f783e727d64674a1994e72506234c99b853b001a53b439b8381115953b63c2848100ee26b4a758ecf1fdd53ae38a870d0f99539e1418b7f00e950ce44785ff07221cda9eac0091fde00e46164d6b8e1e35aa9ddc445111e4eec9f88a470db2539c0c68f39001a4dac23d871329d6475c9ea9432a9d706340048fef00720034925862b07de21cca7194d380123fbc01c864d29a5539e222888f27764fc452386d9236e4dac26a84c50e26536477080331342168c01c94e09dc3223c2b58ee1001153660c280730ad618029b5d4c726d611f2a6bc88f0bfa1804a63813d09aa134ca5ac1570ced4eee2228a47277550ce4668430a7832cd45aa8b5328662cfa9ddc88f07ce4fac2fc93bb289e3ce42fe53bb87ce223c006848326d7017c92645f985061cc2222ca470bf21a7c9e08445112652d49dd88ad07060f441e9837f07920184287847b08f246749b58605006a00cc31588cd102610cc193886329ad30b6616897aa777291c2fc869f088a52d49e086d927761c3c3828713298e4674a6c94e729d215a4006863b29a153a6a0c89b912e200544a9945b12c1539e44982c1081620ec40e856925aa27044d6897b12e200544a994e58f2a0232a6cd19d11261084a2c90e1001a46e47f88971002a517e418945aa777291c2fc869f088a52d49e083ef0db24eec9d5945f081652eca6c862b29ba515ca71c8b512f55366a5d94d911262f1ca68856929c32684a6fc9c529b724b44e454d9a756158ca68862b0c9622d441354d191262f1ca4385fca8bf1b649dd93c128be10caa5ac89300fa09ec13a94011c0646743028075070604cc23c94b4a8bf1b649dd945f2782107451794d929b61c1c388847729a253760048533233953464d08961002a53447ae89d8a9b718aca2b94d6a9b3107436c869f2776517c31593c12916535c38888fea9af28bca63919d134201dca448703108a52f2a45c2c1112615a423c881d062245e28cec8930ad64672a44c9c5139225bc99d8960945f224c517545f91262f1ca4385fd0ad2158c4d089c528be27229ddc63d0842108c44993c1178e522ca43936d28b200347f78e69a62a24b44e241f9931607e2222ce69088a22149dd53f3a9762d54a40884ea2272d2c57e8b51168631c458f4f7595fa2a145508b1f069616d44284d11968e2be459f8b1b0d0234422c9cb5515fa2a845a1911314cd11167ba8e69278217e434f8a4727e610d403e94011c06164c38787050e26111440a8811107218149ef844329ad1116a0c94432912111431c940ba882502a222d3c1086a01f4701940106ce11148c254ada7ae1564a5654d596922ae45a08f7d150552269e0843500fa318c7019401291217fc40c93df08865354a6b540b95a62d2c5878aa116862c7c55d82ab2815535ea0c944329925106a6b94411521535e706809715964f3c5518e25159151065448a8715322a3ca208a96a9ab16ac2d085cd18cd164e7ba93c127e610d403e8e03148e500473485f90d3e1b642c98815102218149ef844311fa5336a5d8dbea9932b4c5ab8aa127c752946d945939eea4fcc734859311fa4f8aa28d4b310994f8ea5d86d91b7f3e34a2e4593948e17e47348f7527e636fc9e0843500fa09fc14185931eea4f049f9843500fa380c52394011cd217e434f83ef0db211148c2832d0c72514299dc5592351461617982fb10324f7c30245938e0e1b5c22c85930952167c6194dbfa9764f0421a807d1c06500413f82830d3e52242ff881927be110c6df93e29e2b46145364dbf8db21c0c78a81c92676372c2d68dbea97700e46228b54a7e73dd473493c1148e0fbc36c841327e6204c408881f1076211442394d5299217f29f9ce6911f639a42098f752782291c1f786d9297618e4a2293f3299a53569fa94d3909a534631d800d0012533e8879314a99b18eca5ec7cb23314fce2fc8e692976291c31c862b08261c44381820727e6155c2b4856b25aa27244d091a912dd4fcea6384132782) (ReplayFast.packedGroup 6 0x1b645e68cbf0d3e1c1c388829d0c3e018479c954391264fc411895419cae1cdca58c4f70f993ce630e94471e7252c47c688cea963511c205910fa096414e4638b529e7318748bc844711fd2dce0c491e8919f511c5a38a81167e2d34a2d8ab6886b2acc39f8ab4853b11145e68cbf0e221c1c26984c50d3e001444985190db2108c20882a3053a10d430f806104620dfc72b8737119e17ac6e7443588424ddc2118411084a224c31e861d086a15ac2f588cb278e14f44639403262a443c5b9443588424ddc2088435278e3e34463cb4715022cfc5a685f9a7ba2b921c6c7871a650dfe1c6837f04c510d615d88c710390a763269536800b111428c85f90d3e0a7444793f1086a40fc0024435911e004ca7a8f39031a0032002c005053a223c2fc93f1088a146421a85eb197e4a0c39b87070e221f34a27822f29a510d62228fc7000a0a7444785f927e21a7c28c86d9197e13143838711288e106c30e9053086a06242d188492a7a4feca94945d125a52c2829d3e120a654e6a94945d2a3f24b4a83d4b1163d414e9e988fe8837179c941853b0f99001614e85f90d3e111428c841b29ea40fc002441b8bce234c9414005853a223c2fc84450a32182423386d92a7253d430f8061197e3f1c26b8707277a00142b585eb0e6e08bca704005a77a018444793f107de550c002951f0312060420d836f023a541c829551f911e4fc4a8f4005911e4fc421488412a823b7440e94f9058a001498a5543aa76547c463953c977720f47698bbb0f6e51dc6ac86d6a9eb15a4a7a55418852210440e94f905860b1498a8d2b138954fe19f8c54aa7b207478982bf00e554ee4208ddcaa730a7422285632a6e53d6447801109f253d2a9bccbf1f8e13149e25535950a2a8481e8a66853b0a74a99c65b0889534e30f8060930f2c342ac8b1c91a3205415e82bf1c6517be03a94d2853b17e434f84450a32182423386d90bde00442b4845b08b211dc468860710d62064408888b110a0a744c387052a66483c9c894c3272254a4a9a94b3296216bc55f8097151954d69c895351a5652c2a9acb4b19ae2d42a99c60929fe110c194835d2a62370c1d08f872a4b4e4444e8b4915f62c745a09373169d47e65839525161d261e4688607110a222c408881910d61a7c28c86d92a66261c38f5165a3f22a6a4c3c6d92a0216ac0c4898722ca49fca8acc370dad261e30495010c3e261aa80d44528ba3dd4a8a94b1012e2a3ca958a8c930f119ca8089b10b5a4e944c355338c1253fca998443065154cea989533136216ac1878be6aa6751146748b0d15f62c74a958b52aa630be4179835b01890a762f7856908b6111400888d10c0e22144458811103221ac2fc847708b21a7c28c83ef0db21c0c387861f053a0ca4221944727ea3d6c8294443888624e4a97c0c5294f0d94179429d8c3e018400980590ad2004430494a70cce0a72a96cb0b1a562c6a4c3cb0b14c62a7405c857e853b004c2d0944707de4fd4a8a952d113a0e84a87829d0826261aa8acac1157e21342d78ac2a94f0fbca8a89b10b560c3ca535515a88e4fd4a8a80c506b60bcc674952d961a2bec58e952b8b5e2132a92d18116095456a42832d2a13511c42754ff82ca059c17c5269a4d22cf293fc07b29fd353e56180cf149d3076247927e8bdf17e434f84450a321b6465f8fc7207e135c26284d30e0e1c4460e861d288e21f428c85ef065254240b29515088e549449c82f3013e353aa84c329288e21f430f95152a125496a2093faaa13542422155158ac65402a84d5091a9f0af4a7445ef8a3217bc0b288ff27a60324065809b035a353a9e9c2b927a553de0e180748bdf4f843e2944711fe104c20a85ef29ee206c2f59524a9ef104ca2394f72a2a53e4188831d0886046ca2e94952a4e54a65608b0f012e2a3aa93c5bf0b62295a2f7c8190bde5496221853d24963fec04b8826aa430ae417c4c1d8c3a3072a8ec35b05e5307628c903f278a4ef430483ef0c3e3074a9088e9277a510ca8e93c72a4a2b3c1d38ae4aa4b4ef45b59052aa43510c4458609084e2104a8a881b0ad60324062835b05e60e84a8ec89d29cd307628c93c50c3e0184a218609183a54742ab881b2a424ef4a91d297109d54865678b47167e2adc1588e24aa3b222c9f793c72a3a547e474842aaa3b510c13d82751ad530769e28c1caa372a045a6808d15c954669438a9eaa2f0d6ca424c1d882e3072a8ad4f729f22072a84c2bf0885258e29d800c8bf3258c44784452a12179c2fc818d179a004c79c800caa13258c44795090889544e59a8b3f0cf24eea76ec88f045e3b7400555118312061403982c50159543e1d683a7151554360568072aa1719e48d1550987ce2f34008856929e9541e7ae8f0315c954165638c1315b9414e4278acf15022cfc8298ab6aa07168426a851909095406a7e93e10b46380c0c494ff80fa10d2a7ec5a10b4620448f68606a9f72b4455c8ae7168227ac54154f985860b1403b54f7a7de380c00494f591a2181a9f7c07b030a380c30353bb966a2d4c8d18b4c92c7111430e896297a7213459a4963888a196c4b14a4794f64fbc597496388ce111428c83e7283e50145e6848509aa135ca2186090db24eec4b187150e1a381c5e949638ad20044468860710221684523860912c62c3458e8b530ab216c42bb4963a886)) (q (ReplayFast.packedGroup 6 0x4bde26984d50bfe19dca1388ff08a6003c04e92f69b7f2044241805d179a1c8426287190db21b5c9bc95610c7e18ec31c9199288a080c6df5561902220641f3872109a6135436c85ff0cee4f2447f91ed08a651140d6832528ba54a4a938f32a6f3120c02f88110e321c8426286d7144e20641f38bcd09a6135423386d92b16563c007809d017e55fc2ff862b0c7e18ec9bc94bd2892080ca3895272ac1563e4088e2d1e82509c31f958d8c76002aac5c2f705f21134a10558991162f34ac3c3e70c7a17f2ac2cabd07f22a8a222c445111e0f9c78855838696313aac0cacf156e369c5aa557f8b4e026c719557da57e395aabdc22f0e6d3c2e09681371e160182abcc183026e0cac0de807290470cac1918823006555de2fe956d0c0947de826871d0f4a4a0a794c00f24993c2e7d780729c1b4f7c17c49639c1a47da222c00508ce1b6447284451026205c40d85630ad62f342418481280a0f9c26a84d70e1623c44b14ccf9036204c195832306b63c324b1ce0700ba55cc31595771e16258c59a8b47199e2d4a4b1d395288a21f44b1884f065a3ca408e5577a72a18fc31d95752aee40244d08fef06be07f4077832aaaef0cb4a22884eaaeb0c94191803303fa47a2ab9c60320e204f2ab8c365023911164788444aadf0ffc554556d830e4f7aab3c8852abd1116472800508ce1b64222862b0c7e18e424084d509ae1c2cab3956b272a511443e884f12c60cb48ca8f29835a3ca2ab3c4672ace55ae59a9569968e3c745a95567979a18fc31d8639288a380c24195670c0a206440888fd00be5084427832d1eba0c8c5139184aacf017c02e8f2127be003c0f188fd2842213c19682fb1eb951c65678da7156d25f6422881928e200244be892f065551c63d8820328e15596325864f108e558c77d91e9201a38caab1c8470b4d258ea23955912c52d765ae8b6d150d5586a5d884c888b23f44728005179a1114aafc3e70bf911165e684450902135426284d30e1619dc3f287f52aaf120c1f3805f0bfe440429e817d001e0024104824105094fbe5408ae514062a72222c445288a1b64233943527de1c2caab9008aabb2b1c1f98adcaaaf1b64408881909060f9c02e85ff23da3a3c19253ef90222064826847f0bfe017428a91ed06561c7421786c70d86080c01a853d026e00229d1d04d08fe14642fe537195a20fcc5735009959e2b941f993f498e32b2c1f98ae092c72b3c55b83ff27e9111640893c910222064826847f0e3a017428c85ff23da16ac363832a871f002409e437f958e2b748048a94853b541444e8d8b1c45001636c83ef088a14640028893053a31c42b4845b12c64fbc9d1869f08ee1c3c382935d26e25064a69837f001a10cc47793ab0c76181c1c7881d10723076aa88c1caaa72cf457b8b19156a4f5c8528a60aaa322cca4ad4950f161e2459d5495967a1e545a2437f9126182413a948b06fe0e841e8881d275620e444e939ca74700144498c7112c615a49f7845b053a111428c8467090a1c5438686d90ad24dc4a6988930c124d749d19494aa8f18ec29e5495a72a4eac9af889929a94e8e9ae88ef07a210cca458b7f1cb14dc62b488932aa620d4aa84c71888a146414e8c710d3e40fa60ecb4315fa2d4455d8b1f183a2d2a9aec2c110762072638cbcd08892e8e44c8b5696ff0aecaa3429d888a187414e8b7f0d3e0014449856912c64fbc22d84450a32182436c8ba30c3e01849ae8c7129765514008861f00c215a444986d926e2522c006863b0c0e0e3c9d18f8ca91709ec13a8262a6e345dc7c64c7188b61164449856927de11dc30f801107de1074160954d145e522c006881d0f8a4fd4064863b06220c7429e86650cda0464a4a942f2a4e2bac5848b0518e22bfa9aec5691126108c20895530c0e0e441c182a304c54bae39f8ae297472dfc34f8005053a116c22285190c3e018432d85691126181c1c8838325b12dfe002829d1746258e22d856911261cdc9f88b7f0722181c0c689629747111430e8ba2a09f4de49ae8bd3125a2d1c8278b4c97470014449829d0ad24fbc2228519090a135c26a940526e2116422d860907de119c36c935f0cb6187c030955727564eec5d1803911322d045a78c3116ad2e8e36c95570ad2224c303838f07060e449758ba3081a003429e86bf103955667a6884e974752ec9dd83ef174610cc13a8263038a55629ddcb35168e19ec9dd5559a6be556434c8fb6aab7210c2d052eba6be0fbc20e840b27c22114006944525d61e14aac8b3516aa2d1c5408b4d142e2b92aacd3ab11665022aabc6d9084610849e2800d26da14f43e08e0726be1a4caaacb03162624b459a55538846194400655518c0e0e3c40e554d85823802a99c2310e6d4dc69b8861d08894dc62228519090a1c2c002829d08b61164a02954d09aa15a4008889308ce1b64a9986070c3e0e440308bad26e1553e5878b1f2a4e34aaa3dc53d00194dc61c78383072223f4449881d2756511c1f793f528f621249b8904b038a54c2a3dd4091c0e0fbca3d93ff04ea098c0e28696aa9b108c212800d0ca21ecc29e554b909a26829f7c18d27dd5526421881d05920b1c7195547858e0792a3dd47b086606240c685a2a8f7107c9f0864b001651eaaa2cb47169a335c5a954ef8ca21ef476853c58c9a4f1279cc2bb29dd0a7622280050a32) (q (ReplayFast.packedGroup 6 0x44bc0d285d708ae0d94a6653cda57a2b3a054c38f015236fa95ecd09156d452644784f7229130b614b826281534af426984d5071e115444786d9225e4f3405486391092207461682bf299930b6a6694bb25c20af49fe894513720ffc61640a9a7021114447838f0c0255e49e18849015220729e6d2bd09a61354897844508aa0e3c34f881b0ad6565ca7b84f70c764f32acbc56b0ac627144b089a1002a254c4e4915f0b620cfc4ec557988f6565c2b184c509aa223c34f86012792168c40a80a3006653de95f94f688ab0e3c22a8dbf08aa0014a6bc8451da6223ca63936b2b3a1cdc161842f2af2062c3015143911e13dc8a14fbb95420d1c5744ee19f762b8a22ac37d071e111434f870708f6511c47f93d328ba11ec34f93d32a521b6422a86392a3d115626984d5225e11ec262869f000a4f8433b81ab08aa0184131822b045e3b8403b898f29ad0df61c784450db256ac95e95b50e0e3b4c1d0888f298e11f4ace87370a2a18fc89782230c0616b40908f49159e2d4c55b887305620df2adac38f2b6a36fe44794c708fa4dac39887372b3e01740078dbf00f61f32adad2bd071e56ac22286d908f624e4a6655b382b63782ad6c815057a0afca9e80752b4951562b1860128aa168aacbc563111e01ecacb864f0c0156ae4478445000a4af4ad58707108a56b449c82b906b2143c19186c30e6156aead5871eab5b0fac23e55ab871e511c95e844509aa131423d89392a525174ad5863927c156ae23d89390db2547a7e5cfcb05860b144a2809712d94e0644784f7270153de72b91cf29ee1f324c7c81b102655d44c79110a25f18fc89752bd91fe0e3e46d838e977f2c545df8a5ca223206c409832b125e568c01a4dd7911623547378602871f222c222869f000a1b641c780790ca656ac95e88252222204c40d85630ad6235403988e90e3e1354269847b0cee0a8cad68191033e05fc0d181c300c2082c131832507420cb46eb95b1ab5e2c6c58585b314c556bea938aff0b7229526ebd3bd109a2a045a68dd715c956b6397822f0c0604b40305111871e194c4458601222205f49df94c6a57b194c03c807b11161a7c70185fd1026206c2b1856b11aa01cc3e487070d8611f40e1805f257956ae329807b111600147108813222218042878e030f4e3c2aad4c0090262564c03055a7876e2af2accd5992b4b3fbca08d1a1244e4382925c36f02291c5e5538cdd15610e3e44584450d3e001431e838f1026206c2b588d511d256849e18603298e14d438391cf23423fc400591e9249646e419589eb22bd0e3e31e888b088a1b6438b94110bfa18049de94c727be135426b84d30e2219dc4748157035e47b46f0811b103a0cb41c79053909e414aad1c81b102607f41954b818d022e02ad0c81b1e8650021c7c88b007a567423d8601118655f472b95a100c2564c1c755a180b604c403a823aab3b531c9b5959f001517be32885eea823222c383883d298e11f440e860500ba378267dcacf15022cfc57289eb156d1c5e445864d107e17f49e494c6888b1c5c4428bcd19f615ac2418481280a0f9c02e84d525ee111298dd31b03a9503ea088a78888b33ec241805f00ba0f9c2b58717179a221422287310e6e36fc92644458e2e221467d83e7179a15ac241805d027a180c24084d709aa507c4568445000a1b6431e866311ea18ec71887190ac65114315856b1036204c79494bd239e50047a18ccf05d64654a07507185622ada794d1991e8238b267dc717179a221467d9015209a1354269863f20e2301a67dccfb0e2e2f34442848307ce017402f86051e5204f2a07d40d1636503c5855567813600ca67dc717179a221422295670c76380c30295770e32120c240805d00be135426b8de1027a47b400788ad1c0223d433183e3022e0dcc6104c9b955e2acc55b8cfb15691c5e64d888f0e2e15ac5e68483090250141f3805d00be13543988737249a557e6df92f78c7e55ca6dfc88f027a4afc29d86028e2f111464d959d179a223c36c955f0c7251146df87172782135426b848307ce0174302957723da2134427925f065a046ca938b0325ee2c32acfc73104fa1cda6dfcdbf1935557e64d8bcd111e557aacecbcd111e561aacdcb5d109d264e00491d72372002c4c98826a517002494555998f7e55f403a528ba3ae46e4005895d002a1d3c945559780f21f34785437f967255741bf559580f21f32ac9c7bf0456395aac8c13700e54cb6162932cab1f1d3c6d95589ab12209641e8824ab133b4c32988c9121620f472b8279233136fe769888f179a120c1f3805f0e6e405495f924c993711142338dbf179a120c240940507ce507c02e84d50ad6158c40b881328861c64ab9862b0c7a18fc31d9445297a50047a08c9b289155fe59a8f17168d55864279008aab32abc25a8ab4a84f12d45715379a92a22c297bcb09096a2c126dfc445000a56246df4e6f8a6a380a6dfc721098a135438c84670db22f3424183e700ba017c6df85fd0c0a55dc80a862b1e4247b46f0800f26ae38040f19445272a548ca384dbf8906017c02e8bcd2886119c40c88111b7e1e1497b81e71cde5114ab08c35289139be38c86c30e42131426a86d927924d5c327864b0c5652f47a1803324820374a5d8e6f2ab251c297bcdbf0f0a20641f38bcd0e42510c23392f70c5618e4a2288b12891) (ReplayFast.packedGroup 6 0x1a7c00286d90c7a32fca9b84c509a61c441c788e92b3b2d4c56786092b33304c572544181be47a21c7c5190c3e01841c78609277a50c430f863d0cde23a4a2094432b27227444c8e230e7e2b346098ae2a8834ef4ac994ef0546098c117904b11165104acc88c32b3a15aca9e8008ab3b01ccad2559991164a0c46a85f1102a0be4179956706e6063c05f9598a883222c42082b91bba15aca9843db94da2b24566910915450e3e28c861f00c2094c1d093bd0c7a222c30488e907ca0e3ca2183db1116204c40d88d52b421f24a2781c303d2213c5d0835115c22b8c5d78ade974329d44968a7287b754ec44e93c6871f222ca7787371cae17ac461953b2b5a20721bec563158502a6222959d071e0df40548885115a0f6c47a87030db2531c23e936b00ba1454a22944126d651149b5887d17423e842fe4ba190fa15ac9b58fa11741572e6da8ae4ab9330d42fe559d871e11140548885115a0f6ca6bc8f10e3d2e165c294a8a6d7158c31c85fc86fb11141c780a9110a22b41ed800506fa1c0c9b58a81169a23d444288ad07422b941498acf29ae27ec55b536b86fa11141c780a9110a22b41ed86d9110a4daa86bca6921ae2a1a9b5c0391da6531c23e936b2b3a017428a800f0c7e2e865d0957286fb11141c7837d0151566e3c58db4a65b511cacd4e8f90f240d477088b086fb221445683db06fa1c7a1edc6d90e0e11ec388944700060f6c825945c9c27025c225cdb515150fae5aa8b43150a2bf455d8b1f067e16d467740a9889611141f587030e224cb4054838f0d3e1b6474794c708fa017470955c7968657165429297aa7e2aea709c563288e18e42ff85fd27be47b46f08811186616ac2d684872b8a4a5c5a38b3f1c262ada94bd29710a557165aa8b43252e33ba747c6d90152510c22283eb0e060e3ca23844b17024f2c7479443288e2e047c693cb968e2a0459f93c39efa2ada747c38f015211141f587110e06511c99688fd08fa531ca21869f0db250847d08e8f0bfe15ac9e14b8195a62d2c5a18abb1f9e2e02225c44507d61c0c388932d000a112c31c847d00ba531c4238563279617fc8f68de10b560cac255807d040d570e8048b54ab772d545428f891541548e55f83f315a93dd657e8b1f0b6a4fa2225c44507d61c4423e94c7071e1c0c99680a90d3e119c36c844b11fa3dd28c2cacf15024fd405a8a9c9eeb3464a2386d920964022638c8b5230a31c268cd4471eea2d52225c44b015e4f7c2ff8d1911fa548aac5c92f23d20c82a91d44728863e8480451858f2a56d268ccb0f29663f3c2bd444b8572562a1f5d32d01520e3c222800507d6548c68c869f11fe1c7c421847d00be0174a6385630db218e42ff93df23da4f0c6f085ab001e1b1c360932704820a14a6682f708960be2747ce8f2309548ea918acf168e2d545a68f99156d55e619682faaa473464a5d95792a463c8e31584559e46115456555238db21a7ca5d8d1908fa0174a6385ff27be3784a915579950a52cc55d833f10a1529ea5d9441959e2d1c5aa8b4d237e2b9268cd4411a3251562b184d3098a135431c93c90cee168c40881ab23da180268cc6d9299a510438390532976510c68c8563098a135434f93c9102a204430094551c19510636c870720a6233c23d94bb28861a7c47f9441127255e407a80f3014a529aabcc707288652ec829944109ae1354abc81ad2ae155e636c95b11e91414e5a88b5516863bce5429109157534663158e4c87d74cb4054838f088a00141f590530e3e211c2b1869f000a3bcc07480330586346470194bd1e863ca42cf93ca9de7211cabc8ef3297a53e41955053908e158c34f86d909aa1314383847b27925594a23832d20a64f4cadd5053a88e414aa9cc56b22210fae054838f088a001434f932d2a720faaae0cacd012e2a6aadfcacb012e2a62adec0a3006548e691c8a9a87d723fc23e851500ba531c38f8845288a1b641f591ed0bfe18eca3b94bd04061b5cad0860510320c8c19683592b77213ca2e43eb80be2114a229579180652f404783eb1f9618ec88283250bae114c33b5579885e21141018075058a0caaa9cc38f088a1a7c36c847b11fe4f4c9da54a183fa24ba9dad4452a714cb6054838f088a1a7c36c93b50e221c0c9964fcd9f9a2b4a9f4d447109a2d52996c07b1c06565c255949f180201e423e805f0a2a08fc996820b2af2070c9f4881b202930062b18c00a65b23f4996549f9026204480a532da65a01e402f823f00ba565ca10863f0bfe04dc0be80732a6219dc0e180c9293e175c0f492e5065a5284adccc712b6f3414adacac907e62b7a9dac0a9071e111400293b4ab2f062cacb55ab95a62d5c57494a52389444e8898b54ab2f060c2ff53b5a76a01ec70180790d3e565c23e805f0a2a08fc47f871f2976510c36c863f225e17fc2d68137030601ccada9015103220449f486c70b5656aa7e7cfcf161d56d62d694bb2886206c2b195ab8bae3d245a38b53169a51741b282f307423a62acbc4d509a644bc47f53b5a65a01e434f88ff2b2e1c7c23e93b5108a01740398e2b0ad604dc07280ad1806032aacbc4d509a644baabcc073026e53de31f85fe88ab34a456640a9888a02a4388888f06fb531c78840a9871e111400286d906fa115405487071da6223ca63847d26d65674398957b0a2a430c47f90150ac6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a444980051e46467423386d926d657f474c8052a3970d6cab24e999c0e071434b8e98999f2d1c5708a2314f9014e36c80a9000a3c8c449919d16c6120c9b595df280a57f402e941f11fa2394a7b889326d64ef48ce82bb0db23a6466780530bfa18eca70800b280e07f490140538db22394667919d11264dac74c82bb1026480ca9880532395480e9de9409294224b458a8a75162e480c55554a1960a29cc583920315515026572938907f22ada667d40916a9014e449936b057652842fa8053199d5286a7b88930c060e2c3f281c32a8e5282afed3bd2bf745eca7055df96c61c62a7bc13929ed5556703935f0d263a629bfcb050b622c5274cd3bd2aa92d8e05480051e46467415d869f16c61c3c3828713207e017402f85151d321112930c38b0466375c9dc937e9d330e846c1919d1126317415d88e126d657a474c935d0c0a0e2c36c9260a9d352549d5939111653a66449936b095a23843e295470742360c8ce82bb29d218fc2fa95df073e3a640f494072bf3500411e54e98db2360c1d088e11026224c9b584ad0f8a551c8ce82bb0c0604e41c588632aea498674c81e9038653a274cc6d92bea52549d593912bf257ec6f192811d324982afdcab1175e2ad2afccaf516762c5c55995f7891e3ba2afacb5716862d445428ae92b4b2d2ca52838c96c71a7c05480051e4646744498c5d05762d8c7d2870708fa01744b995a52bdd51de2b1869f28ee57b2af7c69f1f4a23faa03d407001557b64098f292b4252f2af5d59f2bd9569636c9489970a36b29bfc65300152e1641e919d112618f46398603104a235491d81390f0a002c7f891d7234225c4046801496c702a415d80051e46224caf5919d0d3e1c4423e805d11ca14549b595ef16c618ac31d863f170a002c119839f038617d40fe937e970b52244d04b6391264dac2569447233a25cc36c85fd0c0619dc09c81af0fca551cad281032a720facaf8884d170a2d8aad2d4472a2e0facad295f0abe72bcc2da8b14abe32adc57283f927e957be4498f10abdb3fc48d08caf1fdd25ce15d83c31cce25caaf5c0a9000a3c8c8ce95b70e3d57a6449917b00ee5772af3d495275622c2aeed2832bb7567c3e655b78d3e0aec449847b22ee3ce41cb8d8702661f1ca98822d2ae726844a98961002a44244dc4f238576224c28783e722ee1a7c1cb8d871e7204ec3e38231045a521a054c0a911da3c8aab2d59701dd229615888a4871f20641c7555f80ea01dc0398992aaaf2d0459b8b4f15062ae43c58a1aaa1712d45635435903221ac36c939b286a392c7265435906e218ca0ec20306454e6e4479434a6cb4d945424f23815223ec79180a90b2a1204386871509aa120c02f805d283e0f9ca028bcd2bb60014233950b0db250749b3939b29a9542e4478d890e62493439b856b2abd507636c883b10c6542c43588171032223ca1a8323064a381c0f491ed0bfe18acab293912b7e56dca0e550b871e0c94acb91ed0bfe181431d856b2ae93c8e054859509021c3438a84d5283e5014aed80050db223ec2338bcd07ce120caf3950b2832017c02e9421054a55cc40b888f0f8a3c8c5e695570ced55ceaee81e3037206dc007873725ee55cc3e2863b050a264aa85cb3916ae2d0ca858b50abcf017c41d82b906ba3fac47d8a2728420bca2cac59511da02a2af2c09715362a5c7cb8a86abc7123c0f895e18f161aeaa72caa329831e2c64454bfa9aa2d5a9cdd4191b7e458c4f5c097152e29a454589eb150d49ae4148b3d16762b7c8a68a96a2c729b45648ad3159a2af4a728aca914b0cf44524f7b95c22acc59d89eb14f93626447959f229236226dfcad316863dec542459581521c4c382870f0d3e576c002903f197e531c02e85151b7e578440b88191022578c47d94430e0a1c3c2ca940b0b8a53022cac70f0e261c1436c926b0b5a219c191832503d247b42ff862b0b2a4e442e9952922c652fc9cd526ba4d6530631c94c0a4d71c3c38287c50e261b649c884ad2a8e218c191832503d2565c8f695750bfe036c31594c322c74e44a94950724d615648b195b72b7d578eaf088190d3e23ecaf154c1a9821692af1d42110c60bcaaf0c5150e26531c65f869f11f601741c794430e0a1c3ca1095dd2bc2207441c883b281557861c7870f0e0a1f14a2187130ac615ac256954728162184ab992f72bbd502e9c8940aabbf204caba911106c63c32aeec38f088a0be42b59576abb7238405455d994fe2b8c4f28ab49d0f3a1c54d55d78526398a222c2f905e60da4062438f9036181480a8de0815302a430e80a9088a0e3c3838cbe871f02a4222838f0e2232faae8c9e5156d0e3e1c780a90a32182422295d1167e2d545a6878b16a62b3ca23869f28ba304c57293d3257957461c780a9088a574465f55d59e1e2272ae8cfc70a32182434f84670db2135c26295d10ac623fcaeb8639127257549e485a302ca205404d82f3020e0312aebd4470c724f847c655d58ac6146431c948d102a4f22ae9cf0f113a543c5698a891bce2af2ae8d4472a3e5734ad6893927a657447a495af017e0d9417982bd035a01cc8ca55d19272523417d82bd057e0d944e489c52b6234aaae7cac1125a2b0aae6c84f06a22e82ad6cad7125a2b62a8fd51f2a515696426884f174256bc19f83512a2e2a92a9bd50f2b4e2a221c7c0a9088a) (ReplayFast.packedGroup 6 0x475c90b91a0a4c352ec6e782c909a135bea5d919d09a12eee084847f01524564449954d0d8a014ca5d86d9178e1342362c005107a1edc7368bba88ff042436280a911264a2c38593a3209a405436c8053233a35bc23f805f03ce49826b7c46712da25744b889530cf635ba9acd437072d4ac629b853b0dad4a2e36281090152224c029846709060f9c02f919d202a17f40f3946324c318ec855c2c7280e3a8e0ff800a996308b40e146c58e0e02a444981090e061a7c02994c7233a40542fe863d1126208c31d86c4904720541638b848d8b5534a5d86d9103a1b14a0384d19f1a2682084c10911da3a8c2b584d10212114c24087152abe120c02f805303ce0174a0f83e7280a02a400294f7104632c2751c8e10211134608484530ad6158c40d88130152001436c8713298e13448bd9283006a25bc01992d51392254c3c2832b091e20bc6f8915e89a3042447684d097b72d0c57e8b1f1576429453344d182121a7c81f851500be01742b184530e2612b4a63870f0152014c00286d909a223845ed4dd7855238925edc7c517b532c640d889307323a242fa938f280d2f6e40d889329ee551ca038e89104723ec1f644d18ad6158c4b792d513920054855897088a71c1438684808213042447884d082130014054810908a61344241805f00a6079c2b193bd00ba507c1f39405256215ac2b186d929c1134622981090e31114e084848300be507c1f39405090215ac40d88130152224c02980050db21c2c0f38453115a0f242688bdb22f626844b680351046324c8af4bdba9ee15ac4098b852bda18ec6eb44d18906017c029848103ce1c2ca0f83e70ad602a4002958917b625b44ae801512a642244b844538212120c02f80530902079c38584d5283e0f9ca02856b0ac602a400286d909a25114afd85630ad6206c4099383170a4a2caf6845315022cd454e9089168d114e2b1881b10261b6431d95470cee1b0c47f8453035a0c8cad88cb0970b01d403b80732979134608484810e160f9c05480050db22e12084c56b021213549ac870309a226844e2896f002a36f601c8dbc89a34d6493087030152042426a94c70ac653dc23e850100be175c26885ad0d3e15ac02980050db245ec5ed9477288a4eac03e85210c76023c6eb952b220a535c4d989f9147a2c2c5a98b1b16aa551454e8b4d168e2adc30b878918da391475188b2aa5716b4a6b8a8116a62d545a68ae5168e1cfc3c48d32a9af158ca22884ca6c74a0455a53598152042426a94c70ac653dc2d6856b1036204c02986d9277a4d8c4d0896d006a00cc03a807726b14d8e05480530d3e042426a84d1298e158ca6b84ad08fa017c02e9362a9432b7c1fc8ab0a6df2bcc56a8cf5154d04262b585630db2042438394a100a60424930870708fa1454a6387030d3e15ac2b180a9000a119c36c917b17b65114a7b95ef28ee18ec33b81ad2b6221345858b1b153a305c5314dd79bae206c44986030a7a0e2c9b74dd79036224c361853b03860e2c3014bdb9036204c4498dd717b63a249529406a4c315ac38385630db24984a50c9a1138a25bc4e480392a5549860548893115a1c1c23e8515298e1c0c34f856b103600148bd8bdb29ee51dc31d86030716070c36386c32a8d2f6e40d8813112649841cf81c30bea1b0c46a41098d3e15ac2b1881b1026014c05486d9277a0424a638bdb29ee52844d089c512da00d44b7803300ea01dc4e485af26b34d6442954a18152531c23e851500be01742b184ad00a64d8e002871f25634ac447e83eca56353dc40d88931d12501c3f295469e4721bc56f92a316792f6ea6b81098152224c23d92b10ac64ef42b586d929c21c4423d881b00a602a444980050db23c8c084863b0c7e17d45ed800a8213134c40d80a91126001433b936308a206ac0845489845a0182791c563277a204c449863d11aa23a4791917b27ff4ffc5a99461961a2d045a78b1d281316c45b853ffa096231a791c81b112639bc2fd8ced84720e7a5b1caaf15ba0fe49ff486795ba1d145704109a5360182029c0a9112600140298519179a32fc8bb87070e261c446c3813b2b6d014e00280a91e460aec44986d918ba467402984d5090211f434f805d12e604243828703291223fa084c05309aa120434f80a9000a3c8c8ce82bb0212219c2e98be6821300140548f2311264dac8ce805309aa120423e805d0d3e25cc2d686d9277a1c7c5b18ced2a960aec449936b0bae4fa432e8108a7d30be408982f28213224c9b585d729ee16b415d85fd0c06204c1c581c327d201f4105951706b6042419253e9a7d24ef4901884d2be133b631e8e21102617f25b1c89329ee46744b9917b00ee57aa029c0a9000a3c8c23386d916c6120c2409405283e017c02987150e1a33b26ebc1390ca6375a676d19d1126317415d88e126d653dcaaf939122f6381c3e29547132608cc1cb83c32bea0a94a4a8a4719da0a12945c89300f601e409c949f0f960e7c0de86d680a72d8c24080530e16120c02f805d0152224c62e80051e46467415d86d925165024a3083c3072e528403a823ca9430aec44983c3072e46740dc8972a8c31c2c47f54099126561c5c2c8e917094a2e05480051e4653dc449936b283e467436c8ed32b1245ec8ac9460995f2cd453c8caf15b9480e00581fd280d3a664d0807500ee01cc945405396c6)) (q (ReplayFast.packedGroup 6 0x18ec6fa800c9a8b0c7c38187e50266224c22c80130022001423386d91a8a0aec1cb91e500be078c11e82790dae207c42282f312e64e5419693ad109e3c6655b83f915c93a6656e8c7d155d351644985692a9a164c54e8b53168e2cd454085ef83a234b22c9d4bb1f190c7e3fa87e5026618ac00284670db23a641c4838b063e55ac2c9917708ea18ec31c800d1a8a0a148fb81e91e3a4e4a2c9c6d908ce4ec42c992b508ea42fa2c9d56b288e412a18fd4470fea1f9444985690026004436c847708f2207431d9177256a003406482850c72082418a831f25ca56c42f785929d33001423386d91e323a649ca8f1908ce1b64ab5889305760e5c78c94470c561b648f284750c7248266a291f724124a2e77a884ca4132bfc5759209160947de5978af116264cec58151e5a09a018285fd447275618ac31c94831a8a22c485f93689a8b351457a50bf9e3a4fda6a2cb0716762c5ca178d449d333c64009871d03ca11d474c504d8452515a78cc69f08f23a6631d8061001a08a496c4df5a6fa0a12464cae118fa2aca328c92d161d17be8258d1086df15a480a91492b3e0032084c36f021202a444985ef0ca223242fe860129a24a2c5ea8e0307162f8412e807d0fd134e69d5943a977750649bc48c98152224c084836f0ca217bc7cf860507123962462d3ab27625254458949910522cec78e8b2e8fd34d749c346518bde0dbc08480a91126014c00288ad0ca2534494582c72535194644984671f3e467480a87e90ca2231416391e50015231636c8971135a237c00a873f1e3225c400a873f0db21c144b090bf12a51fa64498f9f202a23143f482c723ed1fa67cf919d08ce1b644b889ad002a1cfc78c919d12f61b6438287e8918b224c7cf901508ce1b6438787150e12231416383970466002c32593ae918b1c248ce86d912e225ec3f4c96112a637cc7be89b88bdf17bc054810927660f9c054836f02121c4ca0f45ef86de04240548893000a39e42f788ad0fd22f1c2fe820d00ea01dc1188e8b11c21f34a75870520991fa61b788e10bde001405488931cf20dbc08487e9118a4674302955f106e37d439b48c5912617dc82683990e1a0b24aaf47e98bde0dbc08487050e26531c6c445ef800a02a44498e7906de1c3c0548715209a46744ae89530e12258423380531a7225b21b7c8c506de04240548053000a1b643f485ef1776232423393b30a1e4abc9d1847f27063a62464c36f177602a446287e90212224c8a492952bba23249415295918a0dbc2f78bbb000a02a43f493a31126119c2fb88ad07320b2474c4bbb977602a446285ef02124a529d1c89322f617dc676529587ce4eca5ddc8c50152224c0028bbb1cf30b1c73c4bbb86de1fa446281090152014c00286d9177511fe44993b30bee33b48a4806d073e08c411b806102c611fc9d194dc88ff511c4d0847f12d901b6164838700ea01b2268c893288e1344aee447f88fe213a2f7c69f0fd223141b781090152224c02980050db24e9c2f78bbb058e08e474481c2977718f4a238893177613462fb84d107312eee449919d202a4a544d08f8912d917be46293a70212452434f87e906de02a44498053000a1b642f795dd0bee0e64676881517754e9e462810901524e9c388941fa98e4eca268c2c9058213429d9c8930c0a0e2c39b53a78d3e1fa4462836f0212014c05480050db21c7c23d92af2292224c2f795dd0bee4e9c676c2c719d94e9e4498bbb102a0e7c1188061078e23fa9d1c18b015917be32993830bde0b1c9d953838ca60b2409d912929b91fa69d18053118a02a44498109041a08c430081390bfa13dc1b780050db21c649d3944727060e5c7458b7f0fd2098a9c1c893178e2f541e2825d27064ece7618f4300154e9e3d38e56a74702a44628893021208341188e570d3e2f1c1b7800527460e5c13182c705821fa4ab953a3918a02a444981090bfa13dc3008139041a08c472b91cf0d3e014c5e386d917aa0f146e78cb1103e4e0e82589a0918b4e0c47888c4a71f29ec3ca8a7c918b23149c7805327060dbc36c944708ce23f4657ccaf209655a29c1c36f271e1c628fbc39704665632462c0a9021247dc1b79383058e224c462881ca70702a4163810911260014945822d24164e0a9c7c36f0d3e47dc9c180a911260424163881d00a6001436c938f1f3e40549d393a310914e9e449936aa74718ec901538f91260b1c40e881f251608b4658839703d20f148258b47274e2d529c1c0a9021218f416388930bfa4a2c701822d00fa4eca945c8930bfa1804287813300c1498655983f915c1485e5a38b4d1d362d4a8fbc1090152014c00286d929a23e7c8ce89a112da52ac23fc033006a0cb419a832113710dbe0548893000a11fc769915906de0b1c11c800b1adf04e41cf43c98e1647da1b7c47f07920dbc054810900a61b6490b884507ce35ba90bc89317772eec88ac2c910392eee4d0896d12a61b1601c8f8887933b4c002883d2b121edc2628e6d09510dbe23f8109015200141b782c71d861afc6e7436f821211fc0549159112655343838f051da6014c36283ab07920f441b7820d0c56197433186390c7e53748709315232a4452362c10908fe02a48ac88932a9a1b147698053000a1b645dd8d6f0a1e17dc930881507320e7c1298061078e058c90b818b2a19485e315882721c2) (q (ReplayFast.packedGroup 6 0x181c09c87f727463aec0064d6b8e22531c44981050a32413423e85690c0e05740309533288e1a7c36c94e711fa35ac3c293ad274e2cfc4968b04a75b2c6c7ae884f16354e9e9d38d7d15f224b457553a7a8462d1a6b5d3ab020a1464449904d0ad2181c0ae80610272116430487f7274600341148d6aa747152caa347f78fee0a64a3d539b84b20a125bfcf39057609445bf53938f661fcc29e406d912654cc11885f109ee0424839806d07354e1e3a28adca70708a4a3d537d806e00cc2d1537b8c0e042483982c9290d4cee6748396a55b1c143868484a53750645a18a851696516c55d529594fe2d3c5998acd153651fc5305209a56a0e6a8fbca73160e2c0c8448a8ea3cb20bc6be51cb90c6115a889c70f0e2a1212880c27d04f207222c9c2790b2542fe57985bb1609413632d81049c1b211c6ee499d909e54b23fad54f16a90426163822d073d041600281090022004c2b4845b08b20414428899d0fea23dc2fe888b1022206443594d10bfe440485b920f09a61454150940500f601f434f8705062a081ca05832b06460d8cab2499d910a22b430290151cb20e244ce47f5820a238470687f50212116c4288105000a3e84315845b0ad2119c31c904d217e1c3431c94430c561b6478f93b0a17f01e423394250c0a1c6c47d9434a09b11dc31c862b0e0a50f4a218f1ea023192c327800c947f20ec51f4fa38a761f2a7d0c63b0c7e003279fd49b15c13836084845b10a204143fa88fb1c193c769c89379287938362b4889311c218e431584670db2383478e4f219c96351278fd39126f13c769d588930c564d747258d45272938369d584770e0a4d749c88d452879326e13b82731fc531c634f8479118b4ad4462806090a3223c1b747f591ee041222ac37f15da16f452b437f8b5e16cc5294309902a0e5a120c88f2b3d041608482410612041218fc939062a0be4179812d06ca0312082c01108b615a488093bf08b617fc2b485fd110a004c8db94d100224404233831f284a01ec1bf85ad020a19da1bfc6d90fea4d7c426957e863f116c2b485fd110a222c4088819002646dca6885ff0022440422c84790e3e0c7c03d80792b2e0a843e58c010cee32f447f8e2b0bad0c7e442869f1116206436c8315063e556c2d694b8863f222c36c9500862b267470643098212004422d85690482440418f84d504820424008845b0ad2440418f85ad0bfa221418485ff0242222c408881910d6004c8db94d108b21b6418a95971802511447e84850bae017ca1081e327d20dfc42693ef159d0fae79f8b52863f1fcc33b43158bfe5344a124309800a042400880130ad2116c22c8241236e534434f84770e0617f44459447110a204440c85ff0db20c242d585a12b2e16b42e3899d27be03b417c88fd06ea0c8c0f494972b725242184d4470bfe1b6418480792b2e081c19583eb279623f44278ba12b9a0cfc5524309a88e1b644ce93df062a0be442888fd20950906084845b0ad2004418f8241110a181480a945284830c7c084800504820c2422a47f5a6be1ff401c86931669115622a888f1116204440c845b0022119c36c863b0c7218fc0068719276a3c74a228f1f1936213c19f8ba088ab11e423b869f111e222c408881910d618ac22d80110db218ec31c863f001a31c422a93b50fea3c76101832b23960c8a3fad4451f42529a22ad4450fea51149da93d308a934665858559163531c64459445111e21ac9bc911292fb0cfc554430982120c7c120886b1116223c638862b08ce1b6431c944512fa1c2c47e8309273525f6120888b0c72511431f863b02120c7c435888f18e218ac00284670db223f49cd8d1912fa3e84a384d19a88a48248044c718db211dc38194470c7223f47d095c290a3511c8c242418c7a042422d85690c0a0c7c1b79577202a0014120885111fe0044790805b133a18ac00984670db21c840f19455288a51249da845506b20bea428c00502120c7c22d836f048215a430280111e42016c80a899d2aee004c23386d911fa214438594472762078c80495612af2412a428c00502120c7c2b4845b06de18140088f2104820174242429b908a4042120c45b0ad218ac36c847704821c7c9b5944505361fd6a288b54853751149da8d7308a9090623b869f0026004422d85690c0a3c8402d824102ae40544ce95770e0618ec006829b26d6511ca21862b06120c56a2394431a3254845c0430998e222c214dc7030536115c3f2828504120c54184881c863f0c7c084889308b61fd42b486050266214423a8f1d0e413c7e5a38b35169a1cf4abf4f1d91e20c7a3fac1091126116c2b4860502661fd418f485188f21fd695688ac863f18f418f459384e6098a18fc10908b6224c1b785690c0a04cc80a862b08ce1b6418f87f50b2621449bd93ab1e3e5534a5d8d4496ff45dc1cb48518266164c4288b7f2569214609985930c760034002885100c22dfe23a872090a3224c11488c516fe0e5a2c9c8930ad2001436c84792a9a01842c982bb22ee41341cb4593a976164c5aa925f290221422c9d4bb0c56164c7d18b469beb0f144624d45916a23246949362985b2c244968b18918b08a461647f5863e042422d889306de18ac23386d9118a042418f84770e3d0c7e084845b11260dbc2b490150c0a001418f8d450fea1f9422d8569112618141c58389202a) (ReplayFast.packedGroup 6 0x116428c86d922fe4d14a468373062607243c2884d15022d345a98ae5011a2d1a09ec053209a041428c8609000a0c7c8478665015200442b4845b0c0e05748f6813d00c205f44ea899d175a0f24129824f288a119c36c94e7276a23fc22b83652b621fd426290e317a5267628c908f0ad2116c303815d23da004409e89d502fa511423386d9090a135426b870b2776413c47f951f2ae256c2332c31f020a14648478053209a182423386d907ce121424184d50e1615a4aad944529ce187c0309533272a4d7c66f431f80a61c0c383869f209a041428c8609000a119c36c94c708fa0044009856908b2181c0ae80610cca47b409e807b00f205f44ea944529ce0c7c5d68253049e3aec22b832d276a0d94ad8899c863f51143e595012a8a35cc4ec8cbd102a0c7a4eac8431801199603085690c0e0044aa69533027252ec2ca954513b225cc7c64595aab6171c4ea4053820a18740294593960a24b458a40538b26238482681050a32014c24284830ad2164c332911308ce1b642ca8a4710d6223c9c888fb26be381c9b3949511661a4caae4a478b2a041428c80530b26444c2418569002600441f3904d0c12001423386d90c0e187c8f6813d00f601e4aee820710fa218c47d939506420a74a6a466590724f222cac1050a32014c2c99113090615a4a0283e7211e413400284670db2224c303861f18e204e403093912a661f1429e800d04521f149af8e07272a525452386b703d20a1414386930fae2cca2c9c053020a14642418569090a413430486d90b2621ac408888b111e4f24a23859527824d7c44c94308b2b119c0298593111e04144458519090615a4826848510224f2444985948b27014c0828519211e182423386d90b2623149de866511ca23a4a738fc72a251996082851900a6423c2c988c50c3e01841f384670db254cc47295548b27041428c8053090615a4826861f07ce181c008848509aa423c2338593027a53f403d86651e225772332c7190b2b1b649ca944711fa27648044593a88e041428c80530c3e01841f3860908ce1b64a9986650b264f049af943119be4e522c9c8fd020a146402983e70906413430f80612a66511c009908f000a119c36c8caf22ee0aec1cb82510b2616523fbcae5076e2a72332c1050a32014c1f38483209a187c030908f000a28bc38c8013041216563f287f680a7041430e8052848720e42d540538cca238433281050a32444c029859508ee11642b4801300221a7c826800518e2090c43588191022223c30f88fb0db21824030924b088a0e84a92524b87ca502c87f85938b26081a121c1050a32413434f80530b2a15a422d86652226004c00886090db2181c0ae91ed027a018403d80792bba081c12188fb10fa0a8c13183e517e636fcac994d48ccb041430e86649e4f3c9c7e64cf595962b4c5648abd19ea2a8a5aecf0524951996029859508ee1c7c332888b111e20440298595209a041436c8b5d08b215a48e5c6670b411996029859508b2116c82681050c12199493293bd11d21b6475d94e69f8f56b460995ce9d5329d458a8b17155607c470e466580a6165423b871f00a6165422d8569209a041422c869f0db23aa43324ebb93b235aeacc8ace8ccb181c3328b5d91fa511cae189d9ab9a56b2332c15d23da199c2d140538cca238402947b59126206c2f6907280a7014c30e8104898b21345a6410980722cfc4188ab680a719943da81050a32001436c89d909aa13142698477278a014c9de8d6b29de224c8b7861f00c254cc2f8810920e60b245ae4d6b91d24ef49ff49d98f6a1c7a462c667278919963da88930d3e41340828519000a2764389903f298e00442b4845926ba181c0ae813900c254cc734861d0cc919b67e78bda8ccb057400880c90f8a3c1436c8c71264635ac95a88c5001a14f429f86650cda045c8e59553050e4e743ee87df292a5292734d177057611126b5c609273a4eac6b54c719072483a4ecc1050c3a511c449904d020a146400286d913b201840998167174e45a41cc881b058e0b24303948709f213dc11b8fc71c662d760398c7093b31ed4449904d020a00144ec84c509a611dc03687c516ba14f42f585f126f52d7600281050f6a276423b806d2756014c02d944711261a7c82685190c121b644e88b5d29ce35ac4628c71027204240394c719fde002c7344b5da75611dc26a88930ac64f24517937d102a4f1c116933a93b3041428c805b0f6a511c449904d0c12001436c94c708fa54cc008856908b21f149bd93ab275e04e45ae89d91ad6539a4ecc005020a413428c805b298e11f43da88932a661f142b4937b02722d740088459275e182451789d896bb116402d8c71001a19ac29e49d9a75635ac5a98b0d169e2bec5a08b5d0b7627626b5c89d113245949d183b725d51ed6449904d020a1464002870f0e2235aca63847d1c42004c22c884122d24e4c104815d0272003403087b505323aea6b5c8930d3e413408285190e22531c23e80110ad21164303815d027201849d78d6b07a21fcc3f2938325b14ebe34f91771e720aeca989179018a044c40e81070b4621226b5c1050a32224c38894c7209a11f42b4860702ba0184a9986090db235ac51788fd297e511c9d78adf1686379c54b53af9f1a2d5454093c3168d4e9e53981f115514e8e5a58a991bce2b823fbc8930ad2)))) (q (q (ReplayFast.packedGroup 6 0x11fe23f9351a2ee0e6299dd3f1031a46a28bfc2c722f608e499184f109ee395c0ed80610f9a04cc9f88cec8bcf179c2b4856b1341179e9418b5d1341134618f8105288e001436c84d105761aa40ef81dd26a24a0c8bf862b2286577427885e70bee45dc7468eb51b0e53748eb83ef10da538a268c31f020a1b6499d91432bba13e423f83ef27e2063400591d710da4f5223fd1432bba13e42fb85f30bce13c4676847f09a14cee18f8105288e1b6442793930ad215acaf484f70bf64cec9c15393820a511c36c884f063e00149418b5d0d524e0c0ed917ea70725b41a58952a67708e46768e5727e21f325aec2c9027613145e386072a864fc427884f700c22d74004528389f2119494185392bb94c8e8bd8239038613dc72b82810f990c7e18f9323288e2d5436c925f10994c8e18f9447020a2d549258aa1000a1b6435481df03ba4cec38f524b8db2213c1a58a84863f04149d59447118e0c7c00286a903ba077c15d93ab020a4c8c5a68b53168e1cfc92588130ad6381a925cb53148e26845da924aa6ab121c0545323a92a4eaca238edb26454cee99d93518ad2158c2b594dea677291c99d884c948f0aec09d8a47178d4cee2d68fc70c0217f4099806109da143401b803109b54c8e0ee82bb2646204c2b4856b25aa254c00a8033006a0cac884915ea6471c7c0ee82bb098a2e340ef8fc70c0217f4099813900c213b44a9896100ea005411e9109072e26e4175958aa5d7125c23252dd9362294296cc569249718042fe813309da0182905cfc70bf945c65a48d7f169d231e3159378898b04ec5e390731f8d0c7e08287e7000a0c7c09c86a913ce1314163839e8fcf52549d594471db50c7e77a86d9000a041438f87e703c20b1c4f38397073e056c4ce806103c206dc4f3871f0f8a0c7c005844f05090c7e002831e8fcf279ca4a93ab0f8a511c02f825704ba076c8898b53118e1f9c90483970276206c16089a1171a0824142800ca2273b6c1cb82c11f192e365c680769deb00143544d6783d22eba3f3c40b119d17962288676863f15142748fc70a3d0416082904d1a22001418f87e7235204e40c6818b0c9e33b41038d670576361c35490730bc9359e0c686a9098b279c26281e08fcf0c7c082904d0e22001436c8ef505761aa40ef81dd040e359c0c6818b0c9e3ad42f2c3cd22ee0bac9a884f106421f9c28f88490bca20726b3d04d1a22511c006800912a6444c5178d6721c13e261b284189deb413468894471dd62eb431f800b00123fec7c48952863f04148268d110e22001477a91a902720c7c15d86a903be077490585632486181a5aec18922e10c7e688904d23521aa409c81c513ce2eb439b924b09e2078403082c719da4d549a7841f081e06045ae831ea49709740ed839d059226828d4c0091fdd3bd60828711000a1b6477a86a903be077415d904d1a22511c8d4920b2227444c426520ba41615a42b58072a41704e46e7820d0c0e2124278841f22d146a62b1917f9f8e08328b8c1650159413e2dd92dc9deb041438894470db2413c77a51138016003400493150b6a25ba847c2c122e1413e38880051e2216b477585631a222eb472b84ab0b42168c40a934f1a3941363d582371cad3a369f88e8c9f8f186ca694f118db2213275dd20b03c1344627b87a92505041638881050c5634445aa86391f9e2d0c57e91a9163d344638894470db23aec68894472996213277ac84d1742213c77a834b151d3aee31c81049cdf13cc03b4e2189e60032523c6070a2245dc332cd87073a09ec11e410591fa041218fcb0b15022a7455b8a6306620aa46b04105863e2f1c3889447000a1b6452381050cca0aec6818e07903a1aa42b481dd1341340e42695cd295132f6af993a88ccb511c36c8cbd0cca2c6a65ec6d9209504165e394471026205435485fd0c0204cc08281df03ba018427689c12b9a2682082d44713ce26741cb83ef0209291e18f8bc7000a1b642b1936b0c0204cc09c8a470d52077c0ee806109d213b403a89a126fa254c2d685c71a064352523c31f0ac6180409c81330e224dac5038bc7000a1b6452385ab0b42171c51780ec948f205442386a913ce26741cb83ef148d32be5a08a8316a62b9c5e9c35118a9291e9fd932d2711267612e83ec863f23f436c80050e22186c30f8061063e26740ef86a8933b511c9d68665a88e26748258b3f091e2be218fc6d9000a186c30f8061063e158c6f586d9000a186c30f8061063e1994243899c93ab158c303813b045a08a401b84a102792676a23904b01522d52332c5632395131612e839a863f205435481df13ce09741cb83ef2855041682593f481532cfc6878b46800b041428c8053255a041430e800500a641340548825111620f446a8e6f0f821b04710923b020a0c7c33292650db2119c26293ba8feb23a44ec4665827a2f3218fc00500a641340548825111620f446a8e6f0f821b04710923b020a182436c831f24ca5514262c8e9079300e44ec431f8e0e32fc09ec569001a04e430340a9820a1874029904d020a1464304813d102e2064408888f112602a422c831f2a06511423386d9090a1c2c9af939519be539a18fc0110a32182436c869f0e061c1c18f94452a025514a7f89d9127254bca46431f8e061164304955b0b560c7c01c9544863f16b438186d9295e171c38387030d3e) (ReplayFast.packedGroup 6 0x4f3218ec419063a0f6c15c844327fa02d402994470db22134427832d277656bca188401197a1aa461681df03ba4fc4924924d236b52c472b4c2da7061aa47e581dd0642164e06d80328803164c4c79379185a100c200884d0bb24ecc39f8523276a160c8da53b5944a278c49453b3a8462c5a20cc44307b60c74a2386d92776573a1edc31d08864ff405a94470db2461420c83da997b1a743b4917288331b644278f4d065a213420c93b3067e4cb43c58a7a8833014c2d686d90bb234245ef88b11c9e273c5088aa90802100c4968cbd1556148420c869d0ed23cec49c80c305f510662b193830d52577446881df09e210629d9cab527631e2c558532d94fe54fc59e52e18d061ad28c2c5d929aa0f6c426949526f2263c68484010806273c5088ab5086a2aa42918cbd8b6224a218ec443016a511c36c8cbd1f1a0c749da4fcba26a46140fe9540997b32f422194470db22134a6586391f9532f6a2386d919793f2e2d688470ac64f842d28f75940e3d262fe86070c3e47b2688c9b1149d32f6426884f1a2216ec65e4d11951a0cd45534cbd951e0cd45544317a88e1b64ae0932d062e025c54b8a69276a26c44eec50316f10c762b185c3108e18e49f0881d092e3f2a18bd5c1159229b4544834b16f102d62218053288e1b647ba875f016a2d545698a85062e1aa40ef81dd249a13c427c806125c225ec2b5813101822c3c056831d277624b458f431d819a2d545a1944715760ac40f8833f06050c5e5ab8b550ebe014c5428aa115a60eb415586a9069639da05acf750ebe1c442218053288e02d435481df03ba493427884f900c20c5c5858b3f15022be456789a10ad60afc09880c1103a02b4066831d2776036c58d95b1091e452a18ec0cd167e511c55b8849056207c406e8a63067a0c0a18bc053016a3dd43af86a903be110c0ee8711288e1b647a493bb063a0c5c5d0431d8db232f218bc1dd03be1d7c92684f109f20ae4a84832d06a20d544ee856b0ebe49342788061018204c415c8ddd015a0c7406d831714a527764e0841912cd0c5e3af924d1a224eec6ee82b909e2018427c9243276204c406080ad062e0bd44ee83d715b14ec64e0807506b2562a7a4c6d91e914eb696a8db712c14a5e8af8db713713d2694b8a7314e216ec7a45297a49a13e42789509065a3d3419f835113722a9415f8418816b110c9fe8f750ebe014c94b80b4897b24344ab84bc816b2a745678a81288e02d445987851dd6395a94bc7110db24eb28c2c1bd2269140e1a58355149512f625e84bf0a06150a7bad1850e221b649d88b55252e4eec7ba529796862a1494b8b54a763461438894470db24ecc9df8b3f168e2be43ca93bb27614efe38886d9109a532c9ddc5631c194ece9e591139e92313c9d9833f22254ece55385bb15511a6e536833f1545014e34d8052a30b1b64221871123094ec66be8b1aa30b511cadd9447230a4eb6a23932d275a2a345348c4f109a0d542da8a4b13622a429d6d32d288e313c426834b069a29c452485b5136229d2996d4471f19487e05c834901f9444e53885bb14e5110ea23806d0d3a4eb422187691e761dac889921f026623fc925d2b51ee1444e09982bb22ee53fc1ce910f0e5a18ac889521f80da110c79d876b0ed204cc39d944724962d545a98a9d243e4cb495a910f0c56444c39684f72412433420691a8a65b2d547148ae4a49704cca2386d9265a4ad47e3910f0c56444c39684f709f248241ce90cd07de103416391d727aa21b44135113a33a181440d8569073a0e6411c83ef24aa538a887c20d0bfe206c396839ca10b2a7c19a8ab892e71f9c928886d16822ae4573878b233d1f9e45a88b126c61e2ca5044438fce4eb4036869d11fe110c3c0805d0a2614748ce897288870f0c15d805f00b609546eb847f0885263ea4a8bde8fcf4eb49d5806d0d36511c36c910f27621f9c1608a2f0816375c3c085130a3a263c59f8b4d16aa2d1c889862b2109444e8ce840b05821b642fe88131f66444a4c7c06d0d364ec488786d9275a1f9c160840b1bae1e0428e85130a2e28bc3e293ab288e263c31593792495263e8ce840b058217fc2fe8139102615a44c7853d289e133488985e51d11444e195832306be55926ebc3c5171b09541cb47e78f8a4eaca2390530fce52545c687810a2614746eb88c70bf9375e2ab8f8d167e2d1c54e8dd7156d2e3602f83c504b6095423f83972412206c1638139171a0824889828523514ec69d6871ea21f4eb4887524ba4962a829d7c3ef2aa1443ea2386d9221d4eb63f6806c9ee30b047b84f199e322d52737c13307d9179e7379458820b077c7e3406d800a04142f386a9063e4eb49c1806d0c420eac1e9806109e24674af4406d84ba550c03683aaa75b1f944f38e568bcf179c5aa8105000a1aa418f8aa1288e492a8d5c3ef1bc5179e8d58b47167e041400286a90bce1f1436c871f15020c7c4f3861d115a23d41e983d1054a01840f08f7d0a9a06dc55b851f09d213449c9c41f083a002a8d5c105000a1aa418f917fa88e1b6447a904a96bb187445645e791e20412268c2c7073e0a1409c800a88ff0b248d5431f98ba077c3104105800a1b64082831f22fe179c268938312f60b242b5813b16ba450caee84f108fe4fc40c68826a70715a494145e78bce450caee84f10bee13e44d082c92676)) (q (ReplayFast.packedGroup 6 0x223c0099308973b13e44f749e59592304c56f484d89e245ea262c2c9098a4884004471d911e149c27887368a4f0aec9198060856f223c2f5953281531fb4478884d288e2d4c4f280a9167e2d1c3ca91fe81532c2c0368b3516a62d1c3a28a81167e1c74a2386d91d862b942938acf01522e7454e40a9936627e451e8b3f168e3df455b879510da19e41ac82b9015234143cc9051230231340f48fd907de05ec19188471636428415b880e8a4f2cfc5408b471efa19e41bb8b47167e28f44fc80a90f324604293913e9d872cfc0368b35168e1e5450d8ab70c561b648268ec31635413659f8b35168e2d4c4f08679147a27e44d986330c6a4fd41fd8b8719fe0eec8bf4ec38b864d549f04bc7911e41325d5c2c71d8527964f288fd00da21345408b35153a07445a98b3f288e1b6457287f720d2280c4f08bc7159e28bc5858b530cf228f44fc89b316361564200886d0cf243dc7fe880f05c611b41578baaa09b45ec73c8fef89e24ad26ddc2c90989233e1fd88ce978f2b946bc8ab689271e7c24986b493cb21340368b35167e1c74a2388fd15022b944f28bc7206a2b3a68ec41f083a46a25e3c88f0aa636ec9418bc70c764cea4f2c9e50a9e36ea4f2cb53161618ac4f08a3d13662f1c5678fef0c2e185448383f30c5621b451e89f9184e22cc3d08b870c6a279458d8d1d156d3fbe56783a72ba92f1e447917725060aec9b08bc7236e50cc4d084f7047241341ce81391fdd4d864478fc704622eb423f839d134217c48bd52ef845e505a96ec8471c1d4a0e15d91771ee547060428087087d3fc60048ff0a30b3dcc7589360909f000c456484d80da511c4278b0314f21b64426892d0c722c4a7b9c88f2309213ea238f730db2213c47e8a6e909f10dc4278b6506a629ac52489b12b9946161cc8397026638226ddc763000a36ea8bfc401120d442e3ad83b91d2134762e18847186603ac68e87ed2215444e1ac82b9108e126c24b93351df655d2885c563108e4f842d2849b092e03a4abe937ca0a70eec44e4f73a88e1b64511884f067e0d5447e8ad71ee624b49f6500983de1e845e14f73a5ba2a92735c9390572102c5cd83971c1308c40304dbb8ec613c46a1c61b0a3d2136426884f125a16b42df833f1626296c8018aae851b0a348e042e5877e0b9249ec2511a85233e237910a89a3224c2684419819a168a200c4730eb21a4a1d4cdb5158d08460be8157035d02d61f78bde80db01b444780b516962d0c1d48b51288e22145aa889329922d5ca52881110321b6454290530e3e1e1c6998ae9127a08421d4c0b50db2511c5aa871115fa36ec58740b580da2214449888f1022206443594470db202d456783a90802233c04b8a9d16a62d1c59f87951b6a2b9420c893d86b2170c651863918664f847c788c781d2125c01b44018e3e0ea605a806d11fa223c4499008862f24f41d48a54816b02d403688851126382444783170db2511c435918506b21c7c4278e6b118e1002735c359150650c41aa8ca314c91006a23884d10d6223c4498885230a10042d68819102e2e8453993e11cfa3efc2df8f72880321342d6884f1126223c40c881710d60d54735840127c239f47df8f73892e03a47c789669cd72b04527892d13622b0a704c8fd0169340e99a83248c47017c977431d957e16ec56040b580da511c05a86d911262214447886b063a4612223c35106a6292218ec31d14de2b5c427892d06aa4b7456c431d909e0c74ae640b580da1b643889113111e511c05a844728e502d605a8db515ae36ec56a4447909e340c18ec35106a626c452440b591262af45368abf06a2422a036c0b511ea111c5aa8b43016a014c574831d16a238243b3806d0d5218843114e09888e0c745a886d91c124a6c2238b55288e39aa704c44715d20c745a88b5516bb2d0c311d287154118867048620888f02d4a23831d088e188c59f8b4d0f1623d4ae58ace8c47014c05a86230ece1aa422386d911ea2d72310c1df0c420eaa5aec76716ba50a4704c25d0ece077400184f12499188e05a88f50c46111c567831d292a511cae546238c4602d47048f7305720d641ec82f30d3a441e0ef862111593dcea238e091cd6188a74ecac11b6a2b5a735c6d927762762704d17f0169188e18e9495088e188c9e64cf5956a29ac7b98aa48c470c74a4a8447016a23d43114651959a342455a4623a88e393c67a4447816a1b640368767181e1ddc34e81330c460f4c32882bb01ce45e44ba906b01860cb41f78447282a331421993bb2b6221549c44cc580f618fc7044651816a01b460783d30c4604cc18e8767288e1b6466282c1145e0e641f793f50ca221d49d94cc5a88e331447a95f0998b194443a8a991cd62aca328c98f26f218ac1f78e9d180d0c7647880b5816a0c745aa94470db256ec9dd8b1f0db21942108cb1f0f0e38749ed8211192102d618e80b520a530b630b86151225110e27c9283236e0f6e303815d1e750c761ed8c2d063a02d4a238443159e025c54e82b9167e2d343c593fd00a622cc6da88b107de2b943158359197a4e0c3548fcb03be077419183211f8e26844098cc4985b02d418e8b5307b6110c9fe9447159e025c54e871f0db24eec20ccb1b09662d345a3873f167e1e2c51e89f926f241dc7f28635121a2c2c4ab87d52236441a1edc31d167e02d45a6878b0886) (q (ReplayFast.packedGroup 6 0xae439d873f0d522c1c58b81dd295a123c2d78d679bf6460a659d49516322d146be8af69733359c5f94443807a479c389805329c61b64a85941904862e645a78b1d15f62a0c5ab95e31571090e44788390ac63dd4221953d103a173482283dd04852e6601e94e323ce542c389805310ba36dc79d885f0cda00f4389950b283221740298db71e76217caa9878b0ed63f1c8db8f0f111e32cc55f8b99154d32ce389885f252e2b0c9e78cb2a52f1e2c389885f1b6a2e64552929706ce4b2615e8f8e90bf0da42e980c303524b2242ec03d2a16223c3898f0500a6204c40a885f10ba110c3118cbd0d52077492684f709e2507c030807900ea057c0608131232a03cc0564db7911e1aa49c181df03ba493427b941f280236dc03a541f8f9a507aa85c88f00a620ec1ae82b91bba32f42b585690d523f2c0ee936780662fca8f3d367166e538c5a7950b2a322d5c3c594990ac600f441c871b0b92168424391e6a95f20e41ae94aea6cf542ca8c803d29c6540c9b38b33167220a43c59520aa33222c2b1803d1072538c38d85c9294d535eab38c20a6cf542ca71803d0db2546447d94d726ce12d45a28b5114fe3df455a55198e36158c01e88390b922344630550b807a542c58e88e1105e538c5ab803d11f639c2a85d4e3007a5464a8f93912a06542c59c8f0b2a4336d447d8adcaa3f238401e5395961e2bf42389394aa17538ca8193912a3200f436c94d711f6542c9b354d7807a538c36c88fb29ae4d9aa8cc03d2a322384589882f29c62ccc01e8b3911f648863c59221158d376e25a8b0f1bb62bf2a80cab505625402a8cc03d11c200f4a7188fb2a32540ea818ad2aa334e44a2495139b7e542e25a95d8a89323eca85873b289212d4a86d1c515d1542e15c883b111e3f2c5f98feb03124fc421855099a662b9a5ebca7f17ae2ad2a02c0092809540ea858acca9af12d4a6b8b44aa0321e440748a587fe2292a7ec83b1bb953be30f80c88b6f16bc2db8a54a6134c2417954eb836e00d2a73c2b9266a55d2a71c8f70079537e2438d0ea9af20ec15c8d05230207a41f78feaa95f3e1c6e154a3802203b2a48d56f158151de41c85c51eeb158c6198f750b414fde5388af51efa2a9a9b4caf50f2a2bf2785d3691671381e5838795161d180e03d805d0c3613a43014cb3a9462a8a3fac331153900f603693f70fea00f4a578b4d168e2d4c39f94d7159d13369b58f49292100f603688db29be014c9fb87f500da1b6401e8813103615a42b589a1099a1e143de87bf235223a45408b4d11162b9467d8d3308521cec3548e07036e0c8c659832a899b01b447484cc807b00f4474806c807b537c02987f500da222c01e87bd0f7e46a4a3b91b70c0217f409b812d09e2268403081db1f4d00f63fa8ae516a62b3c036888b28ee46dc01e86010bfa13c48e2873b1e1551de3fa959c899b1fd49fb806d11161c7c67d84cd282d3c2e78594772351537ea5794dea8cb2b3ca328b52a9c317ac9a9d3531ddd537e3fa8b3527ee2d345a9874f159e01b4a6bd1c511d22b92a0bc84119f2505c46a5361a77a4d82a69c77903b61aa2a65d5d916795326570833b156552fe56b94b9932a2b62a47c07b291d52d69128a8e980f0eac60394b184ba056c03054af91b601b2a54c6d92955412e5608995158527661ad80ee8feb00e403686d913b2158c3fa49d980da23a403680390db2412c41f89d8a09701b49fb871f209600e436c89d91116170ca53c8d11039526e29c853508ca01daa4bc07b00f21f22a43cf3b0e52187ca43504b80721b64474904a899b222c3de84f728e23f1c26654918cce30ca76bc88b0f7a3b5aa43c12d0bfd499e0d486769a27222c29c92668147028c68994838c0e1444300547f84a22eb21edc4f9236e0f6c626547b89364f12a0fd41f1cad51deabe95a900e951ce0ee8072a8e313dc4f754239e76508aa31c4f71ddd516e01c95aca8b32ec412983e8a8af06040c4811ca8ab00e4ae75453a3de5412a28c6010cee47b40d48c66a3df226444e91ef0e9e0e9c57150b98012002c85c895ca6a713c49a944cd8a9201ec445853d2772180c26694b4a86300e4a185449a38a2b8aa1bc05d0a3a180aa1acb3f02125742a19c88b084a36ec039542b8a22181aa12c33f15553c4601c8f10a8474fc4399941f92fe1aa2736c83f1cd9505e21391a8a8172c342d88b1ca80b002c006895ca5c7210497153ff88462eac03a5141aa1e45029fdc2311cad4fde472806c86df13e41b753f5902a0bd24fbc56913ed4fbe06e8032a533222c46692990c0d4fb611893e9175a25ea013c67917d6009c34953e9846211fa9eac13b00ed4f369e692872b594f36547892d15214f2e5cf88ac9d832b7c1a38a96896304cc7608526815313a427684b080db02a40368718a79308e40e153c7aa322b9a738cb4f15ce566c568415f82be058417a48d1902a39c446853c3961212d458653bf963212d458e40a991fa02a29d9c1e303721c72658c2c7196102a603680a916722d54a2393e6a7130b1c1ce53619a362c6a9aac3f31175349e13d83988c0717f46938602a67708a41cb5309838a2fb2919c00f018948866da8adca2ff0e8c1a3843aa0af415c544513f8582102c828d2b51ee541363c28db497871e845e1826d11653f6654c83ad15950ebe3ad83af1d213b0e03b84fc989b) (ReplayFast.packedGroup 6 0x223c641939724d6479c1658ac914da1b9c8b142cb812e420c54540a592c6158c41c85c50b4a2f5c01e88f711f623849078c17111e51dc40e80a5059606ec35386a509821dac7e39450982f50649ce8c1716814e769cb939d157a2a245668acb0e7e38a29ced4952832393a9cbcaa127c62b4a9cac6e70d754d969b286ed0dca29fa9b2caf70dce29c28bacac1160a2bfc5878a5515524e9c06783069fd7223c6ee4e7b83ba45d2738c5190d45258e47d89629bb71e546f14c9f95f64d9455c496392c6376a60bce7116ad258e5eb803d12c623dc60b883b06ba0ae450780c510d22f9c2e786670bfe1804a63888f0c4639ec3514c1791c223dc9c88f0f182e2b2455e8ad329ca2b3260bc8e111ee4e5c47088f7272236fc60b8ab1167a36bc53d4c179b6a1e2caec496397ae00f44b18a0f272a327c5278ac1157a2a241a283b7017216cc60b8feb05c5327e470939111ee327c545809715d1327e4709391007a2f5c4b18a0f272a23dc64f93f7152d327e5078097161e327c5334a0f9076174c507496391ee23849c88f0f12c64ed456493cf157a2b4c5448aa307f24e729dad391276a2ba47708e4ea76b4e449da941ea8f335e4352541f952e025c5a153b5a7224ed49fbca9b2b362a829dad391012e36fa9cec80f0d62433a9cbcaa515d23b8468450839542420c6da539595fe2b0c56c8a911c8e295a812c6a30d4a531c8125365a14a2992988c3a32705327e84d8c9f1b6535e60e28d78a60f07745f25137a98e4066acf897f0e6d251e1b489469fd707147eb4f7ba91e23525ebcbd71ef623842b18839241e121c59b8b4111ee37565ab8dd5169d3dee47d8bd71bb72c745a0882f11c22d5c47b8e7097af23ec47088f71bb62f5c5978add16723dec8d24bd791ee4e545eb8563107217142d280cd11ee00f4470936528323fac25a874f2a193fae5a88ae3156a3fac5309019153641261b488689fd70ce47ff4bd791f62f5c5898b2f105e2b1c47b887311c22ce47bd955d11652f5e47b8bd71bb72b24470950297af23dc9ca930711ee00f46ed883b23d623845eb8feb2092223c43485d3226d376e33c930711ee4ddc4708ddb262254045a85395967a46cc56f530790e623dc9838b3d252e2b7a9c1c2ab21254c1e2e788f7007a4c1c41d88e126cb2f5c4345311a7ae12d47e74bd786ba2f5a983d37711ee2384a8940178692005a94dc69105c142c61f882b12161368e5818a8f1b4629ca94bc3a71cc9488656c8ce599ca29428a7d3c3160539460908e50a26f03146ee50a9856244da5f3c09d05ea0bdca1094b0818b0ae42b58569215253ac5f3409d813a05640624e478556336250bc3d702ca4fd242ed4cb1599090e5898a9114ea422458b403d848623b401e44438e7a285a121c03d11c2110c5a08ac910e6538c59e8243152e0eb442e888f26212176a71844316862b2401e885d165e1c4ca3b8e47012d21762218b411592538cac78b3c848700f422194e3167a2d0c5a082431676525439f86d914f634cc47d8ade8487538c2218b43159200f49108ab105620ffc8a780530e26090c53d8b1510ba217c52e833d215d453e221803d29c62b245a08b3d165e1d3c8a7522188862d04a718b3d007a542c597874f1592453e47d9005a38a2b7a221c03d11c2110a709c33106922932659cad9011a2c5a637d1e900124f62221c44329c631bc641d499298531be2218c6f007a32cc38994e30db251dc44788fb22c6320cafa8b81105256fc04b873f14d234cc5454c8396a220a48f34c6fa722110ca7194c308864e4401e8cb30e26538c36c8c6f11f636fc8f395070f16384c04b8a6d15462afc63cc1f12bed31bea718443007a32cc02988fb0e264e4436c952923ce541c7098c8318f22b4c5368abf157a1e2c1a183b718de34cc39d86a9038a401263cc55927221c4c78283ad012e453c57e8a8529662ba42e98363091e0d0c149844118f2162a641c80b05562b4c6418abe9c272a247098aa0a29f0eb404b9534a1a736cc5504cb3aa3e32ca830ca0315cd41269c890bb292a41245988b3321a62bc2824d3bf096a2bdc9cb91fa9fd74e447f58ddb24422ce27f5cf0f27222c645a889af14722c245998af70b5e19e423886932ba641243ad85070c2e41848a74cb3a9c6110c5ebcbd7105232cca4c4bd7a3ce530ca818feb17ad384e3c58e12a3cf57045a850bba72a2ce27f5c4b51f1f025c54a4f87969e1e2c5ab4f7b96661e2c59c4f1580f65652754cb4f166e2bec5ab8b1d0f1642ea6dbc51d0f0532ce5a88bd7a6ca2ce242ec0531e7621746db4b81a92a1e1c5a54651801651aa221d51f1702158c221803d29c61b645eb865125362d42328d4191072525447d920f090e19446bf8f7b15952f5e01e8b811072479c38994e306ba0ae47c394af1f1e077c8c180e91f0e0ae41ae8563107223ec2e29479260a4c1c17a4b81888600f48f3871329c64e749c88443288600f48f3871300a6538c36c85d919662e049fb93911e2a52545eb8ea9136a23ec7bd4bd7968a1a045eb4cb399662d4458f8afd136a2d2a6bec0cd230532ce15c883b2722510ca4a8cb315ea22cc1f78fb31fd532cea219391196652541ae883b1afa4a5c56188b1116641dc291840327694a5e24792971afe2b2a94bc48f1b6a4a5c06689b5160e16bc8a58b06a52f2e6447d8ae09afb))))) (q (q (q (ReplayFast.packedGroup 6 0xaec0ee823926461daca8cc7690a4d0c7e4498767063e544e35480050d4954361fd91809bf324bc00691e921c2423c6fc52998e72513c94c550ba0e608f2a81c83b05820c8aa80cab9232e2bea970c82f09224b82a56c70f2051521e099839ea8670aa419794ad1abd4e9e539834315524e9c1548c7e8db71b6ca434bd185520fe41978bd0a76b10943295129a76a0b2409d91288ca704e467680790ca650cca7ac4f902794ed644987bf046e4ed4a73c4f90e71477e41d82c123be0caaa72c8b511620fbc3c28baa9abf21b46af54e395b2379c58e547989f208e403953bfa77e2c4a94bd5591571453e8a78b0ea32b174c8ca4e8f91f6029431e93910c563a3ca3c8ac8a0af23b45648ad111ee540a747d057252e538c052863d272218ac47b8e8ea9c7029431e862b1b7e20ec1ae943d29bb173c4f95297a52e2b7ca6e88ed1681537659791c50e9e23dc59e5297a0ae23b4052863d252e5126439887916ad4a5e052863d272218ac47b92971d1e5122a5cc7dd0ea21502a13d42715b95126052863d16ae2ce45a886db289257d294bd4b9252e369c55c84b5155d4a5e5748b57252e2ce2938c8f7229d415e052863d2722029431e8aa10c56415a883c771110a1a949389106a147428c40e54d985e6077c7c454cb94de517c55254b9a7222d4443c87e6a963415c55042e185c218ac34193bd167e2b3c31e8b5510f252c447e8c49169952c634182e10c7a2b3c9de862b16aa40d457254afa38a2b82a56c6b118fd1a0e170863d272218ac3418ac9168623ec81a8ade8d070b8431e93910c561a0ca3ccad311da3c3447b94ac8d0723b4170863d0c5623ec9c894af0d062c7c81a8ad88d070aac9c882cd0d060eb44e691410e7652c447b8e8f16a22ba43a790931672299c8cb871328f22aeaa58cad5206a2bf2a57cad7206a2c3aa56cc49159944e6004800d2271529e004800d001625ba89cc00b13891a0e573903516ad0b8605293bd05c223f416688e928b90b8617080a515ca2b3c59f93bd11e22d3446d959b16a90b860528b3f294e19e4342868316a62b3c57283a305562c2c4fc8a3d13660b8460986150c2e075a49dc6170af10b860528acf055644e454041d79226245c480893b01660b74170834303ad529e0528acf16a621cc1558b1b161615649de880ea90f1d4c0e98bea8fd30b1c3f450a78d0a429a8b5d05b22d512c644784b0898b224c262530f81d64c3a7a9c8431ea528de3b38a3699230d4464840c58ac603122cac5650b29208e1648822a51700e49455349884e4d2264cc18d193149c63889270a4f30f5c93c4023858e008a804c82920114b6644992d8a8ef224c6dd545f8dce517a827c039209d178e2ad85e2a4cb222c9324b818f9e2e02428c4f910a1345e4228d16a4830b149204b9b879a2e6a5e8c82f0602034c0688bd0919f21b446747e997c21fa2853c833214d51c69fc95e4a2d721cc8b5468f80721a3a5ccc829173112c625880609a8b22bc6a244c58276131297bd4f725ed4c3e420930ea8a320ac6244f1f915e3c7a9bdc89326f5443e448910e946f224451b541f80725732a0ec88f2bb93cd679a9592853b3cd414e4c239056308aa06c35929cd16562528594a54721bc951466585761992a03c03928192e8601c8ba09f1b00e47c653e780724f9a4c9c00d13254cfe423933ea6931f0c9a45319908e4c625c1c84117054aae11c92aa993301e464c530382ca4c0a903c72d240d49e602d9278804708e40114977906625da4dec6ed137941ae15d906a80830b3402050b9801a42e29ffc63f290d124e41584928c43223c31050098dc24022746c8911d1904f6449813c96ff017c5bf53fd831a53629fbc5692a71480e1619202a7d30b1ca03532b8d924caa3ccc6810f314c964209324841b22441064ca386b6328a0a8c6ef02a1178e43885e2a487223c92146b990621ae292ec01324b9499632692649b6300e46d8519f905a467a76fc0391dbd46c601c91b080ff20ac03f4c85807232126a5c0391a95234640d88d0a7c7223ca3853b58f7e4ffa9cec89127d12e063568b80a72f2244a995339908a5072293c8930a4d179e44585e69cd722447355337a9ba338297dd4f5236d33e64208cf8a58b1924962526d907e49b20ccc03903312e464218b9099df210497d437b907e0dea36ec6dd19dd24b601c892ca47720f491d5275910649d2920c84724813ffe4168ffe97370ae45cd4c8b8072322a511c03914453cc61018f309eb300e47ac49038072240a429c03910a52dd601c8b749e4f0ddc793447f912611fa73cc8911cf133b64488cec96db0b345b64cb786b232da979c847267139263218e48a48b0af4979515b80fa491262ec88718b90e261c495b29e1b22bc9fe48d391a64cda0bec17d22b5166e2cd8f0c934b116c4d2515d84c24572935c085010e1102907c7670d49458e56f8b7115c544de5b88a9aa107119c6954c81a9722b9260bc6a3226e1a92052c8ed01492f5e58f8b4316962d444da8afc977f15a45f24963977e2ac23bfc5130efd231e41d85c90b4a231c2d0430b8dce3df2165c8391901029601e89631072158c90785c511c223ec243886911ee02941ae82cb111e529ca3b42cb9b7e5064a4a8e4f15922b345518a6d03e21b9c77440a592c620e401e85c510d223dc2b185a511f62384052830b103a) (ReplayFast.packedGroup 6 0x14c1f789712b5230724b8c8ed19c20fbc4b88569095a206c3e293ab27224e4c5df81330bf6551c2a3847d00c2228436c95512be94b5671493b6977f338447688930bfe531c29584e9177e016c11681db073a40fc734956e977f01843c086a30d5242dc0dc8161073925c62b492d512e246044bd4053a31e15a4256881b19c20adc3e2866911da224c9b3903d2aaa04cc2fd8053072e08b411980610016151caa340538ad20e8402983ed133a55bc02f903e80a70774ad48bbf00a61aa439d95f529aa4eac44d5555912617fc839839f298e08cc0dc800b0d5213a43c053678ad212b440d8ce111264d9c09985fb29b65384aa3854700c211f411681db072e098435454e1903655d4888836322ad536e2b4944f29b54d9e40d8ce1112617fc839839f2bf208cc0dc81bd0016477c5df95030a5603bc08590b6a31f224c9ae82b711263a14a688601026617f4670866901ea40f427984ed25b2207415088a1057642dc7138f05035e174c431811aa07b25c44b7801512c227244bd8e3f891e327e3728d0e856f224c64f861f1f8e3cec15b93970462550c74284f709f2395ca3b80750f99327e67091b7231e327c09985fb1e7657a264fd18f1036106c8db847d19c219a447688930bfe13dc15089671c7e309421993f12802349c79d81610cee174c64f416f82de10f271fc89319da4a0c839839f0e5a2eca4b3c81b112653841f79393083a4d9c00a89c5135a27044bd95550cc23fec1b183b71c7e3fc481e8966a9c333b4a6dc0332221463e8db8ce111264e04300820d1d0a373c1c9876b00ea463a334c8ed112604e43348813102a180430386090c363f1c8b494c710ae228433693fd2756536a9fec8932a8608c48ae839c91431a9c12f86a28cd323b409c8893272219a433688a11dfe4eac8f594952876337c1d086090c02206c76d8398a3d72d0c85d91eb16714faea4a8c88a52f04e444995e329ed2286334807b00f21f34476889327f653d4450906f29c2186c30f8fc71d0a08c4aaf847f098a45dc065506fa7f604e44498ce127d618049fe947910364aac1ce48a191da53d49fd86690cda01ec03c87cd1126174c754860929c23f1c74282312abe11fc1d088a09d53060403d93eb20de19da336cb41166e47ac3364ea795764a5c55848a1913a21b492888a1167119b67548b408cd323b4ab293912bbe3a9caf293ab0cd20fbcaa8866c8cd304e4449947701e2063c33494f70c023314a6384ed1036144c039839f03721aa2af2c8ed2aca577c03d80790f9a04e49fd8c9f00e615acaeec2c91b9d327e3368893058e08e47428733073a155c39d83a11d222c7464f8b40a9eb4fec09c947719da01ca9fdc07900f653d2753c8ed2aca577c9c893fb275619b4a4a8edb11da559409c889328ee03c40c7819f2bba206c2b4839f20e601cc7e38061037253dc2898ea6abbb224c3378600a7f701ec03c87cd083657740cf8f3b27f60182aefc07b0ba6068caee8f052bbe515c0c48369022e4c0c0648ce10c362742aefc5d3034604e44499477031e577c40d90731f8e565caf1c6770a1a3312aefc5d31e0a224c3008607103a3a1430f94c7057603247c18863023d577603d80790f9a106c15086770c3e3f1c79d93faaacb04e403c88930582107c8ef839f20e651dc1cc80df1f8e4b64ab2807328f206f46628a3f00ba0fb2aa2d35f2a8a2cca83dcb43150a41ec5505215952e2a8454f92151529576602e805b0f05574614087389c0f381c58255cf935627c451a89149347268c4f48a2d1229573628e8780ab8700dc01985aaaab320e407183632ab23fd2addc4771f05349e693839c9ec72d0454f8ae715063d8c55c55b98b4a168406e84971d0a38caadbc1f118fd53565a08a8315f61bb4a6a4cd185523342ad9cb0d14ca2a7c59b8a83002e2beaacec0eb23d1232646494a11169561e2b185a10b4a561c24d959c99b30aa466c48c99b522322165c369059556b65f98c37182956a69b28b3d14f61bfc579559d98ce47d630391f50c0147de8fb8b08ab332d0c5748b3916a22a145a58b8126815656197833714d1564e456851f255d33de1978cf6ab1b2abc559873d1569500ea0194a1280636a4930558b87f2378aac4c2c9058e25c4847801512a625ec1858960ab0f158c2d085a508be319c303557f883a107c4c9557d84ba079aabcc23911263f2c8bd87332a0613dc14187ccaaef097c0f355738ac6168450385fcaae3506444b8972aadf09841f6556984c22f62ab0c25d1d19556661b8326aaab00cc01a8326aaa7224c6c4954f0c09552e27b944f0c09106eaa5841aaa9f04cc79d441b8ed213c420d944f2839552e3b4884c9b17362c5a25545965e2b7453c8b31071b1b9c1c65541950a2e04729552baa562d0aa9ecad716062c245878b07088629caa01d4951171194e894800b2806194a8a7d14f160954e6aab8b5697b31e0c6db8bd8a6cf20ec80f8081006a4d9aa9ac7731cb54eb602e93acaa671a94353851b1cd24eb602d8780a2bf15ac2b4801512e2457c4a9945f27593cbe15d81dd2791291e15d8893148e04ec797866505da02b2a98c05b03be2edaa97d177112601840998664aa5b46744bd552b96a22d2c55d945f150954961b495208837224c3b484f12b3e50746c4841b181a181c09d95e8aa430aec8bb917905ea077c0618060aa3f)) (q (ReplayFast.packedGroup 6 0x51dc8db8bd500ea4ebc7a18baa9da32f5c7654a438fd202a4029939111da3a9c105953929da2f5c4369551270e264c31d947714860b1c73c8239275e070a521c5490c7621b4aaf84951ba63b423f4c0a91126014c41d87e900f2290c8ef901f01dd477e03c807d11264fdc9ae4fcb80f201f4160883b112608dc040839f0276538460ece8500e9290e41d889306c64034a00935c8fd3173c160883b1126290c476939f132618ec2a4947701de477c19581330422081c74481b7037a0fb433b87b50fd1290e160883b11260d8c4768323064a4e7c1038e8901b6290c1d081332ade3f2c9af95452756226ca2540a980a6173c38988ed26f600fc054807d212e19ac32f8ce127f902a69bd88ed00a61c4c99193b7041602a460e863b28ee4dca9dbc8ed11264e7c9db8dbb0c7600229dbc8ed273e224c2e7935d01de477c9fb82110bda17d42a48676a73f18fcab25323a6f623b4449841b270e4e7c9ae82c10ad6536c7b98a43275e04cc79d93229e472a5c7918b3a998b4eb4ab740a98e26224c2e7863f027251dc078818f0cde19d466294f708f602a426c539f91264e1c60e863b276d4e1e31f94f4a6f723b402987131126173c9c8937b273e01f49df93fd00220b2409d8d2720e60e7c1f6805d1f8e13f49c353fd9126500c1638233072e0e7c9d781332ade1a929dfc07d112608dc9df828127fa500c62cc2c918b14ff69fe8e78a8073e0c23b8074a77f08dc62b82c9277d4ff616393af27d14efe11b8bab0e723e0c22d8074a73f465c10587131126173c476937b273e18eca3b9373276f13dc242861f12ce3f1a9b9c893277e4ff49b9847708f61a849db8076a6e71a9c7c189e726e54ff635186a508ee279cac48396a77f4efc35386a3275a26729dfc47708f6562403b93af0d4a4ede6588780a75f224c4f3948713394e7e006800b104e46e48eb800921c2468443694c100294dee31f813929ea068c94b8fc70f6a4dec450405391ee014a9c3c89304660e2cafc8604a6e70b1c1cb5359a2ee0e0c8ae85130bfd111615d88931b0e0e5c099813b127a111296ac81523d708dc62b51958656455c1cf4e6984be39a28b4c13911263384a7b8cc528f21cca85ecf4b24c20fe49c3503da1aa3fc4a0294a72272005c7fd4f3f853e093c12c83969e3b3f1c96c4e8f9026224c8b4860092e32c7c55d8971154138fe0098f829be73384119822925b201d260ed1a1262a209c87090d512ee3fea029c84b00a61a0e3418e8e80a723ec0294bbf86d606b48ca44af835605a2029c4af0cb6014a4b3c2311e761cda257c967095e014c315939111da453c4b9943892cf014c315939112ce50f447695e692cf20ec4768966895f014c315939111da12bc41d8973287925c66f48a66895f23b4029863f0c564e444b88bbf095e4eac9bc8fcf273d12be20d84af0576547c9418dcf280210ca257c893095d2efe02988ed12ce4eac3158f1c92e3014c315939112e23c145df940328792efe2e9863f0c76224c1b18663023a47a49ae841d201a50024b8c0530c7e224c476841b2a4a259c257c9711b9e3a14aa982c909f212ba4b8c5690ad617d42f984af17c63094676496780a618fc31d889305824d7480f80810bea259a4b6c8a10d46144c030466d86d606b42e981188cd34efc58a44ad94ba298425a8a5a80a723ec0294485a36e3384af4954f0bfd014e47693910cd2014c41d84ad1d4e19b460e88151026224c242861b1f8e08c44b08c250866550c9fe92071ddd258640a88931ee645a48ae85f10e6d12164498ce10bfa4e0410684850016008c746825d264512b6029883b102a204c33488ed112612b44b08011027636ec67086070866186c03e84fc92c323b433480531026205441d84ad272225b45df896112e12efe00981dd10ae2f924b0c96127564e44aa8936324c21cfc96a8f3e92db23b4029883b0cd2204c40a84ad177e25b481e4bbfa72218245df897196862c7c57e8b5116961b949b9496f92e255424b6c81329a24b6442b88a092c32c745a08b57169e2bec71f8b48895b224c256843327e21dac358cfc7041912b620d94771ee64a0c25684af19da04cc79d899d207d12be9c8896d138a26b44dc896f002a25844e489c112f61b943c5848f0ab2357c3588ee8895b13e48db8fc722ba4e5a029c66911da4e44029866d095a3a9c2578c1da75647ac5eb9550895f19b444984af103615a42b5955f0472307461284330e724aac2fd8d26983b15ac2b48ced175639e42fd8785074257a439d8e9121792f5ea50936307f23072257c8931d0a4454242d55f09f246dc30d84851dde27dca4d84ae895b23b4029866d0cd24e445eb93ab0f8a47ac6f985690ad6557c9d7856b1126290c2fd85ed0959290e160839f046606f48ef8a432a0512b62b484ad0ad60b0444985ff02665384aa3854700c208b49ac4bd7858223b4029866d11264e4404082b70ad6557c11c8bd707de55fc27b87390f0a3b2c85ecb43163e2bf485e8b38a6cf509c56f4c1d896a2b725ebc56b2abe33b473c81330bf657a4ab7835d018a1c6c50742b791260b040408e852abe04ec6dd860709ee55fa029c05307de23b415b93ab272255445eb405380a63f1c30482b711da224c3da935d1839463e5a88b4b19ae2d5a60ed52b177f5354a748971a6c6335c930405391da0adc9d59391231e) (q (ReplayFast.packedGroup 6 0x25c672595b31d9625c2268c0a5106e25ec8af81810ac6004c00784d127fe173c8bd86a50d4617ac0db867709821b4a4e0c239058e224c41b897b22be04e41ce81810ac6004c5f186cd0d9e4aac2f584a9036e1a9c2e789ad898219da4bdd4f51cd119b694680c991da029441b8ed10db21c1438680c90ad215ac2b192551c5a00544d6897b13921e144158edb0ad215ac039895312ba50042b1881b1e0a536caeb89c120a22efc02f903d03c6360a064c0a51da21c3438286d911da224c41b820d0d6241ec02d8e592646032488a92d50f764ccc336903ca64733849ce800922ba456296ad1150f0a1eec8eb91a1001a3fc485c8d330029445671684f91ddd396644993fb00e60b2472c4ed191da029441b9169041a1ac488a889322be51dc76880350ed613e400687bb1ddd4456052883722d2224c9fd911500e5371e7658b5115d22a1459c874f1b8d2746449813b13a23382772c05d1dc9090e1218b18a3f713dc8fd528d858e49764498be1014947ee3dc8be2a3bf11c478b51d98a6a14c468b51b5845a0e724e8d42b13a146762b4856b170945a62b4856b0069457e4ea8c3717ba1b3a262cd270989443e14187ca806b00d401b86d2a16f224c2fe86010272275422f80369717128c5c5508984fa1f2a83dc2bb17c141be1638be09f97003400595c29ec749847654f4f9aae2bd2242cb0f15fa12145504ed1a8ee53d48ac800d1adf002c01b8d6e9cdf1b4c36682810f9539a65d587bb001535be6918f289a73126492e4c598f9651b260ecb09161e2e363c48b06948f42245704a2f91261b3c0ff81bd1ade4a324eac6d3239e1b324c9c705106e54cc0ee8b8492e7126423b89f689a312a42688be492df14d429886cc8fd31b3c29c86d28d0711ec95744d1a9d61b4a052c8e10149121659c8a85002e299a15bd36915e5083602f861b0419029647d88f700a618e405288931072158c63882b7092e4454742803688370b1c44984d1072e0e7c12c8e6e856f014c31c80a511da106c2b18c71090e224c2e288392ae6182415b93ab26be2264a4c8b572826121215bc0530c720294449856318e2281c41c85c52ae63f1c4ea88ed0836121c15b94191d4e1ce43c284850d062d0c57e91fb16711a0ea0c8ed0890b2bec5a091fb166d106e44985630c7231c42e288391d0a106cadc8497118e561caee80368837158c41c88930c7223b463885c52ae6281c304861f1f8e259c9d58a2f283225844b7952a80a7212c34188fb00a5031604e839c8153224c62c405391ee4e4405480c500a60fbc20d88ed27565544a95441b91da106c24287e922ee1e0c02d939d1cd11fa6449861b09e253dc612843304f61ce220dc41b090a1dac7e38527046e1cb4a7b8432890b224c9f89543090a1c742198fc70ad651e4a7b4053818a02a415d8053088a0e841e791772a7234e430d9539112613c48ce87e90e763a445a88ae916722a147298785175625ec8db808125aa3e823f4c4f1233a224c426836f2abd014e06280a91126014c2e793910e2623b43f493ab1326291c2a6847b09c600fc4b9952a948f0aec8bb8b8d0f01264e35286a303ba077c23d952e92e752544b988130e26224ca92805d0c3611ec4b695c892e71c4c15d8893128e53744b9800f0ad604ec8398a4692e723b415d8893103a457c0ee953292c34eac5ab8ae727d62ae23f4c41b2505031605480530b9e4e44476883b06ba4e7c4f987e907de55fc2a480c526be4eacaa88b4316a22ba4aa08b3882072d5c59b8b4f15ce2a0c2218b48818b18ec1ae883b0576224ca7e808109ee15ac062944f2bd208e49ac82f3073a0bd40db85ed17e6040c33b47e99076014c2e7835d10d227cc47682bb06460c9422291770796186c2a68a27235e0bdc06d8103216e18ec4c995751f9611d4276877b1a85121644993f12a8610cc7e3863f041902a69c880a907de12144b0897311da290c3f494ec92e702a4242896107de224c9c888ed148653b44368973183a3d3c7658fe117263b827a7c73b27e1307631594ed112610cc03d87cd20de18247e3823119be1cec3994961890a02a41f7939111da290c60e886d12c2554260ecb4315d22aec5508f4f150925864498961050609ec9f887390e763cec27c813317ae11fa4b0c41b086601ec31f81390f9a258439d876b1f8e443c5ebc3a11d21290e7b18b5688ff224c693847f058e01d24b0c63f2a863f1c8b4448581520fbc9c8841f083a23b424289930c7625843f4959892c3107c20e8993058220ec1f7889301020adc27b89610ad6513c18695e9047255dc0e1448580a6290c47685cf007e02a420e841f10760fbc9c88713090a4eac5eb955116862d445748a85294a2e0402b4bd796822d5c5a78b4923ae2a0c2a486e729be1382242c2c11126020480f8bd70e761dac7e38485183a209a242c63b09ee121260ed1b9001646847f880150cc2015a5ebc6a52bd2279c8da4a4380a602a420e841f07de4e448cb8a0f06c623b436c89930c7625849af87e916862d445748a85170234ca3f4d35f292a3b2c3f4496190760adc27b944f17c655e43c2873b0fd23b2c83d47e996822cdc8ec8a9e8153290c3f480a9272223b4753953929da2f5c43689730c56554411b886d112651dc4b08e792abe13e46e9873892c351dc11b889323be186c7e3915d12c21ed45d68c1ca3bf) (ReplayFast.packedGroup 6 0x51f2991c6f116694bde5a786ef166d4b665a79509150542c657390b115714b5644592d50bf92e3641e8b8ca5ab20f44b752cf968e2cd43a28b52a55b2d7ca3e52ab8dea1bdc538528d969a2ccc54d91c914fd497624c84d89e933d2427e91f500ba47b2905c45f0d99475e25486cc9ef71f047bd4ec385862f82710d1f11c424764761506d95ce2a0c568906d153d46761d1843aa22b455c19550c1884e2352818d03100e542de1a18a48a0df1b946bf503d8ed61a92817c89d2a1e569a7a7c2bf17c13b4644787b928c53aa625489d49cd320dc8174e5997ca3e0c0f08e2d80be11f26facabd159a29b4565808d15a1371e55f8acd0dfe29b207fc96f08be2752002c0a501fe00126acc65d10d1326e39d86a326bd31de3dd873898b32b346178ab497ab0da45e04bbf884648ea5c6c7c109461b325c5c8e113912e1603c8073059202a2517ccc70015272647d8034932733fc5ab45f795ce0fe455c403591ee00d22fac5370a761b3201ac8ed006903fe28d92ac806b03fc0648893014a20dc01a881b0ad2158c2fa85f7132601e40c6839f19da06f43e590c0932720dc0058233073e457c141870d09523d022fbc03501fe03240528837280245a436c8705139100d644980a520de029401a87050db2224c07f80c9106e264c4e491590f7608dc39c85f709f255a423f49c98c7e3e8400491a12332475c7f880150f0a42e46994993819218e405280350e0a224c83d862b26ba4eac72581032876506c4c98a9b15422a64545844314d1264e08193ab26be2e4c6a28ae88f6b09e413e8fe28ecb22743a7941a8153542c1cf4035814a224c83d80ff019220dc31f89d522be00d43da84450eca02a401b882388b23e0a3dac8930f7608dc39c80a909f200da01ac63f1f42002401a4765814a20dc07f80c90c7e457c4ea889320f652f422280a9006e116422f85ed03ca1dec9af93ab0192224c0818899287618241d0860504c604cc030865f0a3d17b613b82730d9d111613c827d0d9d03fe0648893014a20dc03e92b101fe1114967935d1ab103fe03e807b1126206ca2785f5040203fa222c0a5106e032429d85371eda4ac403e807b088a47ec1008433139111160528893019214dc29d807d26ba51b2064c8f711f60322121c7b51f8d03265178823058e004c05280c90eca01f403d88ed13261c14229877b0bda090c5c29177088a10cc8ec835d0bfe0bcc17a81d90f8d2e162748c76848702940648823145e264c38286d90ac61d944768b8517160fbc081824309a23f7c9af8b8d16a22ba44c18a84971b090c7ef935f27562e4c7da424384864d7c9d58b8d16a22ba46998a84971b20ac4594b8b8402218ca814b85814a032403d807d104628bc2f688ed0eca264c382877b0026114c163843313922e14abe81c3071617fc29885351fc52e161638893072e0e6411681330bf631dc03049c99126272474445ed858e224c7e385ed045a1ed41ce843304ba080465849939046004c00780a501921d9403e807b11da224c41b87e9040206dc2198e891392264c66286a493930e844e44a2fa51a208a4e8cb3314c229fc00b8af693832e34584497b894e31c2411c0a511260324a27876511da20dc4bd87050ef600145c58823103925ee05288930192513c03e88370fd24d74102497186fe34aa3b2c89323f613dc3dc93e3289e482a064c8f701910e2611887650e65032647d89710ac60e2416380130192224c052897b0e1a12a44e889c1215601e409c87cb073a06f47f149c1858e06dc0dc89c11fc527461d080a512f623b4064870513934d7c9d5889b020525ee1c482c70192224c052883712f62724855807902721f2c1ce81bd0d9d272616381b703721b3c4e0d10f072d25ee4b880a5106e158c1c48013019239bc25485cf10d2003c476889312f627048bb83cd05d6459c30d854d21564bdc70184e293834d7c1d0832d106e0b1c9d5957d215601e43e58a2f07de226c4e4497b8b9e004c00788ed014a264c66286a50d46076c4ce84c11f8e058433b4971a51a0e221c9cd2d1e9d0e2606480a5106e467447680c9014a0e24382877b112620dc83d89d103ca2e141c98f1d00be37d41e294bd0272492c4bd439391da029441b80c913a22e141c48705112641ec0f2877b26be4eac4b8925d0582040c4bd8139072652f45da889325b217f4131845f193525ee41b89d1170a1c14449907b03ca23b43bd86070c02117c7e38c590452522c1cd497191da0294064870527560e8492e8bd50c1225c21c4c0c911da224c052883722d239bc4e88037216e116422f86091f8e04f4303897b114223b43bd80a5106e1b3c13b8fc70452224c8b4907b071207941314389814a20dc03c8893071220724bdc22920f64eac1398f830ef607941318df5074225c644e81028cdb2bdc3c48af489a33edc59c40c9814a20dc064800f00261344386866d0ac612a44b8800b0f763ca24b8c0a50192134433685630e1a1c14476897b272608e4163800f112604e41ce92ab0f0a1b0c4b881c326b20f2c9d9466d858e224c5f044d1814a23b4064897b04720b1c44988370cda158c8af841f081e04e41ce83a113821e142688bbf26b221348bb4bbf9c96029441b915f07de003c4b885cf10d20cb44e48dc71d962a824e4cb4f1506356c5734971830206241f78f0512e2174c75494ef022d)))) (q (q (ReplayFast.packedGroup 6 0x2ef658b94091675108eae48b088147239447488db01462d1c5a98b4d15ca1cfc78e88db01462d4c4728b4d168e23a421147c3907e158c31e888b0c0247d48e54423a25a3a6c15d87f68147028c2b188e911ca01e431e888b084626c421390c124760a0492087c32a8a47c45de8b0914c24eecae14bbd8c7a158c41f926f0b411f0e21180a3136223a447287c316cf2c24571890314c11f0e47288db084618f44458427247643041408dc9065a0b045b3912d0f852d9e5de8b4e8847028c46d88e911ca108c5b38bbf1a023c8c4ec4d01807220fc5668ae3156a0ac419d8d011b2603342d68c329e4700e439f93b70dc635fc9378487278937cea218aa8977f20fc2b1807900fa18f444585951e9230cc2d685c706812d9e55c8ae7169e0cec5b38bbd96f22d025b3cb0d0ac618f45c8957e884723a4472863d11162efc2118b4513b353243e1cb791675108e472863d11162efc03c80a3084636ec20d84871cda1e1441f85630f862cf434089d9275e37ac584883f0ac618f44458a9b033229842e395b893b300e435a47c38c7a222c03c80a3084636ec20d84870072466c47288e911b618f44458bbf0f863c8c15d912c8f872ae45a08ae7177a2d3a20dc83f0ac618f45fd8f5f0b41028e47488e50f864ef420d8b67014627641708a9c93b327645848b1919672b8ca4e8a9a93b3276437193cc93b32c144ec8b148147222c31e90c10502109c420807900fa028a5b3c88b0c7a106c86082810f0a1f0c46d88e911ca37241968b67168e2cfc5a98b4d15ca2a0439f805696cf51a45b38b19162a29d43718cb296cf26545838b0515ae2d9c58493dd14e5106e46d88e911ca106c5a38b53169a2b9439f8df31e3b47145674df38f86106c5a388e5169a236c5a98b0b225a2cfc340886f054e4d8220dc7c311b623a4472841b1be651942d893bf25e62df45528aa3086a47125bec5b116f9106e3e188e911ca106c6f9cb1915b22aac5de8b148837106c461888b0f8623a447294650b6237cc9568deb28020774ad04df38b624dea20dc7c311d2239420d8b5b1be62b649138aaa9be71f0c472841b16b623a449694648837108c445863d11aa205440988db1b76239420d8279072e37cca89915d04c21e0428985fc9be718f444594eb26763c7220dc423111618f446a881511b636ec474807d27364cec78e8fc700ea37cc0ee841aa677097499d512d8c7a335c74d8609074244b29cdc423111618f446a881500f201f49f480751e3a4cec114939aa8cb2aa456b944396ce489a3e1c8db11d2239403c807d0c7a222c41e8bbf0f8648ec860827f2a864aec9af94652886577c2d88b1915b22c4ca338aaaabbf2aa456b8b091606519e3779226a887510ca33943b286f50dc1d38add1dbe2b8aa1bcac71dbe2b326d1cda315813b46412888b233210a427b8ed3286e3b42aeec20121fe3452995c45f09514996995837a8eeb1dd43fc464d80f6158c253864d09d24992ae4ca612b87066454d55b38e061b32689cd13291e39b2a03c0e1280d52962b1888b031206148fa8bfa9f9700247e5516b89ee204c9f18739294a003c11d4c2da0b630b48b555999b262ae2ac4c1bd04094ee618a93b8ab0f20f441287b725f64aea8ccc841104a1edc2149198a533222c41e88250f6e10948cc84f723f64f8c94c4e1d80722d245a786e31c3955fe6de8afaaafb0e846cd557988524ecaabbc84115be46e4481842927662972ab9c88b2a761a9c0ee944eaad3222c09c84250731559641e888b1bd62f940ee9168aaab2b846c98ab2aaa7094411e4c19a0f230643eb87d5029e26faa35c42927ca4cbca3553b38572037c9d9514b805e00ac8a589e2aa9f0fc47de428f8e860a3aa6dc92d13c54da637d86fd14e13c261128b4d29b62cca112cf09044a2a0237acb330dea2bda991d36926462be2aa3caf908e22cd2939c01124e5551603e888b1e92537c03a53698dde4da2939c49724e52da619d8b6893b33b044ca40a385722764195856b0145276615c832313b20caa1d2d1c1137e241c1d2843aaa87004436b91f18ad2117c8f855418e0a2752a9cc33b132954ce19a8994aa5f363456e40d58056035277ac7671dea483aa8fd1c51581542e6de8af2aa1324b458454fd890e3ddaa7bc995161953be9d78af30df62cf23f8c7f104e21cca8fad1f50c0d53a611e9000a9c34a4ca5554df9082109c0fe82c30655536e37b8a7ea9ab2a0c3a78a7e86e30dc422b54d1966e30fc5a054bd9116210480f54a580f613dc8f8549796da2d7c54e548b8e0e22828fac53108be47d2a43d497030a2352a3cc1dd0d514cee211933aa25b222c6f9912ca8ef222c212813920e5519e97b93a4a8c721bca1d544b953e324c55c543d80ae2a02a1ccb4f15360eb4566542b907a1c1c9b9542788be3cb2a0dcb490cf62cdaa02c49908c9500e71888ac8e331c649fec03f09b94fee2d6947ca7ef1d3ca3353eba76a46a2860c84121813e9e0ef8fa6a77f2d045b88b4e98c7318c35152f3a5e62ac29dbcadf168247145644df99bf2210487053b386b60c929d7c6e30dd22bda9cfd5a927494e760ed86a4a70f303c03088ad04ba1a929bdcb5b27494bce6c98ade9f1b0d1ca3e4e21ab523e32326c64d107a222c03e84a71ef64bcc710537392de380c35193ad12d90d061a0947ca6d31bec57853599eba) (ReplayFast.packedGroup 6 0x3f2a326c0a3026e23a43268653111618f420d884116f20d1c1a99409262a2a44abc8a568ca7222c31e841b108244e42148b79068e0d4c54793b314a91936445863d08360a8c5828b15132a55dc76045279fd615a42b594730d49106e3df90c0854720942139198826f23a447280a3026e0a8c20d88e511d2236c09b85270bce193455c8aa515462ac41d386e3280e47a43df8e6d07de33d2326c8e90c9a2b7ca9f8a6e8c9b239447485270bce033401c833b195a2394474813706762de456445e7907e18f46198bfb0b86199c8db84aa8a4f149c5558ab128122aa2293c52706832b641a08ad68a4f37cc19d82428547028c47288e9026e0a8c20dcb09156a2b8c19d8d010567265458c42a3814618f4151856317220acc18ecaa91b7a2a9a159c8e511d204dc31e856317220acc7918ad6856718f42b18b91063a0ac4159431d86761edc41e8039063a386c91381e90db21b3a18ec63d0ac62e44159c31d1b250a8e47482a315562a945548b6913290a8e05188e911ca04dc1518ad716ca3202151c33b0c7a20941f787b7107a00e415195391586489c36c8c87185d0a8e19d863d104a0fbc01c8ac12bbe3ef4ac341378c7a44a494c8653276a003400491b9002a1b8ca0840a38c9a04dc5a388e511d2236c5a68ae516a61cfc05182a3118a3c72151c0a30f8604dc5a388e5169a23a4326807b0c7a344c09d841b16fa121c24d8b3f021241bc57c40a3826e2d1c46d8b5311ca2d3439f88e915ca028c59f87872879028e09b8b4711b62d4c4728b4d0e7e23a4572864d0c7a222c41e87c111aa028c2108f1c814720f4445863d0c9a1f0446a813711ca236c474807b0146523c55b936d05662e342f386cd196a1b3c4b782a30a5a07a40db81bd0d0e0aa454e95650ef612046a1852722ee098a343c13711d22b9455b8a81066e20f4445863d0c9a1f046bd88d48bcf193431e813711b62d4c4728b4d168e513c6f792d485674db409b8ab716361a1c15382a9056a0acc09b8a9d11d22b944728b4d107a222c31e864d0f822354a478b0b0ab22d1c46d8b5310de01ec51e89f91366028c66b8e9b1b7611bc30483a107724cdc48b85e712121a2459a870703ba2be417c85af08d241fa344c6d90e7e11b478b4687826e2d1c46d8b5310de2c2c68d86870d1204dc4748ae5156e2a0419b8b4711b62d4c43788e5169a19342908b0b147a27e44d98e9b1b7611bc1dc89171226242406890128c9b04dc5a388db16a623945a6873f11d22b9478e8137168e236c5a988e5169a028c89691a88683502456f4243932a4b0209bc0a30c7a222c47288e90486158c41f87c306822d144ec8df915c220fc2b1863d17221934a178fcb1b2652940c1813715662fec2178dca93b323945a287c3107e158c474863d027604e47e58b7d118a27621a0c24301462ef41a04df9a90e3f2c9378df89e4736f456a43418f8620fc2b188e50c7a222c1a094871f9637e42d685c3273d37e641f863d111651ec7ba43418f8620fc2b188e90c7a19347e594a5030604dc6198bfb0b5a171c6e5842f06812ef612187c3107e158c47488e51e46028c31e888b027604e47e588c5083614c49b586091bf2090c445863d107e028c2b187c302723f2c09d88c5083614c49b58609094200dc791886f11ca2ef466d8f131535231631e888b11892ef6445841b0a6237bc9b54b7d9116129c65d84210835090e1218b1711d22b845be835114f92df64ca8b068487090c47488e51e462df4561931d15b12df647488e516fa2b8c56b85b123e2028c1218b7d1ebe23a456b85b11ef6458c8d08f2311ca23a4571873f157a3cd474d91410c122ef4a1b5163907a10a47ae93b3223729bc1aa8a509ef723a45b28aa49ebf23a44ca8ad69d1f15043ea4b7d91ca2df48cd88e5132a2c225bec2431e461cfc5be8351238a29b25becf2304862df25dec07b0c7a222c41e8f7b2a760ae4a5e944f03ba47649dc4b7d8e7e51f42d8951e848723945be8243160e2ef45a24dbb8eaa446a121cb7d048623a44728f231d1e36ec58a8ad916322de4196833b1ebe2aaa6ddc8e911ca16c45828b0928ca10845bc832d1b753a3e5be88e911ca3a3c8b151f196e22b7a747c8e51d1e51f48cdc35114fd3a3e791824316fa51f4196833b1d1e3d7e2108dbb9b92222c31e8dbb19ae3a6c30483a11d12179a747cb7115612df612180a30c7a1f049718b7d0f8220f403d88e911ca3a3c57f8aab15b22c642dd833b15da4acc5ba8b129d1f1f0441e807b11d223942d885b516122b5c5548aeb06764acc5ba8b029bf3335c5714b7d8c7a090c3e092e311d22d7e5b5947c848723a447280a30c7a222c12187c916be109409c8e8f11a92d7e89c93151bf22df48dc424391d2239479180a30c7a222c7af84250272466c2d695af258a068c94b8fc7048651dc30382bb16be47c28facb070b622c5a8f8c89723e22bfc58c85bb16ea2bb4a158b12a3e3225c2d885b516122bac5ba942b1605466e0518f5f1116109409c919b05820e7c05481bd1b92472e196947ca3373c8c47480a31ebe5554472919b1b2644b455a519b91d22394571912d827218f44458e9b19ae0e843049569103618027afc8e922724c546fc953923413a3e747881329053d2653285bf2749231697185350a7223149b54f2391b623944748b4f15ce2a0c5dfc3511909)) (q (ReplayFast.packedGroup 6 0x1c2018c9a10b5a002c0068009006247a44e28651262a16bc2d994a721aa1c5408e8c6f035a56b45ea91a11c92438238ac00b0012003401880370b5a26844e28651262a16bca538715002a16cc86a8953065a0dac1b18369234243847fd8ff105264264389870d12ba46e40e88d76a1332684005800d0012271432893150b6643541b190e106d6468401880370b5a16bca5391d524b23926052893f17e223844134bf18c5a431238ac715213119464d08bf111ee19425f8d3b5001a16b4004800b134220e47198563127e4df43158e490cc221dc5f891a106c248648704bf1801a16b4004800b134220e47198563127e4df47248877103618ac5f894a70b7a4354aac8c7d21c12fc600685ad0012002c4d088391c66158c49f937d1c9221dc330862b125e2fc490991b8a76f218c32f84e0a76b00342d680090016268441c8e330ac624fc40d937d23d224bc19390e111f639248d0882d0cc24e7e43b8c889adf0cb45ba49a1a352254c2d6800b001a002401b91e9138a16c498a8ff11342558c6b690e0934347a4006800b125e0024a55881b10260cb419f83271371254e2d6800b001a002401b80310db226848dc895323521ba4371939e92a726848dc800b001a002447b80150dce254a4d0c00b001a00249da89a1106e1b6400680091add4ed6004892f0016003401b86d9299e210c369539f8ca24264a534f59801a002c004947d1eb246841a889529eb34e94006800b00123d648dc86eb12a53d66006800b0012254c006800b00123d6419f8ffb13722114a06539b8f16471a9bdc05b046249d2918c76b24614d4699994e6a677170c24f85a28737059c3144395873620641ca4f3d9086127c8ea801308ba1b343698b9105023cf206ec0e101ba28bc01953379086167c0c589d4a6630ae41b38a3f1806080404d4f5f9c7a115a1eec2b9057a0f746e58f5e9acb127c6b290330a5e39ba92cc8371eda4964369531d8d4200fc27152fb9f8a3f6c0709330a5e7204440a9350a5db20ec62f52d5867e0d5455d8a67258b0ae47c452ad86de54b294cca29007a291294bc871157600f4556528b8c5a5142937c4351131260e3a78982a4832224398520b837a0aec2198e89073e0f3409f51f197162cb28ebd20b12de475a8f0d28f163945a62b4916904023dba04dcc2101364c02879c45921e547463168f769f9f3f3c01e8bbc9f9b3f348c4caa523122ae28dad0a9163946661ce8397030a309272ec3ef072e3c9a5dece5d177a2bfa7e6caaf156633fc55c4f279f9a3c9cac24f4b9e962ae2792cf2516ad458e5908b2b0e8a2c9277ecefd162144e689e857b225b2bec2388b36a25319ec23886f90d25430655683f915b539765de8e5ca0df2b9c3068ad69a03340458e5013905a0fe41824feb905a3c8a7ebc6451f9717142d24fbd905a22ca0cdc0df0336030c08a4f7b9b66569c44d4f75a0e647841cc4f5f83161682791ce4f2b0a22ca78ed36315c62a6c67b8ab49daf21d443b8b249da30b1c8da4a1fa4a622623a8c751143d3b0639d8bb89cdb16f42bd4e5b81c64f6270dc1df00c137e640880131be706dc7b74def868a2c3c84980b9101a0aac1718ad3038a27245968a8503a22ce438988ed16ae18347eb857c891b12242468b889b73206c2b294eb05e535ee32092ec9a37121c8e84d1387420852680cac3238a2b6267ac4c308f9321e4b784fc99033f4cae844dd893211dc26e4c4d80c2303c72d45459036119224ac475001a12542a24bfb8caa36e2036c03d00d92ef62ad855916212df62a684db179a19da2a2c54509b92d9659b8b4f1dbe2d4a334c669163d27664968b18918b1c1c351488b8bda1fe23e1c29f04e209d41cb468995760cdc6bb46878ab62cb2329c0dd1b960722326c60d1b1918f62d280e11f95179e41b87050fd24aea293c4cf098e3e0a266c3b71ab510ae0df8819102a206c3f486cf0f761ca480a800a883751fc62642e195b216c456b42a3932a2aaa09bd547161500f6470803c81472c3436c87050e1a4d7ca0d8b3719aa2bea01ec0a3026e00f432688db159e2d4c474868915c900f609b88e9085600f441e884119f500f609b88db08562b3c5a988e911ca028c31e888b099a505c151841b0bce232c01e91a905c22a749d995b10ca64ffc2934653a77a2d3459a8b5b27ed133609b88db08562b3c4748ae516a623945a68ab71b5e2a02215c137014644a49f5417183be1a9209bc0a311ca23a446d81370c9a05c45668b4f0d122b8a0b8c0a3026e13dc326888b0c7a01f43de916b099a236c47488e50ca62b6456b85b123e201f4326807b111618f43de916b02e210ac76892b326d24a2a266c63d1116158c26646538d0e194a344d1c50e763b5a343c6e3283d194e051813711ca23a446d8687162a2c142d880a3026e193431e803d11d201f403d888b0f7a45ac0b8842b11ca2654760865326f51a1e03e864d00f6222c31e87bd22d605c42158ed125664da4a0f46538c9a18f4445807d0f7a45ac0b892fb29f213dc03d8feb1dae4f8cab9856b0d423f1c9dc464d89ee1ef431e888b17c6513c3588607173a4f5209bc8e911ca028c31e888b026e210420d85e70c9a2c645848ae328d619444ca834706a62a6c9d98a608ca30034328464d814604dc2f3863d054623a432683408bcf222c31e841b054621042b185e701d6) (q (ReplayFast.packedGroup 6 0x45541cc538991ee579c160883b014a494c45a88b129ca0fbc3c2832318ae09e410343e98572545c17a8c2103b20fa202ac35d1cf64cdc41d82b923060154976533790760ae41ae918300f206241038a3ea49f1a9c352851b22e51b562ad85bd227a15dc02880b701621b525ffc56917fd47564488239271135ae72b92470e6934966b58b5299a700540ff92bf0f760a1260ec1ff1e861b3a5cbc4a528e52df69ab93372ab51f8e00a84838c8a39f4224c17f0ced0f762d695b1287a50dc1ee85650ace01cc5cb84490e0e077480586a5007e1e1439d84e10a7e1f8c87087d50dfa29242df8a72889316b4ad8943d286e0f745cb85670aca206c42191d50db211242d18d7b0c8a005479491cf05060cac67544498b5a56c4a1e943707ba2e5c2b2856700e6475438590e119a600fc36c8563102e166c2248201037a06dc36180ed1f8601ec0bf837316fa23d424184fb09b61ce429f935f0faa2f342df8c1c979b299c3c48a5e88930f742cd85ad2b6250f4a1b8b97108615942b391d50e16334c01f86d91036205c0e48d2501da2f34a0683590a920c8c26d848308922df25e6d333007e2f3429794ab002a443c1969338a1c329842df8b08979b136c5e688fe9a4b56c40758ceb9e9a52aa669d4370b5a50f4ad8884307ba15942b3807323aa00fc38586d9172e205c321933b249e242c0e4878525f233ac474817f16fa236c241935f09b614fca3587d514c12e5e2b3856500e6158c40b884316162ca4669933b172e43845a68d25166a4754927890b168e1cf443d88db234e2d4a927c2010d8603b40c488d49a4b1c1c9648d1511d20dca5cbccd32676158c2b3856500e6206c40b8843249e2d54692870720161b4c68a8785037a03b4a5d8ab7269e2e5c5674d258aca34948eac03f23a934965aa8cd32676033453185670aca01cc40d8817150234940e48d17037a03b455b934f067a3ffc5674d25902e1c2c540803f169a1b64669933b0aca1e146928b5311ea2b941498bcd09b6519629f87dc979b120c5e6851b16fa22b40bf93209a4b2cd45aa85631652523c5854cd38ace1594039881b10861904322801513aa510c79486d90e162cd43dd8f43169a2d1c0e28d2487bb50dcad88843287a16b42d3955b0c56062ca2186390c82190ca32801501da0f749ee910105361b6438587850f76443c99c832d06b252ac5a68b3516162d545948ae5168e1cf46698acf2402461c5a95465a86e16b4a1e95b11086556c2d3818b0022519407482bf001e510ca3b8b3516162ca4a418b55169a2d4ca47c74f2401520ea6b88f506e551dea3b95b1108616b4a1e85a701d23d34a54547f802a0814958547ba6661cc48ac84eb002951de2d6943d2b6251ce421955b0b4e062c9ee546b8b7e577aa33ca6714662992a32c70b27b9510e38393dd8bea27521eec3dd27b93f0e40d8fc2a87b56c424f9437862e298c58585bd15f1376603e87b91bb14f66289924727b150aea158b0b298a4dac57f542ba85653142dd936b15d950ae57c85af26d62c6aa0fcef91135506e2078396a82f1ee4a08c7bb002950262078014a80f36f457e53f7a8ae30da9f5cdcb0392382c61b53e38d9e1fa43e553dd9086206c15e8dcb0b4d4c8e2b5856900e5382e0c68e0a80ef01dc9d240758f122d32039c07300e91bd6067915080ef4c8c37a407580ee01d400a53d98e521b329eac18508ad14362868730a79b223c0968604a78b183458753bf961e4ee63068cdaa76f4ed458f4a1f8c123f1c50f53b5932a2c3a9bed10d161d4c56585860d16514a2e3d887af0029486e3168b2aa433127479b45b79056161c2db837f15d5484e5a991ff16a947a659b86f31505478e127808ea373204440b91e2a3530d6c7fa51a195be44ee3758a6ea1db17d499b50e18f5a3f6a0d7c81902be06ba86ac1b70409431606183e8a1732b9c84cd20115ad423e39d9200a04f00ac0168c5b139d09be458826f11693fee05c913c9fe32aec5558e4b13513d667918aba9c9310a400a4e338c5a27326bbc07d086526e641488b7137222d2637c35d05e9031617a893d0189271641c85650b4926e643b878b164d26866a3893c91730aec09f8d270866361a45bc8b90ff622da4aecf6f08c21b4a4a2cab322c22aba49fd2bf0e6524be37b85ee8e2b18543a58cde8cc308c435844bd807612f201bc05f03c100c63b39026802b00248d480311eb100260058009001a43b4470882711f646848f4892f1ff656b487083f90e2a4c54415800b0012003447b8015006e21b4330893f24b230c48dc493f8cc247a44978ffb2b5a43847f888e1104e1c5498a800b0012003447b80150db21c1438991b92276529a330c8971fe2238441388fb2342002c004800d11ee00544ae955f217220dc3308e52925f1c5498a88e1104e20ac47d91a10016002400688f7002a47a4497893f137220ec3308db5128a423c19583ef116621b4876493f91f6468438a931511c2209c1fc89a1183624fa4d0c0090016003447b88e1104e1c5498a882b1716025c4a2482f905e1aea4a9c87725151c562e2800b001a002401b91e90b46190c38a88fb23411c5600688390012002c7198563127e209c43b88f7002a198401b91e90b4618ac38a89b92436444238ac00b0012003447b8015104e20e4330803723d2168c315919e8ca34edca6e4071865e) (ReplayFast.packedGroup 6 0x42dca5282010b8a23842b18565102e20e447b88ed1a2a1fa4367859d0f0a10bc1f7915f267e0a0c88781811cc2261450f8a61149613345244a1fa16e0fbc730898524a6287c2428da3197228ac1db88b31002424a515ca9b14d2575c54a4a1f87de26145f2955f03b61cec3b48a1f2c1926168368b4e839b171447b88ed0ac62384ad49629039a29445308a5d14ce2994524878b05261f5c39d873f2c5e297a0e6c56311c258a4ad48985169e2b9c54f8afb150628ac0e68c3a9457158c47090b70aae58a44c28b2b161a2bec2de8a9f01722b9c541803b020215e43058b4116ae2d3c3c59499148226dc9298913116623845ab8a4113fa2b9c1f783fb07fa28ac47085630ace1594a52881b102e20e425585a301d64274aba562f8ac6159c2b294a51036205cb174985ab52158ca5285670aca206c40b898516122b5c5878b0514e61e2c699873b0e7e58bc58349858ac652940d889850aae02e4b188ad515b616f48378578ac63158ca5281b124a62614ad485670aca206c40b8cdb0c1a4b4c5938b2d14ee1e2c699873b0e7e2c94b17c23922f61ccca648a0709f61f3414191550b452616ad48a0d1396261454b8a8b15362a4c5478a8d154229a430682930daa1d5c86e5629ac5242deb178a51216e292ab17d62f06920d14537562f95160d3c534509d802a0cb41879629240608cc84e562ba1220e7ab14cc831cc258a4b16860d2c562962b16cb0f160a20a4a94562b8c1a2a4c7238ac4ac53574c641562790f62caa730cad714a239845455625a94a205c95f94a6ac471ef43df8014ac4304ac1cf561fa7ca129c68b561d894e03b42d14fa3917e3e8ab0dc2b9057e372c92d561991225522b0acae910562b62995c27b05364cac63b55b786620c0a48dc01501be105448d5491a9222c3aa82c2a9066256da668caad164229dc5498a5919a22c02a4dcadb07e62b125d3c0ad00e503960ae8ba70732070411e403381ca00ca968d2d1159621fc59246878d0e2c3a9a2cb150c5a2c8a0a9c153164139a62e4870d093e39a429d8b7c9c7b1c8465c871b11c238f44768b369c7b2b745998c3316422ce471e8b030c1a54149a283ef07f22abc160842f0656529436385a6a68b296c1a784cd152a344c0624e3d95ba2ccc1498b3109a24f6a311ca7f14e629dc541931314f9057e07580e301d20ae4421831b040608047988015294a01cc71e86cd2b664d14311846525be139c49c806102be115a71ed4a500e6005494586c32936493c23c8e3d03be24e403081ab08ad31862b18c60aa6b1c44a9a444f889e1fe2a06ca7d0e8a29e206dc51d22ba5032040ca69069a29247ae8f5b065a00e40d688f511fa23a45418a7f2c2a2a1404b8a6d05823fd453a961707420f1c95a83c50102204c4228a7b0f16036c53b8d898c5a47fa06dca8514fe29ec25a8a791f8e3a6c53e84f11e763622040c03914d23d741968f5b069a23d454188fd14fe23a4542809714da585452482c11fea29d40d69617074258641e292b5078e38ac96d832301b6586c09f80811d3629f2040c2c106463fd4b0e82c1010255d2b0ecfc714fe212c2a3863b0cee33848db8ba10ba206dc95b8be50449586e1cf81bd04f2081c054947b0e763a42b0cc893112229dc8748a7cac2f0b0422b808f00b6093c1ca83971022224c71592db01b604fa047c2c1011e4b7c138832310220e5ab0ac41708162a1404b8a6cac271e14765561197da0b642bd560f94fe29b48df8a7cac1b38bc218867700f60a829e5c88327954f4615c93d0ac171e241ff8de28bbf04842ef56099b2e3172b03c7071cdd581640a85a0ac071e145d855f5890e57d2b00cc6726e63f1c2ff55ff8b8a39d2afecbab294936062e6883906d21c1415c8d8101c637148d48cbd230606f4a2b8c370cc653242d255fb8f0a3c8a822c4a520894c1e0099306abf31a8cafbc47900c157d63c28f6cabe715b478955f191da2d3aaf7c257053d57b6a52806eabd70a7c3fc55e9857a579e15f8072abcb030c1ad82f4abc70304039535b8ef205c2324c4c126b5191e3238648abbf15b474255d186d2174c6a355c9819a4542ae1c95315fd56e647b8b08ab5f386c17955ad8dfe071461d55a7907252946f555a186d216a2ac3c953161119263248014ab0b25fc39a5579865a10eaabbc5c52ae7306c57f447f912611fc69381c105930b2403955698a6e062c00a556591ee23ec5a88d4d15d1557e35186a52032279caaac9a50a6a1cca0cac19515d138fe3f486d31ede51bc71f55458026003ca7586c30d491ea63d487ab0029405692190148063220c0184965801e34544b285390f95550ea528ebe82ff06040bf832aaa5b173c43454f998362c626bbc07b1aed539e5498aa129af480454754cf85760e72a64c817297b1ccc29a87369db31ee476c40c5818a224441c82bb00fa08dc1cb8283103a529e2b285631b071ccc39c851309f5031644882bb1b0603141794d839b06224441c82bb06ba529c11c94a51039529e4488397073a51dc0c28c67002a19543de88650b4614c439c4d8391220aec6c183c306ce0312a52c5670aca01ca64ec891083a327210cc2930de60862a4ec07b00fa10c2a41caf715f62bc425a8af2a8ef0e741cb8185086551ae163943d8ada2f8232bc657002950361cc8dd702ba0182670d1b719c201ca8aac05d1dca))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e1497c933311f62d145a884532502378a62fcbc10b9a351c782883710d2047433185a3094e1b040d18b090ac62c9cb1288e111da4d7c5a89201169d200641b880088a700e45a6881f16a220a4415882d167a2c6455a845310030d8c07188011036325ca52480186c617347df8b7b10023bec6e548018b9a2dec2538fbf031a55645ee82c3058a4faa229cb51105a2ad44158b1910522cf4a608039169a207c229880102fa317c3828d6101d63f5a6b0d15f0fd217d418d931890032d444148b3d105a2ad44158b1900722d3415c835d1612530457b87fd0b8a4bb46a386d911da2ccc5a7930907422d444168ab505722c244158b19103e1fec10a943b18c22c9a229cb5110562c6401c8b4d0b8a114a240c3d708ad114e2298b51105a2ad44158b1910522cf4a608039169a207c240817d18be556c9ab870521d91206976835d05721c1477d95dd2601114e5a8882d156a20a459e8039169a120422992ed0d8e28fa229c48114c2114c5a8882b163220a459e94c100722d340be8c5f0e0a200262fd4c1153627445844801953620b455a8829167a00e45a687fb1a8e3e0c35183611d861cec4518ae317262d3a240cb5110562c6401c85c51699114e5a88829167a20ac58c84a5105a2ad4a608039169a12042298be5038a20042cb842f182a3962400cb0916a220b455a8829167a00e45a68801103e351c62f832d1ac22a6a6e5cdcb0b3e10baaafc18d22bd5306a60936716a1530601c88e116994d9e01c8b4d105220ac4168b3d16322ad49b2c70d2683127c68a94a51cd14a5647b871a93272d2c4c98b38a50b4a2c36851559ba61b3a888ca8b07f22a82109c5630b9a03841094e699cd230e287fc8fb1f69437615e961aa127424c571509d856230124a2cab5128a2a9a849cb51159a2c6453090a915693b5e25286cc87c7058c12e82f107c5235e46b803d171621f246bced711ae3cae795962716913b5e76b8b4b10f62cb2836c27f0415368e40d8da2832b23ec0ca4da383861a74a64419591da06542b188f71b462a6a820c8e116a13f3607086450b453ca600a80e10b4533460be8f0519a1065671e817d032a3c146688a6b11da2a941498a87068605f42e68ab9099a238455c87cf26ca1ab455d8f2721ba55c439d84350c5658ba0cac8ed0329389641894c0832b065471e462390621ab431141958ac620c43e786ad11c2494c0ca862395162a847f08c88832b158c47092530aae52942b2817d0b9a20c43e786ad055206543c580970c462af471288b315c20fbc6768e7902b63b944ce956f207e287a311d253106232220cac56324a60bf43e794a516ae54ac6df8239032a58bca6486450c4538f6476817d1e0a334447d85630ace1594a52881b102e20e471e8a93152e2a7c47b8a9b11c221c4547860d1542227466f95d307421d3c8208a949c7b158c71e8a6f14e629dc6ff8a829c7b05f47828cd10ac6159c2b294a51036205c41c88f71c7a3ca45528aad15722ac41a18871172a23842668aaf07de3c9c382904117ca26740dc815b073d3ca647b8e3d0ac63ca47e68b0515be2d049698de69f9b22bc416809702fa3c1466885630ace1594a52881b102e20e47e68ad715b62b9c55e860d21c62b7468990409f9b22bc416833102fa3c1466885670aca529440d881710720a4c7e694c3198a0e8482081031cf208e46bb9199294d41063828be529d606e48cc8dcc9f9b0fe47dbc2930662449a794c56311c2494c5878b2d15d24ee45ab4e5b91c22d0a71ec5631b472c9c5718b09169e23843068de716a133462e6856706c6396a662c3f9087528ae6bb94a6919308e4a3b417d91f605f2242c097159107361cf9285072d05f62e288e10ac6159c2b294a5107205f42cc859b0c8a19040e688f711da4f7443488c92c51073647b817d0c82191424288ed039912160be86410c8a00542cd85990ace159441c86ad2a823ca43dd8484839b238400a859b0c56158c2b38565294a206c40b88390e3658a431181cd11930db49c991108c47158c2b394a52c4a312c67692851cf10736b148233039a070c66294151d11073692994eb064e5064464952a82fb171447085630ace1594a52881b102e07343118a2b11ee23b438d962919a2168c50384ab0a5a01ec03e85391aee082c5f1817d038658aca3b417d93ce08b4662839902fa04fc0728676998b3b946624cd181da319c0c4934f073233b48aa89e7198b331481f4a2b839a26162e288391309287e9b38ae68c4707342e288390c4626161b688688c47159c2e281cd143e1ab447094a50ac6205c384870519a242dc4768a2b0d82167424294a704723c9c4c28da30c1a574a242c5c5107223b447084850ac642dc36c935f0c4638f4081909d1f6a3f7c1db9040945742dc4708705090a1c2436c8567143e1ab42b194a51036205c2d180ed18ce01e40c48a2b039206f41cf94a71cc23f34311909d105a3edc8f384432b7d28ae85b87850f9633b47938e61130a42dc51592951d9613344168a6a943f01ecb0e41cd91c2158ca528839039a1ab41008a1f0e121c14849906d2726129c76c8d170f0a23b484ed2530c4643fc84e944ca1ff2a645458a9b26822a5284ed09d15ae294456a80171f2142761db943aa1275294100881b107243fa836d4a50402206c41c949d10c60c9c2ce80eb1a2e0a0c00a4a1f839a) (ReplayFast.packedGroup 6 0x1cb439482bf001607fc188856310863c4c36786d9202e5332215ca4b012e293a188c00b03fe004c01e94452576205442281c303ba0c4215fc1c10e5213dc056801300121dac7e380c9007a3cec3b487670ebe067c31f92431026206c2b192bb036e080415f8be50d4e1b3418ac4c1098619da15fd4450db21c1c150867711fe16b42eb8f891e6651720e0c0ad001e1d7c01e80090ed63f1c064888f26d6511415f842b0e7225fc7e981c108fe01ec31d85ff22d60c5436792b30db25174a1593a488ff004c005949f257510ae05687b927fe002a15fc23518ed02b63af803d00121dac7e380c9111e3cec05680730ad246dc27c8fa112e618ac31c860519021eeca15944502b6055c15f8d73108a1b3c788945c857f03243b5888f09f231dc924803d2b0209c46d0947c815b1dac4478f3b00121d9c3af80c90ed204c47e3856b0c0218fc01e8639288a18ac15f8815108a10ac06080ad01e63e2479385e716d611fa2f3cb5314662d5223fc6390c5600f4a348a3324be51f2215d44506210afe01e94450ad6407c40e82bf06235174a9495071eb62652004c76b1f8e03244478f3b0ece00242b581310c02029441b8f4f103a027c47d866307ca05a2004c76b1f8e223c0048073236e13e47d080a5106e1c142228c7680130c443b58fc70192223c79d812d014a20dc382842b103a17ec00487b925ae1fa2188c76b1f8e3cec23f88130ac6029438285e70bfe13dc39491d71b9a3db418885cf036e002c353819f1359179e447863f0c7617cc004c00909634afc63b447f8ed63f1c44786050c024e0492187290c7200540528311802607fc2f340c9971603241888f3b026600f43b586391f8e18fc31d80150e3a13e41648c9d08fe2d5458f9481276911fe064863f0c763cec099876b1f8e005438e84f905921da423f92b5193a00f431c944506221d9c31584b1153e2d4c5b694688e3b223c26294010c0913166768c4b17c512c644784f90e5a0b24902839e81933cec09984b123aa00f43b3875f01921da495a88fe8963223c79d813317fe0b243b58ce11a4201cc8ae81650ad61312188cf3b0266223c3b5876922ee12c48ea872d0622181c5ff856b00e50c463b584b10e563cec099876922ee475444782bb1a4e00f475a8015289e3044188954b0a6e373c7358a1729fe43541b3869d0da22122258d5190e390c4615d803d289e450c6e787691e7645dc94184b102ca4fd41888d769a433384449944f09ee181c0ae813b00c2303403942c9858e0b22617c47724b927160d685d10ced26e600a87b9196922e62e18d7a8b1b0d54a3e40f58ba623b44e280f5014a2c9c45c8af7167a163458c8df7208116362c689b8938b163458488b915ee16bc58c89b991f60b2c54d88e1185d163647088fb16a2114c36c80f5143626e43f380f511722c240528b27169e286c30686d915c616344dc8d8b16a2306c58c8839185e2a6c229862b138a37446098acc938b206c2b294a5138a12ac2d180e1002a58947a181dd0e352716a528369138a34826c5cb5108a65542690c81b1a4208bc0dc823905ee43141794d219b461c6a4e2c07d00f6159ca5285651036205c05294eb037a482c6dc9421116645cca649494937303d459e88b9014a2c9c5a8858d18362c646178a9b01c637144dc862b1f7e27142d18e7d294a121c50384ab0a7206f46878739168926e607a8b3d014a26e45a8458d985e2a6c5a88453161203d40528b270ab622e457b8b3d07de4d8c60a80cd01c62c64247862d0b1930be5718b5101ea02945938d8b1611286e5a7887124a200f459349c991224d7245cc8fb11c229fc07a8b3d185e2ad40f88ae3139257c4a608b5126c622e438990cf1536549423d8b09014a1a8c8478b26917330bcaf8889724a22d4453f80f5167a2ad457189c91666286ca4a88911aba2a6c15d8369014a2c9c9e18d2107420bd417995a1017e24f445c807928ed357619b82a91ab930beaf89197185e2a6c47080f5014a2c9c5998ae3076e03d459e889716a208549e14c2f81ea57c444b89c917962c641b180a5164e53044708b510c5a4e225e5c2c106c620ec2ea80e32352460c6bd9392939303d44e480a5164d2726af88acd15c6304c1f4c60d161103d6af888e116a221b447d8bcb163203d458485af15ee0fa4166870d08a6283c9b18f1d0b0a22d21f4cbd5153503d66178a9b17aa0da42e98f052ba22ccc4768b4f11f62bdc4708bcb16322c249eb84711a5615ec30680af164e047c08d89c90352068c1f480f5001e0afc6104e3d87c23c1a617c8fb185d362e8958b4e985f2c2457182cd11c22d4422988ed169e44ac59389c92b8125e688b80af12f12f2e6178d8b11c22f2a6c5c70d1cd12f2e4768bcb05961c149288b4f0b9a29fc617883716a2200455a8b0911f62b8c94083371b1618345938035213a2b326c5cb4f166638f483d88911b1538f68f78b329797200455a85cd15360aa471e836b1a8e2ccc53f8f05066207445e591169c7b200455a8a9b05522d4461785cd106e2b8c940832f11da49446024dcb8026129492c4c2f900230bc1b4836b156a23842b18b270d5a114c5a8928110ee38f462fc70d20cd30be53f94a50ac6159c40b8801106e2f0462f80e10b3a372c36b8f411d86238447d845303d22ad4571833724164a046178acc9d871ab471e4dcb956a)) (q (ReplayFast.packedGroup 6 0x7362c894a501c64b244f980eb0aca159c40d8817108e298c5858a9d039a2b3c05c931115ca23745a98f8106922a020e6c03d05fa108477681cc93e7211c4f98cd09e67527421882832c493c7654b8b3f160a066452e4f0796f252ac3758a7e9dc701543b3875f169e2d4c5a086e31dc63bee5738efb295532ae9298cab16ad3c0e0ee94a49df70d445414ee38ece01545a98ee3168223a43af8767161a2d3c3718f490ebe1d9c5868b4f0dc655fc3b380390ebe3beca558ab9067e2a0a77dc84701c6328c96d94c29dc71d9c02a8b530ebe5182735cb0d10e22c02655cab91f0e3224573408f8592373a02accab0ece238402a876b1e761da43af873b1cd62d3c5a08a831f0e320c373889125b20d84205924b256a055c04784569cd7362c00580550e7639aca6b8a929cd7362c6558e6b1dc6002c39d8e291df60d849008ada9df720eca6e4ee3995639ac8cb8d8b1076238402a87690ebe1cec5848b052c5a29cc3c588910dce34cc56b83612496307c6b191569cd7362c3af873b2b5239ac5848b0514e61e2c6998fe89d8703d45304e6b8e761d7c0058d8b2b5248045938a7716461e2c6998e6991f62b6a6c5c76700162384929873b1b162d5a72ecc311645362e59691a7161d32ae47d8caa9a4350645e78d211486362c5508a8515763edc5744d8ba832290c9298d8b1c423f843c58c111bcd388692988b29b173b844594cab8ebe23843b3805500161cec5e78cab1a4334842fbc5f716ad34869298d211b1652826fbd111150d362e86090990f160fe402b8a6a9a432a8466ecb2d277e2ba2655c75f0ece01544709419179e002c929873b148632aca738a8515762ba4aca84cc979f2d3c07a8a9b14c22ad45718cd91611258e72c845d1f051c5e05780cd023503c65e780f08b134ddc4b187170b1233740678a528fcf3c0c5288a6f067a2a920e0c1dd1e5e2eaca0a820a818307740e1405591c23cec3b481c1057645dca9287e706ba32f417a80c100a91f9e47d81c105761da4a92803f22ee2244005876b1e761d9c3af873b142e569c5de8d2107de39746c382370f8e04ac00a8f390d421a746c58bdb21821f9c6d1c62d15560fe456c4da190ca19da3f3d41924a61f9a6c5c5cf23793486a0c9253135a32ac5a18abb15d22a145338b1f019e07c47818304995730c45a08b0519034b4c66f49ad935a2d4250bc2bb112208e40ee8e79282a51da0e0ca170ece002c929875f0e76362c15c88fb19561b646df94fb11323044640860d038132ae65595ff10d25374a7d85d31a41362e50b876700163cec3af873b195632f447d8cab2bfe362c5a78b57163a2d044a98b2a9b1732aca6e88690ba657fc690805501820bd41d0941e9af755945334d21ab52494c6df91751132183464092d29957494c1b3835d1b7e53ec44c8c11038218345938a770dce32020e0d419038132065938a7721be2b6a608d2d31609285e00587670ebe1cec47d8a1696db2ae48ee8b1c942f20ec40f92531e4e36fca7d8a17107226b250bc973200a2b224d6d4f9164d25ce3c58f2287b7223c4b984f907b61294808910118ed25ce447884318c23c4caf3456b911e211480f901700e50c465ab94c3105a2ae20f7cb57298620ac58e40ad9f8e223c80a400b80121d9c3af80c90ed61da439d81ef00162d3c5a68acd28ea29fc1a8833f06aa2b8c55a92c514c1002e0568009007a002ca23876701920afc1888b5313f22d545678b0b167e2c6ca2890770ad50c460f780ad001200f400594470ece032479d876b0ed20c445828b150b624bc49d44311807a0afc2ec86e3062200f438ecb0f0a7f24b458f43118dc650c437194550e7622643c586e31b6a416c6d983110a0a1f52188c78b0dc6051c1888cab20f224b47f9431195fe2b645488b712a4e3e2453a82b9284907be056800900161d7c29f831103de4b0458d43119dc62c2a0f7c75f0ece00f40648009001602b4188802d0a7e511c15f899516a62d545678b3f0f1607bc458856b947a26cc01e8b550c6a18cc48f8c2c83df07bc540453f96120acc5a64311801200f400587670ebe032415f876b0ed21cec1888b4f169a2cf4566889b238a50e429f8ae2815b1dac7e3888f1e76158c9b58639015a180427c8131826201ca29fcb09007a2d44a3e8995189e16b48708b19275e3e2431c88d086230c440058009167e0dc66428a7a862300241888b7916150c4600480c9062200f4004847f0ece00f406482bf0012002ca23878b1166002401e800b288e1cec3b380c9057e14fc79d8371111e2de42b545e79cf6578c17a456b947a26cc4fc81471b76416c6d98f6b153a4eec7f28b1a8a7f2de45a9437186220dc423fcb7916a90dc65bc9059156d0c465bc8ace857f51247878ad083832b045848b0f29222c14a248c30815b0024005806d0ed63f1c064888f007a3cec3b487670ebe1cec2b1936b0c724e0439686010f8e056c0ab88ff03820afc40a847f06e20774188853f0cee170c05643718386523483692df06e111fe47f8f890b8e19dc29f8311a88e0c4215fc5630c721804009803d288e3c4c15f8c670b8e19dc29f8311a96e51748f3831121a62b4a188c31114da2b243c592c28623025c5438a692a7e2a5a15fc5a50b56170c25541c18586211c63040ada88e4c1c710945c80171d7c01e80090192223c05681c109ee) (q (ReplayFast.packedGroup 6 0x2b040528ac510fa23ec6888c0710621c4c564837d0b9e238456988290f163bd49768f22906302945628ac1106221f630690c4906302945628ac110620e8410a90c4906320c477a82b906ba23dc566883b11f62af455f80a5158a301c5648d0b038a077453691831a9a293c47080e310fa2b4a77ac37d11f62af454488ed19b62b4271ac8e115a520c647d88f7159a0df44188ac89a9756b4352497395462af479390ce90632384551883112e62b4a688c8f71599301e47090568d674064a8943039062202c359830290fb254c561476d8b7e51f21bec76106fa166e2cd92d08ec32b4415f803d1df10df61be88db15a50df647a876110d63d5430e88ed159e22b41be8a890eda2b1c3108ef48edb3d5430e886b0ec223d44768acf115a0df4544884f09e24dac5618e3515810df65608abd1eaa0b341a38e31132a0df443e476191ea1d844768ace8ec32af478688db15a63d543b38ac70ec22b343b68b9f180e2b046888a89000630ec86f4d11868e26546a58d1115853c363b38ac711da2b3c55190d30ec22dd45664e35925a301e37788f1159921f643c8f551e1a1874435884f151223b45678ac1115e21f447a88f1157a2b341a38c0716ea2b1a603c61d1dea301c71a863921cb16c456150df949e0d4c5ba50d3867623d455e45298a5209ac48f47538de21d4c0e78d569e7b16ec03b44df8b9200fc386849f1e7a137a862c8ed15a1429e37b93a4a1331914070933aa03f11bc38a8913119e44745ef4e438dde24b248acc01122a382e1fe8e4298031e4c1fd88b28b3700f443e415f969a057c5aa888116a622245a3873f007a21ac2cd47d1902e11dca02459ba62a22620afcb4d044a22bc36c901f169a2a0437386ff167e2be42cd815f11062d1c3c492bd15f22d344418b470f1222bc705901f0fa2572a451c817093e170ca3947d1a6b631341ac8cb71cf6578c23b88a31189057e36c88af169a2a043738b3f0dfe2be42cd901f102220645a9815f111e2ca498a87d1156e300458d8c1315ca0d6473d8b8d0f0a1b34906849d093232d499a90308fa32d4c68487d119bd3e8e0ef847b1f11057e36c88af169a2a043738b3f0dfe2be42cd901f06ee20445a3889526e61e2495e901f169a2d1c3c488af1c1636d4572881102be46ac601415f90320d6492781df115e20440af8fc72b2e3e8c24e8015266a4ce27d1d59710221b3473794430a5e17fc4e2915682bf0d64408849f02be1b4a705c811102e5114a5d849f18723f243698d15050200fc6008fa31cde16ac29784dd01d13006408849f0da630e41408d151032205c4dc872701d6382c35286a30b560c941778477030e2e9a2cdd01f06ee204440b8a9d28ba5114a5d849f18721b4c68a82811f0611dc07485ab27ba3e8c60088830b360eb45a9506783164cca82dc03302522e9a80fcacf112622445a3888716a640565a6931519ad4046418943298bf20b462f50058e46518a7f9c8af2ae13fae17e8fea998b202c85345cdab5217322c4c5810b110cbe1978cc49faf00f49564fd1807a4fb27dbd4a5267901de4258076899b0d0c2664f81802643ca7b5c187290d3d3e01e941c9e8316ec9d24f35905643a2776c56322d11fc613b87f09b3f15949394b85826a2e1264ecd9f0591030615e80c098770ae4af24b978aca2e5a5c6c82b1351014e01e8052806b00f401a48c7a94a231a471c03d24bd0b161608c9c828b0ae48d4412f8f6e4902063c2c3018d01ce0978072825304a40394135826a01ca074c0e900e502f605e8072817f02fc039413b827601ca04fc09f00e502ae05580728143028403940c7858a01ca053c0a700e5024e049807280230044063413f802204fa0a1c0110289003e00781428fdb003c09f45f9801e0512076c00f01d903be00780ee8b9b29ec52e8af3167a30ec56f4317969e3bb454141cd8c860ae442385cd0fda0c940758015239e4b1c9718b8d11ca159c18b81cd108e37744408f4111c622242fc926891c700f447093148bf317e44718b4c8bf356a479a88e1168e23a42fc4f3591c22a02471c8e31e693d26538834f21c93d064708b52862f56a418b93a4971b17343f682b9108e0c942e1930e8fdb10a461b45cd80fa01ec2b392c9039a00f442385cd01d201cc2508ddd040e1684440888d25f22e342d68f6d0db2057c3f64f1d969e2a0c5738eed98762bea3f6d3a50fd936e653b860d14e52dbe5328a8326162bea45fd06f15b51fb65728acf16a60e9c2cd45cd8ace01ec96482b9039a211c98c91828b372ca4585821516a5159e15c81cd108e46a40718dc5082e10a4213842124da30dc45f85a513ba4c642e6820705723c4c0ee92451cf64adc44082f301861df4a108fd0839b211c40d8567294a15940e68327064a537ca75841708424f9445f859b1f8636e473d89dd11c21fb495b88d92841277624d85cb0b45166ea52881b108e0734193832527ca166c2b3856529d6529447289dc93e73ceca6447ed97ca11f495b87ed0d51277645c92b717c9166e6b18cd0839b07342c894a501c64b244f980eb0ace038c2cd8817108e2dbc46a92f924c627747768a97245e44da776c9dd069a3c1c78e49dd94ba29244ee8a6096df529420b8427264a2dbc5258a5d14a20d1c4728b7914c12dbe776819915160d4c4728b6f29553bb65478ad711ca0d1c5828b791611) (ReplayFast.packedGroup 6 0x2b7a792ca791b5e2b7277fcbe118423f0c05092ff22f93bd666682a09d532d0459e88971676304466b4e139c26292c19e8a86904738fc767807d00f207fc75488232a813b3e7bc8e3e8dab183436a4e35952a2a6c3a7914111f638d454e8a9b152a1d3c4579215151e48045498d111b7a2a3271aca9514d216b42e290a71539364e6a78051115e07bc6c9874f11f645026efcc2d0d2615ec05890ea9b2722bc7b38f8e9a9f22bc22995c09a0722bc5459615012d2b1e07b83691726377a3a2c897205e1d1444b8ac698a3029c050811a9597211c32291cc82df0ff40b746578caa195a563ca4f29c1219e52794aa8dbb16e436e4745912e40bc44b8745218a3c923a2cd4f10ce225c5658f4b06763bfc39d90bd0e8a489c62886d9158e154c76787850ff20a1c0a64c519a9e219c44b8acb1e960cec845940c8e8b353c5658867112e3d2c6c98d4f159642f4767878510ce21b401c8c2721a63bfc68187451c1631447ed8e35158d340e6a78acb217a3b3c3c28eff0f3a50b45638fdb1a063142764c5b510a52b2e44b90c51e4a2b2ca068a4f1d923bd2869c7590e962cc2750c82b1d4143164728efea0af21143674f0b908a4d1a654cd17108a3b5c0748ca89deb422c9674ca9908a1b441018fb695972b1c77f88f7112e4b3c44b8ca918a2293c5654e77a51630dc3684acb932a2b2a654ceff0e16211424f8d15195203ac73b4ca99dfe1c2c24f8d15294a170cab14b638c9e192c00a48df91be174c82f8efe91bf212c5b18ef50ba60d8c05288df112e3c9478591ff1d9618ac0a983ef19513bd6597889710523bd2817cec9259d3bd646f8f249d9323dc77f48df91be3bfa5b1c897259e3bfc5b188df1e492d8e44b92cf1dfe23e45b14e77a5163b5c0744e358b762b2a6e3c6450029353e47e8efe81bb1294253884301b91d163a28b310eb6573a3a2c74d0e8a268a681c5b11595022e31a808a98a32c5c3a28b1295972c1c3a28b02958f2bd43a28af0949f293c47e935e958b104c20a801495870ae46814aa3908e4cd40a24a4fa6be293c5418ae706a223dc9674a4fa81a2a8c5278adc954750343a28ae1149f0d444e9d2cf11ee4d7a4afc3c305762e6c1ac840b183e0c8c4c6839504f206f4aa9895e931b26340c187ec931b56f40c1813e92e72aa49008aac929b31443cf894c922b474c19148318b8e2dea3fec79f17f10f6e31883fd116901464768e35115e2b440288915154620c438683db0b9e4bb447d95d280a3245455183db1062238402885c50ffa1c1447d88ed25da574c56847fd957e23dc5668ac70de22b0423887fd23464312028c37d122a2a8c47b8acd07b620c447d88ed157a2b446c68ac70e0a283c52788e115a62b0c41593cf15822afc2d783db106223dc5668d8d158e308c4c68a1513a629b46e3834f1d9201444b988988ffb38d44058915154620c46a78ac70e0a3bd45078acb158a1ff456188ed0b8a23ec5cb8ad125da42dca9b8be51cee2a22565cef51a9e2b1c4188705122a2a8c41b8eed1eaa2b2a3fec8311a9e2b1c3828ef5122a2a8c50788090ffa200c31688b10f0a3db424385b695972b2c47b8acd07b623b466b8ad09eab002c2b5841b0d493bd66a78ac7122a2a8c418870510060f6c2e788ed25da23ec568902f1511353e40188f7159a0f6c4768d8d15a124568628d4f06fa23dc41889150e0a0f6ca294d4f922a20c43828ac711ee2b341ed88ef15a21d846c6491591f60bf441888ed15a21d8448a88e115a63c9c4168d4f1dea3c36b09900a9deb23b477a8abd15a21d8447b8d4f11c220c4569882d05fa3c9c5278339159a2afc5368dc71d91353e47b8acd07b63634563491591c22b0477a8a4f158616cc6a782fd11da1d8455e833915a63c9c48a4ef5906220dc77a8a8906d2174c4344ef5a18a23ec44b8761059a0f6ca9b889c9d9300ec41b8d3b03d2584c6e64df587ee064c21f4bf386ba0ae441b820117e50f6e1ed8ac097e70c8c5f98189831203ba43ec1b703c10f6e418837d10fa0f6c3868bd50b9e23b497688e1149e23ec5688aa30fce3c9c569860d158a34445618d4f0b662456551882d106220dc791878501f10f6e47d883110fa23dc56689150b8a37d45638705260e23844768b9725da52945698ad117ca2a8c793860d03be20b456283db22462b2a6fac83110fa24542e28a6d157e23dc566883708e223b4568860d158a158c31c955b094a57a4630903b1595301eaf48be0922b2afc55e883110fa23dc566883714da371c14989150e0a5744527803b069e353410f81c503d22f9476486a692e71d5c467491595862af447b8acd06fa263450a89d3158e23b44708ad115a6185c30a8c231056442c48a487d86fa20c4544887d0e121c145668ac711f62af45ca90c490fb2a244188837180e21f456185c511c223b45cb819515a62b443068ac50c7230cc4bd80cd11f62af44b98aa31e4e20b467b4973906220dc07480eb040228bc3678dc70f0a4ccc6fa487d95120df4418883711da2b443068ac5007a2b4c41588fb1dea283c793887d12e53bd64768abd1dea2b42603cc0711f62af2603c8310b9e23b4568860d158a3444561837d180e283c77aca4f1512426c6c28467038a1a9c8f94d11893e158c31c955a980f1834562803d15a610dc5448831106e2a8c793882d219e21f60f491549063)))) (q (q (ReplayFast.packedGroup 6 0x334e386949520821c34a4a8cd311c22d2a669c70d292a1e1c72d4c9596a2458458741c191f60702010c03d16a22e045a1870d11da0082637cf8716812d665ac94aa98c32ad455993f91afe2ac2608c5c50aca20e463885a70c8a528a5e4c7051b952e6638286a2958f2fbc0284a878d460f5c79d400590723184af490dd09f212940028544948f578c5d34533948e349c30086050a660052523c1391791290e2598f3c94570fec3ce88b282e70f6c48f911d02e527ce6768bab23f604e4a0849a1888a48443fc4993857231ba4c1c05f0eee2eca46fc88d073d2326449839e9013210c7e285cb01c2510caad47b5806a202454e403586da2a1c5459595119220dc46f8983152205f44708aa11bee1ed44c98a9311ee3f7c01a8c61054e2a84aca85c51809264e545836d11922a1caca898311c22a844c988f71535264e43b8a91151e17146a38a9511da193454f498394962a1c54580cf106623845508df718362a4c5c58cad00a1237e41b870d2a59232647088f715423f843da485fa52a21a2404ca4b1516240c54747b5915e37dc543882d116600d643b8879152600d40284623915e188a38dc3b71d360edc5838663842a2c92330c8971d52379c6dc86610c1a2c9c7ed8b248cc32c247ed8b068427336c55041c189062d42046c2130596171447688fb01ea2384331868d2ba2217c7828661011a01440e094191b7e53ec791878b1f7229ec6d78ab083830da40718c151b8a52749fb408daba20b2c36c88ed01ea23840e080e3182a36041f7808d16ae2d045cc8b48811b1c6ca4a9551105229ec56f808d16751c6e5748a852b4a2d0a0e0d419038210d44b041c1857620e46e794a503ba08e40e08f4313e61f3221ad4192a560e3638d8aa514d62ac4559843507191c6eaa894a107f2532c930466384260b2c36c88ed11f62384331871b1012040c3da90ba9013200416585c511c220243dd87b90d823f3400a47b58e36200410985c511da23843318b8b24a60aec47d80f50f6a1d3c46f953d11222024748907b0f760e8446494a491bf1d3c4708b8b21c636e445f860d08862c9440487851ca52026448907b294a08e45158baa8f6b2e2c15d836911c22c0c590860d1132085439d88df074222448ac82f3134251da331c6630e37084c38d82ca8cc7014447688fb01ea2384331848389062d5a331c21305963c1440085c5107223b402886d906d223ec07a866315ba2b545378aa515ce2b5c3a7847113061a4c7ff88090f69260e56b84711aae1a4c1078809060e1ed60668c33023622fc6a4466390023c14476805101ea198c3da8aaf23662ae23dac3370f6a29e2331c80100a223b407a85c510722384331940f166e3d4455746638cc60a4c3dad1b31505198e793843b074e462408182b118fe3ffc0f480cd1db2325408e86630346168c3609624842723b447d82128cc323842cac0a524a5120e57491b31671084e52184830e36200407a88e10426014415f8311132616545748b391542260c54245958b3e38d2109c8e11486120c38d8801032a171478286d901ea20e4608821310da198464a80e113262b1c56e8a6f15161d3c0e88331148e403c448961926660e8474284a50b2a51b47f186390cc61ed49a6811f072a05644c64ac790da2b1c9af8e291a5a2a52563c5c52c3243442ca4993955e2a945ca8a868cc323842e281950906290c38d88011822084c43680f519a62abc552874f158d084e47085c5032a120c521871b1002304407a883915d22ce455083b7172a264c43592532c3218e461982130cc24d42669c8e10b8a06542418a430e36200460880f510da34849af8cd3148e38a4696cd2d14d1291e5378a471515348640085c510722244b0c8e85094a556c31586390c8a51fc8ac873b18fa42e456d4c1196ae2b9c55c81032c321294aad862b0c72494c63e4a43890606542e2883911c223ec4768869141e30445218b572aae329c0814a4391c217140ca848311f620e44768869141e03d46088a4319a634845748aa127160edc65389929a4332e425a8d2115162a5c5348ca71a5b110c54c4d21948638a450f8a6f194e07446968ae099a72ce454a8add1c522cda521d35f194e506490a8ea714861d3ca768add14f254145974ca791222e5caa44c1181ea03dc028831122821d3c59c8ca7152a167e41680968907304441c85c510d203d45078d21172e0654a3984a71dea3e4447688fb1e0a238472c8be513ce076c0db81bb054a373440e90250906457c6698895205e198c2cf81171a1a389c0b18394a05f171441c85a502163682812cbe5037620740ed865b197e16948dc86a316e6334cae64f918b8a20e431c8c33021636847e38cbf1141348647688fb11c240bc0528d210e7642bc4489024982320e42e28f05032a03d447688fb10c6325406680e311c21c14a0c8a430d1a065441c80a51a42494c4f590af1b9e0a9c6088f911541304647080a524a6304466e4f9195162a5c7128a8698232384052925318222a9455693b91551304647080a524a650646088f9114de07c4adb4c1199b636e4a828c10a15f50644b0952b247210d439f8a7d1676541457049eba83201444f58dbe992b32542d2502f80a2506415f8dbf012e188e54b8623150d3f6e39f838c9f1f02ac40e4b7385062dca7bcca7521e22c627b3ca49215e29d27a5cb05263e) (ReplayFast.packedGroup 6 0x1a9443182f30d52004c81f94c722f650821fbc7cf1696070459c868910160fdc5c5888f2a260294991841b180d0fde59687cf1696070459c88ed0d1223ec5748b5704262c3c343882f0e0a215c43183f70b2a52946e8885ba63e01422cacae90b2a2f6a1fbcb4311f61f3c1098afd011a0fdc58f94b327220ae42478d66905f202c47d87cf03822ce41098afd150a4bb435281c51af60234ae883f690171f3c5a581c11b162ce2344c7cf1696070459c8d8b11f62ba45428aa106860a4c0e08b3911da2d5c344880b105e216c9e291f090b7070459c88ed150a23ec574829315420d0c344880b105e2d5c6f58cda905f2d5c47d8ae915420edc15f882f2a264efc596482f8d3e10ec5078f2690171f3c10981c116721a240468b1f169623b45ab88fb15d22a84542834315fa1bfc7c18b9917661aa442b8b432722097412881c5091e2b1c02d8b43150a22447e887331a6e1e146f88aba8d13299c4768b5711f62ba455083b70d122c3c5c586b9842a2cb2344c8ed16ae23ec5748aa1150a0d0c9be80508cdb38fc550866d17ad165641d8a67150a2bf45878b57014a494c596860d19b62a841ae95ad1b850fde57e8b1f1686123c55d8a850dfe29144dd8a0115d21ae4405833703e2331470b83f707ea248c3c6882e83830704669448386ba0ae45f98efe83831f3c346889709060704028448389062c3c5c5864d1659120e44b8dee8427120c476859509062d0c10988f711da23ec3448aa1150a2ce45ab8ae916a22d2c79e82bb11221d3c37086790b9e3fb434981c508ce226c1d082f310b6218c1b49167018a428a79ec74f238a0142754c1850fd933765d891d48d132a145a88b3923762d5a109c71309062d0c2e78a8511da23ec47b8b5715d22d445a582930dce362c35280a5161e07149298b2d0c1a1a2438992ed0425120e66e84829bdf37ac787448391ee2d4459c88ed16ae1d3c47d848300a22e2c596925316ae2c3c3068ba299bb2a1447b8b5111f62ba41498b4b0b9e1c3441b88ed16ae351c1968cdd15424bb455d8def0ed23d44028917711220aec50b8e5b0e56111487c4def961e2aec41b894714ce1c3435281dd24b2121c24f8b1f1c963f3c067921c99bb23ec57488ed16ae0edc66e91971bde299a66ec5cf11da2d5c47d8ae91a8e0cb454288f716a20a4c55d8cdd1ea2014266ec8ed16ae23ec5c5925319b93a8639987370a6a13ea742cf430f99397636981bd24b5396e1cb919928ee09fc3674e27872e107c20e80149bd72e2c92944359696396c7138e851cb6389c5a58a35232e175438988fb086a2ab455280a51716351c6f580511c9636d221acb4b105a03d472d8e27146a465c2ea871311ae10d45ea8d471bd639747508b8b1d4701446da8d029d431cfc56d92a329cd10d646b8434964b2c949518ada9d0b12cca808b2b105a02945c58bd52985396e47d8e5b1695397655992611f79396e51a919715522c1c56b882d2b15389e5a580f51c4e4c4c5a58e27146a465c2599501105a23ec2fb8de29c4f28d48cb8b49156623ec4168f629bf72ab48608fbc9bd720dc24f8d651cde04342fa89dc9bbf0fe47de4dcba18239725a5cb0f19a62d2c5a8873f112e235c44c860d165a2e2c47d95aa9b7f01f4a374a3591f623841488d81112e2d2c51a8b0f19ae56ac30691f09b030a444708cd391da2d5a62ccb1d1b1a2c4a5ebc6a7036e3e0a5e6c5c51a8d2e06a5286cd0d9e129c7514a35a0820a4614880212be119b6233909a804323ec4e082911d8622bc0108fdf1f6a391c1db8acd171608545c04021915e0a4422980f5292a20dc010878511ae28d43368dcd03d223ec7da9363179a2e2c4d695ff20163f5498382eb21aa5294222827f072a22d4633862b1f952f367618ab5067222bc9b1845318b119b61488ec3146a2ad43368b19019e27042d98bcd171645445c04bcd81ea22bc47d90928cdb22bc26889c1052203d4a4a84df0cda11c45a2867b112e4d7c5eb4a35852228d444b935f168a22bc268867b00424bb44e085cf17992f5e65c8692979b19b465c8cd4946b008444b829101ea52543c28f6d146a116464d86a3275a45f45eb8992946b0a44457802106ba23ecaff93d716324bb42e794950f0a3db424385ad08a612a451a8dfb182928d645783ef293a2e2c60d8b808523525441b8021146a21a43c488ed16920a4451a8bcd14fa0dac1b18fb524c213325e6d495106e22bc01090491fbd28d62e982918f1229f401094950f12334c47d8fb5115e2f3451a89f10f221e4c35688d7069e0a4417e92ed0b9e17143368b170dfe00ec696829300d6250c0fd42918f1223ec7da8ab30f261e444768b49115e2f344e09261069e0a4c6fa90230522573c3aa861519bd334e4e08789115e2f344768b491fbe334c3068b25171601447ec938321fd334e457878911da2d2447d93a2992b121c7504b81964e1e24592402191da2e043828c95004236043c48cd315ee2e0464a803d0e0a13449af86d90cf633544e04d8197021c1464a935f16922e2c02888fb295d35fe2de84710ab2377a64acb810e0a32545a488e1164a2d2c5a28b31291e270264ac8e117021c149af8cd30db2134464a878915ee3c5c2388b08992b2e043828cd315fa32542684d4982e6244a696c82b1c152e0669694951cb623845c04d2da92a4102690c88d1bd5)) (q (ReplayFast.packedGroup 6 0x23ec50f80a5037e20a43c584b5164218342f58c891d4d17ae50f8c1300a20d744638bcb18d23b5451f45d58b9e234441c80f3038223ec5a0955706ba231c2ea8051179600fc6e18c69127a28fc9c981030a92126c6e880c509b6532428d91768bab0d7459b883906ee375408184870b42168c07180eb18d23ccc51f45c98cd2054c9a2862d096a2caa266c4b50e9e3202147cac5266106fe9298b8b057d03ce47d800991da1c4c0e081bf007e002485b80f3107217246b1836d0e4e0a3c9a08055014a133441786a5102e22440e289e70baa01446b5878517de2a2c8d28a96899b1c4c02a885719050a3e47680f3001206fc2e4803f0e26070446b829110b2029426685eb136e27f45208a8316562d3c5868ae714ca2d24a4c8b410ab602e4373828f0cc21e64307860b1a9119862be8d1b22e117ae2f5866115c517ae2f58b2526261c6c56b45eb8e362b82266ca9f151e2a4c91c920081e706fc00488ed038203cc14884cd171617ac430866315362a445498f35153121865958b4f163a3cd45a4466390c2198c6c48b268cc7198c45f8ce515ad198e3318b071e6a2c02331c3b72546198a430caff15b237fc58845eb90564d9cb0a8b1d1522453458b44cd83820a4402881ef1a9e340c6da882b15224a8c58b40f381e620ec00481bf11da1c4c26680a51716223c0058f5507ca544c462909f2646279c0ed901908f6395c03085fb0bd61eec0b4819f1371133600488ed0382218402881ef1a9e340c1f984cd2a52025c98f8a92899b20ac54884cd14e92186476925301e620ec0df80090e2607044e482c1112215b44178f830e76015479d846708ee01cc05382c51372107c1cf83990e560e840b08f6d031e121c31588611056226c58e4861928e21845258a910b663dda4a3c89b1619218644d8b1d21362992079c009037e1c4c0e0803506da392c04b8051171603cc448882f00aa20dca6e482f8d4a20bc35140f391da494c00481bf06da070414885cf1a8e2182004c1bf007e1c4c0e0852b00120a4407980a5171621640288e4b1c9d03ce0e080090522235c38988ed0a5606fc01f80f310b22186a0c8961071a4d8c459485990721c4c6b240f38e2614ac72581c100120a4446b80f30d7322cc21acda321810e6e9b189ac81e700240e087130a56235c79040098e2623b429584350cda20dc0e086b9057e03cc0ee86a5183a1cec79d8009137253fc0cf839b1eda1e147f5897315710e6e38981dd0d4e004c028883729ba127c3248e4b1b4218ac78d40f38e2623b429586b91e4e0afc02881bf007e173c3938435106e537433681c10d0e496424c849f093a491c725839b10b20be407981df00c204a400a87bb088a35ac39d8d0110c22cac55c8bf115cd218666f91c5117d216617795e31e761a92079c03f0e4e19b442c8817174e03cc03c82052bf648d21cdcbbd1c960704175839b0d4e1a943248f3b02c236843158a3316da519c58685b31639216617c81df2032018498e866b0cea05a235cc713037e00fc2e7872711da14ac21a883703822e2c448907b22ee285c92c95a7093202ac35c47278a9a11ec27146b99c96494c448866d22ee349c1cc820507de374c91a46519d7a2bfa295c5cf25d910d647680550e261a9435181df03ba10d423d806108ee35dc295889122ee01cc6c3452b837e23b402a87130d4a1a8c0ef81dd086a11ec01f86510e4e1cd46b5852b0d711c9e29c852f0d73173c2704435814a494c0e089a50622224421a86510e6a1e141408283147e1ae2328c051014a494c0e08fd3249228fca0c94fb1e4e1c9c328885c8e4f2a947708fbc8ca3494c1d386511b72304a328d419052627ec9d88f588bab172432885a0886b1f34ac24311abb61cc20dfc8ed0e2610d40df8bd5128e015405288110d4a1a8c23d84772a4a3a8480c897f00fa26920dfc8ed086a1c4c42c8837037e15242fa896f093a1ee429e41bf90b2465c47688611c9620dc21a80f50e2607040df84990baa37345eb8727011e0c42393ce4b0382205c393831180a20c4404b8d032a1e435a393cb8b2bbe269489982048bab2164389919711da10d443081bf093220dc2ea87850f7600540d189eb17161c9c04749eb9c963a8c0e047278ada02847c180d9098e045a0dfc83724b21b4c7b69541037e551439393ff2879218621a8713107240cc24f90990f72348a42cc8ed086a465c3898055014a27ac42bc6a50d462244417c9e708f611dc750480b96122c1c7b48d288fc7483c3b389e70d46555439b46b9a8323c8a344c883241e1d9c80c86a3134a11ec23b807d12fe3a82343c0a5111e4c8c5f0466d857234e4af44595853e017c6b5441b982601421fbd3971765084e02882bf19cd07060e088f716a1070610987cf1696070459c88ed16ae23ec1fb85ad10b217142e988650cba199c4308fcf161e299c2ca841b10164b243518467298e15dc3068b2d111e4c8c2fe441b8cda2c7a1fbc7cf1696070459c8d8b08360fdc00988fb0f9e2d2c0e08b3911da084c343889117160b1c11c917b0e663a84a6385351dca2e6474687cc8d0f106c1fb80130f9e2d2c0e08b3904261a1c41b870517321a9465f94c708fa279c0db90190e6a333471f87e90f761f8a343c41b11da2c3c5ab88fb15d22a841db80a50d71106e1fb88fb0f9e2d2c0e08b3911da084c40581dd057a) (q (ReplayFast.packedGroup 6 0x83442881c116aa2a1447e8b510dfa1b1455095e9111e3b4c0ce87bb002a18fc12a834d015a1c9c30081d9030606140e186c903822d545a886fd0d8a2a846018d6d15750d360e08b550dfa0d3212ac8fd034a3b4c0ce87bb002a18fc1208b51041a223c397897f0bfa544c12a8b38833b069476981c116aa2a1447e8b510dfa1b14550820d10a2223c3988e5709e224e429f819d10261ac4413c727104e08ac23f4727ab2218fc30046b19f5e02b495f419d911e1cc42788e571da62144af4881d264617cc7d792bf037206f4030819d2a263bdc36b9303099244ba29fc1c116aa2a1447e8b510dfa1b1455081a5111e1cc427889391cae083442895e9095e2ce449e8d6f05e512be447873109e224e472b88510d4a05c40dc847f80c2578c09884ae833b018449c812d033a05a2207c2b92319083647e8105167207045aa8b5116ea3b7c2d68b0f11c616c420741a5841a1cec5da81a4881f16fc58f8a6720061e020d2c8fd00162ce444781c116aa2d4437781a504aa180431c8b1f038211fc5aa425583820e445aa41a583822d540058b3916a21bbc44b888f034a1e0c278936b0e390696120825503822d540058b3916a235bc12d83d524fa4f7c0d293d487231bbc1a6c5630e3909560e08b5500162ce45a886ef154252ac9f9834d14ce26c438e4241911e08340e08b5504821cec0058b3904aa206c16082bb0592520427c88990c1218140998d0716ea2d4212ac2410e76223c1068255046e1034741839684ab0904447825526460e4406d905119c213c43028fa102750e4612a932304821cec447820d112e103c41384f70a7e1ce41c083910a6618245d1453f89ee103c9918241111e1f8446986070d622f5409d42558482002c59c81c116aa08e412a8be30a7e209c3d491fb16a22d0c33c872708163bca393c24100162ce4447820d03822d5406d839726d60f0c5508b2f02a114fe20781391191095639484f728122eaa120c255058e2f1c8bd8241081e13dc4134255911e2ecc9918b6d1f8e0b2409d8b251fde14ca106c89710d63c3c9ba9253158e08345b682c90e4e45ec5928bb31f8d083644b8f0f26ea2b1c9298b89161e21ac40181c116aa002c6838b3916a21bbc10682550ac614fa12ac1c116aa002c59c8d0716a21bbc12a8e790816103455d882723f62f2a12ac2390e7645745d89381239e36649f4420d83822d5444b925326ea002c59c8f0f158e341c5a886ef24aa095495a820d11c64e9212ac89724aa07045aa925326ea002c59c8f0f158e341c5a886ef171221ac12a8bd905820aec9f94bd997aa1ac47d08237081a0e5a5eacb5103822d5402f8b9d1bae44fc2068abb104e1ee45e5cb4322122a125e2c23107390956164813b073a09545ec4ac7a4a621ac30f8133078e475492a8ac697670f147e84b898c7e103ca7a4b6d89f221449cb8fc68e4f13c495a806104821c9c76e8fd09697240c5334b2f961e07045aa8b1f1f9e00e440782cf13292c968bd8fd6958f181429984f905912a662e18d10942f171c68c4115822a04642e88f0493d700cc00a49ad81d22e9a4b9cb090e9e2c0a4b0cb030c1a2c824a3c9f913662e222fac5f52abd0cce1668e1314d60ccc52448d791c22912463c05f00b618a242cd4a51f91016615c8dc500b23fd223fc92d161d041601e81c1007a2c3c5aa847f020a265458f89b10eda299a42bc35b013911fe42b847f007a0704036447f90b200f442b8b43014a00f45a8810508fd216601e8859154254c47e34859807a215c0528b55007a215c5a18abb150a1bac6494857807a21645aa810510ae2c3c550819914ce2a148278afd0ba23444430c995163d216601e81c090af182401e8fc70c3a077c5ab95130e76002c9d58898905f456400a4105807a041455081c1150a0d2c5aa4105865a215c082882f05f5215e08281650c1200f4a89800b181e1df48c7482fa2ba544a3c0cabb067e2a12393c89302722f1238dc81b18d65292120c40d048213c482846b98d4622843c046638e0e01b22ead32302ce058c9e684f9174d137e42280e3065610bc10184df002914ae422933928820c9226fc5c7294a2b2a266c25d02c6018207cc8fb01e613343868bd50a56137c07c829187362e2c84940f9899a03cc5ea84df007e23ec386852b0cda20dc2e781c10baa1e1414886cf01f22e2c447868706522f8407881ff25ae26e41f385fb0be6138c33a818e81f307042ea8785099a03cc5ea84df11f61c342958837037e03e42fb8b1d18362caa07cc66301f22c4ca478b1081f31f9c07c862d234e1d3c74c40f9a1822ab452c8efd0b6603e2331cad715fe2c04330cbf11551175626680f317aa137c47d870d0a56392c0df81c10baa17ae35c88b08bab070472581bf0b932e2c79144cd91f606fc07981c1014a453c2e485d50bd622c441484cd293117ae8a78c6f0f1613322ead14f0382287c05281bf01ea2c9c5a7860d1826014415d85d50f0a0a4444885eb107203141e68ff306ba370c49e8bb08bd7453c0528b271d860704334839b0b6620ec1ae8ddd22a215b46be45d58382114c45845c981e6453c0e088fb143e02940df85c913ea26bc51c8a7f16662c9c5a78b3d0dc2278433c86310c5e18342009009123e414c48945c98c5603cc8a781c1014a173c2e488d10baa17ac266c4cd165d17ae079914f0382) (ReplayFast.packedGroup 6 0x413c50e45b5847628f40f28a0d0696321451c85b50e0228745108621833226545028a250c074264945900a8b6b08ec51e81e5141a0d2c6428a390e06021c0418c4f148a20f43d68f650d9d0c7e0f28a0d047628f418f8a3906960114033804700ca010c031901d1346074437b8fc08a7f23b4520447f9f5a11061db834324d507960f28a3d0477010411d82f791ee28e211dc04500ce011c032804300c6573c3e78a35010e02243ed90790e761cf436c86a514590796022804700c6019403380430476268c0f290a68477079478891cb249d07960f2833f06a20d545088a19140a067617b819d144a328c50e41e590960114033804700ca010c03181e5033a287411d8a410882322c4d1444187ba1c1c061935b189908ee0ce8a1d05ee28942d6804104762884688909914521834220900b2516321451c4441808a019c02380650086018cae7886f034908ee42583dc83cb212c04394ab0db21bf437b8701147228b450e83dd249e1a94a9a836506b61dc479c8a19142229047a88a14834b1d1444c4041808208ec47d8a3d034a21146b68a10834b06940f28041047623ec51e93a5147a11fc2d68a3d14420f742d88a25093e30e484c93dd2666168a11dc041095e01040d281e50dfa1bdc3808a39145a28743af866d2a6a43d40b88f89144a42b450240419432010451e8351190a28e4a558701143a43d45128217932a2882020c83714320694020832d069e21a42e98a04808307944708a45143206940208a4124d647041d083a707de0fe450a8a111122264c507809d1b0d07960208a41010e019c0328063008e010c0448045042e28e40f289a30e9e1bcc3ef41e583ca010452081a5088208ec1d086a50e76002c51488711135110610b8a39141a20dc29f423b842e28e4506823b088214fe18f8a3c8883085c51c81e5034a021c04484410d4a1e1439d87da8883085c51c81e5141a069404380890d4a1cec00593d90e7222244488a45142a025c41587df144a1bfc8198a1c847728340208a41034a021c042853f0d9e08ec220453f83ca0694762423b834a11140f281bd040a08ec44882311ee214fc3dc872b239e1aac09a812b2bed14fe366853f1e7601cc09584a3002914fe44886ab0e621164287813b248d08ee0de903d0475085e0f28a0d00ce01940318047008601147d489a3034a085c0f4853e842f07440438083042e0d0c1a58a1911f228f229fc959106e20f451e8a4503cf1bdcac141e5941a0694033806500c6011c021804513ce16d44d181e503ce06dc02f825f0a7e28e43d28d6b0da114fe0208a41034a021c044874f0de60c7c51e88370a7e1b3a2dac0411482283404380850b6a110650c83b706861102106c75f041a40a22dac9e7141a06942da8603205228e2301ca0d13ce16d40d2808701120c7c51e883717322f5c39d86cf0f0a1f6a2dac6a1034a083451c831f095f23ec51e431f86963212106c7a50e66395c39a88110a1e491c7cd4041841a28b40d2876700824d6cb048255a41e09543b386a31106406434494c684ab0c7c3104041834a083451688ed147a00e43b386a3241e220c50687e313ce176476987330e6e4a643d287bb0a1e010400a8a150c3a18fc64e8a3723090836106825511ea286212ac25514720d445ba425591d628f437b88f314320d44a554241941a0d2c83a41a58b6a0694106c8ed147906962da84af065a09540d2835106aa0cfc1a58a19140a284450683d9196e49e415c82f3173e38ac49e820d04821b0493a45b5948212bc022804700c601940338043034a268c2da8a3d06a20d5419f8a19140a2844301874f0d6323f451c460391d2291443686d9113228843068a29136224b451245b5808a011c031806500ce010c0d289a30db2021c04487090b6a28e2257c045008e018c0328067008606944d186d9010e02242578a3d0e1228e44768a410b6b1d3c3ef453f8f0a1f6227ac0eb266512be022804700c601940338043034a268c36c885316ea28e4385847f833a28721a6c4a50dae168483385a685ef16c451042558db220dc41e8845147a2914508833f189d069636c87050e0e28f450e81a5108a210c5088a25067e16d412a41a58e0e1c1451e86d9034a28341a58853143a067451e41a58e0a28f43838a1d0db206940ce8254834b1c1451e8355034a281212ac855147906960d28705147a0cb41a8833f1432284415c8cbd1c56090436182010406083400a82f705ea077c1e18939047613ac39a42418dae4ccc193420d8d86080410180bf002a13d4398873511223f4c4bf805f27a506962438707143a1c1451e86d9033a020c04484be833b16ec51040ad903a529423084a90a6227bc6ec406d834a0834428888f03822d5454288fd16a21bf43628aa1015a01b40ce87311cae13c427b82411f5e12bc96a8b58848324e44479323104d05460e28150833b02b447e8241034a08340e08b55150a2d4437e86c515423c540ce87cd04ee09f442895e91e9e13c449c825504c63d0c23f425583822d541208a8511fa2d4437e86c5154202b40d2820d1e2a06747a784f112721f3413b827d0506473c0368851069a095459c817108fd09560e280ad11fa07045aa8b5104aa2d0a1a6c93903822d5406092ef167201840d58d6f0901095633c8150833b2144af4888f09ee18ec2ff860327be4064a4640ad834a))))) (q (q (q (ReplayFast.packedGroup 6 0xac19f835506960d444e789c31396275c0718aa31b8a01f425382011f6d00ae36280298c3200bc4e7802b13b600a447088ed140200b44e582cb91ee03e2016c9e3106600b46d2402f8bb627b401589db0e1a23842e788ed14024bb44fe89cb11ee03cc71489f50e9e27a2015c02913c6277c4708a0110561722014c02b13d2176c4f68029005e238447b88ed11f6171450089f513fa275c4e386f305961c3404689db13be270c2de8fdc859721b401589e9005a00a45ca89cb05964bb47808d3a8057176c4f688370e0a1884015934106ba0d844ed8cd1138e275c43288f711da2b2c5cb947313ea27f46b08f31018e1bfc367832b0f0a4ccc699873f13e100ae4e78621065a00ac4e588e1140220b4813402b8d1218841b389d7065a00b401590128c43176c5e689ec8bb718844fc86ab0d6223a42ed8a008d631ac4355c9d70c4227e436086aa8d8b52ac4fc46c186a2271a2edc0390bb51ac647e89f48d5718844fc94ab0dd6271a347cbb104725162310c689138e188447b89f48c4320a4016802f0c411a264708a008c431e2c9ca45eb91c207022edc02d005e1b8caf045c98b0216bc8a545b58e0e210c24f8c390da6136435381b70a5e52945be453f955216c455544e7a8d22d4a25fd49d08620a0c99544af9df221fc595447fa98a2bb42dd8afe88831b643518b5a887308e41188135025613bc030414980f201ec7139476824304840a4431f87f254bc2fb42f7a48e3bba147d21b163909060418ab88477085c45f8b9512c1085e3b28cde833b17242f540878d4e11645f240839b1a2aba033c6151ec101962df80b90d1d018ea528047893e2022022d4a5036e1a92021c07300c101065048083147a018c032804500ce010c023804114621bac9d28083147a021c1aa8a0506a2286419f8a11069606745064087810e018c032804500ce010c02380411462020c51e86eb189d071e16092a0810f020c51e8087147229140318065008a019c0218047008228c437594ab06a2239c50c408990820ae48b64087948a021c4748a18810f020c51e806300ca01140338043008e0104518835116f1020e4708a4501062904020806300ca01140338043008e28c447585db1471020e0418a3900c6019402280670086011c0208a310dce021c04488e1148a1e2c3ee40858172071a041c5b5008211045068085144202945148215066e28441a78a05065a01041d08439074e342c50a80830842291460d8a2500b206dc6e2408588822834020926b23820e841d383ef142a020c50883f911ad020e15d8d0b132628fc60a81b7040e4cdcab3807d04f2389c1ca889302b204fa020c085147a14fc0418a1900820a3a042c0830082021451c81e58dfa50a2042c041141a020c50c81e511e2139c52040838d6223ec51e81e51909010604182b914220aec50a804500ce011c032804300c60104ae78217148223b451e8039010a286446e88f3148a582c51c408581060aec50a82b914220794043808507e210fa10bc04500ce011c032804300c60104ae780870112085c47b8a39146a1cfc3ed4217947a085c0f294aa842f020c36c87010cda28720f2c083042e283415c8a11066e28640f284ae842f020c0f28a3d06862864477847f148107961a5833f141a0ae45084083808a011c031806500ce010c10b89a3010628f437b8241042e020c51e8045008e018c03280670086268c37b94ab067e0d441aa8a11143228140ce93a481070114023806300ca019c0218217134607940e2808304763f02147c4411419020e0228067008e019402180630082573c10b89a3010e022404186d90e1228e451a873d0fb1020e022804700c601940338043042e268c041823b8de60bda041c1e5038a021c041821b03d20cb441b88690b5a085c04180890da61fa424384bf143a2f045028349067a0d3c5068a11051e286210bc041042e287411d8a3d063e28e451a86ff20f10c7e11d831e8b6b23e450c44e7876e49aa11dc217143a1c04a55823b148a20f40f2832d06960cfc1a88355141a284450c8a0503be07746218cef082e38ac7c48593002a139c23c84a318e6119211dc217143a1c040228067008e019402180630082573c11d8a390f1241e211dc217143a1c040f281c5047620447e0870303ca0cb41a5833f06a20d545068a11143228140ef81dd1c563e249458ccd0ee61b3422786a305ea116405f423b842e287438081e529560d2c19f8a0d142207744228ddd294a28944968a20842f079411d85b511ee28f431088451086284410b8a248c4308ec02081e50b6a23dc38386d31e6e1e1494587b1036e1eb452290d5008a019c02380650086018cae788750c42289451e8039238e18b45149323103a224c50a8db511fa2862310c0eb1f6d16d60e286210b6a28f2310ca390e0e1bf4310884514220cfc6424621810e020c36981e9043508ee24f8a25047628e451085b5147a1bf449645b591c203ca10bc33f042d08ee11d831f91ee28f211dc49f144a121c3838a210476290418f8a0d0696265218fc5b10072441c46c8a2923a2291211dc49f144a0794a9a84990c4228340ef81dd00c2578c4ca832d06a20bd41eb8a1883cb0114033804700ca010c03180412b9e0794506823b147a0c7c520892f0b6a28b2310c04500ce011c032804300c60104ae7892f145a0d2c6428a390c42) (ReplayFast.packedGroup 6 0x2f4243fc029008226fa013c0410052009a1e0c041078121ce0208029125121be0148041119d2196020802912d1214601480412239007601480410039212e02090a0906700a4482400180520002413c0291211202601489008fdf00a40208b868fc700a402089228fb70104014891e8fb300a4020890c8ee300a4020891880d700a4020806a809b010402647658082245a3b0c041120d1c9e02089128de751c402846c98f523aca25aca7b14f212d453f46c5906a070441d8839155640dc41b80a5155a23dc4a98ab48d831bb45c746b19b6a29ba355d4e315211a6e9558f8b14f11a262e893fc8cc71fbc1424189864e06241914621a0e22b3a30cd04b159d176eafe8dd089af210c76c9410899f45f4ab342e98786282a13bc8e9005f09dc2e585db093e426401782e91272153426785e50a3252a426c44cf893e133a174c2770bb6127c84c802f05d2133e42194a927b90ba624f90990b9634441b288fd035a2344aad933b05d2205ca5282f324f207643f6893d144e0e740e484d721864ccc26745db84ee00bc31085db0c3252aa174c5cb11a20ba230cc939035a172c1b286d9252639ec28284771142153c32f88d08bb706b413b85cb06ca198c36c92930bb61862331c02f2955188613b81ad005e0d942a694ab252611ec30cc5cb0db24a4c73d84d9092e1412257c4af0ec1179e3758b3c88eb57a423a45db9cf611dc28245a9931a169a2a7c5a900c1141605f93ef0231135e03e927f1ebd133e887845688eb02fc17a444f84e2478a1f4d06516310f66282854087ab0fa4593427791fa09da1c7ca750dfa2c621b3d48f162509de017825b84b629d46428b1884b72654a558a730dfa2c22112c27108ad020e4369296805f0d9c017833f11fa2ad437e822511d22aa40418aad04b606b42e88277127223d468882e91d4d09de2a6861b0ced020e13b802f067e2aa447e8ab511ea2ae44748abb10da18343168aab01060d9c017833f044a23d455c88e9157621b467482e98ba206b41b282f305ea077c0ee80bf1f12529423a84970a9a1194288867684ef00bc19f8aa911fa2ad437e82250ba223d455c88e9157600e413b838f05d22ab21c7c02f067e23f455a85d111ea2ae44748abb10da34449cd8ab085d32ad443682e886cf00bc19f88fd156a1bf411285d111ea2ae44748abb10da00e43158aa904ee18e455682e98c1a523c55782e9127247fc23d878b0b6a2ac2174c36505e60bd40ef81dd1f12529405f847b092e1194277926e84ef096c554422591fa089212dc92d155508960d682bb0d360d9c439802f067e08941b28039156a096c13b866d0e0e2abc3a788e915760ba43c28e93071e0a1c76a8456871f1f5c55a42e98cda1c1caf48499057a206440a83650dae081413c8e0504e61ccc22b8ab30742401213bcab1156a1744439803911d22aec3c593a50a7e30d4468425b8ba206b444b95e910360d9412d893907aa0b9c17484750a260f6408f88e908ca3a9c26786a684b71cec44b95e90576212c474825b07b23a9c2278aad04ee3f1c276805d071d113e43991a715510f66af4881b0cda1c1c3c184750a26501212dc365035a23a42e888972bd20af415d88151036096c22b83ef24fe38141ec847708b23a9c36b866d16e6135c08e43d995762ad444b803907b23b3455843d98932522ca0286d70e521dea1b3c02f067e23d455c42258db21bac3368ab0805f00bc535822514ee17441ec82bb14da369c315862d11a229d2112d5e90576212c47a88fd150629fc112827700ba186c276838e844b212c53c822506cd09de23b827686cf29cc01e8a850ba212d453d8d11125a29d213bc6630d46002c35c402f86ca29cc01785ad0b6229d40d688f515060d9c47e8a7f11d22a1413b8d110c7229ec33b84b50a9a29e449c94d884ef00bc2d681ad06ce23f447a8a8306ca29dc6dc887104ee19dc2a68939089e536453c444f9506535444c427794ee29cc47a8a831a2600e40178a7311ea2a0c0d688fd14fe16c453a88e9150a29dc31586450c820054227836508ae09dc138907d14d6423c7458da714d9113e4388c6486cf0d9c1ecc8e915090d9e1b2802f0b5a29cc2d88a7511fa29fc47a8a8306ce344430d8fc714f624e425a8a7903be0bca1b3c02f14e623d4541886d06ca16c453a88fd0c1229dc4638d131132535453c82f305ea3e240ee85190a22529497580be822319046e3402f805e4e9453c86ef11fa29fa017c02f06ca0bcc17a81dd03be02fc7c4953514fe4e945b886d914f6333426e8111185d00be017893907b22a0c1e18a6d10e60e84425847b1136227439d86091b72231433181ad0a9a17446a1867709b218e4a13402f87b22a0c49c83a1005e29f49d28a790db21bbc9498a7f0f4a153c3b1844e805f33fc53c402babd2179a014c9c713be00a44fc85db13da00ac36c87010dee1bf44ed89e913ea00bc1b389950c06278a1b3c02913f20d9c4eb89df1206270a1b3c02b0db200a44fc870113b61bdc4f486fd13ea00bc4ef83670eda270a1b3c5db13da00ac36c802913f21c044ed86f713d21bf44fa802d139600bc01c902706ce0b0cadd80c68b9355143694367908a38ac94592e6805b19b4016402f805227e419f835506960d444e789c31396275c15c802daa6a54c47c4402b93be00a44fc94db005227e42ed89ed1086)) (q (ReplayFast.packedGroup 6 0x1b94a4c808d14ca014c4a888fb15ce32ac1ae8dc3038a0c5a4a8ca11011a299457d8a8300762c342de8a9f069202e44a880531422171404688e102fa31bca4c81bf16ae30d42d24a15953202924e1c9c311f203ca508c8fb11c2270a506c48729a1282e13c9588941306dc1034a0588422eaa501ca03166d28065b5825a93fb223403c8425015127e62b2883f1a41116e22d86a2857b0af463549f58ee639c2359c00b111e1aca4f8c7451b6504f6447808f09f2243463b813c93d3056c4c646f5816602ec37a44a18942397a4f1cfe11719055e08b8157174d276e2c98326933f2c042458b29274a52ac49685bb067e2bbc5888ca31559122e470828d851a014447d88ed15b62cac1d389e2851b23dc2458a9311da2cac4eb828d16422c9c5ca8e6892130654602448b93b60a3459088ed1656275c0e08a77133e23ec56d89e9065a0da41ae8aad218220b4580848b018a2c4447b8b271a5a356c1dc83bb184e30044848d8c891707044f4835d11f643041968adb14ee0e846ad848a93db22441e696030fad27a614689db112223ec4ef83a111da278e1468b211656275c47b8e65164d277e15d82f505e624f4a678149013a05643f6813f017d276e734828d164223b48b18a7711ee2c9c51a8e5293af23b492949cf8f221fba4e6cde70381271e202905c9363117c4d845eba592569a146ce690bd60a34245c8f7164d0a3653b828d138e2c8c373848a851b10dc14680530f0a1e2c59187052ba21b3c5078a9303d22ab486089cb905a433a245c43711da22bc3e7828d24a6271c591848b1052465c1b18aef011a2c4424786bb03d2272c1f795032935272e47688af138e2c8c9298dec938f0a3447688af24a610dc3828a0f1bf50a3652c8a77086e22bc14689c315de00ec47b8b2716461e2c4769253105222cc1f78db500a20d3c24586e71a9a34ec0e281e92a06218c9868d32938723dc004448b964620a46e5428d94ee23dc593829314b20d3c4768b2b115e494c21b899f160203cc577803b0b7a04046dd848b155a43044168df5051a309c6008906891722bc476925311ee2c9c5808b2b0e0a29dc52c80f315de16f46dd803b069e04044cf89c30e7638a47488a9307724bb439385c516222ef44158e0b091630043ed49c3915e23dc593870514ee29640798d4b15dd26fe4f38eba9377029c04749b189420c422a2c5450591250615d90d883ef1f8c4a081f6935737cc35249a78e0608324d1c33d1c2d264e7e987350d86451a4b4ca8b1a9a2a324b0cf1d14c9254606680fc925f24bc3de883a83130b0c0c44947818e03a48c148cd9076232c466853c925f3c5421849298e7a2b72491d4650a3d247e03e87b32bd5246639d873726bd245e42190449227108488a8c3c921b1ee439c48f396262b6453a8443162d23be3c28b8c91d7031c1898ba68eeb016c3ba8257176d232670d93d29077109c724451b99424a2c90680148973146c35093d287b31b8c3ea86810f1620a425c83d88fab21d43c588290a4622c21ecc8750dc61e2c41d889907b21f5241dc6e3107621d43c5882912aa22c441487db02f6376a41dc8750f1620a413493da80eb28d403a4835858220d400a48399376269c3ca89aa870706140ad8383009d20de8bb8d26906b107c05445d5827201e44499073073202a42ea83ec8feb2d5459c9277168501d603a8b468d8b224c991813b0c0910d63a6874b0e4d0dfe7ad8a810fea2ada13dc015186e09ec0604305a7de1692122c1dd1ccd087e0f8803b067a087410f8e7f048a1b52029c8fb106a07040298305160221dc3628ad71072194463e430586fe23b441a81c100a62b6c479830510722ef43628b2b20220b2c549437f80a620d40e08839107620dc1bf843511da17dc47b8ff286ff20d4182837f05960dfc47988f7106a070443b883b103e30c45e746f590121c9a1bfc835038220e40298bbd0d8a23ac1bf8b191d8618b4864437f906a070443b88f3103e30c2182c83900a61b1441a81c1106e24341828b15268a2c148658a5c860b243441c86c5106a070440f837f03e223bc5768ad514a60fe4182437f90721b140298bbd119220d40e08a7514ee29241bf86f491df20e43628053177a243441a81c10dda244c56c83f911de23dc58c4913a14a29445f88a589193295457f90a515d5092e2388bed0d26092c464490d9072014c36288350382207c47b80f511e61e2c4868b11273e2b62486c8f701ea20d40e088f30f16014c4868b8d1601243647b80f5106a0704479878b00a624345c68aee921b20d40e088f300a620e441d890d086a2732486c8f701ea20d40e0878b00a6207c4768e2091e720e40298835038220ec41b88f292131854483c7db0e4d240607a95a911e61e2c480890587f223ba480cad914de31e456a48ef91de2c4443b8e2491df23bc3c581f11dd24a748cf48f391c62c52477cc1b14ed238ea508c1b1645237653f8a7514ee254c53d4053907220dc0294305819e0cf418240418082251a3aec0410eb900a601480412241235e02080291afd05ce014804102e514a602080290a51234e014804112a123460148041203d1d460208750891b00a4020848c8dab00a402086d4919f00a402090b4897b00a402084bc9193010498d43a580520e92463c029183122fe0208c2c81ab010406a41d7805201040eb48a18082) (q (ReplayFast.packedGroup 6 0x84e01a848b11c2070410987050e1e112c21589e3152110ae47082130e0a112c3878035091607042158ec311f637fc358442b81ee23ec215444b84261c3c01a848b0e2e23840e08053112e065447d808d216e112c6ff8e610582373c3a9444b8e2e084c38788fb032a1c1401a848b0c1a23840e08a8b152e3f8441491651b6a27240284213806a122c306871711c223ec225819511ee084c8b289c92ba5084e02988f711f623840e08213012e01441608dcf1bfe1d4e3a98ae28427014c47b88fb112e238430681bf0382114c109889d0582373c1db875395c21cfc900444b91f6283c22546b195b2254c56f444b806a122c306855b0e2e23840e0842b151a2a4452585bd0c5a25c466f84670e762e648fe442b891618346ff9220806b1c5c47081c100a602945c5870500a21d4c47d8035141e10ac71f820117ae396423384591eda1e142258db514a2426c56c442b814a1c1401a8a0f0e2e23ec3a98b8b00a20bdc47081c10b8a18e49f088f7010e353c51a8097085607144b486b0806b1c5c05288fb0ea62e2c02888e103821dc447b808d012e00d23b8c70500a6208a3a9c0a50e0a1c5c47087531c9623ec47b808d13091d4e47d88f7014a1c1402988970e2e0bdc9b98b8b11c207046a78eed141e01443a985c5186618e49f08b972bfe25ec04380e91dea076c7e385ff042236823a9c82b2c2a2a448168a748e2f23844e188f711f61d4c50a848b112e238407c87172a6e08523a9c89711c203e438b8d9303811c5e47d88e10382225c47b80f91716122c30681bf0ea62a6c38b8ae2842f23840e08b8b0916183444b81bf042d1d4e30682168e2f23844e642098412082c836828117550b2e47082ca8d67569c11c8f2f0e660a04105460b803e006c2be450b813a475225ed3490cad1236503899285ef0bdc052436b86d2277a198d135147d0bde5c5800b0d66531c5cc42b5891a12f2146c5bd17e907be1f795c90649028e476801d91ee2c3447080a3003a2854146855b037e07bc59b8b5701f22a7c15a8ab9105a0aa417b8d5316810bde55c801d11c206fc5ab8c5f11f617da15ac0a3003a4d9417e801d11c203e454f81ef166e2d3c8f48a830146285414684b3037e2d5ca4c8b4118de025c147c679129a402445888b30c62234c3ed8e5305262554a5c40a381462e2c4708b57163a20ac00e80f92985092e72a8b40814723ec4708b57051e2c7457388e1051a2d5c415801d037e07bc0298c7d206a2e3445a8ab915a21e146378d8107de0b04a7288910e1a03e4051920d09320bdc65a8ee5020704d41cc40a380a63a0200ec8e1037e2c340f78b3716ae26dc57d912d01460a3400e8a8311ee2d3c47d808d15ce2c74147882b0b5e308c3a98d2b0c16183c3b080b787b609bc3f7401d961a2384051828d0ab607bc8968afb14ca16f400e9063153d00760f788f7197200740e288fb12c1007600e81ef11c22bec051828d06ba2c3453285bd0ab644b483f9484814707bc59b8a8301462e2c0288a9f11f64182051c0a511ee2d3c0f78b0d225a2cdc54180a3000a40ec5a440a3814a00741ae82b903de2c348968afb163a261c2d780a317e641fc61040a391c23c1400e835d0572029447b8b8b03de014c2e988fb0206223c34382010646515c25f401d803a174c54188e116ae2ae40df805301460b341548331016e2e2c1258ae70bee31f4484828e84972ae400e80a306620dac7828afb161a07bc4bc8b36816f028c02880b711f62b9a05bc1ef1405028e05b801d1572014c54f836911ee21a41258b2b014602344c340a39716014447088f706d23c145ab882d03de2c348968afb0146001458e85af11f62b9c19b82b486731dc40cb42b58af61c5c656424b8bb2007447088f711f602342fb91e0832723dc04640b7961a07bc00e912d274207bc029836910bd007655c81ef161a44b457d8b3711c229942de88fb15ce17dc19c819316820294146855b016e0ad4541803b0a1626f40808f85003902de0f78b0d225a2bec2de8a1911c20294146855b166e2d0436f867906722d5c4db8a1d1a6202dc3058c7f134607cc1254a19961a02e450e41939572299447d8ae7067223842fb8afb161a2d5c0f7912d037e2cdc4db8193153e23dc5a78103150647a41498a19051a28845688a2918362c72514d1ad018928862de803b067204044168a2714520f6c5104a298c5e369a513c7931f7928862ad87ef0fb61d4466a8833016239b250cca6511c22d5c55c81ef11ee040c5738b8b000a46d4028419391c22ae453288fb0bee2b9c5ab882d037e28642ec8b8b00a223dc5a78de9180233c40c98028943307bc57d8b0d14ca02e447085bd225a286250ec8e1161a029450ccbf5051924de27b80148ee31dc449b4a118a8201344ab4537986a3efa18bc537064e063461b41ef94321c144708b57062e2c744158a1100a623dc50e8a21171607bc7768f551692289651a8de283df07bc5328a211716014418b8b1d11f642c20f7ca21171623dc50c831711c257440f74a21943a0c5c58e88e1251d287647d8a1115f60c5c58e8b0d0b5e28644708b5710564dc45c5828d051e25447bb4a1996820c5c58e88e116ae029414688f712a62d3a4a8d5f517190c5e47b8b4f14222bec04685c514ca0c5c3828b9711f62f9457381c51a9a2a0a18bc8e1014a284457d8b4f1682) (ReplayFast.packedGroup 6 0x7041c981c5235e0cb41ae8fff128903d63a291c515b9023e30680350e2e23dc010808d00aa225c47081bf042a0694a2983a10189008602a88f711c207040108b1915b22c4c0f7874f2402122a010c05511ee1c5c0ce80f516662bdc22a847100420f54410402191ee0674571805511c20704415808f006a1c5c0528b8b00a2054c1f98020833b00d4047835d0572015447b871711c20704029819d07de0c940668213091602945c581ef2aba054ca918cb915c21d3c8ef421391c2070438b82130b5e523c578421391c245440e041ef811e015401a8717014a2e2c0288153039f1d148e2419d91c207044158c1b09162e2c02a8717014a023c01a802102a73c141ae88e10162223c24185d30329008647b889711c206fc0e08021116502c615c888f097e1a1c1008a3e811f015401a8717112e23840df81c100a6392c04780b10ba60da443486d902a62e2c0288f27033a07bc5578989154e29ac3a781ce83df225c47081bf17160144793819d1c961c5c0e08f250e9e46cc56a899114de073e2388d8d184641dc30b861514661a6431a81cf120d067656c8aab14ea0e9c8774095812a0c020a9c48b0c1a238444b81bf038236340a940b1811e23847258055112e06fc0e080b10916183462c82410c5a0c7c45a40b197160144047805501624ae455740b1811e02c4528805515ba1c5c56a86f10e9e2b644c88b8b11ae0142058cb8b00a20ac44708f27011e36bc3f38f66811f238447b80f50521015647b80350e2e238402a80b12ba21c149839259090e023c5308af715c62ad49b1819d27ae390458c419d91ee00d4ae8871711c2114c382930724b2021c0ef8897037e07042e294a503de0f544598a35194e106a047c0350e2e01540588705112e23dc9839259010e077c0e295d10fce23840df81c100a606742e295ff21ba2f24a52808f05de0bac40e81ef0916156c3068217194e0144793909d0425085ea528897112a085c73e8ba70c56177a10bcc6724464c9c8af8445072907be2e2870500a60bdc61986392c01067638b805501621c1401a930724b2021c0e295d1033a2b6410f8aec833b238402a8e4b0e2e23dc0e0819d09162e2c17b80510042393a0cec8e100aa392c01a80b12ba21c143f381c10bb2067431682bb1ead02c638b88f711c2070405295a90916085c07a808d12022ac44a98aaa80ab1c5c44b803511ee23840df81c10162574407a808d014a4e44245860d0d6207bc3168c1300a2306c9bc94e507de0154448833083df1c5c01a80b12ba223dc07a808d11c207049c88717014a122c358860d162a1e2c609805114ea0a4c47b95a9006a225c0df805727b622cc39d8b1707de27244488a3f0ada44d2058c03506ba0ae444b88f700a602c43828d47249e3564aff8667038a087424581ef04422c620f7c8e1038220ac0f7422195b2330410fca571a9a29d210ec70506ba4b2415c805317161a1c5f393730bfd07be01a835d1a8e16b415c889711c206fc0e080530c5a07bc45a40b1806a0d7496482b9112e1c5c47b88e1037e070402980a52b52370c8c1848b038a033410f8a7f14c22bdc5718453135e2cf41a7803b0b7a03f4110821d124e0f6c058828903da0ad210fc0a50916183401a835d112e1c5c47b80531b86077c96488e1037e070410f8adf1dc21ac441485c51cea529434e88b31162335c1f7862b15c228fc2d089c90919087e01a835d112e1c5c47b80531b860714ad492c9057223840df81c10b9a20a43c588b31b6a0fbc0288a3f03d2081c1408279043e341462b8a5e843f00d41ae80531b86071438b88f72b523d24052848b0c1a00d41ae80531b860714964821f294a353466b89c914f9087e01a835d00a6370c0e280a511ee23840e08d4d11b9085e052848b0e2e23dc47081c1042e29bc5288ad5154a2b7c4c88ee1043d085e47081c10e2e23dc01a80a50916085ca0c824d14fe2ad459e81f110ba08ec9cc424d91c25064052848b112e00d447b81bf03820e3442d823b80aa224435942178ab611541cd86b108962c544828aaa84272a9c5268a6b1a9a2a920cec8e11c9600d438b9307112e23dc0df81c100a606743c28a351b9a081413f827918ae01447938c1b15b23de4555415382a63a620cac1a301be0472047c64112f500d647b808f006a1c5c47081c1112e085c1098b8b00a2364c2e281950c7238d49f084a50ad627c2109c48b042600d438b889711c206fc0e0824d11f608ea126c60d152a363454d423b912e08ec4e84217842600d438b88e10382225c052848b095a520c90a855b017216f489c42138e2e23dc04680f511f600d447081c1112e085c6c9408f91f623dc01a808f112e23845e781bf0382084c5c580510b3e2abc3a78f7a8427225c47081bf04760702047c035152a225c47088f7179e1d3ca738b8b2282014201ac7170856171447b808d042600d447d836d1a8d00d638b842b032a171402988e10382225c0df80350916084c47b808d0de6023c5dd862b0b4a033463884870c5e18c4ad494190c1a156c3058c610c1a085466f9165049a0ccc17282a917fa1fbc3ed8761086a1d545a2408f80a623dc47080551122023c4d88c10889718b42c4442b91ee00d42258213006a1c5c3b8842a8897122c306889711c2070447d86aa885710ac07a8e868857122c47081c112a623840e088fb11c5)))) (q (q (ReplayFast.packedGroup 6 0x2e2c01680c500a6008447b8705040a02345cb8ca717ca3c0c0be4205803a087c5c5802d11c207041fc80a3000a55ca062c8e103820fe405180052aed0086029801d043e23840e080a3000a2e2c4eb80210476194447d8c7d15ad00860518005151e23ec01040538146001458188e103822e2c4eb88ed1122007410f805314e616dc58288f7161223ec56b83f9172a0cdc6ad8a8f0742374407c89df018a218c410836b040a25722dbc0a3000a23840e088ed24e10dae448823722b24f6463b40c5971622441b580c48b53282c7028394890714ec297867686d308c44488397072a0b249cb8bad08be16a21b1d62318490d86054898d00b6056ca74435d82ce0fb2110c88d037a3a244f488de833b0b044488e008123279c4ce8394803b088400e800510b60d8c0488369151d02461b1836100a62e2c0488891033a1dc41ae93370e1e48f44dd4369803a10dc010436386c223840e08221003a216c0298b8b012222440ce8771000a19445de802d0582380447b8437003a00144388b0906c60d7454785c5172a00245814363803a21c40028b0906c6070457f805310d2173c2e2848312a216da1b1c70d0e0a120c2e2436191c20704110801d10b610dc0298b8b012222440ce8771000a3da457f8651005a21c4160836306c238045e0836916121714507870516063a4c4ef45c5800a2a3c5ca8b030e0a258a1b4c05320be1c242d68f9b090e3a7a1b0c36311c2088400e885b00a62e2c0488891033a1dc40028aff005a21c4160918301be164c40e846308ba0d843d48389295a1cc40f1873b0ec62e4c8b98a8e86c300740028b052b0e07020cec8e10122088400e80051716014c0ce8ad70816383c1b0836902fa27220cec8e101222244110801d000a0b0447b819d06ba0b2c04685c50bd6453a2e2c221003a171447b82c1000a0244448819d0596023458482fd14e60d7481c82931c02106c6a38fc3160624f43a789ec833b10dc547819d10024d940be8e0081232384110801d000a29cc0e0880b10b610dc47b809100124d948a74091800a2bac5838b091382024242dc221003a00147f4436186c2007400293651ac623e48a7480b9716088400e81c1000a194400281c111ee202a411c07b00f220d2410cb8b28d51dc62b690168ea7118436380a706551c5e0288ace8e2707045aa45359d1a1cdc39994770a6a389a387c2b9064e31a48c14113a6320caa04cc0e301325294217933f1a2d026607182c110863efc2d584a5267e3fd4195842f022623ac09a8f30812b026404a46f386b60ae40018c3b2b5d1bc61008c21294a302c05f4655828a20ec071865513b91ace157882684db09b446946b186b20ae41914687a94a08e4a64460b8472461a2e6c15b0fd912360c389fc891720f44ed883d265e128c36b442b8402550a20dc84705723744a52820104723b6471343f78cce31721c6c2311b2d00b6016848b091a2ca21b6d34b0b4100b620d8b2707ee00b42458b29189e0e34016836d155a2c9c580848b165210ac59181bf0c1510ae24585cd16510db62458b2908562b6c19d947d09162ca4580842b15b616c42df85bb162229641b68aee8c17431c5774603a28a49da2efc65f0ff117363758a768b3f0b04713858d93d20e7a1c6c42b071a2b6a2c4c3b703f3272c15481f88ad70d7c160852a88730a0c0c6853b0029010e11b823108720054275915b0085143628b850c888f1034a04442b8856111a246c02d295511c63ac876088cb02bc08a44559a2e3c2c7db4449813a3dc2215c48b165200b4a55841b89162ca437e8a7686d3300c5cd895f131a0ba2016cb0109162ca4016835514ed00b652c841b06d211242158b2114ee00b44cf444ba0ee1f6c45f444989162ca42d885bb0b7e2c44577839b14b110ae1b4842b088f23f4593442b89163b7c594436989162ca41b48ada805b29dc245802d1651106e549848b16520d2c53b402d8db21bf438086eb164e2bbc0168b22871b122c5948b1114ee0d441c643f791ca2cb21eac0d110950e6e6518276872727a41cb438d932a2c021b6c36d14ee122c59494ab144632143758b21164e180c591436d89162ca41b4c35114ed0cce590803d16710cc616393c8863f52942d542ef872a0e6440882ee85ef4a2c91b42ef888a08f215ac31b23a503fe3838845093e529407580e908ee03fc23242b18e6e1ccc78a8535239d0a463fb921685131e943fc424d83161122120c83d246d088644b80a2843f2aa410ec0050145085e223911a842729dc01e8a84837f170c0df420d841a1e944d041ef835a0d6c1e1840b11fa585a0dfc847093e1c2c68a8b97294a03a42d3419d8042028a0a9c7bf0cad03d62df858c811f24dc39a40559122259a010c8e10382001456b80a5160a008402a808f274d03ce1fc89ca811f001456b8a7311c207044148b01059a014c07986d90e1e1c4c1ea95291e0a1e2c7ed8d33011e0b04583873b0ba602341b18dcf1122577c628845d08c60fda079c00516022b5c50795b9011f001453988e1038220a416680530f9e3f6c0799529160e0b044a98dcf02fa2bfa02ac8e1000a225c47b914e806b20a41ed89270fb5008647081c1000a379c56b400591f623dc01a871700a6015401085c5011a023c24580a5171630cc31c856300a2556c65c8005094a57a407a8745019a23dc01a871711c2) (ReplayFast.packedGroup 6 0x144c8bb8a9f15ce14c41f78a0515721fec7718c8d12150036002800b005a21c42579253140a2ae45a98bab08222b9c19d886b1a6a00343af8a1b190a2a0a006c00b24a63aa447295d8801721ac01e82bf001a04e404182c9027608e4005873918ae34d490384f7088e4e4c219400b807a0afc0068083027608e4435806d0be2002c39b406d807a0afc00681390f52286c05285d901060b2409d886d0162023c03680a310064e0400a81511e8502c609c8133020a02c2052c00d007a0afc041813b059204e409980a5018a02c6064917b0bf602c2062c00d014a00f415f81390f52286c051808302760b2409985d910d6200c047806d01621cec39485fd189614ec4f98e85038a2e92058c84d2292018400a95611e8501b601e806d01470014389886d16a501b62b185d9011e00f415f800d02721ea450d86ef00da21b4a18406d8bb2023c01e82bf001a04e43d483911435002e002800b007a0afc00681390f521e14041813b014a45746db886d1cf2097c0368363066207a410087f48107020c01e80a30e26176443582bf001a2d5c09985e906de341c50d806d0c722ba458f8c910425028e436800d014a004c058408f966e21b41994083807a0afc006886b09f203e42b485fd014a21b43898b3900da4f9a006c00d007a0afc43582c901060e748ea823126463f1c2994083827a00f415f886b0146070401e82bf027a023c436871310d62a840628d3502fa002c0418b391e8a324a062c03d057e04f404780a31dca0b2443580c519c2552c0b182c5002a06340c585d482c721acaa58ce1264600f44368aa115d20b243fd808302ce01840b18ba7019a062c00a8237073e0fbc67b416790d608c41308732818b023c4368205007a023c4368713027a0afc435816729023eec0be83c51f8e03120b3c03d027a0afc43583c30381023e01e8167027a0afc435808f03830f2c8bb83cd09e21a3c0e04167827a00f415f80a3878a4ad42788be30381023e09e803d057e0b244358167058a05f499180a3174e058c7ba956f0702107c04740a3800a00f415f813d02fa0b145a9886b0b2600cc0748a65002a2c74aa585b9014505f65f18ced09ee4e4a0b3cae7153e0e8409e803d057e0b2443585f7157205f410f868f02ce35e401e82bf19da21aca0a8c29043a180210fc03d057e0b243fd932322622e9a0bec86b02c63dd4ab783810e6504f6002803d057e0b2443588070f0a05f427884f70e5e1ca41cf839d27e2111c5b98439074245dc00a841f292e0874300816706ba267409e8ba7015e081443682dd153d081601e8713020a2ce47a294aa827b001410e803d057e32c40f4821f10da081408287f5108604f210fc00503d2525c4038b5715ce31fc55c421d800a525c01e856309ce081643680830e262c3c58f953915d105f601e82bf10d605f430385ff264608e439b915d23a905f6435803d057e0b240be84c503833f1c362417d84620e741308736801b00f415f886b09f215a45ff86051f8e2e7429d8231272e09841ca90cd05060032052c03d057e21ac09985f1014a04ec07c817d1d664d4a0bec00510d600f415f80a5027603e42f8813916ae2d4c3d492f702fa0034141959f0a3a45747b99283189e0b04842417d800a21ac01e82bf014a04ec07c8b5302721ea497b8b370be204cc401853913ee119c28c80611ad24e5a052c5f1007a0afc09c813316ae21ac163823917c61cdc3d4851d22ba002c5a780611ee62cdc12f8cb103d230dc8fd824a814705f401e82bf014604ec2f88be28147187c01e82bf10d6028c11c8cdc814721ac99180a3000a0294573803d057e2d4c00a82c52b31064e33587f882fb00f415f886b09f205f409981390d920014435803d057e05f407c8b6482fb21ac5ff803d057e05f45ce8fc682fb3f1c7d08b6d04620984141839481f304e4099856909f203244b3959f00c2303400a40b1800a00f415f813b026621ac5a9836f1a0e002c97b93a5007a0afc09d84f9000a21ac5a9936b2815029601e82bf10d6029405880c5a646552c302844709e213e4164905081632c34991803d057e21ac05880c50146111a062c005007a0afc164932310d62d4c174839f20a22a7c11b85110332181c5328b630b2603e458e40b1807a0afc43584f917fe03140c5844702fa0032052c0b1014a02bc30488050af22c32052d323007a0afc05280b1007a0afc43584f917fe03142238fa102fb08dcacf851d241103e6a998ab8818b21ac31d8bfe81630014991803d057e21ac5a9860509e213e41648533256a45dc5738f8d153d02961648ba6814713dc31d8606800b23ec002408d807a00b2028c05b018638f200ec8831c0100260c8843e800b028c002800900a22b5c539801d151e23840e0902d2b710076051800514e600240288ad7074e23840e083f3112e0074165819314aa0d3c046401d814600145398ad70012014444b88e103823da457f80c5065a0cdc1a7821f14aa174c47b8b0901f246fc7828b07032a00740528b0512a600b200ec0a3000a23847b4800900a22b5c0e083f301620072062c0a3000a29cc004805115ae0e9c47081c107e6023647b8d5b1611014e0fe8110804306e4aa94009843a23840e088f7001100763288a328013007410f88fb15ae0fe44168009144a2c1a004c8fb00a623dc051800511c22b5c004801d043e)) (q (ReplayFast.packedGroup 6 0x54c072813d00fa32ec1034153858222344208f6b24ca155209ec8410582108419591cf0c864b8a087c2eb137d023e21082c1111a00f4047858d072d023e47282c1007a2234210808f01de09f413c810f07320e846e492e30c8604f20a8d5b128f904f6002832d04b6485a087c08f007a2234160842101de09e46e4832d04fa4b8c00688e50c8623a48ab835b04b600145a38b4d0fee3a6a085c0052a362d1a07cc45d0d5103be054823d00b62632047c4210582223401e80b10466023a058d34f01c9023e01e888d1082023c05880eb2be502c6160803d084208846e4808f06b622344208f130c8e23a497188e5037208b400a80ef0b2202c4990917709061464ae686a8816330f404e82bc811f223432388e925c608b4160803d084208846e4808f01be042c08780b10029023e00288e9058200f4210822106ea3722006c4210582223401e800d011e4b8c07c80e50466191a07cc0050582108442080f9065607a45a98039169204f41018a8316821bac4728baf169d04f604781058c8e4b8a07cc4210582223401e8361011e00f4446842100fa167c13c8dc9065a4b8c0028b530c8651a2047c00d08420b04446808f01f20414054827d11bd041601e898d00b6056c71b900081f300143c28b5308420b04420832b03d2473c3d987c11c3a2d02047c00d08420b044468841007a03940de808f065503961cb85cd073d023e00692f9168209f400a87b3011d02c6241835d01ca1fb461e408f858200f421082211b9200145a98b4f065a2de2006c4210582223401e807b00f200340c581830b3e037c07592e3106a00841108dc9011e00145a7832d16a62c7453285b925ea2a0a047c7e10fca1a92006c42105822234420832b001a4b8c64c8187037a237a006c2c1001a1eb49328b4f150600145a986fd00db0014a188b52801b01ec03c88e50f91002e0058f2b007a4eaa005c00510061fec005802d24a612bc4388b53001a1e14b1187b70f4e10945a08a1b0dc602c4160884122a60014005802d10e221ac92984af001a588c3db842500da2cdc04780b116a60b045a08805019a060c0758399163a03e46d8847715f503e6005802d10e2494c00687b700da2cdc77186a9001600b4438886b24a612bc00696230f6e01b459b8ee3011e02c4064801304ba0782064c8410582004c21289f92a764ecc22e86a9226a3724175891281630014005802d10e2494c00687b70f4e286c5a08b53157244245414093815e05a2047c00b005a21c4929800d0f6e12bcb1184250f7e21ac164808f19da0e6408280b101922ae40498153294a063c6e88ba708a23dd2064c2c9040e0caa049c005001600b44388b1d095e494c0069623084a023c67680930f6e2d045a987a714361b8c0b58785136e200c3fd86b70d6a39fc0fa884a8163041400584af10d6494c0069623084a023c67680d9244600cc078408f801612bc1649253001a588c0c18135118600140059253001a1ef4257802d10e21edcb11842500da2cdc771917b134a2d045a987a714361b8c35481b703ba0caca25406d801600b44389253001a1edc5a084af2c461094435808f0e5602c41cb934f01f22ae4064806c82070b2408141058016494c461800c811f041404740c9800a03245a94105800a1a34005802d10e2494c00687b716822d4c3d38a1b0dc61e143fd8a0c81630014005802d10e2494c00687b716822d4c3d38a1b095e0aec54f92870279023e0059253095e0034b11842510d602c4164808f1cf2040a047c0050162023c00584af059200b44389253001a1edc5a09623084a2d4c08280f91572032619d833515ce0f0c54f408f800a002c25782c9005a21c4929800d0f6e2d045a9962310d64d3c0c18239011e03649118a650dba2c72058c00b095e21ac0588737272e03240a8838b011e0014005802d10e2494c00687b716822d4c3d38b791435023e002800b005a21c4929800d0f6e2d045a987a714361b8c25787850ff60cb40478ab923b63722047c005011e2d4a0a8c0050026002c016887124a600343db8b41095e588c2128b531c72060c07c8ab9020a0cec09ec8e915cd0416005806c81f300143c28b531082180a064c0b1001612bc15d85450d1a002c929800d0f6e00b44388467274102c6002800b005a21c4929800d16a612bcb11842510d61cbc058839720020aec55c8a9f066a01b2058c00509de0034005802d10e2494c3db8b4116a61e9c50d84af256a45dc9e340438e66010c398408f86760cd45738c09153d01b6002802d10e22d4c9298b7511ca286a006c00500da0034005802d10e22d4c257925310d61ccc398823701622b9c04792e315720cec06494a50aaa005429893fb17f50326002800b095e02c4047802d10e22c745738b5324a64b8c55c833b132a39aa062c0bd174d02c600588e924a5023e00584af24a621ac0368733046e191a036c00b24a623a4005802d10e201b43af8a1b011e00145a986fd1505023e002800b005a21c477d8b5280db002c257925310d601b41608841084247ac052406d800a002c0168871011e2ae45a992f724a623a403640a58c8e2352051c6471049023e00588e524a5020e3ec896a80db489c573400d800a002c016887116a612bc4358be31a6a144c00691d522ee4e140058013095e08e44358d8317c6494c5d58411001a475401688711a6a) (q (ReplayFast.packedGroup 6 0x1c2207ac2b910820c8c1ad884d1506299411080f51619213615c884106460cb43a2824104b61d4e125873f047514c639d884103ca0ae444487b70e6614c42ff8427053608d43a98e0090932c74a7b82208a631cec44487b70e6604bc42082b919f2191c051801525c614c48ec924912fe1b5c129830d05e5079647488e5153629a40f28204906b127c68a8858905b1f6c3a8482996ea2a6a3cbc6810f2e2fe2412c8e5040a23a454d8a971eba2de2410c92d151d0cde5b4823d066e0a4217bcc3705ed0c5e4088819102e038c5bd83171f7d202e4438717055602bc13083a305220cc416e4805908a080448a45078fae141c3ee427f9b8a09fc0a248038352187c33b420d8e06083238fc40b0e3d20062ad91388ffb2244a3d40438bae010a15ac30f05690f6639f83d8869b210c1a647fb902a43720cdc35b033519664218ed880ab016c02a45d98bb219623f6c5d9112918a62ec8628801f176400746058bb21fb22fcc5d90bf104fe2ec813e828717640a1456d8bb215b227fc5d909fd13ee2ec84fa805b181401645fd8bfa00b2300c60100591fdeac8802c827704ec0164131826200b2279c4f3005917c62f8802c825b04b40164133826600b209cc139005917ee2fd802c8be717cc01644ed89da00b2327c64f005918fe31f802c8c7718ec01646398c7200b230fc61f0059187630e802c8c37186c01644f789ee00b2325c64b005913a6274802c89f313e401644f189e200b23fad3230059158e2b1802c8fc3221401647c9912600b23dfc88f00591ef644b800b172900f644b803c8f67225c0058cda8f4f210c00984a524b5032644880c8811f21040474535912214d2106c75f041902de43b80b68ee31014513472f802626aa0b9c87502e51c86414894c811720ac045471f86be585a1c8c3911a8900d643b803487ab034c1ea4719850624ba386c35f12351c265b782208e0b116467a46f587223c8a36ec8872b251b264168d5e8d8b4dbc10f46b787223932062d4a50189010e4488042856b0c6415a468f908e251a00dc01b0de9146e422851a8acb031c82d405986b601621a6c56506990526a0d81488d131a2426c466b90521ff21edc87707b5007e00f88ce85874f9c3894105858604122b5cac50ad5194641690588c93204c4ae46218582389a30cc3591585181e4098b808c071c1c61745ff908a48322f5c7af243117a640b94a689bb1c1c26e438991220e222ebc8911a6909063d68240871f0e3c10e453f8a7e08f20b8c76b02e117564218ed68ba7438411d42e185c209822e7d42f049512f641e84bc8b9b248411045c59e8e1c4a2dcc4590c91020604082908b6f24b456b459f8bfe00b22c8c607005903169f780c4800b00146fe458d800a525a1bfc00506fd15e60028f088ad300143104041800a01022aac005142d15160028618888300142204533800a406a0afc00502bd14760028d248a27001490944e7800a50da1eec00507b91316002943e826f001409b44af800a551a246c0050e311146002928c889b001468e4439800a50d2219c00526c104260028108884b001465743eb800a3c621c9c0050fed0e460028c4487030014a5d4375800a511a1b9c00527810dbe002944486d70014ad84361800a333a1aec00528b90cee002936c866b00149de4333800a3702198c00520d10b2e0028ef6858f00141b942c5800a0dd215fc00511fd0a460028a8084f300144d94261800a2b92125c005168d08f60028ab6847700145a64221800a2d4a10fc00515f108760028b1a842700142eb4207800a2c2a102c005153907d60028a6283830014424417d800a1c7a0b1c005167d05460028b34827b0014390410f800a2d6a082c84701d6325a077cb6b29c102c60028cfa811f195ca5290b311a900f6005889c801b1084160888d108200f40478079001a0caca6f8279072e0e7c7c7815b027d003600288e5001a2d4c01e813c801b0014446808f001a00f403e84210b3e239413c8dc9065a3c24a55408f8582223421080b107320e84006810f058200f4210808f111a03bc1108dc9065a210440e800d020a054400a4105a54a5382058c2c1007a1084047888d01de08846e4832d108202c440e81b9030626349f4805d02b24a9479c81630209059e002956a82c7001400687b329c22d4c474829082a303ac2b6410f800a0faa077c0a901de0e4a047c8410582223440e800510820b042108325065a0cac006888d011e081c74483a129c20faa047c84105821084192832d111a00f421780a9294a02ac047823d072e056c09f848d25c61eb412d8005027a2d4a047c421085e21041608325001a223401e802d00b604fc24692e30f5a043c9af800b011e5132087c05b06b645f45bf408fa34e47da006c42105822234420808f065600347449001187a09e47558021040e36b4354845d015503960028150801b0b042108841011e0cac446800d037a09e41c580a8801b039439d83a1001a002c44d40e5811e043c072884105821084195888d0d86080c05240e591ca0b042108841111a0e7c0ad803d1ed6039409f8f8e82a7001401e95b128fa04f60028152821f001447282c1084221040478325065a003409e810f089a096c5a38b4d15022b947ed8b3e821f0b042108841011e2234192842f021e1a920a9d015168d04f61608421111a0e7c420832b007a) (ReplayFast.packedGroup 6 0xe04103868d01e60884478864681e70814154826110ea09e43a6874b072603cc0388fb1131602ec0eb40cf867602341f587130702033c39d879d13a608843a9839d0c36187c03081df1f4a0014765439d873a1cec067833b0f3a08843a989d3011a0fac3899177110a19cc04683eb07021c4c125850f08f2232c09d81dd1f4a00146f148cb85761f24046839f005a167c3fa8c2903ba5052442d177011a1c4c3e4838b0ce6143c016859f0fea18fc31d81dd037a4fa2339c67304950e7639d80cf06761e74110875313a60aec3e4808d110a232c1cb8149073a35dc13d813302760184276855108f2147a465c8850e76033c19d879d04421d4c4e982bb0f92232c7d28dab037214b4466c1332bee04ea465c33b011a0fac12588c384821c4a442c73b019e0cec3ce82210ea602344e983eb04961c4c0ef88848f3b187462e433b84961e74110833b118608ec46d871307020fac89148c38f3a23c4110424f849e0a64a3b433b86761e763a988fd0f39230636a821e917b0efc7d5489d91fa1d4a3cec89d07021c4c103824b10f609e413088bd0f3a22fe23784348f3b1e740b948bd8702178438948b591fa098244ec8e50ea52256096859e87e3117c81540cf819e23f40678753067723d411040cf8e2e08f4125826107e20cec067858d040a08f438b826107e2092c47889d30d1a2394449c22104c208f438991810b11033e067886793a623c405040cf847a1c5c2b4820704961cec06788671f4a058c084868111262fa4046489384c2092c0b183f123021c4a433c23d0e2e09841f8833b0495033e11e871704c20fc412580cf06771d4c11d822111b61c4c1c09122819f0a440ee81df04c21c5c2cd82070496219c4788221067657a41d380cf042a1fd2433c43904c1033e130833703ba077c11e87170b36081c12588f104420e9c19d80cf043e2394a9a838100c2578c65680cd174e22743068130819f092c2cd871703be23c419d826104420e9c19b81dd047a033c05f88e50e260e0465680cd1ca22e9a19dc2210e7636ac3818261066e08f41f8827908f21e9c4338061043a0cec41e81470e2610d465680d310a23ef2067c4b30e761c0c13083370e2e08f40fa88930f4e087419d80cf1959224e47882c717ce07d46d594c704c20cdc11e871707e215a465f88e507020c04067821d1d7e1fb431c859e911f10e414848859f4a0902438c47b000521b61ad8e7b00b121ae1c9821490d311f465f940290cf1c0c7c086a28a2316443008511190d1bc616487c9002a28bc22286f08c9f1e9c661864f0a351676aa18ebf1a2a167421748638fea17f242fc38107d6378a42ec1e901e5216e2b187c900dd21668c0824a90ab24e401588c8909b1f6c2e6483b936a08723cdcc1b04391d0e1d083b7224a08823a0cdb50e2d1cf617a82f3013a14b2392cc130e2d1c2695791248b931c1c42180632016127c2e446f182760e7a33ac5631d7d19ce6d582408c8f448c11d45e187d63b2a2e6c7430e821c9a2cbcd29047514c609f8605017d14b6a678d270041130603c8021029112f61e7918712ea027449e82f8802f005c1484429858a0c8a213c64f0c9600521f1c2b9108a0d6c0a2827f1b8a038c71786f086930d240fa437b9b6a0982120d18102c5089e2fe956d005904961988290824721d43cd879d0e4a17840928123120d07964ca8b0482a72b8c4948ae0811f0794298808f102e22044468153117a191c472900b01ea051425e8841057209041f186b117060cac1bd86d7018207742cb8015044e4c1417c930324650f8e07a814507ba080c00a80eb188610a43a98708848312f442084a7039216ac18981cc82a7023c44088170a620794213824102a601ec03e87c110824acc23f873b07c6122e18d93a487c71f041f195b284830794298808f102e22042138153048222f404744298636085c42a431ba6d229fc3808af684830794047831b0a62205c44084271082090414d86cd002a1b649d9841787ba4e92120c8410572090400a85ff04064ce4383832b06b648fa120c73b0482109c42093b307ba105ca378f111935105e38388c5246a126423d86a50402077c20b424190821eb412095b30e0617fc10086a32a62005422c946f0066130462195ea884f1cec420822113a61d4c3d682412b661c0c2ff82010d4654c422c83e309520054a9a841780c2578c2b243e38a5a239c42d431b9182023a07ac83b0f82210425e84a72c3e3c2c18f408f91b6023a050c24b04761cf40a8408f8a62003439d884103ca03d441d88cb011e19cc05089d326be1d142f58b1d15f617345278ec881430d6c21488cb084e20ec20b8841057202346b992b30ada122c18d92e50142118c25180f9119a077c1f185470a9d19ce465808f0852109c41d8417001a1cec42086731ae64acc33a84610a5a216c42688591ede2b9c1108a65163a1b64944485b8e0654c448f485988c20f743a9884d1e223dba426c46105720c3410086c70142326c23e942105e919d61ee86cd0db256cc38493a50ea5023e213883b1082129cb0f808f0dad19ce472935e81eb079415c80f5108212f465d88d52476499400a40f583ca14c447280f48c8f274c0a9c7450b9a219a07ac0f50406191c07a82011ae6210415c88d50f821b0c36591cf19364ecc22e803f006602ac192818f065a19cc33a84e102a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b643f987111b6a1c5c07c934f1f660caa07cc81b102e204c01080f9170a06f419580df1036204c0bf832b0cee03ac1094257842a081a126c8e50e26206c40b88130d4a00841bd871709824d3c12e833b07c906164728edb0e25050647283750e2609840a0841d0e810506472871306ea058c34082610282087c6da8717025a08742478cfd11e2206c40b88130d4a093413e8281030a1882126c6a308ba23c4126855108f90936352881b102e204c3fc877504e209cc3e18185873e0c8c17590908283206c40985530e221a8c22e81410ff209c4139832b0646029c46585d101c6043484b41419036204c13e828106560c8c05388cb0ba2038c0868672825b204ca5282332b4607f480680e31195048e47e824b11e2274c1108703099a04b4a9881db0726048c3fa82070c1a366a091c8fd11e2274c266812d0e06095c02f873b019e136403c802102820484091807b0e0636ac3828459159612a42a988e5030a1fe2091c73b019e23f447889d30e06133426c812d2a6208840a08079004201ec14882050662071409186210499048e39d80cf11fa23c44e98703099a13640969531108a56cc3d682610442050403c80210e260a441028331038a002c1258123049b2fbc38b42298fee04d43f6412d8e7623c44e980cf11fa1c0c26684d90a321eb46d5857d0e2601ec4228121025a206c11486cb02fe0e54a379535098609342fa8676872b19142c786768453081c39d80cf11e2274c3818221108a1b4c68a804504521fd2096c73b019e23f447889d30e06133426c807b04c208840a08079004214643d68dab1c061c4c00588450242092c0c286d31a2a21f46b981230fda18fc2cf812d2bee1fda091c2070f92107c30683950246061c0c185ab0439061603d8e03108a1b2c22c80c7103a061420f84c7072906163f6863f0b3e04b48f68185065518a62dc8daa8afb1cec06788fd11e2274c26687eb0a331c0c26c807900f60a7c3fc85530aa219c46d5889d1d8e2b2a26cd28b0bfe00542a595ef0ff1133647889d30e763e92263c183065508a6114821c828323c44e9873b02823e92126c84508b216e4365847d0656130c126414191e2274c067812111fa1cec12e84c7099a13640a08daa89b31cec06788fd11e2274c09084c7099a087412e8207044201e401083e5059a35cc0ee808f0fea1c4c114c60d04510f9603d83e507da0b0426c44cd8e0606fc650851b0c8a13346d544d9889a5882266c0eb108a133423e8ec718151336a108ee508f211349838b84898f1c0c4228817103236ac2638ca10a3603ac3228acb0b56136438244c79b5609743818845028201ec70184c70fa211e422c889d00c21b4c3d6815b10fa45dc3f6863f0b3d131e12e8dab0282206440b87030a32154ca9a84cd00c205842b281dd1a2a201438284c7058a093408b451980f620644228df908fa00cc26cd4211dca113419dc2eb064905063818845251656cc2ff8cb528de128c0a0412191e204820b9c87526a9048647287130242152c47e873b13a60cec00281730c761904153433b80fa1ebc38187f90eea0a7a0b9c24b019e23f4472816306ea1c4c333866f02e6087c34082210e9a21d43048279040e0cec2ad880f0a3238cc10e8847036a1b540fa835b01c63dfa0dac1b1036a529474b86bc8677092c47e81210a4223943898163040e18241ba80050a3a274c067861b110a13642be885b0db20cea26cc2210e26098413c82050a263b2c1fd83fd10e61f6c2d79021086905ce12588e50e2600141ba822111fa274c090854b0c120984067873b0e22081c28e82c102e6186c442857d040a144c76583ef07fa1f2443a852100fa098413c873b14563cfc43987db0ff2156421a853901763e7426c457d8c12077c42d86a71e72087423380af0ab215f20b9c6090a3a1c4403e81730a320a7c3fc853909c2136401f847b0a670d6ca90451984421c4c1308de7040912de2ad868110ea203c36a8577036a341425b86bc854f2e3410e41218cb60482114c24b10f623f413081230441048609088e50e2505ce02f805b0c510486114812111e20884005821d0c1223f413080cf05fa092c091861b110a379c6cd8c13040a0e848c5871703be11343e48f3905e6215c8394123905609e43168d9b077610d413781728243081c114821d0ab2182447e8261049609e44e981510a66236430e8d970e8e1d24389836f10f618b44cc81210e2e0fcc09188ba82430a9c125887b019e221c226812120e508a611488f113a512ae2738576845323c411444618b4611842554229819e081c47e82610496002c1108229110a146400a851b04ca23943898375000a22fa465c0c1058922fe13c88b10e4b18bc31887db117d146639d80cf11fa08a444282210c12098403c80eb11961c943148519108e1474160844d0656282435447258c121c92465c0cf01d623f4110860904c2232c392c19f02ba063c226872491971c0c114888513ea18a2114c60900be016c66486290452199c56542298442092c00a851d0582113411487c92afa0e5a28dc7030a3522764228dab28de56ca442c61b0c3e0182360c6c1052119ce2708539212d191e88682068b1b02749198664819f033c47a889d04410e76a63896c8677479410e41d78f9204e431f80f38732206c30040cf90ce08f4067858d067602341f5824b0e26) (ReplayFast.packedGroup 6 0x4494957847b0dba2e34274409381f200dc389807500a60dbc3a98093044103d60b98260806f03e43a988db0441008607c87530442236c39d80cf01f202843a9807d0476088402980f5043a1c4c1b78075006e040400982010282050c010823f1c5a1aa20a1c0c106b9050642282012562004c06391d9110e55342b6861d0b3e44941c592af0386151c4c041018e2604040a040378e2601d41b7823b01ea211439786a50d4600dc0a0c71701261c4a01bc8872a9a117465f847d18ba00da091c61d0fc2218a080c8872a9a2e343fa40f5843a087c12589b502c5024e47a837a80a7092c06780f901421d4c11080530202190442380930a92170c45c85a101c652942b1803f0026136c270847b0e0e236c27f938c8127092c06780f901421d4c11080530202190403e807b0e7603d40a0824108ce531c0a18093040a048c071824d83ea02e4273857a8247190442385ab04261174091409391b6092c47a8c5d0126098438b8213050106be1a782748287155c2ad87e10bf9024e07184e708ce236c389807504960ae447a8c5d04c21c5c1408093235e0c4c0a188ad05f21f840578bf482870ae400192cd08f2070c07440938572038c23388470d3e07740ef8db50b3a4f8c07487ff0fc20c4c23c857b028606bc03080030125090610f829104761cec35486a3038a05f410980e303ea23d46a682608427211c217831e82830a446cb81410d52534c0e281df294a08144188a3b03ea3e5438b41418c3a156c312860908ce3b1c41884aa81eb03e40298641019e092c3a982210202211c07a8013294a28ec2d58319103a220447a949c81eb0a4407c821f0142014c32080cf04961d4c110810100fa1cec063812301ea09740a086c304260334071830f01d207d427392c90076487c10242138c82211c2d183270b8e23d4a4e83f70589050607a884727c6345415a8fb6824705f435194c708fa145446d938c8203121c253849b11b608ec10f81630dca0502029c0f9047602843a98221019e1cec09180530202084c0be86d9090e211c25286c7018e0cac19184df01d223d4162947908ce0932109c21f090e318c25286a30522031c23386ff09be084a0dac847267209ca080c48711b6092c24f81630e26343c11d86e70521014e06780f90ea6088446d884701420404b0380f90ea6088446d87c511ea033c07c80a10ea604042e182910246088446d87130476098413e805301d6005412082610e261c5c1f981b480a7211c2d3832b0b46014ca524101824603e406787530442236c3898847014208ec39d821f052223d4130827d04ca05f408081f51062038c022832a820303e43a9822111b60dd40b1823b0dfe1c4c1258279069e00ec8c083fb07fa16f4080879710990a0638983f3118509f615c82c1040a40b438b4265819e03e405087530442048c125823b11b623d4130821f05221bfc42384df03ea139c01d82652a86080468b83230f9609f4465426589be07d41a786ad05260bf413c88170502040407585cd002a247413281fa8503211c2d59343065509d647a826084e756741924241825a28ea091c0f9019e1d4c11088db0e26092c05083ef221e048c120825d908e07247858d1705363eda0dac0f90e26092c050900b0481048e46d83ef0e261cec091849f0481048e24388db158a0984226871707de1c4c11d821f193e058c25282910526048c071830f01d207d4964834f233a0812091c3ef158a113438b88db04761c4c243821f193e058c25282910dfe0984782812308ce06d4363824d1b8a171c1028869101643ec73e424d8522087c109c1f509ce38520dac0c7108e1b3c2fa804522be08049748ebf2a2207d43f080af0519048e10f823b05220a4c2438c9f02c6129406388470d521a8c0e286c7064e0cb421d83a3040a0d6c6a681f481f3081c472824b019e23f4130812302c603e4478821304ba1c4c1ba8005036a211c6da871705821f2440e41b58e2608843a6800b049a156c97481f5108e1a0413c880f04e62b2c2d081b5002a126c46042738c1a09e42d685c3096e087a126c2210e260984005827904ca1c94126425d82c6092c3158643049b36a438942138246092c47e88f104c223941038163043a1c4c8c0871307fa0fec110800b04f2084c21a8fe50fb5084e110800b08dd06c60028db482ff1f2409d86008283343c38941219c66087a07cc8f113a6092c39d8123019e2394389800511fa04840a080f882431cec47e8121019e239412581230e2600141ba81630a9605fc0d886a50d521f94388821f00fa1a04a6386b523ca121c10e81110a7906c639d80cf11fa0484091824b11e208843a6874b02fe2394389800506ea058c0d887f5294a0a9a0d8c1c504c206c40ee8291040a0e4c19882070d020b8c6c286b5003607d42488489043a087c07188b882ff152c03e88e511e208843898005049621d40b182610db21a9435181c508ba05fc053939d03ba0a7c14882050ff21bb429d821f2a6a081c0308d8503ea1744933417f8db21a9403e88e506ea28240bf418da256081a0bfc8e50e26206c4098edb065503e639d80cf11ca1c4c40d88130246058c125817f01f1061613a82830bbd05fe00a818d03160cac0f48d050db2282435240f98246033c4728713000a092c43a83751036205c4098163024223f4130873b11e2050400a8185049a)) (q (ReplayFast.packedGroup 6 0x8ec389821f04c21acc10e86cb07de0fac1f987170bea220c422860b06662e343c28731027a475a199c8450582220c5cf8ba91cf20e641cb812b00e61cac11b801509460cca365c12d043e08740a8823b0e2617d4096821d0e26306c09686b30e260dbc10e86cb06ba0874365871704c21c241f083df209a09ca384c23b040e32e42578151043a1b2c3e588830e5e1cec09e87091ae61fd410086488e131c5c83b8c23047a12ac349867f0cfa03447ff46cb9836182e441861d0e121b2c31f863b26f609cc00a83d3026608dc693873909f20b22096c12d161e501c5a845398b8e531c23c87312b3e0c448bd93ef022214e42d145e9abd251e4aa1441b9106187439284f1109d0c7631c870884a3220c1e7841a825b04b456b8ad51b7a2b8a096c74904a20fcc0968ac11b7a2afa096c6a70d6617a43b3825107de1d24441831d058201bc34394a5025a00545d5860b09be3c5218ec3f9063921366cb88830c72158c392860109e220ae099806089bf1ee40da84df0589202e23f80768fe70b041e784bd18764f2a365c7bb0f721f8436547e58ea2231a3f0c63f002909463a480390d6617a4128837d9b6a22cc43b874706f909463b3803911061e143c587310e66531c80382510372365c1d587e10fca542c173d54305ce07823f2c1b9160a550c17383872a511f8644187670f0a1cc4a6386a30db21a523efc76711060dec13987f50f8704c4300472994221f72384c61d0d964dec09146cb8f761ee400a81390b3e13c439487088bd31d2436587c31b7a2bc22edcdd10bb652946bb82390bd11f2e43c837c8f8736f45118a708e9721cc3a580288f471d443d147ad8ab611cc7c247a38a8221fc3ef47978c6a34b43a5d03506f91b2e3658b0284e7220c5cf82728247187409184f109f24abc030817f026647523a4cb0915ee466c863412397c6048a3a3c767050a1874397828d09e24aba041c0830f451cbe3f0861d11591b2e5118a728d671b2c35946d5908e550c10086d5085d1c9631c861d0ac617f20a4c887115a365c31381488d971b2c3928ad5177e29c2392cdbd15ae2efc5394705828a12f2373cad729561b761a88a728dab0c8c07182c48d972c2457b85bb09151af67ae899481e7221c60788a9026603ca35ac8872a9a1fd4160861d181e22a40998399272618ec8ec859e8d67098410f8713047601d435986ff05211ace0108d3305211a9e23f848a8be317c43ce469588fe4e92345d233013a41aa0bfc7f502fd19ce7838b3c8ce30ab4359400180021a2a337d55b094a5522321c4ef0e610e261c481390f5118f61b78a910c5a52c231bca8d0b82292a2facb7702c517c60998c0e8b9b146460d92c08b7b0dfca3e45a7a246092a2bed4bd09f50ac60de82b08aa3295c60d8a668a3353e45a844ff90863c4a266c4fb0e71130e8ec890c845b00b47cf86008293221c1168ed10292181225bc4c3096e2b62263d0351f6a22c207ac4f301e9130e43b862d072112de58b8aab096e2c62221c443052112de1fc912289632ba41a88a8489570cdc5b58260831308040c44491a21e545222ec0212251116627b85fc886b0084125821f02a244a410343f78f7e406411382fa87cb1efc2788736830f206401685fd030e37821c5c7c9078605cc8ac8447002a04e46c3438982660dec778813a86f71efc27c873086971d6c0e986948677342438b43359f321c5a18fc231272e111c2f89208863313dc2234313911a45ba182c5c70bae4564a528264854b171c13242a18b8e0444a5280cf10860c12146c8912b3e45ec00a87f50c7e17f2142c89109ee01548bd810080d301a431b42818f26273a0b9c7b902e509f631585fc84e709cc39842758f7e1cc41c4827389e20182132c1110c79097609b8692848312c400a40d181a60344020423f826647540b487f5017a13e401641fd8fea18020ddc517054105ce27b8730828701840998600820322143fa80f989ee03d631d85fc819f171c5cb40a189e217f2049c1330059014e37386e3052100de166834b01010086103824b01f21d4c1108053043a00dc0b1833511b6008444387e10e2e23d4389862d04761e1c07a4021819e03e43a98221049608ec0298021006e236c3898093089a1c5c47a810104c1024e39d80cf01f202843a98221049608ec029821d004200dc46d88f504c21c4c3e281630126187445681010e2e4abc3ce83d1028626d410f414388f6153428f84ed02833bac160839f027204ec00a81fd054a0a12080c1630f0e0cd46da409381f21d4c110824b0476014c10e803711b61c4c0b18787171900de07c87530442236c39d80cf01f202843a9822100a60084049821f04760a4437f81010c4a00dc3f088f5115a0984149814102e6004c254814282e71f844c187f51ae5050e3548713047601d442294791a2e06e40dd90171c62443c1cf85fb12450506422946f08f239bc063869f103a1fd41008d172112070a01bc0f90e2601d40298036820303e4389807500a60dbc10e873b0ea6088408087e1171a1c4a080c713171a1874456884f255e0d72049c8db0e0e231438986a508f611dc03a809311b623d438b836f06f61c4a049c0c7110e553422692af115a0e64260861d0c4e18140554037854e1c4a010c0f9006e1c4c03a8053004202843a982210126152410e8101171a1872080c7170e76) (q (ReplayFast.packedGroup 6 0x3ac47f88d970fe50416082814904be0b9c35e8b1285cf1bbc4968b75068e2a4212fc32f16050526073812310ee0524589862d0306229c62983ef07f21fcc5574149820a039c0918183173e0f3c15d8b75065a0d4c17a80c30aa20fbc25e4123879e220c30e879d02464f2c3958133299d048e1e782bb110618743ce93cb0ede04cc0918d271d6a18ec00a40e7801e039c12f814905cd06ee2b18b90829305240dd81e38af250a20ddc0390376166c0f18fb515c22b8c01c86f522460fbc0a2821716e9078e2cd831d03c61e2401c8db50dea448c1f7814521bd0c7601c8acd1b6a525424f8785159a00e42cd84c70c562e4499d94a5019a583c68b8351195a2ad216fc92d1625097e12f824d849a1c4a12fc36f01ce097c130828380ea1d0212fc36f01ce04141e486ef03772b7426883a882a7516c1a88ba081cf039c389814989622d4459c8b750e25039e073857908a250a413082830495041e00d82de81cf003c0dd888705760f3c073810f020e1cec01081530f3a0524af692272b19041e00781bb01ce0dd4a4a810f063a041c125912307de0d341f54107820e2cc40f1c03906c1041e01c810715ba489c1b68aae820f00e489183cf05760fbc1a694a117d62de40e28b6081cf0f3c15d8887066610b40f180e705e61a2c083909911723f1485594a483c70ccc21683cf0576221c296825f09821dfc392860503c50c761e782bb001e06ec443823b15c60c7439d879d0666052408794a5244e01bc55a431d968a2b8c229823b03760c740879495244e2ad41b6d1ab069b0aec382431d801e06ec199857906390cce1e782bb18ba1e7432d8149294a2e4218ecb4510ea06ec007842d063a2ccc5a2867b1b310c761e782bb110e039c179868b020e0d6c99d862b072106ee0dd82e7063a2c641978b12863b0c7419786bd16050cbe3779428863b32cc58442e784c2092c389823b0507110c0a8426593b22c220ddc3cf05760dbc0dd87130476169c1f783eb230e12f449e951c837706ec126cb0f16a22ce47218b1e837706ec120cae315ba08be1708ede837704142bc88f3125a3244539412d92aa1e8a082cb09163200c62bc892c801f04b41308713047600c41ba81630f161d0409686b304c21c4c007803106ea041410e8767030608140dd87671b2e22ac333865b0462015429a8a07103658120ddc2070e8e156c3b3888307564abc0dd84670a7209320ddc76702fa1a8a0c1c2bb079e31741c68534820b08ec0b1878b12a61d1c3a040318d66003c096823b0e2609840c180310e2e0a441498105033f40b4102410585221d9c0cf94c7020a0eac33381ba820b220cacf87310f72005438b83f307420f7c4fd924d047a55e4082419f8ece220c80394791f4e0b9c6cb83aa8063220c128819f298e00c41f783eb05821b520cfc76711061cdc02a917b1b2e550c1c383aa80631d1c3b38883200e1a8c01889e7297a1ccc361819f0c4a199c1a684fa833f1d9c102826105220d0c14987430875060e359800f0ece04b438982611106060c1f783eb07e6211438b8747033a0b042b68eb11b2e0eac62e92af1306531c23c8731014e0cac361887d241d060e10e836f0ece08ec389804306ba0a441498c1b01971c5c441861d02e61cbc42783a107c20f7c278924d048218fc4fd859f047a47b41c1842e8087306c3a3400f825a081c11d8713043e098413c86b3110632e40a885f5001e0fbc1f583fd07e60fec423871705823ac46cb884d0fe621dc021837502c61e2c70f873b019616b427380e30a6e0cac15894a48197156c43b8c491a6218bc307882c801f17d40968151040e12bc11d871304c21acc007837502c61e2c0658db50e2e3b0404c40cb8f164aa204cc8830c3a158c392884d0c72180422c84f907a208c409c801502760b241cb8283127d003e096815104c202640078717040a0e8c15589ff0521003e04c85f50d66220c065819f0b5a139c0c181bb00060f841ef8625045e003c1f18328845f19043dc84eb0a8e3aba007c843001d06ee0658843110622b46cb86250cb606bc40e94a5002655ec117857c835f210c40d836c8307032c3b78b9f1b2e0f8461d80c3035205a4782813d0f4e045c0c185f92b79067e04c85f5025a081c257823b04c21acc441819f037635cca5282011b8a07d40ec83a105220a4c0d7843a83b352944568d970c4e07648e141bb81961c5c3898207110615a411e81bb115a0e843e5831c801f0cbc3dd8111002a09940d180e1294a003c0c7432f90861ccc321850d1fa657a436b881d2c4a068c1ca431d9426421a0ddc55b2321067e35985f50132210c09688830ede2e7c6cb831d1ae65294100813d0cb21b4c82b81bb0b32163c26b819f0ced0c7639d8717108632e411d8261070208f409e8291095634cc3c2954f0d9d032e441861d0ac61c9431c841b09fe180427c8131173d026635985f5025a054410384af197208ec3898261063a09441028043047a176c273809922b204f414887a705420a4c1648239065e0e8429a40998e763554148404391060b0422a833309be45642eb8043022252941cc8099255e0f4c065864313591156421841d089a1ee425384550cb1176e102855b0e2621dc1c0823d06fe0aa440782a90cfa19fc2ad857b0f5a447c00d42519086220c15d83cf04a237442ed94a5047246622fac12d02a2) (ReplayFast.packedGroup 6 0x12600e9495168a4d8c021c87517bd0076443800f0006170c00487070b6a2e5c23d82c9255e1c1c24f88431cba396a001c009001e0dbc00180cb0086012400e812d04c21c4c11d871702c61f2c1f98c30825b003c00480030086032c0248f5d003a1d9c441832d042e1bcc02e86250a9a11eca3c851f226a13bc2c983210e32508a024c36f00920984141871280933d74024836f042e1bcc3bb847b088212c494f85b706a2583a024c7071eba085c9ad86f300ba3132021c0cb0012010c3b3818301023d7419882048087000c1b78009001e04b4389823b043a092c03a80430f8a058c4a98048825b032c001800901e73d741608887065a0f3c17a82f3042e030c29681dd098211d409f85f08197000c1b78009001e096c13087130476032c38b80f3003a566c0b140f38e26098438b83f304760dbc2d340cb84b6087411d87130012032c3a380b512a6058a065c25b043a1c4c001836f0012003c03a80430f8a2e34125804990ea0122021c21d171a010a00ec01d0ece220c3838845118a483c23d8477203225bc27d401d8c3a1d9c078872f11061c1c462920f270e11dc80c8161018e00743fa85f3062a3452024c0430c3a221c9bc95510c560fbc0798c5d0e5e0f44957854d08f6147c27684e90281010e35a80ca800712ac1b780490e2608ec10e83eb0086448c1258c1b00121d9c007861d0e5e03c4001835c81e3153423d814880870fac389800900860fac028c23b0b4e1c4a024d3b700a21f2c1948f27001201243b38883001e1bd435b87850c561cc439980f10b9a1c1c907927b08b625fc03e84fa81e3220c3b387330e62187439784f109ee094c00180610fbe3bac0b0815b127e06e4300818f241e204c07884d309aa200a028c049016a0144087cb4301cf2de45a8406b8ece220c9bd87331b2e3bac34183aa80a3012405a805106822b8a028c04900121d1c05a836f00a2090c03540b580121d9c0c1800f0e0e2314907847b08ee4abc16489e70a6901ae9b1851880a31d1c43b8aff155218b463d4049a97e01249db859b0dea3c9c1b7805105661e24a784051960e448c5844049a76e01441b7949500d62de4024406b967652846f1405186de12dc028887529e5014600780090e0e0144024806b016a33cc15140cb8e5e1a0c46240b59bbe2aa2035c9c10f123f7c58b95331565014630e888705760f3c9ad85f10f3a25d43328d270eee30a46bb801309fa167a024c2b31611002600780e700120144130871304760124035809906ea058c3c58125040a02d43a0406b8092014419b82608093014411d871304c2003c073800900d602641ba81630f161d040a8809902c619e4103823b0af212cc1bb804910ee156c05a8205101e21dc3c582fd051e0bf472a82ad10ee0f6c4938c0103ed02d61608099108e170c1e7834d0196113471d864111721684071830f294a142c17a406b80a208ec3898261001e00241f5823d00d61c5c05a8f9702c502d638987cb070222cc38b823d07021e14aa7810e80d7014411e83eb070208ec389800f01ce0024024887711661c4c13087850f16058c128810f10ba0812028c00f01ce00242bc888300960cb40358ad71eba2dac04c93a50b7e29440288dc500b22e7c158406b809601ac007800901ce0d440968f5d0962026453d80390f1602d46da8a6c816b012443b80b5069904b619b804a824705ec13641058ac618e42d04099813204143dd8110821f127c0e44105813213d499d40cb869a032c20e811081970d3420f841d002a22e42a4849b01c614f41f3848c8133127c68b829b294a04445c8406b95c6466c025c57929550126426876f01310026126836f009201ac13087171b6a01ac10e804906de039c3c282610e2e0fcc60d861d00120494102810507c20cdc61d8291069e07d2004c23b0f261e4413087970fb624cc38b90350c560fcc60d878b0f0a05440738009047a012c3e9843f029a42a40cb40098c3a039c0b1823b04c2220c007884506ba0a446b982930fea345c1009057059613240048676809708ec3c9879104c21e5c3ed89330e2e0fcc60d861d050240d43c581630f0a081c13c800f0966012c149835d020a032c0a3873b025a310421f814f0b66065a025c23d0e2e0fcc13c804b0b0a3ffa025c9250ab2052c3a883a5009611cc349857b0d3219fc41980b303a901ae0358b0300622c4a035c06b045e2b8a035c06b16324b2c5ba406b8af25424496806a820b220c5cf827300be213a035c6dd16e901261b78105043a01ac0918205040e054411d826101ce003c5c6860b021e04945c6860b02c619e42498279171a182c0b18219096630fc72a92e1114208f4160804907f60a2c133814d0766097a024c07f171a07ec45b83ef1d621f6c4aa86790c3a12cc36d82410092051c2a08b9f00c21f742a684f10a3e0a4c23381f703661a5a0fdc7db100e160c0fd425f8a0e1ca2120c7ef0fb61d843a884731771086603f88b11802308c3ed87e3187e4b842c1867103f70ed43f2412380d60414091826080d7041410e823b06de039c00787850f161e443c981630c164dec6cb862d10ee058c0a8823b04c212cc1ed8c1b18fa01ac3ed83ef07d6250c48782c10fe62114102857905220a4c0e8834303f6086400c81e901ee10a2082c10504810526278851e8247039c091887705760dbc45983ef07f2)))) (q (q (ReplayFast.packedGroup 6 0x884045834b0006002c110820700ce0dfc17e84b3040a1f3c00c857b11fa0e4c94d889a8033000c33c822104f202ec05c80b305b21d8434b89111292252c2ba801f0032379c1ab900903da0a5410d402782c6022c00182cf055e0ab433c820704421a5c0ec8027003d0766001880d05a224ec1104041818e005c0b18151040e0104045c6e1052101061ba816302a2010404541678abe007c2bf408b80060814110808b0006088433c8401040a035413c88fd0726059c2af855d0eca076441341678016354a06ac00b05c90106001820502a20884020808b8eb60ef40e9900e8083000c0a88221040a203438982af055a0104045846d08e6007c00d893a8117000c10288fd04c20aa411e82ab0e2e08840b388911bce1824306863904de041a013c75b004d0106005821d0ab21c4c1ba81630cf23f9404582cb0866156413c82a9055a0abc42580410b1611b484d80d48597002c5e1404d809a1c9c4ab88090a8611ac24484ba842304cc6838388820f158c31c85c30aa619dc30088fd042101b6001806c818f005c94982b1295500764ca8b14802f239400e8207040a005c06382a3026e0b2c1bf82a3059608f40a882a3043e0a440e88f930df2000c33e867f04420aa418b81d11aaa1d6408342cb8006002c2e388430442038c78282b31aa2183466d8260818f00741028151061e031c001823d04420a4447e8d5d05c1031e001801d040e087418785af043e1c2c1108017108a0b2c3d282e71f3617fc24c8cb5018e38ac435430f8006002c00e8207043a15641b78713040a054411082cb061e0c541bf823d055223f413090db0d9242547fe867d03a6019c00d43178eb6355218ac7a511fa000c005822104c22e4c66d873b0c1a0b6a187c2cb003a0874389820502a20c3c1488003047a088447e8d5d04c10b2e00e8021040a23f4130800300162e4c110401d91ca00740eac1d5151d007600b801d059616ec18a82a315e22bf40f38a70862b0b2c2d8801d16262c7c0f38a74861f21143d282e7192a3cda16dc7bf02e60dec25480c71a2e0b6a173c8450f7e1e943858f3712b2126410080c705b71fd470042cb856251f2159c6390ac61692158c8fd1eb9007600b801d0b6216ec5488a8d0547426438592fb2516181a00eca95214e29a200bc2a3003a081c0fa82b121ea087c102801702a10ac6001801d040e08140fa80b904420084158823d00e222d2158c01d03ea081c15181bf09ce06fc10280b900060884400885b09890076158801d03ab2c0c8e48a7280cb17f427c817e803b0a8c00e90f509ce07542de401d83aa0dfc00e876d14b5007600582b103aa0dfc1518843003a1d142de85ad09ce127c8d38104803b000c55c8a65055201942ab855b0c722e4400e8afa856307541bf8a8f0eda292a0ddc6390375075615181bf09ce06fc0fd81d48547000c47e82a304c208840a88205040e07d41db8345017234fc14842a386d64d62005c00300150a3e0a78c2a8087010c581428b92a6087212ec25d02a10a0e7cb8716834f0d940d380c3023d09ce8be868e84df158c82a426d990a29ca135c31b2955097e56281b484ab0c7c27b805484a709fc5048dc484a32b14295424d8ac6109c120424389f21642120c4590c0204e400a422f98ce164210ccb090b762bda0fdc5030101025e43b82fd086e18b40458c1b04de025c469400391ea000a0fbc50f09f507660e582da83ab1a6c42941c985760b1c39e41b9a2c2087a0d9cd41043d063e41e87b7025e1ccc505890b246a117ca6385e92119000e46d800282c31e940b0418383d205864219236829b217c389414b900a1fd20a3c4a1002903b6ada8ac9152e21945ef826b22fd02d60a2835b062d01ae01c8e071d39015e273947c80a32b0463a8afe8087322c539401d8b76440a007c47f28f9000e4788002801304e431f86008007003c004800300860984389823b003a053c1ba805111061d9c0b0835d00d601bc78a94a50d0e4e4c0a34051829e058c010878b008b015c148401d808608ec389801d02c61e2c1f5838104c200241be804307d60e04028401d80060024007801d01da0112021c0030012003c44b8043016a053c0a58ee3110605840a6818f1eba00e47838ac9012e2a5a0b0c14f108e05846ee94a503b221c4a3c414b801e002400180b5029e010c0c1814d0296063e5ae8ae882973d740a5414f8b861c1c5cb80c7029d060e00180b50086003c00482b9029e058410b810f02973c1c0a541618de601643bb847b28f1053e38388a30091052ea4a803915be36d456440b58086000c004800f016a03b40a5814d2b8e0dfc01c87cb0c462de4242414d9a9e2d420a5c009008602d412a86d9029312aca5540ed8ece220c2e1900b0e0e127c42185b50f72483c5cb810508f613ec80c40b58086000c004800f008a3c9ca95859b131d01162e1900b0e0e127c42186d328e639bca52804500f622e40768779181e365c0d484828087000c004800f110e010c3b380b5030601ac78a814706c64fc403786870f99051e3a387670b86051c1d58e791b2e189ca528eb1102a0da20a3d2af07a611ec4c1860519d903ce9968ab48087002402180f30012000c007888700860b04024867302832de41b8412d8ba651f2065c56300dd0126383849f1a2a550a021c4ab003a043c024801d292a2de459d94a10085) (ReplayFast.packedGroup 6 0x18e447e8a8b08b248b42398903151a292c1378df71d95006e47e801b0912079200dc8fd002e1a3400d8b050196431c57940cb95be07b431c819914ba09bc0388ab08037123447e801b04360d0406590c703c5032e31c8199052a09bc1d5836d0595006e2b18639091a23f400580cb003611cca3e8af509ce4ba4362401b801623f424680cb189e51f40cc86eb14de292431c826f00361e5476583f914d5006e00d8ab281972b5c70387c91d960fe40658aa8891b23f4005801708b212340f2c1e51629123600b800b11fa1164244c46f08bd12163d590fc88df313c4ca86eb14e911663af82110f9218e42b186010b22187c44284f904ea08c41648785073e0fbc765834484ab0954442400b80162d0c389843b91fa1162005c00b040a058c103871711fa03b219cc60908dd03b611083ad04c2035472383f31b6a013421e82ff0f420ce2005c00b001e002c00b85530e2223f407683c9843626540ec40edaa6e005c825947d0b5a0dac17083f3206a36d421d862b0f0a0a1c4019328801723f41a288fd001600a654b8a8b17a629a2005c8fd2a6e158c31c8581001652ac22980ed16762b7cada83c90051002e47e95370ac618e43e787232956114c0768adf009a002a076c0ed0dd629ac53992e903322922014c04d005111be42387bf0ac618e407c85fd140e13e42d580eb08de03a2239c6e925f911c637586e914e111be3d4893e88db21143e481391046004c288446b934e279c7d4445f95ae2f4c539445b968611665748bd31509114e55e8ac917a629b2228c73b02ed048e8c08da902463412220c60902ed10fe6c781f488671fac33b442d881635d207cc7bf01f10b3e3188ca482eb05d4167431580420c52202c8510fb6101416840ed9a121abc328400b801603b2214c00b138d109600591a68453002c6244003800608a220ec0031125106e00187ec8827000c424400d80060032048c00301210fb6005877087cf002c70843e1800657621efc0031231069600581a487a7000c35543d180061ae2014c00b00510f3e00587208793002c51543bf800638d21dec00b1a590ece0058c008757000c2fb43a9801623421d2c003143d0e46001851c871b000c28943898006520a1c3c00320dd0e0e001880086fb000c334437980161bd21b9c00b1b750dc6005955086db002c7de436380064dca1b0c00324290d5e00193ac86a7000c6db434f8006453a1a6c00b08650d2e0059452868f002c78f4345800610921a1c00b26f10d060019412866f000c1b9433380064dc2198c00328410cbe005846e8643002ca284269801609a20bcc00b02f10c760058c6c862f002c611431580162e4a187c00b1fc90bfe0058c2685cf002c35b42e580163912171c00b1b190b76005880e85b3000c66442d780162f7a16ac00b18f90b4e00588b085a3002c45942bf80060afa167c00b0bb90b2e0018ab88443000c11042af80062b9a156c003153d0a560018a648437000c58641f380062d3a0f6c0031681079e0018b5683c7000c57d41d980062c720eac00b06f1074e00183ec83a3000c3c141cb80062cda0cec0030ef505de005889882df002c44d416780062a0a06bc00315a1031e3ad84708177000c6458a8281671f240b9882e80131f24004407187f21622033c7a50e661c2c2a987f90fe24842020c4f90e71009e34d94aa803f154c38589a0802f000c00b801f02a2009c1b9823b0006002c11082070c9a0232013c0170af2010403388e906fe007c0a880170476081c10280270e25019e001801f02a2088400b823b00ce0812013c00304421d3c90080268083000c005801f02a2088400b823b0e9e081c02091a70119010600b85790081019e3de8260809b002c0b74041803e054400b823b040e0814001800b0e2608843a7827905ca4804013804d070208f41548179138e0102026c00b1ff236ec3b0404180161fbc14085251d29009e001800b04421d3cac7889b0e2e0e840018221004e0a442f7824a803f075400b801f03c5009e3e4819d0fea39e411c84c32725007e474801f002e00dc0138b390af2313a013c01f002e2dd45a881e714fd007e5508003002e2a6c54a8a9f003e0dfc76f85bf0b62292c54892dd1c6a2a2200fca95002e20a200dc01b00e1005e00b80c70033081447e8124802f00640638207002e23f40018205044209841c982dd003715c43d94017818e005c0a880190036022c0b1401b840a006c005800302c6007c103856f04422fac169889e803f000c15682af040e15cc110875b0d22007c1df82e2803708140b186790d2e07441484019818e054400b81630cf2081c1028019043e04dc36f802711ca006c1bf96110aae15642ad821d0c724ba40fa83451169006e00181630dbe19e411082790f9e0dd438980410abe157400d8bed0396209c75281d302ce18543b2401b80061f3c13c82210e2601042ad8559043a18e42ae855f0aae02e40fa85551f7e08f477380b901761d6c3ac8761003624ac0f98c5b05fe05dc06b40418dbe19e469888bd0d2615ec30a875b016619ac5f681cb0099009e36f8679004e0b3c34b4027840e20342bd86df05ae0b5487b401991ca005c0638163040e08140a8871300820cb41bf80270032155c2ac855b043a170c4238639159604141598fbf092e126c0fa80e9002a0d14806841304c100660018679040a)) (q (ReplayFast.packedGroup 6 0x195c79440ff893e1c1c68a80ff04250966383883481a7034c0f48037152d034e12c80d304ce2a44371882084cf0964412800b06c207a41bf832d108e07ec6a880e31e0a22e4562870d1fee403440d85271061096601b81e8849f158c31c92e884931f241e2831f1cf205fa0bdc31d06e603543b0406982f6253c4ad8069081107a60a080d380162cf40698a9a81f3002407c801483c3016c118876b06d2224418441b78c6a100c6524135908235c400640a18ac60282069c0371e0d02f6415924a815353bca5540918a060d2410240198f920e5c05492b50272125409d400b8016024400c40938762184caea40918562002a043c75f0f521fe202bcbd302cd002e472800a805353f4ad9401b892e3ae2005c0170016207c3ff803906de0e041ba8221040a1c4c28d80eb11fa09841c982570e0609e4110868d0f9e09d4159801b0e2e16b40fa83f3040e02e406a8db30af6008428482490e461d72005c00b11fa00a40f38093154100a647e800b010e23f4014805700160f24048860d28fa16c41e9409195fe198456b40878442034c102402980ae00a4005801711fa021c04882c5007e02f41608703100a21142a9818d09ba107c8184091810e23f40148057002e002c04880bd817a08840cb8204817b11fc9ac40918e060b0442285530bd617441068603031a037c20f842f065614ac5c28135102e23ac05e8091176d063694580e4810f015c47e80870016063431e81b7001e034a0dbc333183607620c6c05711fa021c2a98057002e00a4381800b0c7a104c1a080d3831a0982043d3b70e25015e00b80290e06210c47e81e10c8a021c0698cc3058a0b2400387b500ae08f40db8220800f107c00341b784c207d466c820680af005c01481e1010e1c0c08b805681a7005c01481e1010e1c0c08b84e728fa034a08bc5530b86127c98b40878c8a01e438188430546171c0d180e10542168c0438f05036e045c91b8d0d02ca10ca0f0c0170e063284421928b002a2754517900b0baa17b400b870303c21dcc23e8f8283c3005c0e9c7030c521fe2014c00b0052088410288fd032f09846ff8206830707d42738ffa8127024c57440f7a18e086a014c8fd0052079c5508ae90016024e6ff8b0e805323f4049802881af1bac524409391fa002c04988fd068a002c47e845f189e1bac6ff8a6e812707b45828dff15bd020e03d8645159603ac230400b802e002c38180d7040a1c4c04187c904ea23f40cb8093043a09840fa807b0c7e04e44bb823d058209bc226846d20e6074c44281848107035c04180d383ea088410286470e2d020e06b8205010605ac110871705561c4c07b8207117a23f413083f3224e40d40c18db48107035c1028717002e002c04180d30c12064e47e83908307311c2948de481a7002c94580d70e26005c38180d303ea060c11e85ff032600520c1d1190ca2060c10e4193802e1c0c2a58ca10c76087488c823d108a415c8eb86cd0402167c25181310eea07845db40d381ae087c005928b040a1c4c00b8703003608740e982070ab216bc06980150bfe08f432881e9250a48dc243908d102209f42c340d3844203e40108db281074a2c1108717075a1c4c38186ad0d1a1f3c805821d01ca08f41ff8fff0ca2034c47e826106f2107417f82670105039642292e681af005c00580d7032e005c13a80e4830b04e431f87c90e0600242cf881308c654d4643875f00cd024e0cb82750e064a2c04981d3030a187c442877d076a064c00a41d38e06204c3fa8cc70755061604981850e0618ec1d14093a5161c0c2a981d304b2024a0e9c8130bd6074a049c55325161f24381803f09ba54d4235877500c204cc04983150c01065e47e82750f921c0c0cb80790c7e04e412783ab0012164430f839c849f068c09c863f00f61f2438185530ba2180c401867705921df430d888520e6107c127828909fa16449ce87f4832f1c0c9458197076a00540e981850c3e22143be81938532064a0e9c813145e1fd20c2d28b0e0600542ff88fd04ea1f241d181850266024c8eb908d102a1b4473b8a0b073d0616381877d0bbe06142f6829904e220540e98396876b09d4381807d0a9618ec1d583a304b31dd4442424f84b2093a1d5c8130fea19241008ece87471f2430085fd02660e720cbd28b0f921c0c2a985d10c06065c40995350eea11ac44280611006024c18ac63b09f9065e2f5819684eb1f2438188430c72158c650864f032e04e400485110c3e1e943af8274832f1c0c17b86f081af035c9db80d7002e002c38181bb00362bf453385c128f9035e00580d7296a005c38181bb003618dca3e40d791fa0c541d582af03b2035c19983a3206a36d41de82ab22fe10f42948933032e364414a419781ee065c1da821a87570c5400588fd002e003c38185530683412ca3e82e107e645fc6da82870f0a464c6d94315862a002a00dc5631086171c00d4315802e1c0ca3e81e58ac606ec42185ad09ce006ea3980dd0565002e00b800b00360884102871302c6081c47e826103ca08742ac9011047a0c54137c2c10f921d7c1088285090a113400a907319da22143fa800883cb006c11088fd04c21c4c102800b002e116418a41998f9211ec23b92b5249610b409994890275032e37686811efa19ac091401b803610ec5a1401b80362a3c912801b055a2a5c547800b002e) (q (ReplayFast.packedGroup 6 0xdc0088f5d002e32145428a7300c6240c524407f81a601fc04c80111eba005c34680370d5a03b406a809681db034c01b807f0132005c8058785012e1bf453583f906d9034e0088f5d002e00dc00580d316a2108ca3e80630431035637d8071154d034e457807f01320edc0088f5d002e1a3401b86ad00164d8c0fc8ab480ff01fc0088f5d025901fe03f80111eba005c01b800b012e1bf418d8a7304b21db4524407f81a601fc04c40d380223d74005825b012e00dc00581bb06350266008800b15c6025c37e8a6e812f0044a144037802200dc0468825012e065c110407f801637fc5844037801600441ba80970476058c389878b006e025c1028011024a025c389800b02c60cdc008820506ea081c07687170132025c110801104c2058c005823b0e2608743c5820504f20dd40bd83b300fe0c5c3f740998582081c110801107260984102800b02de1ecc6ff87530c121f2431c85630132032e27c85fc8133224431c80a1049a05fc0f081db1e85025e0088f5d03d102464818a5c806f0fac168401191d2004401b8091002e00dc065821d06de002c04c801106fe0d740698097040d032e04c801106fe00dc00b828f012102664748037002202441ba800b006e1c4c00b816300220dfc11d8221035a026410e835d12a61c7c1d092b504521d4c7484099801600441bf8037013102e6251859281334b741ae409181220a42008c8e90021021673f80f0802300dc102822100161c4c008881f06de0e041ba80cb051e0a440fa8085040e02e404c875302de0e84900840b058207d40dd85630c721f2410f84e71ee200ec09c80fd019a044a04cc05501320662042c03700220dd41b7838101960a3c0fa8291001608ec1028279044210dc38b820701aa02e46ca84c50c1a18543ab81bb0ec2087c2738935007605b404240cb8022002c01b823b040a08840a8874f052215e40934011801600dc389823b040a09e411080cb002e00441098123043a18b41038097047a05e41694097806e1c4c005823b21d2092c316856106ee081421b82fd108a0b04205838d0f0a1e4c3c891eb1836025c46985af02d64acc10f41e1912248c2091c0370426004400b80cb001608ec10281e1040e08843898279024608f41f682d30c5e18c413641238e26048c0cc41e1806e1c4c00580cb002e004410981230476081413c8221040e066411e8179855205e40bd828083330884103860d0ab60a3c0fa84e719c5048e42182210e0e170c24f8c39114616d4a3986d30f0a11eca5292b51daa3a22034c425040d006690082068023002c01b871304760814008824b00d208741038317024600dc3898019043e01a410e800b04760c5c14886ff002201d41098377049608843a984371a5218d489188d304d21f5a00cc037040e01a410e80cb002e002c3898011042608ec10281fb0c6a18cc00c823d07da078200cc7070f922114160840b01a600fc00c8203088a465200cc19908160b04383896500323aac35141fb806e002c38980110b2e092a091cd290c6a048a0f0c27904da0882091c27904de0882034c0cb006e002c38980110426092c1108753047608142c081bb043e0a4437f806907da34a489184070a4621ca034c58106ee09e41108437040e34a4891817b00d1004600b80cb0f7e084c11492b500220a14059844704aa075a008c229256a1efc3b58f3b110a06ac0998169047e0042065c00b006e1c4c11d8163019608744a98037001608ec38982070196078438b821d02c60cdc091821f03f6087410f823b091e1b943c58291045202f46f8823c8453186c3b484f1050a0a32091c037040a002c11d8713040e032c0f0821d02c610dc114824b0492014c18b81228493058c34082a9069908a601b8205001608ec38982070196078438b821d0ab2058c3c5833704f20a44029809f017a08f415481f107da0f9c3428c5b01e30f5435d40bda56a1f2405e82310859027e30d80f08023475484f8011013e349c07c40f18ed203c20f0c21d04f208840c1c1b702870c5c22540cb806e081c389800b0476058c19b820504260a440a1821f019608a41038221047a4b740c140cb86ee00dc21b80550196092a02ac6390142017c02a876b09f213dc22382488287002c01b823b02c6014c148821306ee081c389878b066e081411084370b86050c114823d03c21d4c12582d31d961f54318879911a50786005840b03c252945d58e7919da3c541e3860483c32244037414386ee002c01b823b044210dc0a1875304961f54a2f8122828702840a1831900a9050e2b180a1078a0782050c8910ac618e444280a1028508a6110871304f208a4317863104df10a4136c17b0fdd08a61148712842700dc005835c83f726d4125404787de0b4201bc8e9008e0ab401b80470016020610981f2808f07ec023800b04da2a6c54880810dfa2082136c03703f5099e20182ce83f7011c096c00b04b5034e1af8845035a307c2b5871f0f92071c95a82010c36164c3fa80f4808f002c069804706fe00dc0fd8aa125ba0a3c1df8a88808f011c133812c808f002c0698017035a09ac2e38843008d04b6005812d0016034c00b8843035a171ca3e8219008f4264383900b093e011c2da85c9282e275423d835705b2120a133c2670eda09b2133cc851491084e642816680c71c1c41e80632016127c2e58ccb0f82) (ReplayFast.packedGroup 6 0x1b347e9849d09321332035c05104b6002c035801d02521c1c04480511086127c8058e6f0a5e01eca4e853b01fe367caf481690836550c73d82c70b96277408684e080d7014412d800b003a04a438380891086127c80586d30f76505c035866d21aa493c84c82c680d700740948051011209645b38c8500d503060058707108a05043fa820103ba48d476280c082d306ec00e414180161efc6b94089801604a400e805102d20504044825a82d3002c0b48051003a06240a0800b033a1c1c1ab84b91192333412d849f106a4ff20c4c00b02d2007409487070ed61da43368f8900ad052e0058359029635ca0b4c00b003a05a402b417b80160d6415c88450f7e019c56286190d624ce40da9157040200ce00a87f50066062c1214173908a06220b4c00b003a00bc15c81290263002c38388c51f461a92094c0510095019e3df817280a32394005801d00ae23f400e805105461ceca3e82e1238a0732028c00b003a015c00e88fd02f6154c38582a300a2019c03cd5310015019e793803928fa0b8429f81cd29563d442e282871a5e3b2a028c00b0ba2007415188fd003e05ec2a9870b00a254d46d58fa50c0601840ee806700f21824a3e82e11826073203cc00b035202fc33b8079053e1fe494580d902520464175816880f301f403c85d880cf221440187f5026218fc31d822d25160054408888a80a3019c028829c80cf2214a3e801d05c214fc033867703464a2c3fc82871ea207368728ac080cf18fc94587f9050e3d442a2401f8aa61c2c3d28067051220447cd801f0bda16520cfc3870c1a547a0ccc3a102dd05ee005801d02f6015a0cbc8850c7e2252028c3870c1a01445874165801621143858959040206347cd849900660ae43df87f50c7e1fdc0338601174e0594683417b8016007447e82b9108a154c38585d106b60634402807903464ecc06f8e2f023219dc05f86090932180c7cd81a4828309dc02b40a9aad24f7202bc3dd28f9007602b801d015103ce005817d10d901fe10c93a4803b00740bd806b0282015c62a8b3c803b015c12d8057003a01fc0a080f283231d845fb408980160d640e6808882f723a400e410f8b76086a03fc655001501ae5248a73120629ba02bc8e5003b007403f82af00ae07b200ec01d00fe01ac5698ae9074e0854587406b803a01fc0358f4b159101ae00e807f021e01ac5e9931f14e505e645c8c36821f44ec627406b80fe114a00ec01d021e00740358141167905b658285bf14b901ae00e8c4f009b1bac3718a7e803b01fc00e8b432b8a2c3c4308ae9049e2d2a00ec07f003a013456f8b05156201aca9c8b1480d701fc0268adf15920e9c582801d1e4e18e44f2843d218e51f4304819115e616b4915404d80fe01340b6846f00d505b600e804d038201fca70816b0f0a0de20b5c00b0ebe1efc1bd87312bd220743fa81dd28f21a9438894c6809b01fc00e8f27007216040b5837923020bfca4987a11c4601320b5c07f003a3c9ca7080390ebe1efc31c85630b020de417382ff0f0a1e841bd87330e6221cc27884f702d6005495f822b012322143e18060803b01fc0b68adf160a0074127809082db05b40078c4f0dd601fca708039010e29bc536938f1b69021e00585530e221efc3af809f205205c4352847700c20774af187f50202159400a87f1010d05b603f8039189e1bac0738a6f14da4e3c1f98eca825b002c3df809f127223249e9840f0c3e05640ee81fc81cf158c3df809680ff01fc5a188fd01cd049e00581ad06ca171c08e407f91fa01fc12d40d58c36017406a4125824a1efc27c8226824b002c02d8359068e0dc431583ef0c02120440892df0d61048e00584f907ed03563df80d509e2013c79d8310809f01ec31d804f0b3d044e00580d5119101fe00594e1189e1b6447e94ef073601fc00583591cf603f203fd47d00fe1b8c2e9410b8bce29fa083c47115e61c0453d40fd801652940768359108e170c565803f0d1e444c23b85a10cbe136a076c00b194630aa069c00b0c72158c1ac824f002e4b24069805d07ae187c207809d2bc638340be859f0f7e0f442798e0281a7002c12783592592005c42382b90c72232430d80d306e20fbc19280ed01d103c627c813081db47b4276859e81a73cec06940d580be1efc79d84f12499034e005805f0ac61efc278959f249a109c0099479197e17f204bce0d00150136026874a80ff002c58290bf0b7e00bc52e4049849e1efc024810700e3187c68340498f7e158c42385c31596041415987a90936125c49f80e8802f002c2b188470b862b2c889810480230b34005c07f00220814092807f044200441c9800b0e26095c046400b802201fc1308221002e22bc005836f040e08ec102821d04f20ef418b83b304d900de3fa80f8802f004403f8261040a088401b86ad00e201fc005809702be08ec01b801705221bfc06a821f0e2e0b04024409780fe00441308205044200dc356809700e308f400b868d00e1025e005807f047608840088261040a0a4404b829301aa1c5c89383ef01a50356005807f047600440cf826081a7004401b82c111221b5204bc07f044200440058075021501fe0088f5d00fe002c54d94ab0dfa29a203fc00b00fe07cc04b80998dfa059a03fc0111eba002c12d809901a601fc06a80970df62bf45758dff0119035603f80d30132))))) (q (q (q (ReplayFast.packedGroup 6 0x7600e804d042e00440268031011a00745b5818b0106024c05c80c1019d020e008801d009a00c45b5818b011a020c05c81070183023c0c7408380160074026812501062dac15c818b0062023419687112a6a54c4689854e817300741968083009a2dac01881530ace002a041c04d0062023400e818b01060494306834a81072394018404d91d200c600e832d017200c410b8b6b0106013418d815300d7002c15c806a809b053c041801d00622dac10b804d0172024c258803904b2060494f93a50dfa29bc1f9960f183603020a7c031003a2af41a88a6c8107007401880b90126033c0a9801d00622dac10b832d01050136005801d00622dac2588217017201341f1801d017200c42bc8152824b1b7456b4093a3362b8a026c18b074a0d4425a4031801602e400e832d007200c4026815d036a3d3404992c9024a06741ee814f274a1b6418d838f0dfa07e430690e91a3e34ac53e80af08ce2a1c20741f980161fd407f8141108a0ae438383630fa207e40e68ac50c324ce44f541f990aa002a0a7c00b003a01347a6819d00620f7405c814f0915067600e80b9009a024c0ce81ab8dc64bc20cec04d03f20672092ca7306aa295202dc00b0fea232449c805b0356187c20787c7024a578a0fcc00b003a0cb4018804d259202e40498f4d019e4e9407e84e6809b002c05c801d009a00bc0fc82051b7a084e538833f154d08164be8a72835f002c421893900c2077c179881b103206bc48b86410222440414b845704c63cec24841f9956a0cfc53f406d801606b40b88e7b0b8e069c2828f3b2bf1013605c804d03e6059c37e80ed00d901360058031023e0ae405c801d065a0134128828f0d4e07362a38707093a11ec344404d817203b40e68b43163e013458741cd817207e406781cd274903562a680d50c360d0c31589c4839b02e401881f9023e03b40e6937f07b247d406a95c30b62266c01c81fd924e07ee133844a83f303b405c8b3d16122c64026c04d1259047e00582b91192016c7c440cf809a4bc2018c00b017200742bc803102ba105c0f4409394c20d5453f4031801602e4049802f1016002c05c8093005e04f4782801d03b60cb401881ad0b8e1fec0678843024e047c28280e103f2002c00a915f0bda3074178845683f3210c09e8641094e1fa44b786cd0b42282c241881707be1102049c0b90af203b438e80ed017215e4049806c809f019c3df84f703ca0f841a9804f0201024e05c857901264e920f2c7b90f7e13dc4f74093801600c400e832d05720944076847f0a92073405c83e90b5a148403e81ad007207e40f28997012507962d883668127024c83b826708961fbc58180c703c907e60c386770c12069466f873b00cd00c600580b9003a0d3c018837d01da0e6c3c08a43071100c6018834e83d306d42568355096907961d78cdf012618443b0411987122bf205cc01d017223f45b540d9801602fc06c811883c7291c00541db82ce0cfc16541a99086038406e928b0d9902e600581a9003a0cb442282b911fa085c0ed870300f239ec0f18f05017214ac17b82b50346066c08a877d00c202fc23c8daa8173002c3818e7b057221143d7949d2b6602e419241e380161c0c73d85530ba2063430181a301be02fc08c41db803a23f40d481e3042e06040c584b1007207940ed410f80160ae4a4e863b09ee0c8c96b810e83cb002c15c8845065a1c2c2e885eb031a201429581a301be0fbc08c80bf0932584c36641e3801623f415c81a9003a0cb410b806b9fea09fc6e2949d1c5e0804a5280e3108a302c03541db8d364e920ecc00b0572097a0dac16706aa0a520d4c01d11fa2dac47e801d065a085c04181810316002c00e819f042e0cb402b93a50db2041c3758e7b2a6254d45378a6d00c2030c0d481150b2648a4040419f94f60d4456f4181a53e16c436e82e08107002c15c8253108e09fc0a280e30b8e545c179811108620604a2b85a50b46030c198808309960b641ca419d86d64e920c5c2af06a2059a0c3c63b0fc10576542835514cd043e3df85910bfa057475940818e2239ca02bd2932749009e00588472b3a186200ec0270792009c00e81e3021e323c0b3401d801600740c380570101061e01381cb030e2dd40f9418791ca020207bc78506d902060138081004e061c0f180f703cd061e013801d0e16086c4ca81d9022f0a8c08b405190a2378a013c05104d62394028826b004e014400e87030246061c20d818b28f9063e0cf81768317002c98385ad08fe529448b94728313002c38193071b56531c0c44187804e014400e8703030e51f20c4c70300f222147d28dab0fea03fc26c863f032e167c03084790005061e0f2847e8197002c30f87bf1f12069c40d95e90cba032a0bdc00b0f7e210c2b186390cea245c0bd95e90b5613e4117417b8016210c2b189170b8e04120b4c2190e7e173a0b0c00b1112063a094ca850e022bf2091c70300f21e944d38fa920523f4c4bf81611b7e1b42054c00b06b20ae440287f5108a300c99c91570c0218fc054410d80160d6415c8843064e300c2d584151e6103fe6b9800a804f01440134089801657a427c812307ae061a035c00b028a37141008c37017e5442033c00b06b20ae40bd806704a10146028825b00160074094806b00af018c02b407b801620f404687070f6e22240b88eb7246a) (ReplayFast.packedGroup 6 0x5b2025c21729c1003e00e8891001e3d34a70400f80e610b449e822a80172244206823704990026007800b03e602640058009031652aa005c009001e002c500804b0db2018c007801d018600e44228579011e099c12180b50a2e1a8418d868901ca073471d852a811f012c36c800f003a15e413586a308f60c6a025c009009624b4373404b8096077c005842515fd012e0048149001600740318845016a012c39f873b011e042c135811914fa47d41a8947c823322448ac94171d5a0052085c04b0e9e002c00782df12e5023e005800928b5018e031800f01e501fe197808e80c7012c005800900c606045b8819e80c7002c007825a8097002c00782648017003c004804b00fe002c18d8063057d002e00e80c30b8e01fc005810a80ff003c079801d001e012c03f810b80120522005c179001610aa079c1ab0215023e0c88d3c80ff01fc079404b8012003c02581df0b8e003c00e80c3007201fc42381791fea038c04780071e0a108461b811b022202bc2d184a7069e04642dd838283bf003c0468009057d012e5b5804a816b107c0ef40658f920192005c0b50015069e0d3800a84e3163400541c98392002a137d479001509b61c5800a84d714cc005408f84fe002a008c011011d0326064800a84d31c3c0054267a49e002a131cdd1001507be0f7800a848b0914005425f9f4e002a12cc4b90015095613d800a84a72324005424d9282002a124c40f0015090ea90800a805700ac005423f88ea002a117c71b001508b6282800a84574f44005422785d2002a0b8c17100150896336800a8437186400542199a42002a10ac7fb0015084eaf1800a817f02fc0054205abd2002a0a2c145001507e6983800a83db533c00541e787ba002a0cdc19b0015026e04d800a83bf4ecc00541dd9e5e002a0edc0110781074e65e800a8397199400541bd96fe002a0dad53b001506a6922800a83434f4c005419d9272002a0cacf890015063e964800a82f337140054169a2ee002a0b3d1af0015055e5cd800a82a745e4005414f9cf6002a095cd87001504a61ac800a824b0ae4005411d85e6002a083c2ed001503d617c800a81df0bec00540c585ea002a061c2bb001503061e5800a81730f3400540738786002a02cc1df001501360ee800a80730d6c005402f86ca002a007c8e50016002400e802f001e062c01c8703009a0f241518f05260e02e201cc00f02ce00241578bd303d9003e0048039001e04a425894aa801f002c01c801d005e3c1400480590db2041c0268b6b260e02e4007402d8f9201cc44287f51b5600b4466822c80b30074017800900b201340a440b980161c0c15d8ca10b8e210c3d382a1294a06a45be80bf0f6217b40ab877d03a50136005870305760d6c2998845249e1dcc02684d880b300240a4800b0072007415d802f06b614cc3b9869500b2094c6e288471fea001c1799203037a0fbc1c294bd05ae47e47a082b680e7002c3e4875f0efa0f3409980c3057a41aa01cc02f001200742e8855300e6116c00e8009005e17442a9803900e7002c0188711057601e4301953522ee018406182bd00e616a494880b901821e945b98665102e2e9a060c00b2a6a45dc3888079246a033c40886648173002c8bb82bb1c724bcc91a4077801600c438882bb02e20824067953501023cbc3d480610256031201cc03100ee002406080b9017646842a9871100720bfc16b8785019e4e3c41c86eb167600e41ed92010e9a0ea2067c00b11221d7c24281712bd503068d083f929421bac53540bb94e61bac58240b9803a00bc02bc71100f2015c041c885005901de017801d001200c40a4405780161f2438895352a6245dc030813301860af43324031801654d4299402f801200bc0e5818b017500be004802f0d3600c40a4404390860c12018c02f00621a6c7828057274a002c422835b0b5a11fc0ca8dc501c609fc021405780160d6c34d801d057600e402b85c700b2211c7fa80e304fe001c1f781110b46281c5ee93a51d962f8c85f87950b9d010e1008f311f6d00be0178083001201dc05c8b6b0c1a010a041c01d00ba01fc02bd2930012015c9d2407f80160d6c15d8dc5108e3fd4071800702f1015e0c094e0805f0024017805716bd00b600587c9057600b202bc02f003a017402b402f8012020c03f800916d603bc151802f189d02e60bb80938e76007c3a2402f805e16c4953402f94e61bdc581402d842200bc0164083803a0024127818129c2017602e800a80ff0b0c59c4077801203ba02ec70b108a0634026c41f276500c659c8afd23622c3a016c7f5005a03e42788836805f002c108823923aa45dc3b183e48013002c00e82bb07860d940189521048a0bd402e80bf00120234473888d1812104409f89410342113c22b400980160074004816703ce23f40f986fd03de076c62740098016007447e81ef005e0c6c9d2800b003a00c447e81ef005e3c140d6800906ca16b423f811d009a05a42128a73161e2bac102908a809b002c0708f0506ca548402e806d1e761ff40be400980160d9400e82bb078600c417a8245017e54843e487f5035a186c00480f5088e005411289408063007447e803100160d941e1808d111a30242088941127a113c17d8457018606842984031801623f42bc801d03de00bc03f803100ee16ec1098b7515e100c6581820516e9)) (q (ReplayFast.packedGroup 6 0x3e0048291010e10d4004808d0e2623f41308071043a0dbc10383bd010e092c0a8800f00a2005600e806322160cbc38a8726801f002400e806307de023438988fd04c200141038087006a1c5c3e4802104960544885816f034a1c5443783a10c121484310812b03ae24f400782030029021e004801d11fa098403880050096059438b9229000a1e9416d4071801200140488151040e06ec10f80b5052202ec002856310861efc03884a5010d02fe8e2801c816b002400281bb043e158c0a88207016a092c0109129052102d60a080048123002400e808d11fa09840028091043a02d41f580bf0f4a012c3df8717018e088c9148732818f007400482610e2e0e9c2b481d4817f002400e820704c21c4c0a8824b019e185430b910b00c6031a05ac009012202d447e80bf086a0a4205fc00500722114092808d0f4a012c08787bf1e0a14ac25f80df0346066c08a83271a0e08041bd80be816b00740048091011a0dbc47e82610e260544002809300ba02d412580c9019f069400e40c980120074103821d011a185430b800900c600741308713014e442c39340c78e4e029e00482610e26029c42f40b580120074130804b0055017600480050e1608942e8884500720174402818d0e2e068c06c8db509323a02048c00911fa054400288430546093c2b185c7043e04dc148810505661be425384a501c203749f782a50d8e024412580211e2d0246002928b011a012c3df893f257e0ca433140718f7e00143d285630c72210c2d586d718ce282c30080710e65021e102881c81032fc411e403d8096048a01ac1cf003900c65f8821c800b2394002402ba38a1c5a002c00902c60dd43898035006200f410388fd00560874316800500120484388855311de033a015c009003a00c41038713005601de01092008057002447e803d006a1c4c448875f090a01bc105823d07d60774015807701ee1cc203bc00902c60a4410f86ed047a07c42558a07298e1aa40e2843f294a04442e385a301c2051c9f7402b806a00f43af806f11fa1c442a99535010205c403b816900c20b1c0154005800a0b4a024c0730252055c0f780b4807b002400e8031040e18340c9403180121c4c0b1803d043a012447e804b04960014340808700621b0410f408780120532018c009006a0dd401e804900961c4c0028031010e011c045c1690f9204ac099809d037a0182043c5530e221dcc30d847b010209bc3448f2d02fd0126004871306ea1c5c47e8261209a002438b88fd04c203243df80350ebe00f4389837502d61cc41bd8813038213c404394c7206a097c137862b012100f600e80090e260dd447e803d0096001442d85e0807b002447e82610e2e032400488fd04c21c5c073888e806b002401a804911fa058c1ba8009043a1c4c5c6800902a21c4c130801d22161e7c3d080c702ee00f41dd808a818f007403186130c221d84004821d0c5a02da045c009003a018c10e80c7077a1fba024c00902c61c4c47e803504c20124025824b043a0ef4187808b2a1a1fba045c009003a081c04581a5003a018c30a86170ec1022e00e800904c2442c0a84035801223f4130816302a21c4c0458291040e018c00e86790dc21834200900913c200d400e83bb0079022e0048581009223f4130816302a219e4389804b01e6092c1fe83fb1b5221cc04583ce81e700240b1804b10b101260048049052223f407981508093002414888fd04c21c5c0248438806b00d439340f3840e002413087170722002400e806302c61b8433c87130802087480489e10c2e1d8407986350c661fba079c0090e260dd481a40498012007447e80f304c21c5c0648049238a304c39d833881e70074004820701af098498f8716819300243898375036102ee22e824a81373df411e4063801209e200ec009044100364aa9042801300240068f4d00c6079ca3e400d801a018c00481e702160072006c0630012079c006801d842e51f2006c00900c6079c0068f4d28f9003600e8063001a1b6400480c3108a04a460f88050135029e1de885080c7029c004821728fa003405d800900c616fc06b40a7801a23f407940a58f6e030c8f580a2800f023409a856d000d020e41f94a50431001e09a8841084222340618313226a029419596230192029a001c70300f22114061851b037e107c07580070c8a07e42ce832b1986529400188eb020e0bba006c00d001252ac0418f4d0216085a041d4ab001a002410b832d0012063c00e80c300e603147a68157010645f4408956704d1042e00e80730012211409481570492063c2678c1e81731c0c3e480c301fe1fd4026820103f234545db800f20ae02e471d83988183211438187a5041a40a42dc86cc8143224407f87f50402077202ac8910186015405080c1046246640f040e58fea08240ee40db82d22244061812b072e04cc70440b58492063c139409980be01640a9406f9122039c03794a50d0e004c13781f722f5020e00e807300121124124404b81060304025408f80162244061808f04da03e406d888503ca111a025c891018608445e28082801b0034004804a811f01cc44887f50472475473c85fb121a111a025c1e72749003e09c870b25224a148558499027500360258009003a003c0068cea8097023ca55800903d20572007c00900960024007408f801223f402540638012) (q (ReplayFast.packedGroup 6 0x8f400e8063000a0b940a140258006001c3df8125108a04a40278ac504a2086c99c817322ae00ca010c1bb000d007e00387bf03ca040200bd1c504c10056130801502a1002e3568007801200740038027040d001e00180050012058c00f821f0dca005c003823d0016098439d8291095605f414981f124ae1a9200fc00300120074103801f0ea60094002800902c6092c3c380070016053200fc009003a12cc1038021011a18340bb800900c600740028017000e002c058820903ba0084041821d112202341308291052612ac0b18053040e08f439d87570eaa00ac2d9802d0e4e007c014913d01f634f200fc009000a081c0b187850f1a1e3c39884e5003e1f6a016c009003a002c130832f040d00ae004801d000a018c148816300a6001c00584ab0eaa1d5c103823d00fe0982014c00900c6058c003823d03e2002c130810907ea439c35d80850605009e0108025884a0232010c009000a002c003810902c61c4c1f5878b05a1007e00e860d0ab605d42f14007803a002400f808d040e18340bb8003003a002400f80170e761d4c010871700de001a010c01d0012002c130801f011a4c7c103401f80120014005826102c61c4c3c580450006002400e8005040e058c389878b06ea005c005873b0ea6007c10e8021171a00241148285089a036a010c00904c21d04389401f8006007400487530e76039c03780d6802f000c004801d000a0cdc04681510e9e01a200ad1b30e2d0046034808c801723a4005400f81d2009ca5284a08017002400281630e26005410f86e5001e08f4005824b1efa0a42005c0050012002c0b187130f160dd400889a904390046001800500120cdc00a816306ea087c007817d047a0a440f88f050dca1c4c3c58011018601cc00b8047044d006e017806c802f005c062806d0139005e004821f065a00bc0fa809d0076386407a400f8012001400581630e261e2c153800900060cdc09480150016003c0be814f294a025c024841a801f000c00480050252002c00a83370e260dd40b1828b00060024002801d00c6058c103817d029e211ca52826303fa1c5a005c009000a058c00a821f0dca1c4c005824b0522026c00280090016092c00a821f02c620ec0018009066e1c4c1ba804901a5002e001800902c6005419b871302fa05c400b888503f2003c3fa800b01f10046004800502c61c4c3c58010802f000c0048005066e00540be81710f7e1c4c0b1812901ce053c10e87f5110a0c8431580650c0217f40788112802b005400b8003001200743a98068802f0024002801502c61c4c3c582a7000a002400185c302c60cdc1488017047a1c4c3c58375001e002c088801b03ea0cf40028009052207c402990e70d76121c20c8302803701cc0178245048608fca5284ef0035005e0018009000a00540b187130f160cdc153812901da063c07e4015801200140b18713002e092c00a801f047900560048003002e0cdc0948021002a01cc3e48157013209c412440158012000c0028337025200840c78713004a005c125816300a61f541ba8015043a12cc3c5871720ee016c0db87d90a02255c74740218012000c19b83750e2607bc06a811e802f000c0048163066e00543898021013e04b408f81a1002e00fc34e82590cba197c2714025800600740048163066e0054389873b0ea6027c00b80218382003c0728262802f06743df81290492094c08f81a1017a063c80c84f9042500560048017047a0054125800500121c4c00fc30b052100560028009002e08f4389805505050046004833b0479003e0048005050608f2002c003001208ea001c8e5001223f4130800f000a081c3898003043a0dbc008862d002a087c2d782d5171a08f43c28845005100560048011003e008400a40118012007447e800f000a1c0c03c801103f200940188021005600b43e48199039100ae004801d0062008447e802b04c100c60088005007a003a012c009003a003c00288fd04c2030405c80210055004600e8009001e00143818079110a23f4130953500c20044012801f004205bc8e283a10e2e1f24099808b030a072c6bb8254803f23f400780050ebe007a012c01d0012003c00288fd04c2015c38b91c50e76007c01040118012003c002870300f254d4030800306de1c4c47e8261108a03040c685eb032e01741f88e03007e0092001c009003a23f43898005001e081c421800307020fac00882d10f0a48dc50589a700ed004600488fd04c20014007827502f61c5c01080be800700140078703002207e4a5288fd024a0304001851b01d603fc322841b198606243fb81e30ef90046002800f0e06045a007c8e5001223f41308011047a003c3898031003a00243898207001e183466f801d0012001401c8207001e183443390f5006900e6472800911fa0044007871307d61e6c00e80090e26081c007860d19be002400888fd0e2600140f385ad04c208f439d88670f4a0b54315803900862244343866e8073002400e88fd040e035c0074035826e411a008c011001e005600e800900d1004600e800911fa081c007860d000a219c0088093043e04dc01c8035002900e6004801d040e003c306800503ce411a01ac0090072051422a806a802b08742d78d2a801f0024038821d012207d4007823d11fa1f9c04682610e26081c0a891190e2e012c12580a70029) (ReplayFast.packedGroup 5 0x44000807b0f6e222441e808d024a06d42b680ad12160a6c36680a3061a074a005c00700260044000807b0f6e22240978733001642344988fd3298e097a009c005000e002400e8291001e0984149800111121c5c7a9823d09563d42007c8e90001002e003801102c20006002801d00121c5c148800f047a00046d782608003002400e87130e2e003c11e83ff0ad20e0400a82070ab6005c10f82dd000206b4017800b043a16bc8a8913d019a1192005c0090e2e1c4c007823d0702005410383ff002e087c2ad856905ba000478280110b8e069c79d801280030024003801d0016018c1ff860d0ab6004434682910e4607d40f3833d227a15dc328809508d207ac00040138012001c001800f002a1c5c389823d07020ffc00b801b1e0a00442e381ad005e049c0d380e1282e06bc00f8013009a09bc102811d197e531c28a85e50e6a08d4088401f800e017c0709417045a194c277899280370014004800710860a4410f86ff1e0a00440fc86a324b6119c243801b03ea079c70a401780121e6c003801d1e1a004200ac0070012003c11e87130e2e0044148817b043a005478288a503ea005c3b48f3b0ed6032a00bc009005e087c10385af0ab2004400b87f504de42040d440178012001c3df8017005e087c10385af0022007c102808909f20dec30490831b39007e00387bf0022207435f873109e2531c12f8194802f305c00840158012001c00882910e0e027c0b88225032a22940fa400f80060afc00480050e26003c10e836f062e002400a82070e2e001400e806303f500560038129024a00443df806703a6052a007c0070252049400880ed03b2063c03e87b90c82129ca52810d1952003c34f816680230024002801d02a21d3c0088009003a00140a8874f0e2600640038009000a007400a889101860544148808f04c2005c1f782e30c12007c22684ab1ab60e840119477030e090411c87f4803f001c3dc84f717c6007a012c88500c9008e00387bb000e000c44880c322b208dc69380410e7204ec278802303a1005e0018009000a007414882930af2054400b87851cc5005e06d861b0186315c5d58237006d0056004801d000a1c4c0a8874f040e48040018005001200740a88015027a1c5c389874f004a08741b782e30c1200a4013801680530074002800300121c5c2bc81510e9e0a4483b821f062e081c11e856907fe097433e867f1aae0344183820f0601009e00180070f7e0494094804f158a094405440258006001c3df813d1086158c10a881c802b0014004801d0e26081c0a8874f002a48040124015800a002400a801c804b002410387170e26008410e836f004a)))) (q (q (ReplayFast.packedGroup 4 0x8741b7818280230024002800f040e054401081b8801f0004004824a8017000400e800300121d4a000c01d000e0024008800b011a081c306800108a20582000c0070016000421080a480170024389800b04c2003c10e80130102002400e8013040e005439d8424802b0024002801d000e018c009800111225534007856d043a1c4c316836f0016098400a8317002e0ee41dd801b0a021d8405b401b800e0024002821f00022244008954d052209ac76381f52b5a1aa200bc009003a095c0094015800e00048ac88451122004438388c5137211ec23b841f02d2040a009c009000e1c4c00580011122030c00880a100261da479d816901b604cc69391d503da30a43fa872d0b21004e00380090022000405087130016224406180b322b204e4114818702d251dc8ea82310fea0092007c00700120074389800b0002224406180110cea550c0ee8239040e08040ff8d1328ed002e00e800700120004061801100e6002c10e800f047a004c31682070c1a432c0fa802f048603143b480af026206ca009c007011e0002007c00700160004039889100222114050954d0252055c2058f71183e39e4055813f01be455a005c007000201cc44880c30022550c75f822f048a142a000c009003a00141488717001e09840008daf04790006003800b0026) (ReplayFast.packedGroup 3 0x1c4c00c8001000e000c00480050016004c1488011108a049438980750f9255343fa804d0402070c11993e30db200546998260802b001c4228129038d004e004800f000a004c130815108861c4a009c00b003a00243898019000e000c42281290022071c100840b02ae01cc3e4842d1ee2113c49e813b220a45f407740118012002c00e801100321c4a008c001000a002c0048003000e1c5c092871300ea0a4400882611a6636d40af867506dd004600487170022081c0098007025204942b181d90c960434071818f02ce03a402c84f3110a167c8f6815902b60922008c0090e2e081c00880138012001400e80630e26)) (q (ReplayFast.packedGroup 2 0x3c00282070026030c3e48675043a0ddc21b8e9b19ae0dcc0aa81db048e000c0008009001e00140058011070208f43898075062e0b94202800c802b000c000800900c60074002800f040e004c1488377086e1c4c03a8e9b19ae0dcc0aa8fe703b5004e0048005001e004411e83350e25004600e800b0012) (q (ReplayFast.packedGroup 1 0x74002800900024c4c1034001811a0024005801d0e2600640018001001e0024008871300ea217c00480050522001c37f8014800f001c004801d00c6) (ReplayFast.packedGroup 0 0x1e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476684 : (runProg 6 (evenMask 217) (s2476684,get4 s2476684 0) p2476684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h58 h84 h106 h112 h113 h122 h128 h181
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2476684 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2922 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z939,Z3977,Z939,Z939⟩,Z1549,Z2325⟩,⟨⟨Z315,(R u121 Z3132 121),Z315,Z315⟩,⟨(R u71 Z1155 71),(R Z4045 u84 84),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1743 u106 106),(R u57 Z2499 57)⟩,⟨⟨(R Z553 u140 140),Z3317,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R Z1345 u155 155),(R Z4114 u106 106),(R Z1345 u155 155),(R Z1345 u155 155)⟩,Z1905,Z2667⟩,⟨⟨(R u71 Z720 71),(R Z3905 u84 84),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1456,Z2170,Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3000 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z977 u148 148),(R Z3993 u106 106),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1573,Z2363⟩,⟨⟨(R u65 Z403 65),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1212 u84 84),Z4062,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1783,Z2586⟩,⟨⟨Z580,Z3384,Z580,Z580⟩,⟨Z1369,Z4133,Z1369,Z1369⟩,Z1958,(R Z2699 u84 84)⟩,⟨⟨Z771,Z3922,Z771,Z771⟩,Z1481,Z2217,Z2824⟩⟩,⟨⟨⟨(R Z190 u84 84),(R u121 Z3038 121),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1055 u69 69),Z4011,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1613 u64 64) u160 160),(R u112 Z2413 112)⟩,⟨⟨Z453,(R u128 Z3241 128),Z453,Z453⟩,⟨(R u121 Z1255 121),(R Z4079 u106 106),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1826,Z2626⟩,⟨⟨(R Z630 u69 69),Z3501,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1385,Z4156,Z1385,Z1385⟩,(R Z2033 u48 48),Z2756⟩,⟨⟨(R u65 Z835 65),Z3942,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1502,Z2243,Z2849⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u128 Z3095 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1103 70),Z4028,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1681 65),(R u112 Z2470 112)⟩,⟨⟨Z507,(R u128 (R u112 Z3296 112) 128),Z507,Z507⟩,⟨(R (R Z1294 u58 58) u154 154),Z4097,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1850,Z2651⟩,⟨⟨(R u70 Z673 70),Z3773,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1408,(R u57 Z2076 57),Z2781⟩,⟨⟨(R Z892 u84 84),(R Z3958 u106 106),(R Z892 u84 84),(R Z892 u84 84)⟩,Z1526,(R Z2300 u173 173),(R u128 Z2887 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2926 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z948 u84 84),(R Z3981 u84 84),(R Z948 u84 84),(R Z948 u84 84)⟩,Z1555,Z2329⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z3142 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1168,Z4049,Z1168,Z1168⟩,Z1749,(R u57 Z2506 57)⟩,⟨⟨Z557,Z3321,Z557,Z557⟩,⟨Z1350,(R Z4119 u106 106),Z1350,Z1350⟩,(R u6 Z1924 6),Z2678⟩,⟨⟨(R u71 Z729 71),Z3909,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1460,(R Z2193 u171 171),Z2808⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3010 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z3997,Z1032,Z1032⟩,Z1579,(R Z2380 u106 106)⟩,⟨⟨(R u65 Z411 65),(R u128 Z3199 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u57 Z1220 57),(R Z4066 u106 106),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1794,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z607,Z3390,Z607,Z607⟩,⟨Z1373,Z4137,Z1373,Z1373⟩,(R u7 Z1978 7),Z2729⟩,⟨⟨(R u112 Z778 112),Z3928,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1486,Z2221,Z2835⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3050,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1073 6),(R Z4015 u84 84),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u128 Z1623 128),(R u112 Z2418 112)⟩,⟨⟨(R Z472 u106 106),(R u128 Z3245 128),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u121 Z1261 121),Z4084,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1831,Z2638⟩,⟨⟨(R u6 Z642 6),Z3546,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1389,Z4160,Z1389,Z1389⟩,(R u112 Z2042 112),Z2760⟩,⟨⟨Z849,(R Z3946 u84 84),Z849,Z849⟩,Z1511,Z2257,Z2855⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3102 u122 122),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1118 7),(R Z4032 u84 84),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1695,(R u112 Z2474 112)⟩,⟨⟨Z516,(R u128 (R u112 Z3300 112) 128),Z516,Z516⟩,⟨Z1301,Z4101,Z1301,Z1301⟩,Z1880,Z2655⟩,⟨⟨Z682,Z3824,Z682,Z682⟩,Z1417,(R u121 Z2107 121),Z2785⟩,⟨⟨Z898,Z3965,Z898,Z898⟩,Z1531,Z2306,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2935 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z956,Z3985,Z956,Z956⟩,Z1564,Z2337⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z3149 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1178,Z4053,Z1178,Z1178⟩,Z1760,Z2560⟩,⟨⟨Z568,Z3352,Z568,Z568⟩,⟨Z1355,Z4123,Z1355,Z1355⟩,(R u70 Z1940 70),Z2685⟩,⟨⟨Z739,Z3913,Z739,Z739⟩,Z1468,Z2200,Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3014 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1039,Z4003,Z1039,Z1039⟩,Z1584,Z2398⟩,⟨⟨Z425,(R (R Z3232 u64 64) u191 191),Z425,Z425⟩,⟨(R u57 Z1229 57),Z4071,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1798,Z2607⟩,⟨⟨Z613,Z3446,Z613,Z613⟩,⟨Z1377,Z4148,Z1377,Z1377⟩,(R u71 Z1997 71),(R Z2747 u113 113)⟩,⟨⟨Z792,Z3932,Z792,Z792⟩,Z1491,Z2226,Z2839⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3075 u58 58) u64 64) u188 188),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1089 70),Z4019,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u128 Z1629 128),Z2422⟩,⟨⟨Z490,Z3256,Z490,Z490⟩,⟨Z1272,Z4088,Z1272,Z1272⟩,Z1836,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z650 6),Z3610,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1393,Z4164,Z1393,Z1393⟩,(R u112 Z2051 112),Z2765⟩,⟨⟨Z860,Z3950,Z860,Z860⟩,Z1516,(R u112 Z2267 112),Z2860⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u57 Z3111 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1139 71),(R Z4036 u84 84),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1707,(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨Z524,(R u128 (R u112 Z3304 112) 128),Z524,Z524⟩,⟨Z1312,Z4106,Z1312,Z1312⟩,Z1886,Z2659⟩,⟨⟨(R u7 Z695 7),Z3868,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1425 u84 84),Z2130,Z2790⟩,⟨⟨Z907,Z3969,Z907,Z907⟩,Z1535,Z2311,(R u128 Z2900 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2941 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z973 u148 148),Z3989,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1569,(R Z2351 u48 48)⟩,⟨⟨(R u1 Z376 1),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1193,Z4058,Z1193,Z1193⟩,Z1775,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z576,Z3376,Z576,Z576⟩,⟨Z1360,Z4128,Z1360,Z1360⟩,(R u70 Z1949 70),(R Z2695 u84 84)⟩,⟨⟨(R Z763 u48 48),(R Z3918 u106 106),(R Z763 u48 48),(R Z763 u48 48)⟩,Z1477,Z2207,Z2819⟩⟩,⟨⟨⟨Z141,(R u121 Z3028 121),Z141,Z141⟩,⟨Z1048,Z4007,Z1048,Z1048⟩,Z1588,(R u112 Z2409 112)⟩,⟨⟨Z437,(R (R Z3236 u64 64) u191 191),Z437,Z437⟩,⟨(R u121 Z1246 121),Z4075,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1804,(R Z2618 u179 179)⟩,⟨⟨Z622,Z3488,Z622,Z622⟩,⟨Z1381,Z4152,Z1381,Z1381⟩,(R u71 Z2003 71),(R Z2752 u113 113)⟩,⟨⟨(R u65 Z824 65),Z3936,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1496,Z2233,Z2844⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u128 Z3084 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1097 70),Z4023,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1670 65),Z2434⟩,⟨⟨Z501,(R u128 Z3292 128),Z501,Z501⟩,⟨Z1283,Z4092,Z1283,Z1283⟩,Z1846,Z2647⟩,⟨⟨(R u70 Z664 70),Z3746,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1402,(R u57 Z2067 57),Z2770⟩,⟨⟨Z876,Z3954,Z876,Z876⟩,Z1520,Z2276,(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z3118 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1148 71),(R Z4041 u84 84),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1725,(R u57 Z2490 57)⟩,⟨⟨Z534,(R u128 Z3308 128),Z534,Z534⟩,⟨(R Z1320 u122 122),Z4110,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1895,Z2663⟩,⟨⟨(R u7 Z704 7),Z3901,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1450 u157 157),(R (R Z2140 u58 58) u170 170),Z2797⟩,⟨⟨Z921,Z3973,Z921,Z921⟩,Z1541,Z2318,Z2908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2923 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,Z3978,Z942,Z942⟩,Z1550,Z2326⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z3136 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1156 71),(R Z4046 u84 84),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1744 u106 106),(R u57 Z2502 57)⟩,⟨⟨Z554,Z3318,Z554,Z554⟩,⟨(R Z1346 u155 155),(R Z4116 u106 106),(R Z1346 u155 155),(R Z1346 u155 155)⟩,(R u6 Z1918 6),Z2674⟩,⟨⟨(R u71 Z723 71),(R Z3906 u84 84),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,Z2175,Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3001 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1004,(R Z3994 u106 106),Z1004,Z1004⟩,Z1575,Z2365⟩,⟨⟨(R u65 Z405 65),(R u128 Z3186 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1214 u84 84),Z4063,(R Z1214 u84 84),(R Z1214 u84 84)⟩,Z1784,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z590,Z3385,Z590,Z590⟩,⟨Z1370,Z4134,Z1370,Z1370⟩,(R u7 Z1967 7),Z2700⟩,⟨⟨(R u112 Z772 112),Z3925,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1482,Z2218,Z2829⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z3039 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1056 u69 69),Z4012,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1614,(R u112 Z2414 112)⟩,⟨⟨Z459,(R u128 Z3242 128),Z459,Z459⟩,⟨(R u121 Z1257 121),Z4080,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1827,Z2627⟩,⟨⟨(R Z631 u69 69),Z3505,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1386,Z4157,Z1386,Z1386⟩,(R Z2035 u48 48),Z2757⟩,⟨⟨(R Z840 u113 113),Z3943,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1508,(R u112 Z2254 112),Z2850⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u128 Z3096 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1105,Z4029,Z1105,Z1105⟩,(R u65 Z1684 65),(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z510,(R u128 Z3297 128),Z510,Z510⟩,⟨(R (R Z1295 u58 58) u154 154),Z4098,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1851,Z2652⟩,⟨⟨(R u70 Z676 70),Z3816,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1411,(R u121 Z2102 121),Z2782⟩,⟨⟨(R Z894 u84 84),Z3959,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1528,(R Z2301 u173 173),Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2927 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z949 u84 84),(R Z3982 u84 84),(R Z949 u84 84),(R Z949 u84 84)⟩,Z1561,Z2334⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z3143 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1172,Z4050,Z1172,Z1172⟩,Z1751,Z2511⟩,⟨⟨Z559,Z3325,Z559,Z559⟩,⟨Z1351,(R Z4120 u106 106),Z1351,Z1351⟩,(R u6 Z1925 6),Z2679⟩,⟨⟨(R u71 Z730 71),Z3910,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,(R Z2194 u171 171),Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3011 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1034,Z3998,Z1034,Z1034⟩,Z1581,Z2382⟩,⟨⟨(R u65 Z412 65),(R u128 Z3200 128),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u57 Z1223 57),Z4067,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1795,(R Z2593 u122 122)⟩,⟨⟨Z609,Z3424,Z609,Z609⟩,⟨Z1374,Z4138,Z1374,Z1374⟩,(R u71 Z1988 71),Z2730⟩,⟨⟨(R u112 Z781 112),Z3929,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1487,Z2222,Z2836⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3052,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1076 6),Z4016,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1624,Z2419⟩,⟨⟨(R Z473 u106 106),(R u128 Z3246 128),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1263,Z4085,Z1263,Z1263⟩,Z1832,Z2639⟩,⟨⟨(R u6 Z644 6),Z3582,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1390,Z4161,Z1390,Z1390⟩,(R u112 Z2045 112),Z2761⟩,⟨⟨Z854,Z3947,Z854,Z854⟩,Z1512,Z2258,Z2856⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3105,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1120 7),(R Z4033 u84 84),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1696,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨Z519,(R u128 Z3301 128),Z519,Z519⟩,⟨Z1306,(R Z4102 u106 106),Z1306,Z1306⟩,Z1881,Z2656⟩,⟨⟨Z686,Z3825,Z686,Z686⟩,Z1420,(R u121 Z2109 121),Z2786⟩,⟨⟨Z900,Z3966,Z900,Z900⟩,Z1532,Z2307,(R u128 Z2893 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2937 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z957,Z3986,Z957,Z957⟩,Z1565,Z2339⟩,⟨⟨Z368,(R u121 Z3150 121),Z368,Z368⟩,⟨Z1181,Z4054,Z1181,Z1181⟩,Z1763,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z569,Z3372,Z569,Z569⟩,⟨Z1356,Z4125,Z1356,Z1356⟩,(R u70 Z1941 70),Z2687⟩,⟨⟨Z745,Z3914,Z745,Z745⟩,Z1471,Z2201,Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3015 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,Z4004,Z1041,Z1041⟩,Z1585,Z2399⟩,⟨⟨Z431,(R (R Z3233 u64 64) u191 191),Z431,Z431⟩,⟨(R u57 Z1231 57),Z4072,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1799,Z2610⟩,⟨⟨Z616,Z3469,Z616,Z616⟩,⟨Z1378,Z4149,Z1378,Z1378⟩,(R u71 Z1999 71),(R Z2748 u113 113)⟩,⟨⟨(R u1 Z795 1),Z3933,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1492,Z2227,Z2840⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3076 u58 58) u188 188),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1091 70),Z4020,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u128 Z1632 128),Z2424⟩,⟨⟨Z493,Z3257,Z493,Z493⟩,⟨Z1274,Z4089,Z1274,Z1274⟩,Z1837,(R Z2644 u113 113)⟩,⟨⟨(R u6 Z651 6),Z3613,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1394,Z4165,Z1394,Z1394⟩,(R u112 Z2054 112),Z2766⟩,⟨⟨Z863,Z3951,Z863,Z863⟩,Z1517,(R u112 Z2268 112),Z2866⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u57 Z3112 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1142 71),(R (R Z4037 u84 84) u106 106),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1710,(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨Z525,(R u128 Z3305 128),Z525,Z525⟩,⟨(R Z1317 u122 122),Z4107,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1889,Z2660⟩,⟨⟨(R u7 Z700 7),Z3897,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1426 u84 84),Z2132,Z2791⟩,⟨⟨Z913,Z3970,Z913,Z913⟩,Z1538,Z2313,(R u128 Z2902 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z974 u148 148),Z3990,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1570,(R u112 Z2357 112)⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1198,Z4059,Z1198,Z1198⟩,Z1777,Z2579⟩,⟨⟨Z577,Z3378,Z577,Z577⟩,⟨Z1365,Z4129,Z1365,Z1365⟩,(R u70 Z1950 70),(R Z2696 u84 84)⟩,⟨⟨Z766,Z3919,Z766,Z766⟩,Z1478,Z2209,Z2820⟩⟩,⟨⟨⟨Z161,(R u121 Z3029 121),Z161,Z161⟩,⟨(R Z1051 u69 69),Z4008,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1609 u64 64) u160 160),(R u112 Z2410 112)⟩,⟨⟨Z440,(R Z3237 u191 191),Z440,Z440⟩,⟨(R u121 Z1249 121),Z4076,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1820 u164 164),(R Z2619 u179 179)⟩,⟨⟨Z625,Z3489,Z625,Z625⟩,⟨Z1382,Z4153,Z1382,Z1382⟩,(R u71 Z2004 71),Z2753⟩,⟨⟨(R u65 Z826 65),Z3937,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1497,Z2237,Z2845⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z3085 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1099 70),Z4025,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1673 65),(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨Z503,(R u128 (R u112 Z3293 112) 128),Z503,Z503⟩,⟨(R (R Z1291 u58 58) u154 154),Z4093,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1847,Z2648⟩,⟨⟨(R u70 Z667 70),Z3752,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1404,(R u57 Z2070 57),Z2771⟩,⟨⟨Z878,Z3955,Z878,Z878⟩,Z1522,Z2280,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z3122 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1150 71),(R Z4042 u84 84),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1731,(R u57 Z2493 57)⟩,⟨⟨Z538,(R u128 (R u112 Z3309 112) 128),Z538,Z538⟩,⟨(R Z1321 u122 122),Z4111,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1900 u69 69),Z2664⟩,⟨⟨(R u7 Z706 7),Z3902,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1451 u157 157),(R (R Z2141 u58 58) u170 170),Z2800⟩,⟨⟨Z924,Z3974,Z924,Z924⟩,Z1543,Z2320,(R u57 Z2919 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2924 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z945 u84 84),Z3979,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1552,Z2327⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z3137 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1158,(R Z4047 u84 84),Z1158,Z1158⟩,(R Z1745 u106 106),(R u57 Z2503 57)⟩,⟨⟨Z555,Z3319,Z555,Z555⟩,⟨(R Z1347 u155 155),(R Z4117 u106 106),(R Z1347 u155 155),(R Z1347 u155 155)⟩,(R u6 Z1920 6),Z2675⟩,⟨⟨(R u71 Z726 71),Z3907,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1458,Z2177,Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3002 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1027 u5 5),Z3995,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1576,(R u112 Z2369 112)⟩,⟨⟨(R u65 Z408 65),(R u128 Z3187 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1215 u84 84),Z4064,(R Z1215 u84 84),(R Z1215 u84 84)⟩,Z1786,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z596,Z3386,Z596,Z596⟩,⟨Z1371,Z4135,Z1371,Z1371⟩,(R u7 Z1968 7),Z2703⟩,⟨⟨(R u112 Z775 112),Z3926,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1483,Z2219,Z2833⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z3040 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1069 6),Z4013,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u128 Z1617 128),(R u112 Z2415 112)⟩,⟨⟨(R Z469 u106 106),(R u128 Z3243 128),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u121 Z1258 121),Z4081,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1828,Z2629⟩,⟨⟨(R Z632 u69 69),Z3519,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1387,Z4158,Z1387,Z1387⟩,Z2038,Z2758⟩,⟨⟨Z845,Z3944,Z845,Z845⟩,Z1509,(R u112 Z2255 112),Z2853⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u128 Z3097 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1110,Z4030,Z1110,Z1110⟩,(R Z1687 u113 113),(R u112 Z2472 112)⟩,⟨⟨Z512,(R u128 (R u112 Z3298 112) 128),Z512,Z512⟩,⟨Z1297,Z4099,Z1297,Z1297⟩,Z1852,Z2653⟩,⟨⟨(R u70 Z677 70),Z3817,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1413,(R u121 Z2104 121),Z2783⟩,⟨⟨(R Z895 u84 84),Z3960,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1529,Z2303,(R u128 Z2890 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2928 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z952,Z3983,Z952,Z952⟩,Z1562,Z2335⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z3144 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1174,Z4051,Z1174,Z1174⟩,Z1752,Z2541⟩,⟨⟨Z561,Z3328,Z561,Z561⟩,⟨Z1353,(R Z4121 u106 106),Z1353,Z1353⟩,(R u70 Z1935 70),Z2681⟩,⟨⟨(R u71 Z732 71),Z3911,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1465,(R Z2196 u171 171),Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3012 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1035,Z4001,Z1035,Z1035⟩,Z1582,Z2394⟩,⟨⟨Z417,(R Z3209 u122 122),Z417,Z417⟩,⟨(R u57 Z1225 57),Z4068,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1796,Z2594⟩,⟨⟨Z610,Z3427,Z610,Z610⟩,⟨Z1375,Z4139,Z1375,Z1375⟩,(R u71 Z1991 71),Z2736⟩,⟨⟨(R u112 Z784 112),Z3930,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1488,Z2223,Z2837⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3073 u58 58) u64 64) u188 188),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1077 6),Z4017,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u128 Z1626 128),Z2420⟩,⟨⟨Z474,(R u128 Z3247 128),Z474,Z474⟩,⟨Z1269,Z4086,Z1269,Z1269⟩,Z1833,(R Z2641 u113 113)⟩,⟨⟨(R u6 Z647 6),Z3602,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1391,Z4162,Z1391,Z1391⟩,(R u112 Z2048 112),Z2762⟩,⟨⟨Z856,Z3948,Z856,Z856⟩,Z1513,Z2259,Z2857⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u57 Z3106 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1127 7),(R Z4034 u84 84),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1701,(R u112 Z2476 112)⟩,⟨⟨Z521,(R u128 (R u112 Z3302 112) 128),Z521,Z521⟩,⟨Z1307,Z4103,Z1307,Z1307⟩,Z1883,Z2657⟩,⟨⟨(R u7 Z691 7),Z3854,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1422 u84 84),(R Z2112 u106 106),Z2787⟩,⟨⟨Z902,Z3967,Z902,Z902⟩,Z1533,Z2309,(R u128 Z2896 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2938 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z958,Z3987,Z958,Z958⟩,Z1566,Z2346⟩,⟨⟨(R u1 Z370 1),Z3155,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1187,Z4056,Z1187,Z1187⟩,Z1773,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z574,Z3373,Z574,Z574⟩,⟨Z1357,Z4126,Z1357,Z1357⟩,(R u70 Z1944 70),Z2690⟩,⟨⟨Z751,Z3916,Z751,Z751⟩,Z1475,Z2203,Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z3026 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1043,Z4005,Z1043,Z1043⟩,Z1586,Z2401⟩,⟨⟨Z433,(R (R Z3234 u64 64) u191 191),Z433,Z433⟩,⟨(R u57 Z1232 57),Z4073,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1800,(R Z2615 u179 179)⟩,⟨⟨Z618,Z3470,Z618,Z618⟩,⟨Z1379,Z4150,Z1379,Z1379⟩,(R u71 Z2000 71),(R Z2749 u113 113)⟩,⟨⟨(R u1 Z806 1),Z3934,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1493,Z2231,Z2841⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3078 u58 58) u64 64) u188 188),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1093 70),(R Z4021 u106 106),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u128 Z1633 128),Z2425⟩,⟨⟨Z495,Z3263,Z495,Z495⟩,⟨Z1275,Z4090,Z1275,Z1275⟩,Z1839,Z2645⟩,⟨⟨(R u6 Z653 6),Z3689,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1395,Z4166,Z1395,Z1395⟩,Z2060,Z2767⟩,⟨⟨Z866,Z3952,Z866,Z866⟩,Z1518,Z2269,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u57 Z3116 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1144 71),(R Z4038 u84 84),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1720,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨Z526,(R u128 (R u112 Z3306 112) 128),Z526,Z526⟩,⟨(R Z1318 u122 122),Z4108,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1890,Z2661⟩,⟨⟨(R u7 Z701 7),Z3898,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1427 u84 84),Z2135,Z2792⟩,⟨⟨Z916,Z3971,Z916,Z916⟩,Z1539,Z2315,(R u128 Z2903 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z975 u148 148),Z3991,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1571,(R u112 Z2358 112)⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1204,Z4060,Z1204,Z1204⟩,Z1778,Z2580⟩,⟨⟨Z578,Z3380,Z578,Z578⟩,⟨Z1367,Z4130,Z1367,Z1367⟩,(R u70 Z1951 70),(R Z2697 u84 84)⟩,⟨⟨Z768,Z3920,Z768,Z768⟩,Z1479,Z2211,Z2821⟩⟩,⟨⟨⟨Z163,(R u121 Z3036 121),Z163,Z163⟩,⟨(R Z1053 u69 69),Z4009,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1610 u64 64) u160 160),(R u112 Z2411 112)⟩,⟨⟨Z448,(R u128 Z3239 128),Z448,Z448⟩,⟨(R u121 Z1251 121),Z4077,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1823 u164 164),(R Z2620 u179 179)⟩,⟨⟨(R Z627 u69 69),Z3491,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1383,Z4154,Z1383,Z1383⟩,Z2005,Z2754⟩,⟨⟨(R u65 Z830 65),Z3938,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1499,Z2238,Z2846⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3086,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1100 70),Z4026,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1675 65),(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨Z504,(R u128 Z3294 128),Z504,Z504⟩,⟨(R (R Z1292 u58 58) u154 154),Z4095,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1848,Z2649⟩,⟨⟨(R u70 Z668 70),Z3756,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1405,(R u57 Z2072 57),Z2776⟩,⟨⟨Z880,Z3956,Z880,Z880⟩,Z1523,(R Z2297 u173 173),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z3123 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1152 71),(R Z4043 u84 84),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1741 u106 106),(R u57 Z2496 57)⟩,⟨⟨(R Z551 u140 140),(R u128 (R u112 Z3310 112) 128),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1322,Z4112,Z1322,Z1322⟩,(R Z1901 u69 69),Z2665⟩,⟨⟨(R u71 Z714 71),Z3903,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1453 u157 157),(R (R Z2142 u58 58) u170 170),Z2801⟩,⟨⟨Z935,Z3975,Z935,Z935⟩,Z1544,Z2323,(R u57 Z2920 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2925 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z947 u84 84),Z3980,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1553,Z2328⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z3138 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1163,Z4048,Z1163,Z1163⟩,Z1746,(R u57 Z2505 57)⟩,⟨⟨Z556,Z3320,Z556,Z556⟩,⟨(R Z1348 u155 155),(R Z4118 u106 106),(R Z1348 u155 155),(R Z1348 u155 155)⟩,(R u6 Z1921 6),Z2676⟩,⟨⟨(R u71 Z727 71),Z3908,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1459,(R Z2191 u171 171),Z2807⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3003 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1031,Z3996,Z1031,Z1031⟩,Z1578,(R u112 Z2371 112)⟩,⟨⟨(R u65 Z409 65),(R u128 Z3198 128),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1216,Z4065,Z1216,Z1216⟩,Z1789,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z602 u5 5),Z3388,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1372,Z4136,Z1372,Z1372⟩,(R u7 Z1976 7),Z2728⟩,⟨⟨Z777,Z3927,Z777,Z777⟩,Z1485,Z2220,Z2834⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z3041 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1071 6),Z4014,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u128 Z1620 128),(R u112 Z2416 112)⟩,⟨⟨(R Z471 u106 106),(R u128 Z3244 128),(R Z471 u106 106),(R Z471 u106 106)⟩,⟨(R u121 Z1260 121),Z4083,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1829,Z2630⟩,⟨⟨Z633,Z3524,Z633,Z633⟩,⟨Z1388,Z4159,Z1388,Z1388⟩,(R u112 Z2039 112),Z2759⟩,⟨⟨Z847,(R Z3945 u84 84),Z847,Z847⟩,Z1510,(R u112 Z2256 112),Z2854⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3098,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1116 7),Z4031,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1693,(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨Z513,(R u128 Z3299 128),Z513,Z513⟩,⟨Z1300,Z4100,Z1300,Z1300⟩,Z1879,Z2654⟩,⟨⟨(R u70 Z679 70),Z3823,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1414,(R u121 Z2106 121),Z2784⟩,⟨⟨(R Z897 u84 84),Z3962,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1530,Z2304,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z953,Z3984,Z953,Z953⟩,Z1563,Z2336⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z3148 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1176,(R Z4052 u106 106),Z1176,Z1176⟩,Z1754,Z2557⟩,⟨⟨Z563,Z3351,Z563,Z563⟩,⟨Z1354,(R Z4122 u106 106),Z1354,Z1354⟩,(R u70 Z1938 70),Z2684⟩,⟨⟨Z735,Z3912,Z735,Z735⟩,Z1466,Z2198,Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3013 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1037,Z4002,Z1037,Z1037⟩,Z1583,Z2396⟩,⟨⟨Z421,Z3211,Z421,Z421⟩,⟨(R u57 Z1226 57),Z4070,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1797,Z2601⟩,⟨⟨Z612,Z3443,Z612,Z612⟩,⟨Z1376,Z4147,Z1376,Z1376⟩,(R u71 Z1994 71),Z2742⟩,⟨⟨Z786,Z3931,Z786,Z786⟩,Z1490,Z2225,Z2838⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3074 u58 58) u64 64) u188 188),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1086 70),Z4018,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u128 Z1628 128),Z2421⟩,⟨⟨Z484,Z3255,Z484,Z484⟩,⟨Z1271,Z4087,Z1271,Z1271⟩,Z1835,(R Z2642 u113 113)⟩,⟨⟨(R u6 Z648 6),Z3608,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1392,Z4163,Z1392,Z1392⟩,Z2049,Z2764⟩,⟨⟨Z858,Z3949,Z858,Z858⟩,Z1514,(R u112 Z2266 112),Z2859⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u57 Z3110 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1130 7),(R Z4035 u84 84),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1704,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨Z522,(R u128 Z3303 128),Z522,Z522⟩,⟨Z1309,Z4104,Z1309,Z1309⟩,Z1884,Z2658⟩,⟨⟨(R u7 Z694 7),Z3866,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1423 u84 84),Z2128,Z2788⟩,⟨⟨Z905,Z3968,Z905,Z905⟩,Z1534,Z2310,Z2898⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 Z2940 121),Z35,Z35⟩,⟨(R Z972 u148 148),Z3988,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1567,Z2348⟩,⟨⟨(R u1 Z373 1),Z3158,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1191,Z4057,Z1191,Z1191⟩,Z1774,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z575,Z3375,Z575,Z575⟩,⟨Z1358,Z4127,Z1358,Z1358⟩,(R u70 Z1947 70),Z2694⟩,⟨⟨(R Z761 u48 48),(R Z3917 u106 106),(R Z761 u48 48),(R Z761 u48 48)⟩,Z1476,Z2205,Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z3027 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1045,Z4006,Z1045,Z1045⟩,Z1587,(R Z2404 u48 48)⟩,⟨⟨Z434,(R (R Z3235 u64 64) u191 191),Z434,Z434⟩,⟨(R u57 Z1235 57),Z4074,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1802,(R Z2616 u179 179)⟩,⟨⟨Z619,Z3472,Z619,Z619⟩,⟨Z1380,Z4151,Z1380,Z1380⟩,(R u71 Z2002 71),(R Z2751 u113 113)⟩,⟨⟨(R u65 Z821 65),Z3935,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1494,Z2232,Z2843⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u128 Z3083 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1095 70),Z4022,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1634,Z2427⟩,⟨⟨Z496,(R u128 Z3291 128),Z496,Z496⟩,⟨Z1277,(R Z4091 u106 106),Z1277,Z1277⟩,Z1841,(R Z2646 u113 113)⟩,⟨⟨(R u70 Z661 70),Z3696,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1400,Z4167,Z1400,Z1400⟩,Z2064,Z2768⟩,⟨⟨Z868,Z3953,Z868,Z868⟩,Z1519,(R Z2273 u106 106),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u57 Z3117 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1146 71),(R Z4039 u84 84),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1722,(R u112 Z2483 112)⟩,⟨⟨Z527,(R u128 (R u112 Z3307 112) 128),Z527,Z527⟩,⟨(R Z1319 u122 122),Z4109,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1892,Z2662⟩,⟨⟨(R u7 Z703 7),Z3900,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,(R (R Z2138 u58 58) u170 170),Z2796⟩,⟨⟨Z919,Z3972,Z919,Z919⟩,Z1540,Z2317,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2999,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z976 u148 148),Z3992,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1572,(R u112 Z2359 112)⟩,⟨⟨(R u65 Z402 65),(R (R Z3183 u58 58) u190 190),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1210 u84 84),Z4061,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1780,Z2583⟩,⟨⟨Z579,Z3382,Z579,Z579⟩,⟨Z1368,Z4131,Z1368,Z1368⟩,Z1952,(R Z2698 u84 84)⟩,⟨⟨(R u112 Z769 112),Z3921,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1480,Z2214,Z2823⟩⟩,⟨⟨⟨(R Z188 u84 84),(R u121 Z3037 121),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1054 u69 69),Z4010,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1612 u64 64) u160 160),(R u112 Z2412 112)⟩,⟨⟨Z450,(R u128 Z3240 128),Z450,Z450⟩,⟨(R u121 Z1252 121),Z4078,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1824 u164 164),Z2625⟩,⟨⟨(R Z628 u69 69),Z3498,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1384,Z4155,Z1384,Z1384⟩,Z2011,Z2755⟩,⟨⟨(R u65 Z832 65),Z3940,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1500,Z2239,Z2847⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3087,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1102 70),Z4027,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1679 65),(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z506,(R u128 Z3295 128),Z506,Z506⟩,⟨(R (R Z1293 u58 58) u154 154),Z4096,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1849,Z2650⟩,⟨⟨(R u70 Z670 70),Z3757,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1407,(R u57 Z2074 57),Z2780⟩,⟨⟨Z889,(R Z3957 u106 106),Z889,Z889⟩,Z1525,(R Z2299 u173 173),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z3124 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1153 71),(R Z4044 u84 84),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1742,(R u57 Z2497 57)⟩,⟨⟨(R Z552 u140 140),(R u128 Z3312 128),(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R Z1344 u155 155),(R Z4113 u106 106),(R Z1344 u155 155),(R Z1344 u155 155)⟩,(R Z1903 u69 69),Z2666⟩,⟨⟨(R u71 Z717 71),Z3904,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1455,(R (R Z2143 u58 58) u170 170),Z2802⟩,⟨⟨Z937,Z3976,Z937,Z937⟩,Z1547,Z2324,(R u57 Z2921 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476684 ok2476684)
